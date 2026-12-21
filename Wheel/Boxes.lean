module
public import Challenge

@[expose] public section


open Finset
namespace Wheel
noncomputable section
open scoped Classical
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] [DecidableEq V]

/-- Each row has five disjoint slots. A distinguishing slot rules out every other row. -/
structure Scheme (J I : Type) where
  slot : J → Fin 5 → I → Prop
  uniq : ∀ j k l c, slot j k c → slot j l c → k = l
  mark : ∀ j j', j ≠ j' → ∃ k, ∀ c, slot j k c → ∀ l, ¬slot j' l c

def mass (f : I → ℝ) (p : I → Prop) := ∑ i, if p i then f i else 0

def score (B : Scheme J I) (f : I → ℝ) :=
  ∑ j, ∏ k, mass f (B.slot j k)

def census [DecidableEq I] (color : V → I) (S : Finset V) (i : I) : ℝ :=
  (S.filter (fun x => color x = i)).card

variable [DecidableEq I] (color : V → I) (S : Finset V)

omit [Fintype V] [DecidableEq V] in
lemma total_census : ∑ i, census color S i = S.card := by
  simpa [census] using S.sum_fiberwise color (fun _ => (1:ℝ))

omit [Fintype V] [DecidableEq V] in
lemma count_slot (p : I → Prop) :
    ((S.filter fun x => p (color x)).card : ℝ) = mass (census color S) p := by
  unfold mass census
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro v _
  rw [sum_eq_single (color v)]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

variable (B : Scheme J I)

def lists (S : Finset V) : Finset (Σ _j : J, Fin 5 → V) :=
  univ.sigma fun j => Fintype.piFinset (fun k => S.filter (fun v => B.slot j k (color v)))

omit [Fintype I] [Fintype V] [DecidableEq V] [DecidableEq I] in
lemma entry (x : Σ _j : J, Fin 5 → V) :
    x ∈ lists color B S ↔ ∀ k, x.2 k ∈ S ∧ B.slot x.1 k (color (x.2 k)) := by
  simp [lists,Fintype.mem_piFinset]

def forget (x : Σ _j : J, Fin 5 → V) := univ.image x.2

lemma recover : Set.InjOn (forget (J := J) (V := V)) (lists color B S : Set (Σ _j : J, Fin 5 → V)) := by
  rintro ⟨j,f⟩ hf ⟨j',g⟩ hg eq
  have a := (entry color S B _).mp hf
  have b := (entry color S B _).mp hg
  have get (k) : ∃ l, g l = f k := by
    have h : f k ∈ forget (Sigma.mk (β:=fun _ : J => Fin 5 → V) j' g) :=
      eq ▸ (mem_image.mpr ⟨k,mem_univ _,rfl⟩ : f k ∈ forget (Sigma.mk (β:=fun _ : J => Fin 5 → V) j f))
    simpa [forget] using h
  have tags : j = j' := by
    by_contra hn
    obtain ⟨k,hk⟩ := B.mark j j' hn
    obtain ⟨l,h⟩ := get k
    apply hk _ (a k).2 l
    simpa only [← h] using (b l).2
  subst j'
  have : f = g := by
    funext k
    obtain ⟨l,h⟩ := get k
    have : k = l := B.uniq j k l _ (a k).2 (by simpa only [← h] using (b l).2)
    exact h.symm.trans (congrArg g this.symm)
  rw [this]

def graph := (lists color B univ).image forget

theorem uniform : (graph color B).IsUniform 5 := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  have h := (entry color univ B x).mp hx
  have one : Function.Injective x.2 := by
    intro k l hkl
    exact B.uniq x.1 k l _ (h k).2 (by rw [hkl]; exact (h l).2)
  simp [forget,card_image_of_injective _ one]

theorem induced :
    ((graph color B).hypergraphInduce S).card = ((lists color B S).image forget).card := by
  congr 1
  ext e
  constructor
  · intro he
    obtain ⟨hg,sub⟩ := mem_filter.mp he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
    refine mem_image.mpr ⟨x,(entry color S B x).mpr (fun k => ⟨sub ?_,
      ((entry color univ B x).mp hx k).2⟩),rfl⟩
    exact mem_image.mpr ⟨k,mem_univ _,rfl⟩
  · intro he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    have h := (entry color S B x).mp hx
    refine mem_filter.mpr ⟨mem_image.mpr ⟨x,(entry color univ B x).mpr
      (fun k => ⟨mem_univ _,(h k).2⟩),rfl⟩,?_⟩
    intro v hv
    obtain ⟨k,_,rfl⟩ := mem_image.mp hv
    exact (h k).1

theorem evaluate :
    (((graph color B).hypergraphInduce S).card : ℝ) = score B (census color S) := by
  rw [induced, card_image_of_injOn (recover color S B)]
  simp only [lists,card_sigma,Fintype.card_piFinset,Nat.cast_sum,Nat.cast_prod,score]
  exact sum_congr rfl fun j _ => prod_congr rfl fun k _ => count_slot color S (B.slot j k)

end
end Wheel
