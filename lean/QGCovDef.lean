import Mathlib.Data.Set.Card
import Mathlib.Order.Hom.Set
import Mathlib.Order.Hom.WithTopBot
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose

/-!
# Covtree: definitions

A *finite causal set* (causet) is a finite partially ordered set. An *unlabelled* order is an order up to
order isomorphism. A *down-set* (stem) contains with every element everything below it.
A set `Γ` of `k` unlabelled orders is a *node* of covtree at level `n` if some finite order `Q` has exactly
the members of `Γ` as its down-sets with `n` elements. Such a `Q` is a *witness* (certificate) of `Γ`.
-/

namespace Covtree

/-- A finite partially ordered set, with labels: the carrier is a concrete type. -/
structure FinOrder where
  carrier : Type
  [order : PartialOrder carrier]
  [finite : Finite carrier]

attribute [instance] FinOrder.order FinOrder.finite

/-- Two finite orders are the same unlabelled order if there is an order isomorphism between them. -/
instance isoSetoid : Setoid FinOrder where
  r P Q := Nonempty (P.carrier ≃o Q.carrier)
  iseqv := ⟨fun P => ⟨OrderIso.refl P.carrier⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- Finite partial orders up to isomorphism. -/
def Unlabelled : Type 1 := Quotient isoSetoid

/-- The unlabelled order of a finite order. -/
def cls (Q : Type) [PartialOrder Q] [Finite Q] : Unlabelled := Quotient.mk isoSetoid ⟨Q⟩

/-- The `n`-down-sets of `Q`, as unlabelled orders. (`IsLowerSet D`: if `a ∈ D` and `b ≤ a` then `b ∈ D`;
`D.ncard` is the number of elements of `D`.) -/
def downsets (n : ℕ) (Q : Type) [PartialOrder Q] [Finite Q] : Set Unlabelled :=
  {p | ∃ D : Set Q, IsLowerSet D ∧ D.ncard = n ∧ p = cls D}

/-- `Q` is a witness of `Γ` at level `n`: the `n`-down-sets of `Q` are exactly the members of `Γ`. -/
def IsWitness (n : ℕ) (Γ : Set Unlabelled) (Q : FinOrder) : Prop := downsets n Q.carrier = Γ

/-- `Γ` is a node of covtree at level `n` with `k` elements. -/
def IsNode (k n : ℕ) (Γ : Set Unlabelled) : Prop := Γ.ncard = k ∧ ∃ Q, IsWitness n Γ Q

/-- `w(Γ)`: the number of elements of a smallest witness. -/
noncomputable def witnessSize (n : ℕ) (Γ : Set Unlabelled) : ℕ :=
  sInf {N | ∃ Q : FinOrder, IsWitness n Γ Q ∧ Nat.card Q.carrier = N}

/-! ## Basic facts -/

section
variable {α β : Type} [PartialOrder α] [Finite α] [PartialOrder β] [Finite β]

theorem cls_eq : cls α = cls β ↔ Nonempty (α ≃o β) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

omit [Finite α] [Finite β] in
theorem imgIso (f : α ↪o β) (D : Set α) : Nonempty (D ≃o (f '' D : Set β)) :=
  ⟨{ toEquiv := Equiv.Set.image f D f.injective
     map_rel_iff' := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      exact f.le_iff_le }⟩

/-- The `n`-down-sets of an order that is embedded as a down-set in a larger one. -/
theorem mem_downsets_emb (f : α ↪o β) (hf : IsLowerSet (Set.range f)) (n : ℕ) (p : Unlabelled) :
    p ∈ downsets n α ↔ ∃ D : Set β, D ⊆ Set.range f ∧ IsLowerSet D ∧ D.ncard = n ∧ p = cls D := by
  constructor
  · rintro ⟨D, hD, hn, rfl⟩
    refine ⟨f '' D, Set.image_subset_range f D, ?_, ?_, ?_⟩
    · rintro _ y hy ⟨a, ha, rfl⟩
      obtain ⟨b, rfl⟩ := hf hy ⟨a, rfl⟩
      exact ⟨b, hD (f.le_iff_le.1 hy) ha, rfl⟩
    · rw [Set.ncard_image_of_injective _ f.injective, hn]
    · exact cls_eq.2 (imgIso f D)
  · rintro ⟨D, hDf, hD, hn, rfl⟩
    obtain ⟨E, rfl⟩ := Set.subset_range_iff_exists_image_eq.1 hDf
    refine ⟨E, ?_, ?_, ?_⟩
    · intro a b hba ha
      obtain ⟨c, hc, hcb⟩ := hD (f.le_iff_le.2 hba) ⟨a, ha, rfl⟩
      exact f.injective hcb ▸ hc
    · rwa [Set.ncard_image_of_injective _ f.injective] at hn
    · exact (cls_eq.2 (imgIso f E)).symm

theorem downsets_congr (e : α ≃o β) (n : ℕ) : downsets n α = downsets n β := by
  have hr : Set.range (e.toOrderEmbedding) = Set.univ := e.surjective.range_eq
  ext p
  rw [mem_downsets_emb e.toOrderEmbedding (by rw [hr]; exact isLowerSet_univ) n p, hr]
  exact ⟨fun ⟨D, _, h⟩ => ⟨D, h⟩, fun ⟨D, h⟩ => ⟨D, Set.subset_univ _, h⟩⟩

/-- The `n`-down-sets of a down-set `W` of `α`. -/
theorem mem_downsets_sub (W : Set α) (hW : IsLowerSet W) (n : ℕ) (p : Unlabelled) :
    p ∈ downsets n W ↔ ∃ D : Set α, D ⊆ W ∧ IsLowerSet D ∧ D.ncard = n ∧ p = cls D := by
  have hr : Set.range (OrderEmbedding.subtype (fun x => x ∈ W)) = W := Subtype.range_coe
  have := mem_downsets_emb (α := W) (OrderEmbedding.subtype (fun x => x ∈ W)) (by rw [hr]; exact hW) n p
  rwa [hr] at this

end

theorem witnessSize_eq {n N : ℕ} {Γ : Set Unlabelled}
    (h : ∃ Q, IsWitness n Γ Q ∧ Nat.card Q.carrier = N)
    (h' : ∀ Q, IsWitness n Γ Q → N ≤ Nat.card Q.carrier) : witnessSize n Γ = N := by
  apply le_antisymm (Nat.sInf_le h)
  apply le_csInf ⟨N, h⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact h' Q hQ

theorem witnessSize_le {n : ℕ} {Γ : Set Unlabelled} {Q : FinOrder} (h : IsWitness n Γ Q) :
    witnessSize n Γ ≤ Nat.card Q.carrier := Nat.sInf_le ⟨Q, h, rfl⟩

theorem witnessSize_spec {n : ℕ} {Γ : Set Unlabelled} (h : ∃ Q, IsWitness n Γ Q) :
    ∃ Q, IsWitness n Γ Q ∧ Nat.card Q.carrier = witnessSize n Γ := by
  obtain ⟨Q, hQ⟩ := h
  have : {N | ∃ Q : FinOrder, IsWitness n Γ Q ∧ Nat.card Q.carrier = N}.Nonempty := ⟨_, Q, hQ, rfl⟩
  exact Nat.sInf_mem this

end Covtree
