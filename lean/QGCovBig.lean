import QGCovRed
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Theorem 2 of the paper: for every `r ≥ 2` a node with three elements and excess exactly `r`

`F = (ι → F₂)`. An affine function `x ↦ f·x + ε` is the pair `ℓ = (f, ε)`; `H` is the set of non-constant ones.
`X + M` is `shape` with `p_x < ℓ` iff `ℓ(x) = 1`, and `u_ℓ` above all of `X` except `ℓ`.
-/

namespace Covtree
open Set Three

section affine
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Pts (ι : Type) := ι → ZMod 2
abbrev Aff (ι : Type) := (ι → ZMod 2) × ZMod 2

/-- The value of the affine function `ℓ` at `x`, as a linear function of `ℓ`. -/
def ev (x : Pts ι) : Aff ι →ₗ[ZMod 2] ZMod 2 where
  toFun ℓ := ∑ i, ℓ.1 i * x i + ℓ.2
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]; ring
  map_smul' c a := by simp [Finset.mul_sum, mul_add, mul_assoc]

theorem ev_apply (x : Pts ι) (ℓ : Aff ι) : ev x ℓ = ∑ i, ℓ.1 i * x i + ℓ.2 := rfl

/-- The constant function 1. -/
def one1 : Aff ι := (0, 1)

/-- The non-constant affine functions (the affine hyperplanes). -/
abbrev H (ι : Type) := {ℓ : Aff ι // ℓ.1 ≠ 0}

def Inc (x : Pts ι) (ℓ : H ι) : Prop := ev x ℓ.1 = 1
def Omit (ℓ : H ι) (y : H ι) : Prop := ℓ = y

theorem ev_one1 (x : Pts ι) : ev x (one1 : Aff ι) = 1 := by simp [ev_apply, one1]

theorem z2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- A non-constant affine function takes both values. -/
theorem both (ℓ : Aff ι) (h : ℓ.1 ≠ 0) (j : ZMod 2) : ∃ x, ev x ℓ = j := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have hi1 : ℓ.1 i = 1 := (z2 _).resolve_left hi
  refine ⟨Pi.single i (j - ℓ.2), ?_⟩
  rw [ev_apply, Finset.sum_eq_single i]
  · simp [hi1]
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · simp

theorem const_iff (ℓ : Aff ι) (j : ZMod 2) : (∀ x, ev x ℓ = j) ↔ ℓ = (0, j) := by
  constructor
  · intro h
    by_cases h0 : ℓ.1 = 0
    · have := h 0
      simp [ev_apply] at this
      exact Prod.ext h0 this
    · obtain ⟨x, hx⟩ := both ℓ h0 (j + 1)
      rw [h x] at hx
      have hj : ∀ a : ZMod 2, a ≠ a + 1 := by decide
      exact absurd hx (hj j)
  · rintro rfl x; simp [ev_apply]

theorem fullH : Full (Inc (ι := ι)) (Omit (ι := ι)) where
  hB := fun y => both y.1 y.2 1
  hT := fun v => by
    have h : (v.1 + one1 : Aff ι).1 ≠ 0 := by simpa [one1] using v.2
    obtain ⟨x, hx⟩ := both _ h 1
    refine ⟨x, ⟨_, h⟩, hx, fun h2 => ?_⟩
    have := congrArg (fun a : H ι => a.1.2) h2
    simp [one1] at this

/-- `X + M`. -/
abbrev XM (M : Set (H ι)) : Set (Three (Inc (ι := ι)) (Omit (ι := ι))) := shape Inc Omit univ M

theorem cardPts : Nat.card (Pts ι) = 2 ^ Fintype.card ι := by simp [Pts]
theorem cardH : Nat.card (H ι) + 2 = 2 * 2 ^ Fintype.card ι := by
  have h1 : {ℓ : Aff ι | ℓ.1 ≠ 0} = ({((0 : ι → ZMod 2), (0 : ZMod 2)), (0, 1)} : Set (Aff ι))ᶜ := by
    ext ⟨f, ε⟩
    rcases z2 ε with rfl | rfl <;> simp
  have h2 := ncard_add_ncard_compl ({((0 : ι → ZMod 2), (0 : ZMod 2)), (0, 1)} : Set (Aff ι))
  rw [← h1, ncard_pair (by simp)] at h2
  have h3 : Nat.card (Aff ι) = 2 * 2 ^ Fintype.card ι := by
    simp [Aff, Nat.card_prod]; ring
  rw [h3] at h2
  have h4 : Nat.card (H ι) = {ℓ : Aff ι | ℓ.1 ≠ 0}.ncard := rfl
  omega

/-- The sum of the members of `S` is the constant function `j`. -/
def Con (j : ZMod 2) (S : Finset (H ι)) : Prop := ∑ ℓ ∈ S, ℓ.1 = (0, j)

omit [DecidableEq ι] in
theorem Con_empty : ¬ Con 1 (∅ : Finset (H ι)) := by
  intro h
  have := congrArg Prod.snd (show (0 : Aff ι) = (0, 1) by simpa [Con] using h)
  simp at this

theorem con_ev (j : ZMod 2) (S : Finset (H ι)) : Con j S ↔ ∀ x, ∑ ℓ ∈ S, ev x ℓ.1 = j := by
  unfold Con
  rw [← const_iff]
  exact forall_congr' fun x => by rw [map_sum]

/-- What an isomorphism `X + M ≅ X + M'` gives: a permutation of the hyperplanes that takes `M` to `M'` and
preserves the sets with constant sum. -/
theorem iso_inv {M M' : Set (H ι)} (e : Nonempty (XM M ≃o XM M')) :
    ∃ ρ : H ι ≃ H ι, (∀ y ∈ M, ρ y ∈ M') ∧ M' ⊆ ρ '' M ∧
      ∀ j S, Con j S ↔ Con j (S.map ρ.toEmbedding) := by
  obtain ⟨e⟩ := e
  have hc := (shape_card fullH shape_univ_lower shape_univ_lower e).2
  obtain ⟨π, g, k, _, _, _, _, hk, hgi, hki, hI, hO⟩ :=
    shape_maps fullH shape_univ_lower shape_univ_lower e
  have hgb : Function.Bijective g :=
    Finite.injective_iff_bijective.1 (fun a b hab => hgi a trivial b trivial hab)
  have hgM : ∀ y ∈ M, g y ∈ M' := fun y hy => by
    have : k y = g y := (hO y hy y trivial).1 rfl
    rw [← this]; exact hk y hy
  refine ⟨Equiv.ofBijective g hgb, hgM, ?_, ?_⟩
  · have h1 : g '' M ⊆ M' := by rintro _ ⟨y, hy, rfl⟩; exact hgM y hy
    exact (eq_of_subset_of_ncard_le h1 (by rw [ncard_image_of_injective _ hgb.1, hc])).ge
  · intro j S
    rw [con_ev, con_ev, ← Equiv.forall_congr_right π
      (q := fun x => ∑ ℓ ∈ S.map (Equiv.ofBijective g hgb).toEmbedding, ev x (ℓ : H ι).1 = j)]
    refine forall_congr' fun x => ?_
    rw [Finset.sum_map]
    have : ∀ ℓ : H ι, ev x ℓ.1 = ev (π x) (g ℓ).1 := by
      intro ℓ
      have h1 : ev x ℓ.1 = 1 ↔ ev (π x) (g ℓ).1 = 1 := hI x ℓ trivial
      rcases z2 (ev x ℓ.1) with h2 | h2 <;> rcases z2 (ev (π x) (g ℓ).1) with h3 | h3 <;>
        rw [h2, h3] at h1 <;> rw [h2, h3] <;> simp at h1
    rw [Finset.sum_congr rfl (fun ℓ _ => this ℓ)]
    rfl

/-- A linear bijection of the affine functions that fixes the constant 1 gives an automorphism of `X`. -/
theorem iso_of_linear (L : Aff ι ≃ₗ[ZMod 2] Aff ι) (hL : L one1 = one1) (M M' : Set (H ι))
    (hM : ∀ y ∈ M, ∃ z ∈ M', L y.1 = z.1) (hM' : ∀ z ∈ M', ∃ y ∈ M, L y.1 = z.1) :
    Nonempty (XM M ≃o XM M') := by
  have hLs : L.symm one1 = one1 := by rw [← hL, L.symm_apply_apply, hL]
  have hcon : ∀ ℓ : Aff ι, ℓ.1 = 0 → (∃ c : ZMod 2, ℓ = c • one1) := fun ℓ h =>
    ⟨ℓ.2, Prod.ext (by simp [one1, h]) (by simp [one1])⟩
  have hc2 : ∀ c : ZMod 2, (c • one1 : Aff ι).1 = 0 := fun c => by simp [one1]
  have h1 : ∀ ℓ : Aff ι, ℓ.1 ≠ 0 ↔ (L ℓ).1 ≠ 0 := by
    intro ℓ
    rw [not_iff_not]
    constructor
    · intro h; obtain ⟨c, rfl⟩ := hcon ℓ h
      rw [map_smul, hL]; exact hc2 c
    · intro h; obtain ⟨c, hc⟩ := hcon _ h
      rw [← L.symm_apply_apply ℓ, hc, map_smul, hLs]; exact hc2 c
  let ρ : H ι ≃ H ι := L.toEquiv.subtypeEquiv h1
  have hρ : ∀ y, (ρ y).1 = L y.1 := fun y => rfl
  -- a functional with value 1 at the constant 1 is the evaluation at a point
  let pt' : Pts ι → Pts ι := fun x i => ev x (L.symm (Pi.single i 1, 0))
  have h2 : ∀ x ℓ, ev (pt' x) ℓ = ev x (L.symm ℓ) := by
    intro x ℓ
    have h3 : ℓ = ∑ i, ℓ.1 i • ((Pi.single i 1, 0) : Aff ι) + ℓ.2 • one1 := by
      apply Prod.ext
      · funext i
        simp [one1, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [one1, Prod.snd_sum]
    conv_rhs => rw [h3]
    rw [map_add, map_sum, map_smul, hLs, map_add, map_sum, map_smul, ev_one1, ev_apply]
    simp only [map_smul, smul_eq_mul, mul_one]
    rfl
  have hinj : Function.Injective pt' := by
    intro x x' h
    funext i
    have h3 := h2 x (L (Pi.single i 1, 0))
    have h4 := h2 x' (L (Pi.single i 1, 0))
    rw [L.symm_apply_apply] at h3 h4
    rw [h, h4] at h3
    simpa [ev_apply, Pi.single_apply] using h3.symm
  let π : Pts ι ≃ Pts ι := Equiv.ofBijective pt' (Finite.injective_iff_bijective.1 hinj)
  obtain ⟨e⟩ := shape_iso (I := Inc (ι := ι)) (O := Omit (ι := ι)) π ρ ρ
    (fun x ℓ => by
      show ev x ℓ.1 = 1 ↔ ev (pt' x) (ρ ℓ).1 = 1
      rw [h2, hρ, L.symm_apply_apply])
    (fun v y => (ρ.injective.eq_iff (a := v) (b := y)).symm) univ M
  have e1 : ρ '' univ = univ := by rw [image_univ]; exact ρ.surjective.range_eq
  have e2 : ρ '' M = M' := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz, h⟩ := hM y hy
      rwa [show ρ y = z from Subtype.ext h]
    · intro hz
      obtain ⟨y, hy, h⟩ := hM' z hz
      exact ⟨y, hy, Subtype.ext h⟩
  rw [e1, e2] at e
  exact ⟨e⟩

/-- Two linearly independent families are related by a linear bijection. -/
theorem extend_equiv {K κ E : Type} [Field K] [Fintype κ] [AddCommGroup E] [Module K E] [Module.Finite K E]
    (v w : κ → E) (hv : LinearIndependent K v) (hw : LinearIndependent K w) :
    ∃ L : E ≃ₗ[K] E, ∀ i, L (v i) = w i := by
  obtain ⟨L, hL⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((Module.Basis.span hv).equiv (Module.Basis.span hw) (Equiv.refl κ))
  refine ⟨L, fun i => ?_⟩
  have h1 := hL (Module.Basis.span hv i)
  rw [Module.Basis.equiv_apply, Module.Basis.span_apply, Module.Basis.span_apply] at h1
  exact h1.symm

/-- `M` is independent: no non-empty subset has a constant sum. -/
def Ind (M : Finset (H ι)) : Prop := ∀ S ⊆ M, S.Nonempty → ∀ j, ¬ Con j S

theorem Ind.linear {M : Finset (H ι)} (h : Ind M) :
    LinearIndependent (ZMod 2) (fun o : Option M => o.elim one1 (fun ℓ => ℓ.1.1)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_option] at hg
  simp only [Option.elim] at hg
  let S : Finset (H ι) := (Finset.univ.filter (fun ℓ : M => g (some ℓ) = 1)).map ⟨Subtype.val, Subtype.val_injective⟩
  have hS : ∑ ℓ : M, g (some ℓ) • ℓ.1.1 = ∑ ℓ ∈ S, ℓ.1 := by
    rw [Finset.sum_map, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rcases z2 (g (some ℓ)) with h1 | h1 <;> simp [h1]
  rw [hS] at hg
  have h1 : Con (g none) S := by
    unfold Con
    have h2 : ∑ ℓ ∈ S, ℓ.1 = -(g none • one1) := (neg_eq_of_add_eq_zero_right hg).symm
    rw [h2]
    apply Prod.ext
    · simp [one1]
    · simp only [one1, Prod.snd_neg, Prod.smul_snd, smul_eq_mul, mul_one]
      rcases z2 (g none) with h3 | h3 <;> rw [h3] <;> decide
  have h3 : ¬ S.Nonempty := fun hne => h S (by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hx
    exact y.2) hne _ h1
  rw [Finset.not_nonempty_iff_eq_empty] at h3
  rw [h3, Finset.sum_empty, add_zero] at hg
  rintro (_ | ℓ)
  · have := congrArg Prod.snd hg
    simpa [one1] using this
  · refine (z2 _).resolve_right fun h4 => ?_
    have : ℓ.1 ∈ S := Finset.mem_map.2 ⟨ℓ, by simp [h4], rfl⟩
    rw [h3] at this
    simp at this

/-- Independent sets of the same size give isomorphic orders. -/
theorem Ind.iso {M M' : Finset (H ι)} (h : Ind M) (h' : Ind M') (hc : M.card = M'.card) :
    Nonempty (XM (M : Set (H ι)) ≃o XM (M' : Set (H ι))) := by
  let σ : M ≃ M' := Finset.equivOfCardEq hc
  obtain ⟨L, hL⟩ := extend_equiv (K := ZMod 2) (fun o : Option M => o.elim one1 (fun ℓ => ℓ.1.1))
    (fun o : Option M => o.elim one1 (fun ℓ => (σ ℓ).1.1)) h.linear (by
      have := h'.linear.comp (Equiv.optionCongr σ) (Equiv.injective _)
      convert this using 1
      funext o
      cases o <;> rfl)
  refine iso_of_linear L (hL none) _ _ (fun y hy => ⟨(σ ⟨y, hy⟩).1, (σ ⟨y, hy⟩).2, hL (some ⟨y, hy⟩)⟩)
    (fun z hz => ⟨(σ.symm ⟨z, hz⟩).1, (σ.symm ⟨z, hz⟩).2, ?_⟩)
  have := hL (some (σ.symm ⟨z, hz⟩))
  simpa using this

end affine
end Covtree
