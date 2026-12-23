import QGCovRed
import QGCovF19

/-!
# Theorem 1 of the paper: a node with three elements at level 135 whose smallest witness has 139 elements
-/

namespace Covtree
open Set Three F19

/-- The order `X` with all 19 top elements: `p_v < y_S` iff `v ∈ S`, and `u_v` is above all of `X` except the
blocks that contain `v`. -/
abbrev U19 : Type := Three (P := Fin 19) (Y := Bk) (V := Fin 19) mem mem

/-- `X + W`. -/
abbrev XW (W : Set (Fin 19)) : Set U19 := shape mem mem univ W
/-- `D(S,t)`: `X` without the block `S`, with the top elements `u_v`, `v ∈ t`. -/
abbrev DD (S : Bk) (t : Set (Fin 19)) : Set U19 := shape mem mem {S}ᶜ t

theorem full19 : Full (P := Fin 19) (Y := Bk) (V := Fin 19) mem mem where
  hB := fun y => hB' y.1 y.2
  hT := fun v => let ⟨p, c, j, h⟩ := hT' v; ⟨p, (c, j), h⟩

theorem cardP : Nat.card (Fin 19) = 19 := by simp
theorem cardY : Nat.card Bk = 114 := by simp [Bk]

theorem ncard_XW (W : Set (Fin 19)) : (XW W).ncard = 133 + W.ncard := by
  rw [ncard_shape, ncard_univ, cardP, cardY]

theorem ncard_compl1 (S : Bk) : ({S}ᶜ : Set Bk).ncard = 113 := by
  have := ncard_add_ncard_compl ({S} : Set Bk)
  rw [ncard_singleton, cardY] at this; omega

theorem ncard_DD (S : Bk) (t : Set (Fin 19)) : (DD S t).ncard = 132 + t.ncard := by
  rw [ncard_shape, ncard_compl1, cardP]

theorem DD_lower {S : Bk} {t : Set (Fin 19)} (h : ∀ v ∈ t, mem v S) : IsLowerSet (DD S t) :=
  shape_lower (fun v hv y hy => fun hyS => hy (by rw [show y = S from hyS]; exact h v hv))

/-- The down-sets with 135 elements are `X + {v,w}` and `D(S,t)` with a triple `t ⊆ S`. -/
theorem classify {D : Set U19} (hD : IsLowerSet D) (hn : D.ncard = 135) :
    (∃ v w, v ≠ w ∧ D = XW {v, w}) ∨
    (∃ (S : Bk) (t : Set (Fin 19)), D = DD S t ∧ t.ncard = 3 ∧ ∀ v ∈ t, mem v S) := by
  obtain ⟨A, T, rfl, hAT⟩ := shape_of hD (by rw [cardP, cardY, hn]; norm_num)
  rw [ncard_shape, cardP] at hn
  have hA := ncard_add_ncard_compl A
  rw [cardY] at hA
  have hT : ∀ y ∈ Aᶜ, ∀ v ∈ T, mem v y := fun y hy v hv => by
    by_contra h; exact hy (hAT v hv y h)
  rcases Nat.lt_or_ge Aᶜ.ncard 1 with h0 | h1
  · left
    have hA0 : Aᶜ = ∅ := by rw [← ncard_eq_zero]; omega
    have hAu : A = univ := compl_empty_iff.1 hA0
    obtain ⟨v, w, hvw, rfl⟩ := ncard_eq_two.1 (show T.ncard = 2 by omega)
    exact ⟨v, w, hvw, by rw [hAu]⟩
  · right
    have hle : ∀ y ∈ Aᶜ, T.ncard ≤ 4 := fun y hy =>
      (ncard_mem y T (hT y hy)).trans (by split <;> norm_num)
    obtain ⟨S, hS⟩ := nonempty_of_ncard_ne_zero (show Aᶜ.ncard ≠ 0 by omega)
    have h2 : Aᶜ.ncard = 1 := by
      by_contra h
      have := hle S hS
      obtain ⟨y, z, hyz, he⟩ := ncard_eq_two.1 (show Aᶜ.ncard = 2 by omega)
      have := inter y z hyz T (fun v hv => ⟨hT y (by rw [he]; simp) v hv, hT z (by rw [he]; simp) v hv⟩)
      omega
    obtain ⟨S', hS'⟩ := ncard_eq_one.1 h2
    refine ⟨S', T, ?_, by omega, fun v hv => hT S' (by rw [hS']; rfl) v hv⟩
    rw [show A = {S'}ᶜ by rw [← hS', compl_compl]]

/-- **Lemma 7.** An isomorphism `D(S,t) ≅ D(S',t')` gives a permutation of the points that preserves the
blocks and takes `S` to `S'` and `t` to `t'`. -/
theorem lemma_iso {S S' : Bk} {t t' : Set (Fin 19)} (h : ∀ v ∈ t, mem v S) (h' : ∀ v ∈ t', mem v S')
    (e : Nonempty (DD S t ≃o DD S' t')) : ∃ (π : Fin 19 ≃ Fin 19) (ρ : Bk ≃ Bk),
      (∀ v y, mem v y ↔ mem (π v) (ρ y)) ∧ ρ S = S' ∧ ∀ v, v ∈ t ↔ π v ∈ t' := by
  classical
  obtain ⟨e⟩ := e
  obtain ⟨π, g, k, hπ, hg, hk, hgA, hkT, hgi, hki, hI, hO⟩ := shape_maps full19 (DD_lower h) (DD_lower h') e
  have hri : Function.Injective (fun y : Bk => if y = S then S' else g y) := by
    intro y z hyz
    by_cases hy : y = S <;> by_cases hz : z = S <;> simp only [hy, hz, if_true, if_false] at hyz
    · rw [hy, hz]
    · exact absurd hyz.symm (hgA z hz)
    · exact absurd hyz (hgA y hy)
    · exact hgi y hy z hz hyz
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Bk ≃ Bk, ∀ y, ρ y = if y = S then S' else g y :=
    ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hri), fun _ => rfl⟩
  have hρS : ρ S = S' := by rw [hρ, if_pos rfl]
  have hρg : ∀ y, y ≠ S → ρ y = g y := fun y hy => by rw [hρ, if_neg hy]
  have hdeg : ∀ v, {y : Bk | mem v y}.ncard = 21 := fun v => by
    rw [← degree v, ← ncard_coe_finset]; congr 1; ext y; simp
  have hm : ∀ v y, mem v y ↔ mem (π v) (ρ y) := by
    intro v y
    by_cases hy : y = S
    · subst hy
      rw [hρS]
      have h1 : ρ '' ({y | mem v y} \ {y}) = {y | mem (π v) y} \ {S'} := by
        ext z
        constructor
        · rintro ⟨x, ⟨hx, hxy⟩, rfl⟩
          refine ⟨?_, ?_⟩
          · show mem (π v) (ρ x)
            rw [hρg x hxy]; exact (hI v x hxy).1 hx
          · intro h2; exact hxy (ρ.injective (by rw [hρS]; exact h2))
        · rintro ⟨hz, hzS⟩
          obtain ⟨x, rfl⟩ := ρ.surjective z
          have hxy : x ≠ y := fun h2 => hzS (by rw [h2, hρS]; rfl)
          refine ⟨x, ⟨?_, hxy⟩, rfl⟩
          have hz' : mem (π v) (ρ x) := hz
          rw [hρg x hxy] at hz'; exact (hI v x hxy).2 hz'
      have h2 := congrArg Set.ncard h1
      rw [ncard_image_of_injective _ ρ.injective] at h2
      by_cases ha : mem v y <;> by_cases hb : mem (π v) S'
      · exact iff_of_true ha hb
      · exfalso
        rw [ncard_diff_singleton_of_mem (show y ∈ {y | mem v y} from ha),
          diff_singleton_eq_self (show S' ∉ {y | mem (π v) y} from hb), hdeg, hdeg] at h2
        omega
      · exfalso
        rw [ncard_diff_singleton_of_mem (show S' ∈ {y | mem (π v) y} from hb),
          diff_singleton_eq_self (show y ∉ {y | mem v y} from ha), hdeg, hdeg] at h2
        omega
      · exact iff_of_false ha hb
    · rw [hρg y hy]; exact hI v y hy
  have hkπ : ∀ v ∈ t, k v = π v := by
    intro v hv
    by_contra hne
    have h1 : ∀ z, z ≠ S' → (mem (k v) z ↔ mem (π v) z) := by
      intro z hz
      obtain ⟨y, rfl⟩ := ρ.surjective z
      have hy : y ≠ S := fun h2 => hz (by rw [h2, hρS])
      rw [← hm v y, hρg y hy]
      exact (hO v hv y hy).symm
    obtain ⟨⟨c, h2, h3⟩, ⟨c', h4, h5⟩⟩ := sep' _ _ hne
    have h6 : ((c, 0) : Bk) = S' := by
      by_contra h7; exact h3 ((h1 _ h7).1 h2)
    have h8 : ((c', 1) : Bk) = S' := by
      by_contra h7; exact h5 ((h1 _ h7).1 h4)
    have h9 : (0 : Fin 6) = 1 := congrArg Prod.snd (h6.trans h8.symm)
    exact absurd h9 (by decide)
  refine ⟨π, ρ, hm, hρS, fun v => ⟨fun hv => hkπ v hv ▸ hkT v hv, fun hv => ?_⟩⟩
  -- the inverse isomorphism takes the top element `π v` to a top element of `t`
  obtain ⟨w, hw⟩ := kind_top full19 (DD_lower h') e.symm (π v) hv
  have hwt : w ∈ t := by
    have := (e.symm ⟨top (π v), hv⟩).2
    rw [hw] at this; exact this
  have h1 : e ⟨top w, hwt⟩ = ⟨top (π v), hv⟩ := by
    rw [show (⟨top w, hwt⟩ : DD S t) = e.symm ⟨top (π v), hv⟩ from Subtype.ext hw.symm, e.apply_symm_apply]
  have h2 := hk w hwt
  rw [h1] at h2
  have h3 : π v = k w := by simpa using h2
  rw [hkπ w hwt] at h3
  rw [π.injective h3]; exact hwt

/-- `A = D(S,t)` for the four-block `S = {0,1,7,11}` and `t = {1,7,11}`. -/
abbrev setA : Set U19 := DD (0, 0) {v | mem v (0, 0) ∧ v ≠ 0}
/-- `C = D(S,S)` for the three-block `S = {2,3,14}`. -/
abbrev setC : Set U19 := DD (0, 3) {v | mem v (0, 3)}
/-- `B = X + {1,7}`. -/
abbrev setB : Set U19 := XW {1, 7}

theorem isoA {S : Bk} {t : Set (Fin 19)} (ht : ∀ v ∈ t, mem v S) (h : cls (DD S t) = cls setA) :
    S.2.val < 3 ∧ ∀ v, v ∈ t ↔ mem v S ∧ v ≠ S.1 := by
  obtain ⟨π, ρ, hm, hS, hπ⟩ := lemma_iso (fun v hv => hv.1) ht (cls_eq.1 h.symm)
  have hsz : S.2.val < 3 := by
    by_contra h3
    have h4 : three S := (three_iff S).2 (by omega)
    have h5 : three (0, 0) := by
      unfold three at *
      rw [← h4, ← hS]
      exact Finset.card_bijective π π.bijective (by intro i; simp [hm i (0, 0)])
    have := (three_iff _).1 h5
    exact absurd this (by decide)
  have h0 : π 0 = S.1 := by
    apply centre_no S hsz
    · rw [← hS, ← hm]; decide +kernel
    · rw [← hS]; exact centre_yes.map hm
  refine ⟨hsz, fun v => ?_⟩
  obtain ⟨x, rfl⟩ := π.surjective v
  rw [← hπ x, ← h0, ← hS, ← hm]
  exact and_congr Iff.rfl (not_congr π.injective.eq_iff.symm)

theorem isoC {S : Bk} {t : Set (Fin 19)} (ht : ∀ v ∈ t, mem v S) (h : cls (DD S t) = cls setC) :
    3 ≤ S.2.val ∧ ∀ v, v ∈ t ↔ mem v S := by
  obtain ⟨π, ρ, hm, hS, hπ⟩ := lemma_iso (fun v hv => hv) ht (cls_eq.1 h.symm)
  refine ⟨?_, fun v => ?_⟩
  · have h4 : three (0, 3) := (three_iff _).2 (by decide)
    rw [← three_iff, ← hS]
    unfold three at *
    rw [← h4]
    exact (Finset.card_bijective π π.bijective (by intro i; simp [hm i (0, 3)])).symm
  · obtain ⟨x, rfl⟩ := π.surjective v
    rw [← hπ x, ← hS, ← hm]
    rfl

theorem XW_ne_DD {W : Set (Fin 19)} {S : Bk} {t : Set (Fin 19)} (ht : ∀ v ∈ t, mem v S) :
    cls (XW W) ≠ cls (DD S t) := by
  intro h
  obtain ⟨e⟩ := cls_eq.1 h
  have := (shape_card full19 shape_univ_lower (DD_lower ht) e).1
  rw [ncard_compl1, ncard_univ, cardY] at this
  omega

theorem isoB {v w : Fin 19} (hvw : v ≠ w) : cls (XW {v, w}) = cls setB := by
  obtain ⟨i, b, h⟩ := pairs v w hvw
  obtain ⟨π, ρ, hπ, hm⟩ := affine i b
  obtain ⟨e⟩ := shape_iso (I := mem) (O := mem) π ρ π hm hm univ {v, w}
  rw [cls_eq.2 ⟨e⟩]
  have h1 : ρ '' univ = univ := by rw [image_univ]; exact ρ.surjective.range_eq
  have h2 : π '' {v, w} = {1, 7} := by
    rw [image_pair, hπ, hπ]
    rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h3, h4]
    · rw [h3, h4, pair_comm]
  rw [h1, h2]

/-- The node of Theorem 1, `Γ = {A, B, C}`. -/
def Gamma135 : Set Unlabelled := {cls setA, cls setB, cls setC}

theorem lowerA : ∀ v ∈ {v | mem v (0, 0) ∧ v ≠ 0}, mem v ((0, 0) : Bk) := fun _ hv => hv.1
theorem lowerC : ∀ v ∈ {v | mem v (0, 3)}, mem v ((0, 3) : Bk) := fun _ hv => hv

theorem ncardA : {v : Fin 19 | mem v (0, 0) ∧ v ≠ 0}.ncard = 3 := by
  have h : (Finset.univ.filter (fun v : Fin 19 => mem v (0, 0) ∧ v ≠ 0)).card = 3 := by decide +kernel
  rw [← h, ← ncard_coe_finset]; congr 1; ext y; simp
theorem ncardC : {v : Fin 19 | mem v (0, 3)}.ncard = 3 := by
  have h : (Finset.univ.filter (fun v : Fin 19 => mem v (0, 3))).card = 3 := by decide +kernel
  rw [← h, ← ncard_coe_finset]; congr 1; ext y; simp

theorem Gamma135_ncard : Gamma135.ncard = 3 := by
  rw [ncard_eq_three]
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · exact (XW_ne_DD lowerA).symm
  · intro h
    exact absurd (isoC lowerA h).1 (by decide)
  · exact XW_ne_DD lowerC

/-- The order with 139 elements, `Q = X + W0`, is a witness. -/
theorem witness139 : downsets 135 (XW (W0 : Set (Fin 19))) = Gamma135 := by
  ext p
  rw [mem_downsets_sub _ shape_univ_lower]
  constructor
  · rintro ⟨D, hDW, hD, hDn, rfl⟩
    rcases classify hD hDn with ⟨v, w, hvw, rfl⟩ | ⟨S, t, rfl, ht, htS⟩
    · exact Or.inr (Or.inl (isoB hvw))
    · have htW : ∀ v ∈ t, v ∈ W0 := fun v hv => by
        have : (top v : U19) ∈ XW (W0 : Set (Fin 19)) := hDW hv
        simpa using this
      have hfin : ∀ (s : Set (Fin 19)), (∀ v ∈ t, v ∈ s) → s.ncard = 3 → t = s := fun s h1 h2 =>
        eq_of_subset_of_ncard_le h1 (by rw [h2, ht])
      by_cases hA : S = (0, 0)
      · left
        subst hA
        rw [hfin {v | mem v (0, 0) ∧ v ≠ 0} (fun v hv => (check_ii_A v).1 ⟨htS v hv, htW v hv⟩) ncardA]
      · by_cases hC : S = (0, 3)
        · right; right
          subst hC
          rw [hfin {v | mem v (0, 3)} (fun v hv => htS v hv) ncardC]
          rfl
        · exfalso
          have h1 := check_ii S.1 S.2 hA hC
          rw [← ncard_coe_finset] at h1
          have h2 : t ⊆ ↑(Finset.univ.filter (fun v => mem v (S.1, S.2) ∧ v ∈ W0)) := fun v hv => by
            simpa using ⟨htS v hv, htW v hv⟩
          have := ncard_le_ncard h2
          omega
  · rintro (rfl | rfl | rfl)
    · refine ⟨_, shape_mono (subset_univ _) (fun v hv => ?_), DD_lower lowerA, by rw [ncard_DD, ncardA], rfl⟩
      exact ((check_ii_A v).2 hv).2
    · refine ⟨_, shape_mono (subset_univ _) ?_, shape_univ_lower, ?_, rfl⟩
      · rintro v (rfl | rfl) <;> simp [W0]
      · rw [ncard_XW, ncard_pair (by decide)]
    · refine ⟨_, shape_mono (subset_univ _) (fun v hv => ?_), DD_lower lowerC, by rw [ncard_DD, ncardC], rfl⟩
      exact ((check_ii_C v).2 hv).2

/-- If `X + W` is a witness then `W` has at least six points. -/
theorem six_le (W : Set (Fin 19)) (h : downsets 135 (XW W) = Gamma135) : 6 ≤ W.ncard := by
  have hin : ∀ D : Set U19, D ⊆ XW W → IsLowerSet D → D.ncard = 135 → cls D ∈ Gamma135 := by
    intro D h1 h2 h3
    rw [← h, mem_downsets_sub _ shape_univ_lower]
    exact ⟨D, h1, h2, h3, rfl⟩
  have hout : ∀ p ∈ Gamma135, ∃ D : Set U19, D ⊆ XW W ∧ IsLowerSet D ∧ D.ncard = 135 ∧ p = cls D := by
    intro p hp
    rwa [← h, mem_downsets_sub _ shape_univ_lower] at hp
  have hsub : ∀ {S t}, DD S t ⊆ XW W → ∀ v ∈ t, v ∈ W := fun h1 v hv => h1 (show top v ∈ DD _ _ from hv)
  -- `W` contains an A-triangle
  obtain ⟨S, hS, hSW⟩ : ∃ S : Bk, S.2.val < 3 ∧ ∀ v, mem v S → v ≠ S.1 → v ∈ W := by
    obtain ⟨D, h1, h2, h3, h4⟩ := hout (cls setA) (Or.inl rfl)
    rcases classify h2 h3 with ⟨v, w, _, rfl⟩ | ⟨S, t, rfl, _, htS⟩
    · exact absurd h4.symm (XW_ne_DD lowerA)
    · obtain ⟨h5, h6⟩ := isoA htS h4.symm
      exact ⟨S, h5, fun v hv hne => hsub h1 v ((h6 v).2 ⟨hv, hne⟩)⟩
  -- `W` contains a C-triangle
  obtain ⟨S', hS', hSW'⟩ : ∃ S : Bk, 3 ≤ S.2.val ∧ ∀ v, mem v S → v ∈ W := by
    obtain ⟨D, h1, h2, h3, h4⟩ := hout (cls setC) (Or.inr (Or.inr rfl))
    rcases classify h2 h3 with ⟨v, w, _, rfl⟩ | ⟨S, t, rfl, _, htS⟩
    · exact absurd h4.symm (XW_ne_DD lowerC)
    · obtain ⟨h5, h6⟩ := isoC htS h4.symm
      exact ⟨S, h5, fun v hv => hsub h1 v ((h6 v).2 hv)⟩
  -- so it has six points or contains a bad triple, which would give a fourth member
  refine (check_i W S S' hS hS' hSW hSW').resolve_right ?_
  rintro ⟨R, a, hR, haR, hac, hRW⟩
  have ht : ∀ v ∈ {v | mem v R ∧ v ≠ a}, mem v R := fun v hv => hv.1
  have hcard : {v | mem v R ∧ v ≠ a}.ncard = 3 := by
    have h1 : {v | mem v R}.ncard = 4 := by
      have := size' R.1 R.2
      rw [if_pos hR] at this
      rw [← this, ← ncard_coe_finset]; congr 1; ext y; simp
    have h2 : {v | mem v R ∧ v ≠ a} = {v | mem v R} \ {a} := rfl
    rw [h2, ncard_diff_singleton_of_mem (show a ∈ {v | mem v R} from haR), h1]
  rcases hin (DD R {v | mem v R ∧ v ≠ a}) (shape_mono (subset_univ _) (fun v hv => hRW v hv.1 hv.2))
    (DD_lower ht) (by rw [ncard_DD, hcard]) with h1 | h1 | h1
  · have := ((isoA ht h1).2 R.1).1 ⟨(by
      have hc : ∀ c : Fin 19, ∀ j : Fin 6, j.val < 3 → mem c (c, j) := by decide +kernel
      exact hc R.1 R.2 hR), hac.symm⟩
    exact this.2 rfl
  · exact XW_ne_DD ht h1.symm
  · exact (((isoC ht h1).2 a).2 haR).2 rfl

theorem no_smaller (Q : FinOrder) (h : IsWitness 135 Gamma135 Q) : 139 ≤ Nat.card Q.carrier := by
  have hW0 : (W0 : Set (Fin 19)).ncard = 6 := by rw [ncard_coe_finset]; rfl
  have h' : downsets 135 Q.carrier = downsets 135 (XW (W0 : Set (Fin 19))) := h.trans witness139.symm
  obtain ⟨W, h1, h2⟩ := reduction full19
    (fun v w hvw => by
      by_contra hne
      obtain ⟨⟨c, h3, h4⟩, _⟩ := sep' v w hne
      exact h4 ((hvw _).1 h3))
    (fun π ρ hπ w => ⟨π.symm w, fun y => by rw [hπ (π.symm w) y, π.apply_symm_apply]⟩)
    (m := 2) (n := 135) le_rfl (by rw [cardP, cardY]) (W0 : Set (Fin 19)) (by rw [hW0]; norm_num) h'
  have h3 := six_le W (h1.trans witness139)
  rw [cardP, cardY] at h2
  omega

/-- **Theorem 1**, first sentence. -/
theorem theorem1 : IsNode 3 135 Gamma135 ∧ witnessSize 135 Gamma135 = 139 := by
  have hw : IsWitness 135 Gamma135 ⟨XW (W0 : Set (Fin 19))⟩ := witness139
  refine ⟨⟨Gamma135_ncard, _, hw⟩, witnessSize_eq ⟨_, hw, ?_⟩ no_smaller⟩
  show (XW (W0 : Set (Fin 19))).ncard = 139
  rw [ncard_XW, ncard_coe_finset]; rfl

end Covtree
