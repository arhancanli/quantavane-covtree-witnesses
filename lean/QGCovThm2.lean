import QGCovBig

/-! # Theorem 2 of the paper: the explicit witness and the lower bound (`q = r - 1`, `m = 2q + 1`) -/

namespace Covtree
open Set Three

theorem aff_add_self {ι : Type} (a : Aff ι) : a + a = 0 := by
  have h : ∀ c : ZMod 2, c + c = 0 := by decide
  exact Prod.ext (funext fun i => h _) (h _)

/-! ## The witness: `K ∪ P₀ ∪ P₁` -/
section explicit
variable {q : ℕ}

/-- Coordinates of `F = F₂^(3q)`: three parts of `q` coordinates. -/
abbrev Co (q : ℕ) := Fin 3 × Fin q
/-- Indices of the elements of `K ∪ P₀ ∪ P₁`: `3q` coordinate functions and two more functions. -/
abbrev Ix (q : ℕ) := Co q ⊕ Bool

/-- The coordinate functions; `ΣK + ΣK₀` (index `false`); `ΣK + ΣK₁ + 1` (index `true`). -/
def genA : Ix q → Aff (Co q)
  | Sum.inl p => (Pi.single p 1, 0)
  | Sum.inr false => (fun p => if p.1 ≠ 2 then 1 else 0, 0)
  | Sum.inr true => (fun p => if p.1 ≠ 1 then 1 else 0, 1)

theorem genA_ne (hq : 1 ≤ q) (x : Ix q) : (genA x).1 ≠ 0 := by
  intro h
  rcases x with p | (_ | _)
  · have := congrFun h p
    simp [genA] at this
  · have := congrFun h (0, ⟨0, hq⟩)
    simp [genA] at this
  · have := congrFun h (0, ⟨0, hq⟩)
    simp [genA] at this

theorem coord1 (T : Finset (Ix q)) (a : Fin 3) (i : Fin q) : (∑ x ∈ T, genA x).1 (a, i) =
    (if Sum.inl (a, i) ∈ T then 1 else 0) + (if Sum.inr false ∈ T ∧ a ≠ 2 then 1 else 0) +
      (if Sum.inr true ∈ T ∧ a ≠ 1 then 1 else 0) := by
  rw [Prod.fst_sum, Finset.sum_apply, ← Finset.sum_filter_add_sum_filter_not T (fun x => x.isLeft)]
  have h : ∀ f : Ix q → ZMod 2, ∑ x ∈ T, f x = ∑ x, if x ∈ T then f x else 0 := fun f => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_filter_add_sum_filter_not, h, Fintype.sum_sum_type, Fintype.sum_bool]
  have h2 : ∑ p : Co q, (if (Sum.inl p : Ix q) ∈ T then (genA (Sum.inl p)).1 (a, i) else 0) =
      if (Sum.inl (a, i) : Ix q) ∈ T then 1 else 0 := by
    rw [Finset.sum_eq_single (a, i)]
    · simp [genA]
    · intro b _ hb
      simp [genA, Pi.single_eq_of_ne hb.symm]
    · simp
  rw [h2]
  simp only [genA]
  by_cases h3 : (Sum.inr false : Ix q) ∈ T <;> by_cases h4 : (Sum.inr true : Ix q) ∈ T <;> simp [h3, h4] <;> ring

theorem coord2 (T : Finset (Ix q)) : (∑ x ∈ T, genA x).2 = if Sum.inr true ∈ T then 1 else 0 := by
  have h : ∀ f : Ix q → ZMod 2, ∑ x ∈ T, f x = ∑ x, if x ∈ T then f x else 0 := fun f => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [Prod.snd_sum, h, Fintype.sum_sum_type, Fintype.sum_bool]
  simp [genA]

theorem parity (p a b : Prop) [Decidable p] [Decidable a] [Decidable b] :
    (if p then (1 : ZMod 2) else 0) + (if a then 1 else 0) + (if b then 1 else 0) = 0 ↔
      (p ↔ (a ∧ ¬ b ∨ ¬ a ∧ b)) := by
  by_cases hp : p <;> by_cases ha : a <;> by_cases hb : b <;> simp only [hp, ha, hb, if_true, if_false] <;> decide

def isJ0 : Ix q → Bool
  | Sum.inl p => decide (p.1 ≠ 2)
  | Sum.inr b => !b
/-- `K ∪ P₀`. -/
def J0 (q : ℕ) : Finset (Ix q) := Finset.univ.filter (fun x => isJ0 x = true)
def isJ1 : Ix q → Bool
  | Sum.inl p => decide (p.1 ≠ 1)
  | Sum.inr b => b
/-- `K ∪ P₁`. -/
def J1 (q : ℕ) : Finset (Ix q) := Finset.univ.filter (fun x => isJ1 x = true)
def isJ2 : Ix q → Bool
  | Sum.inl p => decide (p.1 ≠ 0)
  | Sum.inr _ => true
/-- `P₀ ∪ P₁`. -/
def J2 (q : ℕ) : Finset (Ix q) := Finset.univ.filter (fun x => isJ2 x = true)
theorem mem_J0 (x : Ix q) : x ∈ J0 q ↔ x.elim (fun p => p.1 ≠ 2) (fun b => b = false) := by
  rcases x with p | b <;> simp [J0, isJ0]
theorem mem_J1 (x : Ix q) : x ∈ J1 q ↔ x.elim (fun p => p.1 ≠ 1) (fun b => b = true) := by
  rcases x with p | b <;> simp [J1, isJ1]
theorem mem_J2 (x : Ix q) : x ∈ J2 q ↔ x.elim (fun p => p.1 ≠ 0) (fun _ => True) := by
  rcases x with p | b <;> simp [J2, isJ2]
theorem card_J0 : (J0 q).card = 2 * q + 1 := by
  rw [J0, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  simp [isJ0]; omega
theorem card_J1 : (J1 q).card = 2 * q + 1 := by
  rw [J1, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  simp [isJ1]; omega
theorem card_J2 : (J2 q).card = 2 * q + 2 := by
  rw [J2, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  simp [isJ2]; omega

theorem sum_J0 : ∑ x ∈ J0 q, genA x = (0, 0) := by
  apply Prod.ext
  · funext ⟨a, i⟩
    rw [coord1]
    show _ = (0 : ZMod 2)
    rw [parity]
    simp [mem_J0]
  · rw [coord2]; simp [mem_J0]

theorem sum_J1 : ∑ x ∈ J1 q, genA x = (0, 1) := by
  apply Prod.ext
  · funext ⟨a, i⟩
    rw [coord1]
    show _ = (0 : ZMod 2)
    rw [parity]
    simp [mem_J1]
  · rw [coord2]; simp [mem_J1]

/-- The non-empty sets of indices with a constant sum: `K ∪ P₀`, `K ∪ P₁`, `P₀ ∪ P₁`. -/
theorem const_sums (T : Finset (Ix q)) (hT : T.Nonempty) (j : ZMod 2) (h : ∑ x ∈ T, genA x = (0, j)) :
    T = J0 q ∨ T = J1 q ∨ T = J2 q := by
  have h1 : ∀ a i, (Sum.inl (a, i) ∈ T ↔ ((Sum.inr false ∈ T ∧ a ≠ 2) ∧ ¬ (Sum.inr true ∈ T ∧ a ≠ 1) ∨
      ¬ (Sum.inr false ∈ T ∧ a ≠ 2) ∧ (Sum.inr true ∈ T ∧ a ≠ 1))) := by
    intro a i
    rw [← parity, ← coord1, h]
    rfl
  by_cases ha : (Sum.inr false : Ix q) ∈ T <;> by_cases hb : (Sum.inr true : Ix q) ∈ T <;>
    simp only [ha, hb, true_and, false_and, not_false_eq_true, and_true, not_true_eq_false, or_false,
      false_or, and_false] at h1
  · right; right
    ext x
    rw [mem_J2]
    rcases x with ⟨a, i⟩ | (_ | _)
    · rw [h1]
      show _ ↔ a ≠ 0
      revert a; decide
    · simp [ha]
    · simp [hb]
  · left
    ext x
    rw [mem_J0]
    rcases x with ⟨a, i⟩ | (_ | _)
    · rw [h1]; rfl
    · simp [ha]
    · simp [hb]
  · right; left
    ext x
    rw [mem_J1]
    rcases x with ⟨a, i⟩ | (_ | _)
    · rw [h1]; rfl
    · simp [ha]
    · simp [hb]
  · exfalso
    obtain ⟨x, hx⟩ := hT
    rcases x with ⟨a, i⟩ | (_ | _)
    · exact (h1 a i).1 hx
    · exact ha hx
    · exact hb hx

theorem genA_inj (hq : 1 ≤ q) : Function.Injective (genA (q := q)) := by
  intro x y hxy
  by_contra hne
  have h : ∑ z ∈ ({x, y} : Finset (Ix q)), genA z = (0, 0) := by
    rw [Finset.sum_pair hne, hxy]
    exact aff_add_self _
  have hc : ({x, y} : Finset (Ix q)).card = 2 := Finset.card_pair hne
  rcases const_sums _ (Finset.insert_nonempty _ _) _ h with h1 | h1 | h1
  · rw [h1, card_J0] at hc; omega
  · rw [h1, card_J1] at hc; omega
  · rw [h1, card_J2] at hc; omega

/-- The hyperplanes `K ∪ P₀ ∪ P₁`. -/
def gen (hq : 1 ≤ q) : Ix q ↪ H (Co q) :=
  ⟨fun x => ⟨genA x, genA_ne hq x⟩, fun _ _ h => genA_inj hq (congrArg Subtype.val h)⟩

theorem con_gen (hq : 1 ≤ q) (T : Finset (Ix q)) (j : ZMod 2) :
    Con j (T.map (gen hq)) ↔ ∑ x ∈ T, genA x = (0, j) := by
  unfold Con; rw [Finset.sum_map]; rfl

def WW (hq : 1 ≤ q) : Finset (H (Co q)) := Finset.univ.map (gen hq)
def N0 (hq : 1 ≤ q) : Finset (H (Co q)) := (J0 q).map (gen hq)
def N1 (hq : 1 ≤ q) : Finset (H (Co q)) := (J1 q).map (gen hq)

theorem card_WW (hq : 1 ≤ q) : (WW hq).card = 3 * q + 2 := by simp [WW]

theorem con_WW (hq : 1 ≤ q) {S : Finset (H (Co q))} (hS : S ⊆ WW hq) (hne : S.Nonempty) {j : ZMod 2}
    (h : Con j S) : 2 * q + 1 ≤ S.card ∧ (S.card = 2 * q + 1 → S = N0 hq ∨ S = N1 hq) := by
  obtain ⟨T, _, rfl⟩ := Finset.subset_map_iff.1 hS
  rw [con_gen] at h
  rw [Finset.card_map]
  rcases const_sums T (Finset.map_nonempty.1 hne) j h with rfl | rfl | rfl
  · exact ⟨card_J0.ge, fun _ => Or.inl rfl⟩
  · exact ⟨card_J1.ge, fun _ => Or.inr rfl⟩
  · rw [card_J2]; exact ⟨by omega, fun h => by omega⟩

end explicit

/-! ## Down-sets of `X + W` -/
section down
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem mem_down {m n : ℕ} (hm : 2 ≤ m) (hn : n = Nat.card (Pts ι) + Nat.card (H ι) + m) (W : Set (H ι))
    (p : Unlabelled) : p ∈ downsets n (XM W) ↔
      ∃ M : Finset (H ι), (M : Set (H ι)) ⊆ W ∧ M.card = m ∧ p = cls (XM (M : Set (H ι))) := by
  rw [mem_downsets_sub _ shape_univ_lower]
  constructor
  · rintro ⟨D, hDW, hD, hDn, rfl⟩
    obtain ⟨A, T, rfl, hAT⟩ := shape_of hD (by omega)
    rw [ncard_shape] at hDn
    have hA := ncard_le_ncard (subset_univ A)
    rw [ncard_univ] at hA
    have hAu : A = univ := by
      by_contra hne
      obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem A).1 hne
      have hT : T ⊆ {y} := fun v hv => by
        by_contra h; exact hy (hAT v hv y h)
      have := ncard_le_ncard hT
      rw [ncard_singleton] at this
      omega
    subst hAu
    rw [ncard_univ] at hDn
    refine ⟨T.toFinite.toFinset, ?_, ?_, ?_⟩
    · intro v hv
      have hv' : v ∈ T := by simpa using hv
      exact hDW (show top v ∈ shape _ _ univ T from hv')
    · rw [← ncard_eq_toFinset_card T]; omega
    · rw [Set.Finite.coe_toFinset]
  · rintro ⟨M, hMW, hM, rfl⟩
    exact ⟨_, shape_mono subset_rfl hMW, shape_univ_lower,
      by rw [ncard_shape, ncard_univ, ncard_coe_finset, hM, hn], rfl⟩

/-- `iso_inv` for finite sets. -/
theorem iso_fin {M M' : Finset (H ι)} (h : cls (XM (M : Set (H ι))) = cls (XM (M' : Set (H ι)))) :
    ∃ ρ : H ι ≃ H ι, M.map ρ.toEmbedding = M' ∧ ∀ j S, Con j S ↔ Con j (S.map ρ.toEmbedding) := by
  obtain ⟨ρ, h1, h2, h3⟩ := iso_inv (cls_eq.1 h)
  refine ⟨ρ, ?_, h3⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    exact h1 x hx
  · intro hy
    obtain ⟨x, hx, rfl⟩ := h2 hy
    exact Finset.mem_map.2 ⟨x, hx, rfl⟩

end down

section main
variable {q : ℕ}

theorem two_le_m (hq : 1 ≤ q) : 2 ≤ 2 * q + 1 := by omega

/-- The level: `|X| + m`. -/
theorem level (hq : 1 ≤ q) :
    3 * 8 ^ q + 2 * q - 1 = Nat.card (Pts (Co q)) + Nat.card (H (Co q)) + (2 * q + 1) := by
  have h1 := cardPts (ι := Co q)
  have h2 := cardH (ι := Co q)
  have h3 : Fintype.card (Co q) = 3 * q := by simp [Co]
  rw [h3, pow_mul, show (2 : ℕ) ^ 3 = 8 from rfl] at h1 h2
  have : 1 ≤ 8 ^ q := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- The node of Theorem 2: the `n`-down-sets of `Q = X + (K ∪ P₀ ∪ P₁)`. -/
def Gam (hq : 1 ≤ q) : Set Unlabelled := downsets (3 * 8 ^ q + 2 * q - 1) (XM (WW hq : Set (H (Co q))))

theorem con0 (hq : 1 ≤ q) : Con 0 (N0 hq) := (con_gen hq _ _).2 sum_J0
theorem con1 (hq : 1 ≤ q) : Con 1 (N1 hq) := (con_gen hq _ _).2 sum_J1

theorem Gam_mem (hq : 1 ≤ q) (p : Unlabelled) : p ∈ Gam hq ↔
    ∃ M ⊆ WW hq, M.card = 2 * q + 1 ∧ p = cls (XM (M : Set (H (Co q)))) := by
  unfold Gam
  rw [mem_down (two_le_m hq) (level hq)]
  simp only [Finset.coe_subset]

theorem N0_mem (hq : 1 ≤ q) : cls (XM (N0 hq : Set (H (Co q)))) ∈ Gam hq :=
  (Gam_mem hq _).2 ⟨N0 hq, Finset.map_subset_map.2 (Finset.subset_univ _), by rw [N0, Finset.card_map, card_J0], rfl⟩
theorem N1_mem (hq : 1 ≤ q) : cls (XM (N1 hq : Set (H (Co q)))) ∈ Gam hq :=
  (Gam_mem hq _).2 ⟨N1 hq, Finset.map_subset_map.2 (Finset.subset_univ _), by rw [N1, Finset.card_map, card_J1], rfl⟩

theorem Gam_ncard (hq : 1 ≤ q) : (Gam hq).ncard = 3 := by
  -- an independent set in `K ∪ K₀ ∪ K₁`
  obtain ⟨T, hT, hTc⟩ : ∃ T ⊆ (Finset.univ : Finset (Co q)).map (Function.Embedding.inl (β := Bool)),
      T.card = 2 * q + 1 := Finset.exists_subset_card_eq (by simp; omega)
  have hTr : ∀ b, Sum.inr b ∉ T := fun b hb => by simpa using hT hb
  have hind : ∀ M ⊆ WW hq, M.card = 2 * q + 1 → M ≠ N0 hq → M ≠ N1 hq → Ind M := by
    intro M hM hMc h0 h1 S hS hSn j hj
    obtain ⟨h2, h3⟩ := con_WW hq (hS.trans hM) hSn hj
    have h4 : S = M := Finset.eq_of_subset_of_card_le hS (by omega)
    subst h4
    rcases h3 hMc with h | h
    · exact h0 h
    · exact h1 h
  have hN2s : T.map (gen hq) ⊆ WW hq := Finset.map_subset_map.2 (Finset.subset_univ _)
  have hN2c : (T.map (gen hq)).card = 2 * q + 1 := by rw [Finset.card_map, hTc]
  have hN2 : Ind (T.map (gen hq)) := by
    refine hind _ hN2s hN2c ?_ ?_
    · intro h
      have h1 := Finset.map_injective _ h
      exact hTr false (h1 ▸ (mem_J0 _).2 rfl)
    · intro h
      have h1 := Finset.map_injective _ h
      exact hTr true (h1 ▸ (mem_J1 _).2 rfl)
  have hsplit : ∀ {M M' : Finset (H (Co q))} {j}, cls (XM (M : Set (H (Co q)))) = cls (XM (M' : Set (H (Co q)))) →
      Con j M → Con j M' := by
    intro M M' j h hc
    obtain ⟨ρ, h1, h2⟩ := iso_fin h
    rw [← h1]; exact (h2 j M).1 hc
  have hne : ∀ {M : Finset (H (Co q))}, M.card = 2 * q + 1 → M.Nonempty := fun h =>
    Finset.card_pos.1 (by omega)
  rw [ncard_eq_three]
  refine ⟨cls (XM (N0 hq : Set (H (Co q)))), cls (XM (N1 hq : Set (H (Co q)))),
    cls (XM (T.map (gen hq) : Set (H (Co q)))), ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 : Con 0 (N1 hq) := hsplit h (con0 hq)
    have h2 := congrArg Prod.snd (h1.symm.trans (con1 hq))
    simp at h2
  · intro h
    exact hN2 _ subset_rfl (hne hN2c) 0 (hsplit h (con0 hq))
  · intro h
    exact hN2 _ subset_rfl (hne hN2c) 1 (hsplit h (con1 hq))
  · ext p
    constructor
    · intro hp
      obtain ⟨M, hM, hMc, rfl⟩ := (Gam_mem hq p).1 hp
      by_cases h0 : M = N0 hq
      · left; rw [h0]
      · by_cases h1 : M = N1 hq
        · right; left; rw [h1]
        · right; right
          exact cls_eq.2 ((hind M hM hMc h0 h1).iso hN2 (by rw [hMc, hN2c]))
    · rintro (rfl | rfl | rfl)
      · exact N0_mem hq
      · exact N1_mem hq
      · exact (Gam_mem hq _).2 ⟨_, hN2s, hN2c, rfl⟩

/-- If `X + W` has the same `n`-down-sets then `W` has at least `3q + 2 = 3r - 1` elements. -/
theorem W_large (hq : 1 ≤ q) (W : Set (H (Co q)))
    (h : downsets (3 * 8 ^ q + 2 * q - 1) (XM W) = Gam hq) : 3 * q + 2 ≤ W.ncard := by
  classical
  have hW : ∀ p, p ∈ Gam hq ↔ ∃ M : Finset (H (Co q)), (M : Set (H (Co q))) ⊆ W ∧ M.card = 2 * q + 1 ∧
      p = cls (XM (M : Set (H (Co q)))) := fun p => by
    rw [← h, mem_down (two_le_m hq) (level hq)]
  obtain ⟨A0, hA0, hA0c, hA0i⟩ := (hW _).1 (N0_mem hq)
  obtain ⟨A1, hA1, hA1c, hA1i⟩ := (hW _).1 (N1_mem hq)
  have hc0 : Con 0 A0 := by
    obtain ⟨ρ, h1, h2⟩ := iso_fin hA0i
    rw [← h1]; exact (h2 _ _).1 (con0 hq)
  have hc1 : Con 1 A1 := by
    obtain ⟨ρ, h1, h2⟩ := iso_fin hA1i
    rw [← h1]; exact (h2 _ _).1 (con1 hq)
  have hdis : Disjoint (A0 \ A1) (A1 \ A0) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.1 hx').2 (Finset.mem_sdiff.1 hx).1
  have hS1 : Con 1 (A0 \ A1 ∪ A1 \ A0) := by
    unfold Con at *
    have e0 : ∑ ℓ ∈ A0 ∩ A1, ℓ.1 + ∑ ℓ ∈ A0 \ A1, ℓ.1 = (0, 0) := by
      rw [← hc0]; exact Finset.sum_inter_add_sum_sdiff A0 A1 _
    have e1 : ∑ ℓ ∈ A0 ∩ A1, ℓ.1 + ∑ ℓ ∈ A1 \ A0, ℓ.1 = (0, 1) := by
      rw [← hc1, Finset.inter_comm]; exact Finset.sum_inter_add_sum_sdiff A1 A0 _
    rw [Finset.sum_union hdis]
    have e2 : ∀ a b c : Aff (Co q), a + b = (0, 0) → a + c = (0, 1) → b + c = (0, 1) := by
      intro a b c h1 h2
      have h3 : a + a = 0 := aff_add_self a
      calc b + c = (a + a) + (b + c) := by rw [h3, zero_add]
        _ = (a + b) + (a + c) := by abel
        _ = (0, 1) := by rw [h1, h2]; simp
    exact e2 _ _ _ e0 e1
  have hSne : (A0 \ A1 ∪ A1 \ A0).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0; rw [h0] at hS1; exact Con_empty hS1
  have i0 := Finset.card_sdiff_add_card_inter A0 A1
  have i1 := Finset.card_sdiff_add_card_inter A1 A0
  rw [Finset.inter_comm A1 A0] at i1
  have i2 := Finset.card_union_add_card_inter A0 A1
  have i3 := Finset.card_union_eq_card_add_card.2 hdis
  have hAW : ((A0 ∪ A1 : Finset (H (Co q))) : Set (H (Co q))) ⊆ W := by
    rw [Finset.coe_union]; exact union_subset hA0 hA1
  have hd : q + 1 ≤ (A1 \ A0).card := by
    by_contra hlt
    obtain ⟨M, hM1, hM2, hM3⟩ := Finset.exists_subsuperset_card_eq (s := A0 \ A1 ∪ A1 \ A0) (t := A0 ∪ A1)
      (n := 2 * q + 1)
      (Finset.union_subset (Finset.sdiff_subset.trans Finset.subset_union_left)
        (Finset.sdiff_subset.trans Finset.subset_union_right)) (by omega) (by omega)
    have hM4 := (hW (cls (XM (M : Set (H (Co q)))))).2 ⟨M, (Finset.coe_subset.2 hM2).trans hAW, hM3, rfl⟩
    obtain ⟨M', hM', _, hi⟩ := (Gam_mem hq _).1 hM4
    obtain ⟨ρ, h1, h2⟩ := iso_fin hi
    have h3 := (con_WW hq (S := (A0 \ A1 ∪ A1 \ A0).map ρ.toEmbedding)
      (((Finset.map_subset_map.2 hM1).trans h1.subset).trans hM') (hSne.map) ((h2 _ _).1 hS1)).1
    rw [Finset.card_map] at h3
    omega
  have := ncard_le_ncard hAW
  rw [ncard_coe_finset] at this
  omega

theorem Gam_smallest (hq : 1 ≤ q) (Q : FinOrder) (h : IsWitness (3 * 8 ^ q + 2 * q - 1) (Gam hq) Q) :
    3 * 8 ^ q + 2 * q - 1 + (q + 1) ≤ Nat.card Q.carrier := by
  obtain ⟨W, h1, h2⟩ := reduction (fullH (ι := Co q))
    (fun v w hvw => ((hvw w).2 rfl : v = w))
    (fun π ρ _ w => ⟨ρ.symm w, fun y => (Equiv.symm_apply_eq ρ).symm⟩)
    (two_le_m hq) (level hq) (WW hq : Set (H (Co q))) (by rw [ncard_coe_finset, card_WW]; omega) h
  have h3 := W_large hq W h1
  have h4 := level hq
  omega

/-- Theorem 2 with `q = r - 1`. -/
theorem theorem2' (hq : 1 ≤ q) : IsNode 3 (3 * 8 ^ q + 2 * q - 1) (Gam hq) ∧
    witnessSize (3 * 8 ^ q + 2 * q - 1) (Gam hq) = 3 * 8 ^ q + 2 * q - 1 + (q + 1) := by
  have hw : IsWitness (3 * 8 ^ q + 2 * q - 1) (Gam hq) ⟨XM (WW hq : Set (H (Co q)))⟩ := rfl
  refine ⟨⟨Gam_ncard hq, _, hw⟩, witnessSize_eq ⟨_, hw, ?_⟩ (Gam_smallest hq)⟩
  show (XM (WW hq : Set (H (Co q)))).ncard = _
  rw [ncard_shape, ncard_univ, ncard_coe_finset, card_WW]
  have h4 := level hq
  omega

end main
end Covtree
