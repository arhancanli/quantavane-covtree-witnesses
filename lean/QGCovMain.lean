import QGCovBot
import QGCovSmall
import QGCovThm2
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The main statements

`IsNode k n Γ`: `Γ` is a set of `k` unlabelled orders and is exactly the set of `n`-down-sets of some finite order.
`witnessSize n Γ`: the number of elements of a smallest witness of `Γ`, `w(Γ)` in the paper.
-/

namespace Covtree

/-- **Theorem 1**, both sentences: at every level `n ≥ 135` there is a node with three elements whose smallest
witness has exactly `n + 4` elements (for `n = 135`: 139). -/
theorem theorem1_all (n : ℕ) (hn : 135 ≤ n) : ∃ Γ, IsNode 3 n Γ ∧ witnessSize n Γ = n + 4 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨Γ, h1, h2⟩ := raise (by norm_num) (by norm_num) theorem1.1 d
  exact ⟨Γ, h1, by rw [h2, theorem1.2]; omega⟩

/-- The suspected bound `n + 3` fails at every level `n ≥ 135`. -/
theorem no_bound_three (n : ℕ) (hn : 135 ≤ n) :
    ∃ Γ, IsNode 3 n Γ ∧ ∀ Q : FinOrder, IsWitness n Γ Q → n + 3 < Nat.card Q.carrier := by
  obtain ⟨Γ, h1, h2⟩ := theorem1_all n hn
  refine ⟨Γ, h1, fun Q hQ => ?_⟩
  have := witnessSize_le hQ
  omega

/-- **Theorem 2**, first sentence. -/
theorem theorem2 (r : ℕ) (hr : 2 ≤ r) : ∃ Γ, IsNode 3 (3 * 8 ^ (r - 1) + 2 * r - 3) Γ ∧
    witnessSize (3 * 8 ^ (r - 1) + 2 * r - 3) Γ = (3 * 8 ^ (r - 1) + 2 * r - 3) + r := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  have hq : 1 ≤ q := by omega
  have h : 3 * 8 ^ (q + 1 - 1) + 2 * (q + 1) - 3 = 3 * 8 ^ q + 2 * q - 1 := by
    rw [Nat.add_sub_cancel]; omega
  rw [h]
  exact ⟨Gam hq, theorem2' hq⟩

/-- **Theorem 2**, second sentence: no bound `n + c` with a constant `c` holds for three-element nodes. -/
theorem no_constant : ¬ ∃ c : ℕ, ∀ n Γ, IsNode 3 n Γ → witnessSize n Γ ≤ n + c := by
  rintro ⟨c, hc⟩
  obtain ⟨Γ, h1, h2⟩ := theorem2 (c + 2) (by omega)
  have := hc _ Γ h1
  omega

/-! ## Corollary: the largest excess `e₃(n)` -/

/-- The largest excess `w(Γ) - n` of a three-element node at level `n`. -/
noncomputable def e3 (n : ℕ) : ℕ := sSup {d | ∃ Γ, IsNode 3 n Γ ∧ witnessSize n Γ = n + d}

/-- There are finitely many unlabelled orders with `n` elements. -/
theorem finite_size (n : ℕ) : {p : Unlabelled | ∃ Q : FinOrder, Nat.card Q.carrier = n ∧ p = cls Q.carrier}.Finite := by
  haveI : Finite (PartialOrder (Fin n)) :=
    Finite.of_injective (fun i : PartialOrder (Fin n) => i.le) (fun i j h => PartialOrder.ext (fun a b => by
      show i.le a b ↔ j.le a b
      rw [show i.le = j.le from h]))
  refine (Set.finite_range (fun i : PartialOrder (Fin n) => @cls (Fin n) i _)).subset ?_
  rintro _ ⟨Q, hQ, rfl⟩
  let e : Q.carrier ≃ Fin n := Finite.equivFinOfCardEq hQ
  let i : PartialOrder (Fin n) := PartialOrder.lift e.symm e.symm.injective
  refine ⟨i, ?_⟩
  exact (@cls_eq (Fin n) Q.carrier i _ _ _).2 ⟨⟨e.symm, Iff.rfl⟩⟩

theorem e3_bdd (n : ℕ) : BddAbove {d | ∃ Γ, IsNode 3 n Γ ∧ witnessSize n Γ = n + d} := by
  apply Set.Finite.bddAbove
  refine (((finite_size n).finite_subsets).image (fun Γ => witnessSize n Γ - n)).subset ?_
  rintro d ⟨Γ, ⟨_, Q, hQ⟩, h⟩
  refine ⟨Γ, ?_, by show witnessSize n Γ - n = d; omega⟩
  intro p hp
  rw [← show downsets n Q.carrier = Γ from hQ] at hp
  obtain ⟨D, _, hD, rfl⟩ := hp
  exact ⟨⟨D⟩, hD, rfl⟩

theorem le_e3 {n d : ℕ} {Γ : Set Unlabelled} (h : IsNode 3 n Γ) (h' : witnessSize n Γ = n + d) : d ≤ e3 n :=
  le_csSup (e3_bdd n) ⟨Γ, h, h'⟩

/-- **Corollary**, first part: `e₃` is non-decreasing (levels start at 1). -/
theorem e3_mono (n : ℕ) (hn : 1 ≤ n) : e3 n ≤ e3 (n + 1) := by
  apply csSup_le'
  rintro d ⟨Γ, h, h'⟩
  obtain ⟨h1, h2⟩ := lemma_bottom (by norm_num) hn h
  exact le_e3 h1 (by omega)

theorem level_between (n : ℕ) (hn : 25 ≤ n) :
    ∃ q, 1 ≤ q ∧ 3 * 8 ^ q + 2 * q - 1 ≤ n ∧ n < 3 * 8 ^ (q + 1) + 2 * (q + 1) - 1 := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, le_rfl, by norm_num, by norm_num⟩
  | succ n _ ih =>
    obtain ⟨q, h1, h2, h3⟩ := ih
    by_cases h : n + 1 < 3 * 8 ^ (q + 1) + 2 * (q + 1) - 1
    · exact ⟨q, h1, by omega, h⟩
    · refine ⟨q + 1, by omega, by omega, ?_⟩
      have : 8 ^ (q + 1) ≤ 8 ^ (q + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega

/-- **Corollary**, lower bound: `(1/3) log₂ n - 1 < e₃(n)` for `n ≥ 25`. (The upper bound `(n+3)/2` in the paper is
the theorem of Gutzeit, Shaban, Yeats and Zalel; it is cited there and not proved here.) -/
theorem e3_lower (n : ℕ) (hn : 25 ≤ n) : Real.logb 2 n / 3 - 1 < e3 n := by
  obtain ⟨q, hq, h1, h2⟩ := level_between n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
  have hpos : 1 ≤ 8 ^ q := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨Γ, h3, h4⟩ := raise (by norm_num) (by omega) (theorem2' hq).1 d
  have h5 : q + 1 ≤ e3 (3 * 8 ^ q + 2 * q - 1 + d) := le_e3 h3 (by rw [h4, (theorem2' hq).2]; omega)
  have h6 : 3 * 8 ^ q + 2 * q - 1 + d < 2 ^ (3 * (q + 2)) := by
    have h7 : q < 8 ^ q := Nat.lt_pow_self (by norm_num)
    have h8 : 2 ^ (3 * (q + 2)) = 64 * 8 ^ q := by rw [pow_mul, pow_add]; norm_num; ring
    have h9 : 8 ^ (q + 1) = 8 * 8 ^ q := by rw [pow_succ]; ring
    omega
  generalize 3 * 8 ^ q + 2 * q - 1 + d = N at *
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h7 : Real.logb 2 N < 3 * (q + 2) := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hN]
    have : ((2 : ℝ) ^ ((3 : ℝ) * (q + 2))) = ((2 ^ (3 * (q + 2)) : ℕ) : ℝ) := by
      rw [show ((3 : ℝ) * (q + 2)) = ((3 * (q + 2) : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      push_cast; ring
    rw [this]
    exact_mod_cast h6
  have h8 : ((q + 1 : ℕ) : ℝ) ≤ e3 N := by exact_mod_cast h5
  push_cast at h8
  linarith

end Covtree

#print axioms Covtree.lemma_bottom
#print axioms Covtree.low_subset
#print axioms Covtree.lemma_iso
#print axioms Covtree.theorem1
#print axioms Covtree.theorem1_all
#print axioms Covtree.no_bound_three
#print axioms Covtree.theorem2
#print axioms Covtree.no_constant
#print axioms Covtree.e3_mono
#print axioms Covtree.e3_lower
