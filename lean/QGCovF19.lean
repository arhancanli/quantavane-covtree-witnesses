import QGCovDef

/-!
# The block system on 19 points: the finite checks of Section 5 of the paper

Points: `Fin 19` (integers mod 19). Blocks: `(c, j)`, `c : Fin 19`, `j : Fin 6`; the block `(c, j)` is the
translate by `c` of the `j`-th base block. Base blocks 0, 1, 2 have four points, `c` is the centre;
base blocks 3, 4, 5 have three points. These are the 114 blocks of the paper.
All checks run in the kernel (`decide +kernel`); they are small because everything is translated to centre 0.
-/

namespace Covtree.F19

/-- `B j x`: the point `x` lies in the `j`-th base block. The table is one number read bit by bit. -/
def B (j : Fin 6) (x : Fin 19) : Bool := Nat.testBit 1663177723370251442703167054678147 (19 * j.val + x.val)

abbrev Bk := Fin 19 × Fin 6

/-- The point `v` lies in the block `y`. -/
def mem (v : Fin 19) (y : Bk) : Prop := B y.2 (v - y.1) = true

instance (v : Fin 19) (y : Bk) : Decidable (mem v y) := inferInstanceAs (Decidable (B y.2 (v - y.1) = true))

/-- The base blocks written out. -/
theorem base_blocks : ∀ x : Fin 19,
    (B 0 x = true ↔ x = 0 ∨ x = 1 ∨ x = 7 ∨ x = 11) ∧ (B 1 x = true ↔ x = 0 ∨ x = 4 ∨ x = 9 ∨ x = 6) ∧
    (B 2 x = true ↔ x = 0 ∨ x = 5 ∨ x = 16 ∨ x = 17) ∧ (B 3 x = true ↔ x = 2 ∨ x = 3 ∨ x = 14) ∧
    (B 4 x = true ↔ x = 8 ∨ x = 12 ∨ x = 18) ∧ (B 5 x = true ↔ x = 10 ∨ x = 13 ∨ x = 15) := by
  decide +kernel

theorem hB' : ∀ c : Fin 19, ∀ j : Fin 6, ∃ p, mem p (c, j) := by decide +kernel
theorem hT' : ∀ v : Fin 19, ∃ p : Fin 19, ∃ c : Fin 19, ∃ j : Fin 6, mem p (c, j) ∧ ¬ mem v (c, j) := by
  decide +kernel
theorem sep' : ∀ v w : Fin 19, v ≠ w →
    (∃ c, mem v (c, 0) ∧ ¬ mem w (c, 0)) ∧ ∃ c, mem v (c, 1) ∧ ¬ mem w (c, 1) := by decide +kernel
theorem degree : ∀ v : Fin 19, (Finset.univ.filter (fun y : Bk => mem v y)).card = 21 := by decide +kernel
theorem size' : ∀ c : Fin 19, ∀ j : Fin 6,
    (Finset.univ.filter (fun v => mem v (c, j))).card = if j.val < 3 then 4 else 3 := by decide +kernel
theorem inter' : ∀ j j' : Fin 6, ∀ d : Fin 19, ((0 : Fin 19), j) ≠ (d, j') →
    (Finset.univ.filter (fun x => mem x (0, j) ∧ mem x (d, j'))).card ≤ 3 := by decide +kernel

/-- The six points `W0 = {1,7,11} ∪ {2,3,14}`. -/
def W0 : Finset (Fin 19) := {1, 7, 11, 2, 3, 14}

/-- Check (ii): only two blocks meet `W0` in three or more points. -/
theorem check_ii : ∀ c : Fin 19, ∀ j : Fin 6, (c, j) ≠ ((0 : Fin 19), (0 : Fin 6)) →
    (c, j) ≠ ((0 : Fin 19), (3 : Fin 6)) →
    (Finset.univ.filter (fun v => mem v (c, j) ∧ v ∈ W0)).card ≤ 2 := by decide +kernel
theorem check_ii_A : ∀ v : Fin 19, (mem v (0, 0) ∧ v ∈ W0) ↔ (mem v (0, 0) ∧ v ≠ 0) := by decide +kernel
theorem check_ii_C : ∀ v : Fin 19, (mem v (0, 3) ∧ v ∈ W0) ↔ mem v (0, 3) := by decide +kernel

/-! ## Translations and multiplication by squares -/

theorem sub_tr : ∀ x c c' : Fin 19, (x + c) - c' = x - (c' - c) := by decide +kernel
theorem sub_add : ∀ x y b : Fin 19, (x + b) - (y + b) = x - y := by decide +kernel

theorem mem_add (x c c' : Fin 19) (j : Fin 6) : mem (x + c) (c', j) ↔ mem x (c' - c, j) := by
  unfold mem; rw [sub_tr]

theorem mem_add0 (x c : Fin 19) (j : Fin 6) : mem (x + c) (c, j) ↔ mem x (0, j) := by
  rw [mem_add, show c - c = 0 by revert c; decide +kernel]

/-- The nine squares `4^i`. -/
def sq (i : Fin 9) : Fin 19 := Fin.ofNat 19 (4 ^ i.val)
/-- Multiplication by `4^i` permutes the base blocks cyclically inside `0,1,2` and inside `3,4,5`. -/
def pm (i : Fin 9) (j : Fin 6) : Fin 6 :=
  Fin.ofNat 6 (if j.val < 3 then (j.val + i.val) % 3 else 3 + (j.val + i.val) % 3)

theorem mul_check : ∀ i : Fin 9, ∀ j : Fin 6, ∀ x : Fin 19, B (pm i j) (sq i * x) = B j x := by decide +kernel
theorem mul_sub' : ∀ i : Fin 9, ∀ v c : Fin 19, sq i * v - sq i * c = sq i * (v - c) := by decide +kernel
theorem mul_inj : ∀ i : Fin 9, ∀ v c : Fin 19, sq i * v = sq i * c → v = c := by decide +kernel
theorem pm_inj : ∀ i : Fin 9, ∀ j j' : Fin 6, pm i j = pm i j' → j = j' := by decide +kernel
/-- The maps `x ↦ 4^i x + b` are transitive on unordered pairs. -/
theorem pairs : ∀ v w : Fin 19, v ≠ w → ∃ i : Fin 9, ∃ b : Fin 19,
    (sq i * v + b = 1 ∧ sq i * w + b = 7) ∨ (sq i * v + b = 7 ∧ sq i * w + b = 1) := by decide +kernel

/-- The affine map `x ↦ 4^i x + b` as a permutation of the points and of the blocks. -/
theorem affine (i : Fin 9) (b : Fin 19) : ∃ (π : Fin 19 ≃ Fin 19) (ρ : Bk ≃ Bk),
    (∀ v, π v = sq i * v + b) ∧ ∀ v y, mem v y ↔ mem (π v) (ρ y) := by
  have h1 : Function.Injective (fun v : Fin 19 => sq i * v + b) := fun v w h => mul_inj i v w (add_right_cancel h)
  have h2 : Function.Injective (fun y : Bk => ((sq i * y.1 + b, pm i y.2) : Bk)) := by
    rintro ⟨c, j⟩ ⟨c', j'⟩ h
    have h3 : sq i * c + b = sq i * c' + b := congrArg Prod.fst h
    have h4 : pm i j = pm i j' := congrArg Prod.snd h
    rw [mul_inj i c c' (add_right_cancel h3), pm_inj i j j' h4]
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 h1),
    Equiv.ofBijective _ (Finite.injective_iff_bijective.1 h2), fun v => rfl, ?_⟩
  rintro v ⟨c, j⟩
  show B j (v - c) = true ↔ B (pm i j) ((sq i * v + b) - (sq i * c + b)) = true
  rw [sub_add, mul_sub', mul_check]

theorem translation (b : Fin 19) : ∃ (π : Fin 19 ≃ Fin 19) (ρ : Bk ≃ Bk),
    (∀ v, π v = v + b) ∧ (∀ y, ρ y = (y.1 + b, y.2)) ∧ ∀ v y, mem v y ↔ mem (π v) (ρ y) := by
  refine ⟨Equiv.addRight b, (Equiv.addRight b).prodCongr (Equiv.refl _), fun v => rfl, fun y => rfl, ?_⟩
  rintro v ⟨c, j⟩
  show B j (v - c) = true ↔ B j ((v + b) - (c + b)) = true
  rw [sub_add]

/-! ## The centre of a four-block can be recognised -/

def three (y : Bk) : Prop := (Finset.univ.filter (fun v => mem v y)).card = 3

theorem three_iff (y : Bk) : three y ↔ 3 ≤ y.2.val := by
  obtain ⟨c, j⟩ := y
  unfold three
  rw [size']
  show _ ↔ 3 ≤ j.val
  split <;> omega

/-- There is a three-block all of whose points are third points: they lie on a three-block with `s` and another
point `a` of `S`. -/
def Centre (S : Bk) (s : Fin 19) : Prop :=
  ∃ y, three y ∧ ∀ z, mem z y → z ≠ s ∧ ∃ T, three T ∧ mem s T ∧ mem z T ∧ ∃ a, mem a T ∧ mem a S ∧ a ≠ s ∧ z ≠ a

theorem Centre.map {π : Fin 19 ≃ Fin 19} {ρ : Bk ≃ Bk} (h : ∀ v y, mem v y ↔ mem (π v) (ρ y))
    {S : Bk} {s : Fin 19} (hS : Centre S s) : Centre (ρ S) (π s) := by
  have h3 : ∀ y, three y → three (ρ y) := by
    intro y hy
    unfold three at *
    rw [← hy]
    exact (Finset.card_bijective π π.bijective (by intro i; simp [h i y])).symm
  obtain ⟨y, hy, hz⟩ := hS
  refine ⟨ρ y, h3 y hy, fun z' hz' => ?_⟩
  obtain ⟨z, rfl⟩ := π.surjective z'
  obtain ⟨h1, T, hT, hsT, hzT, a, ha, haS, has, hza⟩ := hz z ((h z y).2 hz')
  exact ⟨π.injective.ne h1, ρ T, h3 T hT, (h _ _).1 hsT, (h _ _).1 hzT, π a, (h _ _).1 ha, (h _ _).1 haS,
    π.injective.ne has, π.injective.ne hza⟩

theorem centre_yes' : ∀ z : Fin 19, mem z (0, 4) → z ≠ 0 ∧ ∃ j : Fin 6, 3 ≤ j.val ∧ ∃ c : Fin 19,
    mem 0 (c, j) ∧ mem z (c, j) ∧ ∃ a, mem a (c, j) ∧ mem a (0, 0) ∧ a ≠ 0 ∧ z ≠ a := by decide +kernel

theorem centre_yes : Centre (0, 0) 0 := by
  refine ⟨(0, 4), (three_iff _).2 (by decide), fun z hz => ?_⟩
  obtain ⟨h1, j, hj, c, h2⟩ := centre_yes' z hz
  exact ⟨h1, (c, j), (three_iff _).2 hj, h2⟩

theorem centre_no' : ∀ j : Fin 6, j.val < 3 → ∀ s : Fin 19, mem s (0, j) → s ≠ 0 →
    ∀ j' : Fin 6, 3 ≤ j'.val → ∀ c : Fin 19, ∃ z, mem z (c, j') ∧
      ¬ (z ≠ s ∧ ∃ j2 : Fin 6, 3 ≤ j2.val ∧ ∃ c2 : Fin 19, mem s (c2, j2) ∧ mem z (c2, j2) ∧
        ∃ a, mem a (c2, j2) ∧ mem a (0, j) ∧ a ≠ s ∧ z ≠ a) := by decide +kernel

theorem centre_no (S : Bk) (hS : S.2.val < 3) (s : Fin 19) (hs : mem s S) (h : Centre S s) : s = S.1 := by
  obtain ⟨c, j⟩ := S
  obtain ⟨π, ρ, hπ, hρ, hm⟩ := translation (0 - c)
  have h0 : ∀ c : Fin 19, c + (0 - c) = 0 := by decide +kernel
  have h1 := h.map hm
  rw [hρ, show ((c, j) : Bk).1 + (0 - c) = 0 from h0 c] at h1
  have h2 := (hm _ _).1 hs
  rw [hρ, show ((c, j) : Bk).1 + (0 - c) = 0 from h0 c] at h2
  by_contra hne
  have h3 : π s ≠ 0 := by
    intro h
    rw [hπ] at h
    exact hne (add_right_cancel (h.trans (h0 c).symm))
  obtain ⟨⟨c', j'⟩, hy, hz⟩ := h1
  obtain ⟨z, hz1, hz2⟩ := centre_no' j hS (π s) h2 h3 j' ((three_iff _).1 hy) c'
  apply hz2
  obtain ⟨h4, ⟨c2, j2⟩, hT, h5⟩ := hz z hz1
  exact ⟨h4, j2, (three_iff _).1 hT, c2, h5⟩

/-! ## Check (i) -/

theorem check_i' : ∀ j : Fin 6, j.val < 3 → ∀ j' : Fin 6, 3 ≤ j'.val → ∀ d : Fin 19,
    6 ≤ (Finset.univ.filter (fun x => (mem x (0, j) ∧ x ≠ 0) ∨ mem x (d, j'))).card ∨
    ∃ k : Fin 6, k.val < 3 ∧ ∃ e a : Fin 19, mem a (e, k) ∧ a ≠ e ∧
      ∀ x, mem x (e, k) → x = a ∨ (mem x (0, j) ∧ x ≠ 0) ∨ mem x (d, j') := by decide +kernel

/-- **Check (i).** A set `W` that contains the A-triangle of the four-block `S` and the three-block `S'` has at
least six points or contains a bad triple: a four-block without a point `a` that is not its centre. -/
theorem check_i (W : Set (Fin 19)) (S S' : Bk) (hS : S.2.val < 3) (hS' : 3 ≤ S'.2.val)
    (h1 : ∀ v, mem v S → v ≠ S.1 → v ∈ W) (h2 : ∀ v, mem v S' → v ∈ W) :
    6 ≤ W.ncard ∨ ∃ (R : Bk) (a : Fin 19), R.2.val < 3 ∧ mem a R ∧ a ≠ R.1 ∧ ∀ v, mem v R → v ≠ a → v ∈ W := by
  obtain ⟨c, j⟩ := S
  obtain ⟨c', j'⟩ := S'
  have hsub : ∀ x, (mem x (0, j) ∧ x ≠ 0) ∨ mem x (c' - c, j') → x + c ∈ W := by
    rintro x (⟨hx, hx0⟩ | hx)
    · refine h1 _ ((mem_add0 x c j).2 hx) (fun h => hx0 ?_)
      have : ∀ x c : Fin 19, x + c = c → x = 0 := by decide +kernel
      exact this x c h
    · exact h2 _ ((mem_add x c c' j').2 hx)
  rcases check_i' j hS j' hS' (c' - c) with h | ⟨k, hk, e, a, ha, hae, hx⟩
  · left
    refine h.trans ?_
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (add_left_injective c)]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨x, hx, rfl⟩
    exact hsub x (by simpa using hx)
  · right
    obtain ⟨π, ρ, hπ, hρ, hm⟩ := translation c
    refine ⟨ρ (e, k), π a, by rw [hρ]; exact hk, (hm _ _).1 ha, ?_, ?_⟩
    · rw [hρ, hπ]; exact fun h => hae (add_right_cancel h)
    · intro v hv hva
      obtain ⟨x, rfl⟩ := π.surjective v
      have := (hx x ((hm _ _).2 hv)).resolve_left (fun h => hva (by rw [h]))
      rw [hπ]
      exact hsub x this

/-- Two different blocks have at most three common points. -/
theorem inter (S S' : Bk) (h : S ≠ S') (T : Set (Fin 19)) (hT : ∀ v ∈ T, mem v S ∧ mem v S') : T.ncard ≤ 3 := by
  obtain ⟨c, j⟩ := S
  obtain ⟨c', j'⟩ := S'
  have h1 : ((0 : Fin 19), j) ≠ (c' - c, j') := by
    intro h2
    apply h
    have h3 : (0 : Fin 19) = c' - c := congrArg Prod.fst h2
    have h4 : j = j' := congrArg Prod.snd h2
    have : ∀ c c' : Fin 19, 0 = c' - c → c = c' := by decide +kernel
    rw [h4, this c c' h3]
  refine le_trans ?_ (inter' j j' (c' - c) h1)
  rw [← Set.ncard_coe_finset]
  rw [← Set.ncard_image_of_injective (↑(Finset.univ.filter (fun x => mem x (0, j) ∧ mem x (c' - c, j'))) :
    Set (Fin 19)) (add_left_injective c)]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro v hv
  have h5 : ∀ v c : Fin 19, (v - c) + c = v := by decide +kernel
  refine ⟨v - c, ?_, h5 v c⟩
  have := hT v hv
  rw [← h5 v c, mem_add0, mem_add] at this
  simpa using this

theorem ncard_mem (S : Bk) (T : Set (Fin 19)) (hT : ∀ v ∈ T, mem v S) : T.ncard ≤ if S.2.val < 3 then 4 else 3 := by
  rw [← size' S.1 S.2, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro v hv
  simpa using hT v hv

end Covtree.F19
