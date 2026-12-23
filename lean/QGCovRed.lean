import QGCovThree

/-!
# Lemma 5 of the paper and the reduction: a witness contains a copy of some `X + W` that is a witness

If the node is the set of `n`-down-sets of `X + W0`, `n = |X| + m`, `m ≥ 2`, then every witness `Q` contains,
as a down-set, a copy of `X + W` for a set `W`, and `X + W` has the same `n`-down-sets.
-/

namespace Covtree
open Set Three

variable {P Y V : Type} {I : P → Y → Prop} {O : V → Y → Prop} [Finite P] [Finite Y] [Finite V]
variable {Q : Type} [PartialOrder Q] [Finite Q]

/-- Elements of height exactly 3. -/
def Hi (Q : Type) [PartialOrder Q] : Set Q := {t | ¬ Low t ∧ ∀ s, s < t → Low s}

/-- The low elements. -/
def Lo (Q : Type) [PartialOrder Q] : Set Q := {t | Low t}

omit [Finite Q] in
theorem low_down {x y : Q} (h : y ≤ x) (hx : Low x) : Low y :=
  fun a b hab hb => hx a b hab (hb.trans_le h)

theorem ncard_low_shape (F : Full I O) {D : Set Q} (hD : IsLowerSet D) {A : Set Y} {T : Set V}
    (hS : IsLowerSet (shape I O A T)) (e : D ≃o shape I O A T) :
    {x | x ∈ D ∧ Low x}.ncard = Nat.card P + A.ncard := by
  rw [ncard_low_iso hD hS e]
  have : {x | x ∈ shape I O A T ∧ Low x} = shape I O A ∅ := by ext x; exact (shape_low F x).symm
  rw [this, ncard_shape, ncard_empty, Nat.add_zero]

omit [Finite Q] in
theorem lo_or_hi (F : Full I O) {D : Set Q} (hD : IsLowerSet D) {A : Set Y} {T : Set V}
    (hS : IsLowerSet (shape I O A T)) (e : D ≃o shape I O A T) (x : Q) (hx : x ∈ D) :
    x ∈ Lo Q ∨ x ∈ Hi Q := by
  by_cases h : Low x
  · exact Or.inl h
  · refine Or.inr ⟨h, fun s hs => ?_⟩
    have hsD := hD hs.le hx
    have : (e ⟨s, hsD⟩ : Three I O) < e ⟨x, hx⟩ := e.lt_iff_lt.2 hs
    exact low_iso' hD e ⟨s, hsD⟩ (low_of_lt F this)

/-- **Lemma 5** (for height 3, down-sets of the orders `X + W`): all low elements lie in every copy of `B`. -/
theorem low_subset (F : Full I O) {n : ℕ}
    (h1 : ∀ D : Set Q, IsLowerSet D → D.ncard = n → ∃ (A : Set Y) (T : Set V),
      IsLowerSet (shape I O A T) ∧ Nonempty (D ≃o shape I O A T))
    {B : Set Q} (hB : IsLowerSet B) (hBn : B.ncard = n) {M : Set V} (hM : M.Nonempty)
    (e : B ≃o shape I O univ M) : Lo Q ⊆ B := by
  intro x0 hx0
  by_contra hx0B
  obtain ⟨x, ⟨hx, hxB⟩, hmin⟩ := (wellFounded_lt (α := Q)).has_min {x | Low x ∧ x ∉ B} ⟨x0, hx0, hx0B⟩
  have hbelow : ∀ z, z < x → z ∈ B := by
    intro z hz
    by_contra hzB
    exact hmin z ⟨low_down hz.le hx, hzB⟩ hz
  obtain ⟨v, hv⟩ := hM
  obtain ⟨t, ht⟩ : ∃ t, t = e.symm ⟨top v, hv⟩ := ⟨_, rfl⟩
  have het : e t = ⟨top v, hv⟩ := by rw [ht, e.apply_symm_apply]
  have htlow : ¬ Low (t : Q) := fun h => by
    have := low_iso shape_univ_lower e t h
    rw [het] at this
    exact (low_iff F _).1 this v rfl
  have htmax : ∀ s ∈ B, ¬ (t : Q) < s := by
    intro s hs hts
    have : (e t : Three I O) < e ⟨s, hs⟩ := e.lt_iff_lt.2 (show t < ⟨s, hs⟩ from hts)
    rw [het] at this
    exact not_top_lt v _ this
  have hxt : x ≠ t := fun h => hxB (h ▸ t.2)
  have hlow' : IsLowerSet (insert x B \ {(t : Q)}) := by
    rintro a b hba ⟨ha, hat⟩
    rcases ha with rfl | ha
    · rcases hba.eq_or_lt with rfl | hlt
      · exact ⟨mem_insert _ _, hat⟩
      · refine ⟨mem_insert_of_mem _ (hbelow b hlt), ?_⟩
        rintro rfl
        exact htlow (low_down hba hx)
    · refine ⟨mem_insert_of_mem _ (hB hba ha), ?_⟩
      rintro rfl
      exact htmax a ha (lt_of_le_of_ne hba (fun h => hat h.symm))
  have hcard : (insert x B \ {(t : Q)}).ncard = n := by
    rw [ncard_diff_singleton_of_mem (mem_insert_of_mem _ t.2), ncard_insert_of_notMem hxB, hBn]
    rfl
  obtain ⟨A, T, hS, ⟨e'⟩⟩ := h1 _ hlow' hcard
  have hc1 := ncard_low_shape F hlow' hS e'
  have hc2 := ncard_low_shape F hB shape_univ_lower e
  have hsub : insert x {z | z ∈ B ∧ Low z} ⊆ {z | z ∈ insert x B \ {(t : Q)} ∧ Low z} := by
    rintro z (rfl | ⟨hz, hzl⟩)
    · exact ⟨⟨mem_insert _ _, hxt⟩, hx⟩
    · refine ⟨⟨mem_insert_of_mem _ hz, ?_⟩, hzl⟩
      rintro rfl
      exact htlow hzl
  have hc3 := ncard_le_ncard hsub
  rw [ncard_insert_of_notMem (fun h => hxB h.1), hc1, hc2] at hc3
  have hc4 := ncard_le_ncard (subset_univ A)
  omega

theorem reduction (F : Full I O)
    (hO : ∀ v w, (∀ y, O v y ↔ O w y) → v = w)
    (hA : ∀ (π : P ≃ P) (ρ : Y ≃ Y), (∀ p y, I p y ↔ I (π p) (ρ y)) → ∀ w, ∃ v, ∀ y, O w (ρ y) ↔ O v y)
    {m n : ℕ} (hm : 2 ≤ m) (hn : n = Nat.card P + Nat.card Y + m) (W0 : Set V) (h0 : m ≤ W0.ncard)
    (h : downsets n Q = downsets n (shape I O univ W0)) :
    ∃ W : Set V, downsets n (shape I O univ W) = downsets n (shape I O univ W0) ∧
      Nat.card P + Nat.card Y + W.ncard ≤ Nat.card Q := by
  classical
  -- every `n`-down-set of `Q` is a shape
  have h1 : ∀ D : Set Q, IsLowerSet D → D.ncard = n → ∃ (A : Set Y) (T : Set V),
      IsLowerSet (shape I O A T) ∧ Nonempty (D ≃o shape I O A T) := by
    intro D hD hDn
    have h2 : cls D ∈ downsets n (shape I O univ W0) := h ▸ (⟨D, hD, hDn, rfl⟩ : cls D ∈ downsets n Q)
    rw [mem_downsets_sub _ shape_univ_lower] at h2
    obtain ⟨E, _, hE, hEn, he⟩ := h2
    obtain ⟨A, T, rfl, _⟩ := shape_of (I := I) (O := O) hE (by omega)
    exact ⟨A, T, hE, cls_eq.1 he⟩
  -- a copy of `B`
  obtain ⟨M, hMW, hMm⟩ := Set.exists_subset_card_eq h0
  obtain ⟨B, hB, hBn, ⟨eB⟩⟩ : ∃ B : Set Q, IsLowerSet B ∧ B.ncard = n ∧
      Nonempty (B ≃o shape I O univ M) := by
    have h2 : cls (shape I O univ M) ∈ downsets n (shape I O univ W0) := by
      rw [mem_downsets_sub _ shape_univ_lower]
      exact ⟨_, shape_mono subset_rfl hMW, shape_univ_lower,
        by rw [ncard_shape, ncard_univ, hMm, hn], rfl⟩
    rw [← h] at h2
    obtain ⟨B, hB, hBn, he⟩ := h2
    exact ⟨B, hB, hBn, cls_eq.1 he.symm⟩
  have hLB : Lo Q ⊆ B := low_subset F h1 hB hBn (nonempty_of_ncard_ne_zero (by omega)) eB
  have hLcard : (Lo Q).ncard = Nat.card P + Nat.card Y := by
    have := ncard_low_shape F hB shape_univ_lower eB
    rw [ncard_univ] at this
    rw [← this]; congr 1; ext x
    exact ⟨fun hx => ⟨hLB hx, hx⟩, fun hx => hx.2⟩
  have hdisj : Disjoint (Lo Q) (Hi Q) := by
    rw [Set.disjoint_left]; exact fun x hx hx' => hx'.1 hx
  have hHcard : m ≤ (Hi Q).ncard := by
    have h2 : B ⊆ Lo Q ∪ Hi Q := fun x hx => lo_or_hi F hB shape_univ_lower eB x hx
    have := (ncard_le_ncard h2).trans (ncard_union_le _ _)
    omega
  -- any two elements of height 3 lie together in a down-set isomorphic to `X + T`
  have claim : ∀ t ∈ Hi Q, ∀ t' ∈ Hi Q, ∃ (χ : Lo Q ≃o shape I O univ (∅ : Set V)) (w w' : V),
      (∀ x (hx : x ∈ Lo Q), x < t ↔ ∀ y, (χ ⟨x, hx⟩ : Three I O) = bl y → ¬ O w y) ∧
      (∀ x (hx : x ∈ Lo Q), x < t' ↔ ∀ y, (χ ⟨x, hx⟩ : Three I O) = bl y → ¬ O w' y) ∧
      (t ≠ t' → w ≠ w') := by
    intro t ht t' ht'
    obtain ⟨M', hM1, hM2, hM3⟩ := Set.exists_subsuperset_card_eq (s := {t, t'}) (t := Hi Q) (n := m)
      (by rintro _ (rfl | rfl) <;> assumption)
      (by have := ncard_insert_le t {t'}; rw [ncard_singleton] at this; omega) hHcard
    have hD : IsLowerSet (Lo Q ∪ M') := by
      rintro a b hba (ha | ha)
      · exact Or.inl (low_down hba ha)
      · rcases hba.eq_or_lt with rfl | hlt
        · exact Or.inr ha
        · exact Or.inl ((hM2 ha).2 b hlt)
    have hDn : (Lo Q ∪ M').ncard = n := by
      rw [ncard_union_eq (hdisj.mono_right hM2), hLcard, hM3, hn]
    obtain ⟨A, T, hS, ⟨e⟩⟩ := h1 _ hD hDn
    have hLeq : ∀ x, x ∈ Lo Q ↔ x ∈ Lo Q ∪ M' ∧ Low x := fun x => ⟨fun hx => ⟨Or.inl hx, hx⟩, fun hx => hx.2⟩
    have hAu : A = univ := by
      have h2 := ncard_low_shape F hD hS e
      rw [show {x | x ∈ Lo Q ∪ M' ∧ Low x} = Lo Q from (Set.ext hLeq).symm, hLcard] at h2
      refine Set.eq_of_subset_of_ncard_le (subset_univ A) ?_
      rw [ncard_univ]; omega
    subst hAu
    obtain ⟨χ, hχ⟩ := low_part hD hS e hLeq (shape_low F (A := univ) (T := T))
    have key : ∀ s (hs : s ∈ M'), ∃ w, (e ⟨s, Or.inr hs⟩ : Three I O) = top w ∧
        ∀ x (hx : x ∈ Lo Q), x < s ↔ ∀ y, (χ ⟨x, hx⟩ : Three I O) = bl y → ¬ O w y := by
      intro s hs
      have hnl : ¬ Low (e ⟨s, Or.inr hs⟩ : Three I O) := fun hl => (hM2 hs).1 (low_iso' hD e ⟨s, Or.inr hs⟩ hl)
      rw [low_iff F] at hnl
      push Not at hnl
      obtain ⟨w, hw⟩ := hnl
      refine ⟨w, hw, fun x hx => ?_⟩
      have h3 : (e ⟨x, Or.inl hx⟩ : Three I O) < e ⟨s, Or.inr hs⟩ ↔ x < s := e.lt_iff_lt
      rw [← h3, hw, ← hχ x hx (Or.inl hx)]
      have h4 := (χ ⟨x, hx⟩).2
      cases hu : (χ ⟨x, hx⟩ : Three I O) with
      | pt p => simp
      | bl y => simp
      | top v => rw [hu] at h4; exact absurd h4 (by simp)
    obtain ⟨w, hw1, hw2⟩ := key t (hM1 (by simp))
    obtain ⟨w', hw1', hw2'⟩ := key t' (hM1 (by simp))
    refine ⟨χ, w, w', hw2, hw2', fun hne hww => hne ?_⟩
    have h5 : e ⟨t, Or.inr (hM1 (by simp))⟩ = e ⟨t', Or.inr (hM1 (by simp))⟩ := by
      apply Subtype.ext; rw [hw1, hw1', hww]
    exact congrArg Subtype.val (e.injective h5)
  -- one isomorphism of the low part
  obtain ⟨t0, ht0⟩ : (Hi Q).Nonempty := nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨φ, _⟩ := claim t0 ht0 t0 ht0
  have key : ∀ t, ∃ v, t ∈ Hi Q → ∀ x (hx : x ∈ Lo Q), x < t ↔
      ∀ y, (φ ⟨x, hx⟩ : Three I O) = bl y → ¬ O v y := by
    intro t
    by_cases ht : t ∈ Hi Q
    · obtain ⟨χ, w, _, hw, _⟩ := claim t ht t ht
      obtain ⟨π, g, _, hπ, hg, _, _, _, hgi, _, hI, _⟩ :=
        shape_maps F shape_univ_lower shape_univ_lower (φ.symm.trans χ)
      have hgb : Function.Bijective g :=
        Finite.injective_iff_bijective.1 (fun a b hab => hgi a trivial b trivial hab)
      obtain ⟨v, hv⟩ := hA π (Equiv.ofBijective g hgb) (fun p y => hI p y trivial) w
      refine ⟨v, fun _ x hx => ?_⟩
      rw [hw x hx]
      have hσ : χ ⟨x, hx⟩ = (φ.symm.trans χ) (φ ⟨x, hx⟩) := by simp
      rw [hσ]
      rcases hu : φ ⟨x, hx⟩ with ⟨(p | y | v'), hmem⟩
      · rw [hπ]; simp
      · rw [hg]
        have := hv y
        constructor
        · intro h y' hy'
          obtain rfl : y = y' := by simpa using hy'
          exact fun hh => h (g y) rfl (this.2 hh)
        · intro h y' hy'
          obtain rfl : g y = y' := by simpa using hy'
          exact fun hh => h y rfl (this.1 hh)
      · exact absurd hmem (by simp)
    · exact ⟨(claim t0 ht0 t0 ht0).choose_spec.choose, fun h => absurd h ht⟩
  choose vv hvv using key
  have hinj : ∀ t ∈ Hi Q, ∀ t' ∈ Hi Q, vv t = vv t' → t = t' := by
    intro t ht t' ht' hvt
    by_contra hne
    obtain ⟨χ, w, w', hw, hw', hww⟩ := claim t ht t' ht'
    apply hww hne
    apply hO
    intro y
    obtain ⟨x, hx⟩ : ∃ x, x = χ.symm ⟨bl y, trivial⟩ := ⟨_, rfl⟩
    have hχx : (χ ⟨x, x.2⟩ : Three I O) = bl y := by
      show ((χ x) : Three I O) = bl y
      rw [hx, χ.apply_symm_apply]
    have e1 := hw x x.2
    have e2 := hw' x x.2
    have e3 := hvv t ht x x.2
    have e4 := hvv t' ht' x x.2
    rw [hχx] at e1 e2
    rw [hvt, ← e4] at e3
    rw [e1, e2] at e3
    have e5 : ∀ w, (∀ y', (bl y : Three I O) = bl y' → ¬ O w y') ↔ ¬ O w y := fun w =>
      ⟨fun h => h y rfl, fun h y' hy' => by
        obtain rfl : y = y' := by simpa using hy'
        exact h⟩
    rw [e5, e5] at e3
    exact not_iff_not.1 e3
  -- the embedding of `Lo ∪ Hi`
  let g : (Lo Q ∪ Hi Q : Set Q) → Three I O := fun x =>
    if hx : (x : Q) ∈ Lo Q then (φ ⟨x, hx⟩ : Three I O) else top (vv x)
  have hg1 : ∀ x : (Lo Q ∪ Hi Q : Set Q), ∀ hx : (x : Q) ∈ Lo Q, g x = φ ⟨x, hx⟩ := fun x hx => dif_pos hx
  have hg2 : ∀ x : (Lo Q ∪ Hi Q : Set Q), (x : Q) ∉ Lo Q → g x = top (vv x) := fun x hx => dif_neg hx
  have hnt : ∀ (x : Lo Q) (v : V), (φ x : Three I O) ≠ top v := fun x v hv => by
    have := (φ x).2; rw [hv] at this; simp at this
  have hle : ∀ a b, g a ≤ g b ↔ a ≤ b := by
    intro a b
    by_cases ha : (a : Q) ∈ Lo Q <;> by_cases hb : (b : Q) ∈ Lo Q
    · rw [hg1 a ha, hg1 b hb]
      exact φ.le_iff_le (x := ⟨a, ha⟩) (y := ⟨b, hb⟩)
    · have hbH : (b : Q) ∈ Hi Q := b.2.resolve_left hb
      rw [hg1 a ha, hg2 b hb]
      have hne : (a : Q) ≠ b := fun h => hb (h ▸ ha)
      have e1 := hvv b hbH a ha
      have e2 : a ≤ b ↔ (a : Q) < b := ⟨fun h => lt_of_le_of_ne h hne, fun h => h.le⟩
      rw [e2, e1]
      cases hu : (φ ⟨a, ha⟩ : Three I O) with
      | pt p => simp
      | bl y => simp
      | top v => exact absurd hu (hnt _ v)
    · have hbH : (a : Q) ∈ Hi Q := a.2.resolve_left ha
      rw [hg2 a ha, hg1 b hb]
      constructor
      · intro h
        cases hu : (φ ⟨b, hb⟩ : Three I O) with
        | pt p => rw [hu] at h; simp at h
        | bl y => rw [hu] at h; simp at h
        | top v => exact absurd hu (hnt _ v)
      · intro h; exact absurd (low_down (show (a : Q) ≤ b from h) hb) ha
    · have haH : (a : Q) ∈ Hi Q := a.2.resolve_left ha
      have hbH : (b : Q) ∈ Hi Q := b.2.resolve_left hb
      rw [hg2 a ha, hg2 b hb, top_le_top]
      constructor
      · intro h; exact (Subtype.ext (hinj a haH b hbH h) : a = b).le
      · intro h
        rcases h.eq_or_lt with rfl | hlt
        · rfl
        · exact absurd (hbH.2 a hlt) ha
  let G : (Lo Q ∪ Hi Q : Set Q) ↪o Three I O := OrderEmbedding.ofMapLEIff g hle
  have hrange : Set.range G = shape I O univ (vv '' Hi Q) := by
    ext u
    constructor
    · rintro ⟨x, rfl⟩
      show g x ∈ _
      by_cases hx : (x : Q) ∈ Lo Q
      · rw [hg1 x hx]; exact shape_mono subset_rfl (empty_subset _) (φ ⟨x, hx⟩).2
      · rw [hg2 x hx]; exact ⟨x, x.2.resolve_left hx, rfl⟩
    · intro hu
      by_cases ht : ∃ v, u = top v
      · obtain ⟨v, rfl⟩ := ht
        obtain ⟨t, ht, rfl⟩ := hu
        exact ⟨⟨t, Or.inr ht⟩, hg2 _ ht.1⟩
      · have hu' : u ∈ shape I O univ (∅ : Set V) := by
          cases u with
          | pt p => simp
          | bl y => simp
          | top v => exact absurd ⟨v, rfl⟩ ht
        refine ⟨⟨φ.symm ⟨u, hu'⟩, Or.inl (φ.symm ⟨u, hu'⟩).2⟩, ?_⟩
        show g _ = u
        rw [hg1 _ (φ.symm ⟨u, hu'⟩).2]
        show ((φ (φ.symm ⟨u, hu'⟩)) : Three I O) = u
        rw [φ.apply_symm_apply]
  have hQ2 : IsLowerSet (Lo Q ∪ Hi Q) := by
    rintro a b hba (ha | ha)
    · exact Or.inl (low_down hba ha)
    · rcases hba.eq_or_lt with rfl | hlt
      · exact Or.inr ha
      · exact Or.inl (ha.2 b hlt)
  refine ⟨vv '' Hi Q, ?_, ?_⟩
  · rw [← h]
    ext p
    have e1 := mem_downsets_emb G (by rw [hrange]; exact shape_univ_lower) n p
    rw [hrange, ← mem_downsets_sub _ shape_univ_lower] at e1
    rw [← e1, mem_downsets_sub _ hQ2]
    constructor
    · rintro ⟨D, _, hD⟩; exact ⟨D, hD⟩
    · rintro ⟨D, hD, hDn, hp⟩
      obtain ⟨A, T, hS, ⟨e⟩⟩ := h1 D hD hDn
      exact ⟨D, fun x hx => lo_or_hi F hD hS e x hx, hD, hDn, hp⟩
  · rw [InjOn.ncard_image (fun a ha b hb => hinj a ha b hb), ← hLcard, ← ncard_union_eq hdisj, ← ncard_univ]
    exact ncard_le_ncard (subset_univ _)

end Covtree
