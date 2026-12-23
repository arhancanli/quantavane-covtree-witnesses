import QGCovDef

/-! # Lemma 4 of the paper: a new least element keeps the excess of a node -/

namespace Covtree

instance {P : Type} [Finite P] : Finite (WithBot P) := inferInstanceAs (Finite (Option P))

/-- `1 ⊕ P` for unlabelled orders: add a new least element (`WithBot P` is `P` with a new least element). -/
def addBottom : Unlabelled → Unlabelled :=
  Quotient.map (fun P : FinOrder => (⟨WithBot P.carrier⟩ : FinOrder)) (fun _ _ ⟨e⟩ => ⟨e.withBotCongr⟩)

theorem addBottom_cls (P : Type) [PartialOrder P] [Finite P] : addBottom (cls P) = cls (WithBot P) := rfl

theorem unbotIso {P Q : Type} [PartialOrder P] [PartialOrder Q] (e : WithBot P ≃o WithBot Q) :
    Nonempty (P ≃o Q) := by
  have h : ∀ p : P, e p ≠ ⊥ := fun p hp => WithBot.coe_ne_bot (e.injective (hp.trans e.map_bot.symm))
  have h' : ∀ q : Q, e.symm q ≠ ⊥ := fun q hp =>
    WithBot.coe_ne_bot (e.symm.injective (hp.trans e.symm.map_bot.symm))
  exact ⟨{ toFun := fun p => (e p).unbot (h p)
           invFun := fun q => (e.symm q).unbot (h' q)
           left_inv := fun p => by apply WithBot.coe_injective; simp
           right_inv := fun p => by apply WithBot.coe_injective; simp
           map_rel_iff' := by
            intro a b
            show (e a).unbot _ ≤ (e b).unbot _ ↔ _
            rw [← WithBot.coe_le_coe, WithBot.coe_unbot, WithBot.coe_unbot, e.le_iff_le, WithBot.coe_le_coe] }⟩

theorem addBottom_injective : Function.Injective addBottom := by
  intro a b h
  obtain ⟨P, rfl⟩ := Quotient.exists_rep a
  obtain ⟨Q, rfl⟩ := Quotient.exists_rep b
  have h2 : cls (WithBot P.carrier) = cls (WithBot Q.carrier) := h
  obtain ⟨e⟩ := cls_eq.1 h2
  exact Quotient.sound (unbotIso e)

section
variable {Q : Type} [PartialOrder Q] [Finite Q]

/-- The set `{0} ∪ E` in `1 ⊕ Q`. -/
def botSet (E : Set Q) : Set (WithBot Q) := insert ⊥ ((fun x : Q => (x : WithBot Q)) '' E)

omit [Finite Q] in
theorem coe_mem_botSet (E : Set Q) (q : Q) : (q : WithBot Q) ∈ botSet E ↔ q ∈ E := by
  simp [botSet]

theorem botSet_cls (E : Set Q) : cls (WithBot E) = cls (botSet E) := by
  let f : WithBot E ↪o WithBot Q := (OrderEmbedding.subtype (fun x => x ∈ E)).withBotMap
  have hr : Set.range f = botSet E := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      induction a using WithBot.recBotCoe with
      | bot => exact Or.inl rfl
      | coe a => exact Or.inr ⟨a, a.2, rfl⟩
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact ⟨⊥, rfl⟩
      · exact ⟨((⟨a, ha⟩ : E) : WithBot E), rfl⟩
  exact cls_eq.2 ⟨(OrderEmbedding.orderIso (f := f)).trans (OrderIso.setCongr _ _ hr)⟩

theorem botSet_ncard (E : Set Q) : (botSet E).ncard = E.ncard + 1 := by
  rw [botSet, Set.ncard_insert_of_notMem (by simp), Set.ncard_image_of_injective _ WithBot.coe_injective]

/-- The `(n+1)`-down-sets of `1 ⊕ Q` are the orders `1 ⊕ D`, `D` an `n`-down-set of `Q`. -/
theorem downsets_withBot (n : ℕ) : downsets (n + 1) (WithBot Q) = addBottom '' downsets n Q := by
  ext p
  constructor
  · rintro ⟨D, hD, hn, rfl⟩
    have hbot : (⊥ : WithBot Q) ∈ D := by
      obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := D) (by omega)
      exact hD bot_le hx
    obtain ⟨E, rfl⟩ : ∃ E : Set Q, D = botSet E := by
      refine ⟨(fun x : Q => (x : WithBot Q)) ⁻¹' D, ?_⟩
      ext x
      induction x using WithBot.recBotCoe with
      | bot => exact ⟨fun _ => Or.inl rfl, fun _ => hbot⟩
      | coe a => rw [coe_mem_botSet]; rfl
    refine ⟨cls E, ⟨E, ?_, ?_, rfl⟩, ?_⟩
    · intro a b hba ha
      exact (coe_mem_botSet E b).1 (hD (WithBot.coe_le_coe.2 hba) ((coe_mem_botSet E a).2 ha))
    · rw [botSet_ncard] at hn; omega
    · rw [addBottom_cls, botSet_cls]
  · rintro ⟨_, ⟨E, hE, hn, rfl⟩, rfl⟩
    refine ⟨botSet E, ?_, by rw [botSet_ncard, hn], by rw [addBottom_cls, botSet_cls]⟩
    intro a b hba ha
    induction b using WithBot.recBotCoe with
    | bot => exact Or.inl rfl
    | coe b =>
      induction a using WithBot.recBotCoe with
      | bot => exact absurd hba (WithBot.not_coe_le_bot b)
      | coe a =>
        exact (coe_mem_botSet E b).2 (hE (WithBot.coe_le_coe.1 hba) ((coe_mem_botSet E a).1 ha))

/-- If all `(n+1)`-down-sets have a least element (and `n ≥ 1`), then the whole order has one. -/
theorem exists_least {n : ℕ} (hn : 1 ≤ n) (hne : ∃ D : Set Q, IsLowerSet D ∧ D.ncard = n + 1)
    (hl : ∀ D : Set Q, IsLowerSet D → D.ncard = n + 1 → ∃ b ∈ D, ∀ x ∈ D, b ≤ x) :
    ∃ b : Q, ∀ x, b ≤ x := by
  obtain ⟨D, hD, hDn⟩ := hne
  obtain ⟨b, hb, hbD⟩ := hl D hD hDn
  refine ⟨b, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hy, hymin⟩ := (wellFounded_lt (α := Q)).has_min {x | ¬ b ≤ x} hcon
  have hy' : ∀ z, z ≤ y → z = y := by
    intro z hz
    by_contra hne
    have hlt := lt_of_le_of_ne hz hne
    exact hy ((not_not.1 (fun h => hymin z h hlt) : b ≤ z).trans hz)
  have hyD : y ∉ D := fun h => hy (hbD y h)
  obtain ⟨x, hx, hxb⟩ : ∃ x ∈ D, x ≠ b := by
    by_contra h
    push Not at h
    have : D ⊆ {b} := fun x hx => h x hx
    have := Set.ncard_le_ncard this
    rw [Set.ncard_singleton] at this
    omega
  obtain ⟨z, ⟨hzD, hxz⟩, hzmax⟩ := (wellFounded_gt (α := Q)).has_min {z | z ∈ D ∧ x ≤ z} ⟨x, hx, le_rfl⟩
  have hzb : z ≠ b := by
    rintro rfl
    exact hxb (le_antisymm hxz (hbD x hx))
  have hyz : y ≠ z := fun h => hyD (h ▸ hzD)
  have hcard : (insert y D \ {z}).ncard = n + 1 := by
    rw [Set.ncard_diff_singleton_of_mem (Set.mem_insert_of_mem _ hzD), Set.ncard_insert_of_notMem hyD, hDn]
    rfl
  obtain ⟨c, hc, hcl⟩ := hl (insert y D \ {z}) (by
    rintro a c hca ⟨ha, haz⟩
    rcases ha with rfl | ha
    · rw [hy' c hca]
      exact ⟨Set.mem_insert _ _, haz⟩
    · refine ⟨Set.mem_insert_of_mem _ (hD hca ha), ?_⟩
      rintro rfl
      exact hzmax a ⟨ha, hxz.trans hca⟩ (lt_of_le_of_ne hca (fun h => haz h.symm))) hcard
  have h1 : c = y := hy' c (hcl y ⟨Set.mem_insert _ _, hyz⟩)
  have h2 : c ≤ b := hcl b ⟨Set.mem_insert_of_mem _ hb, fun h => hzb h.symm⟩
  exact hyD (h1 ▸ hD h2 hb)

end

theorem bottom_witness {n : ℕ} (hn : 1 ≤ n) {Γ : Set Unlabelled} (hΓ : Γ.Nonempty) (Q' : FinOrder)
    (h : IsWitness (n + 1) (addBottom '' Γ) Q') :
    ∃ Q : FinOrder, IsWitness n Γ Q ∧ Nat.card Q'.carrier = Nat.card Q.carrier + 1 := by
  classical
  have hl : ∀ D : Set Q'.carrier, IsLowerSet D → D.ncard = n + 1 → ∃ b ∈ D, ∀ x ∈ D, b ≤ x := by
    intro D hD hDn
    have : cls D ∈ addBottom '' Γ := h ▸ (⟨D, hD, hDn, rfl⟩ : cls D ∈ downsets (n + 1) Q'.carrier)
    obtain ⟨c, _, hc⟩ := this
    obtain ⟨P, rfl⟩ := Quotient.exists_rep c
    obtain ⟨e⟩ := cls_eq.1 (show cls (WithBot P.carrier) = cls D from hc)
    exact ⟨e ⊥, (e ⊥).2, fun x hx => (e.le_symm_apply.1 bot_le : e ⊥ ≤ ⟨x, hx⟩)⟩
  have hne : ∃ D : Set Q'.carrier, IsLowerSet D ∧ D.ncard = n + 1 := by
    obtain ⟨p, hp⟩ := hΓ
    have : addBottom p ∈ downsets (n + 1) Q'.carrier := by
      rw [show downsets (n + 1) Q'.carrier = _ from h]; exact ⟨p, hp, rfl⟩
    obtain ⟨D, h1, h2, _⟩ := this
    exact ⟨D, h1, h2⟩
  obtain ⟨b, hb⟩ := exists_least hn hne hl
  letI : OrderBot Q'.carrier := { bot := b, bot_le := hb }
  let e : WithBot {a : Q'.carrier // a ≠ ⊥} ≃o Q'.carrier := WithBot.subtypeOrderIso
  refine ⟨⟨{a : Q'.carrier // a ≠ ⊥}⟩, ?_, ?_⟩
  · have h1 : downsets (n + 1) Q'.carrier = addBottom '' Γ := h
    rw [← downsets_congr e, downsets_withBot] at h1
    exact addBottom_injective.image_injective h1
  · rw [← Nat.card_congr e.toEquiv]
    exact Finite.card_option

/-- **Lemma 4.** `1 ⊕ Γ` is a node at level `n+1` with the same number of elements, and
`w(1 ⊕ Γ) = w(Γ) + 1`. -/
theorem lemma_bottom {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {Γ : Set Unlabelled} (h : IsNode k n Γ) :
    IsNode k (n + 1) (addBottom '' Γ) ∧ witnessSize (n + 1) (addBottom '' Γ) = witnessSize n Γ + 1 := by
  obtain ⟨hc, hw⟩ := h
  have hΓ : Γ.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨Q, hQ, hQn⟩ := witnessSize_spec hw
  have hQ' : IsWitness (n + 1) (addBottom '' Γ) ⟨WithBot Q.carrier⟩ := by
    show downsets (n + 1) (WithBot Q.carrier) = _
    rw [downsets_withBot, show downsets n Q.carrier = Γ from hQ]
  refine ⟨⟨by rw [Set.ncard_image_of_injective _ addBottom_injective, hc], _, hQ'⟩, ?_⟩
  apply witnessSize_eq
  · refine ⟨_, hQ', ?_⟩
    rw [← hQn]
    exact Finite.card_option
  · intro R hR
    obtain ⟨S, hS, hSn⟩ := bottom_witness hn hΓ R hR
    rw [hSn]
    exact Nat.add_le_add_right (witnessSize_le hS) 1

/-- A node can be lifted to every higher level without changing the excess `w(Γ) - n`. -/
theorem raise {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {Γ : Set Unlabelled} (h : IsNode k n Γ) (d : ℕ) :
    ∃ Γ', IsNode k (n + d) Γ' ∧ witnessSize (n + d) Γ' = witnessSize n Γ + d := by
  induction d with
  | zero => exact ⟨Γ, h, rfl⟩
  | succ d ih =>
    obtain ⟨Γ', h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := lemma_bottom hk (by omega) h1
    exact ⟨_, h3, by rw [show n + (d + 1) = n + d + 1 from rfl, h4, h2]; rfl⟩

end Covtree
