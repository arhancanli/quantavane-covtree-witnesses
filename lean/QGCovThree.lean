import QGCovDef

/-!
# Orders with three layers

`Three I O` has elements `pt p` (minimal), `bl y` ("blocks") and `top v`.
Relations: `pt p < bl y` iff `I p y`; `pt p < top v` always; `bl y < top v` iff not `O v y`.
In the paper: `X` consists of the `pt` and `bl` elements and `X + W` is `shape I O univ W`.
-/

namespace Covtree
open Set

inductive Three {P Y V : Type} (I : P → Y → Prop) (O : V → Y → Prop) : Type
  | pt (p : P)
  | bl (y : Y)
  | top (v : V)

variable {P Y V : Type} {I : P → Y → Prop} {O : V → Y → Prop}

namespace Three

/-- The order relation of `Three I O`. -/
def le : Three I O → Three I O → Prop
  | pt p, pt q => p = q
  | pt p, bl y => I p y
  | pt _, top _ => True
  | bl _, pt _ => False
  | bl y, bl z => y = z
  | bl y, top v => ¬ O v y
  | top _, pt _ => False
  | top _, bl _ => False
  | top v, top w => v = w

theorem le_refl' : ∀ a : Three I O, le a a := by rintro (_ | _ | _) <;> exact rfl

theorem le_trans' : ∀ a b c : Three I O, le a b → le b c → le a c := by
  rintro (_ | _ | _) (_ | _ | _) (_ | _ | _) h1 h2 <;> simp_all [le]

theorem le_antisymm' : ∀ a b : Three I O, le a b → le b a → a = b := by
  rintro (_ | _ | _) (_ | _ | _) h1 h2 <;> simp_all [le]

instance : PartialOrder (Three I O) where
  le := le
  le_refl := le_refl'
  le_trans := le_trans'
  le_antisymm := le_antisymm'

@[simp] theorem pt_le_pt (p q : P) : (pt p : Three I O) ≤ pt q ↔ p = q := Iff.rfl
@[simp] theorem pt_le_bl (p : P) (y : Y) : (pt p : Three I O) ≤ bl y ↔ I p y := Iff.rfl
@[simp] theorem pt_le_top (p : P) (v : V) : (pt p : Three I O) ≤ top v := trivial
@[simp] theorem bl_le_pt (p : P) (y : Y) : ¬ (bl y : Three I O) ≤ pt p := id
@[simp] theorem bl_le_bl (y z : Y) : (bl y : Three I O) ≤ bl z ↔ y = z := Iff.rfl
@[simp] theorem bl_le_top (y : Y) (v : V) : (bl y : Three I O) ≤ top v ↔ ¬ O v y := Iff.rfl
@[simp] theorem top_le_pt (p : P) (v : V) : ¬ (top v : Three I O) ≤ pt p := id
@[simp] theorem top_le_bl (y : Y) (v : V) : ¬ (top v : Three I O) ≤ bl y := id
@[simp] theorem top_le_top (v w : V) : (top v : Three I O) ≤ top w ↔ v = w := Iff.rfl

@[simp] theorem not_lt_pt (x : Three I O) (p : P) : ¬ x < pt p := by
  rw [lt_iff_le_not_ge]; cases x <;> simp; exact fun h => h.symm
@[simp] theorem pt_lt_bl (p : P) (y : Y) : (pt p : Three I O) < bl y ↔ I p y := by
  rw [lt_iff_le_not_ge]; simp
@[simp] theorem pt_lt_top (p : P) (v : V) : (pt p : Three I O) < top v := by
  rw [lt_iff_le_not_ge]; simp
@[simp] theorem not_bl_lt_bl (y z : Y) : ¬ (bl y : Three I O) < bl z := by
  rw [lt_iff_le_not_ge]; simp; exact fun h => h.symm
@[simp] theorem bl_lt_top (y : Y) (v : V) : (bl y : Three I O) < top v ↔ ¬ O v y := by
  rw [lt_iff_le_not_ge]; simp
@[simp] theorem not_top_lt (v : V) (x : Three I O) : ¬ top v < x := by
  rw [lt_iff_le_not_ge]; cases x <;> simp; exact fun h => h.symm

instance [Finite P] [Finite Y] [Finite V] : Finite (Three I O) :=
  Finite.of_injective (β := P ⊕ Y ⊕ V)
    (fun x => match x with | pt p => Sum.inl p | bl y => Sum.inr (Sum.inl y) | top v => Sum.inr (Sum.inr v))
    (by rintro (_ | _ | _) (_ | _ | _) h <;> simp_all)

end Three
open Three

/-- `x` is minimal. -/
def Mini {α : Type} [PartialOrder α] (x : α) : Prop := ∀ a, ¬ a < x
/-- `x` is low: it has height at most 2 (no chain `a < b < x`). -/
def Low {α : Type} [PartialOrder α] (x : α) : Prop := ∀ a b, a < b → ¬ b < x

section iso
variable {α β : Type} [PartialOrder α] [PartialOrder β] {D : Set α} {D' : Set β}

theorem symm_lt (hD' : IsLowerSet D') (e : D ≃o D') (x : D) {b : β} (hb : b < e x) :
    ∃ h : b ∈ D', e.symm ⟨b, h⟩ < x := by
  refine ⟨hD' hb.le (e x).2, ?_⟩
  have : e.symm ⟨b, hD' hb.le (e x).2⟩ < e.symm (e x) := e.symm.lt_iff_lt.2 hb
  rwa [e.symm_apply_apply] at this

theorem mini_iso (hD' : IsLowerSet D') (e : D ≃o D') (x : D) (h : Mini (x : α)) : Mini (e x : β) := by
  intro b hb
  obtain ⟨_, h2⟩ := symm_lt hD' e x hb
  exact h _ h2

theorem low_iso (hD' : IsLowerSet D') (e : D ≃o D') (x : D) (h : Low (x : α)) : Low (e x : β) := by
  intro a b hab hb
  obtain ⟨hbD, h2⟩ := symm_lt hD' e x hb
  have haD : a ∈ D' := hD' hab.le hbD
  exact h (e.symm ⟨a, haD⟩) (e.symm ⟨b, hbD⟩) (e.symm.lt_iff_lt.2 hab) h2

theorem mini_iso' (hD : IsLowerSet D) (e : D ≃o D') (x : D) (h : Mini (e x : β)) : Mini (x : α) := by
  have := mini_iso hD e.symm (e x) h
  rwa [e.symm_apply_apply] at this

theorem low_iso' (hD : IsLowerSet D) (e : D ≃o D') (x : D) (h : Low (e x : β)) : Low (x : α) := by
  have := low_iso hD e.symm (e x) h
  rwa [e.symm_apply_apply] at this

/-- An isomorphism of down-sets restricts to their low parts. -/
theorem low_part (hD : IsLowerSet D) (hD' : IsLowerSet D') (e : D ≃o D') {S : Set α} {S' : Set β}
    (hS : ∀ x, x ∈ S ↔ x ∈ D ∧ Low x) (hS' : ∀ x, x ∈ S' ↔ x ∈ D' ∧ Low x) :
    ∃ χ : S ≃o S', ∀ x (hx : x ∈ S) (hx' : x ∈ D), (χ ⟨x, hx⟩ : β) = e ⟨x, hx'⟩ :=
  ⟨{ toFun := fun x => ⟨e ⟨x, ((hS x).1 x.2).1⟩, (hS' _).2 ⟨(e _).2, low_iso hD' e _ ((hS x).1 x.2).2⟩⟩
     invFun := fun x => ⟨e.symm ⟨x, ((hS' x).1 x.2).1⟩,
      (hS _).2 ⟨(e.symm _).2, low_iso hD e.symm _ ((hS' x).1 x.2).2⟩⟩
     left_inv := fun x => by apply Subtype.ext; simp
     right_inv := fun x => by apply Subtype.ext; simp
     map_rel_iff' := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      exact e.le_iff_le (x := ⟨a, ((hS a).1 ha).1⟩) (y := ⟨b, ((hS b).1 hb).1⟩) }, fun _ _ _ => rfl⟩

theorem ncard_low_iso (hD : IsLowerSet D) (hD' : IsLowerSet D') (e : D ≃o D') :
    {x | x ∈ D ∧ Low x}.ncard = {x | x ∈ D' ∧ Low x}.ncard := by
  obtain ⟨χ, _⟩ := low_part hD hD' e (S := {x | x ∈ D ∧ Low x}) (S' := {x | x ∈ D' ∧ Low x})
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  exact Set.ncard_congr' χ.toEquiv

end iso

/-- Every block contains a point, and every top element has height 3. -/
structure Full (I : P → Y → Prop) (O : V → Y → Prop) : Prop where
  hB : ∀ y, ∃ p, I p y
  hT : ∀ v, ∃ p y, I p y ∧ ¬ O v y

theorem mini_iff (F : Full I O) (u : Three I O) : Mini u ↔ ∃ p, u = pt p := by
  constructor
  · intro h
    cases u with
    | pt p => exact ⟨p, rfl⟩
    | bl y => obtain ⟨p, hp⟩ := F.hB y; exact absurd ((pt_lt_bl p y).2 hp) (h _)
    | top v => obtain ⟨p, _, _⟩ := F.hT v; exact absurd (pt_lt_top p v) (h _)
  · rintro ⟨p, rfl⟩ a; simp

theorem low_iff (F : Full I O) (u : Three I O) : Low u ↔ ∀ v, u ≠ top v := by
  constructor
  · rintro h v rfl
    obtain ⟨p, y, h1, h2⟩ := F.hT v
    exact h _ _ ((pt_lt_bl p y).2 h1) ((bl_lt_top y v).2 h2)
  · intro h a b hab hb
    cases u with
    | pt p => simp at hb
    | top v => exact h v rfl
    | bl y => cases b <;> simp at hb hab

theorem low_of_lt (F : Full I O) {u w : Three I O} (h : u < w) : Low u := by
  rw [low_iff F]; rintro v rfl; simp at h

section kinds
variable {D D' : Set (Three I O)}

theorem kind_pt (F : Full I O) (hD' : IsLowerSet D') (e : D ≃o D') (p : P) (h : pt p ∈ D) :
    ∃ q, (e ⟨pt p, h⟩ : Three I O) = pt q :=
  (mini_iff F _).1 (mini_iso hD' e ⟨pt p, h⟩ ((mini_iff F _).2 ⟨p, rfl⟩))

theorem kind_top (F : Full I O) (hD : IsLowerSet D) (e : D ≃o D') (v : V) (h : top v ∈ D) :
    ∃ w, (e ⟨top v, h⟩ : Three I O) = top w := by
  by_contra hc
  push Not at hc
  have := low_iso' hD e ⟨top v, h⟩ ((low_iff F _).2 hc)
  exact (low_iff F _).1 this v rfl

theorem kind_bl (F : Full I O) (hD : IsLowerSet D) (hD' : IsLowerSet D') (e : D ≃o D') (y : Y)
    (h : bl y ∈ D) : ∃ z, (e ⟨bl y, h⟩ : Three I O) = bl z := by
  have h1 : Low (e ⟨bl y, h⟩ : Three I O) := low_iso hD' e ⟨bl y, h⟩ ((low_iff F _).2 (by simp))
  have h2 : ¬ Mini (e ⟨bl y, h⟩ : Three I O) := fun hm => by
    obtain ⟨p, hp⟩ := (mini_iff F _).1 (mini_iso' hD e ⟨bl y, h⟩ hm)
    simp at hp
  rw [low_iff F] at h1
  rw [mini_iff F] at h2
  cases hu : (e ⟨bl y, h⟩ : Three I O) with
  | pt p => exact absurd ⟨p, hu⟩ h2
  | bl z => exact ⟨z, rfl⟩
  | top v => exact absurd hu (h1 v)

end kinds

/-! ## The down-sets that contain all points -/

/-- All points, the blocks in `A` and the top elements in `T`. -/
def shape (I : P → Y → Prop) (O : V → Y → Prop) (A : Set Y) (T : Set V) : Set (Three I O) :=
  {x | match x with
    | pt _ => True
    | bl y => y ∈ A
    | top v => v ∈ T}

section shape
variable {A A' : Set Y} {T T' : Set V}

@[simp] theorem pt_mem (p : P) : pt p ∈ shape I O A T := trivial
@[simp] theorem bl_mem (y : Y) : bl y ∈ shape I O A T ↔ y ∈ A := Iff.rfl
@[simp] theorem top_mem (v : V) : top v ∈ shape I O A T ↔ v ∈ T := Iff.rfl

theorem shape_lower (h : ∀ v ∈ T, ∀ y, ¬ O v y → y ∈ A) : IsLowerSet (shape I O A T) := by
  intro a b hba ha
  cases b with
  | pt p => exact pt_mem p
  | bl y => cases a with
    | pt p => simp at hba
    | bl z => simp at hba; subst hba; exact ha
    | top v => exact h v ha y ((bl_le_top y v).1 hba)
  | top v => cases a with
    | pt p => simp at hba
    | bl z => simp at hba
    | top w => simp at hba; subst hba; exact ha

theorem shape_univ_lower : IsLowerSet (shape I O univ T) := shape_lower (fun _ _ _ _ => trivial)

theorem shape_mono (h1 : A ⊆ A') (h2 : T ⊆ T') : shape I O A T ⊆ shape I O A' T' := by
  rintro (p | y | v) h
  · exact pt_mem p
  · exact h1 h
  · exact h2 h

theorem shape_low (F : Full I O) (x : Three I O) :
    x ∈ shape I O A ∅ ↔ x ∈ shape I O A T ∧ Low x := by
  rw [low_iff F]; cases x <;> simp

variable [Finite P] [Finite Y] [Finite V]

theorem ncard_shape (A : Set Y) (T : Set V) :
    (shape I O A T).ncard = Nat.card P + A.ncard + T.ncard := by
  have h : shape I O A T = ((pt '' univ) ∪ (bl '' A)) ∪ (top '' T) := by
    ext x; cases x <;> simp
  rw [h, ncard_union_eq, ncard_union_eq, ncard_image_of_injective, ncard_image_of_injective,
    ncard_image_of_injective, ncard_univ]
  · intro a b h; injection h
  · intro a b h; injection h
  · intro a b h; injection h
  · rw [Set.disjoint_left]; rintro _ ⟨a, _, rfl⟩ ⟨b, _, hb⟩; simp at hb
  · rw [Set.disjoint_left]; rintro _ (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) ⟨b, _, hb⟩ <;> simp at hb

/-- A down-set with more elements than `X` contains a top element, hence all points. -/
theorem shape_of {D : Set (Three I O)} (hD : IsLowerSet D) (hc : Nat.card P + Nat.card Y < D.ncard) :
    ∃ (A : Set Y) (T : Set V), D = shape I O A T ∧ ∀ v ∈ T, ∀ y, ¬ O v y → y ∈ A := by
  have h : ∃ v, top v ∈ D := by
    by_contra hcon
    push Not at hcon
    have h1 : D ⊆ shape I O univ ∅ := by
      rintro (p | y | v) h
      · simp
      · simp
      · exact absurd h (hcon v)
    have := ncard_le_ncard h1
    rw [ncard_shape, ncard_univ, ncard_empty] at this
    omega
  obtain ⟨v, hv⟩ := h
  refine ⟨{y | bl y ∈ D}, {v | top v ∈ D}, ?_, fun v hv y hy => hD ((bl_le_top y v).2 hy) hv⟩
  ext x
  cases x with
  | pt p => exact ⟨fun _ => trivial, fun _ => hD (pt_le_top p v) hv⟩
  | bl y => rfl
  | top v => rfl

omit [Finite P] [Finite Y] [Finite V] in
/-- Bijections of points, blocks and tops that respect both relations carry shapes to shapes. -/
theorem shape_iso (π : P ≃ P) (ρ : Y ≃ Y) (τ : V ≃ V) (hI : ∀ p y, I p y ↔ I (π p) (ρ y))
    (hO : ∀ v y, O v y ↔ O (τ v) (ρ y)) (A : Set Y) (T : Set V) :
    Nonempty (shape I O A T ≃o shape I O (ρ '' A) (τ '' T)) := by
  let f : Three I O → Three I O := fun x => match x with
    | pt p => pt (π p)
    | bl y => bl (ρ y)
    | top v => top (τ v)
  let F : Three I O ↪o Three I O := OrderEmbedding.ofMapLEIff f (by
    rintro (p | y | v) (q | z | w)
    · exact (π.injective.eq_iff : π p = π q ↔ p = q)
    · exact (hI p z).symm
    · exact Iff.rfl
    · exact Iff.rfl
    · exact (ρ.injective.eq_iff : ρ y = ρ z ↔ y = z)
    · exact not_congr (hO w y).symm
    · exact Iff.rfl
    · exact Iff.rfl
    · exact (τ.injective.eq_iff : τ v = τ w ↔ v = w))
  have h : (F '' shape I O A T) = shape I O (ρ '' A) (τ '' T) := by
    ext x
    constructor
    · rintro ⟨(p | y | v), h, rfl⟩
      · trivial
      · exact ⟨y, h, rfl⟩
      · exact ⟨v, h, rfl⟩
    · cases x with
      | pt p => intro _; exact ⟨pt (π.symm p), trivial, congrArg pt (π.apply_symm_apply p)⟩
      | bl y => rintro ⟨z, hz, rfl⟩; exact ⟨bl z, hz, rfl⟩
      | top v => rintro ⟨z, hz, rfl⟩; exact ⟨top z, hz, rfl⟩
  obtain ⟨e⟩ := imgIso F (shape I O A T)
  exact ⟨e.trans (OrderIso.setCongr _ _ h)⟩

/-- An isomorphism of shapes: what it does on points, blocks and tops. -/
theorem shape_maps (F : Full I O) (hD : IsLowerSet (shape I O A T)) (hD' : IsLowerSet (shape I O A' T'))
    (e : shape I O A T ≃o shape I O A' T') :
    ∃ (π : P ≃ P) (g : Y → Y) (k : V → V),
      (∀ p h, (e ⟨pt p, h⟩ : Three I O) = pt (π p)) ∧
      (∀ y h, (e ⟨bl y, h⟩ : Three I O) = bl (g y)) ∧
      (∀ v h, (e ⟨top v, h⟩ : Three I O) = top (k v)) ∧
      (∀ y ∈ A, g y ∈ A') ∧ (∀ v ∈ T, k v ∈ T') ∧
      (∀ y ∈ A, ∀ z ∈ A, g y = g z → y = z) ∧ (∀ v ∈ T, ∀ w ∈ T, k v = k w → v = w) ∧
      (∀ p, ∀ y ∈ A, (I p y ↔ I (π p) (g y))) ∧ (∀ v ∈ T, ∀ y ∈ A, (O v y ↔ O (k v) (g y))) := by
  have h1 : ∀ p, ∃ q, ∀ h, (e ⟨pt p, h⟩ : Three I O) = pt q := fun p =>
    (kind_pt F hD' e p (pt_mem p)).imp (fun _ hz _ => hz)
  have h2 : ∀ y, ∃ z, ∀ h, (e ⟨bl y, h⟩ : Three I O) = bl z := fun y => by
    by_cases h : y ∈ A
    · exact (kind_bl F hD hD' e y h).imp (fun _ hz _ => hz)
    · exact ⟨y, fun h' => absurd h' h⟩
  have h3 : ∀ v, ∃ z, ∀ h, (e ⟨top v, h⟩ : Three I O) = top z := fun y => by
    by_cases h : y ∈ T
    · exact (kind_top F hD e y h).imp (fun _ hz _ => hz)
    · exact ⟨y, fun h' => absurd h' h⟩
  choose f hf using h1
  choose g hg using h2
  choose k hk using h3
  have hfi : Function.Injective f := by
    intro p q h
    have h4 : e ⟨pt p, pt_mem p⟩ = e ⟨pt q, pt_mem q⟩ := by
      apply Subtype.ext; rw [hf, hf, h]
    have := congrArg Subtype.val (e.injective h4)
    simpa using this
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi), g, k, hf, hg, hk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have := (e ⟨bl y, hy⟩).2
    rw [hg y hy] at this; exact this
  · intro y hy
    have := (e ⟨top y, hy⟩).2
    rw [hk y hy] at this; exact this
  · intro y hy z hz h
    have h4 : e ⟨bl y, hy⟩ = e ⟨bl z, hz⟩ := by
      apply Subtype.ext; rw [hg y hy, hg z hz, h]
    have := congrArg Subtype.val (e.injective h4)
    simpa using this
  · intro y hy z hz h
    have h4 : e ⟨top y, hy⟩ = e ⟨top z, hz⟩ := by
      apply Subtype.ext; rw [hk y hy, hk z hz, h]
    have := congrArg Subtype.val (e.injective h4)
    simpa using this
  · intro p y hy
    have h4 : (e ⟨pt p, pt_mem p⟩ : Three I O) ≤ e ⟨bl y, hy⟩ ↔ (pt p : Three I O) ≤ bl y := e.le_iff_le
    rw [hf p (pt_mem p), hg y hy, pt_le_bl, pt_le_bl] at h4
    exact h4.symm
  · intro v hv y hy
    have h4 : (e ⟨bl y, hy⟩ : Three I O) ≤ e ⟨top v, hv⟩ ↔ (bl y : Three I O) ≤ top v := e.le_iff_le
    rw [hk v hv, hg y hy, bl_le_top, bl_le_top] at h4
    exact (not_iff_not.1 h4).symm

/-- Isomorphic shapes have the same numbers of blocks and of tops. -/
theorem shape_card (F : Full I O) (hD : IsLowerSet (shape I O A T)) (hD' : IsLowerSet (shape I O A' T'))
    (e : shape I O A T ≃o shape I O A' T') : A.ncard = A'.ncard ∧ T.ncard = T'.ncard := by
  have h1 := ncard_low_iso hD hD' e
  have h2 : ∀ (A : Set Y) (T : Set V), {x | x ∈ shape I O A T ∧ Low x} = shape I O A ∅ := fun A T => by
    ext x; exact (shape_low F x).symm
  rw [h2, h2, ncard_shape, ncard_shape] at h1
  have h3 := Set.ncard_congr' e.toEquiv
  rw [ncard_shape, ncard_shape] at h3
  omega

end shape
end Covtree
