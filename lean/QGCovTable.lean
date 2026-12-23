import QGCovSmall

/-!
# The order with 139 elements as a table, and the blocks as in the text of the paper

`order139` is the file `programs/order139.txt` of the paper: entry `j` lists the elements below `j`.
-/

namespace Covtree
open Set Three F19

/-- Entry `j` is the list of the elements strictly below `j`; elements are numbered from 0 to 138. -/
def order139 : List (List ℕ) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [0, 1, 3, 8],
  [0, 1, 7, 11],
  [0, 2, 5, 15],
  [0, 2, 7, 18],
  [0, 3, 13, 17],
  [0, 4, 6, 9],
  [0, 4, 12, 13],
  [0, 5, 16, 17],
  [0, 6, 10, 18],
  [0, 8, 9, 15],
  [0, 10, 14, 16],
  [0, 11, 12, 14],
  [1, 2, 4, 9],
  [1, 2, 8, 12],
  [1, 3, 6, 16],
  [1, 4, 14, 18],
  [1, 5, 7, 10],
  [1, 5, 13, 14],
  [1, 6, 17, 18],
  [1, 9, 10, 16],
  [1, 11, 15, 17],
  [1, 12, 13, 15],
  [2, 3, 5, 10],
  [2, 3, 9, 13],
  [2, 4, 7, 17],
  [2, 6, 8, 11],
  [2, 6, 14, 15],
  [2, 10, 11, 17],
  [2, 12, 16, 18],
  [2, 13, 14, 16],
  [3, 4, 6, 11],
  [3, 4, 10, 14],
  [3, 5, 8, 18],
  [3, 7, 9, 12],
  [3, 7, 15, 16],
  [3, 11, 12, 18],
  [3, 14, 15, 17],
  [4, 5, 7, 12],
  [4, 5, 11, 15],
  [4, 8, 10, 13],
  [4, 8, 16, 17],
  [4, 15, 16, 18],
  [5, 6, 8, 13],
  [5, 6, 12, 16],
  [5, 9, 11, 14],
  [5, 9, 17, 18],
  [6, 7, 9, 14],
  [6, 7, 13, 17],
  [6, 10, 12, 15],
  [7, 8, 10, 15],
  [7, 8, 14, 18],
  [7, 11, 13, 16],
  [8, 9, 11, 16],
  [8, 12, 14, 17],
  [9, 10, 12, 17],
  [9, 13, 15, 18],
  [10, 11, 13, 18],
  [0, 1, 12],
  [0, 2, 16],
  [0, 3, 5],
  [0, 4, 10],
  [0, 6, 15],
  [0, 7, 8],
  [0, 9, 13],
  [0, 11, 18],
  [0, 14, 17],
  [1, 2, 13],
  [1, 3, 17],
  [1, 4, 6],
  [1, 5, 11],
  [1, 7, 16],
  [1, 8, 9],
  [1, 10, 14],
  [1, 15, 18],
  [2, 3, 14],
  [2, 4, 18],
  [2, 5, 7],
  [2, 6, 12],
  [2, 8, 17],
  [2, 9, 10],
  [2, 11, 15],
  [3, 4, 15],
  [3, 6, 8],
  [3, 7, 13],
  [3, 9, 18],
  [3, 10, 11],
  [3, 12, 16],
  [4, 5, 16],
  [4, 7, 9],
  [4, 8, 14],
  [4, 11, 12],
  [4, 13, 17],
  [5, 6, 17],
  [5, 8, 10],
  [5, 9, 15],
  [5, 12, 13],
  [5, 14, 18],
  [6, 7, 18],
  [6, 9, 11],
  [6, 10, 16],
  [6, 13, 14],
  [7, 10, 12],
  [7, 11, 17],
  [7, 14, 15],
  [8, 11, 13],
  [8, 12, 18],
  [8, 15, 16],
  [9, 12, 14],
  [9, 16, 17],
  [10, 13, 15],
  [10, 17, 18],
  [11, 14, 16],
  [12, 15, 17],
  [13, 16, 18],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 41, 42,
   43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71,
   72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107,
   108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130,
   131, 132],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32,
   33, 34, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 67, 71,
   72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 103,
   104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 130, 131,
   132],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32,
   33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 47, 48, 50, 51, 52, 53, 55, 56, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68,
   69, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102,
   103, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 122, 124, 125, 126, 127, 128, 129, 131,
   132],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34,
   35, 36, 37, 38, 39, 40, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71,
   72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 100, 101, 102, 103, 104, 105, 106, 107,
   108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130,
   131, 132],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32,
   34, 35, 36, 37, 38, 39, 40, 43, 44, 45, 46, 47, 48, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71,
   72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 106, 107, 108,
   109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131,
   132],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32,
   33, 35, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 49, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 64, 66, 67, 68, 70,
   71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102,
   103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 116, 117, 118, 120, 121, 123, 124, 125, 127, 128, 129, 131,
   132]]

/-- The block `(c, j)` of the elements 19, ..., 132. -/
def blockOf : List Bk := [
  (3, 2), (0, 0), (15, 1), (2, 2), (13, 1), (0, 1), (12, 0), (0, 2), (18, 0), (8, 0), (10, 1), (14, 2), (4, 2), (1,
  0), (16, 1), (14, 1), (1, 1), (13, 0), (1, 2), (9, 0), (11, 1), (15, 2), (5, 2), (2, 0), (17, 1), (2, 1), (14, 0),
  (10, 0), (12, 1), (16, 2), (6, 2), (3, 0), (18, 1), (3, 1), (15, 0), (11, 0), (17, 2), (7, 2), (4, 0), (4, 1),
  (16, 0), (18, 2), (8, 2), (5, 0), (5, 1), (17, 0), (9, 2), (6, 0), (6, 1), (10, 2), (7, 0), (7, 1), (11, 2), (8,
  1), (12, 2), (9, 1), (13, 2), (17, 3), (6, 5), (9, 5), (11, 4), (7, 4), (5, 3), (1, 4), (16, 3), (4, 5), (18, 3),
  (7, 5), (10, 5), (12, 4), (8, 4), (6, 3), (2, 4), (5, 5), (0, 3), (8, 5), (11, 5), (13, 4), (9, 4), (7, 3), (3,
  4), (1, 3), (12, 5), (14, 4), (10, 4), (8, 3), (4, 4), (2, 3), (13, 5), (15, 4), (9, 3), (5, 4), (3, 3), (14, 5),
  (16, 4), (10, 3), (6, 4), (4, 3), (15, 5), (17, 4), (11, 3), (16, 5), (18, 4), (12, 3), (17, 5), (0, 4), (13, 3),
  (18, 5), (14, 3), (0, 5), (15, 3), (1, 5), (2, 5), (3, 5)]

/-- The place of the element `i` in `X + W0`. -/
def place (i : Fin 139) : U19 :=
  if h : i.val < 19 then pt ⟨i.val, h⟩
  else if i.val < 133 then bl (blockOf.getD (i.val - 19) (0, 0))
  else top (([1, 7, 11, 2, 3, 14] : List (Fin 19)).getD (i.val - 133) 0)

/-- The order of `X + W` as a computable test. -/
def leB : U19 → U19 → Bool
  | pt p, pt q => p == q
  | pt p, bl y => decide (mem p y)
  | pt _, top _ => true
  | bl _, pt _ => false
  | bl y, bl z => y == z
  | bl y, top v => !decide (mem v y)
  | top _, pt _ => false
  | top _, bl _ => false
  | top v, top w => v == w

theorem leB_iff (a b : U19) : leB a b = true ↔ a ≤ b := by
  cases a <;> cases b <;> simp [leB]

theorem table_check : ∀ j i : Fin 139,
    leB (place i) (place j) = (i.val == j.val || (order139.getD j.val []).contains i.val) := by decide +kernel

theorem table_lt : ∀ j : Fin 139, ∀ i ∈ order139.getD j.val [], i < j.val := by decide +kernel

theorem tops_check : ∀ i : Fin 139, (match place i with | top v => decide (v ∈ W0) | _ => true) = true := by
  decide +kernel

theorem place_le (i j : Fin 139) : place i ≤ place j ↔ i = j ∨ i.val ∈ order139.getD j.val [] := by
  rw [← leB_iff, table_check, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, Fin.ext_iff]

theorem place_inj : Function.Injective place := by
  intro i j h
  rcases (place_le i j).1 h.le with h1 | h1
  · exact h1
  · rcases (place_le j i).1 h.ge with h2 | h2
    · exact h2.symm
    · have := table_lt j _ h1
      have := table_lt i _ h2
      omega

theorem place_range : Set.range place = XW (W0 : Set (Fin 19)) := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · rintro _ ⟨i, rfl⟩
    have h := tops_check i
    cases hp : place i with
    | pt p => exact pt_mem p
    | bl y => exact (bl_mem y).2 trivial
    | top v => rw [hp] at h; exact (top_mem v).2 (by simpa using h)
  · rw [ncard_XW, ncard_coe_finset, ← image_univ, ncard_image_of_injective _ place_inj, ncard_univ, Nat.card_fin]
    decide

/-- Every order that is a copy of `X + W0` is a witness. -/
theorem witness_of_copy (α : Type) [PartialOrder α] [Finite α] (g : α → U19) (hle : ∀ a b, g a ≤ g b ↔ a ≤ b)
    (hr : Set.range g = XW (W0 : Set (Fin 19))) : downsets 135 α = Gamma135 := by
  have hr' : Set.range (OrderEmbedding.ofMapLEIff g hle) = XW (W0 : Set (Fin 19)) := hr
  rw [← witness139]
  ext p
  rw [mem_downsets_emb (OrderEmbedding.ofMapLEIff g hle) (by rw [hr']; exact shape_univ_lower), hr',
    ← mem_downsets_sub _ shape_univ_lower]

/-- **The explicit order.** The table `order139` is a partial order on `{0, ..., 138}` and a witness of the node
`{A, B, C}` of Theorem 1: its down-sets with 135 elements are `A`, `B` and `C`. -/
theorem order139_witness : ∃ inst : PartialOrder (Fin 139),
    (∀ i j : Fin 139, inst.le i j ↔ i = j ∨ i.val ∈ order139.getD j.val []) ∧
    @downsets 135 (Fin 139) inst _ = Gamma135 :=
  ⟨PartialOrder.lift place place_inj, place_le,
    @witness_of_copy (Fin 139) (PartialOrder.lift place place_inj) _ place (fun _ _ => Iff.rfl) place_range⟩

/-! ## The blocks as in Section 4: `Δ(c,s) = {c+s, c+7s, c+11s}` -/

/-- `s` is a non-zero square modulo 19. -/
def IsSq (s : Fin 19) : Prop := ∃ a : Fin 19, a ≠ 0 ∧ s = a * a
instance (s : Fin 19) : Decidable (IsSq s) := inferInstanceAs (Decidable (∃ a : Fin 19, a ≠ 0 ∧ s = a * a))

/-- The four-blocks are the sets `Δ(c,s) ∪ {c}`, `s` a non-zero square. -/
theorem four_blocks :
    (∀ c : Fin 19, ∀ j : Fin 6, j.val < 3 → ∃ s, IsSq s ∧
      ∀ v, mem v (c, j) ↔ v = c ∨ v = c + s ∨ v = c + 7 * s ∨ v = c + 11 * s) ∧
    (∀ c s : Fin 19, IsSq s → ∃ j : Fin 6, j.val < 3 ∧
      ∀ v, mem v (c, j) ↔ v = c ∨ v = c + s ∨ v = c + 7 * s ∨ v = c + 11 * s) := by
  constructor <;> decide +kernel

/-- The three-blocks are the sets `Δ(c,s)`, `s` not zero and not a square. -/
theorem three_blocks :
    (∀ c : Fin 19, ∀ j : Fin 6, 3 ≤ j.val → ∃ s, s ≠ 0 ∧ ¬ IsSq s ∧
      ∀ v, mem v (c, j) ↔ v = c + s ∨ v = c + 7 * s ∨ v = c + 11 * s) ∧
    (∀ c s : Fin 19, s ≠ 0 → ¬ IsSq s → ∃ j : Fin 6, 3 ≤ j.val ∧
      ∀ v, mem v (c, j) ↔ v = c + s ∨ v = c + 7 * s ∨ v = c + 11 * s) := by
  constructor <;> decide +kernel

/-- Different labels `(c, j)` give different blocks, so there are 57 + 57 of them. -/
theorem blocks_distinct (y z : Bk) (h : ∀ v, mem v y ↔ mem v z) : y = z := by
  have key : ∀ j j' : Fin 6, ∀ d : Fin 19, (∀ x, mem x (0, j) ↔ mem x (d, j')) → d = 0 ∧ j = j' := by
    decide +kernel
  obtain ⟨c, j⟩ := y
  obtain ⟨c', j'⟩ := z
  obtain ⟨h1, h2⟩ := key j j' (c' - c) (fun x => by
    rw [← mem_add0 x c j, ← mem_add x c c' j']; exact h _)
  have h3 : ∀ c c' : Fin 19, c' - c = 0 → c = c' := by decide +kernel
  rw [h2, h3 c c' h1]

end Covtree

#print axioms Covtree.order139_witness
#print axioms Covtree.four_blocks
#print axioms Covtree.three_blocks
#print axioms Covtree.blocks_distinct
