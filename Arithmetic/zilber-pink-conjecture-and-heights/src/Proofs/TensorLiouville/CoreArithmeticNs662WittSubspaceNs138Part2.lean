module

public import Proofs.CoreArithmetic.CoreArithmeticNs662CoreArithmetic324Part2
public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiSetsConvexMeasureEqPart2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
open Flat (PolynomialRingsNs1990)
variable {E : Finset ℝ}

structure WittSubspaceNs138 (E : Finset ℝ) (n : ℕ) (e : Fin (n + 1) → ℝ) : Prop where
  mono : StrictMono e
  zero : e 0 = 0
  image : (univ.image fun α : Fin n => e α.succ) = E

theorem tensor_liouville_exists_lem_56 (hE : ∀ a ∈ E, 0 < a) : ∃ n e, WittSubspaceNs138 E n e :=
  ⟨E.card, Fin.cons 0 (E.orderEmbOfFin rfl),
    Fin.strictMono_cons.2
      ⟨fun j => hE _ (E.orderEmbOfFin_mem rfl j), (E.orderEmbOfFin rfl).strictMono⟩,
    Fin.cons_zero _ _, by simpa using E.image_orderEmbOfFin_univ rfl⟩

namespace WittSubspaceNs138
variable {n : ℕ} {e : Fin (n + 1) → ℝ} (h : WittSubspaceNs138 E n e)
include h

theorem lin_indep_matrix_det_exists_lem {a : ℝ} (ha : a ∈ E) : ∃ α : Fin n, e α.succ = a := by
  rw [← h.image] at ha
  simpa using ha

theorem tensor_liouville_le_lem_6 (k : Fin (n + 1)) : 0 ≤ e k :=
  h.zero.symm.trans_le (h.mono.monotone (Fin.zero_le _))

theorem nat_deg_exists_lem_2 (a : ℝ) (ha : a ∈ E) : 0 < a := by
  obtain ⟨α, rfl⟩ := h.lin_indep_matrix_det_exists_lem ha
  exact h.zero.symm.trans_lt (h.mono (Fin.succ_pos α))

theorem tensor_liouville_le_lem (a : ℝ) (ha : a ∈ E) : a ≤ e (Fin.last n) := by
  obtain ⟨α, rfl⟩ := h.lin_indep_matrix_det_exists_lem ha
  exact h.mono.monotone (Fin.le_last _)

theorem abs_sum_eq_zero_lem_2 (k : Fin (n + 1)) : e k = 0 ∨ e k ∈ E := by
  refine Fin.cases (.inl h.zero) (fun α => .inr ?_) k
  exact h.image ▸ mem_image_of_mem _ (mem_univ α)

theorem sum_mem_lem_2082 : ∑ α : Fin n, (e α.succ - e α.castSucc) = e (Fin.last n) := by
  rw [sum_sub_distrib]
  linarith [Fin.sum_univ_succ e, Fin.sum_univ_castSucc e, h.zero]

theorem abel (l : Fin (n + 2) → ℝ) (hl : l (Fin.last _) = 0) :
    ∑ k : Fin (n + 1), e k * (l k.castSucc - l k.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * l α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [h.zero, zero_mul, zero_add, Fin.succ_last, hl, mul_zero, add_zero, Fin.succ_castSucc]

end WittSubspaceNs138

open Classical in
def IsAbsLePred180 (E : Finset ℝ) (y : ℝ) : Finset (CombinatoricsGraphStruct42 E) :=
  {p | ∀ a, p = .inr a → (a : ℝ) ≤ y}

theorem tensor_liouville_iff_lem_12 {y : ℝ} (b : Bool) : .inl b ∈ IsAbsLePred180 E y := by
  simp [IsAbsLePred180]

theorem tensor_liouville_iff_lem_56 {y : ℝ} {a : E} : .inr a ∈ IsAbsLePred180 E y ↔ (a : ℝ) ≤ y := by
  simp only [IsAbsLePred180, mem_filter, mem_univ, true_and, Sum.inr.injEq]
  exact ⟨fun h => h a rfl, fun h b hb => hb ▸ h⟩

theorem abs_le_lem_2114 (hE : ∀ a ∈ E, 0 < a) : coreArithmeticDef_324 E = IsAbsLePred180 E 0 := by
  ext ((_ | _) | a) <;> simp [coreArithmeticDef_324, tensor_liouville_iff_lem_12, tensor_liouville_iff_lem_56, hE]

theorem abs_le_lem_22 {y : ℝ} (hy : ∀ a ∈ E, a ≤ y) : univ = IsAbsLePred180 E y := by
  ext ((_ | _) | a) <;> simp [tensor_liouville_iff_lem_12, tensor_liouville_iff_lem_56, hy]

theorem log_exp_le_lem_174 (j : ℕ) : 0 ≤ absDef_16 j := Real.sqrt_nonneg _

private theorem core_arithmetic_mem_lem_140 {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) (w : ℝ) :
    (!₂[a * w, 0] : EuclideanPlaneR2) ∈ segment ℝ 0 !₂[y * w, 0] := by
  have hy0 : 0 < y := ha.trans_le hy
  refine ⟨1 - a / y, a / y, by rwa [sub_nonneg, div_le_one hy0], (div_pos ha hy0).le,
    by ring, ?_⟩
  ext i
  fin_cases i <;> simp
  field_simp

private theorem abs_eq_lem_18 (a b c d : ℝ) :
    dist (!₂[a, b] : EuclideanPlaneR2) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private theorem tensor_liouville_eq_zero_lem_70 : (0 : EuclideanPlaneR2) = !₂[0, 0] := by
  ext i
  fin_cases i <;> simp

variable (hE : ∀ a ∈ E, 0 < a) (j : ℕ) {L y : ℝ}
include hE

theorem tensor_liouville_eq_lem_106 (hL : 0 ≤ L) (hy : y = 0 ∨ y ∈ E) :
    PolynomialRingsNs1990 (fun v : IsAbsLePred180 E y => absDef_260 E j L v) =
      (L + y * absDef_16 j + √(L ^ 2 + (y * absDef_16 j) ^ 2)) / 2 := by
  have hw : 0 ≤ y * absDef_16 j := mul_nonneg (hy.elim (·.ge) fun h => (hE y h).le) (log_exp_le_lem_174 j)
  trans PolynomialRingsNs1990 ![(0 : EuclideanPlaneR2), !₂[0, L], !₂[y * absDef_16 j, 0]]
  · apply le_antisymm <;> apply convex_measure_le_lem_1976
    · rintro ⟨(_ | _) | a, core_arithmetic_eq_lem_15176⟩
      · exact subset_convexHull ℝ _ ⟨0, rfl⟩
      · exact subset_convexHull ℝ _ ⟨1, rfl⟩
      · refine segment_subset_convexHull ?_ ?_ (core_arithmetic_mem_lem_140 (hE _ a.2) (tensor_liouville_iff_lem_56.1 core_arithmetic_eq_lem_15176) _)
        exacts [⟨0, rfl⟩, ⟨2, rfl⟩]
    · intro v
      fin_cases v
      · exact subset_convexHull ℝ _ ⟨⟨.inl false, tensor_liouville_iff_lem_12 _⟩, rfl⟩
      · exact subset_convexHull ℝ _ ⟨⟨.inl true, tensor_liouville_iff_lem_12 _⟩, rfl⟩
      · rcases hy with rfl | hy
        · refine subset_convexHull ℝ _ ⟨⟨.inl false, tensor_liouville_iff_lem_12 _⟩, ?_⟩
          simp [absDef_260, tensor_liouville_eq_zero_lem_70]
        · exact subset_convexHull ℝ _ ⟨⟨.inr ⟨y, hy⟩, tensor_liouville_iff_lem_56.2 le_rfl⟩, rfl⟩
  rw [integrable_abs_eq_lem_2, tensor_liouville_eq_zero_lem_70]
  simp [abs_eq_lem_18, Real.sqrt_sq hL, Real.sqrt_sq hw, abs_of_nonneg hL, abs_of_nonneg hw, add_comm,
    add_left_comm, add_assoc]

theorem tensor_liouville_le_lem_24 (hy0 : 0 ≤ y) (hy : ∀ a ∈ E, a ≤ y) :
    PolynomialRingsNs1990 (fun v : ArtinGaloisStruct12 E => absDef_260 E j L v) ≤ y * absDef_16 j := by
  refine (convex_measure_le_lem_1976 _ ![(0 : EuclideanPlaneR2), !₂[y * absDef_16 j, 0]] ?_).trans_eq ?_
  · rintro ⟨(_ | _) | a, core_arithmetic_eq_lem_15176⟩
    · exact subset_convexHull ℝ _ ⟨0, rfl⟩
    · simp [ArtinGaloisStruct12] at core_arithmetic_eq_lem_15176
    · refine segment_subset_convexHull ?_ ?_ (core_arithmetic_mem_lem_140 (hE _ a.2) (hy _ a.2) _)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  rw [convex_measure_eq_lem_4960, tensor_liouville_eq_zero_lem_70]
  simp [abs_eq_lem_18, Real.sqrt_sq (mul_nonneg hy0 (log_exp_le_lem_174 j))]

omit hE

def TensorLiouvilleNs148 (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)) (j : ℕ) (L : ℝ) : Prop :=
  ∀ S : Finset (CombinatoricsGraphStruct42 E), .inl false ∈ S → φ.g S = PolynomialRingsNs1990 fun v : S => absDef_260 E j L v

namespace TensorLiouvilleNs148
variable {j} {φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)} (h : TensorLiouvilleNs148 φ j L) {n : ℕ} {e : Fin (n + 1) → ℝ}
  (he : WittSubspaceNs138 E n e) (hL : 0 < L)
include h he hL

theorem tensor_liouville_le_lem_142 (k : Fin (n + 1)) : L + e k * absDef_16 j / 2 ≤ φ.g (IsAbsLePred180 E (e k)) ∧
    φ.g (IsAbsLePred180 E (e k)) ≤ L + e k * absDef_16 j / 2 + (e (Fin.last n) * absDef_16 j) ^ 2 / (4 * L) := by
  rw [h _ (tensor_liouville_iff_lem_12 _), tensor_liouville_eq_lem_106 he.nat_deg_exists_lem_2 j hL.le (he.abs_sum_eq_zero_lem_2 k)]
  have h1 : L ≤ √(L ^ 2 + (e k * absDef_16 j) ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have h2 := (convex_measure_le_lem_810 (x := e k * absDef_16 j) hL).2
  have h3 : (e k * absDef_16 j) ^ 2 / (2 * L) / 2 ≤ (e (Fin.last n) * absDef_16 j) ^ 2 / (4 * L) := by
    rw [div_div, show 2 * L * 2 = 4 * L by ring]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (he.tensor_liouville_le_lem_6 k) (log_exp_le_lem_174 j))
      (mul_le_mul_of_nonneg_right (he.mono.monotone (Fin.le_last k)) (log_exp_le_lem_174 j)) 2) (by linarith)
  constructor <;> linarith

theorem abs_le_lem_2114 : φ.g (coreArithmeticDef_324 E) = L := by
  rw [CoreArithmeticNs662.abs_le_lem_2114 he.nat_deg_exists_lem_2, h _ (tensor_liouville_iff_lem_12 _), tensor_liouville_eq_lem_106 he.nat_deg_exists_lem_2 j hL.le (.inl rfl),
    zero_mul, zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq hL.le]
  ring

theorem tensor_liouville_le_lem_156 : φ.g univ ≤ L + e (Fin.last n) * absDef_16 j := by
  have hX := mul_nonneg (he.tensor_liouville_le_lem_6 (Fin.last n)) (log_exp_le_lem_174 j)
  rw [CoreArithmeticNs662.abs_le_lem_22 he.tensor_liouville_le_lem, h _ (tensor_liouville_iff_lem_12 _),
    tensor_liouville_eq_lem_106 he.nat_deg_exists_lem_2 j hL.le (he.abs_sum_eq_zero_lem_2 _)]
  have : √(L ^ 2 + (e (Fin.last n) * absDef_16 j) ^ 2) ≤ L + e (Fin.last n) * absDef_16 j :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

omit hL in
theorem witt_subspace_le_lem_906 : φ.g (ArtinGaloisStruct12 E) ≤ e (Fin.last n) * absDef_16 j := by
  rw [h _ core_arithmetic_iff_lem_454]
  exact tensor_liouville_le_lem_24 he.nat_deg_exists_lem_2 j (he.tensor_liouville_le_lem_6 _) he.tensor_liouville_le_lem

end TensorLiouvilleNs148
end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
