module

public import Proofs.CoreArithmetic.CoreArithmeticNs662CoreArithmetic324
public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiSetsConvexMeasureEq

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

theorem tensor_liouville_exists_lem_56 (hE : ∀ a ∈ E, 0 < a) : ∃ n e, WittSubspaceNs138 E n e := by
  refine ⟨#E, Fin.cons 0 (E.orderEmbOfFin rfl), Fin.strictMono_cons.2 ⟨fun _ => hE _ (by simp), ?_⟩, rfl, ?_⟩
  · exact (E.orderEmbOfFin rfl).strictMono
  · simp

namespace WittSubspaceNs138
variable {n : ℕ} {e : Fin (n + 1) → ℝ} (h : WittSubspaceNs138 E n e)
include h

theorem lin_indep_matrix_det_exists_lem {a : ℝ} (ha : a ∈ E) : ∃ α : Fin n, e α.succ = a := by simpa [← h.image] using ha

theorem tensor_liouville_le_lem_6 (k : Fin (n + 1)) : 0 ≤ e k := h.zero ▸ h.mono.monotone (Fin.zero_le k)

theorem nat_deg_exists_lem_2 (a : ℝ) (ha : a ∈ E) : 0 < a := by
  obtain ⟨α, rfl⟩ := h.lin_indep_matrix_det_exists_lem ha
  exact h.zero ▸ h.mono (Fin.succ_pos α)

theorem tensor_liouville_le_lem (a : ℝ) (ha : a ∈ E) : a ≤ e (Fin.last n) := by
  obtain ⟨α, rfl⟩ := h.lin_indep_matrix_det_exists_lem ha
  exact h.mono.monotone (Fin.le_last _)

theorem abs_sum_eq_zero_lem_2 (k : Fin (n + 1)) : e k = 0 ∨ e k ∈ E := by
  cases k using Fin.cases with
  | zero => exact .inl h.zero
  | succ α => exact .inr (h.image ▸ mem_image_of_mem _ (mem_univ α))

theorem sum_mem_lem_2082 : ∑ α : Fin n, (e α.succ - e α.castSucc) = e (Fin.last n) := by
  have h1 := Fin.sum_univ_succ e
  have h2 := Fin.sum_univ_castSucc e
  rw [sum_sub_distrib]
  linarith [h.zero]

theorem abel (l : Fin (n + 2) → ℝ) (hl : l (Fin.last _) = 0) :
    ∑ k : Fin (n + 1), e k * (l k.castSucc - l k.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * l α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc fun k => e k * l k.succ, h.zero, Fin.succ_last, hl]
  simp only [zero_mul, mul_zero, zero_add, add_zero, Fin.succ_castSucc]

end WittSubspaceNs138

open Classical in
def IsAbsLePred180 (E : Finset ℝ) (y : ℝ) : Finset (CombinatoricsGraphStruct42 E) := {p | ∀ a, p = .inr a → (a : ℝ) ≤ y}

theorem tensor_liouville_iff_lem_12 {y : ℝ} (b : Bool) : .inl b ∈ IsAbsLePred180 E y := by simp [IsAbsLePred180]

theorem tensor_liouville_iff_lem_56 {y : ℝ} {a : E} : .inr a ∈ IsAbsLePred180 E y ↔ (a : ℝ) ≤ y := by
  simp only [IsAbsLePred180, mem_filter, mem_univ, true_and, Sum.inr.injEq, forall_eq']

theorem abs_le_lem_2114 (hE : ∀ a ∈ E, 0 < a) : coreArithmeticDef_324 E = IsAbsLePred180 E 0 := by
  ext (b | a)
  · cases b <;> simp [coreArithmeticDef_324, tensor_liouville_iff_lem_12]
  · simp [coreArithmeticDef_324, tensor_liouville_iff_lem_56, hE a a.2]

theorem abs_le_lem_22 {y : ℝ} (hy : ∀ a ∈ E, a ≤ y) : univ = IsAbsLePred180 E y := by
  ext (b | a)
  · simp [tensor_liouville_iff_lem_12]
  · simp [tensor_liouville_iff_lem_56, hy a a.2]

theorem log_exp_le_lem_174 (j : ℕ) : 0 ≤ absDef_16 j := Real.sqrt_nonneg _

private theorem core_arithmetic_mem_lem_140 {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) (w : ℝ) :
    (!₂[a * w, 0] : EuclideanPlaneR2) ∈ segment ℝ 0 !₂[y * w, 0] := by
  have h0 : 0 < y := ha.trans_le hy
  refine ⟨1 - a / y, a / y, sub_nonneg.2 ((div_le_one h0).2 hy), by positivity, by ring, ?_⟩
  ext i
  fin_cases i
  · simp
    field_simp
  · simp

private theorem abs_eq_lem_18 (a b c d : ℝ) : dist (!₂[a, b] : EuclideanPlaneR2) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Real.dist_eq]

private theorem tensor_liouville_eq_zero_lem_70 : (0 : EuclideanPlaneR2) = !₂[0, 0] := by
  ext i
  fin_cases i <;> rfl

variable (hE : ∀ a ∈ E, 0 < a) (j : ℕ) {L y : ℝ}
include hE

theorem tensor_liouville_eq_lem_106 (hL : 0 ≤ L) (hy : y = 0 ∨ y ∈ E) :
    PolynomialRingsNs1990 (fun v : IsAbsLePred180 E y => absDef_260 E j L v) = (L + y * absDef_16 j + √(L ^ 2 + (y * absDef_16 j) ^ 2)) / 2 := by
  have hy0 : 0 ≤ y * absDef_16 j := mul_nonneg (hy.elim ge_of_eq fun h => (hE y h).le) (log_exp_le_lem_174 j)
  have h1 : PolynomialRingsNs1990 (fun v : IsAbsLePred180 E y => absDef_260 E j L v) = PolynomialRingsNs1990 ![0, !₂[0, L], !₂[y * absDef_16 j, 0]] := by
    refine le_antisymm (convex_measure_le_lem_1976 _ _ ?_) (convex_measure_le_lem_1976 _ _ fun v => subset_convexHull _ _ ?_)
    · rintro ⟨(_ | _) | a, core_arithmetic_eq_lem_15176⟩
      · exact subset_convexHull _ _ ⟨0, rfl⟩
      · exact subset_convexHull _ _ ⟨1, rfl⟩
      · exact segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 2)
          (core_arithmetic_mem_lem_140 (hE a a.2) (tensor_liouville_iff_lem_56.1 core_arithmetic_eq_lem_15176) _)
    · fin_cases v
      · exact ⟨⟨_, tensor_liouville_iff_lem_12 false⟩, rfl⟩
      · exact ⟨⟨_, tensor_liouville_iff_lem_12 true⟩, rfl⟩
      · rcases hy with rfl | hy
        · exact ⟨⟨_, tensor_liouville_iff_lem_12 false⟩, by simpa [absDef_260] using tensor_liouville_eq_zero_lem_70⟩
        · exact ⟨⟨.inr ⟨y, hy⟩, tensor_liouville_iff_lem_56.2 le_rfl⟩, rfl⟩
  rw [h1, integrable_abs_eq_lem_2, tensor_liouville_eq_zero_lem_70, abs_eq_lem_18, abs_eq_lem_18, abs_eq_lem_18]
  simp only [sub_self, zero_sub, sub_zero, even_two, Even.neg_pow, zero_pow two_ne_zero, zero_add, add_zero]
  rw [Real.sqrt_sq hL, Real.sqrt_sq hy0, add_comm (_ ^ 2)]
  ring

theorem tensor_liouville_le_lem_24 (hy0 : 0 ≤ y) (hy : ∀ a ∈ E, a ≤ y) :
    PolynomialRingsNs1990 (fun v : ArtinGaloisStruct12 E => absDef_260 E j L v) ≤ y * absDef_16 j := by
  refine (convex_measure_le_lem_1976 _ ![0, !₂[y * absDef_16 j, 0]] ?_).trans_eq ?_
  · rintro ⟨(_ | _) | a, core_arithmetic_eq_lem_15176⟩
    · exact subset_convexHull _ _ ⟨0, rfl⟩
    · simp [ArtinGaloisStruct12] at core_arithmetic_eq_lem_15176
    · exact segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 1)
        (core_arithmetic_mem_lem_140 (hE a a.2) (hy a a.2) _)
  · rw [convex_measure_eq_lem_4960, tensor_liouville_eq_zero_lem_70, abs_eq_lem_18]
    simpa using Real.sqrt_sq (mul_nonneg hy0 (log_exp_le_lem_174 j))

omit hE

def TensorLiouvilleNs148 (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)) (j : ℕ) (L : ℝ) : Prop :=
  ∀ S : Finset (CombinatoricsGraphStruct42 E), .inl false ∈ S → φ.g S = PolynomialRingsNs1990 fun v : S => absDef_260 E j L v

namespace TensorLiouvilleNs148
variable {j} {φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)} (h : TensorLiouvilleNs148 φ j L) {n : ℕ} {e : Fin (n + 1) → ℝ} (he : WittSubspaceNs138 E n e) (hL : 0 < L)
include h he hL

theorem tensor_liouville_le_lem_142 (k : Fin (n + 1)) : L + e k * absDef_16 j / 2 ≤ φ.g (IsAbsLePred180 E (e k)) ∧
    φ.g (IsAbsLePred180 E (e k)) ≤ L + e k * absDef_16 j / 2 + (e (Fin.last n) * absDef_16 j) ^ 2 / (4 * L) := by
  rw [h _ (tensor_liouville_iff_lem_12 _), tensor_liouville_eq_lem_106 he.nat_deg_exists_lem_2 j hL.le (he.abs_sum_eq_zero_lem_2 k)]
  have h1 : L ≤ √(L ^ 2 + (e k * absDef_16 j) ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (e k * absDef_16 j)])
  have h2 := (convex_measure_le_lem_810 (x := e k * absDef_16 j) hL).2
  have h3 : (e k * absDef_16 j) ^ 2 / (2 * L) ≤ (e (Fin.last n) * absDef_16 j) ^ 2 / (2 * L) := by
    have := he.tensor_liouville_le_lem_6 k
    have := log_exp_le_lem_174 j
    have := he.mono.monotone (Fin.le_last k)
    gcongr
  have h4 : (e (Fin.last n) * absDef_16 j) ^ 2 / (2 * L) = 2 * ((e (Fin.last n) * absDef_16 j) ^ 2 / (4 * L)) := by
    field_simp
    ring
  constructor <;> linarith

theorem abs_le_lem_2114 : φ.g (coreArithmeticDef_324 E) = L := by
  rw [CoreArithmeticNs662.abs_le_lem_2114 he.nat_deg_exists_lem_2, h _ (tensor_liouville_iff_lem_12 _), tensor_liouville_eq_lem_106 he.nat_deg_exists_lem_2 j hL.le (.inl rfl)]
  simp [Real.sqrt_sq hL.le]

theorem tensor_liouville_le_lem_156 : φ.g univ ≤ L + e (Fin.last n) * absDef_16 j := by
  rw [abs_le_lem_22 he.tensor_liouville_le_lem, h _ (tensor_liouville_iff_lem_12 _), tensor_liouville_eq_lem_106 he.nat_deg_exists_lem_2 j hL.le (he.abs_sum_eq_zero_lem_2 _)]
  have h0 := mul_nonneg (he.tensor_liouville_le_lem_6 (Fin.last n)) (log_exp_le_lem_174 j)
  have : √(L ^ 2 + (e (Fin.last n) * absDef_16 j) ^ 2) ≤ L + e (Fin.last n) * absDef_16 j :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  linarith

omit hL in
theorem witt_subspace_le_lem_906 : φ.g (ArtinGaloisStruct12 E) ≤ e (Fin.last n) * absDef_16 j :=
  (h _ core_arithmetic_iff_lem_454).trans_le (tensor_liouville_le_lem_24 he.nat_deg_exists_lem_2 j (he.tensor_liouville_le_lem_6 _) he.tensor_liouville_le_lem)

end TensorLiouvilleNs148
end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
