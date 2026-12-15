import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart3
import Proofs.PolynomialRings.HyperbolicTransPart2
import Proofs.SchemesCurves.HyperbolicMvpolyPoly332

noncomputable section

open Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic

namespace MatrixLinearNs1580

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem matrix_det_ne_zero_of_lin_indep_lem_8 {m N : ℕ} (B : Fin m → Fin N → K) (hB : LinearIndependent K B) :
    ∃ α : Fin m → Fin N, mvpolyPolyMvpolyDef B α ≠ 0 := by
  classical
  let A : Matrix (Fin m) (Fin N) K := Matrix.of B
  have hrank : A.rank = m := by
    rw [LinearIndependent.rank_matrix (M := A) hB, Fintype.card_fin]
  rw [Matrix.rank_eq_finrank_span_cols] at hrank
  obtain ⟨κ, a, ha, mvpoly_poly_submodule_exists_lem_6, hli⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = m := by
    rw [← finrank_span_eq_card hli, mvpoly_poly_submodule_exists_lem_6, hrank]
  let e : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hS : LinearIndependent K (Matrix.of fun i b => B i ((a ∘ e) b)).col :=
    hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hS)).ne_zero

def constants_2 (E : Derivation k K K) : IntermediateField k K where
  carrier := {z | E z = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [Derivation.leibniz, ha, hb]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [ha, hb]
  zero_mem' := by simp
  algebraMap_mem' r := E.map_algebraMap r
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    simp [Derivation.leibniz_inv, ha]

theorem matrix_linear_eq_zero_lem_1660 {ι : Type} (x : ι → K) (hx : IntermediateField.adjoin k (Set.range x) = ⊤)
    (E : Derivation k K K) (h : ∀ i, E (x i) = 0) (z : K) : E z = 0 := by
  have hle : IntermediateField.adjoin k (Set.range x) ≤ constants_2 E :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  rw [hx] at hle
  exact hle IntermediateField.mem_top

theorem lin_indep_prop_lem_6 (Y : ArtinGaloisNs80 k K) {ξ : Fin n → K}
    {D : Fin n → Derivation k K K} (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0) :
    LinearIndependent K (schemesCurvesDef_514 Y.x D) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h_step_hyp_46074 : ∀ i, g 0 * Y.x i + ∑ j, g j.succ * D j (Y.x i) = 0 := by
    intro i
    have := congrFun hg i
    simpa [Fin.sum_univ_succ, schemesCurvesDef_514] using this
  have h0 : g 0 = 0 := by simpa [Y.x_zero] using h_step_hyp_46074 0
  let E : Derivation k K K := ∑ j, g j.succ • D j
  have hE : ∀ z, E z = ∑ j, g j.succ * D j z := by
    intro z
    simp [E]
  have h_eq_hyp_752 : ∀ z, E z = 0 :=
    matrix_linear_eq_zero_lem_1660 Y.x Y.adjoin_x E fun i => by simpa [hE, h0] using h_step_hyp_46074 i
  have hs : ∀ m : Fin n, g m.succ = 0 := by
    intro m
    have := h_eq_hyp_752 (ξ m)
    simpa [hE, hD] using this
  intro i
  cases i using Fin.cases with
  | zero => exact h0
  | succ m => exact hs m

def matrix_linear_eq_lem_1298 (T : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.cons (Fin.cons 1 0) fun j => Fin.cons 0 (T j))

theorem matrix_det_sum_eq_lem_30 (T : Matrix (Fin n) (Fin n) K) : (matrix_linear_eq_lem_1298 T).det = T.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [matrix_linear_eq_lem_1298, Matrix.submatrix]
  rfl

theorem schemes_curves_eq_lem_3654 {N : ℕ} (x : Fin N → K) (D D' : Fin n → Derivation k K K)
    (T : Matrix (Fin n) (Fin n) K) (hT : ∀ j z, D' j z = ∑ m, T j m * D m z)
    (α : Fin (n + 1) → Fin N) :
    mvpolyPolyMvpolyDef (schemesCurvesDef_514 x D') α = T.det * mvpolyPolyMvpolyDef (schemesCurvesDef_514 x D) α := by
  have h_eq_hyp_8270 : (Matrix.of fun a b => schemesCurvesDef_514 x D' a (α b)) =
      matrix_linear_eq_lem_1298 T * Matrix.of fun a b => schemesCurvesDef_514 x D a (α b) := by
    ext a b
    cases a using Fin.cases with
    | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, matrix_linear_eq_lem_1298, schemesCurvesDef_514]
    | succ j => simp [Matrix.mul_apply, Fin.sum_univ_succ, matrix_linear_eq_lem_1298, schemesCurvesDef_514, hT]
  rw [mvpolyPolyMvpolyDef, mvpolyPolyMvpolyDef, h_eq_hyp_8270, Matrix.det_mul, matrix_det_sum_eq_lem_30]

end MatrixLinearNs1580

open MatrixLinearNs1580

theorem matrix_linear_eq_lem_852 : IsCoreArithmeticEqPred2032 := by
  intro h_step_hyp_54414 k K _ _ _ _ n Y hK
  classical
  obtain ⟨h_step_hyp_62758, h_ne_zero_hyp_416⟩ := hK
  obtain ⟨CoreArithmeticNs646, hD0⟩ := schemes_curves_eq_lem_788 h_ne_zero_hyp_416
  obtain ⟨α0, hα0⟩ := matrix_det_ne_zero_of_lin_indep_lem_8 _ (lin_indep_prop_lem_6 Y hD0)
  let z : Fin (Y.M + 1) × (Fin (n + 1) → Fin (Y.M + 1)) → K := fun p =>
    Y.x p.1 * mvpolyPolyMvpolyDef (schemesCurvesDef_514 Y.x CoreArithmeticNs646) p.2
  have h_step_hyp_21172 : z (0, α0) ≠ 0 := by simp [z, Y.x_zero, hα0]
  have hadj : IntermediateField.adjoin k (Set.range fun p => z p / z (0, α0)) = ⊤ := by
    rw [eq_top_iff, ← Y.adjoin_x]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨b, rfl⟩
    exact ⟨(b, α0), by simp [z, Y.x_zero, hα0]⟩
  obtain ⟨ζ, h_mem_hyp_2074, prop_fld_972, hbasis, hdom⟩ := h_step_hyp_54414 k K _ n z (0, α0) ⟨h_step_hyp_62758, h_ne_zero_hyp_416⟩ h_step_hyp_21172 hadj
  obtain ⟨D, hD⟩ := schemes_curves_eq_lem_788 hbasis
  let T : Matrix (Fin n) (Fin n) K := Matrix.of fun j m => CoreArithmeticNs646 j (ζ m.succ / ζ 0)
  have hT : ∀ j w, CoreArithmeticNs646 j w = ∑ m, T j m * D m w := fun j w => sum_eq_lem_2550 hbasis hD (CoreArithmeticNs646 j) w
  have diff_det_eq_of_matrix_lem_6 : T.det ≠ 0 := by
    let S : Matrix (Fin n) (Fin n) K := Matrix.of fun m j => D m (h_step_hyp_62758 j)
    have hTS : T * S = 1 := by
      ext j j'
      have h := hD0 j' j
      rw [hT] at h
      simp only [T, Matrix.of_apply] at h
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [T, S, Matrix.of_apply]
      rw [h]
      by_cases hj : j = j'
      · simp [hj]
      · simp [hj, Ne.symm hj]
    exact left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hTS, Matrix.det_one])
  have h_step_hyp_22058 := schemes_curves_eq_lem_3654 Y.x D CoreArithmeticNs646 T hT
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (h_mem_hyp_2074 i)
  have zmodDef_48 : ∀ i, (Fin.cons 1 (fun j => ζ j.succ / ζ 0) : Fin (n + 1) → K) i * (ζ 0 / T.det) =
      (T.det)⁻¹ * ζ i := by
    intro i
    cases i using Fin.cases with
    | zero => simp; ring
    | succ j => simp; field_simp
  refine ⟨fun j => ζ j.succ / ζ 0, D, fun i a α => c i (a, α), ζ 0 / T.det, hbasis, hD,
    div_ne_zero prop_fld_972 diff_det_eq_of_matrix_lem_6, ?_, ?_⟩
  · intro i
    rw [zmodDef_48, ← hc i]
    simp only [derivDef_2, z, h_step_hyp_22058, Fintype.sum_prod_type, Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
    field_simp
  · intro a α
    have h := (hdom (a, α)).polynomial_rings_eq_lem_82 (T.det)⁻¹
    simp only [z, h_step_hyp_22058] at h
    convert h using 1
    · funext i
      exact zmodDef_48 i
    · field_simp

end Arithmetic2.Hyperbolic
