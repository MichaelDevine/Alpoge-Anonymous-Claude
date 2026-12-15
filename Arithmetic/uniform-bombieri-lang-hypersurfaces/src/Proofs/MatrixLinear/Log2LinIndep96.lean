import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart3
import Proofs.MatrixLinear.HyperbolicMatrixDetNe
import Proofs.PolynomialRings.HyperbolicPolynomialRingsMem

noncomputable section

open Arithmetic2.V.SchemeSetting Arithmetic2.Hyperbolic.MatrixLinearNs1580 Arithmetic2.Hyperbolic.PolynomialRingsNs158

namespace Arithmetic2.Hyperbolic.Log2

namespace MatrixLinearNs582

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem lin_indep_prop_lem_96 {ξ : Fin n → K} {D : Fin n → Derivation k K K}
    (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0) : LinearIndependent K D := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (fun E : Derivation k K K => E (ξ i)) hg
  simpa [hD] using h

theorem det_eq_of_matrix_sum_lem_2 {P : ℕ} (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K)
    (D D' : Fin n → Derivation k K K) (T : Matrix (Fin n) (Fin n) K)
    (hT : ∀ j z, D' j z = ∑ m, T j m * D m z) (α : Fin (n + 1) → Fin P) :
    mvpolyPolyMvpolyDef (schemesCurvesDef_146 ω ε D') α = T.det * mvpolyPolyMvpolyDef (schemesCurvesDef_146 ω ε D) α := by
  have hD' : ∀ j, D' j = ∑ m, T j m • D m := fun j => by
    ext z
    simp [hT]
  have h_eq_hyp_8270 : (Matrix.of fun a b => schemesCurvesDef_146 ω ε D' a (α b)) =
      matrix_linear_eq_lem_1298 T * Matrix.of fun a b => schemesCurvesDef_146 ω ε D a (α b) := by
    ext a b
    cases a using Fin.cases with
    | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, matrix_linear_eq_lem_1298, schemesCurvesDef_146]
    | succ j => simp [Matrix.mul_apply, Fin.sum_univ_succ, matrix_linear_eq_lem_1298, schemesCurvesDef_146, hD']
  rw [mvpolyPolyMvpolyDef, mvpolyPolyMvpolyDef, h_eq_hyp_8270, Matrix.det_mul, matrix_det_sum_eq_lem_30]

variable [CharZero k]

theorem matrix_linear_exists_of_lin_indep_lem_2 (h_step_hyp_54414 : PolynomialRingsShiftNs) (Y : ArtinGaloisNs80 k K) {P : ℕ}
    (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) (hK : HasTrdeg k K n)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ D : Fin n → Derivation k K K, LinearIndependent K D →
      ∃ α, mvpolyPolyMvpolyDef (schemesCurvesDef_146 ω ε D) α ≠ 0) :
    ∃ (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K),
      IsSchemesCurvesPropPred110 Y.x ω ε ξ D l ζ := by
  classical
  obtain ⟨h_step_hyp_62758, h_ne_zero_hyp_416⟩ := hK
  obtain ⟨CoreArithmeticNs646, hD0⟩ := schemes_curves_eq_lem_788 h_ne_zero_hyp_416
  obtain ⟨α0, hα0⟩ := artin_galois_exists_of_submodule_matrix_lem CoreArithmeticNs646 (lin_indep_prop_lem_96 hD0)
  let z : Fin (Y.M + 1) × (Fin (n + 1) → Fin P) → K := fun p =>
    Y.x p.1 * mvpolyPolyMvpolyDef (schemesCurvesDef_146 ω ε CoreArithmeticNs646) p.2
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
  have h_step_hyp_22058 := det_eq_of_matrix_sum_lem_2 ω ε D CoreArithmeticNs646 T hT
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

theorem prod_eq_lem_522 {ξ : Fin n → K} {D : Fin n → Derivation k K K}
    (hξ : IsTranscendenceBasis k ξ) (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0)
    (z : Fin n → K) :
    WittSubspaceNs904.matrixDetDerivDef D z • wedgeD k n ξ = (∏ i, z i)⁻¹ • wedgeD k n z := by
  rw [matrix_det_eq_lem_58 hξ hD z, smul_smul]
  congr 1
  have h : (Matrix.of fun a i => D a (z i) / z i) =
      Matrix.of fun a i => (z i)⁻¹ * (Matrix.of fun a i => D a (z i)) a i := by
    ext a i
    simp [div_eq_inv_mul]
  rw [WittSubspaceNs904.matrixDetDerivDef, h, Matrix.det_mul_row, Finset.prod_inv_distrib]


theorem matrix_linear_prop_of_mvpoly_poly_lem_390 {Y₀ Y : ArtinGaloisNs80 k K} {s d r P : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {ω : Fin P → Derivation k K K →ₗ[K] K}
    {ε : Fin P → K} (hK : HasTrdeg k K n) (hML : IsMvpolyPolyPropPred116 Y₀ Y g d n r ω ε) {ξ : Fin n → K}
    {D : Fin n → Derivation k K K} {l : Fin (n + 1) → Fin (Y.M + 1) → (Fin (n + 1) → Fin P) → k}
    {ζ : K} (hN : IsSchemesCurvesPropPred110 Y.x ω ε ξ D l ζ) {m j : ℕ} {w : K} (hjm : j < m) (hw : w ≠ 0)
    (hS : AbelianHeightsNs520 k Y.x ξ ((r + 1) * m) j w) : IsLogGeneralType g d Y₀.x n := by
  obtain ⟨hξ, hD, hζ, h_step_hyp_18170, -⟩ := hN
  set T : PluriForm k K n m := PiTensorProduct.tprod K fun _ : Fin m => wedgeD k n ξ with hT
  set e : Fin (n + 1) → K := Fin.cons 1 ξ with he
  refine ⟨hK, m, fun i => (w * e i * ζ ^ m) • T, ⟨?_, ξ, hξ.1, fun i => ?_⟩, fun i O hO => ?_⟩
  · exact smul_ne_zero (mul_ne_zero (mul_ne_zero hw (by simp [he])) (pow_ne_zero _ hζ))
      (schemes_curves_ne_zero_lem_30 hξ m)
  · simp only [he, Fin.cons_succ, Fin.cons_zero, smul_smul]
    congr 1
    ring
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => O.valuation (Y.x b)
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (e i)
  have matrix_linear_le_lem_796 : 1 ≤ O.valuation (e i₀) := by simpa [he] using hi₀ 0
  have coeff_ne_zero_of_val_lem : e i₀ ≠ 0 := fun h => by simp [h] at matrix_linear_le_lem_796
  have hxb := Y.x_ne b
  have hy : ∀ a, Y.x a / Y.x b ∈ O := polynomial_rings_mem_of_val_lem_14 hxb hb
  obtain ⟨z, hz, hc⟩ := hML.2 O hO b hy
  choose c h_mem_hyp_2236 h_step_hyp_41072 using hc
  set C : K := ∑ a, ∑ α, algebraMap k K (l i₀ a α) * (Y.x a / Y.x b) * c α with hC
  have val_fld_5022 : C ∈ O :=
    sum_mem fun a _ => sum_mem fun α _ => mul_mem (mul_mem (hO _) (hy a)) (h_mem_hyp_2236 α)
  have h_eq_hyp_322 : e i₀ * ζ = C * Y.x b ^ (r + 1) * WittSubspaceNs904.matrixDetDerivDef D z := by
    rw [← h_step_hyp_18170 i₀]
    simp only [derivDef_2, h_step_hyp_41072, hC, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
    field_simp
    ring
  have hW : (e i₀ * ζ) • wedgeD k n ξ = (C * Y.x b ^ (r + 1) / ∏ i, z i) • wedgeD k n z := by
    rw [h_eq_hyp_322, mul_smul, prod_eq_lem_522 hξ hD z, smul_smul, div_eq_mul_inv]
  have hd : w * Y.x b ^ ((r + 1) * m) * e i / e i₀ ^ m ∈ O := by
    obtain ⟨i', hi'⟩ := hS b O hO
    have hpos : 0 < O.valuation (e i₀ ^ m) := by
      rw [map_pow]
      exact pow_pos (lt_of_lt_of_le zero_lt_one matrix_linear_le_lem_796) m
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hpos, map_mul]
    calc O.valuation (w * Y.x b ^ ((r + 1) * m)) * O.valuation (e i)
        ≤ O.valuation (e i₀) ^ j * O.valuation (e i₀) := by
          refine mul_le_mul' (hi'.trans ?_) (hi₀ i)
          rw [map_pow]
          exact pow_le_pow_left₀ zero_le (hi₀ i') j
      _ = O.valuation (e i₀) ^ (j + 1) := (pow_succ _ _).symm
      _ ≤ O.valuation (e i₀) ^ m := pow_le_pow_right₀ matrix_linear_le_lem_796 hjm
      _ = O.valuation (e i₀ ^ m) := (map_pow _ _ _).symm
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ (a : K) (v : ⋀[K]^n (Ω[K⁄k])),
      (PiTensorProduct.tprod K fun _ : Fin m => a • v : PluriForm k K n m) =
        a ^ m • PiTensorProduct.tprod K fun _ : Fin m => v := fun a v => by
    have h := (PiTensorProduct.tprod K).map_smul_univ (fun _ : Fin m => a) fun _ => v
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  refine ⟨1, fun _ => w * Y.x b ^ ((r + 1) * m) * e i / e i₀ ^ m * C ^ m, fun _ _ => z,
    fun _ => mul_mem hd (pow_mem val_fld_5022 m), fun _ _ i' => hz i', ?_⟩
  rw [Fin.sum_univ_one]
  beta_reduce
  have h1 : T = ((e i₀ * ζ) ^ m)⁻¹ • (PiTensorProduct.tprod K fun _ : Fin m =>
      (e i₀ * ζ) • wedgeD k n ξ : PluriForm k K n m) := by
    rw [mvpoly_poly_tot_deg_le_lem_206, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (mul_ne_zero coeff_ne_zero_of_val_lem hζ)), one_smul]
  rw [h1, hW, mvpoly_poly_tot_deg_le_lem_206, smul_smul, smul_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have h2 : e i₀ ^ m ≠ 0 := pow_ne_zero _ coeff_ne_zero_of_val_lem
  have h3 : ζ ^ m ≠ 0 := pow_ne_zero _ hζ
  rw [pow_mul, mul_pow, div_pow, mul_pow]
  field_simp

end MatrixLinearNs582

open MatrixLinearNs582

theorem matrix_linear_eq_lem_5804 : IsCoreArithmeticEqPred924 := by
  intro h_step_hyp_54414 k K _ _ _ _ Y₀ Y n s d r P g ω ε hK hML
  obtain ⟨ξ, D, l, ζ, hN⟩ := matrix_linear_exists_of_lin_indep_lem_2 h_step_hyp_54414 Y ω ε hK hML.1
  exact ⟨ξ, D, l, ζ, hN, fun m j w hjm hw hS => matrix_linear_prop_of_mvpoly_poly_lem_390 hK hML hN hjm hw hS⟩

end Arithmetic2.Hyperbolic.Log2
