import Proofs.PolynomialRings.PolynomialRingsNs1194CoreArithmeticNs2564
import Proofs.PolynomialRings.PolynomialRingsNs2016ComplexAnalyticLe
import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.CoreArithmetic.KPolynomialRingsNs1906
import Proofs.CoreArithmetic.AbCoreArithmeticEq
import Proofs.MatrixLinear.LMatrixLinearEqPart2
import Proofs.MatrixLinear.LMatrixLinear406

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1194.PolynomialRingsNs2016
open Matrix PureShimura PureShimura.PolynomialRingsNs280 Filter PureShimuraBounds.K
variable {D : PolynomialRingsNs280} {R b : ℕ}

theorem exp_le_lem_612 (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
theorem polynomial_rings_eq_of_mvpoly_poly_lem_288 {σ τ : Type} [Finite σ] [Finite τ] (f g : σ → τ → ℝ) : ∀ᶠ u in atTop, ∀ i j, f i j ≤ u ∧ g i j ≤ u :=
  eventually_all.2 fun _ => eventually_all.2 fun _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)
variable (h : ArtinGaloisNs818 D R) (l : A 81 R ≤ b)
include h l
theorem sumDef_200 : ‖D.y₀‖ ≤ b := by
  have : complexAnalyticDef_62 (coreArithmeticDef_2880 h.1) D 0 := ⟨h⟩
  exact (pi_norm_le_iff_of_nonneg b.cast_nonneg).2 (PolynomialRingsNs736.core_arithmetic_eventually_lem_98 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 80) h.1) (S := fun u => ∀ i, |D.y₀ i| ≤ u) (matrix_linear_prop_lem_1002 (coreArithmeticDef_2880 h.1) 80)
    (eventually_all.2 fun _ => eventually_ge_atTop _) (ArtinGaloisNs2270.core_arithmetic_le_lem_2860.trans_le l) (u := b))
theorem artin_galois_eq_lem_6632 (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) (hB : IsArtinGaloisEqPred1018 ℂ R c.B) :
    ∃ P : Matrix (Fin c.N) (Fin D.n) ℂ, (P * c.B = 1 ∧ c.B * P = D.pm D.y₀) ∧ ∀ i p, ‖P p i‖ ≤ b ∧ ‖c.B i p‖ ≤ b := by
  have := MatrixLinearNs502.coreArithmeticDef_2880 CoreArithmeticNs186.core_arithmetic_eq_lem_4836 h.1
  have : complexAnalyticDef_62 (coreArithmeticDef_2880 h.1) D 0 := ⟨h⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 h.1) c.N 0 := ⟨(exp_le_lem_612 c).trans h.2.1.1⟩
  have : LinearRecurrenceNs138 ℝ (coreArithmeticDef_2880 h.1) c.B 1 := ⟨fun y => (LinearRecurrenceNs138.convexMeasureDef_16 (K := ℝ) (s := coreArithmeticDef_2880 h.1) (i := 0) (z := c.B y.1 y.2.1) (hB (y.1, y.2.1, ()))).al y.2.2⟩
  have : LinearRecurrenceNs138 ℝ (coreArithmeticDef_2880 h.1) (D.pm D.y₀) 10 := ⟨core_arithmetic_le_lem _ 10⟩
  obtain ⟨G, k⟩ := MatrixLinearNs806.Ab.matrix_linear_exists_lem c L.matrix_linear_eq_lem_10916 L.submodule_eq_lem_448 CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62
  rw [c.op.2.2.2.2] at k
  exact PolynomialRingsNs736.core_arithmetic_eventually_lem_98 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 80) h.1) (S := fun u => ∃ P : Matrix (Fin c.N) (Fin D.n) ℂ,
    (P * c.B = 1 ∧ c.B * P = D.pm D.y₀) ∧ ∀ i p, ‖P p i‖ ≤ u ∧ ‖c.B i p‖ ≤ u) (matrix_linear_prop_lem_1002 (coreArithmeticDef_2880 h.1) 80)
    ((polynomial_rings_eq_of_mvpoly_poly_lem_288 _ _).mono fun u v => ⟨G, k, v⟩) (ArtinGaloisNs2270.core_arithmetic_le_lem_2860.trans_le l) (u := b)
theorem norm_eq_zero_lem_40 (Y τ H : CoreArithmeticNs1920 D.n ℂ) [LinearRecurrenceNs138 ℝ (coreArithmeticDef_2880 h.1) Y 30] [LinearRecurrenceNs138 ℝ (coreArithmeticDef_2880 h.1) τ 30] [LinearRecurrenceNs138 ℝ (coreArithmeticDef_2880 h.1) H 30] {e Ψ : CoreArithmeticNs1920 D.n ℂ}
    (m : e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * Y = 0 ∧ Ψ * ((matrix_linear_mem_lem_2370 D.L ℂ)⁻¹ * τ + e - H) = 1) :
    ∃ e Ψ : CoreArithmeticNs1920 D.n ℂ, e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * Y = 0 ∧ Ψ * ((matrix_linear_mem_lem_2370 D.L ℂ)⁻¹ * τ + e - H) = 1 ∧
      ∀ i j, ‖e i j‖ ≤ b ∧ ‖Ψ i j‖ ≤ b := by
  have := MatrixLinearNs502.coreArithmeticDef_2880 CoreArithmeticNs186.core_arithmetic_eq_lem_4836 h.1
  have : complexAnalyticDef_62 (coreArithmeticDef_2880 h.1) D 0 := ⟨h⟩
  have u := (L.det_ne_zero_lem_14 (R := ℂ) D.mem).isUnit
  obtain ⟨e, Ψ, Z, ⟨k, m⟩, n⟩ := PolynomialRingsNs736.core_arithmetic_eventually_lem_98 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 80) h.1) (S := fun u => ∃ e Ψ Z : CoreArithmeticNs1920 D.n ℂ, (matrix_linear_mem_lem_2370 D.L ℂ * Z = τ ∧ e * e = e ∧
    (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * Y = 0 ∧ Ψ * (Z + e - H) = 1) ∧ ∀ i j, ‖e i j‖ ≤ u ∧ ‖Ψ i j‖ ≤ u) (matrix_linear_prop_lem_1002 (coreArithmeticDef_2880 h.1) 80)
    ((polynomial_rings_eq_of_mvpoly_poly_lem_288 _ _).mono fun _ v => ⟨e, Ψ, _, ⟨mul_nonsing_inv_cancel_left _ _ u, m⟩, v⟩) (ArtinGaloisNs2270.core_arithmetic_le_lem_2860.trans_le l) (u := b)
  exact ⟨e, Ψ, m.1, m.2.1, m.2.2.1, by rw [← k, nonsing_inv_mul_cancel_left _ _ u]; exact m.2.2.2, n⟩
omit h l

theorem core_arithmetic_prop_lem_1042 (F : ℕ → ℕ) : IsPolynomialRingsEqPred1378 F := fun tr finrankDef_12 g us ch D R b h l => by
  obtain ⟨c, hc⟩ := (ch D R _ h le_rfl).1
  have h1 := PolynomialRingsNs736.core_arithmetic_le_lem_846 g h 1
  have l1 : A 81 (F^[1] R) ≤ b := (PolynomialRingsNs736.artin_galois_le_lem_1066 g R (k := 99)).trans l
  have c2 := (ch D _ b h1 (PolynomialRingsNs736.artin_galois_le_lem_1132 g l (j := 2))).2 c hc.1
  obtain ⟨P, p, q⟩ := artin_galois_eq_lem_6632 h1 l1 c hc.1
  have artin_galois_le_lem_2234 := PolynomialRingsNs736.matrix_linear_le_lem_2262 h (PolynomialRingsNs736.artin_galois_le_lem_1132 g l (j := 0))
  obtain ⟨e, Ψ, m⟩ := finrankDef_12 D
  have : complexAnalyticDef_62 (coreArithmeticDef_2880 h1.1) D 0 := ⟨h1⟩
  have : LinearRecurrenceNs138 ℝ (coreArithmeticDef_2880 h1.1) (D.pm D.y₀) 10 := ⟨core_arithmetic_le_lem _ 10⟩
  have : LinearRecurrenceNs138 ℝ (coreArithmeticDef_2880 h1.1) ((2 : ℂ)⁻¹ • (D.pm D.y₀ + D.mvpoly_poly_coeff_ne_zero_lem D.y₀)) 30 := ⟨core_arithmetic_le_lem _ 30⟩
  have : LinearRecurrenceNs138 ℝ (coreArithmeticDef_2880 h1.1) (Matrix.of fun i j =>
    (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) 30 := ⟨core_arithmetic_le_lem _ 30⟩
  have : LinearRecurrenceNs138 ℝ (coreArithmeticDef_2880 h1.1) (D.artinGaloisDef_152 D.y₀) 30 := ⟨core_arithmetic_le_lem _ 30⟩
  exact ⟨⟨⟨artin_galois_le_lem_2234.1, artin_galois_le_lem_2234.2.1⟩, us D R b h (PolynomialRingsNs736.artin_galois_le_lem_1132 g l (j := 1)), fun y u y₁ v e => (tr D y u y₁ v e).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 65536 ≤ b from artin_galois_le_lem_2234.1)) (PolynomialRingsNs120.PolynomialRingsNs2016.polynomial_rings_le_lem_1802 u _))⟩, ⟨c, P, p⟩, c2.1, ⟨sumDef_200 h1 l1, q⟩,
    fun y u => ⟨(c2.2.2 y u).1, fun v w => ((c2.2.2 y u).2.1 v w).imp_right fun k => k.trans ((mul_le_mul_of_nonneg_left
      (mem_closedBall_iff_norm.1 w) PolynomialRingsNs736.norm_le_lem_444.le).trans_eq (mul_inv_cancel₀ (a := PolynomialRingsNs736.mvpoly_poly_coeff_ne_zero_lem b y) PolynomialRingsNs736.norm_le_lem_444.ne'))⟩, norm_eq_zero_lem_40 h1 l1 _ _ _ m⟩

end PureShimuraBounds.PolynomialRingsNs1194.PolynomialRingsNs2016
