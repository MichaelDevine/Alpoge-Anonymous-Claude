import Proofs.MatrixLinear.BLogPrimeSum
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs3352CoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs3352CoreArithmeticEqPart2
import Proofs.CombinatoricsGraph.CoreArithmeticNs16PrimeNormExists
import Proofs.CoreArithmetic.BCoreArithmeticExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.B
open Matrix PolynomialRingsNs280 K Polynomial IsLocalRing
open L (MatrixLinearNs2814)
open Lie (MatrixLinearNs34)
open PolynomialRingsNs1684 (matrixMatrixDef_106 ArtinGaloisNs1828)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open E (core_arithmetic_eq_lem_218)
variable {p n l : ℕ} [Fact p.Prime]
theorem prime_norm_exists_lem_10 {a : ℂ} (h : IsAlgebraic ℚ a) : PureShimuraBounds.Y.WittSubspaceNs304 (PureShimuraBounds.Y.CoreArithmeticNs3798 a) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (p : ℕ) [Fact p.Prime] (e : Loc p) (ι : ℚ_[p] →+* ℂ), c < p →
    (∀ x, e.v.ν (ι x) = ‖x‖) → e.v.σ a = a → ∃ x, ι x = a ∧ a ∈ e.w.V :=
  PureShimuraBounds.CoreArithmeticNs3352.mvpoly_poly_coeff_ne_zero_lem 9 (prime_norm_exists_lem h) fun R => PureShimuraBounds.CoreArithmeticNs3352.CoreArithmeticNs16.combinatorics_graph_eq_lem_1300 R a
variable {H : ArtinGaloisNs1828 n l}
variable {D : PolynomialRingsNs280}
theorem core_arithmetic_eq_lem_1988 (rel : MatrixLinearNs1452.IsAbsExistsPred212) (aut : MatrixLinearNs1452.IsCoreArithmeticIffPred38) (matrix_exists_lem_156 : MatrixLinearNs1452.IsCoreArithmeticExistsPred186) (matrix_linear_eq_lem_1756 : E.IsMatrixLinearExistsPred252) (artin_galois_exists_lem_806 : IsArtinGaloisExistsPred554) : IsCoreArithmeticExistsPred62 := fun D C g s => by
  have core_arithmetic_le_lem_4224 := (artin_galois_exists_lem_806 D _ s g.matrix_linear_mem_of_mvpoly_poly_lem_134).1
  obtain ⟨σ, u₀, al, e₀, matrix_deriv_coeff_eq_lem⟩ := g.artin_galois_exists_lem_806
  obtain ⟨c₁, -, rel⟩ := rel _ _ _ σ
  obtain ⟨c₂, -, aut⟩ := aut _ _ _ σ
  obtain ⟨c₃, -, matrix_exists_lem_156⟩ := matrix_exists_lem_156 _ _ _ σ
  obtain ⟨𝒟, -, aut⟩ := aut ⊤
  obtain ⟨Q₀, i₀, h_step_hyp_47316⟩ : ∃ Q₀, g.P₀ * Q₀ = 1 ∧ ∀ i j, IsAlgebraic ℚ (Q₀ i j) := by
    obtain ⟨P, e⟩ : ∃ P : CoreArithmeticNs1920 D.n (algebraicClosure ℚ ℂ), (algebraMap _ ℂ).mapMatrix P = g.P₀ :=
      ⟨fun i j => ⟨_, mem_algebraicClosure_iff.2 (al i j)⟩, rfl⟩
    rw [← e, isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_map_iff] at u₀
    exact ⟨(algebraMap _ ℂ).mapMatrix P⁻¹, by rw [← e, ← map_mul, mul_nonsing_inv _ u₀, map_one],
      fun i j => mem_algebraicClosure_iff.1 (P⁻¹ i j).2⟩
  have bQ := PureShimuraBounds.CoreArithmeticNs3352.core_arithmetic_eq_lem_20162 i₀
  choose c h_eq_hyp_5898 hc using fun x : Fin D.n × Fin D.n => (prime_norm_exists_lem_10 (al x.1 x.2)).ex
  choose c' h_eq_hyp_5898 hc' using fun x : Fin D.n × Fin D.n => (prime_norm_exists_lem_10 (h_step_hyp_47316 x.1 x.2)).ex
  refine ⟨c₁ + c₂ + c₃ + Finset.univ.sup c + Finset.univ.sup c' + 3, by positivity, fun p _ e eg l d α h => ?_⟩
  subst eg
  have h3 : 3 < p := by omega
  obtain ⟨ι, hι⟩ := logPrimeSumDef e.toLoc
  have matrixMatrixDef_222 : e.v.σ.mapMatrix Q₀ = Q₀ := right_inv_eq_right_inv (by
    rw [← show e.v.σ.mapMatrix _ = e.toCoreArithmeticNs3436.P₀ from Matrix.ext e.fix.2.2, ← map_mul]
    exact (congrArg _ i₀).trans (map_one _)) i₀
  choose P PolynomialRingsNs244 BinaryPolynomial using fun i j => hc (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (e.fix.2.2 i j)
  choose Q CoreArithmeticNs1878 IsValProdExistsPred using fun i j => hc' (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (congrFun₂ matrixMatrixDef_222 i j)
  obtain ⟨P, PolynomialRingsNs244⟩ : ∃ P, ι.mapMatrix P = e.toCoreArithmeticNs3436.P₀ := ⟨P, Matrix.ext PolynomialRingsNs244⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, ι.mapMatrix Q = Q₀ := ⟨Q, Matrix.ext CoreArithmeticNs1878⟩
  rw [← PolynomialRingsNs244] at e₀ matrix_deriv_coeff_eq_lem i₀ BinaryPolynomial
  have mvpolyPolyAbsDef_78 : Function.Injective (ι.mapMatrix (m := Fin D.n)) := Matrix.map_injective ι.injective
  have i₁ : P * Q = 1 := mvpolyPolyAbsDef_78 (by rw [map_mul, i₀, map_one])
  have e₁ : ∀ x, P * ad e.toCoreArithmeticNs3436.H₀.L _ x = ad D.L _ (P *ᵥ x) * P := fun x => mvpolyPolyAbsDef_78 (by
    rw [map_mul, map_mul, ι.mapMatrix_apply (ad _ _ _), ι.mapMatrix_apply (ad _ _ _), matrix_sum_eq_lem_132, matrix_sum_eq_lem_132, e₀]
    exact congrArg (ad D.L ℂ · * _) (funext (ι.map_mulVec P x)).symm)
  let φ := (Rat.castHom ℚ_[p]).mapMatrix (m := Fin D.n)
  have matrixInjDef : ∀ β, ι.mapMatrix (φ β) = coeff_deg_sum_mem_lem β := fun β => Matrix.ext fun _ _ => map_ratCast ι _
  have ok : ∀ c, c < p → MatrixLinearNs1452.ConvexMeasureSitesNs2 c (e.w.V.comap ι).toSubring := fun c l => ⟨_, (e.matrixDetDef_36 _).2 ((hι _).trans_le (by
    rw [norm_inv, Padic.norm_natCast_eq_one_iff.2 (combinatorics_graph_prop_lem_2.coprime_iff_not_dvd.2 (mt combinatorics_graph_prop_lem_2.dvd_factorial.1 l.not_ge)), inv_one])),
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have h_eq_hyp_5822 : ∀ c, c < p → MatrixLinearNs1452.ConvexMeasureSitesNs2 c (⊤ : Subring ℚ_[p]) := fun c l => (ok c l).imp fun _ h => ⟨trivial, h.2⟩
  obtain ⟨r1, r2, -⟩ := rel ⊤ _ _ (h_eq_hyp_5822 c₁ (by omega))
  obtain ⟨-, matrix_linear_le_lem_238, -⟩ := rel ⊤ _ _ (ok c₁ (by omega))
  obtain ⟨δ, -, k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := ((aut _ (h_eq_hyp_5822 c₂ (by omega)) (Q * φ α * P)).1 ⟨((IsUnit.of_mul_eq_one_right _ i₁).mul
    ((IsUnit.of_mul_eq_one _ (core_arithmetic_eq_lem_13728 h)).map φ)).mul (.of_mul_eq_one _ i₁), matrix_linear_prop_lem_2028 i₁ e₁ (artin_galois_eq_lem_9362 _ h.2.1.1)⟩).exists
  obtain ⟨k', linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := (r2 k (r1 ▸ linear_recurrence_eq_lem_486)).2.2
  obtain ⟨u, u1, t, t1, k₀, linear_recurrence_eq_lem_372, rfl⟩ := (matrix_exists_lem_156 ⊤ _ _ (ok c₃ (by omega)) k' linear_recurrence_eq_lem_320).2
  obtain ⟨k₁, core_arithmetic_le_of_matrix_zmod_lem, core_arithmetic_eq_lem_21820⟩ := (matrix_linear_le_lem_238 k₀ linear_recurrence_eq_lem_372).2.2
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := ok c₂ (by omega)
  have m₁ : ι.mapMatrix (Q * φ α * P * (u * t)) ∈ e.w.V.toSubring.matrix := by
    rw [← one_smul ℚ_[p] (Q * φ α * P), ← polynomial_rings_eq_lem_4406, mul_smul, linear_recurrence_eq_lem_500, ← smul_mul_assoc, mul_assoc, ← mul_one (u * t), ← core_arithmetic_eq_lem_21820, ← mul_assoc (u * t),
      ← mul_assoc k, linear_recurrence_eq_lem_844, one_mul, map_mul]
    exact mul_mem (fun i j => (e.w.V.comap ι).toSubring.mul_mem mvpoly_poly_eq_lem_1986 (intCast_mem _ _)) (matrix_linear_le_lem_238 k₁ core_arithmetic_le_of_matrix_zmod_lem).2.1
  obtain ⟨v, v1, v2⟩ := matrix_linear_exists_of_matrix_lem_22 i₁ e₁ (matrix_linear_eq_zero_lem_1402 σ _ u1)
  obtain ⟨ν, τ, rfl, t2⟩ := abs_exists_lem_176 t1
  obtain ⟨β, h_le_hyp_11092, w, dg, h_le_hyp_1686⟩ := matrix_linear_exists_of_submodule_lem_52 e σ i₀ e₀ matrix_deriv_coeff_eq_lem ν
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 combinatorics_graph_prop_lem_2.ne_zero
  have h_lt_hyp_930 : ∀ i, ι (τ i) ≠ 0 := fun i => (_root_.map_ne_zero ι).2 (norm_ne_zero_iff.1 ((t2 i).trans_ne
    (zpow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.2 combinatorics_graph_prop_lem_2.ne_zero)))))
  have m₂ : (diagonal fun i => w i / ι (τ i)) ∈ e.w.V.toSubring.matrix := submodule_mem_lem_104 fun i => by
    rw [← div_mul_div_cancel₀ (zpow_ne_zero (e.toCoreArithmeticNs3436.H₀.wt i ⬝ᵥ ν) p0)]
    refine mul_mem (h_le_hyp_1686 i) ((e.matrixDetDef_36 _).2 ?_)
    rw [map_div₀, map_zpow₀, hι, t2, e.v.hp.2]
    exact div_self_le_one _
  have MatrixLinearNs1854 : ι.mapMatrix P ∈ e.w.V.toSubring.matrix := BinaryPolynomial
  have CoreArithmeticNs3668 : ι.mapMatrix Q ∈ e.w.V.toSubring.matrix := IsValProdExistsPred
  have m₃ := mul_mem (mul_mem (mul_mem MatrixLinearNs1854 m₁) m₂) CoreArithmeticNs3668
  rw [map_mul, map_mul, map_mul, map_mul, mvpoly_poly_exists_of_ideal_prime_lem (V := ι.mapMatrix v) (B := ι.mapMatrix (φ β)) i₀ (by rw [← map_mul, v2, map_mul]) (by
    rw [matrixInjDef, dg, ι.mapMatrix_apply (diagonal τ), diagonal_map (map_zero ι), diagonal_mul_diagonal]
    exact congrArg (fun d => _ * diagonal d) (funext fun i => (mul_div_cancel₀ (w i) (h_lt_hyp_930 i)).symm)), ← map_mul, ← map_mul] at m₃
  obtain ⟨γ, core_arithmetic_le_lem_5742, x1⟩ := norm_exists_lem_76 matrix_linear_eq_lem_1756 core_arithmetic_le_lem_4224 h3 v1 (φ α) (φ β) fun i j => (hι _).symm.trans_le ((e.matrixDetDef_36 _).1 (m₃ i j))
  obtain ⟨⟨j, core_arithmetic_le_lem_1694⟩, y2⟩ := mul_mem core_arithmetic_le_lem_5742 h_le_hyp_11092
  obtain ⟨d', matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := coprime_exists_of_norm_lem (p := p) (complex_analytic_prop_lem_10 h core_arithmetic_le_lem_1694) fun i j => by
    have : ‖(φ α * φ γ * φ β) i j‖ ≤ 1 := x1 i j
    rw [← map_mul, ← map_mul, mul_assoc] at this
    exact this
  exact ⟨d', _, j, _, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, core_arithmetic_eq_lem_25606 core_arithmetic_le_lem_1694, polynomial_rings_prop_of_abs_lem_30 three_pos (by rw [← norm_lt_lem_98 core_arithmetic_le_lem_1694, convex_measure_eq_lem_3208]; exact (coprime_exists_lem_14 h3 y2).2.1),
    by rw [mul_assoc, core_arithmetic_eq_lem_13728 core_arithmetic_le_lem_1694, mul_one]⟩
end PureShimura.CoreArithmeticNs1734.B
