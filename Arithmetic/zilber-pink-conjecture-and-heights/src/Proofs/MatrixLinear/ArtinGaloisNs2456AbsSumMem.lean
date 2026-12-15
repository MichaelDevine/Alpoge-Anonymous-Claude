import Proofs.MatrixLinear.RMatrixLinearLePart2
import Proofs.ArtinGalois.CoreArithmeticNs2568MatrixLinearNs932
import Proofs.ArtinGalois.ArtinGaloisNs2456PolyIff26

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.ArtinGaloisNs2456
open Matrix
open L (matrix_eq_lem_1910 det_ne_zero_lem_14 mvpoly_poly_coeff_eq_lem_76 artin_galois_lt_lem_414)
open LT (matrixLinearDef_828 core_arithmetic_eq_lem_12940 matrix_linear_eq_lem_13454 matrix_linear_eq_lem_12662 matrix_linear_eq_lem_13994 combinatorics_graph_ne_lem_46)
open E.MatrixLinearNs1048 (coeff_eq_lem_6 mvpoly_poly_eq_lem_914 matrix_linear_mem_lem_1180 matrix_linear_mem_lem_1862 matrix_linear_eventually_lem_2)
open PolynomialRingsNs606 (coreArithmeticDef_62 CoreArithmeticNs6 CoreArithmeticNs638 MatrixLinearNs2716)
open PolynomialRingsNs606.R (MatrixLinearNs1762 WittSubspaceNs628 matrix_linear_le_of_matrix_lem_2 matrixLinearDef_2 submodule_iff_lem_190 matrix_linear_mem_lem_1614 submodule_iff_lem_108 matrix_linear_le_of_card_lem_2 matrix_linear_le_lem_1296 matrix_linear_exists_lem_486 submodule_le_lem_38 artin_galois_iff_lem_156 matrix_linear_mem_lem_540 submodule_le_lem_132 submodule_matrix_mem_lem_24 matrix_linear_eq_lem_10968 matrix_eq_lem_1334 matrix_linear_mem_lem_1146 matrix_linear_eq_lem_8118)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
section
variable {n n' : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct n'} {S : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} {e : CoreArithmeticNs1920 n ℂ} {e' : CoreArithmeticNs1920 n' ℂ}
  {ψ : Matrix (Fin n') (Fin n) ℂ}
theorem abs_sum_mem_lem_6 (h : MatrixLinearNs1762 L S e) (s : WittSubspaceNs628 L S) : CoreArithmeticNs3798 L e := by
  refine ⟨h.id, submodule_iff_lem_108.2 h.polynomialRingsDef_692, fun a u => ext_iff_mulVec.2 fun x => ?_, by_contra fun z => ?_,
    fun V l i => or_iff_not_imp_left.2 fun d => le_antisymm l ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact (h.matrix_linear_mem_lem_14 s (s.sub a (u ▸ h.le a)) x).symm
  · obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := h.ex
    refine core_arithmetic_le_lem_5742 (h.matrix_linear_exists_lem_604 s x1 fun b u => ?_)
    rw [matrix_linear_le_of_matrix_lem_2, ← u, ← x1, mulVec_mulVec x, not_not.1 (not_exists.1 z b), zero_mulVec]
  · obtain ⟨x, m, x0⟩ := (Submodule.ne_bot_iff _).1 d
    obtain ⟨y, rfl⟩ := l m
    rintro _ ⟨b, rfl⟩
    exact h.min V (fun a u b v w => by rw [h.arithmeticAction s (s.sub a u) w]; exact i a b v) _ m (h.complexAnalyticDef_42 y) x0 b
theorem combinatorics_graph_eq_lem_5482 (p : ψ * e = ψ) {a b : IsPolynomialRingsEqPred490 n ℂ} (h : e *ᵥ a = e *ᵥ b) : ψ *ᵥ a = ψ *ᵥ b := by
  rw [← p, ← mulVec_mulVec, ← mulVec_mulVec, h]
theorem inj (p : PolynomialRingsNs8 L L' e e' ψ) (a : IsPolynomialRingsEqPred490 n ℂ) (h : ψ *ᵥ a = 0) : e *ᵥ a = 0 := by
  obtain ⟨⟨i, -, c, -, m⟩, ⟨-, -, -, ⟨x, d⟩, -⟩, p, r, k⟩ := p
  refine (m (_ ⊓ LinearMap.ker ψ.mulVecLin) inf_le_left ?_).elim (fun z => z.le ⟨⟨a, rfl⟩, show ψ *ᵥ e *ᵥ a = 0 by
    rw [mulVec_mulVec, p, h]⟩) fun z => (d (ext_iff_mulVec.2 fun y => ?_)).elim
  · rintro b _ ⟨⟨y, rfl⟩, u⟩
    refine ⟨⟨ad L ℂ (e *ᵥ b) *ᵥ y, show e *ᵥ ad L ℂ (e *ᵥ b) *ᵥ y = ad L ℂ (e *ᵥ b) *ᵥ e *ᵥ y from ?_⟩,
      show ψ *ᵥ ad L ℂ (e *ᵥ b) *ᵥ e *ᵥ y = 0 from ?_⟩
    · rw [mulVec_mulVec, mulVec_mulVec, c _ (by rw [mulVec_mulVec, i])]
    · rw [mulVec_mulVec, k, ← mulVec_mulVec, show ψ *ᵥ e *ᵥ y = 0 from u, mulVec_zero]
  · obtain ⟨b, q⟩ := r.ge ⟨y, rfl⟩
    rw [← mulVec_mulVec, ← show ψ *ᵥ b = e' *ᵥ y from q, ← p, ← mulVec_mulVec, show ψ *ᵥ e *ᵥ b = 0 from (z.ge ⟨b, rfl⟩).2,
      mulVec_zero, zero_mulVec]
theorem matrix_linear_eq_lem_1932 (h : CoreArithmeticNs3798 L e) : PolynomialRingsNs8 L L e e e := ⟨h, h, h.1, rfl, fun a => (h.2.2.1 _ (by rw [mulVec_mulVec, h.1])).symm⟩
theorem matrix_linear_eq_lem_3448 (a b : IsPolynomialRingsEqPred490 n ℚ) : matrixLinearDef_2 L (matrixLinearDef_828 n a) (matrixLinearDef_828 n b) = ((a ⬝ᵥ matrix_linear_mem_lem_2370 L ℚ *ᵥ b : ℚ) : ℂ) := by
  simp [matrix_linear_mem_lem_2370, mulVec, dotProduct, matrixLinearDef_828]
theorem matrix_lt_lem_22 (j : Fin n) : matrixLinearDef_828 n (submoduleDef_248 (Pi.single j 1)) = Pi.single j 1 := funext fun k => by
  show ((((Pi.single j 1 : IsPolynomialRingsEqPred490 n ℤ) k : ℤ) : ℚ) : ℂ) = _
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp
end
theorem matrix_linear_prop_of_matrix_det_lem_22 {n : ℕ} {L : MatrixMatrixSumStruct n} {D : PolynomialRingsNs280} {W : MatrixLinearNs1520 D.n} {e : CoreArithmeticNs1920 n ℂ} {e' : CoreArithmeticNs1920 D.n ℂ} {ψ : Matrix (Fin D.n) (Fin n) ℂ} {N q q' c : ℕ}
    (p : PolynomialRingsNs8 L D.L e e' ψ) (f : MatrixLinearNs1762 D.L (core_arithmetic_le_lem W) e') (s : WittSubspaceNs628 D.L (core_arithmetic_le_lem W)) (d : D.SchemesCurvesNs30 W N) (k : ∀ a b, (q : ℂ) * (ψ *ᵥ a) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ ψ *ᵥ b =
      q' * (ad L ℂ (e *ᵥ a) * ad L ℂ (e *ᵥ b) * e).trace) (v : q * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ∣ c) : PolynomialRingsNs1866 (c * N ^ 2) e' := by
  choose π h_step_hyp_35446 h_eq_hyp_3556 using d.2
  have h1 : ∀ a, e' *ᵥ matrixLinearDef_828 D.n (submoduleDef_248 (π a)) = (N : ℂ) • e' *ᵥ matrixLinearDef_828 D.n (submoduleDef_248 a) := fun a => by
    rw [eq_comm, ← mulVec_smul, ← sub_eq_zero, ← mulVec_sub, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_sub,
      ← Nat.cast_smul_eq_nsmul ℚ]
    refine s.polynomial_rings_dvd_of_mvpoly_poly_lem fun b => (f.polynomialRingsDef_692 _ _).trans ((toBilin'_apply' _ _ _).symm.trans ((submodule_le_lem_38 (S := LinearMap.ker (toBilin' (matrix_linear_mem_lem_2370 D.L ℂ) _))).2
      (fun x m => (toBilin'_apply' _ _ _).trans ((matrix_linear_eq_lem_3448 _ _).trans ?_)) (f.le b)))
    rw [h_eq_hyp_3556 a x m, Rat.cast_zero]
  have h2 : ∀ a, submoduleDef_248 a ∈ W → ∃ a₀, ψ *ᵥ a₀ = e' *ᵥ matrixLinearDef_828 D.n (submoduleDef_248 a) ∧
      ψ * ad L ℂ (e *ᵥ a₀) = (ad D.L ℤ a).map (algebraMap ℤ ℂ) * ψ := fun a m => by
    obtain ⟨a₀, w⟩ := p.2.2.2.1.ge ⟨matrixLinearDef_828 D.n (submoduleDef_248 a), rfl⟩
    refine ⟨a₀, w, (p.2.2.2.2 a₀).trans (ext_iff_mulVec.2 fun x => ?_)⟩
    obtain ⟨y, u⟩ := p.2.2.2.1.le ⟨x, rfl⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec, show ψ *ᵥ a₀ = e' *ᵥ matrixLinearDef_828 D.n (submoduleDef_248 a) from w, ← show e' *ᵥ y = ψ *ᵥ x from u]
    refine (f.arithmeticAction s (s.sub _ (submodule_le_lem_132 m)) (f.complexAnalyticDef_42 y)).symm.trans (congrArg (· *ᵥ _) (Matrix.ext fun i j => ?_))
    simp [ad, Matrix.sum_apply, matrixLinearDef_828, submoduleDef_248, -zsmul_eq_mul]
  have h3 : ∀ a b, IsIntegral ℤ (((q * N ^ 2 : ℕ) : ℂ) * matrixLinearDef_2 D.L (matrixLinearDef_828 D.n (submoduleDef_248 a)) (e' *ᵥ matrixLinearDef_828 D.n (submoduleDef_248 b))) := fun a b => by
    obtain ⟨a₀, a1, a2⟩ := h2 _ (h_step_hyp_35446 a)
    obtain ⟨b₀, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := h2 _ (h_step_hyp_35446 b)
    have := (IsPolynomialRingsIffPred36 q').mul (matrix_linear_eq_lem_3218 (matrix_linear_prop_lem_304 (X := ad L ℂ (e *ᵥ a₀) * ad L ℂ (e *ᵥ b₀) * e)
      (matrix_linear_eq_of_mvpoly_poly_lem_196 (ad D.L ℤ (π a) * ad D.L ℤ (π b))) (by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a2, Matrix.mul_assoc _ ψ, polynomial_rings_eq_lem_4406, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.mul_assoc, p.2.2.1]) fun x z => by rw [← mulVec_mulVec, inj p x z, mulVec_zero]))
    rw [Int.cast_natCast, ← k, a1, mvpoly_poly_eq_lem_1986, h1, h1, mulVec_smul, smul_dotProduct, dotProduct_smul,
      show _ ⬝ᵥ _ = _ from f.polynomialRingsDef_692 _ (e' *ᵥ matrixLinearDef_828 D.n (submoduleDef_248 b)), f.complexAnalyticDef_42] at this
    convert this using 1
    simp only [smul_eq_mul]
    push_cast
    ring
  intro i j
  obtain ⟨m, hm⟩ : (q : ℤ) * (matrix_linear_mem_lem_2370 D.L ℤ).det ∣ c := Int.natAbs_dvd_natAbs.1 (by rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast])
  have IsCoreArithmeticLePred110 : (matrix_linear_mem_lem_2370 D.L ℤ).map (Int.cast : ℤ → ℂ) = matrix_linear_mem_lem_2370 D.L ℂ := Matrix.ext fun i j => by simp [matrix_linear_mem_lem_2370]
  have := artin_galois_prop_of_matrix_lem_38 (matrix_linear_mem_lem_2370 D.L ℤ).adjugate (x := (matrix_linear_mem_lem_2370 D.L ℤ).map (Int.cast : ℤ → ℂ) *ᵥ (((q * N ^ 2 : ℕ) : ℂ) • e' *ᵥ Pi.single j 1))
    (fun t => by
      have := h3 (Pi.single t 1) (Pi.single j 1)
      rwa [matrix_lt_lem_22, matrix_lt_lem_22, matrixLinearDef_2, single_one_dotProduct, ← smul_eq_mul, ← Pi.smul_apply, ← mulVec_smul, ← IsCoreArithmeticLePred110] at this) i
  rw [← matrix_linear_eventually_lem_2] at this
  convert (IsPolynomialRingsIffPred36 m).mul this using 1
  have hc : (c : ℂ) = q * ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℤ) * m := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hm
  show ((c * N ^ 2 : ℕ) : ℂ) * e' i j = (m : ℂ) * (((matrix_linear_mem_lem_2370 D.L ℤ).det : ℤ) * (((q * N ^ 2 : ℕ) : ℂ) * (e' *ᵥ Pi.single j 1) i))
  rw [mulVec_single_one, col_apply, Nat.cast_mul, Nat.cast_mul, hc]
  ring
variable {D D' : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {U' : MatrixLinearNs1520 D'.n} {β : PolynomialRingsNs606.MatrixLinearNs898 D D'} {e : CoreArithmeticNs1920 D.n ℂ} {e' : CoreArithmeticNs1920 D'.n ℂ} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ}
theorem combinatorics_graph_eq_lem_462 {g : CoreArithmeticNs1920 D.n ℂ} (h : ∀ ω ∈ coeff_eq_lem_6 D.L ℚ, ∃ z : ℂ, g * polynomial_rings_eq_of_matrix_lem_166 ω = z • g) : ∀ b ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D U), ∃ a ∈ core_arithmetic_le_lem U, g *ᵥ a = g *ᵥ b :=
  artin_galois_iff_lem_156 (V := (core_arithmetic_le_lem U).map g.mulVecLin) ((matrix_linear_le_of_card_lem_2 (V := ((((core_arithmetic_le_lem U).map g.mulVecLin).comap g.mulVecLin).restrictScalars
    ℚ).comap (matrixLinearDef_828 D.n))).2 fun ω u a v => (h ω u).elim fun z w => ⟨z • matrixLinearDef_828 D.n a, Submodule.smul_mem _ _ (submodule_le_lem_132 v),
      show g *ᵥ _ = g *ᵥ _ by rw [← submodule_matrix_mem_lem_24, mulVec_mulVec, w, smul_mulVec, mulVec_smul]⟩)
theorem log_le_lem {ω : CoreArithmeticNs1920 D.n ℚ} (u : ω ∈ coeff_eq_lem_6 D.L ℚ) {z : ℂ} (m : z ∈ spectrum ℂ (polynomial_rings_eq_of_matrix_lem_166 ω)) : star z = z := by
  have c : ω.map (Rat.cast : ℚ → ℝ) ∈ coeff_eq_lem_6 D.L ℝ := matrix_linear_mem_lem_1180 u
  refine artin_galois_eq_of_matrix_lem_96 (artin_galois_lt_lem_414 D.mem.2) ?_ m
  generalize ω.map (Rat.cast : ℚ → ℝ) = r at c
  have k : rᵀ * matrix_linear_mem_lem_2370 D.L ℝ = matrix_linear_mem_lem_2370 D.L ℝ * r := mvpoly_poly_coeff_eq_lem_76 fun a b => by
    rw [← mulVec_mulVec, dotProduct_mulVec a rᵀ, vecMul_transpose, matrix_linear_mem_lem_1862 c, mulVec_mulVec]
  rw [mul_neg, neg_mul, ← mul_assoc, k, mul_assoc, ((Commute.one_right r).add_right
    (((show Commute r (ad D.L ℝ D.y₀) from mvpoly_poly_eq_lem_914.1 c _).pow_right 2).smul_right (2 : ℝ))).eq, mul_assoc]
variable (t : CoreArithmeticNs6 ψ U U' β e e')
include t
theorem submodule_mem_lem_354 : ∀ a ∈ core_arithmetic_le_lem U, polynomial_rings_eq_of_matrix_lem_166 β *ᵥ a ∈ core_arithmetic_le_lem U' := artin_galois_iff_lem_156 fun a u => submodule_matrix_mem_lem_24 β a ▸ submodule_le_lem_132 (t.iso.1.le ⟨a, u, rfl⟩)
theorem matrix_linear_exists_lem_1480 : ∀ b ∈ core_arithmetic_le_lem U', ∃ a ∈ core_arithmetic_le_lem U, polynomial_rings_eq_of_matrix_lem_166 β *ᵥ a = b := (submodule_le_lem_38 (S := (core_arithmetic_le_lem U).map (polynomial_rings_eq_of_matrix_lem_166 β).mulVecLin)).2 fun b v => by
  obtain ⟨a, u, rfl⟩ := t.iso.1.ge v
  exact ⟨matrixLinearDef_828 D.n a, submodule_le_lem_132 u, submodule_matrix_mem_lem_24 β a⟩
theorem matrix_linear_mem_lem_2430 : ∀ b ∈ core_arithmetic_le_lem U, ∀ a ∈ core_arithmetic_le_lem U, polynomial_rings_eq_of_matrix_lem_166 β *ᵥ ad D.L ℂ b *ᵥ a = ad D'.L ℂ (polynomial_rings_eq_of_matrix_lem_166 β *ᵥ b) *ᵥ polynomial_rings_eq_of_matrix_lem_166 β *ᵥ a := by
  have k : ∀ b, (∀ a ∈ U, polynomial_rings_eq_of_matrix_lem_166 β *ᵥ ad D.L ℂ b *ᵥ matrixLinearDef_828 D.n a = ad D'.L ℂ (polynomial_rings_eq_of_matrix_lem_166 β *ᵥ b) *ᵥ polynomial_rings_eq_of_matrix_lem_166 β *ᵥ matrixLinearDef_828 D.n a) →
      ∀ a ∈ core_arithmetic_le_lem U, polynomial_rings_eq_of_matrix_lem_166 β *ᵥ ad D.L ℂ b *ᵥ a = ad D'.L ℂ (polynomial_rings_eq_of_matrix_lem_166 β *ᵥ b) *ᵥ polynomial_rings_eq_of_matrix_lem_166 β *ᵥ a := fun b =>
    (submodule_le_lem_38 (S := ((polynomial_rings_eq_of_matrix_lem_166 β).mulVecLin ∘ₗ (ad D.L ℂ b).mulVecLin).eqLocus ((ad D'.L ℂ (polynomial_rings_eq_of_matrix_lem_166 β *ᵥ b)).mulVecLin ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 β).mulVecLin))).2
  refine fun b v => k b fun a u => ?_
  rw [matrix_eq_lem_1910 b, mulVec_neg, k _ (fun b v => by rw [← matrix_linear_eq_lem_12662, submodule_matrix_mem_lem_24, submodule_matrix_mem_lem_24, submodule_matrix_mem_lem_24, ← matrix_linear_eq_lem_12662, (t.iso.2 a u).2 b v]) b v, ← matrix_eq_lem_1910]
theorem mvpoly_poly_card_ne_zero_lem_12 (hU : D.Sub U) (s : WittSubspaceNs628 D.L (core_arithmetic_le_lem (coreArithmeticDef_62 D U))) (s' : WittSubspaceNs628 D'.L (core_arithmetic_le_lem (coreArithmeticDef_62 D' U'))) : PolynomialRingsNs8 D.L D'.L e e' ψ := by
  have f := submodule_iff_lem_190.1 t.fac.1
  have f' := submodule_iff_lem_190.1 t.fac.2
  have l : ∀ {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {a}, a ∈ core_arithmetic_le_lem U → a ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D U) := fun m => submodule_le_lem_38.2 (fun a u => submodule_le_lem_132 (matrix_linear_le_lem_1296 u)) m
  refine ⟨abs_sum_mem_lem_6 f s, abs_sum_mem_lem_6 f' s', t.psi.1, le_antisymm ?_ ?_, fun a => ext_iff_mulVec.2 fun x => ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, m, k⟩ := f.combinatorics_graph_eq_lem_462 s x
    exact ⟨polynomial_rings_eq_of_matrix_lem_166 β *ᵥ a, (t.psi.2 a m).symm.trans (combinatorics_graph_eq_lem_5482 t.psi.1 k)⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨b, m, k⟩ := f'.combinatorics_graph_eq_lem_462 s' x
    obtain ⟨a, u, rfl⟩ := matrix_linear_exists_lem_1480 t b m
    exact ⟨a, (t.psi.2 a u).trans k⟩
  · obtain ⟨a₀, m, k⟩ := f.combinatorics_graph_eq_lem_462 s a
    obtain ⟨x₀, m', k'⟩ := f.combinatorics_graph_eq_lem_462 s x
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← combinatorics_graph_eq_lem_5482 t.psi.1 k, ← combinatorics_graph_eq_lem_5482 t.psi.1 k', t.psi.2 _ m, t.psi.2 _ m',
      combinatorics_graph_eq_lem_5482 t.psi.1 (b := matrix_linear_le_of_matrix_lem_2 D.L a₀ x₀) ((f.hom s (s.sub _ (f.le a)) x).trans (by rw [f.hom s (s.sub _ (l m)), f.complexAnalyticDef_42, k, k'])),
      t.psi.2 _ (matrix_linear_mem_lem_540 hU _ m _ m'), matrix_linear_le_of_matrix_lem_2, matrix_linear_mem_lem_2430 t _ m _ m']
    exact f'.hom s' (s'.sub _ (l (submodule_mem_lem_354 t _ m))) _
theorem galois_mem_lem_4 (hU : D.Sub U) (s : WittSubspaceNs628 D.L (core_arithmetic_le_lem (coreArithmeticDef_62 D U))) (s' : WittSubspaceNs628 D'.L (core_arithmetic_le_lem (coreArithmeticDef_62 D' U'))) (σ : ℂ ≃+* ℂ) (a : e.map σ = e) {T : Set (CoreArithmeticNs1920 D'.n ℚ)}
    (hT : Submodule.span ℚ T = Subalgebra.toSubmodule (coeff_eq_lem_6 D'.L ℚ)) (o : ∀ ω ∈ T, ∀ z ∈ spectrum ℂ (polynomial_rings_eq_of_matrix_lem_166 ω), σ z = z) : ψ.map σ = ψ := by
  have f := submodule_iff_lem_190.1 t.fac.1
  have f' := submodule_iff_lem_190.1 t.fac.2
  have g' := f'.map σ fun τ _ => matrix_linear_mem_lem_1146 τ
  have t' : CoreArithmeticNs6 (ψ.map σ) U U' β e (e'.map σ) := ⟨⟨t.fac.1, submodule_iff_lem_190.2 g'⟩, t.iso, by rw [← a, ← Matrix.map_mul, t.psi.1],
    matrix_linear_eq_lem_8118 σ fun a m => by rw [← matrix_eq_lem_1334 σ, ← matrix_linear_eq_lem_10968, ← matrix_linear_eq_lem_10968, ← matrix_linear_eq_lem_10968, t.psi.2 a (core_arithmetic_eq_lem_12940 σ.symm a ▸ matrix_linear_mem_lem_1146 σ.symm m)]⟩
  have q : e'.map σ = e' := by_contra fun d => by
    obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := f'.ex
    have matrix_linear_le_lem_2040 := g'.matrix_linear_eq_zero_lem_1342 s' f' d
    have core_arithmetic_le_lem_5916 : e'.map σ *ᵥ x = 0 := by rw [← x1, mulVec_mulVec, matrix_linear_le_lem_2040, zero_mulVec]
    refine (combinatorics_graph_eq_lem_462 (U := U') (g := e' + e'.map σ) (fun ω u => ?_) x (x1 ▸ f'.le x)).elim fun b ⟨m, k⟩ => ?_
    swap
    · obtain ⟨b, u, rfl⟩ := matrix_linear_exists_lem_1480 t b m
      have k' := congrArg (e'.map σ *ᵥ ·) k
      simp only [add_mulVec, mulVec_add, x1, core_arithmetic_le_lem_5916, g'.complexAnalyticDef_42, mulVec_mulVec _ (e'.map σ) e', matrix_linear_le_lem_2040, zero_mulVec, mulVec_zero, zero_add] at k'
      have z := combinatorics_graph_eq_lem_5482 t.psi.1 ((inj (mvpoly_poly_card_ne_zero_lem_12 t' hU s s') b ((t'.psi.2 b u).trans k')).trans (mulVec_zero e).symm)
      rw [add_mulVec, add_mulVec, k', core_arithmetic_le_lem_5916, x1, ← t.psi.2 b u, z, mulVec_zero, add_zero, add_zero] at k
      exact core_arithmetic_le_lem_5742 k.symm
    · replace u : ω ∈ Submodule.span ℚ T := hT.ge u
      induction u using Submodule.span_induction with
      | mem ω u =>
        have c : ω ∈ coeff_eq_lem_6 D'.L ℚ := hT.le (Submodule.subset_span u)
        obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := f'.cen s' (ω := polynomial_rings_eq_of_matrix_lem_166 ω) (matrix_linear_mem_lem_1180 c) (matrix_linear_exists_lem_486 c)
        have matrix_linear_mem_lem_616 := o ω u z (poly_iff_lem_26.2 ⟨x, core_arithmetic_le_lem_5742, by rw [← x1, mulVec_mulVec, matrix_linear_mem_lem_1776, smul_mulVec]⟩)
        refine ⟨z, ?_⟩
        rw [add_mul, smul_add, matrix_linear_ne_zero_lem_38, ← matrix_eq_lem_1334 σ, ← Matrix.map_mul, matrix_linear_ne_zero_lem_38]
        exact congrArg _ (Matrix.ext fun i j => (map_mul σ _ _).trans (congrArg (· * _) matrix_linear_mem_lem_616))
      | zero => exact ⟨0, by rw [zero_smul, show polynomial_rings_eq_of_matrix_lem_166 (0 : CoreArithmeticNs1920 D'.n ℚ) = 0 from Matrix.ext fun _ _ => Rat.cast_zero, mul_zero]⟩
      | add a b _ _ p q =>
        obtain ⟨z, p⟩ := p
        obtain ⟨w, q⟩ := q
        exact ⟨z + w, by rw [show polynomial_rings_eq_of_matrix_lem_166 (a + b) = polynomial_rings_eq_of_matrix_lem_166 a + polynomial_rings_eq_of_matrix_lem_166 b from Matrix.ext fun _ _ => Rat.cast_add _ _, mul_add, p, q, add_smul]⟩
      | smul c a _ p =>
        obtain ⟨z, p⟩ := p
        exact ⟨c * z, by rw [show polynomial_rings_eq_of_matrix_lem_166 (c • a) = (c : ℂ) • polynomial_rings_eq_of_matrix_lem_166 a from Matrix.ext fun _ _ => Rat.cast_mul _ _, mul_smul_comm, p, smul_smul]⟩
  refine ext_iff_mulVec.2 fun b => ?_
  obtain ⟨a, m, k⟩ := f.combinatorics_graph_eq_lem_462 s b
  rw [← combinatorics_graph_eq_lem_5482 t.psi.1 k, ← combinatorics_graph_eq_lem_5482 t'.psi.1 k, t.psi.2 a m, t'.psi.2 a m, q]
omit t
theorem IsSuppAbsLePred (core_arithmetic_eq_lem_20068 : IsContExistsPred12) (val_fld_3346 : F.PolynomialRingsNs1912) : IsSubmoduleAbsExistsPred60 := fun D D' => by
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (Subalgebra.toSubmodule (coeff_eq_lem_6 D'.L ℚ))
  obtain ⟨F₀, f1, f2, linear_recurrence_eq_lem_228⟩ := polynomialRingsDef_528 (⋃ ω ∈ T, spectrum ℂ (polynomial_rings_eq_of_matrix_lem_166 ω)) (T.finite_toSet.biUnion fun ω _ => finite_spectrum _) fun z m => by
    obtain ⟨ω, u, m⟩ := Set.mem_iUnion₂.1 m
    refine ⟨sum_prod_le_of_norm_lem (matrix_linear_eq_of_mvpoly_poly_lem_196 ω) m, log_le_lem (hT.le (Submodule.subset_span u)) m, fun σ => Set.mem_iUnion₂.2 ⟨ω, u, ?_⟩⟩
    obtain ⟨x, d, e⟩ := poly_iff_lem_26.1 m
    exact poly_iff_lem_26.2 ⟨σ ∘ x, combinatorics_graph_ne_lem_46 σ d, by rw [← matrix_eq_lem_1334 σ, ← matrix_linear_eq_lem_10968, e, matrix_linear_eq_lem_13994]⟩
  have mvpoly_poly_tot_deg_le_lem_236 : ∀ D : PolynomialRingsNs280, 0 < (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs := fun D => Int.natAbs_pos.2 fun z => det_ne_zero_lem_14 (R := ℚ) D.mem (by
    rw [show matrix_linear_mem_lem_2370 D.L ℚ = (matrix_linear_mem_lem_2370 D.L ℤ).map (Int.cast : ℤ → ℚ) from Matrix.ext fun i j => by simp [matrix_linear_mem_lem_2370], ← Int.cast_det, z, Int.cast_zero])
  refine ⟨(4 * D.n).factorial * ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs * (matrix_linear_mem_lem_2370 D'.L ℤ).det.natAbs), F₀, f1, f2,
    fun y y' U U' β e e' ψ N N' h h' t d d' => ?_⟩
  have s := matrix_linear_mem_lem_1614 val_fld_3346 h
  have s' := matrix_linear_mem_lem_1614 val_fld_3346 h'
  have p := mvpoly_poly_card_ne_zero_lem_12 t h.1.2.1 s s'
  refine ⟨p, fun σ a b => galois_mem_lem_4 t h.1.2.1 s s' σ b hT fun ω u z m => a z (linear_recurrence_eq_lem_228 (Set.mem_iUnion₂.2 ⟨ω, u, m⟩)), fun T R sl =>
    ⟨mul_pos (Nat.factorial_pos _) (mul_pos (mvpoly_poly_tot_deg_le_lem_236 D) (mvpoly_poly_tot_deg_le_lem_236 D')), ?_, ?_⟩⟩
  · obtain ⟨-, ⟨q, q', q0, witt_subspace_eq_lem_336, -, -, k⟩, -⟩ := core_arithmetic_eq_lem_20068 _ _ _ _ ℂ T R e e e (det_ne_zero_lem_14 D.mem) (det_ne_zero_lem_14 D.mem) (matrix_linear_eq_lem_1932 p.1) sl
    exact matrix_linear_prop_of_matrix_det_lem_22 (matrix_linear_eq_lem_1932 p.1) (submodule_iff_lem_190.1 t.fac.1) s d k (mul_dvd_mul (Nat.dvd_factorial q0 witt_subspace_eq_lem_336) (dvd_mul_right _ _))
  · obtain ⟨-, ⟨q, q', q0, witt_subspace_eq_lem_336, -, -, k⟩, -⟩ := core_arithmetic_eq_lem_20068 _ _ _ _ ℂ T R e e' ψ (det_ne_zero_lem_14 D.mem) (det_ne_zero_lem_14 D'.mem) p sl
    exact matrix_linear_prop_of_matrix_det_lem_22 p (submodule_iff_lem_190.1 t.fac.2) s' d' k (mul_dvd_mul (Nat.dvd_factorial q0 witt_subspace_eq_lem_336) (dvd_mul_left _ _))
end PureShimura.CoreArithmeticNs2568.ArtinGaloisNs2456
