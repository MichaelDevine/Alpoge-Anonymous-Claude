import Proofs.MatrixLinear.MatrixLinearNs2294MatrixLinearNs1644
import Proofs.ArtinGalois.MMatrixLinearEq
import Proofs.ArtinGalois.ArtinGaloisNs2478ArtinGaloisEq
import Proofs.ArtinGalois.FArtinGalois2266
import Proofs.PolynomialRings.PolynomialRingsEqPart7

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.MatrixLinearNs2294
open Matrix PureShimura.L PureShimura.MatrixLinearNs1452 PureShimura.LT.A CoreArithmeticNs1734 Complex
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open MatrixLinearNs2 (complex_analytic_eq_lem_4 artin_galois_eq_lem_1714)
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4)
variable {n N m l l₀ : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct N} {L'' : MatrixMatrixSumStruct m} {Q : Matrix (Fin N) (Fin n) ℂ}

theorem matrixMatrixDef_222 {c : ℂ} (h : ∀ σ : LinearRecurrenceNs94, σ c = c) : ∃ q : ℚ, (q : ℂ) = c := PureShimura.MatrixLinearNs826.ArtinGaloisNs2478.artin_galois_eq_lem_2448 (MatrixLinearNs2372.F.artin_galois_eq_lem_8254 MatrixLinearNs2372.F.polynomial_rings_eq_lem_770) h
variable (L L' Q) in
def MatrixLinearNs2280 : Prop := ∀ x y, Q *ᵥ B L x y = B L' (Q *ᵥ x) (Q *ᵥ y)
theorem matrix_iff_lem_156 : MatrixLinearNs2280 L L' Q ↔ ∀ x, Q * ad L ℂ x = ad L' ℂ (Q *ᵥ x) * Q := forall_congr' fun x =>
  (ext_iff_mulVec.trans (forall_congr' fun y => by rw [artin_galois_eq_lem_5694, artin_galois_eq_lem_5694, mulVec_mulVec, mulVec_mulVec])).symm
theorem MatrixLinearNs2280.mul {Q' : Matrix (Fin m) (Fin N) ℂ} (a : MatrixLinearNs2280 L' L'' Q') (b : MatrixLinearNs2280 L L' Q) : MatrixLinearNs2280 L L'' (Q' * Q) := fun x y => by
  rw [← mulVec_mulVec, b, a, mulVec_mulVec, mulVec_mulVec]
theorem MatrixLinearNs2280.map (a : MatrixLinearNs2280 L L' Q) (σ : LinearRecurrenceNs94) : MatrixLinearNs2280 L L' (Q.map σ) := fun x y => by
  rw [← artin_galois_eq_lem_2548 σ x, ← artin_galois_eq_lem_2548 σ y, ← matrix_eq_lem_1498, ← artin_galois_eq_of_matrix_lem_80, ← artin_galois_eq_of_matrix_lem_80, ← artin_galois_eq_of_matrix_lem_80, a, matrix_eq_lem_1498]
theorem MatrixLinearNs2280.core_arithmetic_eq_lem_90 {L' : MatrixMatrixSumStruct n} {P P' : CoreArithmeticNs1920 n ℂ} (a : MatrixLinearNs2280 L L' P) (e : P * P' = 1) : MatrixLinearNs2280 L' L P' := fun x y => by
  rw [← one_mulVec (B L _ _), ← mul_eq_one_comm.1 e, ← mulVec_mulVec, a, mulVec_mulVec x, mulVec_mulVec y, e, one_mulVec, one_mulVec]
theorem matrix_linear_mem_lem_2678 {H : ArtinGaloisNs1828 N l} {x} (σ : LinearRecurrenceNs94) (h : x ∈ IsMatrixLinearExistsPred476 H) : S σ x ∈ IsMatrixLinearExistsPred476 H := fun i f => (congrArg σ (h i f)).trans (map_zero σ)
theorem MatrixLinearNs492.map {H : ArtinGaloisNs1828 N l} {H₀ : ArtinGaloisNs1828 n l₀} (q : MatrixLinearNs492 H H₀ Q) (σ : LinearRecurrenceNs94) : MatrixLinearNs492 H H₀ (Q.map σ) :=
  ⟨q.σ, q.σ₀, matrix_iff_lem_156.1 (MatrixLinearNs2280.map q.matrix_linear_le_of_matrix_lem_2 σ), fun v => let ⟨w, e⟩ := q.artin_galois_eq_of_matrix_lem (S σ.symm v); ⟨S σ w, by rw [← artin_galois_eq_of_matrix_lem_80, e, artin_galois_eq_lem_2548]⟩,
    fun x h => by rw [← artin_galois_eq_lem_2548 σ x, ← artin_galois_eq_of_matrix_lem_80]; exact matrix_linear_mem_lem_2678 σ (q.matrix_linear_le_lem_378 _ (matrix_linear_mem_lem_2678 _ h))⟩
theorem MatrixLinearNs1998.map {π} (h : MatrixLinearNs1998 L π) (σ : LinearRecurrenceNs94) : MatrixLinearNs1998 L (π.map σ) := fun x => ext_iff_mulVec.2 fun y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← artin_galois_eq_lem_5694, ← artin_galois_eq_lem_5694, ← artin_galois_eq_lem_2548 σ x, ← artin_galois_eq_lem_2548 σ y, ← matrix_eq_lem_1498, ← artin_galois_eq_of_matrix_lem_80, ← artin_galois_eq_of_matrix_lem_80, h.r, matrix_eq_lem_1498]
theorem MatrixLinearNs1998.val_lt_lem_128 {π P P' : CoreArithmeticNs1920 n ℂ} {L' : MatrixMatrixSumStruct n} (h : MatrixLinearNs1998 L π) (a : MatrixLinearNs2280 L L' P) (e : P * P' = 1) : MatrixLinearNs1998 L' (P * π * P') :=
  fun x => ext_iff_mulVec.2 fun y => by
    simp only [← mulVec_mulVec, ← artin_galois_eq_lem_5694]
    rw [a.core_arithmetic_eq_lem_90 e, h.r, a, mulVec_mulVec x, e, one_mulVec]
theorem matrix_linear_eq_lem_8002 : IsMatrixLinearEqPred828 := fun D C g => by
  obtain ⟨σ, u, -, hm, c⟩ := g.artin_galois_exists_lem_806
  have e := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u)
  rw [M.combinatorics_graph_iff_lem_90] at c
  have k : ∀ x, g.P₀ *ᵥ x ∈ core_arithmetic_le_lem g.𝔱 ↔ x ∈ IsMatrixLinearExistsPred476 g.H₀ := fun x => ⟨fun a => matrix_linear_mem_lem_1746 σ fun h b => mulVec_injective_of_isUnit u (by
    rw [matrix_iff_lem_156.2 hm, M.artin_galois_eq_zero_lem_244 g.matrix_linear_mem_of_mvpoly_poly_lem_134 _ (c h b) _ a, mulVec_zero]), c x⟩
  refine ⟨g.matrix_linear_mem_of_mvpoly_poly_lem_134, σ, u, hm, k, fun τ => ⟨σ, σ, matrix_iff_lem_156.1 (((matrix_iff_lem_156.2 hm).core_arithmetic_eq_lem_90 e).mul ((matrix_iff_lem_156.2 hm).map τ)), mulVec_surjective_iff_isUnit.2
    ((IsUnit.of_mul_eq_one_right _ e).mul (u.map τ.toRingHom.mapMatrix)), fun x a => (k _).1 ?_⟩⟩
  rw [mulVec_mulVec, ← mul_assoc, e, one_mul, ← artin_galois_eq_lem_2548 τ x, ← artin_galois_eq_of_matrix_lem_80]
  exact M.artin_galois_eq_zero_lem_990 τ (c _ (matrix_linear_mem_lem_2678 _ a))

variable {D : PolynomialRingsNs280} {s : CoreArithmeticNs1734.PolynomialRingsNs1658} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {E : Matrix (Fin s.s.N) (Fin D.n) ℂ} {g : CoreArithmeticNs1920 s.s.N ℂ}
variable (s y E) in
structure MatrixLinearNs718 : Prop where
  artin_galois_eq_of_matrix_lem : Function.Surjective E.mulVec
  lm : MatrixLinearNs2280 D.L s.H.L E
  ker : ∀ x, E *ᵥ x = 0 ↔ ∀ y' ∈ D.X, D.artinGaloisDef_152 y' *ᵥ x = 0
  rk : (E * D.mvpoly_poly_coeff_ne_zero_lem y).rank = s.s.m
  up : ∀ x, E *ᵥ D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x ∈ submoduleDef_222 s.H ℂ (IsAbsLtPred38 s.μ) ∧ E *ᵥ (1 - D.pm y) *ᵥ x ∈ submoduleDef_222 s.H ℂ (IsAbsLtPred38 (-s.μ))ᶜ
theorem surj_iff_lem_32 : CoreArithmeticNs3762.Frame s.s y E ↔ MatrixLinearNs718 s y E := by
  have r : E.rank = s.s.N ↔ Function.Surjective E.mulVec :=
    ⟨fun h => LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin) (h.trans (by simp))),
      fun h => by rw [Matrix.rank, LinearMap.range_eq_top.2 h]; simp⟩
  have v : ∀ (A : CoreArithmeticNs1920 D.n ℂ) a, E a ᵥ* A = 0 ↔ ∀ x, (E *ᵥ A *ᵥ x) a = 0 := fun A a =>
    dotProduct_eq_zero_iff.symm.trans (forall_congr' fun x => by rw [← dotProduct_mulVec]; rfl)
  have abelianHeightsDef_260 : ∀ a, s.s.w a ≠ 2 ↔ s.H.wt a ∉ IsAbsLtPred38 s.μ := fun a => by
    have := s.hH.2.2 a; have := (s.s.w a).2
    simp only [IsAbsLtPred38, Set.mem_setOf_eq, Ne, Fin.ext_iff]; omega
  have complexAnalyticDef_38 : ∀ a, s.s.w a = 0 ↔ s.H.wt a ∉ (IsAbsLtPred38 (-s.μ))ᶜ := fun a => by
    have := s.hH.2.2 a
    simp only [IsAbsLtPred38, Set.mem_compl_iff, Set.mem_setOf_eq, Fin.ext_iff, dotProduct_neg]; omega
  have complexAnalyticDef_128 : ∀ a, E a ᵥ* D.pm y = E a ↔ E a ᵥ* (1 - D.pm y) = 0 := fun a => by rw [vecMul_sub, vecMul_one, sub_eq_zero, eq_comm]
  simp only [CoreArithmeticNs3762.Frame, r, ← s.hH.2.1, ← matrix_iff_lem_156, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, v]
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, fun x => ⟨fun i f => (e i).1 f x, fun i f => (e i).2 f x⟩⟩,
    fun f => ⟨f.1, f.2, f.3, f.4, fun i => ⟨fun a x => (f.5 x).1 i a, fun a x => (f.5 x).2 i a⟩⟩⟩
theorem MatrixLinearNs718.mul (f : MatrixLinearNs718 s y E) (a : Lie.MatrixLinearNs34 s.H.L g) (r : (g * E * D.mvpoly_poly_coeff_ne_zero_lem y').rank = s.s.m)
    (u : ∀ x, (g * E) *ᵥ D.mvpoly_poly_coeff_ne_zero_lem y' *ᵥ x ∈ submoduleDef_222 s.H ℂ (IsAbsLtPred38 s.μ) ∧ (g * E) *ᵥ (1 - D.pm y') *ᵥ x ∈ submoduleDef_222 s.H ℂ (IsAbsLtPred38 (-s.μ))ᶜ) : MatrixLinearNs718 s y' (g * E) :=
  ⟨fun v => by
    obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 a.1 v
    obtain ⟨w, rfl⟩ := f.artin_galois_eq_of_matrix_lem w
    exact ⟨w, (mulVec_mulVec _ _ _).symm⟩, (matrix_iff_lem_156.2 a.2).mul f.lm, fun x => by
      rw [← f.ker, ← mulVec_mulVec, (mulVec_injective_of_isUnit a.1).eq_iff' (mulVec_zero _)], r, u⟩
theorem MatrixLinearNs718.val_lt_lem_128 (f : MatrixLinearNs718 s y E) (a : Lie.MatrixLinearNs34 s.H.L g) {G G' : CoreArithmeticNs1920 D.n ℂ} (b : PureShimura.L.MatrixLinearNs2814 D.L G) (e : G * G' = 1) (c : mvpoly_poly_eq_lem_10 y' = G *ᵥ mvpoly_poly_eq_lem_10 y)
    (k : g * E = E * G') : MatrixLinearNs718 s y' (g * E) := by
  have t : G' * D.artinGaloisDef_152 y' = D.artinGaloisDef_152 y * G' := by rw [PolynomialRingsNs280.artinGaloisDef_152, b.core_arithmetic_eq_lem_90 e, c, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]; rfl
  have t2 : G' * D.artinGaloisDef_152 y' ^ 2 = D.artinGaloisDef_152 y ^ 2 * G' := SemiconjBy.pow_right t 2
  have p1 : G' * D.mvpoly_poly_coeff_ne_zero_lem y' = D.mvpoly_poly_coeff_ne_zero_lem y * G' := by simp [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, mul_add, add_mul, t, t2]
  have p2 : G' * (1 - D.pm y') = (1 - D.pm y) * G' := by simp [PolynomialRingsNs280.pm, mul_sub, sub_mul, t, t2]
  refine f.mul a (by
    rw [k, Matrix.mul_assoc, p1, ← Matrix.mul_assoc, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_left_inverse e), f.rk]) fun x => ?_
  rw [k, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec x G', mulVec_mulVec x G', p1, p2, ← mulVec_mulVec, ← mulVec_mulVec]
  exact f.up _
theorem core_arithmetic_eventually_lem_14 {H : ArtinGaloisNs1828 N l} {E : Matrix (Fin N) (Fin D.n) ℂ} (f : MatrixLinearNs2280 D.L H.L E) {z} (e : E *ᵥ (-I • mvpoly_poly_eq_lem_10 y) = z) (c : z ∈ IsMatrixLinearExistsPred476 H) (x a) :
    (E *ᵥ D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x) a = (polynomial_rings_exists_lem_10 H a z + polynomial_rings_exists_lem_10 H a z ^ 2) / 2 * (E *ᵥ x) a ∧
      (E *ᵥ (1 - D.pm y) *ᵥ x) a = (2 + polynomial_rings_exists_lem_10 H a z - polynomial_rings_exists_lem_10 H a z ^ 2) / 2 * (E *ᵥ x) a := by
  have k : ∀ x, (E *ᵥ D.artinGaloisDef_152 y *ᵥ x) a = I * polynomial_rings_exists_lem_10 H a z * (E *ᵥ x) a := fun x => by
    rw [mul_assoc, ← matrix_linear_mem_lem_36 c, ← e, ← f, map_smul, LinearMap.smul_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    simp [artin_galois_eq_lem_5694, PolynomialRingsNs280.artinGaloisDef_152]
  simp only [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, PolynomialRingsNs280.pm, sq, neg_mulVec, sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, one_mulVec, mulVec_neg, mulVec_sub,
    mulVec_add, mulVec_smul, Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, k]
  exact ⟨by linear_combination (-(polynomial_rings_exists_lem_10 H a z + polynomial_rings_exists_lem_10 H a z ^ 2) / 2 * (E *ᵥ x) a) * I_mul_I,
    by linear_combination (-(polynomial_rings_exists_lem_10 H a z - polynomial_rings_exists_lem_10 H a z ^ 2) / 2 * (E *ᵥ x) a) * I_mul_I⟩
theorem MatrixLinearNs718.co (f : MatrixLinearNs718 s y E) (c : E *ᵥ (-I • mvpoly_poly_eq_lem_10 y) ∈ IsMatrixLinearExistsPred476 s.H) : MatrixLinearNs44 s.H s.μ (E *ᵥ (-I • mvpoly_poly_eq_lem_10 y)) := by
  generalize e : E *ᵥ (-I • mvpoly_poly_eq_lem_10 y) = z at *
  have k : ∀ a, (s.H.wt a ⬝ᵥ s.μ ≤ 0 → polynomial_rings_exists_lem_10 s.H a z + polynomial_rings_exists_lem_10 s.H a z ^ 2 = 0) ∧ (s.H.wt a ⬝ᵥ s.μ < 0 → polynomial_rings_exists_lem_10 s.H a z = -1) := fun a => by
    obtain ⟨x, u⟩ := f.artin_galois_eq_of_matrix_lem (artin_galois_le_lem_2990 a)
    obtain ⟨p1, p2⟩ := core_arithmetic_eventually_lem_14 f.lm e c x a
    rw [u, show artin_galois_le_lem_2990 a a = 1 from Pi.single_eq_same _ _] at p1 p2
    have : s.H.wt a ⬝ᵥ s.μ ≤ 0 → polynomial_rings_exists_lem_10 s.H a z + polynomial_rings_exists_lem_10 s.H a z ^ 2 = 0 := fun b => by linear_combination 2 * (f.up x).1 a b.not_gt - 2 * p1
    exact ⟨this, fun b => by linear_combination (f.up x).2 a (not_not.2 (absDef.not_right.2 b.not_ge)) - p2 + this b.le / 2⟩
  refine ⟨c, fun a => ?_⟩
  obtain ⟨b, u⟩ := MatrixLinearNs2.matrix_linear_eq_lem_3368 s.hH.1 a
  have v := k b
  rw [MatrixLinearNs2.matrix_linear_eq_zero_lem_1654 u, poly_nat_deg_eq_lem_26 s.hH.1 c u] at v
  have := s.hH.2.2 a
  have := (s.s.w a).2
  rcases lt_trichotomy (s.H.wt a ⬝ᵥ s.μ) 0 with t | t | t
  · rw [(k a).2 t, show s.H.wt a ⬝ᵥ s.μ = -1 by omega]; simp
  · rw [t, Int.cast_zero]; linear_combination (k a).1 t.le / 2 - v.1 (by omega) / 2
  · rw [show s.H.wt a ⬝ᵥ s.μ = 1 by omega, Int.cast_one]; linear_combination -v.2 (by omega)

variable {𝔱 : MatrixLinearNs1520 D.n} {H₀ : ArtinGaloisNs1828 D.n l₀} {P : CoreArithmeticNs1920 D.n ℂ}
namespace MatrixLinearNs1644
variable (d : MatrixLinearNs1644 D 𝔱 H₀ P)
include d
theorem r : P * P⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 d.un)
theorem mvpoly_poly_le_of_submodule_lem : P⁻¹ * P = 1 := mul_eq_one_comm.1 d.r
theorem IsMatrixDetNeZeroPred8 (x) : P *ᵥ P⁻¹ *ᵥ x = x := by rw [mulVec_mulVec, d.r, one_mulVec]
theorem convex_measure_le_lem_54 (x) : P⁻¹ *ᵥ P *ᵥ x = x := by rw [mulVec_mulVec, d.mvpoly_poly_le_of_submodule_lem, one_mulVec]
theorem artinGaloisDef_58 : MatrixLinearNs2280 H₀.L D.L P := matrix_iff_lem_156.2 d.hm
theorem matrix_deriv_coeff_eq_lem {x} (h : x ∈ core_arithmetic_le_lem 𝔱) : P⁻¹ *ᵥ x ∈ IsMatrixLinearExistsPred476 H₀ := (d.matrix_linear_le_lem_378 _).1 ((d.IsMatrixDetNeZeroPred8 x).symm ▸ h)
theorem sumDef_200 (c : ℂ) : c • mvpoly_poly_eq_lem_10 D.y₀ ∈ core_arithmetic_le_lem 𝔱 := Submodule.smul_mem _ _ (M.matrix_linear_iff_lem_426 d.matrix_linear_mem_of_mvpoly_poly_lem_134.1.2.2)
theorem artin_galois_eq_of_matrix_lem (f : MatrixLinearNs718 s y E) : Function.Surjective (E * P).mulVec := fun v =>
  let ⟨w, e⟩ := f.artin_galois_eq_of_matrix_lem v; ⟨P⁻¹ *ᵥ w, by rw [← mulVec_mulVec, d.IsMatrixDetNeZeroPred8, e]⟩
theorem matrix_linear_eq_lem_13090 (f : MatrixLinearNs718 s y E) (c : ∀ a ∈ 𝔱, SchemesCurvesNs156 s.H (E *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a))) : MatrixLinearNs492 s.H H₀ (E * P) :=
  ⟨s.hH.1, d.σ, matrix_iff_lem_156.1 (f.lm.mul d.artinGaloisDef_58), d.artin_galois_eq_of_matrix_lem f, fun x a => mulVec_mulVec x E P ▸
    M.submodule_le_lem_38 (W := (IsMatrixLinearExistsPred476 s.H).comap E.mulVecLin) (fun t b => LT.matrix_linear_eq_lem_13572 t ▸ c t b) ((d.matrix_linear_le_lem_378 x).2 a)⟩
theorem matrix_linear_exists_of_matrix_lem_4 {H : ArtinGaloisNs1828 N l} {E : Matrix (Fin N) (Fin D.n) ℂ} (q : MatrixLinearNs492 H H₀ (E * P)) {x} (h : x ∈ core_arithmetic_le_lem 𝔱) : E *ᵥ x ∈ IsMatrixLinearExistsPred476 H := by
  rw [← d.IsMatrixDetNeZeroPred8 x, mulVec_mulVec]; exact q.matrix_linear_le_lem_378 _ (d.matrix_deriv_coeff_eq_lem h)
theorem sum_exists_of_lin_indep_lem (nil : IsMatrixLinearExistsPred628) (f : MatrixLinearNs718 s D.y₀ E) {b : Fin s.l → _} (hb : ∀ k, s.H.wt (b k) = Pi.single k 1) : ∃ g ∈ G s.H ⊤ (⊤ : Subring ℂ),
    MatrixLinearNs718 s D.y₀ (g * E) ∧ MatrixLinearNs492 s.H H₀ (g * E * P) ∧ ∃ t : Fin s.l → _, ∀ k, (g * E * P) (b k) (t k) = 1 := by
  have σ := s.hH.1
  have γ := (convexMeasureDef_464 σ).1
  obtain ⟨k, linear_recurrence_eq_lem_486, q⟩ := matrix_linear_exists_of_surj_lem_8 nil σ d.σ (matrix_iff_lem_156.1 (f.lm.mul d.artinGaloisDef_58)) (d.artin_galois_eq_of_matrix_lem f)
  rw [← Matrix.mul_assoc] at q
  have c := d.matrix_linear_exists_of_matrix_lem_4 q (d.sumDef_200 (-I))
  have lm := (matrix_iff_lem_156.2 (γ.matrix_linear_prop_lem_1686 linear_recurrence_eq_lem_486).2).mul f.lm
  have mvpoly_poly_ideal_mem_lem_34 : ∀ v, ∃ x, (k * E) *ᵥ x = v := fun v => let ⟨x, e⟩ := q.artin_galois_eq_of_matrix_lem v; ⟨P *ᵥ x, (mulVec_mulVec _ _ _).trans e⟩
  have p := core_arithmetic_eventually_lem_14 lm rfl c
  have matrix_linear_eq_lem_12938 : ∀ a, polynomial_rings_exists_lem_10 s.H a ((k * E) *ᵥ (-I • mvpoly_poly_eq_lem_10 D.y₀)) ∈ ({0, 1, -1} : Set ℂ) := fun a => by
    obtain ⟨x, e⟩ := mvpoly_poly_ideal_mem_lem_34 (artin_galois_le_lem_2990 a)
    obtain ⟨m, u, v⟩ := LT.norm_le_of_matrix_abs_lem_2 D.mem (x := P *ᵥ artin_galois_le_lem_2990 (q.row a).choose) (fun z => matrix_linear_ne_zero_lem_258 (by rw [← d.convex_measure_le_lem_54 (artin_galois_le_lem_2990 _), z, mulVec_zero])) (by
      rw [← d.IsMatrixDetNeZeroPred8 (mvpoly_poly_eq_lem_10 _), ← artin_galois_eq_lem_5694, ← d.artinGaloisDef_58, matrix_eq_lem_1394 (d.matrix_deriv_coeff_eq_lem (M.matrix_linear_iff_lem_426 d.matrix_linear_mem_of_mvpoly_poly_lem_134.1.2.2)), mulVec_smul])
    rw [← d.IsMatrixDetNeZeroPred8 (-I • _), mulVec_mulVec, ← q.artinGaloisDef_934 (d.matrix_deriv_coeff_eq_lem (d.sumDef_200 _)) (q.row a).choose_spec, mulVec_smul, map_smul, v, smul_eq_mul, ← mul_assoc]
    obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = -1 := by rw [abs_le] at u; omega
    all_goals simp
  generalize (k * E) *ᵥ (-I • mvpoly_poly_eq_lem_10 D.y₀) = z at *
  obtain ⟨ν, v⟩ := matrix_linear_exists_lem_1430 σ c fun a => by
    rcases matrix_linear_eq_lem_12938 a with t | t | t
    exacts [⟨0, by simpa using t⟩, ⟨1, by simpa using t⟩, ⟨-1, by simpa using t⟩]
  replace matrix_linear_eq_lem_12938 : ∀ a, s.H.wt a ⬝ᵥ ν = 0 ∨ s.H.wt a ⬝ᵥ ν = 1 ∨ s.H.wt a ⬝ᵥ ν = -1 := fun a => by
    have := matrix_linear_eq_lem_12938 a
    simp only [v, Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact_mod_cast this
  obtain ⟨ρ, r1, r2, -⟩ := σ.refine s.μ
  obtain ⟨ρ', matrix_linear_le_lem_238, matrix_linear_le_lem_1950, -⟩ := σ.refine ν
  obtain ⟨k', linear_recurrence_eq_lem_500, e⟩ := MatrixLinearNs2.matrix_linear_exists_lem_162 γ.toArtinGaloisNs636 linear_recurrence_eq_lem_486
  obtain ⟨u, u1, w, ⟨abelianHeightsDef_260, ω, complexAnalyticDef_38, -⟩, u', core_arithmetic_eq_lem_20322, rfl⟩ := γ.core_arithmetic_exists_lem_752 (fun a b _ => r1 a b) (fun a b _ => matrix_linear_le_lem_238 a b) linear_recurrence_eq_lem_500
  obtain ⟨x, x1, e1⟩ := MatrixLinearNs2.combinatorics_graph_eq_lem_2150 γ.toArtinGaloisNs636 u1
  obtain ⟨x', core_arithmetic_le_lem_5742, e2⟩ := MatrixLinearNs2.combinatorics_graph_eq_lem_2150 γ.toArtinGaloisNs636 core_arithmetic_eq_lem_20322
  have core_arithmetic_le_lem_1694 := matrix_linear_le_lem_1716 (γ.matrix_linear_le_lem_968 (C := ArtinGaloisNs2926 s.μ) (fun a _ b => r2 a b.2) x1).2
  have y2 := matrix_linear_le_lem_1716 (γ.matrix_linear_le_lem_968 (C := ArtinGaloisNs2926 ν) (fun a _ b => matrix_linear_le_lem_1950 a b.2) core_arithmetic_le_lem_5742).2
  have key : ∀ a b, x' *ᵥ (k * E) *ᵥ a = (k * E) *ᵥ b → (w * k * E) *ᵥ a = x *ᵥ E *ᵥ b := fun a b t => by
    rw [← one_mulVec (E *ᵥ b), ← mul_eq_one_comm.1 e, ← mulVec_mulVec _ _ k, mulVec_mulVec b, ← t, mulVec_mulVec _ _ x', mul_assoc _ u', e2,
      mul_one, mulVec_mulVec _ x, ← mul_assoc, mul_eq_one_comm.1 e1, one_mul, mulVec_mulVec, Matrix.mul_assoc]
  have a1 := γ.matrix_linear_prop_lem_1686 (mul_mem abelianHeightsDef_260 linear_recurrence_eq_lem_486)
  have f1 : MatrixLinearNs718 s D.y₀ (w * k * E) := f.mul a1 (by
    rw [Matrix.mul_assoc, rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 a1.1), f.rk]) fun a => by
      obtain ⟨b, t⟩ := mvpoly_poly_ideal_mem_lem_34 (x' *ᵥ (k * E) *ᵥ D.mvpoly_poly_coeff_ne_zero_lem D.y₀ *ᵥ a)
      obtain ⟨b', t'⟩ := mvpoly_poly_ideal_mem_lem_34 (x' *ᵥ (k * E) *ᵥ (1 - D.pm D.y₀) *ᵥ a)
      have m := y2.1 ((k * E) *ᵥ D.mvpoly_poly_coeff_ne_zero_lem D.y₀ *ᵥ a) fun i j => by
        rcases matrix_linear_eq_lem_12938 i with o | o | o <;> simp [(p a i).1, v, o, IsAbsLtPred38] at j ⊢
      have m' := y2.2 ((k * E) *ᵥ (1 - D.pm D.y₀) *ᵥ a) fun i j => by
        rcases matrix_linear_eq_lem_12938 i with o | o | o <;> simp [o, IsAbsLtPred38] at j
        norm_num [(p a i).2, v, o]
      rw [key _ (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ *ᵥ b) (funext fun i => by
          have := m i
          rw [(p b i).1, t]
          rcases matrix_linear_eq_lem_12938 i with o | o | o <;> simp_all only [IsAbsLtPred38, Set.mem_setOf_eq] <;> norm_num at this ⊢ <;> exact this),
        key _ ((1 - D.pm D.y₀) *ᵥ b') (funext fun i => by
          have := m' i
          rw [(p b' i).2, t']
          rcases matrix_linear_eq_lem_12938 i with o | o | o <;> simp_all only [IsAbsLtPred38, Set.mem_setOf_eq, Set.mem_compl_iff, dotProduct_neg] <;> norm_num at this ⊢ <;>
            exact this)]
      exact ⟨core_arithmetic_le_lem_1694.1 _ (f.up b).1, core_arithmetic_le_lem_1694.2 _ (f.up b').2⟩
  have witt_subspace_eq_lem_336 := q.mul (γ.matrix_linear_prop_lem_1686 abelianHeightsDef_260) (polynomial_rings_iff_lem_564.2 fun a b i j => complexAnalyticDef_38 a b fun o => i (by rw [o, show s.H.wt b = 0 from j, map_zero]; rfl))
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at witt_subspace_eq_lem_336
  choose t ht using witt_subspace_eq_lem_336.row
  obtain ⟨v', core_arithmetic_eq_lem_15176⟩ : ∃ v : Fin s.l → ℂˣ, ∀ j, v j * (w * k * E * P) (b j) (t (b j)) = 1 :=
    ⟨fun j => (Units.mk0 _ (ht (b j)))⁻¹, fun j => inv_mul_cancel₀ (ht (b j))⟩
  have t1 := MatrixLinearNs2.matrix_linear_mem_lem_2716 (H := s.H) v'
  have a2 := γ.matrix_linear_prop_lem_1686 (matrix_linear_ne_zero_lem_222 (Λ := ⊤) t1)
  have abs_ne_zero_lem_140 : ∀ T, artin_galois_eq_lem_1714 s.H v' ∈ CoreArithmeticNs2718 s.H ℂ T := fun T => polynomial_rings_iff_lem_564.2 fun a b i j =>
    diagonal_apply_ne _ fun o => i (o ▸ j)
  refine ⟨_, mul_mem (matrix_linear_ne_zero_lem_222 t1) (mul_mem abelianHeightsDef_260 linear_recurrence_eq_lem_486), ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc _ _ P]
  refine ⟨f1.mul a2 (by rw [Matrix.mul_assoc, rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 a2.1), f1.rk]) fun a => ?_,
    witt_subspace_eq_lem_336.mul a2 (abs_ne_zero_lem_140 _), t ∘ b, fun j => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec _ (artin_galois_eq_lem_1714 _ _)]
    exact ⟨abs_ne_zero_lem_140 _ _ (f1.up a).1, abs_ne_zero_lem_140 _ _ (f1.up a).2⟩
  · rw [artin_galois_eq_lem_1714, diagonal_mul, hb, MatrixLinearNs2.matrix_linear_mem_lem_1168]
    exact core_arithmetic_eq_lem_15176 j
theorem tor {g g' : CoreArithmeticNs1920 D.n ℂ} (a : MatrixLinearNs2280 D.L D.L g) (e : g * g' = 1) (f : ∀ x ∈ core_arithmetic_le_lem 𝔱, g *ᵥ x = x) : ∃ u, g * P = P * artin_galois_eq_lem_1714 H₀ u := by
  have h := matrix_iff_lem_156.1 ((d.artinGaloisDef_58.core_arithmetic_eq_lem_90 d.r).mul (a.mul d.artinGaloisDef_58))
  obtain ⟨y, m, -, r⟩ := matrixDef_8 d.σ
  obtain ⟨u, -, k⟩ := MatrixLinearNs2.coeff_iff_lem_50.1 ((convexMeasureDef_464 d.σ).2.tor (A := ⊤) h (g' := P⁻¹ * (g' * P)) (by
    rw [mul_assoc, mul_assoc, ← mul_assoc P, d.r, one_mul, ← mul_assoc g, e, one_mul, d.mvpoly_poly_le_of_submodule_lem]) (fun i j z => by_contra fun o => z
      (sub_eq_zero.2 (r _ _ ((matrix_linear_eq_lem_10736 (d₀ := (polynomial_rings_exists_lem_10 H₀ · y)) (d := (polynomial_rings_exists_lem_10 H₀ · y))).1 (by
        rw [← matrix_mem_lem_184 m, h, ← mulVec_mulVec, ← mulVec_mulVec, f _ ((d.matrix_linear_le_lem_378 y).2 m), d.convex_measure_le_lem_54]) i j o).symm))) fun _ => trivial)
  exact ⟨u, by rw [← k, ← mul_assoc, d.r, one_mul]⟩
end MatrixLinearNs1644

end PureShimura.ArtinGaloisNs1838.MatrixLinearNs2294
