import Proofs.ArtinGalois.AArtinGaloisEqPart2
import Proofs.ArtinGalois.AArtinGaloisIff
import Proofs.MatrixLinear.UFinrankExists70

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A
open Matrix PureShimura.L PureShimura.Lie Complex
open PureShimura.MatrixLinearNs1342 (ArtinGaloisNs912 CombinatoricsGraphNs978 IsMatrixMemPred10 matrix_linear_le_lem_12 idealSumDef absMeasurableDef AbelianHeightsNs16 CoreArithmeticNs782 CoreArithmeticNs3798 IsPolynomialRingsEqZeroPred ConvexMeasureSitesNs zmodDef_386 MatrixLinearNs2008 PolynomialRingsNs1500)
open PureShimura.W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54)
open PureShimura.CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
variable {D : PolynomialRingsNs280} {J : IsPolynomialRingsEqPred490 D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : LinearRecurrenceNs94 → ι → ℤ}
  {𝔪 h_submodule_hyp_14 : Submodule ℂ (CombinatoricsGraphNs978 ι)} {ρ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CombinatoricsGraphNs978 ι} {σ τ : LinearRecurrenceNs94} {x y : IsPolynomialRingsEqPred490 D.n ℂ} {X Y K K' : CombinatoricsGraphNs978 ι} {U : Finset ι}
  {t : CoreArithmeticNs1920 D.n ℚ}

theorem core_arithmetic_eq_lem_9248 (x : IsPolynomialRingsEqPred490 D.n ℂ) : MatrixLinearNs1342.val_lt_lem_128 ρ K K' x = K' * ρ x * K := (mul_assoc _ _ _).symm
omit [DecidableEq ι] in
theorem matrix_eq_lem_1686 (a : IsMatrixMemPred10 E X) (b : IsMatrixMemPred10 E Y) : IsMatrixMemPred10 E (X * Y) := fun p q => by
  rw [mul_apply]; exact sum_mem fun k _ => mul_mem (a p k) (b k q)
theorem matrix_linear_eq_lem_10446 (U : Finset ι) : absMeasurableDef U = 1 - (idealSumDef U + idealSumDef U) := by
  rw [absMeasurableDef, idealSumDef, ← diagonal_one, diagonal_add, diagonal_sub]
  exact congrArg diagonal (funext fun p => by split_ifs <;> norm_num)
theorem artin_galois_iff_lem_782 : absMeasurableDef U * X = X * absMeasurableDef U ↔ idealSumDef U * X = X * idealSumDef U := by
  rw [matrix_linear_eq_lem_10446]
  exact ⟨fun a => smul_right_injective _ (two_ne_zero (α := ℂ)) (by
    simp only [two_smul]; linear_combination (norm := noncomm_ring) -a), fun a => by linear_combination (norm := noncomm_ring) -a - a⟩
theorem matrix_iff_lem_172 {n : ℕ} (w : IsPolynomialRingsEqPred490 n ℂ) : ∃ a b : IsPolynomialRingsEqPred490 n ℝ, w = mvpoly_poly_eq_lem_10 a + I • mvpoly_poly_eq_lem_10 b ∧
    ∀ M : CoreArithmeticNs1920 n ℝ, M.map ofReal *ᵥ w = w → M *ᵥ a = a ∧ M *ᵥ b = b :=
  ⟨fun i => (w i).re, fun i => (w i).im, funext fun i => by simp [mvpoly_poly_eq_lem_10, mul_comm I], fun M e =>
    ⟨funext fun i => by simpa [mulVec, dotProduct] using congrArg re (congrFun e i),
      funext fun i => by simpa [mulVec, dotProduct] using congrArg im (congrFun e i)⟩⟩

variable (R : ArtinGaloisNs912 D J E h ν 𝔪 ρ)
include R
theorem artin_galois_eq_lem_8316 (o : IsPolynomialRingsEqZeroPred E h ν 𝔪 K K') : ArtinGaloisNs912 D J E h ν 𝔪 (MatrixLinearNs1342.val_lt_lem_128 ρ K K') := by
  obtain ⟨i, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, u⟩ := o.inv
  have i' := mul_eq_one_comm.1 i
  have j : K'ᴴ * Kᴴ = 1 := by rw [← conjTranspose_mul, i, conjTranspose_one]
  refine ⟨R.mem, fun x y => ?_, fun k => ?_, fun x => ?_, fun x a => R.inj x fun σ => ?_, fun x => ?_, fun X a => ?_, fun σ x => ?_⟩
  · rw [core_arithmetic_eq_lem_9248, core_arithmetic_eq_lem_9248, core_arithmetic_eq_lem_9248, R.lie]
    linear_combination (norm := noncomm_ring) K' * ρ y * i * ρ x * K - K' * ρ x * i * ρ y * K
  · rw [core_arithmetic_eq_lem_9248]; exact matrix_eq_lem_1686 (matrix_eq_lem_1686 linear_recurrence_eq_lem_500 (R.artinGaloisDef_934 k)) linear_recurrence_eq_lem_486
  · rw [core_arithmetic_eq_lem_9248, core_arithmetic_eq_lem_9248, conjTranspose_mul, conjTranspose_mul]
    have := R.mvpolyPolySumDef_28 x
    generalize diagonal h = H at *
    linear_combination (norm := noncomm_ring) Kᴴ * this * K - Kᴴ * (ρ x)ᴴ * K'ᴴ * u + Kᴴ * (ρ x)ᴴ * j * H * K -
      u * K' * ρ (star x) * K + Kᴴ * H * i * ρ (star x) * K
  · have := a σ
    rw [core_arithmetic_eq_lem_9248] at this
    linear_combination (norm := noncomm_ring) K * this * K' - i * ρ (σ ∘ x) * K * K' - ρ (σ ∘ x) * i
  · rw [core_arithmetic_eq_lem_9248]; exact (o.matrix_linear_prop_lem_2132 _ (R.ran x)).2
  · obtain ⟨x, b, c⟩ := R.lift _ (o.matrix_linear_prop_lem_2132 X a).1
    exact ⟨x, by rw [core_arithmetic_eq_lem_9248, b]; linear_combination (norm := noncomm_ring) i' * X * K' * K + X * i',
      fun σ => (c σ).imp_right fun z => by rw [core_arithmetic_eq_lem_9248, z, mul_zero, zero_mul]⟩
  · rw [core_arithmetic_eq_lem_9248, core_arithmetic_eq_lem_9248, R.matrix_linear_eq_lem_5466, mul_smul_comm, smul_mul_assoc]
    have c := o.polynomialRingsDef_124 σ
    generalize matrix_linear_le_lem_12 (ν σ) = G at *
    congr 1
    linear_combination (norm := noncomm_ring) -(K' * ρ x * c) + K' * c * K' * ρ x * K - i' * G * K' * ρ x * K + K' * G * i * ρ x * K
theorem matrix_iff_lem_160 : MatrixLinearNs1342.MatrixLinearNs2128 (ν σ) (ρ (S σ.symm x)) ↔ ρ (S σ.symm (-B D.L (mvpoly_poly_eq_lem_10 J) (B D.L (mvpoly_poly_eq_lem_10 J) x))) = ρ (S σ.symm x) := by
  rw [map_neg, map_neg, artin_galois_eq_lem_9528 R, artin_galois_eq_lem_9528 R, ← Matrix.ext_iff]
  have c : σ.symm I * σ.symm I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]
  generalize ρ (S σ.symm x) = X, σ.symm I = z at *
  refine forall₂_congr fun p q => ?_
  simp only [matrix_linear_le_lem_12, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, smul_eq_mul]
  refine ⟨fun a => (eq_or_ne (X p q) 0).elim (fun e => by simp [e]) fun e => ?_, fun a e => Int.cast_injective (α := ℂ)
    (mul_left_cancel₀ e ?_)⟩
  · have : ((ν σ q : ℂ) - ν σ p) ^ 2 = 1 := by exact_mod_cast a e
    linear_combination X p q * this - ((ν σ q : ℂ) - ν σ p) ^ 2 * X p q * c
  · push_cast; linear_combination a + ((ν σ q : ℂ) - ν σ p) ^ 2 * X p q * c
theorem submodule_exists_lem_62 {v : IsPolynomialRingsEqPred490 D.n ℝ} (a : PureShimura.L.MatrixLinearNs2128 D.L J v) (σ : LinearRecurrenceNs94) : MatrixLinearNs1342.MatrixLinearNs2128 (ν σ) (ρ (S σ.symm (mvpoly_poly_eq_lem_10 v))) :=
  (matrix_iff_lem_160 R).2 (by rw [← inj_eq_lem_266, ← inj_eq_lem_266, matrix_linear_iff_lem_1210.1 a, matrix_linear_eq_zero_lem_1172, neg_neg])
variable (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170)
include a2
open Classical in
theorem submodule_exists_lem_96 (σ : LinearRecurrenceNs94) : ∃ P ∈ Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D), ∀ τ v,
    ρ (S τ (mvpoly_poly_eq_lem_10 (P *ᵥ v))) = if CoreArithmeticNs226 E (σ.trans τ) (.refl ℂ) then ρ (S τ (mvpoly_poly_eq_lem_10 v)) else 0 := by
  have cm := R.mem.2.1
  obtain ⟨θ, h_le_hyp_7984, -, h_step_hyp_47404, h_step_hyp_20378, T, T1, -⟩ := norm_lt_of_prime_lem cm
  obtain ⟨ω, abs_eq_zero_lem_310, core_arithmetic_eq_lem_11754⟩ := artin_galois_le_lem_990 R a2 h_le_hyp_7984 h_step_hyp_47404
  have ind : ∀ s : Finset LinearRecurrenceNs94, ∃ P ∈ Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D), ∀ τ v,
      ρ (S τ (mvpoly_poly_eq_lem_10 (P *ᵥ v))) = (∏ z ∈ s, (θ - τ (z θ)) / (τ (σ θ) - τ (z θ))) • ρ (S τ (mvpoly_poly_eq_lem_10 v)) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, Submodule.subset_span ⟨1, fun z => Commute.one_left _, matrix_eq_lem_870⟩, by simp⟩
    | insert z s d ih =>
      obtain ⟨P, p1, p2⟩ := ih
      refine ⟨((σ θ).re - (z θ).re)⁻¹ • (artin_galois_iff_lem_86 ω * P + -(z θ).re • P), Submodule.smul_mem _ _ (add_mem ((Submodule.span_le
        (p := .comap (LinearMap.mulLeft ℝ (artin_galois_iff_lem_86 ω)) (Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D)))).2 ?_ p1) (Submodule.smul_mem _ _ p1)), fun τ v => ?_⟩
      · rintro _ ⟨a, b, rfl⟩
        exact Submodule.subset_span ⟨ω * a, fun z => Commute.mul_left (abs_eq_zero_lem_310 z) (b z), matrix_eq_lem_2850 ω a⟩
      · rw [smul_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, submodule_iff_lem_148, core_arithmetic_eq_lem_14982, submodule_iff_lem_148, show mvpoly_poly_eq_lem_10 (artin_galois_iff_lem_86 ω *ᵥ _) = _ from artin_galois_eq_lem_4794 ω _]
        push_cast
        rw [polynomial_rings_eq_lem_4386 cm σ h_le_hyp_7984 h_step_hyp_47404, polynomial_rings_eq_lem_4386 cm z h_le_hyp_7984 h_step_hyp_47404, artin_galois_eq_lem_8172, map_add, artin_galois_eq_lem_8172, matrix_eq_lem_752, map_smul, map_add, map_smul, core_arithmetic_eq_lem_11754, p2,
          Finset.prod_insert d, map_inv₀, map_sub, map_neg, div_eq_mul_inv (θ - τ (z θ))]
        module
  obtain ⟨P, p1, p2⟩ := ind (T.filter fun z => z θ ≠ σ θ)
  refine ⟨P, p1, fun τ v => (p2 τ v).trans ?_⟩
  split_ifs with a
  · have e : τ (σ θ) = θ := a θ h_le_hyp_7984 h_step_hyp_47404
    rw [Finset.prod_eq_one fun z b => by
      rw [e]; exact div_self (sub_ne_zero.2 (e.symm.trans_ne (τ.injective.ne (Finset.mem_filter.1 b).2.symm))), one_smul]
  · obtain ⟨z, b, c⟩ := T1 τ.symm
    rw [Finset.prod_eq_zero (Finset.mem_filter.2 ⟨b, fun e => a (h_step_hyp_20378 _ _ (τ.eq_symm_apply.1 (e.symm.trans c)))⟩) (by simp [c]), zero_smul]
variable (l : ConvexMeasureSitesNs E h ν 𝔪 h_submodule_hyp_14 U)
include l
theorem submodule_eq_zero_lem_14 (e : ∀ x, ρ (polynomial_rings_eq_of_matrix_lem_166 t *ᵥ x) = absMeasurableDef U * ρ x * absMeasurableDef U) : ∃ P ∈ Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D), P ≠ 0 ∧ P * P = P ∧
    ∀ W : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D.pp J, coreArithmeticDef_224 t v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥ := by
  have matrix_eq_zero_lem_168 := matrix_linear_mem_lem_2604 R.mem.1
  obtain ⟨σ, hσ⟩ := l.nd
  obtain ⟨P, p1, p2⟩ := submodule_exists_lem_96 R a2 σ
  refine ⟨P, p1, fun z => (artin_galois_exists_lem_342 R).elim fun v a => a ?_, ext_iff_mulVec.2 fun v => inj_ne_zero_lem_10 (matrix_linear_eq_lem_10464 R fun τ => ?_), fun W w => ?_⟩
  · have := p2 σ.symm (matrix_linear_prop_of_prime_lem_26 v)
    rw [if_pos (show CoreArithmeticNs226 E (σ.trans σ.symm) (.refl ℂ) from fun u _ _ => σ.symm_apply_apply u), z, zero_mulVec, show mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 v) = coeff_deg_sum_mem_lem v from rfl, matrix_linear_eq_lem_1762,
      show mvpoly_poly_eq_lem_10 0 = (0 : IsPolynomialRingsEqPred490 D.n ℂ) from rfl, map_zero, map_zero] at this
    exact this.symm
  · rw [← mulVec_mulVec, p2, p2]
    split_ifs <;> rfl
  obtain ⟨V, v1, v2⟩ : ∃ V : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ), (∀ x ∈ W, mvpoly_poly_eq_lem_10 x ∈ V) ∧
      ∀ N : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ), (∀ x ∈ W, mvpoly_poly_eq_lem_10 x ∈ N) → ∀ x ∈ V, x ∈ N := ⟨.span ℂ (mvpoly_poly_eq_lem_10 '' W), fun x a =>
    Submodule.subset_span ⟨x, a, rfl⟩, fun N a _ b => Submodule.span_le.2 (Set.image_subset_iff.2 a) b⟩
  have mvpoly_poly_le_of_submodule_lem : ∀ x ∈ V, S σ.symm x ∈ SchemesCurvesNs922 E ρ := fun x a => Submodule.mem_comap.1 (v2 _ (fun x a => Submodule.mem_comap.2
    (submodule_iff_lem_56.2 fun τ => (em _).imp_right fun p => by
      rw [artin_galois_eq_lem_6302, ← (w x a).1, p2, if_neg fun q => p fun u b c => (congrArg τ (σ.symm_apply_apply u)).symm.trans (q u b c)])) x a)
  have st := hσ ((V.comap (S σ)).map ρ) (by rintro _ ⟨x, -, rfl⟩; exact R.ran x) fun X a b => by
    obtain ⟨u, u1, rfl⟩ := artin_galois_exists_lem_1020 R (l.matrix_linear_le_lem_2338.2.1 a)
    obtain ⟨u, rfl⟩ : ∃ u', u = S σ.symm u' := ⟨_, (artin_galois_eq_lem_2466 σ u).symm⟩
    have inj : ∀ y, S σ.symm y ∈ SchemesCurvesNs922 E ρ → ρ (S σ.symm y) = ρ (S σ.symm u) → y = u := fun y c d => by
      rw [← artin_galois_eq_lem_2548 σ y, artin_galois_mem_lem_124 R c u1 d, artin_galois_eq_lem_2548]
    obtain ⟨c, d, f, g⟩ := matrix_iff_lem_172 u
    have g1 := g (-(ad D.L ℝ J * ad D.L ℝ J)) (by
      rw [Matrix.map_neg _ ofReal_neg, show (ad D.L ℝ J * ad D.L ℝ J).map ofReal = _ from Matrix.map_mul (f := ofRealHom), neg_mulVec, ← mulVec_mulVec]
      erw [← matrix_eq_lem_400]
      exact inj _ (by rw [map_neg, ← artin_galois_eq_lem_5694, ← artin_galois_eq_lem_5694, matrix_eq_lem_1498, matrix_eq_lem_1498]; exact neg_mem (artin_galois_exists_lem_616 R _ (artin_galois_exists_lem_616 R _ u1))) ((matrix_iff_lem_160 R).1 b))
    have g2 := g (artin_galois_iff_lem_86 t) (inj (polynomial_rings_eq_of_matrix_lem_166 t *ᵥ u) (submodule_iff_lem_56.2 fun τ => (submodule_iff_lem_56.1 u1 τ).imp_right fun z => by
      rw [matrix_eq_lem_752, matrix_eq_lem_752, e, z, mul_zero, zero_mul]) (by rw [matrix_eq_lem_752, e, artin_galois_iff_lem_782.2 (l.matrix_linear_le_lem_2338.2.2 _ a), mul_assoc, l.convexMeasureDef_652.inv.1, mul_one]))
    simp only [neg_mulVec, ← mulVec_mulVec, neg_eq_iff_eq_neg, ← matrix_linear_iff_lem_1210, ← matrix_linear_iff_lem_1196 matrix_eq_zero_lem_168] at g1
    have k : ∀ v ∈ D.pp J, coreArithmeticDef_224 t v = v → ∀ x ∈ V, B D.L (mvpoly_poly_eq_lem_10 v) x ∈ V := fun v i j x m => Submodule.mem_comap.1 (v2 _
      (fun x m => Submodule.mem_comap.2 (by rw [← inj_eq_lem_266]; exact v1 _ ((w x m).2.2 v i j))) x m)
    rintro _ ⟨z, m, rfl⟩
    refine ⟨_, Submodule.mem_comap.2 ?_, artin_galois_eq_lem_9612 R _ z⟩
    rw [matrix_eq_lem_1498, artin_galois_eq_lem_2548, f, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    exact add_mem (k c g1.1 g2.1 _ m) (V.smul_mem _ (k d g1.2 g2.2 _ m))
  refine eq_bot_iff.2 fun x a => inj_ne_zero_lem_10 (polynomial_rings_dvd_of_mvpoly_poly_lem matrix_eq_zero_lem_168 (fun y b => Submodule.mem_comap.1 (v2 _ (fun x a => Submodule.mem_comap.2 (by
    rw [artin_galois_eq_lem_4612]; exact v1 x a)) y b)) (fun y b => ?_) _ (v1 x a) fun y b => (toBilin'_apply' _ _ _).symm.trans
      (LinearMap.mem_ker.1 (v2 _ (fun y b => LinearMap.mem_ker.2 ?_) y b)))
  · obtain ⟨z, c, d⟩ := Submodule.smul_mem _ (σ.symm I) (neg_mem (st _ ⟨S σ.symm y, Submodule.mem_comap.2 (by rwa [artin_galois_eq_lem_2548]), rfl⟩))
    have f := mvpoly_poly_le_of_submodule_lem _ c
    rw [artin_galois_eq_lem_2466] at f
    rw [neg_sub, ← artin_galois_eq_lem_9528 R] at d
    rw [← artin_galois_eq_lem_2548 σ (B D.L _ y), ← artin_galois_mem_lem_124 R f (by rw [matrix_eq_lem_1498]; exact artin_galois_exists_lem_616 R _ (mvpoly_poly_le_of_submodule_lem y b)) d]
    exact c
  · have c := (w _ (add_mem a b)).2.1
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, (w x a).2.1, (w y b).2.1, matrix_linear_eq_lem_2948 y] at c
    rw [toBilin'_apply', ← matrix_inj_exists_lem_10, show x ⬝ᵥ _ = 0 by linarith, ofReal_zero]
theorem finrank_submodule_matrix_eq_lem : ∃ t, (∀ x, ρ (polynomial_rings_eq_of_matrix_lem_166 t *ᵥ x) = absMeasurableDef U * ρ x * absMeasurableDef U) ∧ D.MatrixLinearNs62 D t ∧ t * t = 1 ∧ (∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * t = t * ω) ∧
    coreArithmeticDef_224 t J = J := by
  have R' := artin_galois_eq_lem_8316 R l.convexMeasureDef_652
  obtain ⟨t, e⟩ := artin_galois_eq_lem_7892 R a2 (LinearMap.mulLeft ℂ (absMeasurableDef U) ∘ₗ LinearMap.mulRight ℂ (absMeasurableDef U)) fun v =>
    ⟨R'.ran (coeff_deg_sum_mem_lem v), artin_galois_mem_lem_544 R' (artin_galois_eq_lem_6570 v), by have := artin_galois_eq_zero_lem_764 R' (coeff_deg_sum_mem_lem v); rwa [matrix_linear_eq_lem_1762] at this⟩
  replace e : ∀ x, ρ (polynomial_rings_eq_of_matrix_lem_166 t *ᵥ x) = MatrixLinearNs1342.val_lt_lem_128 ρ (absMeasurableDef U) (absMeasurableDef U) x := e
  have e' := fun x => (e x).trans (core_arithmetic_eq_lem_9248 x)
  have hb : ∀ x y, polynomial_rings_eq_of_matrix_lem_166 t *ᵥ B D.L x y = B D.L (polynomial_rings_eq_of_matrix_lem_166 t *ᵥ x) (polynomial_rings_eq_of_matrix_lem_166 t *ᵥ y) := fun x y => matrix_linear_eq_lem_10464 R fun σ => by
    simp only [matrix_eq_lem_752, matrix_eq_lem_1498, e, artin_galois_eq_lem_9612 R, artin_galois_eq_lem_9612 R']
  have tt : ∀ x, polynomial_rings_eq_of_matrix_lem_166 t *ᵥ polynomial_rings_eq_of_matrix_lem_166 t *ᵥ x = x := fun x => matrix_linear_eq_lem_10464 R fun σ => by
    rw [matrix_eq_lem_752, matrix_eq_lem_752, e', e']
    linear_combination (norm := noncomm_ring) l.convexMeasureDef_652.inv.1 * ρ (S σ x) * absMeasurableDef U * absMeasurableDef U + ρ (S σ x) * l.convexMeasureDef_652.inv.1
  have hj : ∀ x, polynomial_rings_eq_of_matrix_lem_166 t *ᵥ B D.L (mvpoly_poly_eq_lem_10 J) x = B D.L (mvpoly_poly_eq_lem_10 J) (polynomial_rings_eq_of_matrix_lem_166 t *ᵥ x) := fun x => matrix_linear_eq_lem_10464 R fun σ => by
    rw [← σ.symm_symm, matrix_eq_lem_752, e, artin_galois_eq_lem_9528 R', artin_galois_eq_lem_9528 R, matrix_eq_lem_752, e]
  have t1 : t * t = 1 := ext_iff_mulVec.2 fun v => convex_measure_eq_lem_6694 (by rw [← mulVec_mulVec, artin_galois_eq_lem_5340, artin_galois_eq_lem_5340, tt, one_mulVec])
  have norm_abs_exists_lem_4 : coreArithmeticDef_224 t J = J := inj_ne_zero_lem_10 (sub_eq_zero.1 (artin_galois_exists_lem_988 (matrix_linear_mem_lem_2604 R.mem.1) fun y => by
    rw [← tt y, map_sub, LinearMap.sub_apply, artin_galois_eq_lem_4794, ← hb, hj, sub_self]))
  have hq : Top.U.MatrixLinearNs2806 D.L D.L t := fun x => ext_iff_mulVec.2 fun v => convex_measure_eq_lem_6694 (by simp only [← mulVec_mulVec, matrix_eq_lem_2240, artin_galois_eq_lem_5340 t, hb])
  refine ⟨t, e', ⟨(rank_of_isUnit t (IsUnit.of_mul_eq_one _ t1)).trans (Fintype.card_fin _), rfl, hq, fun y a => ?_⟩, t1,
    fun ω a => ?_, norm_abs_exists_lem_4⟩
  · have := Top.U.artin_galois_mem_of_cont_lem (L := D.L) (L' := D.L) (α := submoduleMatrixMatrixDef_2 t) (fun y => MatrixLinearNs2814.matrix_linear_nonempty_lem_12 (hq.matrix_det_eq_lem_2 ℝ) ((matrix_eq_lem_2850 t t).symm.trans
      ((congrArg submoduleMatrixMatrixDef_2 t1).trans matrix_eq_lem_870))) ((matrix_linear_iff_lem_1008 R.mem.1).ge a)
    rwa [show submoduleMatrixMatrixDef_2 t *ᵥ J = J from norm_abs_exists_lem_4, matrix_linear_iff_lem_1008 R.mem.1] at this
  · obtain ⟨f, -, -, b⟩ := artin_galois_exists_lem_854 R a
    exact ext_iff_mulVec.2 fun v => convex_measure_eq_lem_6694 (matrix_linear_eq_lem_10464 R fun σ => by
      simp only [← mulVec_mulVec, artin_galois_eq_lem_5340, matrix_eq_lem_752, e', b, mul_smul_comm, smul_mul_assoc])
omit R l
theorem core_arithmetic_prop_lem_2 : PolynomialRingsNs1500 := fun D J E ι _ _ h ν 𝔪 ρ R => ⟨fun _ _ => artin_galois_eq_lem_8316 R, fun h_submodule_hyp_14 U K K' l o tr s1 s2 witt_subspace_eq_lem_2272 => by
  have R' := artin_galois_eq_lem_8316 R o
  obtain ⟨t, a1, a2'⟩ := finrank_submodule_matrix_eq_lem R a2 (l 0)
  obtain ⟨t', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := finrank_submodule_matrix_eq_lem R' a2 (l 1)
  have a : MatrixLinearNs2008 ρ (absMeasurableDef (U 0)) t := fun x => by rw [a1, mul_assoc, (l 0).convexMeasureDef_652.inv.1, mul_one]
  have b : MatrixLinearNs2008 (MatrixLinearNs1342.val_lt_lem_128 ρ K K') (absMeasurableDef (U 1)) t' := fun x => by rw [mvpoly_poly_eq_lem_1986, mul_assoc, (l 1).convexMeasureDef_652.inv.1, mul_one]
  refine ⟨![t, t'], ⟨⟨s1, s2, witt_subspace_eq_lem_2272, R.mem.1⟩, Fin.forall_fin_two.2 ⟨a2', polynomial_rings_eq_lem_4406⟩, fun v c d => inj_ne_zero_lem_10 (R.inj _ fun σ => ?_),
    Fin.forall_fin_two.2 ⟨submodule_eq_zero_lem_14 R a2 (l 0) a1, submodule_eq_zero_lem_14 R' a2 (l 1) mvpoly_poly_eq_lem_1986⟩⟩, a, b⟩
  refine tr σ.symm (ρ (S σ (mvpoly_poly_eq_lem_10 v))) (R.ran _) (submodule_exists_lem_62 R ((matrix_linear_iff_lem_1196 (matrix_linear_mem_lem_2604 R.mem.1)).1 c) σ.symm) ?_ ?_
  · rw [← a, ← matrix_eq_lem_752, ← artin_galois_eq_lem_4794, show coreArithmeticDef_224 t v = -v from d 0, matrix_linear_eq_zero_lem_1172, map_neg, map_neg, neg_mul]
  · rw [← core_arithmetic_eq_lem_9248, ← b, ← matrix_eq_lem_752, ← artin_galois_eq_lem_4794, show coreArithmeticDef_224 t' v = -v from d 1, matrix_linear_eq_zero_lem_1172, map_neg, map_neg, neg_mul]⟩

end PureShimura.LT.A
