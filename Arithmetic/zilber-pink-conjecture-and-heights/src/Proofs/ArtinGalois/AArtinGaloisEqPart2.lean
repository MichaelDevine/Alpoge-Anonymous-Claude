import Proofs.MatrixLinear.MatrixLinearNs1342CoreArithmeticNs2402
import Proofs.ArtinGalois.AArtinGaloisExistsPart2
import Proofs.ArtinGalois.APolynomialRingsEq
import Proofs.ArtinGalois.CoreArithmeticNs3844MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A
open Matrix PureShimura.L PureShimura.Lie Complex
open PureShimura.MatrixLinearNs1342 (ArtinGaloisNs912 CombinatoricsGraphNs978 IsMatrixMemPred10 matrix_linear_le_lem_12 idealSumDef absMeasurableDef AbelianHeightsNs16 CoreArithmeticNs782 CoreArithmeticNs3798 IsFinrankNcardValLePred)
open PureShimura.W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54)
open PureShimura.CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
variable {D : PolynomialRingsNs280} {J : IsPolynomialRingsEqPred490 D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : LinearRecurrenceNs94 → ι → ℤ}
  {𝔪 : Submodule ℂ (CombinatoricsGraphNs978 ι)} {ρ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CombinatoricsGraphNs978 ι} {σ τ : LinearRecurrenceNs94} {x y : IsPolynomialRingsEqPred490 D.n ℂ} {X Y : CombinatoricsGraphNs978 ι}

section
variable {n m : ℕ} (t : Matrix (Fin m) (Fin n) ℚ)
theorem artin_galois_eq_lem_5340 (v : IsPolynomialRingsEqPred490 n ℚ) : coeff_deg_sum_mem_lem (t *ᵥ v) = polynomial_rings_eq_of_matrix_lem_166 t *ᵥ coeff_deg_sum_mem_lem v := funext fun i => by simp [coeff_deg_sum_mem_lem, polynomial_rings_eq_of_matrix_lem_166, mulVec, dotProduct]
theorem artin_galois_eq_lem_4794 (v : IsPolynomialRingsEqPred490 n ℝ) : mvpoly_poly_eq_lem_10 (coreArithmeticDef_224 t v) = polynomial_rings_eq_of_matrix_lem_166 t *ᵥ mvpoly_poly_eq_lem_10 v := funext fun i => by simp [mvpoly_poly_eq_lem_10, coreArithmeticDef_224, polynomial_rings_eq_of_matrix_lem_166, mulVec, dotProduct]
theorem matrix_eq_lem_752 (σ : LinearRecurrenceNs94) (v : IsPolynomialRingsEqPred490 n ℂ) : S σ (polynomial_rings_eq_of_matrix_lem_166 t *ᵥ v) = polynomial_rings_eq_of_matrix_lem_166 t *ᵥ S σ v :=
  (artin_galois_eq_of_matrix_lem_80 σ v _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_ratCast σ _))
theorem artin_galois_eq_lem_6570 (v : IsPolynomialRingsEqPred490 n ℚ) : ArtinGaloisNs846 E (coeff_deg_sum_mem_lem v) := fun _ => SubfieldClass.ratCast_mem E _
theorem artin_galois_eq_lem_3386 {V : Type} [AddCommGroup V] [Module ℂ V] {f g : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] V} (a : ∀ v, f (coeff_deg_sum_mem_lem v) = g (coeff_deg_sum_mem_lem v)) (v : IsPolynomialRingsEqPred490 n ℂ) :
    f v = g v := LinearMap.congr_fun ((Pi.basisFun ℂ _).ext fun j => by rw [Pi.basisFun_apply, ← matrix_mem_lem_142, a]) v
theorem artin_galois_eq_lem_150 {ω : CoreArithmeticNs1920 D.n ℚ} (a : ω ∈ IsMvpolyPolyExistsPred54 D) (x y : IsPolynomialRingsEqPred490 D.n ℂ) : polynomial_rings_eq_of_matrix_lem_166 ω *ᵥ B D.L x y = B D.L x (polynomial_rings_eq_of_matrix_lem_166 ω *ᵥ y) :=
  artin_galois_eq_lem_3386 (f := (polynomial_rings_eq_of_matrix_lem_166 ω).mulVecLin ∘ₗ (B D.L).flip y) (g := (B D.L).flip (polynomial_rings_eq_of_matrix_lem_166 ω *ᵥ y)) (fun u =>
    artin_galois_eq_lem_3386 (f := (polynomial_rings_eq_of_matrix_lem_166 ω).mulVecLin ∘ₗ B D.L (coeff_deg_sum_mem_lem u)) (g := B D.L (coeff_deg_sum_mem_lem u) ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 ω).mulVecLin) (fun v => by
      simp only [LinearMap.comp_apply, mulVecLin_apply, ← artin_galois_eq_lem_5340, ← matrix_eq_lem_2240, mulVec_mulVec, a u]) y) x
theorem matrix_linear_eq_of_sum_lem_48 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (cm : CombinatoricsGraphNs366 E) {c : ℂ} (a : ∀ σ : LinearRecurrenceNs94, (∀ y ∈ E, σ y = y) → σ c = c) : c ∈ E :=
  have := cm.1
  MatrixLinearNs2372.CoreArithmeticNs3844.finrank_abs_zmod_ne_zero_lem a2 (K := E.toSubfield) (Module.finBasis ℚ E).equivFun.injective.countable a
end
theorem matrix_linear_eq_zero_lem_170 (s : CoreArithmeticNs3798 𝔪) (a : X ∈ 𝔪) (c : CoreArithmeticNs782 𝔪 X) : X = 0 := by
  refine Submodule.span_singleton_eq_bot.1 ((s.min (ℂ ∙ X) ((Submodule.span_singleton_le_iff_mem _ _).2 a) fun Y b Z d => ?_).resolve_right
    fun e => s.ne.elim fun Y b => b.2 fun Z d => ?_)
  · obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 d
    rw [mul_smul_comm, smul_mul_assoc, c Y b, sub_self]; exact zero_mem _
  · obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 (e.ge b.1)
    rw [mul_smul_comm, smul_mul_assoc, c Z d]
variable (E ρ) in
def SchemesCurvesNs922 : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ) := ⨅ (σ : LinearRecurrenceNs94) (_ : ¬ CoreArithmeticNs226 E σ (.refl ℂ)), (LinearMap.ker ρ).comap (S σ)
theorem submodule_iff_lem_56 : x ∈ SchemesCurvesNs922 E ρ ↔ ∀ σ, CoreArithmeticNs226 E σ (.refl ℂ) ∨ ρ (S σ x) = 0 := by
  simp only [SchemesCurvesNs922, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, or_iff_not_imp_left]
theorem artin_galois_mem_lem_512 (p : CoreArithmeticNs226 E τ (.refl ℂ)) (a : x ∈ SchemesCurvesNs922 E ρ) : S τ x ∈ SchemesCurvesNs922 E ρ := submodule_iff_lem_56.2 fun σ =>
  (submodule_iff_lem_56.1 a (τ.trans σ)).imp_left fun q u v w => (congrArg σ (p u v w)).symm.trans (q u v w)
theorem artin_galois_eq_lem_6412 : CoreArithmeticNs226 E val_lt_lem_128 (.refl ℂ) := fun _ _ => id

variable (R : ArtinGaloisNs912 D J E h ν 𝔪 ρ)
include R
theorem artin_galois_eq_lem_9612 (x y : IsPolynomialRingsEqPred490 D.n ℂ) : ρ (B D.L x y) = ρ x * ρ y - ρ y * ρ x := R.lie x y
theorem matrix_linear_eq_lem_10464 (a : ∀ σ, ρ (S σ x) = ρ (S σ y)) : x = y :=
  sub_eq_zero.1 (R.inj _ fun σ => show ρ (S σ (x - y)) = 0 by rw [map_sub, map_sub, a, sub_self])
theorem artin_galois_eq_zero_lem_764 (x : IsPolynomialRingsEqPred490 D.n ℂ) : (ρ x)ᴴ * diagonal h + diagonal h * ρ (S val_lt_lem_128 x) = 0 := R.mvpolyPolySumDef_28 x
theorem matrix_eq_zero_lem_10 (a : diagonal h * X = diagonal h * Y) : X = Y := Matrix.ext fun p q =>
  mul_left_cancel₀ (R.mem.2.2.2 p).2.2 (by rw [← diagonal_mul, a, diagonal_mul])
theorem artin_galois_eq_lem_2186 (a : (ρ x)ᴴ * diagonal h + diagonal h * Y = 0) : ρ (S val_lt_lem_128 x) = Y :=
  matrix_eq_zero_lem_10 R (add_left_cancel ((artin_galois_eq_zero_lem_764 R x).trans a.symm))
theorem artin_galois_eq_lem_9528 (σ : LinearRecurrenceNs94) (x : IsPolynomialRingsEqPred490 D.n ℂ) : ρ (S σ.symm (B D.L (mvpoly_poly_eq_lem_10 J) x)) =
    σ.symm I • (ρ (S σ.symm x) * matrix_linear_le_lem_12 (ν σ) - matrix_linear_le_lem_12 (ν σ) * ρ (S σ.symm x)) := by rw [matrix_eq_lem_1498]; exact R.matrix_linear_eq_lem_5466 σ _
omit R in
theorem matrix_sum_eq_lem_198 (x : IsPolynomialRingsEqPred490 D.n ℂ) (p q : ι) : ρ x p q = ∑ k, x k * ρ (Pi.single k 1) p q := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
theorem artin_galois_mem_lem_544 (a : ArtinGaloisNs846 E x) : IsMatrixMemPred10 E (ρ x) := fun p q => by
  rw [matrix_sum_eq_lem_198]; exact sum_mem fun k _ => mul_mem (a k) (R.artinGaloisDef_934 k p q)
theorem matrix_eq_zero_lem_154 (a : ∀ y ∈ E, σ y = y) (x : IsPolynomialRingsEqPred490 D.n ℂ) : ρ (S σ x) = (ρ x).map σ := Matrix.ext fun p q => by
  rw [map_apply, matrix_sum_eq_lem_198, matrix_sum_eq_lem_198 x, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, a _ (R.artinGaloisDef_934 k p q)]; rfl
theorem matrix_abs_eq_zero_lem (p : CoreArithmeticNs226 E σ (.refl ℂ)) (a : ρ x = 0) : ρ (S σ x) = 0 := by
  rcases p.symm.IsCoreArithmeticEqPred2 R.mem.2.1 with k | k
  · rw [matrix_eq_zero_lem_154 R k, a, Matrix.map_zero _ (map_zero σ)]
  · rw [← artin_galois_eq_lem_6038 (S σ x)]
    refine artin_galois_eq_lem_2186 R ?_
    rw [artin_galois_eq_lem_6302, matrix_eq_zero_lem_154 R (σ := σ.trans val_lt_lem_128) fun y b => (congrArg star (k y b)).trans (star_star y), a, Matrix.map_zero _ (map_zero _)]
    simp
theorem artin_galois_mem_lem_124 (a : x ∈ SchemesCurvesNs922 E ρ) (b : y ∈ SchemesCurvesNs922 E ρ) (e : ρ x = ρ y) : x = y := sub_eq_zero.1 (R.inj _ fun σ =>
  (submodule_iff_lem_56.1 (sub_mem a b) σ).elim (fun p => matrix_abs_eq_zero_lem R p (by rw [map_sub, e, sub_self])) id)
theorem artin_galois_exists_lem_616 (x : IsPolynomialRingsEqPred490 D.n ℂ) (a : y ∈ SchemesCurvesNs922 E ρ) : B D.L x y ∈ SchemesCurvesNs922 E ρ := submodule_iff_lem_56.2 fun σ => (submodule_iff_lem_56.1 a σ).imp_right fun z => by
  rw [matrix_eq_lem_1498, artin_galois_eq_lem_9612 R, z]; simp
theorem artin_galois_exists_lem_1020 (a : X ∈ 𝔪) : ∃ x ∈ SchemesCurvesNs922 E ρ, ρ x = X := (R.lift X a).imp fun _ b => ⟨submodule_iff_lem_56.2 b.2, b.1⟩
theorem artin_galois_exists_lem_342 : ∃ v, ρ (coeff_deg_sum_mem_lem v) ≠ 0 := not_forall.1 fun z => R.mem.2.2.1.ne.elim fun X a => a.2 fun Y _ => by
  obtain ⟨x, -, rfl⟩ := artin_galois_exists_lem_1020 R a.1
  rw [artin_galois_eq_lem_3386 (g := 0) z]; simp
theorem sum_mem_lem_302 : ∃ T : Finset LinearRecurrenceNs94, ∀ τ, ∃ σ ∈ T, CoreArithmeticNs226 E (σ.trans τ) (.refl ℂ) ∧ ∀ u : LinearRecurrenceNs94 → IsPolynomialRingsEqPred490 D.n ℂ, (∀ σ, u σ ∈ SchemesCurvesNs922 E ρ) →
    ρ (S τ (∑ σ ∈ T, S σ (u σ))) = ρ (S (σ.trans τ) (u σ)) := by
  obtain ⟨θ, h_le_hyp_7984, -, h_step_hyp_47404, h_step_hyp_20378, T, T1, MatrixLinearNs352⟩ := norm_lt_of_prime_lem R.mem.2.1
  refine ⟨T, fun τ => (T1 τ.symm).imp fun σ a => ⟨a.1, h_step_hyp_20378 _ _ (τ.eq_symm_apply.1 a.2), fun u b => ?_⟩⟩
  simp only [map_sum, artin_galois_eq_lem_6302]
  exact Finset.sum_eq_single_of_mem σ a.1 fun σ' c d => (submodule_iff_lem_56.1 (b σ') (σ'.trans τ)).resolve_left fun p =>
    d (MatrixLinearNs352 σ' c σ a.1 ((τ.eq_symm_apply.2 (p θ h_le_hyp_7984 h_step_hyp_47404)).trans a.2.symm))
theorem artin_galois_exists_lem_854 {ω : CoreArithmeticNs1920 D.n ℚ} (a : ω ∈ IsMvpolyPolyExistsPred54 D) : ∃ f ∈ E, star f = f ∧ ∀ x, ρ (polynomial_rings_eq_of_matrix_lem_166 ω *ᵥ x) = f • ρ x := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := artin_galois_exists_lem_342 R
  obtain ⟨f, y, core_arithmetic_le_lem_1694, y2⟩ : ∃ (f : ℂ) (y : _), ρ y ≠ 0 ∧ ρ (polynomial_rings_eq_of_matrix_lem_166 ω *ᵥ y - f • y) = 0 := by
    by_contra! c
    refine core_arithmetic_eq_lem_15176 (((Module.End.iSup_maxGenEigenspace_eq_top (polynomial_rings_eq_of_matrix_lem_166 ω).mulVecLin).ge.trans (iSup_le (a := LinearMap.ker ρ) fun f y b => ?_))
      (Submodule.mem_top (x := coeff_deg_sum_mem_lem v)))
    replace b := (Module.End.mem_maxGenEigenspace _ _ _).1 b
    obtain ⟨k, b⟩ := b
    induction k generalizing y with
    | zero => rw [show y = 0 from b]; exact zero_mem _
    | succ k ih => exact by_contra fun z => c f y z (ih (polynomial_rings_eq_of_matrix_lem_166 ω *ᵥ y - f • y) (by rw [pow_succ] at b; exact b))
  let g := ρ ∘ₗ ((polynomial_rings_eq_of_matrix_lem_166 ω).mulVecLin - f • .id)
  have hg : ∀ x, g x = ρ (polynomial_rings_eq_of_matrix_lem_166 ω *ᵥ x - f • x) := fun _ => rfl
  have matrix_linear_eq_of_cont_lem_18 : ∀ x y, g (B D.L x y) = ρ x * g y - g y * ρ x := fun x y => by rw [hg, hg, artin_galois_eq_lem_150 a, ← map_smul, ← map_sub, artin_galois_eq_lem_9612 R]
  have e := (R.mem.2.2.1.min ((LinearMap.ker g).map ρ) (by rintro _ ⟨x, -, rfl⟩; exact R.ran x) fun X b => by
    obtain ⟨x, -, rfl⟩ := artin_galois_exists_lem_1020 R b
    rintro _ ⟨y, c, rfl⟩
    exact ⟨_, (matrix_linear_eq_of_cont_lem_18 x y).trans (by rw [show g y = 0 from c]; simp), artin_galois_eq_lem_9612 R x y⟩).resolve_left fun z => core_arithmetic_le_lem_1694 (z.le ⟨y, y2, rfl⟩)
  have k : ∀ x, ρ (polynomial_rings_eq_of_matrix_lem_166 ω *ᵥ x) = f • ρ x := fun x => by
    rw [← sub_eq_zero, ← map_smul, ← map_sub, ← hg]
    refine matrix_linear_eq_zero_lem_170 R.mem.2.2.1 (R.ran _) fun Y b => ?_
    obtain ⟨y, c, rfl⟩ := e.ge b
    rw [eq_comm, ← sub_eq_zero, ← matrix_linear_eq_of_cont_lem_18, det_sum_eq_of_matrix_lem, map_neg, matrix_linear_eq_of_cont_lem_18, show g y = 0 from c]; simp
  obtain ⟨p, q, d⟩ : ∃ p q, ρ (coeff_deg_sum_mem_lem v) p q ≠ 0 := by_contra fun z => core_arithmetic_eq_lem_15176 (Matrix.ext fun p q => by_contra fun d => z ⟨p, q, d⟩)
  refine ⟨f, ?_, smul_left_injective ℂ core_arithmetic_eq_lem_15176 ?_, k⟩
  · rw [(eq_div_iff d).2 (congrFun (congrFun (k (coeff_deg_sum_mem_lem v)) p) q).symm, ← artin_galois_eq_lem_5340]
    exact div_mem (artin_galois_mem_lem_544 R (artin_galois_eq_lem_6570 _) p q) (artin_galois_mem_lem_544 R (artin_galois_eq_lem_6570 _) p q)
  · have := matrix_abs_eq_zero_lem R artin_galois_eq_lem_6412 (x := polynomial_rings_eq_of_matrix_lem_166 ω *ᵥ coeff_deg_sum_mem_lem v - f • coeff_deg_sum_mem_lem v) (by rw [map_sub, map_smul, k, sub_self])
    rw [map_sub, matrix_eq_lem_752, artin_galois_eq_lem_8172, matrix_linear_eq_lem_1762, map_sub, map_smul, k, sub_eq_zero] at this
    exact this.symm
variable (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170)
include a2
theorem matrix_exists_lem_120 (a : x ∈ SchemesCurvesNs922 E ρ) (b : IsMatrixMemPred10 E (ρ x)) : ArtinGaloisNs846 E x := fun k => matrix_linear_eq_of_sum_lem_48 a2 R.mem.2.1 fun σ c => congrFun
  (artin_galois_mem_lem_124 R (artin_galois_mem_lem_512 (fun u v _ => c u v) a) a ((matrix_eq_zero_lem_154 R c x).trans (Matrix.ext fun p q => c _ (b p q)))) k
theorem artin_galois_exists_lem_920 (a : X ∈ 𝔪) (b : IsMatrixMemPred10 E X) (c : Xᴴ * diagonal h + diagonal h * X = 0) : ∃ v, ρ (coeff_deg_sum_mem_lem v) = X := by
  obtain ⟨x, x1, rfl⟩ := artin_galois_exists_lem_1020 R a
  obtain ⟨T, hT⟩ := sum_mem_lem_302 R
  have k : ∀ τ, ρ (S τ (∑ σ ∈ T, S σ x)) = ρ x := fun τ => by
    obtain ⟨σ, -, p, e⟩ := hT τ
    rw [e _ fun _ => x1]
    rcases p.symm.IsCoreArithmeticEqPred2 R.mem.2.1 with k | k
    exacts [congrArg ρ ((matrix_exists_lem_120 R a2 x1 b).congr k), (congrArg ρ ((matrix_exists_lem_120 R a2 x1 b).conj k)).trans (artin_galois_eq_lem_2186 R c)]
  choose q hq using fun i => artin_galois_eq_lem_2448 a2 (c := (∑ σ ∈ T, S σ x) i) fun τ => congrFun
    (matrix_linear_eq_lem_10464 R (x := S τ _) fun σ => (k (τ.trans σ)).trans (k σ).symm) i
  exact ⟨q, (congrArg ρ (funext hq)).trans (k (.refl ℂ))⟩
theorem artin_galois_eq_lem_7892 (Φ : CombinatoricsGraphNs978 ι →ₗ[ℂ] CombinatoricsGraphNs978 ι) (a : ∀ v, Φ (ρ (coeff_deg_sum_mem_lem v)) ∈ 𝔪 ∧ IsMatrixMemPred10 E (Φ (ρ (coeff_deg_sum_mem_lem v))) ∧
    (Φ (ρ (coeff_deg_sum_mem_lem v)))ᴴ * diagonal h + diagonal h * Φ (ρ (coeff_deg_sum_mem_lem v)) = 0) : ∃ t : CoreArithmeticNs1920 D.n ℚ, ∀ x, ρ (polynomial_rings_eq_of_matrix_lem_166 t *ᵥ x) = Φ (ρ x) := by
  choose w hw using fun j => artin_galois_exists_lem_920 R a2 (a (Pi.single j 1)).1 (a _).2.1 (a _).2.2
  refine ⟨of fun i j => w j i, LinearMap.congr_fun (f := ρ ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 _).mulVecLin) (g := Φ ∘ₗ ρ) ((Pi.basisFun ℂ _).ext fun j => ?_)⟩
  rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply, mulVecLin_apply, mulVec_single_one, ← matrix_mem_lem_142, ← hw]; rfl
theorem artin_galois_le_lem_990 {f : ℂ} (a : f ∈ E) (b : star f = f) : ∃ ω ∈ IsMvpolyPolyExistsPred54 D, ∀ x, ρ (polynomial_rings_eq_of_matrix_lem_166 ω *ᵥ x) = f • ρ x := by
  obtain ⟨ω, e⟩ := artin_galois_eq_lem_7892 R a2 (f • .id) fun v => by
    rw [LinearMap.smul_apply, LinearMap.id_apply]
    refine ⟨𝔪.smul_mem _ (R.ran _), fun p q => mul_mem a (artin_galois_mem_lem_544 R (artin_galois_eq_lem_6570 v) p q), ?_⟩
    have := artin_galois_eq_zero_lem_764 R (coeff_deg_sum_mem_lem v)
    rw [matrix_linear_eq_lem_1762] at this
    rw [conjTranspose_smul, b, smul_mul_assoc, mul_smul_comm, ← smul_add, this, smul_zero]
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at e
  exact ⟨ω, fun z => ext_iff_mulVec.2 fun v => convex_measure_eq_lem_6694 (matrix_linear_eq_lem_10464 R fun σ => by
    simp only [← mulVec_mulVec, matrix_eq_lem_2240, artin_galois_eq_lem_5340 ω, matrix_eq_lem_752, matrix_eq_lem_1498, e, artin_galois_eq_lem_9612 R, smul_sub, mul_smul_comm, smul_mul_assoc]), e⟩
omit R
theorem cen : IsFinrankNcardValLePred := fun _ _ _ _ _ _ _ _ _ _ R => ⟨fun _ a b => ⟨let ⟨x, c, d⟩ := artin_galois_exists_lem_1020 R a; ⟨x, d, matrix_exists_lem_120 R a2 c (by rwa [d]),
  submodule_iff_lem_56.1 c⟩, artin_galois_exists_lem_920 R a2 a b⟩, fun _ => artin_galois_exists_lem_854 R, fun _ => artin_galois_le_lem_990 R a2⟩

end PureShimura.LT.A
