import Proofs.PolynomialRings.PMvpolyPolyExists

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.ArtinGaloisNs2080.P
open Matrix Complex MvPolynomial MatrixLinearNs642.B PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs806.Ab PureShimura.H PureShimura.N.MatrixLinearNs1030 MatrixLinearNs2372.CurveReduction
open PureShimura.MatrixLinearNs806 (deriv_dvd_lem SL IsMatrixLinearLtPred46 IsMatrixLinearExistsPred20)
open PureShimura.MatrixLinearNs806.ComplexAnalyticNs158 (matrix_linear_mem_of_coeff_lem)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs104 (core_arithmetic_eq_lem_17920 det_sum_mem_of_matrix_lem_6)
open MatrixLinearNs2372.F (AlgebraicNumbers linear_recurrence_le_lem)
open PureShimuraBounds.ArtinGaloisNs2270 (IsIdealAbsExistsPred up matrix_linear_mem_of_mvpoly_poly_lem_134 IsAbelianHeightsLePred24 core_arithmetic_le_lem_2860 core_arithmetic_le_lem_5182 core_arithmetic_eq_lem_17296)
open PureShimuraBounds.ArtinGaloisNs2080 (absDef_20 artinGaloisDef_260 matrix_det_eq_lem polynomial_rings_eq_lem_24 core_arithmetic_le_lem_4580 MatrixLinearNs98 coreArithmeticDef_72 polynomial_rings_exists_lem_12 core_arithmetic_eq_lem_4396 CoreArithmeticNs598 MvpolyPolyStruct378 CoreArithmeticNs1236 ArtinGaloisNs394)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {c : ComplexAnalyticNs30 D} {k : ℕ} {α : CoreArithmeticNs1920 D.n ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {ζ z : ℂ} {A : Type} [CommRing A] [Algebra ℂ A]
  {R : MatrixLinearNs1698 A c.N} {τ : CoreArithmeticNs3660 D →ₐ[ℂ] A} {e e' : A} {B : Matrix (Fin D.n) (Fin c.N) ℂ} {G : Matrix (Fin c.N) (Fin D.n) ℂ} {ν : ℂ}
  (X : WittSubspaceNs304 c y R τ e B G ν)
  (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (cn : IsDiffAbsExistsPred) (lv : PureShimura.F.CanonicalHeights) (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (abs_subset_lem : PureShimura.F.IsAbsMemPred16) (matrix_linear_eq_lem_12148 : PureShimura.F.CoreArithmeticNs2540)
  (wo : ComplexAnalyticNs6.IsMatrixDetDerivEqPred) (wz : IsMatrixLinearExistsPred20) (sum_eq_lem_1946 : IsMatrixLinearLtPred46) (sl : SL) (pc : MatrixLinearNs806.TensorLiouvilleNs122) (hk : MatrixLinearNs806.IsMatrixLinearExistsPred430) (w : AbelianHeightsNs16.ConvexMeasureNs1494 D 3 (C.θ 3) k) (g : IsNormExistsPred56 C c k ζ z) (h : D.CombinatoricsGraphNs366 y)
  {i₀ : Fin (C.r 3)} {I : Fin (c.N + 1) → Fin (C.r 3)} (h0 : mvpolyPolyDef_720 C i₀ y ≠ 0) (hI : deriv_dvd_lem c (polynomial_rings_eq_lem_48 C 3 ∘ I) y ≠ 0)
  (he : e' = (R.ev e ^ k * mvpolyPolyDef_720 C i₀ y)⁻¹ • e ^ k)
include X a2 hc ce cn lv core_arithmetic_le_lem_6338 abs_subset_lem matrix_linear_eq_lem_12148 wo wz sum_eq_lem_1946 sl pc hk w g h h0 hI he
variable {t : Fin (C.r 3) → CoreArithmeticNs3660 D} (ht : ∀ i, (t i).1 = mvpolyPolyDef_720 C i) (a : D.MatrixLinearNs62 D α) (b : matrix_linear_eq_lem_120 D α y = y) (ch : PureShimura.N.PolynomialRingsMapsNs) (h_step_hyp_5834 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8)
  (matrixLinearDef_510 : F.IsLinIndepCardExistsPred) (pd : PureShimuraBounds.ArtinGaloisNs2080.IsMvpolyPolyDetIffPred) {submoduleAbsDef_18 : ℕ} (J₀ : CoreArithmeticNs598 C c k submoduleAbsDef_18 ζ z y α)
include ht a b ch h_step_hyp_5834 matrixLinearDef_510 pd J₀
theorem mvpoly_poly_det_exists_lem : ∃ ψ, R.Sub ψ (G * coeff_deg_sum_mem_lem α * B) ∧ ∃ l, l = (G * coeff_deg_sum_mem_lem α * B).det ^ k ∧ (∀ i (f : CoreArithmeticNs3660 D), f.1 = cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C i) →
    e' * τ f = l • ψ (e' * τ (t i))) ∧ PureShimuraBounds.PolynomialRingsNs410 (PureShimuraBounds.A 9 submoduleAbsDef_18) l ∧ l ≠ 0 ∧ ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u u' : Fin (C.r 3) → ι)
    (P : MvPolynomial ι ℂ) (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (Fintype.card ι ≤ PureShimuraBounds.A 2 submoduleAbsDef_18 ∧ PureShimuraBounds.PolynomialRingsNs8 (PureShimuraBounds.A 70 submoduleAbsDef_18) P ∧
      ∀ t r, PureShimuraBounds.PolynomialRingsNs8 (PureShimuraBounds.A 70 submoduleAbsDef_18) (Q t r)) ∧
    (∀ t, PureShimuraBounds.PolynomialRingsNs410 (PureShimuraBounds.A 9 submoduleAbsDef_18) (R.ev (Γ t))) ∧ R.ev (aeval Γ P) = 1 ∧ (∀ i, Γ (u i) = e' * τ (t i) ∧ Γ (u' i) = l • ψ (e' * τ (t i))) ∧
    (∀ a t, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (I r)))) ∧
    ∃ J, (∀ r s, PureShimuraBounds.PolynomialRingsNs410 (PureShimuraBounds.A 72 submoduleAbsDef_18) (J r s)) ∧ (of fun r s => R.ev (aeval Γ (Q (u' (I r)) s))) = l • J ∧
      J * IsCoreArithmeticEqPred R ((fun i => e' * τ (t i)) ∘ I) = IsCoreArithmeticEqPred R ((fun i => e' * τ (t i)) ∘ I) * core_arithmetic_eq_lem_17920 1 0 (G * coeff_deg_sum_mem_lem α * B) := by
  obtain ⟨ψ, s1, s2⟩ := X.sub α a b
  obtain ⟨M, -, -, f₁, -⟩ := polynomial_rings_exists_lem_414 c lv wo sl w a
  obtain ⟨ι, _, Γ, u, P, Q, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := MvpolyPolyCardStruct8 X a2 hc ce cn lv core_arithmetic_le_lem_6338 abs_subset_lem matrix_linear_eq_lem_12148 wo wz sum_eq_lem_1946 sl pc hk w g h h0 hI he ht a b ch h_step_hyp_5834 matrixLinearDef_510 pd J₀
  generalize G * coeff_deg_sum_mem_lem α * B = T at s1 s2 ⊢
  have e1 : ∀ i (f : CoreArithmeticNs3660 D), f.1 = cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C i) → e' * τ f = T.det ^ k • ψ (e' * τ (t i)) := fun i f q => by
    rw [he, smul_mul_assoc, smul_mul_assoc, s2 k (t i) f (by rw [q, ht]), map_smul, smul_comm]
  have e2 := fun i => matrix_linear_le_lem_512 (.inl i) _ (ht i)
  have matrix_linear_eq_lem_9940 := fun i => matrix_linear_le_lem_512 (.inr i) ⟨_, (f₁ i).1⟩ rfl
  have matrix_linear_eq_lem_662 := fun i => (matrix_linear_eq_lem_9940 i).trans (e1 i _ rfl)
  have matrix_linear_eq_lem_8308 : R.ev e' * mvpolyPolyDef_720 C i₀ y = 1 := by
    rw [he, map_smul, map_pow, smul_eq_mul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ X.ne.1) h0)]
  have core_arithmetic_eq_lem_18972 : R.ev (Γ (u (.inr i₀))) = T.det ^ k := by rw [matrix_linear_eq_lem_662, map_smul, (s1 _).1, map_mul, (X.ev _).1, ht, matrix_linear_eq_lem_8308, smul_eq_mul, mul_one]
  have convexMeasureDef_642 : T.det ^ k ≠ 0 := by
    rw [← core_arithmetic_eq_lem_18972, matrix_linear_eq_lem_9940, map_mul, (X.ev _).1]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one matrix_linear_eq_lem_8308) (div_ne_zero (b.symm ▸ h0) (pow_ne_zero _ (matrixLinearDef_888 cn a h.1)))
  refine ⟨ψ, s1, _, rfl, e1, core_arithmetic_eq_lem_18972 ▸ p2 _, convexMeasureDef_642, ι, inferInstance, Γ, u ∘ .inl, u ∘ .inr, P, Q, p1, p2, core_arithmetic_ne_zero_lem_70, fun i => ⟨e2 i, matrix_linear_eq_lem_662 i⟩,
    fun a t => (core_arithmetic_iff_lem_736 t).2 a, _, fun r s => ?_, (smul_inv_smul₀ convexMeasureDef_642 _).symm, ?_⟩
  · exact polynomial_rings_eq_lem_24 J₀.sd.1.1 (artinGaloisDef_260 (PureShimuraBounds.PolynomialRingsNs274.poly_coeff_nat_deg_ne_zero_lem (core_arithmetic_eq_lem_18972 ▸ p2 _ : PureShimuraBounds.PolynomialRingsNs410 (PureShimuraBounds.A 9 submoduleAbsDef_18) _))) (by
      rw [of_apply, abelian_heights_eq_of_mvpoly_poly_lem_10]; exact polynomial_rings_exists_lem_12 J₀.sd.1.1 (up p1.1) (p1.2.2 _ _) fun t => artinGaloisDef_260 (p2 t))
  rw [smul_mul_assoc, inv_smul_eq_iff₀ convexMeasureDef_642, ← abs_lt_lem_176 s1]
  ext r j
  refine Fin.cases ?_ (fun j => ?_) j
  · have := congrArg R.ev (core_arithmetic_iff_lem_736 (u (.inr (I r)))).1
    simp only [map_mul R.ev (aeval _ _), core_arithmetic_ne_zero_lem_70, one_mul, map_sum, e2, matrix_linear_eq_lem_662, map_smul] at this
    exact this.symm
  · have := congrArg R.ev ((core_arithmetic_iff_lem_736 (u (.inr (I r)))).2 j)
    simp only [map_mul R.ev (aeval _ _), core_arithmetic_ne_zero_lem_70, one_mul, map_sum, e2, matrix_linear_eq_lem_662, Derivation.map_smul, map_smul] at this
    exact this.symm
variable {O : ValuationSubring ℂ} {γ : O.ValueGroup} (h_mem_hyp_2934 : 1 < γ)
  (hγ : ∀ v μ, v ≠ 0 → D.pm y *ᵥ v = v → coeff_deg_sum_mem_lem α *ᵥ v = μ • v → O.valuation μ = γ)
include h_mem_hyp_2934 hγ
theorem det_exists_lem_28 (matrixLinearDef_166 : PureShimuraBounds.ArtinGaloisNs2080.IsSumExistsPred130) (sp : ⨆ μ, Module.End.eigenspace (coeff_deg_sum_mem_lem α).mulVecLin μ = ⊤) : ∃ (P : CoreArithmeticNs1920 c.N ℂ) (Λ : Fin c.N → ℂ), P.det ≠ 0 ∧
    P⁻¹ * G * coeff_deg_sum_mem_lem α * (B * P) = diagonal Λ ∧ (∀ a, PureShimuraBounds.PolynomialRingsNs410 (PureShimuraBounds.A 30 (PureShimuraBounds.A 72 submoduleAbsDef_18)) (Λ a)) ∧
      ∀ i j, PureShimuraBounds.PolynomialRingsNs410 (PureShimuraBounds.A 30 (PureShimuraBounds.A 72 submoduleAbsDef_18)) (IsCoreArithmeticEqPred (complexAnalyticDef_134 R P) ((fun i => e' * τ (t i)) ∘ I) i j) := by
  obtain ⟨ψ, -, l, -, -, -, -, ι, _, Γ, u, u', P, Q, -, p2, -, matrix_linear_le_lem_512, -, J, mvpolyPolyDef_950, -, core_arithmetic_eq_lem_9840⟩ :=
    mvpoly_poly_det_exists_lem X a2 hc ce cn lv core_arithmetic_le_lem_6338 abs_subset_lem matrix_linear_eq_lem_12148 wo wz sum_eq_lem_1946 sl pc hk w g h h0 hI he ht a b ch h_step_hyp_5834 matrixLinearDef_510 pd J₀
  obtain ⟨P, Λ, p, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := matrixLinearDef_166 _ _ J _ _ (matrix_linear_mem_of_mvpoly_poly_lem_134 J₀.sd.1.1) (IsIdealAbsExistsPred (by have := J₀.sd.2.2.2; have := w.1; omega)) mvpolyPolyDef_950
    (fun i => by have := artinGaloisDef_260 (k := 72) (p2 (u (I i))); rwa [(matrix_linear_le_lem_512 _).1] at this) (mvpoly_poly_det_exists_lem_4 X wo w h0 hI he ht) core_arithmetic_eq_lem_9840
    (eq_top_iff.2 fun ξ _ => by
      rw [← one_mulVec ξ, ← X.gb.1, ← mulVec_mulVec]
      refine (sp.ge.trans (iSup_le fun μ v q => ?_ : _ ≤ Submodule.comap G.mulVecLin
        (⨆ μ, Module.End.eigenspace (G * coeff_deg_sum_mem_lem α * B).mulVecLin μ))) (Submodule.mem_top (x := B *ᵥ ξ))
      refine Submodule.mem_iSup_of_mem μ (Module.End.mem_eigenspace_iff.2 ?_)
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, (X.absDef_436 a b).2.2, ← mulVec_mulVec,
        show coeff_deg_sum_mem_lem α *ᵥ v = μ • v from Module.End.mem_eigenspace_iff.1 q, mulVec_smul]) fun q => by
      obtain ⟨ξ, n, q⟩ := exists_mulVec_eq_zero_iff.2 q
      rw [sub_mulVec, sub_eq_zero, one_mulVec] at q
      exact h_mem_hyp_2934.ne ((map_one _).symm.trans (det_val_exists_lem X a b hγ n (q.trans (one_smul _ _).symm)))
  exact ⟨P, Λ, p, by rw [← nonsing_inv_mul_cancel_left _ (diagonal Λ) p.isUnit, ← witt_subspace_eq_lem_336]; simp only [Matrix.mul_assoc], core_arithmetic_exists_lem_182,
    (matrix_linear_eq_zero_lem_1542 R P _).symm ▸ matrix_linear_ne_zero_lem_334⟩
theorem matrix_linear_exists_lem_274 (li : PureShimuraBounds.ArtinGaloisNs2080.IsMvpolyPolyCoeffEqPred2) (kf : PureShimuraBounds.ArtinGaloisNs2080.IsGaloisExistsPred2) {Λ : Fin c.N → ℂ} (d : G * coeff_deg_sum_mem_lem α * B = diagonal Λ) (core_arithmetic_exists_lem_182 : ∀ a, PureShimuraBounds.PolynomialRingsNs410 (PureShimuraBounds.A 102 submoduleAbsDef_18) (Λ a))
    (matrix_linear_ne_zero_lem_334 : ∀ i j, PureShimuraBounds.PolynomialRingsNs410 (PureShimuraBounds.A 102 submoduleAbsDef_18) (IsCoreArithmeticEqPred R ((fun i => e' * τ (t i)) ∘ I) i j)) :
    ∃ c ≤ PureShimuraBounds.A 160 submoduleAbsDef_18, ∀ M, N.MatrixLinearNs466 (MvpolyPolyStruct378 (PureShimuraBounds.A 110 submoduleAbsDef_18)) (R.IsAbsExistsPred204 (fun i => e' * τ (t i)) M) (2 ^ (M + 2) ^ c) := by
  obtain ⟨ψ, s, l, -, -, l1, convexMeasureDef_642, ι, _, Γ, u, u', P, Q, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, J, -, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ :=
    mvpoly_poly_det_exists_lem X a2 hc ce cn lv core_arithmetic_le_lem_6338 abs_subset_lem matrix_linear_eq_lem_12148 wo wz sum_eq_lem_1946 sl pc hk w g h h0 hI he ht a b ch h_step_hyp_5834 matrixLinearDef_510 pd J₀
  have v : ∀ i, O.valuation (Λ i) = γ := fun i => det_val_exists_lem X a b hγ (ξ := Pi.single i 1) (by simp) (by
    rw [d, diagonal_mulVec_single, ← Pi.single_smul]; rfl)
  rw [d] at s core_arithmetic_eq_lem_9840
  have abs_lt_lem_418 := J₀.sd.1.1
  obtain ⟨linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_500, -⟩ := kf _ (matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418 (j := 110))
  have matrix_linear_mem_lem_1776 := p1.1
  have matrix_linear_ne_zero_lem_38 : c.N ≤ submoduleAbsDef_18 := by have := J₀.sd.2.2.2; omega
  obtain ⟨m, f, H⟩ := li A _ R ι _ Γ (u ∘ I) (u' ∘ I) P Q l Λ _ (PureShimuraBounds.A 120 submoduleAbsDef_18) _ (matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) (linear_recurrence_eq_lem_486.up (core_arithmetic_le_lem_2860.trans_le (core_arithmetic_le_lem_5182 (by decide))))
    (by repeat' first | exact IsIdealAbsExistsPred ‹_› | exact up ‹_› | exact IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
    (Nat.factorial_pos _) (PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418 (PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 (core_arithmetic_le_lem_5182 (by decide)) (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)))) ⟨up p1.2.1.1, fun t r => up (p1.2.2 t r).1⟩
    (fun ν => ⟨linear_recurrence_eq_lem_500 _ (artinGaloisDef_260 (p1.2.1.2 ν)), fun t r => linear_recurrence_eq_lem_500 _ (artinGaloisDef_260 ((p1.2.2 t r).2 ν))⟩) (linear_recurrence_eq_lem_500 _ (artinGaloisDef_260 l1)) (fun i => ⟨linear_recurrence_eq_lem_500 _ (artinGaloisDef_260 (core_arithmetic_exists_lem_182 i)), fun r => by
    rw [Function.comp_apply, (matrix_linear_le_lem_512 _).1]; exact linear_recurrence_eq_lem_500 _ (artinGaloisDef_260 (matrix_linear_ne_zero_lem_334 r i.succ))⟩) (fun t => linear_recurrence_eq_lem_500 _ (artinGaloisDef_260 (p2 t))) core_arithmetic_ne_zero_lem_70 core_arithmetic_iff_lem_736 (fun w r => by
      rw [Function.comp_apply, Function.comp_apply, (matrix_linear_le_lem_512 _).1, (matrix_linear_le_lem_512 _).2, matrix_linear_eq_lem_7268, polynomial_rings_prop_of_mvpoly_poly_lem_974 s, mul_assoc]) fun w' n => by
    have matrixDetDef_36 : O.valuation (w'.map Λ).prod = γ ^ w'.length := by
      clear n
      induction w' with
      | nil => simp
      | cons i w ih => rw [List.map_cons, List.prod_cons, map_mul, ih, v, List.length_cons, pow_succ']
    refine left_ne_zero_of_mul (b := (IsCoreArithmeticEqPred R ((fun i => e' * τ (t i)) ∘ I)).det) ?_
    rw [← det_mul, show (of fun r s => R.ev (aeval Γ (Q ((u' ∘ I) r) s))) = l • J from mvpolyPolyDef_950, mul_smul, ← smul_sub, smul_mul_assoc,
      sub_mul, core_arithmetic_eq_lem_9840, smul_mul_assoc, one_mul, ← mul_one (_ • IsCoreArithmeticEqPred R _), smul_mul_assoc, ← mul_smul_comm, ← mul_sub, artin_galois_exists_lem_398,
      smul_one_eq_diagonal, diagonal_sub, det_smul, det_mul, det_diagonal]
    refine mul_ne_zero (pow_ne_zero _ convexMeasureDef_642) (mul_ne_zero (mvpoly_poly_det_exists_lem_4 X wo w h0 hI he ht) (Finset.prod_ne_zero_iff.2 fun i _ q => ?_))
    have q := matrixDetDef_36.symm.trans (congrArg O.valuation (sub_eq_zero.1 q))
    have := pow_lt_pow_right₀ h_mem_hyp_2934 (show 1 < w'.length from n)
    rw [pow_one, q] at this
    revert this
    exact Fin.cases (fun q => h_mem_hyp_2934.not_gt (q.trans_eq (map_one _))) (fun i q => q.ne (v i).symm) i
  exact ⟨m, f.trans_eq core_arithmetic_le_lem_2860, fun M => (H M).imp fun _ q => ⟨q.1, q.2.1, fun x ⟨i, w, n, e⟩ => q.2.2 x ⟨u i, w, n, (matrix_linear_le_lem_512 i).1.symm ▸ e⟩⟩⟩
omit X w g h h0 hI he ht a b J₀ h_mem_hyp_2934 hγ in
theorem matrix_linear_eq_lem_9382 (ex : IsMatrixDetIffPred) (matrixLinearDef_166 : PureShimuraBounds.ArtinGaloisNs2080.IsSumExistsPred130) (li : PureShimuraBounds.ArtinGaloisNs2080.IsMvpolyPolyCoeffEqPred2) (sz : PureShimuraBounds.ArtinGaloisNs2080.IsDetAbsExistsPred) (kf : PureShimuraBounds.ArtinGaloisNs2080.IsGaloisExistsPred2) : PureShimuraBounds.ArtinGaloisNs2080.IsDetIffPred4 :=
    fun D C c k w submoduleAbsDef_18 ζ z y g₀ J₀ => by
  classical
  have g := J₀.convexMeasureDef_860.1
  have h := J₀.sd.2.1.1
  have abs_lt_lem_418 := J₀.sd.1.1
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ : c.N ≤ submoduleAbsDef_18 ∧ k ≤ submoduleAbsDef_18 ∧ C.r 3 ≤ submoduleAbsDef_18 := by have := J₀.sd.2.2.2; omega
  obtain ⟨A, _, _, R₀, τ, e, B₀, G₀, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306, core_arithmetic_le_lem_2382, core_arithmetic_le_lem_2118, core_arithmetic_le_lem_1870, core_arithmetic_le_lem_5120⟩ := ex D c y h.1
  have X₀ : WittSubspaceNs304 c y R₀ τ e B₀ G₀ 1 :=
    ⟨x1, core_arithmetic_le_lem_5742, ⟨core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306⟩, ⟨core_arithmetic_le_lem_2382, one_ne_zero⟩, core_arithmetic_le_lem_2118, fun k f w q => (one_smul _ _).trans (core_arithmetic_le_lem_1870 k f w q), core_arithmetic_le_lem_5120⟩
  have matrix_linear_eq_lem_4104 := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨i₀, h0⟩ : ∃ i, mvpolyPolyDef_720 C i y ≠ 0 := Function.ne_iff.1 (matrix_linear_eq_lem_4104.model.ne y h.1)
  obtain ⟨I, hI⟩ : ∃ I, deriv_dvd_lem c (polynomial_rings_eq_lem_48 C 3 ∘ I) y ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl matrix_linear_eq_lem_4104 c y h.1).2
  obtain ⟨t, ht⟩ : ∃ t : _ → CoreArithmeticNs3660 D, ∀ i, (t i).1 = mvpolyPolyDef_720 C i := ⟨fun i => ⟨mvpolyPolyDef_720 C i, matrix_linear_eq_lem_4104.artin_galois_prop_lem_1672 i⟩, fun _ => rfl⟩
  obtain ⟨e', he⟩ : ∃ e', e' = (R₀.ev e ^ k * mvpolyPolyDef_720 C i₀ y)⁻¹ • e ^ k := ⟨_, rfl⟩
  obtain ⟨a₀, b₀, sp, O, γ, h_mem_hyp_2934, hγ⟩ := J₀.norm_sum_eq_lem_28
  obtain ⟨P, Λ, p, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := det_exists_lem_28 X₀ a2 hc ce cn lv core_arithmetic_le_lem_6338 abs_subset_lem matrix_linear_eq_lem_12148 wo wz sum_eq_lem_1946 sl pc hk w g h h0 hI he ht a₀ b₀ ch h_step_hyp_5834 matrixLinearDef_510 pd J₀ h_mem_hyp_2934 hγ matrixLinearDef_166 sp
  rw [core_arithmetic_le_lem_2860] at core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334
  have X := X₀.complexAnalyticDef_134 p
  replace he : e' = ((complexAnalyticDef_134 R₀ P).ev e ^ k * mvpolyPolyDef_720 C i₀ y)⁻¹ • e ^ k := he
  generalize complexAnalyticDef_134 R₀ P = R, B₀ * P = B, P⁻¹ * G₀ = G, P.det * 1 = ν at X he witt_subspace_eq_lem_336 matrix_linear_ne_zero_lem_334
  obtain ⟨c₁, f₁, H₁⟩ := matrix_linear_exists_lem_274 X a2 hc ce cn lv core_arithmetic_le_lem_6338 abs_subset_lem matrix_linear_eq_lem_12148 wo wz sum_eq_lem_1946 sl pc hk w g h h0 hI he ht a₀ b₀ ch h_step_hyp_5834 matrixLinearDef_510 pd J₀ h_mem_hyp_2934 hγ li kf witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334
  have CoreArithmeticNs2152 := mvpoly_poly_det_exists_lem_4 X wo w h0 hI he ht
  have e0 := X.ne.1
  have h_lt_hyp_206 := X.ne.2
  have PD : ∀ α, D.MatrixLinearNs62 D α → matrix_linear_eq_lem_120 D α y = y → ∃ ψ, R.Sub ψ (G * coeff_deg_sum_mem_lem α * B) ∧ ∀ i (f : CoreArithmeticNs3660 D), f.1 = cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C i) →
      e' * τ f = (G * coeff_deg_sum_mem_lem α * B).det ^ k • ψ (e' * τ (t i)) := fun α a b => by
    obtain ⟨ψ, s, l, rfl, q, -⟩ := matrix_linear_le_of_abs_sum_lem X a2 hc ce cn lv core_arithmetic_le_lem_6338 abs_subset_lem matrix_linear_eq_lem_12148 wo wz sum_eq_lem_1946 sl pc hk w g h h0 hI he ht a b
    exact ⟨ψ, s, q⟩
  choose ψ s1 s2 using PD
  obtain ⟨n, hn⟩ : ∃ n, n = (R.ev e ^ k * mvpolyPolyDef_720 C i₀ y)⁻¹ := ⟨_, rfl⟩
  have n0 : n ≠ 0 := hn ▸ inv_ne_zero (mul_ne_zero (pow_ne_zero _ e0) h0)
  obtain ⟨z', hz⟩ : ∃ z', z' = z * n ^ ((c.N + 1) * k + 1) / (n ^ (c.N + 1) * ν) ^ k := ⟨_, rfl⟩
  have az : PureShimuraBounds.PolynomialRingsNs410 (PureShimuraBounds.A 110 submoduleAbsDef_18) z' := by
    obtain ⟨Q, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ := J₀.convexMeasureDef_860.2.2 I
    obtain ⟨M, k', -, -, -, -, -, -, -, h_step_hyp_15494, -⟩ := J₀.polynomial_rings_eq_of_mvpoly_poly_lem_1356
    have a1 : PureShimuraBounds.PolynomialRingsNs410 (PureShimuraBounds.A 9 submoduleAbsDef_18) (z * deriv_dvd_lem c (mvpolyPolyDef_720 C ∘ I) y ^ k / mvpolyPolyDef_720 C i₀ y ^ ((c.N + 1) * k + 1)) := by
      rw [core_arithmetic_le_lem_1400 y h.1, div_eq_inv_mul, ← inv_pow, ← MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 matrix_linear_le_lem_2040]
      exact polynomial_rings_exists_lem_12 abs_lt_lem_418 ((Fintype.card_fin _).trans_le (IsIdealAbsExistsPred matrix_linear_mem_lem_616)) ⟨matrix_linear_le_lem_2040.totalDegree_le.trans (by repeat' first | exact IsIdealAbsExistsPred ‹_› | exact up ‹_› | exact IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418), fun ν => absDef_20 (polynomial_rings_le_lem_1078 ν)⟩
        fun i => artinGaloisDef_260 (j := 1) (by have := coreArithmeticDef_72 abs_lt_lem_418 h_step_hyp_15494 i i₀; rw [div_eq_inv_mul] at this; exact this)
    have := polynomial_rings_eq_lem_24 abs_lt_lem_418 (artinGaloisDef_260 (k := 109) a1) (artinGaloisDef_260 (PureShimuraBounds.PolynomialRingsNs274.poly_coeff_nat_deg_ne_zero_lem (MatrixLinearNs98 abs_lt_lem_418 (core_arithmetic_eq_lem_4396 abs_lt_lem_418 ((Fintype.card_fin _).trans_le (by repeat' first | exact IsIdealAbsExistsPred ‹_› | exact up ‹_› | exact IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)) matrix_linear_ne_zero_lem_334) (IsIdealAbsExistsPred matrix_linear_ne_zero_lem_38))))
    rw [matrixLinearDef_622 X wo w he ht, ← hn] at this
    convert this using 1
    replace hI : deriv_dvd_lem c (mvpolyPolyDef_720 C ∘ I) y ≠ 0 := hI
    change _ = _ * ((_ * (_ * deriv_dvd_lem c (mvpolyPolyDef_720 C ∘ I) y)) ^ k)⁻¹
    have core_arithmetic_ne_zero_lem_264 := mul_ne_zero (pow_ne_zero (c.N + 1) n0) h_lt_hyp_206
    generalize n ^ (c.N + 1) * ν = μ, (c.N + 1) * k + 1 = j at hz core_arithmetic_ne_zero_lem_264 ⊢
    rw [hz, hn, inv_pow]
    simp only [mul_pow, ← pow_mul, mul_comm j k]
    field_simp
  rw [← hn] at he
  obtain ⟨linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_500, -⟩ := kf _ (matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418 (j := 110))
  have linear_recurrence_eq_lem_320 : MvpolyPolyStruct378 submoduleAbsDef_18 ≤ MvpolyPolyStruct378 (PureShimuraBounds.A 110 submoduleAbsDef_18) := PureShimuraBounds.ArtinGaloisNs2080.abs_le_lem_2110 (IsIdealAbsExistsPred le_rfl)
  replace linear_recurrence_eq_lem_500 := linear_recurrence_eq_lem_500 _ az
  have m0 := Nat.factorial_pos (PureShimuraBounds.A 110 submoduleAbsDef_18 + 1)
  have m1 : (PureShimuraBounds.A 110 submoduleAbsDef_18 + 1).factorial ≤ PureShimuraBounds.A 112 submoduleAbsDef_18 := PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418 (PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 le_rfl (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)))
  replace linear_recurrence_eq_lem_486 : CoreArithmeticNs1236 _ (PureShimuraBounds.A 250 submoduleAbsDef_18) := linear_recurrence_eq_lem_486.up (core_arithmetic_le_lem_2860.trans_le (core_arithmetic_le_lem_5182 (by decide)))
  generalize (PureShimuraBounds.A 110 submoduleAbsDef_18 + 1).factorial = m, MvpolyPolyStruct378 (PureShimuraBounds.A 110 submoduleAbsDef_18) = K at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 m0 m1 H₁
  obtain ⟨c₂, f₂, H₂⟩ := sz submoduleAbsDef_18 K c.N k abs_lt_lem_418 (by have := J₀.sd.2.2.2; omega)
  obtain ⟨c₀, f₀, H₀⟩ : ∃ c₀ ≤ PureShimuraBounds.A 250 submoduleAbsDef_18, ArtinGaloisNs394 c₀ fun W => (W + (2 * W ^ c₁ + m)) ^ c₂ :=
    ⟨(1 + (2 + 1 * c₁ + m + 1) + 1) * c₂, by repeat' first | exact IsIdealAbsExistsPred ‹_› | exact up ‹_› | exact IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, (ArtinGaloisNs394.polynomial_rings_eq_lem_6.add (((ArtinGaloisNs394.const 2).mul (ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow c₁)).add (.const m))).pow c₂⟩
  refine ⟨A, inferInstance, inferInstance, R, τ, e', K, c₀, t, X.dom, X.loc, fun q => ?_, ⟨linear_recurrence_eq_lem_486, f₀⟩, fun f => (X.ev f).2, ht,
    ⟨I, (det_eq_lem_354 R _).trans_ne CoreArithmeticNs2152⟩, fun q M p => ?_⟩
  · have := congrArg R.ev (he.symm.trans q)
    rw [map_smul, map_pow, map_zero] at this
    exact mul_ne_zero n0 (pow_ne_zero _ e0) this
  obtain ⟨d₁, p₁, b₁, j₁⟩ := artin_galois_exists_lem_714 (H₁ (M + 1))
  have pp : 0 < d₁ * (q * m) := by positivity
  obtain ⟨d, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := H₂ A R _ {α // MatrixLinearNs2350 D q α ∧ matrix_linear_eq_lem_120 D α y = y ∧ PureShimuraBounds.ArtinGaloisNs2080.PolynomialRingsNs64 (MvpolyPolyStruct378 submoduleAbsDef_18) q g₀ α} (fun i => e' * τ (t i)) (fun α => ψ α α.2.1.1 α.2.2.1)
    (fun α => G * coeff_deg_sum_mem_lem α.1 * B) z' M (2 * (M + q + 2) ^ c₁ + (q + m)) (fun α => s1 _ _ _) (artin_galois_le_lem_1964 pp (by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (b₁.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
        (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)) (by
      rintro x (o | rfl | ⟨α, r, s, rfl⟩)
      · exact (j₁ x o).up (dvd_mul_right _ _) pp
      · exact ArtinGaloisNs818.up linear_recurrence_eq_lem_500 ⟨d₁ * q, by ring⟩ pp
      obtain ⟨l, l1, sqrtNormIntegralDef⟩ := α.2.2.2.up linear_recurrence_eq_lem_320 (B *ᵥ Pi.single s 1) (Λ s) (by
        rw [mulVec_mulVec, (X.absDef_436 a₀ b₀).2.1, witt_subspace_eq_lem_336, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul, ← Pi.single_smul]; rfl)
      have : (G * coeff_deg_sum_mem_lem α.1 * B) *ᵥ Pi.single s 1 = l • Pi.single s 1 := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, sqrtNormIntegralDef, mulVec_smul, mulVec_mulVec, X.gb.1, one_mulVec]
      rw [show (G * coeff_deg_sum_mem_lem α.1 * B) r s = l * (Pi.single s 1 : _ → ℂ) r from (congrFun (mulVec_single_one _ s) r).symm.trans (congrFun this r),
        Pi.single_apply]
      split_ifs
      · exact (mul_one l).symm ▸ ArtinGaloisNs818.up l1 ⟨d₁ * m, by ring⟩ pp
      · exact (mul_zero l).symm ▸ artin_galois_lt_lem_540))
  have le : (2 : ℝ) ^ (M + (2 * (M + q + 2) ^ c₁ + (q + m)) + 2) ^ c₂ ≤ 2 ^ (M + q + 2) ^ c₀ :=
    pow_le_pow_right₀ one_le_two (le_of_eq_of_le (congrArg (· ^ c₂) (by ring)) (H₀ _ (by omega)))
  refine ⟨d, u1, core_arithmetic_eq_lem_20322.trans le, fun x o => (wittMvpolyPolyDef_84 x (o.imp_right ?_)).imp_right (And.imp_right fun q τ => (q τ).trans le)⟩
  rintro ⟨⟨f, α, a, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩, w', n', rfl⟩
  refine ⟨(⟨α, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩, a), w', n', congrArg _ ?_⟩
  obtain ⟨M', -, d', f₂, -⟩ := polynomial_rings_exists_lem_414 c lv wo sl w matrix_linear_le_lem_2040.1
  have f₀ : ∀ i, D.ArtinGaloisNs1316 M' k ((mvpolyPolyDef_720 C ∘ a.1) i) := fun i => polynomial_rings_eq_lem_7414 lv d' (mvpoly_poly_eq_lem_2286 w (a.1 i))
  have tt : Subtype.val ∘ t = mvpolyPolyDef_720 C := funext ht
  let w₁ : CoreArithmeticNs3660 D := ⟨_, (polynomial_rings_ne_zero_lem_96 c wo (matrix_eq_lem_724 _ f₀ (f₂ a.2.2) a.2.1)).1⟩
  let w₂ : CoreArithmeticNs3660 D := ⟨_, (polynomial_rings_ne_zero_lem_96 c wo f₀).1⟩
  have e1 := X.absDef_16 he (Function.update (t ∘ a.1) a.2.1 ⟨_, (f₂ a.2.2).1⟩) w₁ (congrArg (deriv_dvd_lem c)
    ((Function.comp_update Subtype.val _ _ _).trans (by rw [← Function.comp_assoc, tt])).symm)
  have e2 := X.absDef_16 he (t ∘ a.1) w₂ (congrArg (deriv_dvd_lem c) (congrArg (· ∘ a.1) tt).symm)
  obtain rfl : f = z • (w₁ * w₂ ^ (k - 1)) := Subtype.ext core_arithmetic_le_lem_1400
  refine Eq.trans ?_ (congrArg₂ (fun u v => z' • (u * v ^ (k - 1))) ((congrArg (fun F => (R.matrix_linear_ne_zero_lem_760 F).det)
    ((congrArg (Function.update _ _) (s2 α matrix_linear_le_lem_2040.1 polynomial_rings_le_lem_1078.1 a.2.2 ⟨_, (f₂ a.2.2).1⟩ rfl).symm).trans
      (Function.comp_update (fun f => e' * τ f) (t ∘ a.1) _ _).symm)).trans e1) e2).symm
  change e' ^ ((c.N + 1) * k + 1) * τ (z • (w₁ * w₂ ^ (k - 1))) = _
  generalize (c.N + 1) * k + 1 = j at hz ⊢
  rw [he, smul_pow, ← pow_mul, polynomial_rings_le_lem_1506 w.1, smul_pow, smul_mul_smul_comm, ← pow_succ', Nat.sub_add_cancel w.1, smul_smul, hz,
    div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ n0) h_lt_hyp_206)), map_smul, smul_mul_smul_comm, mul_comm z, map_mul, map_pow]
  exact congrArg _ (by ring)
end PureShimura.ArtinGaloisNs2080.P
