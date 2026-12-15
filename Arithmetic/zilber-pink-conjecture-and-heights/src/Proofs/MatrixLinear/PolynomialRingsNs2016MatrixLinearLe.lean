import Proofs.CoreArithmetic.PolynomialRingsNs2016ExpLe612
import Proofs.PolynomialRings.PolynomialRingsNs1194AbelianHeightsEq
import Proofs.WittSubspace.KAbs16

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1194.PolynomialRingsNs2016
open Matrix PureShimura PureShimura.PolynomialRingsNs280 MvPolynomial PureShimuraBounds.K
variable {D : PolynomialRingsNs280} {R a b k r r' M M' : ℕ} {F : ℕ → ℕ}

theorem matrix_linear_le_lem_508 {c : MatrixLinearNs826.CoreArithmeticNs812 D} (h : PolynomialRingsNs120.IsPolynomialRingsEqPred380 D c a) (l : a ≤ b) : PolynomialRingsNs120.IsPolynomialRingsEqPred380 D c b :=
  have l' : (a : ℝ) ≤ b := Nat.cast_le.2 l
  ⟨⟨h.sz.1.trans l', fun i p => (h.sz.2 i p).imp (·.trans l') (·.trans l')⟩, fun y u => ⟨(h.matrixLinearDef_486 y u).1.trans l', fun v w => (h.matrixLinearDef_486 y u).2 v
    (Metric.closedBall_subset_closedBall (inv_anti₀ (PolynomialRingsNs736.norm_le_lem_444 (b := a) (y := y)) (PolynomialRingsNs736.norm_le_lem_670 l)) w)⟩,
    let ⟨e, Ψ, p, q, s, t, u⟩ := h.mid; ⟨e, Ψ, p, q, s, t, fun i j => (u i j).imp (·.trans l') (·.trans l')⟩⟩
theorem wt {η : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} (h : MatrixLinearNs826.ComplexAnalyticNs18 M k η) : AbelianHeightsNs16.ConvexMeasureNs1494 D M η k := ⟨h.2.1, fun j f => ⟨h.2.2.2.2 j f, fun ⟨_, p, q⟩ =>
  PolynomialRingsNs1568.K.witt_subspace_eq_lem_792 (PolynomialRingsNs1568.K.witt_subspace_eq_of_mvpoly_poly_lem_6 (wt := 1) (fun o => (mul_one k).symm ▸ h.2.2.1 o) p) q⟩⟩
theorem submodule_matrix_le_lem (D : PolynomialRingsNs280) : MatrixLinearNs898 D D 1 0 := ⟨fun x => by simp, ⟨by ext i j; simp [ad, Matrix.mul_apply],
  le_bot_iff.1 (Submodule.span_le.2 (by
    rintro _ ⟨x, -, y, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 ((show D.submoduleDef_14 0 ≤ ⊥ from sInf_le ⟨fun x _ z u => by
      rw [(Submodule.mem_bot ℚ).1 u, Matrix.mulVec_zero]; exact zero_mem _, zero_mem _⟩) h), Matrix.mulVec_zero]
    exact zero_mem _))⟩, fun y u => by rwa [submoduleMatrixMatrixDef_2, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero]⟩
theorem matrix_linear_le_lem_338 {S : WittSubspaceNs1120} (nm : ExplicitInequalities F S) (h : ArtinGaloisNs818 D R) (l : ConvexMeasureSitesNs M R) (l' : ConvexMeasureSitesNs M' R) : IsArtinGaloisEqPred1512 (F R) (IsPolynomialRingsExistsPred280 D.X ((S.C D).θ M) ((S.C D).θ M')) := by
  have ArtinGaloisNs1956 : 1 ≤ R := l.1.trans_le l.2.2
  have d := nm.matrixLinearDef_1292 D D 1 0 M M' R h h l l' (fun i j => by
    rw [Matrix.one_apply]
    split_ifs
    exacts [by simpa using PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (K := ℚ) (c := 1) (by simpa using ArtinGaloisNs1956) ArtinGaloisNs1956, PolynomialRingsNs274.polynomial_rings_le_lem_102 ArtinGaloisNs1956]) (fun _ => PolynomialRingsNs274.polynomial_rings_le_lem_102 ArtinGaloisNs1956) (submodule_matrix_le_lem D)
  simpa only [submoduleMatrixMatrixDef_2, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero] using d
theorem abs_exists_lem_90 (B : ContainsSpecialLinear R) {T : (Fin r → ℂ) × (Fin r' → ℂ) → Prop} (h : IsArtinGaloisEqPred1512 a T) (l : a ≤ R) (u : r ≤ R) (u' : r' ≤ R) :
    IsArtinGaloisEqPred1512 (A 9 R) (· ∈ {p : Fin (r + r') → ℂ | ∃ x x', T (x, x') ∧ p = Fin.append x x'}) := by
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 B) a 0 := ⟨l⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 B) r 0 := ⟨u⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 B) r' 0 := ⟨u'⟩
  have d := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 B) h).comp (Fin (r + r') → ℂ) (fun p => (p ∘ Fin.castAdd r', p ∘ Fin.natAdd r)) _
  refine ((d.up (j := 9)).polynomial_rings_eq_lem_78 fun _ p => ⟨?_, fun t => ⟨_, _, t, Fin.append_castAdd_natAdd.symm⟩⟩).h
  rintro ⟨x, x', t, rfl⟩
  exact (congrArg T (Prod.ext (_root_.funext (Fin.append_left x x')) (_root_.funext (Fin.append_right x x')))).mpr t

theorem matrix_linear_eq_lem_6514 (F : ℕ → ℕ) (S : WittSubspaceNs1120) : IsMatrixLinearEqPred1718 F S := fun zp IsMatrixLinearExistsPred212 g nm wr ge matrix_linear_exists_lem_470 nu artin_galois_le_lem_818 IsDerivExistsPred14 lo D M R h MvpolyPolyCardStruct14 => by
  obtain ⟨-, c, hB, mvpoly_poly_eq_zero_of_prime_val_lem⟩ := ge D R _ h le_rfl
  have core_arithmetic_le_lem_1308 : ∀ x, ContainsSpecialLinear x → ConvexMeasureSitesNs 3 x := fun x u => ⟨by decide, dvd_rfl, le_trans (by decide) u⟩
  have convexMeasureDef_106 := nm.nm D 3 R h (core_arithmetic_le_lem_1308 R h.1)
  have zmod_le_lem_104 := nm.nm D M R h MvpolyPolyCardStruct14
  obtain ⟨k, linear_recurrence_eq_lem_486, bs⟩ := convexMeasureDef_106.bs
  have r1 := J.core_arithmetic_le_lem_8 g R
  have r2 := J.core_arithmetic_le_lem_8 g (F R)
  have h1 := PolynomialRingsNs736.matrix_linear_le_lem_2262 h r1
  have B := (PolynomialRingsNs736.matrix_linear_le_lem_2262 h1 r2).1
  obtain ⟨t, Q, -, hQ⟩ := wr D 3 _ h1 (core_arithmetic_le_lem_1308 _ h1.1) c.toComplexAnalyticNs30 k linear_recurrence_eq_lem_486 bs
  have mvpolyPolyIdealDef_138 : ∀ J, ∀ x, F (F R) ≤ x → PolynomialRingsNs8 x (Q J) := fun J x u => ⟨((hQ J).1.totalDegree_le.trans ((ArtinGaloisNs2270.ad h1.1 (ArtinGaloisNs2270.core_arithmetic_le_lem_90 h1.1 (ArtinGaloisNs2270.IsIdealAbsExistsPred linear_recurrence_eq_lem_486) (ArtinGaloisNs2270.ad h1.1
    (ArtinGaloisNs2270.IsIdealAbsExistsPred ((exp_le_lem_612 c.toComplexAnalyticNs30).trans h1.2.1.1)) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 h1.1 (by decide)))) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 h1.1 (by decide))).trans (g.le _))).trans u,
    fun m => PolynomialRingsNs274.polynomial_rings_le_lem_1476 ((hQ J).2.1 m) u⟩
  have t1 := IsMatrixLinearExistsPred212 D _ c.toComplexAnalyticNs30 _ _ k t Q h1.1 r2 (convexMeasureDef_106.r.trans r2) (linear_recurrence_eq_lem_486.trans r2) mvpoly_poly_eq_zero_of_prime_val_lem.sz.1 hB convexMeasureDef_106.sc (IsDerivExistsPred14 D _ _ h1 le_rfl) (lo D _ _ h1 le_rfl)
    fun J => ⟨mvpolyPolyIdealDef_138 J _ le_rfl, (hQ J).2.2 _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62⟩
  obtain ⟨ζ, N, z, MatrixLinearNs996, WittSubspaceWeightNs10, matrixMatrixDef_106, pt⟩ := zp _ (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 9) B)
  have pa := pt _ _ (abs_exists_lem_90 B (matrix_linear_le_lem_338 nm h (core_arithmetic_le_lem_1308 R h.1) MvpolyPolyCardStruct14) r2 (convexMeasureDef_106.r.trans r2) (zmod_le_lem_104.r.trans r2))
  rw [ArtinGaloisNs2270.core_arithmetic_le_lem_2860] at z WittSubspaceWeightNs10 matrixMatrixDef_106 pa
  have L : A 12 (F (F R)) ≤ IsCombinatoricsGraphLePred60 F R := PolynomialRingsNs736.artin_galois_le_lem_1066 g R (i := 2) (k := 99)
  have matrix_linear_le_lem_238 : F R ≤ A 12 (F (F R)) := ArtinGaloisNs2270.IsIdealAbsExistsPred r2
  have artin_galois_le_lem_2234 := PolynomialRingsNs736.matrix_linear_le_lem_2262 h1 matrix_linear_le_lem_238
  have n0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 MatrixLinearNs996.ne'
  refine ⟨c, ζ, PolynomialRingsNs274.polynomial_rings_le_lem_1476 z ((ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)).trans L), _, L, ⟨artin_galois_le_lem_2234.1, artin_galois_le_lem_2234.2.1, ⟨MvpolyPolyCardStruct14.1, MvpolyPolyCardStruct14.2.1, MvpolyPolyCardStruct14.2.2.trans (r1.trans matrix_linear_le_lem_238)⟩, convexMeasureDef_106.r.trans matrix_linear_le_lem_238,
    zmod_le_lem_104.r.trans matrix_linear_le_lem_238, matrix_linear_le_lem_508 mvpoly_poly_eq_zero_of_prime_val_lem matrix_linear_le_lem_238⟩, ⟨k, linear_recurrence_eq_lem_486.trans matrix_linear_le_lem_238, wt bs, t / N, fun J => (N : ℂ) • Q J, t1.trans ?_, fun J =>
      ⟨(homogeneousSubmodule _ ℂ _).smul_mem _ (hQ J).1, abelian_heights_eq_lem_1156 (matrixMatrixDef_106 _ _ (mvpolyPolyIdealDef_138 J _ (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl))) (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)), fun y u => ?_⟩⟩,
    ⟨nu D R _ h matrix_linear_le_lem_238, artin_galois_le_lem_818 D R _ h matrix_linear_le_lem_238⟩, fun γ u => ?_, pa⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (j := 6) (by decide)) WittSubspaceWeightNs10)) (norm_nonneg _))
    rw [norm_div, Complex.norm_natCast, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 MatrixLinearNs996.ne')]
  · rw [(hQ J).2.2 y u, smul_eval, ← mul_assoc, div_mul_cancel₀ _ n0]
  · obtain ⟨x, p, -, q⟩ := ((matrix_linear_exists_lem_470 D R h).2.2 M MvpolyPolyCardStruct14.1 MvpolyPolyCardStruct14.2.2).2 γ ((show D.core_arithmetic_eq_of_matrix_lem_476 3 ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 from
      Subgroup.closure_mono fun _ v => And.intro v.1 fun _ _ => one_dvd _) u)
    exact ⟨x, PolynomialRingsNs736.polynomial_rings_le_lem_834 p matrix_linear_le_lem_238, q⟩

end PureShimuraBounds.PolynomialRingsNs1194.PolynomialRingsNs2016
