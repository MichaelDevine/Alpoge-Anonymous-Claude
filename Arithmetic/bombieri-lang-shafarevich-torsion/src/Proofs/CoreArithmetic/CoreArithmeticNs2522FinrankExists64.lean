import Proofs.AbelianHeights.CoreArithmeticNs2522AbelianHeightsExists
import Proofs.AbelianHeights.CoreArithmeticNs2522SumProdEqPart2
import Proofs.AbelianHeights.CoreArithmeticNs2522LogHeightFinrankPart3
import Proofs.SchemesCurves.CoreArithmeticNs2522SumEqZero
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurves368

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T PolynomialRingsNs410 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 ArtinGaloisNs2628 Matrix Module CategoryTheory

variable {K : AlgClosureLoc10} [NumberField K] {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
  {j : V (Fin g) →+ CoreArithmeticNs2664 A e}

theorem finrank_exists_lem_64 (t : SchemesCurvesNs116 A Ω j) (principal : ∀ l, j (polynomial_rings_ne_zero_of_matrix_abs_lem l) = 0) (N₀ : N ≠ 0) (h_dvd_hyp_98 : 8 ∣ N) :
    ∃ (L : AlgClosureLoc10) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ ((4 * N ^ 2) ^ (2 * g)).factorial * finrank ℚ K * 16 ∧
      ∀ (τ : RingAut ℂ) a, (∀ x : L, τ (e x) = e x) → specMap (τ : ℂ →+* ℂ) ≫ (j a).artinGaloisDef_16 = (j a).artinGaloisDef_16 → ∀ b c,
        τ (abelianHeightsDef_556 N Ω (convex_measure_exists_lem_240 Ω a) c / abelianHeightsDef_556 N Ω (convex_measure_exists_lem_240 Ω a) b) = abelianHeightsDef_556 N Ω (convex_measure_exists_lem_240 Ω a) c / abelianHeightsDef_556 N Ω (convex_measure_exists_lem_240 Ω a) b := by
  have n₀ : 4 * N ^ 2 ≠ 0 := by positivity
  have fin := PolynomialRingsNs606.core_arithmetic_finite_lem_4 PolynomialRingsNs410.sumDef_10 A n₀
  obtain ⟨M, _, le, deg, fix⟩ := artin_galois_iff_of_finrank_ncard_lem (DistribMulAction.toAddMonoidEnd (CoreArithmeticNs92 K) (SchemesCurvesNs36.CoreArithmeticNs1034 A)) fin
    (t.dim ▸ (PolynomialRingsNs410.sumDef_10 _ A _ n₀).2.le) (PolynomialRingsNs606.core_arithmetic_mem_lem_1274 fin)
  obtain ⟨ε, hε⟩ := CoreArithmeticNs1650.K.core_arithmetic_eq_lem_7780 e
  have root : e (ε (1 / 8)) = ex (1 / 8) := by simpa using hε (1 / 8)
  obtain ⟨L, _, le', mem, deg_tot_deg_le_lem_6, -⟩ := artin_galois_mem_of_finrank_lem (K := M) (ζ := ε (1 / 8)) (N := 16) (by decide)
    (e.injective (by
      rw [map_pow, root, map_one, ← zpow_natCast, ← matrix_exists_lem_124]
      exact (congrArg ex (by norm_num)).trans (sum_prod_mem_lem_78 1)))
  refine ⟨L, ‹_›, le.trans le', deg_tot_deg_le_lem_6.trans (Nat.mul_le_mul_right _ deg), fun τ a hτ q b c => ?_⟩
  have hσ (z) (m : z ∈ K) : τ (e z) = e z := hτ ⟨z, le' (le m)⟩
  obtain ⟨γ, hγ⟩ := artin_galois_eq_lem_5200 e hσ
  obtain ⟨d, hd⟩ := (schemes_curves_eq_lem_1516 (hσ := hσ) t principal N₀ h_dvd_hyp_98 (root ▸ hτ ⟨_, mem⟩) fun Q o => by
    obtain ⟨Q, rfl⟩ := artin_galois_eq_lem_10586 (schemes_curves_eq_lem_2082 PolynomialRingsNs410.sumDef_10) rfl n₀ o
    exact ((SchemesCurvesNs450.schemes_curves_eq_lem_1958 rfl _ _ (artin_galois_eq_lem_5448 hσ) Q).trans (SchemesCurvesNs450.schemes_curves_eq_lem_1958 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm).trans
      (congrArg _ (show γ • Q = Q from (fix γ).1 (fun z m => e.injective ((hγ z).symm.trans (hτ ⟨z, le' m⟩))) Q
        (inj_prop_lem_106 A e rfl (((ArtinGaloisNs1088.map A e rfl).map_nsmul _ _).trans (o.trans (map_zero _).symm)))))).2 a a
    (SchemesCurvesNs36.ArtinGaloisNs1088.ext q)
  have d₀ : d ≠ 0 := fun o => (core_arithmetic_eq_lem_1250 t.sg (even_iff_two_dvd.2 (.trans (by decide) h_dvd_hyp_98)) N₀).2
    (convex_measure_exists_lem_240 Ω a) (funext fun c => by simpa [o] using congrFun hd c)
  rw [map_div₀, congrFun hd, congrFun hd]
  exact mul_div_mul_left _ _ d₀

theorem CoreArithmeticNs166.core_arithmetic_prop_lem_162 {d c D : ℕ} (hc : CoreArithmeticNs166 g N D c fun _ => True) (N₀ : N ≠ 0) (h_dvd_hyp_98 : 8 ∣ N)
    (hD : ((4 * N ^ 2) ^ (2 * g)).factorial * d * 16 = D) : IsFinrankMatrixLePred g N d (c + D) := by
  intro K _ A σ U t u Ω T P a hK dim x s T₀ ker ha dense
  obtain ⟨e, rfl⟩ : ∃ e : AlgebraicNumbers →+* ℂ, e.comp (algebraMap K AlgebraicNumbers) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgebraicNumbers := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : AlgebraicNumbers →ₐ[K] ℂ).comp_algebraMap⟩
  replace x : SchemesCurvesStruct78 (X := IsNormLePred22 A) t u := ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨R, hR⟩ := s.polynomial_rings_prop_lem_1754
  let j : V (Fin g) →+ CoreArithmeticNs2664 (IsNormLePred22 A) e := (u.comp T.mulVecLin.toAddMonoidHom).comp R.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = u (T *ᵥ convex_measure_exists_lem_240 Ω a) := by rw [← hR]; rfl
  have principal (l) : j (polynomial_rings_ne_zero_of_matrix_abs_lem l) = 0 := (hj _).trans ((ker _).2 ⟨Sum.elim l.1 l.2, schemes_curves_eq_of_matrix_lem_46 Ω (Sum.elim l.1 l.2)⟩)
  obtain ⟨L, _, le, deg, fix⟩ := finrank_exists_lem_64 (A := IsNormLePred22 A) (j := j) ⟨dim, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := (ker _).1 ((hj a).symm.trans z)
    rw [← schemes_curves_eq_of_matrix_lem_46, ← hR] at q
    exact abs_iff_lem_32.2 ⟨_, R.injective q⟩, 1, one_ne_zero, fun l q => (abs_iff_lem_32.1 q).elim fun v q => by
      rw [one_smul, q, principal]⟩, U, t, u, T, x, T₀, hj⟩ principal N₀ h_dvd_hyp_98
  replace deg : finrank ℚ L ≤ D := deg.trans (hD ▸ by gcongr)
  have E := core_arithmetic_eq_lem_1250 s (even_iff_two_dvd.2 (.trans (by decide) h_dvd_hyp_98)) N₀
  have mor (n : ℕ) : (j (n • a)).artinGaloisDef_16 = specMap (e.comp (algebraMap K AlgebraicNumbers)) ≫ (n • P).artinGaloisDef_16 := by
    rw [map_nsmul, hj]
    exact congrArg SchemesCurvesGaloisNs4.ArtinGaloisNs1088.artinGaloisDef_16 ((congrArg (n • ·) ha).trans (map_nsmul _ n P).symm)
  have value (b) : ∃ κ : ℂ, κ ≠ 0 ∧ core_arithmetic_nonempty_lem N Ω (N • b) = κ • abelianHeightsDef_556 N Ω (convex_measure_exists_lem_240 Ω b) := ⟨_, PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _, by
    rw [← s.complex_analytic_eq_lem_190, ← Nat.cast_smul_eq_nsmul ℝ]
    exact funext fun c => witt_subspace_ne_zero_lem_248 s _ c⟩
  have rep (n : ℕ) : ∃ y, PolynomialRingsRepresentsNs (e.comp (algebraMap L AlgebraicNumbers)) y (core_arithmetic_nonempty_lem N Ω (n • N • a)) := by
    obtain ⟨κ, inf_place_fld_8, q⟩ := value (n • a)
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (E.2 (convex_measure_exists_lem_240 Ω (n • a)))
    choose _ y hy using fun c => CoreArithmeticNs1168.K.artin_galois_mem_lem_1382 1 (e.comp (algebraMap L AlgebraicNumbers)).fieldRange fun τ hτ =>
      fix τ (n • a) (fun x => hτ _ ⟨x, rfl⟩) (by
        rw [mor, ← Category.assoc, SchemesCurvesNs34.schemes_curves_eq_lem_1962, artin_galois_eq_lem_5448 fun z m => hτ _ ⟨⟨z, le m⟩, rfl⟩]) b c
    refine ⟨y, _, mul_ne_zero inf_place_fld_8 hb, (congrArg _ (smul_comm ..)).trans (q.trans (funext fun c => ?_))⟩
    rw [Pi.smul_apply, Pi.smul_apply, Function.comp_apply, hy, one_pow, pow_one, smul_eq_mul, smul_eq_mul, mul_assoc,
      mul_div_cancel₀ _ hb]
  choose y hy using rep
  let W := (T.toLinearEquiv' (T.invertibleOfIsUnitDet T₀.isUnit)).toContinuousLinearEquiv
  let o : ArtinGaloisNs2794 g N L := ⟨Ω, N • a, _, y, s, hy, fun Q n hQ zero b => by
    obtain ⟨κ, -, q⟩ := value ((N : ℝ)⁻¹ • b)
    rw [← core_arithmetic_exists_lem_126 N₀ b, q, mvpoly_poly_eq_lem_864 hQ, ← W.symm_apply_apply (convex_measure_exists_lem_240 Ω _)]
    refine mul_eq_zero_of_right _ (schemes_curves_prop_of_diff_lem (A := IsNormLePred22 A) (P := fun n : ℕ => (n • P :)) x
      (e.comp (algebraMap L AlgebraicNumbers)) (E.1.comp W.symm.differentiable) (fun z => E.2 _) (fun τ z p q => ?_) dense
      (z := fun n => W (convex_measure_exists_lem_240 Ω (n • a))) (fun n => (congrArg ArtinGaloisNs1088.artinGaloisDef_16 (hj _)).symm.trans (mor n)) hQ (fun n => ?_) _)
    · obtain ⟨z, rfl⟩ := W.surjective z
      obtain ⟨z, rfl⟩ := hR ▸ R.surjective z
      rw [Function.comp_apply, W.symm_apply_apply]
      exact fix τ z p (hj z ▸ q)
    · obtain ⟨κ, inf_place_fld_8, q⟩ := value (n • a)
      have := zero n
      rw [smul_comm, q, mvpoly_poly_eq_lem_864 hQ] at this
      rw [Function.comp_apply, W.symm_apply_apply]
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ inf_place_fld_8)⟩
  exact ⟨L, ‹_›, o, le_add_left deg, rfl, rfl, o.abelian_heights_exists_lem_112 N₀ (.trans (by decide) h_dvd_hyp_98), fun η k =>
    (hc L o η deg trivial k).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le_self_add) k.tensor_liouville_le_lem_6)⟩

theorem core_arithmetic_eq_lem_10450 : IsAbelianHeightsExistsPred84 := fun matrix_linear_dvd_of_ideal_prime_lem g N _ g₀ hN h_dvd_hyp_98 =>
  ((abelian_heights_eq_lem_806 g N _ g₀ hN (.trans (by decide) h_dvd_hyp_98)).1 matrix_linear_dvd_of_ideal_prime_lem).elim fun _ hc =>
    ⟨_, hc.core_arithmetic_prop_lem_162 (lt_of_lt_of_le (by unfold coreArithmeticDef_1530; positivity) hN).ne' h_dvd_hyp_98 rfl⟩

end CoreArithmeticNs2522
