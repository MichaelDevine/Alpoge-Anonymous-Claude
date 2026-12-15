module
public import Proofs.WittSubspace.CurveReductionWittSubspace332
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart5
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs3080
public import Proofs.ArtinGalois.CurveReductionArtinGalois2456

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

theorem SchemesCurvesNs262.artin_galois_prop_of_prime_spectrum_lem_16 {g d c : ℕ} {X : SchemesCurvesNs262 g d} (hX : X.IsIdealLePred8 c)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) : ArtinGaloisNs1268 (X.place l hl).matrixLinearDef_232 c := by
  intro i hi hic h0
  have zmodDef_48 : ∀ a : X.F, a ≠ 0 → l.valuation X.F a = 1 → (X.place l hl).reduction.artinGaloisDef_2 (algebraMap X.F X.L a) = 1 := by
    intro a ha core_arithmetic_eq_lem_15176
    have hmem : algebraMap X.F X.L a ∈ (X.place l hl).reduction.W := ((X.place l hl).liesOver a).2 core_arithmetic_eq_lem_15176.le
    have hinv : algebraMap X.F X.L a⁻¹ ∈ (X.place l hl).reduction.W :=
      ((X.place l hl).liesOver a⁻¹).2 (by rw [map_inv₀, core_arithmetic_eq_lem_15176, inv_one])
    have hu : IsUnit (⟨algebraMap X.F X.L a, hmem⟩ : (X.place l hl).reduction.W) :=
      isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp; exact mul_inv_cancel₀ ((_root_.map_ne_zero _).2 ha))⟩
    exact ((X.place l hl).reduction.W.valuation_eq_one_iff _).1 hu
  have core_arithmetic_eq_lem_15176 : l.valuation X.F (i : X.F) = 1 := by
    have := (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := X.F) (v := l)).2 (hX l hl i hi hic)
    simpa using this
  have h1 := zmodDef_48 (i : X.F) (Nat.cast_ne_zero.2 hi.ne') core_arithmetic_eq_lem_15176
  rw [map_natCast, ← MatrixLinearNs112.polynomial_rings_iff_of_val_lem_4] at h1
  apply h1
  have hn : (X.place l hl).reduction.combinatoricsGraphDef_30 (i : X.L) = i := by
    have h := (X.place l hl).reduction.artin_galois_eq_zero_lem_502 (i : (X.place l hl).reduction.W)
    rw [map_natCast] at h
    simpa using h
  rw [hn, ← map_natCast (algebraMap (X.place l hl).matrixLinearDef_232 (X.place l hl).val_fld_3638), h0, map_zero]

theorem SchemesCurvesNs262.artin_galois_prop_of_prime_spectrum_lem_10 {g d : ℕ} {X : SchemesCurvesNs262 g d} {J : ℝ}
    {e : Fin (abelianHeightsDef_646 g d) → X.K} (he : X.CoreArithmeticNs26 J e) {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)
    {la : CoreArithmeticNs2422 g d} {IsNatDegLePred24 : (X.place l hl).matrixLinearDef_232[X][Y]}
    (hG : ArtinGaloisNs2528 (((4 : ℕ) : ℤ) • submoduleSuppDef (X.place l hl).matrixLinearDef_232
      ((X.place l hl).reduction.combinatoricsGraphDef_30 (algebraMap X.K X.L (X.place l hl).coord)))
      (artinGaloisDef_1340 (fun a => (X.place l hl).reduction.combinatoricsGraphDef_30
        (algebraMap X.K X.L (e a / matrixLinearDef_196 X.F X.x (X.place l hl).coord ^ 4))) la) IsNatDegLePred24) :
    ∃ G, X.PolynomialRingsNs2092 e la G := by
  classical
  have hx := X.transcendental
  have hz := (X.place l hl).isPrimitive
  have h_step_hyp_58940 := (X.place l hl).good.core_arithmetic_prop_lem_38
  obtain ⟨sp, mvpoly_poly_submodule_exists_lem_6⟩ := h_step_hyp_58940.artin_galois_exists_lem_100
  have hD : matrixLinearDef_196 X.F X.x (X.place l hl).coord ≠ 0 := MatrixLinearNs112.ArtinGaloisNs92.matrix_linear_ne_zero_lem_466 hx hz
  have h_step_hyp_7254 : ∀ a, e a ∈ X.SchemesCurvesStruct118 4 := fun a => he.span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
  have h_mem_hyp_3708 : ∀ a, e a ∈ X.submodule_eq_lem_8 l hl 4 := fun a => by
    rw [← he.prop_fld_2080 l hl]
    exact ⟨Pi.single a 1, fun b => by by_cases h : b = a <;> simp [h], by
      simp [Pi.single_apply]⟩
  have h_step_hyp_45142 : ∀ a, algebraMap X.K X.L (e a / matrixLinearDef_196 X.F X.x (X.place l hl).coord ^ 4) ∈
      (X.place l hl).reduction.W := fun a =>
    (show (X.place l hl).reduction.ArtinGaloisNs3080 X.F X.x (X.place l hl).coord 4 (e a) from h_mem_hyp_3708 a).mem
  have h_step_hyp_2412 : ∀ i, artinGaloisDef_1340 e la i ∈ X.SchemesCurvesStruct118 4 := fun i => by
    simp only [artinGaloisDef_1340, submoduleSumDef]
    exact Submodule.sum_mem _ fun a _ => by rw [← nsmul_eq_mul]; exact nsmul_mem (h_step_hyp_7254 a) _
  set s : Fin 3 → X.K := fun i => artinGaloisDef_1340 e la i / matrixLinearDef_196 X.F X.x (X.place l hl).coord ^ 4 with hs
  have h_step_hyp_25876 : ∀ i, algebraMap X.K X.L (s i) =
      submoduleSumDef (fun a => algebraMap X.K X.L (e a / matrixLinearDef_196 X.F X.x (X.place l hl).coord ^ 4)) (la i) := fun i => by
    simp only [hs, artinGaloisDef_1340, submoduleSumDef, Finset.sum_div, mul_div_assoc, map_sum, map_mul, map_natCast]
  have h_step_hyp_13802 : ∀ i, algebraMap X.K X.L (s i) ∈ (X.place l hl).reduction.W := fun i => by
    rw [h_step_hyp_25876]; exact (MatrixLinearNs112.artin_galois_mem_lem_1318 h_step_hyp_45142 _).1
  have hsL : ∀ i, algebraMap X.K X.L (s i) ∈
      matrixDef_200 (((4 : ℕ) : ℤ) • submoduleSuppDef X.convex_measure_eq_lem_122 (algebraMap X.K X.L (X.place l hl).coord)) := fun i =>
    (MatrixLinearNs112.artin_galois_iff_lem_844 (k := X.convex_measure_eq_lem_122) (L := X.L) hx
      (MatrixLinearNs112.ArtinGaloisNs92.artin_galois_ne_zero_lem_836 X.F hz) (n := 4)).2 (h_step_hyp_2412 i)
  have hres : (fun i => (X.place l hl).reduction.combinatoricsGraphDef_30 (algebraMap X.K X.L (s i))) =
      artinGaloisDef_1340 (fun a => (X.place l hl).reduction.combinatoricsGraphDef_30
        (algebraMap X.K X.L (e a / matrixLinearDef_196 X.F X.x (X.place l hl).coord ^ 4))) la := funext fun i => by
    rw [h_step_hyp_25876, (MatrixLinearNs112.artin_galois_mem_lem_1318 h_step_hyp_45142 _).2]
    rfl
  have hA : (((4 : ℕ) : ℤ) • submoduleSuppDef X.convex_measure_eq_lem_122 (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp =
      ((4 : ℕ) : ℤ) • submoduleSuppDef (X.place l hl).matrixLinearDef_232
        ((X.place l hl).reduction.combinatoricsGraphDef_30 (algebraMap X.K X.L (X.place l hl).coord)) := by
    rw [Finsupp.mapDomain_smul, mvpoly_poly_submodule_exists_lem_6.artin_galois_eq_lem_8582 h_step_hyp_58940 hz]
  have hc : ArtinGaloisNs2528 ((((4 : ℕ) : ℤ) • submoduleSuppDef X.convex_measure_eq_lem_122 (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp)
      (fun i => (X.place l hl).reduction.combinatoricsGraphDef_30 (algebraMap X.K X.L (s i))) IsNatDegLePred24 := by
    rw [hA, hres]
    exact hG
  obtain ⟨G₀, hG₀, -⟩ := mvpoly_poly_submodule_exists_lem_6.coeff_mem_lem_32 X.F hsL h_step_hyp_13802 hc
  have hxs := artin_galois_eq_lem_8542 X.convex_measure_eq_lem_122 X.L hx
  have hw : algebraMap X.K X.L (matrixLinearDef_196 X.F X.x (X.place l hl).coord) ≠ 0 :=
    (_root_.map_ne_zero _).2 hD
  obtain ⟨hm, -, -⟩ := hG₀.core_arithmetic_eq_lem_72 (pow_ne_zero 4 hw)
  have log_height_le_lem_26 : ((4 : ℕ) : ℤ) • submoduleSuppDef X.convex_measure_eq_lem_122 (algebraMap X.K X.L (X.place l hl).coord) -
      val_iff_lem_160 X.convex_measure_eq_lem_122 (algebraMap X.K X.L (matrixLinearDef_196 X.F X.x (X.place l hl).coord) ^ 4) = X.abelian_heights_exists_lem_138 := by
    rw [SchemesCurvesNs262.abelian_heights_exists_lem_138, artin_galois_eq_lem_1198 hxs hz.isSeparating, ← artin_galois_eq_lem_6052 X.convex_measure_eq_lem_122 X.L hx,
      ← zpow_natCast, artin_galois_iff_lem_230]
    simp only [smul_add, Nat.cast_ofNat]
    abel
  have h_eq_hyp_9734 : (fun j => algebraMap X.K X.L (s j) * algebraMap X.K X.L (matrixLinearDef_196 X.F X.x (X.place l hl).coord) ^ 4) =
      artinGaloisDef_1340 (fun a => algebraMap X.K X.L (e a)) la := funext fun j => by
    rw [← SchemesCurvesNs262.matrix_linear_eq_lem_10370, hs, ← map_pow (algebraMap X.K X.L), ← map_mul (algebraMap X.K X.L),
      div_mul_cancel₀ _ (pow_ne_zero 4 hD)]
  rw [log_height_le_lem_26, h_eq_hyp_9734] at hm
  obtain ⟨G, -, hG'⟩ := SchemesCurvesNs262.artin_galois_exists_lem_202 hm
  exact ⟨G, hG'⟩

end Arithmetic2.CurveReduction
