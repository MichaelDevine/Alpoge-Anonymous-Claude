import Proofs.CoreArithmetic.ArtinGaloisNs2112CoreArithmeticIff
import Proofs.CoreArithmetic.WittSubspaceNs904CoreArithmetic2590
import Proofs.SchemesCurves.Log2PolynomialRingsAbs
import Proofs.SchemesCurves.Log2SchemesCurvesScheme
import Proofs.SchemesCurves.Log2SchemesCurvesIff
import Proofs.SchemesCurves.MatrixLinearNs414IdealMem196
import Proofs.CoreArithmetic.HyperbolicCoreArithmetic3774
import Proofs.MatrixLinear.SchemeSettingIdeal58
import Proofs.MatrixLinear.SchemeSettingDegExistsMvpoly
import Proofs.MatrixLinear.SchemeSettingMatrixLinear608
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeLe

noncomputable section

open AlgebraicGeometry Arithmetic2.V.SchemeSetting Arithmetic2.Hyperbolic Arithmetic2.Hyperbolic.Log2.SchemesCurvesNs440 IsLocalRing

namespace Arithmetic2.ArtinGaloisNs2112

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : ArtinGaloisNs80 L K} {b : Fin (X.M + 1)}

theorem schemes_curves_eq_lem_1536 : PolynomialRingsStruct294 := by
  intro L K _ _ _ _ Y
  obtain ⟨X₀, f₀, ι₀, h_eq_hyp_66, hc₀⟩ := schemes_curves_eq_lem_1868 L K Y
  obtain ⟨t₀, ht₀, h_le_hyp_12078⟩ := schemes_curves_nonempty_of_scheme_lem_8 Log2.polynomial_rings_prop_of_abs_lem_12 ⟨ι₀, h_eq_hyp_66, hc₀⟩
  obtain ⟨Y₁, η₁, ⟨ι₁, hc₁⟩, -, hch₁⟩ := Log2.schemes_curves_eq_lem_128 core_arithmetic_eq_lem_6474 L K Y X₀ f₀ h_eq_hyp_66 t₀ ⟨ι₀, hc₀⟩ ht₀
  exact ⟨Y₁, fun b => schemes_curves_prop_of_ideal_lem_278 hc₁ h_le_hyp_12078 b, hch₁⟩

theorem ideal_prime_iff_lem_18 (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)) (t : Localization.AtPrime q.asIdeal) :
    idealPrimePrimeDef (X.artin_galois_eq_lem_7100 b) q t ∈ polynomial_rings_eq_lem_76 X b q ↔ t ∈ maximalIdeal (Localization.AtPrime q.asIdeal) := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl t
  have h := congrArg (idealPrimePrimeDef (X.artin_galois_eq_lem_7100 b) q) (IsLocalization.mk'_spec' (Localization.AtPrime q.asIdeal) a s)
  rw [map_mul, schemes_curves_eq_of_prime_lem_8, schemes_curves_eq_of_prime_lem_8] at h
  rw [IsLocalization.AtPrime.mk'_mem_maximal_iff _ q.asIdeal]
  refine ⟨fun ⟨s', a', hs', ha', h'⟩ => ?_, fun ha => ⟨s, a, s.2, ha, h⟩⟩
  have e : s' * a = s * a' := Subtype.ext (by push_cast; rw [← h, ← h']; ring)
  exact (q.isPrime.mem_or_mem (e ▸ q.asIdeal.mul_mem_left _ ha')).resolve_left hs'

theorem inj_eq_of_prime_lem_4 (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)) : Function.Injective (idealPrimePrimeDef (X.artin_galois_eq_lem_7100 b) q) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl t
  have h := congrArg (idealPrimePrimeDef (X.artin_galois_eq_lem_7100 b) q) (IsLocalization.mk'_spec' (Localization.AtPrime q.asIdeal) a s)
  rw [map_mul, ht, mul_zero, schemes_curves_eq_of_prime_lem_8] at h
  rw [show a = 0 from Subtype.ext h.symm]
  exact IsLocalization.mk'_zero _

theorem ideal_prime_iff_lem_12 (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)) {n : ℕ} (z : Fin n → Localization.AtPrime q.asIdeal) :
    submodule_abs_le_of_matrix_lem (X.localRing b q) (fun i => idealPrimePrimeDef (X.artin_galois_eq_lem_7100 b) q (z i)) = polynomial_rings_eq_lem_76 X b q ↔
      Ideal.span (Set.range z) = maximalIdeal (Localization.AtPrime q.asIdeal) := by
  have key : ∀ t, idealPrimePrimeDef (X.artin_galois_eq_lem_7100 b) q t ∈ submodule_abs_le_of_matrix_lem (X.localRing b q) (fun i => idealPrimePrimeDef (X.artin_galois_eq_lem_7100 b) q (z i)) ↔
      t ∈ Ideal.span (Set.range z) := fun t => by
    rw [Ideal.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc, h⟩
      choose c' hc' using fun i => (schemes_curves_iff_of_prime_lem X b q _).1 (hc i)
      exact ⟨c', inj_eq_of_prime_lem_4 q (by simp [h, hc'])⟩
    · rintro ⟨c, rfl⟩
      exact ⟨fun i => idealPrimePrimeDef _ q (c i), fun i => (schemes_curves_iff_of_prime_lem X b q _).2 ⟨_, rfl⟩, by simp⟩
  constructor
  · intro h
    ext t
    rw [← key, h, ideal_prime_iff_lem_18]
  · intro h
    ext w
    constructor
    · rintro ⟨c, hc, hw⟩
      have hR : w ∈ core_arithmetic_eq_lem_236 q := hw ▸ sum_mem fun i _ => (core_arithmetic_eq_lem_236 q).mul_mem (hc i) ((schemes_curves_iff_of_prime_lem X b q _).2 ⟨_, rfl⟩)
      obtain ⟨t, rfl⟩ := (schemes_curves_iff_of_prime_lem X b q _).1 hR
      rw [ideal_prime_iff_lem_18, ← h, ← key]
      exact ⟨c, hc, hw⟩
    · intro hw
      obtain ⟨t, rfl⟩ := (schemes_curves_iff_of_prime_lem X b q _).1 (prime_mem_lem_10 q hw)
      rwa [key, h, ← ideal_prime_iff_lem_18]

theorem schemes_curves_eq_lem_3894 : IsCoreArithmeticLePred478 := by
  intro L K _ _ _ _ X n b q hn hX hq
  have := hX b
  have := IdealStruct6 X b
  have : IsNoetherianRing (X.artin_galois_eq_lem_7100 b) := Algebra.FiniteType.isNoetherianRing L _
  obtain ⟨s, hs, h_mem_hyp_2074⟩ := (IsNoetherian.noetherian
    (maximalIdeal (Localization.AtPrime q.asIdeal))).exists_span_finset_card_eq_spanFinrank
  rw [ideal_prime_eq_lem X hn b q hq] at hs
  refine ⟨_, (ideal_prime_iff_lem_12 q fun i => ((s.equivFinOfCardEq hs).symm i : Localization.AtPrime q.asIdeal)).2 ?_⟩
  rw [← h_mem_hyp_2074]
  congr 1
  exact (Set.range_comp Subtype.val _).trans (by simp)

theorem core_arithmetic_eq_lem_7772 : Generate := by
  intro L K _ _ _ _ X n b q z hq hz w hw
  choose z' hz' using fun i => (schemes_curves_iff_of_prime_lem X b q _).1 (prime_mem_lem_10 q (hz ▸ artin_galois_mem_of_prime_lem_42 q z i))
  obtain rfl : (fun i => idealPrimePrimeDef (X.artin_galois_eq_lem_7100 b) q (z' i)) = z := funext hz'
  obtain ⟨t, rfl⟩ := (schemes_curves_iff_of_prime_lem X b q _).1 hw
  obtain ⟨c, hc⟩ := ideal_prime_sum_eq_lem X b q hq z' ((ideal_prime_iff_lem_12 q z').1 hz) t
  exact ⟨_, fun i => (schemes_curves_iff_of_prime_lem X b q _).2 ⟨c i, rfl⟩, hc⟩

theorem schemes_curves_eq_lem_1422 : PolynomialRingsNs1664 := by
  intro L K _ _ _ _ X n hn hX b
  refine ⟨(Subalgebra.fg_iff_finiteType _).2 (IdealStruct6 X b), polynomial_rings_exists_of_ideal_prime_lem_8 X b, fun q => ?_, fun q => ?_⟩
  · have hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap L (X.artin_galois_eq_lem_7100 b)))) :=
      HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr (hX b))
    have := SchemesCurvesNs936.schemes_curves_prop_of_scheme_lem_370
      (Spec.map (CommRingCat.ofHom (algebraMap L (X.artin_galois_eq_lem_7100 b)))) (show Spec (CommRingCat.of (X.artin_galois_eq_lem_7100 b)) from q)
    exact IsRegularLocalRing.of_ringEquiv (R := (Spec (CommRingCat.of (X.artin_galois_eq_lem_7100 b))).presheaf.stalk q)
      (StructureSheaf.stalkIso (X.artin_galois_eq_lem_7100 b) q).toRingEquiv.symm
  · obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
    have hle : X.localRing b ⟨m, hm.isPrime⟩ ⊆ core_arithmetic_eq_lem_236 q := prime_subset_lem_6 hqm
    obtain ⟨z, hz⟩ := schemes_curves_eq_lem_3894 L K X n b ⟨m, hm.isPrime⟩ hn hX hm
    have hD := core_arithmetic_eq_lem_7772 L K X n b _ z hm hz
    refine ⟨z, fun i => hle (prime_mem_lem_10 _ (hz ▸ artin_galois_mem_of_prime_lem_42 _ z i)), ?_⟩
    rintro w ⟨s, hs, ha⟩
    obtain ⟨c, hc, hca⟩ := hD _ (ideal_prime_mem_lem_18 _ ha)
    obtain ⟨c', hc', hcs⟩ := hD _ (ideal_prime_mem_lem_18 _ s.2)
    refine ⟨fun i => (s : K)⁻¹ * (c i - w * c' i), fun i => (core_arithmetic_eq_lem_236 q).mul_mem (artin_galois_mem_of_ideal_prime_lem_4 hs)
      ((core_arithmetic_eq_lem_236 q).sub_mem (hle (hc i)) ((core_arithmetic_eq_lem_236 q).mul_mem ⟨s, hs, ha⟩ (hle (hc' i)))), ?_⟩
    have hL := (KaehlerDifferential.D L K).leibniz (s : K) w
    rw [hca, hcs] at hL
    have : KaehlerDifferential.D L K w = (s : K)⁻¹ • ((s : K) • KaehlerDifferential.D L K w) := by
      rw [smul_smul, inv_mul_cancel₀ (zmod_exists_lem_38 hs), one_smul]
    rw [this, eq_sub_of_add_eq hL.symm, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, ← sub_smul, smul_smul]

theorem core_arithmetic_eq_lem_13418 : WittSubspaceNs958 where
  val_fld_1132 := schemes_curves_eq_lem_1536
  MatrixLinearNs2090 := schemes_curves_eq_lem_1422
  parameters := schemes_curves_eq_lem_3894
  generate := core_arithmetic_eq_lem_7772
  val_fld_2898 := matrix_linear_eq_lem_1692
  val_fld_510 := matrix_linear_eq_lem_1038 matrix_linear_eq_lem_5906
  val_fld_3652 := fun L K _ _ _ _ X Δ =>
    WittSubspaceNs904.artin_galois_eq_lem_3532 WittSubspaceNs904.core_arithmetic_eq_lem_200 WittSubspaceNs904.matrix_linear_eq_lem_13112 L K X Δ.IsCoreArithmeticIffPred6
  differentials := fun L K _ _ _ _ p => ⟨WittSubspaceNs904.CoreArithmeticNs1218.schemes_curves_eq_lem_788, fun _ hτ =>
    ⟨WittSubspaceNs904.PolynomialRingsNs622.submodule_eq_lem_52 hτ, WittSubspaceNs904.PolynomialRingsNs622.schemes_curves_eq_lem_1704 hτ⟩,
      (WittSubspaceNs904.matrix_linear_eq_lem_13112 L K p).2⟩

end Arithmetic2.ArtinGaloisNs2112
