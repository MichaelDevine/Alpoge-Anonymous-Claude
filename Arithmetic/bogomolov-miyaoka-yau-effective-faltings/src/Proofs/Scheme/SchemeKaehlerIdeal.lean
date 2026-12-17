import Proofs.General.AuxLemmas851
import Proofs.General.AuxLemmas319
import Proofs.Scheme.SchemeSheafIdeal5
import Proofs.Scheme.SchemeMod
import Proofs.Scheme.SchemeSheafKaehlerIff
import Proofs.Scheme.SchemeSubmoduleLinearMapMem
import Proofs.Ideal.IdealFinsetCard
import Proofs.Submodule.SubmoduleIdealLocalRing7
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleNeZero3
import Proofs.Submodule.SubmoduleIdealLocalRing6
import Reductions.Scheme.SchemeSheafMvpolyLe

noncomputable section

open AlgebraicGeometry aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs5459 aux_sym_5167.AuxNs5459.AuxNs376.AuxNs3109 IsLocalRing

namespace aux_sym_5167.AuxNs4562

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : AuxNs400 L K} {b : Fin (X.M + 1)}

theorem aux_lem_12536 : auxDef_9117 := by
  intro L K _ _ _ _ Y
  obtain ⟨X₀, f₀, ι₀, h_step_565, hc₀⟩ := aux_lem_15187 L K Y
  obtain ⟨t₀, ht₀, h_step_43443⟩ := exists_of_scheme_lem_5 AuxNs376.aux_lem_6830 ⟨ι₀, h_step_565, hc₀⟩
  obtain ⟨Y₁, η₁, ⟨ι₁, hc₁⟩, -, hch₁⟩ := AuxNs376.aux_lem_1282 aux_lem_8391 L K Y X₀ f₀ h_step_565 t₀ ⟨ι₀, hc₀⟩ ht₀
  exact ⟨Y₁, fun b => aux_lem_24680 hc₁ h_step_43443 b, hch₁⟩

theorem localization_iff_lem (q : PrimeSpectrum (X.aux_sym_7565 b)) (t : Localization.AtPrime q.asIdeal) :
    localizationRingHomSubalgebraDef (X.aux_sym_7565 b) q t ∈ aux_decl_313 X b q ↔ t ∈ maximalIdeal (Localization.AtPrime q.asIdeal) := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl t
  have h := congrArg (localizationRingHomSubalgebraDef (X.aux_sym_7565 b) q) (IsLocalization.mk'_spec' (Localization.AtPrime q.asIdeal) a s)
  rw [map_mul, alg_hom_eq_of_subalgebra_lem_5, alg_hom_eq_of_subalgebra_lem_5] at h
  rw [IsLocalization.AtPrime.mk'_mem_maximal_iff _ q.asIdeal]
  refine ⟨fun ⟨s', a', hs', ha', h'⟩ => ?_, fun ha => ⟨s, a, s.2, ha, h⟩⟩
  have e : s' * a = s * a' := Subtype.ext (by push_cast; rw [← h, ← h']; ring)
  exact (q.isPrime.mem_or_mem (e ▸ q.asIdeal.mul_mem_left _ ha')).resolve_left hs'

theorem aux_injective_lem_387 (q : PrimeSpectrum (X.aux_sym_7565 b)) : Function.Injective (localizationRingHomSubalgebraDef (X.aux_sym_7565 b) q) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl t
  have h := congrArg (localizationRingHomSubalgebraDef (X.aux_sym_7565 b) q) (IsLocalization.mk'_spec' (Localization.AtPrime q.asIdeal) a s)
  rw [map_mul, ht, mul_zero, alg_hom_eq_of_subalgebra_lem_5] at h
  rw [show a = 0 from Subtype.ext h.symm]
  exact IsLocalization.mk'_zero _

theorem ideal_localization_iff_lem (q : PrimeSpectrum (X.aux_sym_7565 b)) {n : ℕ} (z : Fin n → Localization.AtPrime q.asIdeal) :
    aux_decl_369 (X.aux_sym_5398 b q) (fun i => localizationRingHomSubalgebraDef (X.aux_sym_7565 b) q (z i)) = aux_decl_313 X b q ↔
      Ideal.span (Set.range z) = maximalIdeal (Localization.AtPrime q.asIdeal) := by
  have key : ∀ t, localizationRingHomSubalgebraDef (X.aux_sym_7565 b) q t ∈ aux_decl_369 (X.aux_sym_5398 b q) (fun i => localizationRingHomSubalgebraDef (X.aux_sym_7565 b) q (z i)) ↔
      t ∈ Ideal.span (Set.range z) := fun t => by
    rw [Ideal.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc, h⟩
      choose c' hc' using fun i => (aux_iff_lem_2058 X b q _).1 (hc i)
      exact ⟨c', aux_injective_lem_387 q (by simp [h, hc'])⟩
    · rintro ⟨c, rfl⟩
      exact ⟨fun i => localizationRingHomSubalgebraDef _ q (c i), fun i => (aux_iff_lem_2058 X b q _).2 ⟨_, rfl⟩, by simp⟩
  constructor
  · intro h
    ext t
    rw [← key, h, localization_iff_lem]
  · intro h
    ext w
    constructor
    · rintro ⟨c, hc, hw⟩
      have hR : w ∈ aux_decl_367 q := hw ▸ sum_mem fun i _ => (aux_decl_367 q).mul_mem (hc i) ((aux_iff_lem_2058 X b q _).2 ⟨_, rfl⟩)
      obtain ⟨t, rfl⟩ := (aux_iff_lem_2058 X b q _).1 hR
      rw [localization_iff_lem, ← h, ← key]
      exact ⟨c, hc, hw⟩
    · intro hw
      obtain ⟨t, rfl⟩ := (aux_iff_lem_2058 X b q _).1 (aux_subset_lem_78 q hw)
      rwa [key, h, ← localization_iff_lem]

theorem aux_lem_31917 : auxDef_13270 := by
  intro L K _ _ _ _ X n b q hn hX hq
  have := hX b
  have := aux_lem_1983 X b
  have : IsNoetherianRing (X.aux_sym_7565 b) := Algebra.FiniteType.isNoetherianRing L _
  obtain ⟨s, hs, h_step_26873⟩ := (IsNoetherian.noetherian
    (maximalIdeal (Localization.AtPrime q.asIdeal))).exists_span_finset_card_eq_spanFinrank
  rw [local_ring_localization_eq_lem X hn b q hq] at hs
  refine ⟨_, (ideal_localization_iff_lem q fun i => ((s.equivFinOfCardEq hs).symm i : Localization.AtPrime q.asIdeal)).2 ?_⟩
  rw [← h_step_26873]
  congr 1
  exact (Set.range_comp Subtype.val _).trans (by simp)

theorem aux_lem_10005 : auxDef_5462 := by
  intro L K _ _ _ _ X n b q z hq hz w hw
  choose z' hz' using fun i => (aux_iff_lem_2058 X b q _).1 (aux_subset_lem_78 q (hz ▸ aux_mem_lem_1708 q z i))
  obtain rfl : (fun i => localizationRingHomSubalgebraDef (X.aux_sym_7565 b) q (z' i)) = z := funext hz'
  obtain ⟨t, rfl⟩ := (aux_iff_lem_2058 X b q _).1 hw
  obtain ⟨c, hc⟩ := kaehler_localization_exists_of_ideal_lem X b q hq z' ((ideal_localization_iff_lem q z').1 hz) t
  exact ⟨_, fun i => (aux_iff_lem_2058 X b q _).2 ⟨c i, rfl⟩, hc⟩

theorem aux_lem_11558 : aux_sym_7744 := by
  intro L K _ _ _ _ X n hn hX b
  refine ⟨(Subalgebra.fg_iff_finiteType _).2 (aux_lem_1983 X b), aux_lem_33464 X b, fun q => ?_, fun q => ?_⟩
  · have hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap L (X.aux_sym_7565 b)))) :=
      HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr (hX b))
    have := AuxNs6572.of_scheme_lem_216
      (Spec.map (CommRingCat.ofHom (algebraMap L (X.aux_sym_7565 b)))) (show Spec (CommRingCat.of (X.aux_sym_7565 b)) from q)
    exact IsRegularLocalRing.of_ringEquiv (R := (Spec (CommRingCat.of (X.aux_sym_7565 b))).presheaf.stalk q)
      (StructureSheaf.stalkIso (X.aux_sym_7565 b) q).toRingEquiv.symm
  · obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
    have hle : X.aux_sym_5398 b ⟨m, hm.isPrime⟩ ⊆ aux_decl_367 q := aux_subset_lem_173 hqm
    obtain ⟨z, hz⟩ := aux_lem_31917 L K X n b ⟨m, hm.isPrime⟩ hn hX hm
    have hD := aux_lem_10005 L K X n b _ z hm hz
    refine ⟨z, fun i => hle (aux_subset_lem_78 _ (hz ▸ aux_mem_lem_1708 _ z i)), ?_⟩
    rintro w ⟨s, hs, ha⟩
    obtain ⟨c, hc, hca⟩ := hD _ (aux_mem_lem_2205 _ ha)
    obtain ⟨c', hc', hcs⟩ := hD _ (aux_mem_lem_2205 _ s.2)
    refine ⟨fun i => (s : K)⁻¹ * (c i - w * c' i), fun i => (aux_decl_367 q).mul_mem (aux_mem_lem_290 hs)
      ((aux_decl_367 q).sub_mem (hle (hc i)) ((aux_decl_367 q).mul_mem ⟨s, hs, ha⟩ (hle (hc' i)))), ?_⟩
    have hL := (KaehlerDifferential.D L K).leibniz (s : K) w
    rw [hca, hcs] at hL
    have : KaehlerDifferential.D L K w = (s : K)⁻¹ • ((s : K) • KaehlerDifferential.D L K w) := by
      rw [smul_smul, inv_mul_cancel₀ (aux_ne_zero_lem_578 hs), one_smul]
    rw [this, eq_sub_of_add_eq hL.symm, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, ← sub_smul, smul_smul]

theorem aux_sym_5867 : AuxStruct276 where
  aux_sym_2155 := aux_lem_12536
  AuxNs5108 := aux_lem_11558
  parameters := aux_lem_31917
  generate := aux_lem_10005
  fld_1294 := aux_lem_4115
  fld_238 := aux_lem_2518 aux_lem_13952
  fld_1615 := fun L K _ _ _ _ X Δ =>
    AuxNs5216.aux_lem_11497 AuxNs5216.aux_lem_418 AuxNs5216.aux_lem_31142 L K X Δ.auxDef_187
  differentials := fun L K _ _ _ _ p => ⟨AuxNs5216.AuxNs2191.derivation_eq_lem_12, fun _ hτ =>
    ⟨AuxNs5216.AuxNs1933.submodule_eq_lem_6 hτ, AuxNs5216.AuxNs1933.aux_eq_lem_6866 hτ⟩,
      (AuxNs5216.aux_lem_31142 L K p).2⟩

end aux_sym_5167.AuxNs4562
