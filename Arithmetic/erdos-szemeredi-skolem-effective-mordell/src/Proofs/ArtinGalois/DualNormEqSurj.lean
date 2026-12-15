module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open NumberField Module Neron MeasureTheory
open scoped NNReal ENNReal

namespace ArtinGaloisNs2320

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]

theorem norm_eq_of_surj_coeff_lem (hs : Function.Surjective (algebraMap K F)) (m : AbelianHeightsNs168 K F 0) {b : K}
    (hb : (m.coeff : F) = algebraMap K F b) (s : K →+* ℂ) : m.IsCoeffNormSumEqPred s = (‖s b‖₊ : ℝ≥0∞) ^ 2 := by
  have hbij : Function.Bijective (algebraMap K m.ring) := by
    refine ⟨(algebraMap K m.ring).injective, fun r => ?_⟩
    obtain ⟨c, hc⟩ := hs r
    exact ⟨c, Subtype.ext hc⟩
  let e := RingEquiv.ofBijective (algebraMap K m.ring) hbij
  have he : e.symm m.coeff = b := by
    rw [RingEquiv.symm_apply_eq]
    apply Subtype.ext
    simp [e, hb]
  let φ₀ : m.ring →+* ℂ := s.comp e.symm.toRingHom
  have hφ₀ : φ₀.comp (algebraMap K m.ring) = s := by
    ext c
    have : e.symm (algebraMap K m.ring c) = c := e.symm_apply_apply c
    simp [φ₀, this]
  have huniq : ∀ φ : m.ring →+* ℂ, φ.comp (algebraMap K m.ring) = s → φ = φ₀ := by
    intro φ hφ
    ext r
    obtain ⟨c, rfl⟩ := hbij.2 r
    rw [← RingHom.comp_apply, hφ, ← RingHom.comp_apply, hφ₀]
  have zmodDef_48 : ∀ z : Fin 0 → ℂ, (∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap K m.ring) = s ∧
      ∀ j, φ (m.coord j) = z j}, (‖φ.1 m.coeff‖₊ : ℝ≥0∞) ^ 2) = (‖s b‖₊ : ℝ≥0∞) ^ 2 := by
    intro z
    rw [tsum_eq_single ⟨φ₀, hφ₀, fun j => j.elim0⟩]
    · simp [φ₀, he]
    · intro φ hφ
      exact absurd (Subtype.ext (huniq φ.1 φ.2.1)) hφ
  unfold AbelianHeightsNs168.IsCoeffNormSumEqPred
  simp only [zmodDef_48]
  rw [lintegral_const, volume_pi, Measure.pi_univ]
  simp

theorem artin_galois_eq_of_surj_lem_8 (hL : ArtinGaloisNs1014) (hs : Function.Surjective (algebraMap K F)) :
    ∃ m : AbelianHeightsNs168 K F 0, m.Regular2 ∧ ∀ m' : AbelianHeightsNs168 K F 0,
      m'.Regular2 ↔ ∃ a : K, m'.primeSpectrumCoeffDef K F = algebraMap K F a • m.primeSpectrumCoeffDef K F := by
  have hbasis : LinearRecurrenceNs4 K (Fin.elim0 : Fin 0 → F) := by
    refine ⟨algebraicIndependent_empty_type, ⟨⟨{1}, eq_top_iff.2 fun y _ => ?_⟩⟩⟩
    obtain ⟨c, rfl⟩ := hs y
    have hy : algebraMap K F c ∈ IntermediateField.adjoin K (Set.range (Fin.elim0 : Fin 0 → F)) :=
      IntermediateField.algebraMap_mem _ c
    have : algebraMap K F c =
        (⟨_, hy⟩ : IntermediateField.adjoin K (Set.range (Fin.elim0 : Fin 0 → F))) • (1 : F) := by
      rw [Algebra.smul_def, mul_one]
      rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  obtain ⟨⟨m, matrix_eq_lem_588, -⟩, -⟩ := (hL K F 0).2 1 Fin.elim0 hbasis one_ne_zero
  have hm1 : (m.coeff : F) = algebraMap K F 1 := by rw [matrix_eq_lem_588, map_one]
  have sumDef_264 : ∀ n : AbelianHeightsNs168 K F 0,
      n.primeSpectrumCoeffDef K F = (n.coeff : F) • exteriorPower.ιMulti F 0 (Fin.elim0 : Fin 0 → Ω[F⁄K]) := by
    intro n
    simp only [AbelianHeightsNs168.primeSpectrumCoeffDef, Algebra.algebraMap_self, RingHom.id_apply]
    congr 2 <;> funext j <;> exact j.elim0
  have hreg : ∀ n : AbelianHeightsNs168 K F 0, n.Regular2 := by
    intro n s
    obtain ⟨b, hb⟩ := hs n.coeff
    have polynomial_rings_eq_lem_496 : b ≠ 0 := by
      rintro rfl
      exact n.coeff_ne_zero (by simpa using hb.symm)
    rw [norm_eq_of_surj_coeff_lem hs n hb.symm]
    exact ⟨ENNReal.pow_pos (ENNReal.coe_pos.2 (nnnorm_pos.2 ((map_ne_zero s).2 polynomial_rings_eq_lem_496))) 2,
      ENNReal.pow_lt_top ENNReal.coe_lt_top⟩
  refine ⟨m, hreg m, fun m' => ⟨fun _ => ?_, fun _ => hreg m'⟩⟩
  obtain ⟨b, hb⟩ := hs m'.coeff
  refine ⟨b, ?_⟩
  rw [sumDef_264, sumDef_264, hm1, ← hb, map_one, one_smul]

end ArtinGaloisNs2320

public theorem abs_eq_lem_1080 : IsCoreArithmeticEqPred2730 := by
  intro h_le_hyp_11758 h_finite_hyp_38 hN h_step_hyp_57186 R C IsConvexMeasureExistsPred82 K _ A
  refine ⟨(h_step_hyp_57186 K A).2, ?_⟩
  rcases Nat.eq_zero_or_pos A.dim with h0 | hg
  · have hs := ((h_step_hyp_57186 K A).1 h0).2
    rw [h0]
    exact ArtinGaloisNs2320.artin_galois_eq_of_surj_lem_8 h_le_hyp_11758 hs
  · obtain ⟨_, τ, μ, u, W, T, hμ, hτ, hW, hu, hzar, -⟩ := IsConvexMeasureExistsPred82 0 K A
    obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, h_step_hyp_62114, h_step_hyp_2080, h_step_hyp_19024, _c, hψ, mvpoly_poly_submodule_exists_lem_6, -⟩ :=
      hN A.dim μ 2 two_pos K A (algebraMap K ArtinGaloisStruct462) τ u W T hg hμ even_two hτ hW hu hzar
    exact h_finite_hyp_38 K A.SchemesCurvesStruct8 F (algebraMap K ArtinGaloisStruct462) ψ hψ A.dim φ₀ x₀ mvpoly_poly_submodule_exists_lem_6

end Arithmetic2.AbelianHeights.Dual
