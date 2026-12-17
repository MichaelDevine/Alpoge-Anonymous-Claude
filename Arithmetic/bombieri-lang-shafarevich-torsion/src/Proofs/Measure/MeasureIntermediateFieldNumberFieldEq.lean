module
public import Proofs.General.AuxLemmas259

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open NumberField Module AuxNs4886 MeasureTheory
open scoped NNReal ENNReal

namespace AuxNs5070

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]

theorem norm_ennreal_eq_of_ring_hom_lem (hs : Function.Surjective (algebraMap K F)) (m : AuxNs1953 K F 0) {b : K}
    (hb : (m.coeff : F) = algebraMap K F b) (s : K →+* ℂ) : m.integralRingHomAlgHomDef s = (‖s b‖₊ : ℝ≥0∞) ^ 2 := by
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
  have aux_sym_1515 : ∀ z : Fin 0 → ℂ, (∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap K m.ring) = s ∧
      ∀ j, φ (m.coord j) = z j}, (‖φ.1 m.coeff‖₊ : ℝ≥0∞) ^ 2) = (‖s b‖₊ : ℝ≥0∞) ^ 2 := by
    intro z
    rw [tsum_eq_single ⟨φ₀, hφ₀, fun j => j.elim0⟩]
    · simp [φ₀, he]
    · intro φ hφ
      exact absurd (Subtype.ext (huniq φ.1 φ.2.1)) hφ
  unfold AuxNs1953.integralRingHomAlgHomDef
  simp only [aux_sym_1515]
  rw [lintegral_const, volume_pi, Measure.pi_univ]
  simp

theorem alg_hom_iff_lem_5 (hL : AuxNs2346) (hs : Function.Surjective (algebraMap K F)) :
    ∃ m : AuxNs1953 K F 0, m.AuxNs315 ∧ ∀ m' : AuxNs1953 K F 0,
      m'.AuxNs315 ↔ ∃ a : K, m'.kaehlerAlgHomCoeffDef K F = algebraMap K F a • m.kaehlerAlgHomCoeffDef K F := by
  have hbasis : AuxNs146 K (Fin.elim0 : Fin 0 → F) := by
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
  obtain ⟨⟨m, aux_sym_2239, -⟩, -⟩ := (hL K F 0).2 1 Fin.elim0 hbasis one_ne_zero
  have hm1 : (m.coeff : F) = algebraMap K F 1 := by rw [aux_sym_2239, map_one]
  have aux_sym_4336 : ∀ n : AuxNs1953 K F 0,
      n.kaehlerAlgHomCoeffDef K F = (n.coeff : F) • exteriorPower.ιMulti F 0 (Fin.elim0 : Fin 0 → Ω[F⁄K]) := by
    intro n
    simp only [AuxNs1953.kaehlerAlgHomCoeffDef, Algebra.algebraMap_self, RingHom.id_apply]
    congr 2 <;> funext j <;> exact j.elim0
  have hreg : ∀ n : AuxNs1953 K F 0, n.AuxNs315 := by
    intro n s
    obtain ⟨b, hb⟩ := hs n.coeff
    have aux_sym_989 : b ≠ 0 := by
      rintro rfl
      exact n.coeff_ne_zero (by simpa using hb.symm)
    rw [norm_ennreal_eq_of_ring_hom_lem hs n hb.symm]
    exact ⟨ENNReal.pow_pos (ENNReal.coe_pos.2 (nnnorm_pos.2 ((map_ne_zero s).2 aux_sym_989))) 2,
      ENNReal.pow_lt_top ENNReal.coe_lt_top⟩
  refine ⟨m, hreg m, fun m' => ⟨fun _ => ?_, fun _ => hreg m'⟩⟩
  obtain ⟨b, hb⟩ := hs m'.coeff
  refine ⟨b, ?_⟩
  rw [aux_sym_4336, aux_sym_4336, hm1, ← hb, map_one, one_smul]

end AuxNs5070

public theorem aux_lem_23694 : auxDef_12627 := by
  intro h_step_42221 h_step_10328 hN h_step_50624 R C aux_sym_5944 K _ A
  refine ⟨(h_step_50624 K A).2, ?_⟩
  rcases Nat.eq_zero_or_pos A.dim with h0 | hg
  · have hs := ((h_step_50624 K A).1 h0).2
    rw [h0]
    exact AuxNs5070.alg_hom_iff_lem_5 h_step_42221 hs
  · obtain ⟨_, τ, μ, u, W, T, hμ, hτ, hW, hu, hzar, -⟩ := aux_sym_5944 0 K A
    obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, h_step_54985, h_step_1799, h_step_16825, _c, hψ, aux_sym_2720, -⟩ :=
      hN A.dim μ 2 two_pos K A (algebraMap K aux_sym_7787) τ u W T hg hμ even_two hτ hW hu hzar
    exact h_step_10328 K A.auxDef_212 F (algebraMap K aux_sym_7787) ψ hψ A.dim φ₀ x₀ aux_sym_2720

end aux_sym_5167.aux_sym_6953.Dual
