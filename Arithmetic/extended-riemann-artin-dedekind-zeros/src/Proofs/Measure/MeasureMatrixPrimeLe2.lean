module
public import Proofs.WittVector.MeasureWittMatrix11
public import Proofs.Measure.MeasureZmodPrime74
public import Proofs.Measure.MeasureMatrixDet30
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.Measure.MeasurableMeasureIntegrable85
public import Proofs.Measure.MeasureIntegralFilterLe4
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureSubmoduleLinIndepLe5
import Proofs.Submodule.SubmoduleLinearMapZmod19

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs2881.AuxNs5371
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))}
  {φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ) {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem nnreal_le_lem_24 (hUI : U ⊆ aux_decl_165 p) (μ : ℝ) : aux_sym_9676 U μ ≤ (p : ℝ≥0) := by
  unfold aux_sym_9676
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ, Real.toNNReal_le_iff_le_coe, NNReal.coe_natCast]
    have h := (hUI hμ).2
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  · simp [Set.indicator_apply, hμ]

omit [NeZero p] in
theorem of_nnreal_lem_346 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) (t : ℝ≥0) : aux_sym_9833.AuxNs5949 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun k => (hm k).const_smul t, ⟨t * B, fun k μ => ?_⟩, fun k μ => ?_, fun k hk => ?_⟩
  · show t • a k μ ≤ t * B
    rw [smul_eq_mul]
    exact mul_le_mul' le_rfl (hB k μ)
  · show t • a (k + 1) μ ≤ t • a k μ
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' le_rfl (hd k μ)
  · show t • a k = 0
    rw [hz k hk, _root_.smul_zero]

theorem aux_lem_27197 : AuxNs2909 fun ω (α : Fin (r + 1)) => aux_sym_2772 (p := p) (m := m) ι r α ω := by
  have h := aux_lem_18355 (ι := ι) (1 : aux_sym_2902 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p m) l) ω) =
      fun ω α => aux_sym_2772 (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [aux_sym_2772]
    rw [AuxNs1518.aux_lem_32901]
  rwa [e] at h

theorem aux_eq_zero_lem_1263 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) :
    (auxDef_3521 hφ (X := X) r).up.aux_sym_181 = 0 ∧ (auxDef_3521 hφ (X := X) r).aux_sym_9054.aux_sym_181 = 0 := by
  have hT : auxDef_3059 (m + 1) (auxDef_280 r (m + 1) (aux_sym_9676 U)) := by
    intro i
    have hb : aux_sym_9833.AuxNs5949 (m + 1) (aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U)) :=
      aux_sym_9833.Cone.aux_lem_15404 (measurable_real_toNNReal.indicator hU.measurableSet)
        ⟨p, nnreal_le_lem_24 hUI⟩ le_rfl
    show aux_sym_9833.AuxNs5949 (m + 1) ((r - (i : ℕ)) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U))
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0]
    exact of_nnreal_lem_346 hb _
  have hd : (auxDef_3521 hφ (X := X) r).aux_sym_9054.aux_sym_181 = 0 := by
    rw [(aux_eq_lem_2641 S ι hφ (X := X) (r := r) hU hUI ok hX).2]
    exact ((aux_sym_9833.Cone.aux_lem_11819 S (fun i => hT (Fin.rev i))).aux_sym_3123 _ (aux_lem_27197 ι)).aux_sym_181
  refine ⟨?_, hd⟩
  have h := (auxDef_3521 hφ (X := X) r).aux_sym_2786.aux_lem_19603
  linarith

theorem aux_eq_zero_lem_141 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (hc : nnrealDef_51 (m + 1) c) :
    (zmodDef_34 S (m + 1) (aux_sym_10075 c U) (fun ω α => aux_sym_2772 ι r α ω) 1).aux_sym_181 = 0 := by
  have hT : auxDef_3059 (m + 1) (aux_sym_10075 c U) := by
    intro i
    refine ⟨fun k => (measurable_real_toNNReal.indicator hU.measurableSet).const_smul (c i k),
      ⟨c i 0 * p, fun k μ => ?_⟩, fun k μ => ?_, fun k hk => ?_⟩
    · show c i k • aux_sym_9676 U μ ≤ c i 0 * p
      rw [smul_eq_mul]
      exact mul_le_mul' (hc.1 i (Nat.zero_le k)) (nnreal_le_lem_24 hUI μ)
    · show c i (k + 1) • aux_sym_9676 U μ ≤ c i k • aux_sym_9676 U μ
      rw [smul_eq_mul, smul_eq_mul]
      exact mul_le_mul' (hc.1 i (Nat.le_succ k)) le_rfl
    · show c i k • aux_sym_9676 U = 0
      rw [hc.2 i k hk, _root_.zero_smul]
  exact ((aux_sym_9833.Cone.aux_lem_11819 S hT).aux_sym_3123 _ (AuxNs1417.of_zmod_lem_269 (aux_lem_27197 ι) _)).aux_sym_181

end aux_sym_10207.AuxNs829.AuxNs2881.AuxNs5371

end
