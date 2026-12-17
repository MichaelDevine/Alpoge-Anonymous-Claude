module
public import Proofs.Measure.MeasureZmodPrime74
public import Proofs.WittVector.MeasureWittMatrix8
public import Proofs.Measure.MeasureMatrixZmodEq15
public import Proofs.Measure.MeasureMatrixPrime12
public import Proofs.WittVector.MeasurableMeasureWitt2
public import Proofs.Measure.MeasureMatrixAlgHomEq3
public import Proofs.Measure.MeasureMatrixZmodEq10
public import Proofs.WittVector.MeasureWittMatrix9
public import Proofs.Measure.MeasurableMeasureZmodLe5
public import Proofs.Measure.MeasureMatrixDet30
public import Proofs.General.AuxExistsLemmas4
public import Proofs.ZMod.ZmodPrimeNnreal38
public import Proofs.Measure.MeasurePrimeFilterEq10
public import Proofs.Measure.MeasureSubmoduleLinIndepLe5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033 aux_sym_10207.AuxNs2450

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n r : ℕ}

namespace MeasureZmodNs23

omit [W.IsDense] in
theorem aux_lem_19081 (ι : ℕ ↪ ℕ) (m r : ℕ) :
    AuxNs2909 (fun ω (α : Fin (r + 1)) => aux_sym_2772 (p := p) (m := m) ι r α ω) := by
  have h := aux_lem_18355 (p := p) (ι := ι) (1 : aux_sym_2902 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p m) l) ω) =
      fun ω α => aux_sym_2772 (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [aux_sym_2772]
    rw [AuxNs1518.aux_lem_32901]
  rwa [e] at h

theorem of_nnreal_lem_414 [NeZero p] {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) {lam : ℝ≥0} (ok : AuxNs149 p (aux_sym_9676 U) lam)
    {m : ℕ} (ι : ℕ ↪ ℕ) {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))}
    {φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ) {ξ : matrixZmodNnrealDef_2 W (m + 1)} (hξ : auxDef_1628 S U lam m ξ)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : nnrealDef_51 (m + 1) c) {η : aux_sym_3096 p W.M}
    (hη : AuxNs2881.WittNnrealStruct S ι hφ (X := X) (U := U) ξ c η) :
    ZmodNnrealStruct2 S (m + 1) U (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0 c η := by
  obtain ⟨hcon, h_step_23817, h_step_14260, hfix, hpos, hneg⟩ := AuxNs2881.aux_le_lem_2634 S ι hφ hU hUI ok hξ hX hc hη
  have hinf := AuxNs2881.nnreal_le_lem_35 S ι hφ hU hUI ok hξ hX hc hη
  have aux_sym_3246 := AuxNs2881.aux_le_lem_8897 S ι hφ hU hUI ok hξ hX hc hη
  have h0 : AuxNs269.aux_sym_283 p (some (0 : ℤ)) = ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
    simp [AuxNs269.aux_sym_283, AuxNs269.aux_sym_205, aux_sym_138]
  refine ⟨hη.aux_sym_4288, hfix, hpos, hneg, h_step_14260, fun y hy hg => ?_, fun hg => ?_, fun hf => (hinf hf).1,
    fun hf => (hinf hf).2.1, fun hf => (hinf hf).2.2.1, fun hf => (hinf hf).2.2.2, fun hi => (aux_sym_3246 hi).1,
    fun hi => (aux_sym_3246 hi).2⟩
  · rw [h0]
    exact hcon y hy hg
  · rw [h0]
    exact h_step_23817 hg

end MeasureZmodNs23

theorem aux_lem_30667 (hW : aux_sym_9833.auxDef_5356) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) {lam : ℝ≥0}
    (ok : AuxNs149 p (aux_sym_9676 U) lam) {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) (hn : 1 ≤ n) :
    ∃ η : ℤ → (Fin (r + 1) → ℕ → ℝ≥0) → aux_sym_3096 p W.M,
      (∀ v₀ c, nnrealDef_51 n c → ZmodNnrealStruct2 S n U Z v₀ c (η v₀ c)) ∧
      ∀ v₀ c h_step_36150 c', nnrealDef_51 n c → nnrealDef_51 n c' → auxDef_13596 p (aux_sym_10075 c' U) →
        aux_sym_6129 (η v₀ c) (η h_step_36150 c') = primeSumDef p n (aux_sym_10075 c U) (aux_sym_10075 c' U) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ι⟩ : Nonempty (ℕ ↪ ℕ) := ⟨Function.Embedding.refl ℕ⟩
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.aux_eq_lem_5389 hU hUI ok m ι
  obtain ⟨ξ, hξ⟩ := aux_sym_10207.AuxNs2450.aux_exists_lem_139 p W D S U lam m hU hUI ok
  have hN : ∀ c : Fin (r + 1) → ℕ → ℝ≥0, ∃ η : aux_sym_3096 p W.M,
      nnrealDef_51 (m + 1) c → AuxNs2881.WittNnrealStruct S ι hφ (X := X) (U := U) ξ c η := by
    intro c
    by_cases hc : nnrealDef_51 (m + 1) c
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · obtain ⟨η, h⟩ := MeasureMatrixNs21.aux_exists_lem_437 S ι hφ hU hUI ok hξ hX hc
        exact ⟨η, fun _ => h⟩
      · obtain ⟨η, h⟩ := AuxNs2881.aux_exists_lem_278 S ι hφ hr hU hUI ok hξ hX hc
        exact ⟨η, fun _ => h⟩
    · exact ⟨AuxNs4528.aux_sym_2745 _ 0, fun h => absurd h hc⟩
  choose h_step_565 aux_sym_6897 using hN
  have hL := MeasureZmodNs23.aux_lem_19081 (p := p) ι m r
  have hG : ∀ v₀ : ℤ, ∃ g : auxDef_4947, aux_decl_574 g (fun ω α => aux_sym_2772 (m := m) ι r α ω) =
      fun ω => aux_sym_8814 (v₀ : ZMod (p ^ (m + 1))) (Z ω) :=
    fun v₀ => aux_sym_1256.AuxNs2796.aux_lem_28708 hL (AuxNs1417.of_zmod_lem_269 aux_sym_5944 _)
  choose g hg using hG
  refine ⟨fun v₀ c => AuxNs4528.aux_sym_1354 (AuxNs2881.matrixDef_34 (-(v₀ : aux_sym_7932 p)))
      (AuxNs4528.hom (W.act.hom (g v₀)) (W.fld_1840 (g v₀) Unit) (h_step_565 c)), fun v₀ c hc => ?_,
    fun v₀ c h_step_36150 c' hc hc' hi => ?_⟩
  · exact AuxNs2881.of_zmod_nnreal_lem_23 S hW hU hUI aux_sym_5944 hc
      (AuxNs2881.of_measurable_zmod_lem_6 S hU.measurableSet hUI hL (hg v₀) hc (MeasureZmodNs23.of_nnreal_lem_414 S hU hUI ok ι hφ hξ hX hc (aux_sym_6897 c hc)))
  · exact AuxNs2881.of_zmod_nnreal_lem_40 S ι hφ hU hUI ok hξ hX hc hc' hi (aux_sym_6897 c hc) (aux_sym_6897 c' hc') aux_sym_5944 (hg v₀) (hg h_step_36150)

end aux_sym_10207.AuxNs829
