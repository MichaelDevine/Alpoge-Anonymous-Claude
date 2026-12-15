import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666
open Arithmetic2.E (convexMeasureDef_52 MatrixLinearNs2764 convexMeasureDef_90)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 CoreArithmeticNs82)

namespace WittSubspaceNs928

theorem lin_indep_sum_eq_lem {K V σ B : Type} [Field K] [AddCommGroup V] [Module K V] [Finite σ]
    [DecidableEq σ] [Fintype B] {top bot : B → σ} (hsep : CoreArithmeticNs82 top bot) (t : B → K) {v : σ → V}
    (core_arithmetic_eq_lem_15176 : LinearIndependent K v) :
    LinearIndependent K fun α => v α + ∑ β, if top β = α then t β • v (bot β) else 0 := by
  have := Fintype.ofFinite σ
  rw [Fintype.linearIndependent_iff] at core_arithmetic_eq_lem_15176 ⊢
  intro g hg
  set g' : σ → K := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * t β else 0 with hg'
  have e1 : ∑ α, g α • (v α + ∑ β, if top β = α then t β • v (bot β) else 0) =
      ∑ α, g α • v α + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_ite, _root_.smul_zero]
    congr 1
    rw [Finset.sum_comm]
    simp
  have e2 : ∑ γ, g' γ • v γ = ∑ γ, g γ • v γ + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [hg', add_smul, Finset.sum_add_distrib, Finset.sum_smul, ite_smul, _root_.zero_smul]
    congr 1
    rw [Finset.sum_comm]
    simp [mul_smul]
  have h0 := core_arithmetic_eq_lem_15176 g' (by rw [e2, ← e1, hg])
  have htop : ∀ β, g (top β) = 0 := by
    intro β
    have coeff_ne_zero_of_val_lem : ∀ β', ¬bot β' = top β := fun β' h => hsep.2 β β' h.symm
    simpa [hg', coeff_ne_zero_of_val_lem] using h0 (top β)
  intro γ
  simpa [hg', htop] using h0 γ

theorem witt_subspace_eq_lem_1502 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hsep : CoreArithmeticNs82 top bot) (c : B → R) (w : σ → 𝒜 → R) :
    coreArithmeticDef_198 top bot (-c) (coreArithmeticDef_198 top bot c w) = w := by
  funext α l
  have hb : ∀ β, coreArithmeticDef_198 top bot c w (bot β) l = w (bot β) l := fun β => by
    simp [coreArithmeticDef_198, hsep.2 _ β]
  simp only [coreArithmeticDef_198] at hb ⊢
  simp only [hb, Pi.neg_apply]
  rw [add_assoc, ← Finset.sum_add_distrib, add_eq_left]
  exact Finset.sum_eq_zero fun β _ => by split_ifs <;> ring

theorem witt_subspace_prop_lem_896 {A : ConvexMeasureReductionNs} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B] (P : A.CoreArithmeticInjNs2)
    {top bot : B → σ} (hsep : CoreArithmeticNs82 top bot) (c : B → A.CoreArithmeticNs16) {w : σ → 𝒜 → A.CoreArithmeticNs16} (h : ConvexMeasureNs2250 P w) :
    ConvexMeasureNs2250 P (coreArithmeticDef_198 top bot c w) := by
  unfold ConvexMeasureNs2250 IsFrame at h ⊢
  convert lin_indep_sum_eq_lem hsep (fun β => (P.2 (c β)).coeff 0) h using 1
  funext α l
  simp only [Matrix.of_apply, coreArithmeticDef_198, map_add, map_sum, Finset.sum_apply, Pi.add_apply]
  rw [← WittVector.constantCoeff_apply, map_add, map_sum]
  simp only [apply_ite, map_mul, map_zero, WittVector.constantCoeff_apply, ite_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul]

theorem witt_subspace_iff_lem_128 {A : ConvexMeasureReductionNs} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B]
    (P : A.CoreArithmeticInjNs2) {top bot : B → σ} (hsep : CoreArithmeticNs82 top bot) (c : B → A.CoreArithmeticNs16) (w : σ → 𝒜 → A.CoreArithmeticNs16) :
    ConvexMeasureNs2250 P (coreArithmeticDef_198 top bot c w) ↔ ConvexMeasureNs2250 P w := by
  refine ⟨fun h => ?_, witt_subspace_prop_lem_896 P hsep c⟩
  simpa [witt_subspace_eq_lem_1502 hsep c w] using witt_subspace_prop_lem_896 P hsep (-c) h

theorem witt_subspace_prop_lem_976 {𝒜 : Type} {Z : 𝒜 → convexMeasureDef_52} {φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ} {g : SchemesCurvesNs400} {π : ℝ}
    (hoff : MatrixLinearNs2764 (convexMeasureDef_90 g Z) (matrix_linear_exists_lem_20 φ Z) π) (hψ : ∀ v, ψ (φ v) = v) : MatrixLinearNs2764 (convexMeasureDef_90 g⁻¹ Z) (matrix_linear_exists_lem_20 ψ Z) π := by
  let e : towerBound ≃ᵐ towerBound :=
    { toEquiv := g.1, measurable_toFun := measurable_eq_lem_66 g, measurable_invFun := measurable_eq_lem_66 g⁻¹ }
  have hP : CoreArithmeticInjNs2.map e = CoreArithmeticInjNs2 := convex_measure_mem_lem_222 g
  unfold MatrixLinearNs2764 MatrixLinearNs370.card_abs_prod_le_lem at hoff ⊢
  refine le_trans (measureReal_mono (s₂ := e ⁻¹' {ω | ∃ α, convexMeasureDef_90 g Z α ω ≠ matrix_linear_exists_lem_20 φ Z α ω})
    fun ω hω => ?_) (le_of_eq_of_le ?_ hoff)
  · obtain ⟨β, hβ⟩ := hω
    by_contra hc
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at hc
    have core_arithmetic_eq_lem_15176 : (fun α => Z α ω) = φ fun α => Z α (g.1 ω) := funext fun α => by
      simpa [convexMeasureDef_90, matrix_linear_exists_lem_20, e] using hc α
    apply hβ
    change Z β (g.1 ω) = ψ (fun α => Z α ω) β
    rw [core_arithmetic_eq_lem_15176, hψ]
  · simp only [Measure.real]
    rw [← e.map_apply, hP]

theorem witt_subspace_prop_lem_236 {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.CoreArithmeticInjNs2} {Z : 𝒜 → convexMeasureDef_52} {w : σ → 𝒜 → A.CoreArithmeticNs16} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' p p' : ℝ} (h : S.AbelianHeightsLogDerivNs P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.AbelianHeightsLogDerivNs P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

theorem witt_subspace_prop_lem_980 {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.CoreArithmeticInjNs2} (hP : P ∈ S.W) (Z : 𝒜 → convexMeasureDef_52) {w : σ → 𝒜 → A.CoreArithmeticNs16} (hw : ConvexMeasureNs2250 P w)
    (p : ℝ) : S.AbelianHeightsLogDerivNs P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have hξ := (S.cont P hP).IsAbsExistsPred204.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
  have hr := ConvexMeasureReductionNs.convex_measure_eq_lem_6320 P (0 : ℝ≥0) (0 : A.M.F)
  rw [_root_.smul_zero] at hξ
  simp only [CoreArithmeticNs3666.zero_smul'] at hr hξ
  have matrix_linear_exists_lem_288 : S.IsConvexMeasureExistsPred2 w 0 P E = 0 := hξ
  rw [hr, matrix_linear_exists_lem_288, dist_self]

end WittSubspaceNs928

open WittSubspaceNs928 in
theorem witt_subspace_eq_lem_324 : IsCoreArithmeticEqPred1962 := by
  intro convexMeasureDef_102 transfer point move core_arithmetic_prop_lem_586 convex_measure_eventually_lem_14 A n K hN 𝒜 σ _ _ _ _ Z w
  have hL := convex_measure_eventually_lem_14 K hN
  have hM := convexMeasureDef_102 K.S
  have hπ : 0 < K.π := hN.normDef_24.1
  have h_le_hyp_4226 : K.S.coreArithmeticDef_1400 ≤ K.μ := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 20 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.prop_fld_278] : 1 ≤ K.Q))
    nlinarith [hN.coreArithmeticDef_1400.1, hN.coreArithmeticDef_1400.2.1]
  have hμ : 0 ≤ K.μ := hN.coreArithmeticDef_1400.1.trans h_le_hyp_4226
  have matrix_linear_mem_lem_1702 : K.S.mvpoly_poly_eq_lem_4 ≤ 1 := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 60 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.prop_fld_278] : 1 ≤ K.Q))
    exact hN.tr.1.trans (div_le_one_of_le₀ hQ (by positivity))
  refine
    { mono := ?_, carry := ?_, back := ?_, box := ?_, smul := ?_, card_eq_lem_318 := ?_, zero := ?_,
      wittSubspaceDef_454 := ?_, core_arithmetic_prop_lem_586 := ?_ }
  · intro a y e e' i i' c c' h he hi hc
    refine ⟨hL.mono c c' y h.1 hc, hM.mono h.2
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hμ) fun P _ hq => witt_subspace_prop_lem_236 K.S hq he
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hπ.le)⟩
  · intro 𝒜' _ _ Z' φ w' g a y e i i' c hloc hoff analyticMatrixDef h
    refine ⟨(hL.mv g y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z' φ w' g _ hloc hoff analyticMatrixDef
    have hc : ((i + i' : ℕ) : ℝ) * K.π - i' * K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro φ ψ w' g a y e i c hloc hoff hψ analyticMatrixDef h
    refine ⟨(hL.mv g⁻¹ y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z ψ w' g⁻¹ _ hloc (witt_subspace_prop_lem_976 hoff hψ) analyticMatrixDef
    have hc : ((i + 1 : ℕ) : ℝ) * K.π - K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro a b y y' e e' i c c' h h' hcc
    have h_le_hyp_4054 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hN.prop_fld_278]) (by norm_num)
    have hlo : K.S.AbelianHeightsNs112 y := hL.low c y h.1 ((Nat.le_add_right c c').trans (hcc.trans h_le_hyp_4054))
    have h_step_hyp_56588 : K.S.AbelianHeightsNs112 y' := hL.low c' y' h'.1 ((Nat.le_add_left c' c).trans (hcc.trans h_le_hyp_4054))
    refine ⟨hL.box c c' y y' h.1 h'.1 hcc, hM.mono (hM.and (hM.and h.2 h'.2)
      (transfer K.S y y' hlo h_step_hyp_56588).2.2) ?_ fun P hP hq => ?_⟩
    · push_cast
      linarith
    · exact witt_subspace_prop_lem_236 K.S ((move K.S P Z w a y e _ hP hq.1.1).box b y' e' _ hq.1.2 hq.2.2.1)
        (by linarith) le_rfl
  · intro a y e i c N h
    refine ⟨hL.mono (N * c) ((N + 1) * c) _ (hL.smul N c y h.1)
      (Nat.mul_le_mul_right c (Nat.le_succ N)), hM.mono h.2 ?_ fun P hP hq => ?_⟩
    · refine mul_le_mul_of_nonneg_right ?_ hμ
      exact_mod_cast Nat.le_mul_of_pos_left c (Nat.succ_pos N)
    · have h' := (move K.S P Z w a y e _ hP hq).smul (N : ℝ≥0)
      rwa [NNReal.coe_natCast] at h'
  · intro a y e i hs h
    refine ⟨hL.card_eq_lem_318 y hs, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).smul (K.k : ℝ≥0)
    rwa [NNReal.coe_natCast] at h'
  · intro i hw
    refine ⟨hL.zero, ?_⟩
    have h0 := hM.of_forall (q := fun P => K.S.AbelianHeightsLogDerivNs P Z w 0 0 0 (i * K.π))
      fun P hP => witt_subspace_prop_lem_980 K.S hP Z (hw P) _
    simpa [CoreArithmeticNs106.MatrixLinearCommNs] using h0
  · intro B _ top bot c a y e i m hsep hc
    refine and_congr Iff.rfl ⟨fun h => hM.mono h le_rfl fun P hP hq => ?_,
      fun h => hM.mono h le_rfl fun P hP hq => ?_⟩
    · have hw : ConvexMeasureNs2250 P w := (witt_subspace_iff_lem_128 P hsep c w).1 hq.1
      refine ⟨hw, fun E hE => ?_⟩
      rw [← ((point K.S P w E hP hw hE.1).wittSubspaceDef_454 top bot c hsep).2 a hc]
      exact hq.2 E hE
    · refine ⟨witt_subspace_prop_lem_896 P hsep c hq.1, fun E hE => ?_⟩
      rw [((point K.S P w E hP hq.1 hE.1).wittSubspaceDef_454 top bot c hsep).2 a hc]
      exact hq.2 E hE
  · intro a y e i c h
    exact (core_arithmetic_prop_lem_586 K.S Z).rep w a y e _ _ h.2

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
