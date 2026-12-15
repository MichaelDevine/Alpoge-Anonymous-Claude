import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart4

section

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

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open Arithmetic2.E (convexMeasureDef_52 MatrixLinearNs2764 convexMeasureDef_90)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

namespace CoreArithmeticNs2440

private theorem core_arithmetic_eq_lem_20548 {σ τ C : Type} (f : τ → σ)
    (Z : σ × C → convexMeasureDef_52) (p : ℝ) :
    MatrixLinearNs2764 (convexMeasureDef_90 1 (Z ∘ Prod.map f id)) (matrix_linear_exists_lem_20 (fun v => v ∘ Prod.map f id) Z) ((0 : ℕ) * p) := by
  have h : ∀ ω, ¬∃ x, convexMeasureDef_90 1 (Z ∘ Prod.map f id) x ω ≠ matrix_linear_exists_lem_20 (fun v => v ∘ Prod.map f id) Z x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [convexMeasureDef_90, matrix_linear_exists_lem_20, MatrixLinearNs370.convex_measure_iff_lem_130.mpr (one_mem _)]
    rfl
  simp only [MatrixLinearNs2764, Nat.cast_zero, zero_mul]
  exact (MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 h).le

end CoreArithmeticNs2440

theorem core_arithmetic_eq_lem_16714 : IsCoreArithmeticEqPred506 := by
  intro val_fld_2900 val_fld_4502 val_fld_5506 val_fld_6054 A n K hK σ _ _ _ τ _ _ _ f Z a b y e i c IsConvexMeasureExistsPred82 hf hint hab
    witt_subspace_eq_zero_lem_174 hrep
  have hrows := (val_fld_6054 K).1 σ
  have hsub : K.CoreArithmeticNs3162 Z (K.polynomial_rings_eq_lem_4394 σ ∘ f) b y e i c := by
    have h := (val_fld_5506 K hK (Z ∘ Prod.map f id) (K.polynomial_rings_eq_lem_4394 τ)).carry Z (fun v => v ∘ Prod.map f id)
      (K.polynomial_rings_eq_lem_4394 σ ∘ f) 1 b y e i 0 c (fun _ => IsConvexMeasureExistsPred82 _) (CoreArithmeticNs2440.core_arithmetic_eq_lem_20548 f Z _)
      (hrows.comp f hf hint) hrep
    rwa [one_smul] at h
  refine ⟨hsub.1, (val_fld_2900 K.S).mono hsub.2 le_rfl fun P hP h_step_hyp_11990 => ⟨hrows.frame P, fun E hE => ?_⟩⟩
  rw [((val_fld_4502 K.S P (K.polynomial_rings_eq_lem_4394 σ) E hP (hrows.frame P) hE.1).sub f a b hf hab witt_subspace_eq_zero_lem_174).2]
  exact h_step_hyp_11990.2 E hE

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E.CoreArithmeticNs3364 (CoreArithmeticNs82)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

private theorem core_arithmetic_eq_lem_9760 {ι : Type} {dep : ι → ℕ} :
    CoreArithmeticNs82 (fun β : WittSubspaceNs122 dep => ((β, false) : MatrixLinearNs1586 dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩

private theorem core_arithmetic_eq_lem_4990 {ι : Type} {dep : ι → ℕ} {n : ℕ} (s t : WittSubspaceNs122 dep → ℝ≥0)
    (ξ : ℝ≥0) (β : WittSubspaceNs122 dep) (hst : s β ≤ t β) (l : ℕ) :
    core_arithmetic_eq_of_matrix_lem_476 (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤
      core_arithmetic_eq_of_matrix_lem_476 (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold core_arithmetic_eq_of_matrix_lem_476
  have hmul : ξ * s β ≤ ξ * t β := by gcongr
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt, Bool.false_eq_true, ite_true, ite_false]
  split_ifs <;> simp [hmul]

theorem core_arithmetic_eq_lem_4524 : IsCoreArithmeticEqPred144 := by
  intro h_step_hyp_29856 _ A n K hK ι _ _ dep F z z' s t ξ y e i m hst h
  have hfr : coreArithmeticDef_1100 K dep z' = coreArithmeticDef_198 (fun β : WittSubspaceNs122 dep => ((β, false) : MatrixLinearNs1586 dep))
      (fun β => (β, true)) (fun β => K.val (z' (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) - K.val (z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)))
      (coreArithmeticDef_1100 K dep z) := by
    funext α x
    rcases α with ⟨β, _ | _⟩
    · simp only [coreArithmeticDef_1100, G.matrix_linear_exists_lem, coreArithmeticDef_198]
      simp
      ring
    · simp [coreArithmeticDef_1100, G.matrix_linear_exists_lem, coreArithmeticDef_198]
  rw [hfr]
  refine ((h_step_hyp_29856 K hK F (coreArithmeticDef_1100 K dep z)).wittSubspaceDef_454 (fun β : WittSubspaceNs122 dep => ((β, false) : MatrixLinearNs1586 dep))
    (fun β => (β, true)) _ _ y e i m core_arithmetic_eq_lem_9760 fun β => ?_).2 h
  rcases hst β with hle | heq
  · exact Or.inr (core_arithmetic_eq_lem_4990 s t ξ β hle)
  · exact Or.inl (by rw [heq, sub_self])

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 CoreArithmeticNs82)

namespace CoreArithmeticNs1594

variable {A : ConvexMeasureReductionNs} {n : ℕ}

theorem artin_galois_prop_lem_1888 {S : CoreArithmeticNs106 A n} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → convexMeasureDef_52}
    {p p' : ℝ} (h : S.ConvexMeasureNs1988 Z p) (hp : p ≤ p') : S.ConvexMeasureNs1988 Z p' := fun P hP =>
  (h P hP).imp fun _ hE => ⟨hE.1, hE.2.trans hp⟩

theorem card_le_lem_512 {r : ℕ} {x : ℝ} (hx : 0 ≤ x) (I : Finset (Fin r)) : 0 ≤ cardDef_2 x I := by
  have hI : (I.card : ℝ) ≤ r := by exact_mod_cast I.card_le_univ.trans (by simp)
  unfold cardDef_2
  exact mul_nonneg (by positivity) (sub_nonneg.2 hI)

theorem card_eq_lem_108 {r : ℕ} (x : ℝ) : cardDef_2 x (∅ : Finset (Fin r)) = 2 * x * r := by
  simp [cardDef_2]

theorem card_eq_lem_8 (K : CoreArithmeticNs104 A n) (σ : Type) [Fintype σ] :
    Fintype.card (σ × K.C) = Fintype.card σ * 2 ^ K.r := by
  simp [Fintype.card_prod, Fintype.card_finset]

theorem exp_le_lem_184 {K : CoreArithmeticNs104 A n} (h : K.CoreArithmeticNs1444) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r) :
    2 * c * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270) ≤ K.π / 4 := by
  have he := (Real.exp_pos (n * K.S.artinGaloisDef_1300 - K.val_fld_6270)).le
  have hQ : 8 * (K.Q : ℝ) ^ 60 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.witt_subspace_le_of_submodule_lem_4 (i := 60) (j := 80) (by norm_num), h.core_arithmetic_le_lem_4584 60]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc 2 * c * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270) * 4 = 8 * c * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270) := by ring
    _ ≤ 8 * ((K.Q : ℝ) ^ 60 * 2 ^ K.r) * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270) := by gcongr
    _ = 8 * (K.Q : ℝ) ^ 60 * (2 ^ K.r * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270) := by ring
    _ ≤ K.π := h.normDef_24.2

theorem exp_le_lem_572 {K : CoreArithmeticNs104 A n} (h : K.CoreArithmeticNs1444) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r) :
    2 * c * Real.exp (-K.val_fld_6270) ≤ K.π / (K.Q : ℝ) ^ 20 := by
  have hl : (0 : ℝ) ≤ n * K.S.artinGaloisDef_1300 := mul_nonneg (Nat.cast_nonneg n) h.IsSchemesCurvesNeZeroPred10.2.1
  have he : Real.exp (-K.val_fld_6270) ≤ Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270) := Real.exp_le_exp.2 (by linarith)
  have he0 := (Real.exp_pos (-K.val_fld_6270)).le
  have hQ : 2 * (K.Q : ℝ) ^ 35 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.witt_subspace_le_of_submodule_lem_4 (i := 35) (j := 80) (by norm_num), h.core_arithmetic_le_lem_4584 35]
  rw [le_div_iff₀ (h.core_arithmetic_le_lem_4584 20)]
  calc 2 * c * Real.exp (-K.val_fld_6270) * (K.Q : ℝ) ^ 20
        ≤ 2 * ((K.Q : ℝ) ^ 15 * 2 ^ K.r) * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270) * (K.Q : ℝ) ^ 20 := by
          have := h.core_arithmetic_le_lem_4584 20
          gcongr
    _ = 2 * (K.Q : ℝ) ^ 35 * (2 ^ K.r * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270) := by ring
    _ ≤ K.π := h.normDef_24.2

theorem core_arithmetic_le_lem_358 {K : CoreArithmeticNs104 A n} (h : K.CoreArithmeticNs1444) : K.π / (K.Q : ℝ) ^ 20 ≤ K.π / 4 :=
  div_le_div_of_nonneg_left h.normDef_24.1.le (by norm_num)
    (by linarith [h.witt_subspace_le_of_submodule_lem_4 (i := 0) (j := 20) (by norm_num)])

end CoreArithmeticNs1594

open CoreArithmeticNs1594 in
theorem card_le_lem_226 : IsCoreArithmeticEqPred490 := by
  intro hB A n K hK
  have sumDef_588 : ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → convexMeasureDef_52) (z : 𝒜 → ℝ) (i : ℕ),
      ConvexMeasureNs2086 Z z 0 → (∀ α, K.val_fld_6270 ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i →
        K.S.ConvexMeasureNs1988 Z (i * K.π) ∧ K.S.ConvexMeasureNs1988 Z (K.π / 4) := by
    intro 𝒜 _ _ Z z i IsConvexMeasureExistsPred82 hz hc hi
    have hc' : (Fintype.card 𝒜 : ℝ) ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r := by exact_mod_cast hc
    have h4 := artin_galois_prop_lem_1888 ((hB Z z K.val_fld_6270 IsConvexMeasureExistsPred82).1 K.S hz) (exp_le_lem_184 hK hc')
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    refine ⟨artin_galois_prop_lem_1888 h4 ?_, h4⟩
    nlinarith [hK.normDef_24.1]
  refine ⟨sumDef_588, ?_⟩
  intro σ _ _ Z z IsConvexMeasureExistsPred82 hσ
  have hx := hK.IsSchemesCurvesNeZeroPred10.2.2.2.2.2
  have hcard : ((Fintype.card (σ × K.C) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r := by
    rw [card_eq_lem_8]
    push_cast
    gcongr
    exact_mod_cast hσ
  refine ⟨fun hz i hi => (sumDef_588 Z (K.IsMatrixLinearLePred z) i IsConvexMeasureExistsPred82 (fun l => ?_) ?_ hi).1, ?_, ?_⟩
  · exact (hz l.1).trans (le_add_of_nonneg_right (card_le_lem_512 hx l.2))
  · rw [card_eq_lem_8]
    exact Nat.mul_le_mul_right _
      (hσ.trans (Nat.pow_le_pow_right (by linarith [hK.prop_fld_278]) (by norm_num)))
  · intro α γ u hαγ hu
    have h_lin_indep_not_hyp : ∀ l : σ × K.C,
        DependsOn (fun v : σ × K.C → ℤ => if l.1 = α then u * v (γ, l.2) else 0)
          {l : σ × K.C | l.1 = α}ᶜ := by
      intro l v w hvw
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        rw [hvw (γ, l.2) (by simpa using fun h => hαγ h.symm)]
      · simp [hl]
    have witt_subspace_eq_zero_lem_174 : ∀ (v : σ × K.C → ℤ), ∀ l ∉ {l : σ × K.C | l.1 = α},
        (if l.1 = α then u * v (γ, l.2) else 0) = 0 := fun _ _ hl => ite_eq_right hl
    have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.IsMatrixLinearLePred z β)) → ∀ l : σ × K.C,
        |((if l.1 = α then u * v (γ, l.2) else 0 : ℤ) : ℝ)| ≤ Real.exp (K.IsMatrixLinearLePred z l - K.val_fld_6270) := by
      intro v core_arithmetic_eq_lem_15176 l
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        have hb := core_arithmetic_eq_lem_15176 (γ, l.2)
        calc |((u * v (γ, l.2) : ℤ) : ℝ)| = |(u : ℝ)| * |(v (γ, l.2) : ℝ)| := by
              push_cast; exact abs_mul _ _
          _ ≤ |(u : ℝ)| * Real.exp (K.IsMatrixLinearLePred z (γ, l.2)) := by gcongr
          _ = |(u : ℝ)| * Real.exp (z γ + K.val_fld_6270) * Real.exp (cardDef_2 K.x l.2 - K.val_fld_6270) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [CoreArithmeticNs104.IsMatrixLinearLePred]; ring
          _ ≤ Real.exp (z α) * Real.exp (cardDef_2 K.x l.2 - K.val_fld_6270) := by gcongr
          _ = Real.exp (K.IsMatrixLinearLePred z l - K.val_fld_6270) := by
              rw [← Real.exp_add]; congr 1; simp only [CoreArithmeticNs104.IsMatrixLinearLePred, hl]; ring
      · simpa [hl] using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.IsMatrixLinearLePred z) K.val_fld_6270 IsConvexMeasureExistsPred82).2 {l | l.1 = α}
      (fun v l => if l.1 = α then u * v (γ, l.2) else 0) h_lin_indep_not_hyp witt_subspace_eq_zero_lem_174 supp_coeff_le_of_mvpoly_poly_lem_80
    refine ⟨g, ?_⟩
    have he : (fun v => v + fun l : σ × K.C => if l.1 = α then u * v (γ, l.2) else 0) =
        artin_galois_eq_lem_548 (coreArithmeticDef_478 α γ u) := by
      funext v ⟨a, I⟩
      by_cases hl : a = α
      · subst hl
        simp [artin_galois_eq_lem_548, coreArithmeticDef_478]
      · simp [artin_galois_eq_lem_548, coreArithmeticDef_478, hl]
    rw [he] at hg
    exact hg.trans (exp_le_lem_572 hK hcard)
  · intro B _ top bot c hs hc
    have hsum : ∀ (v : σ × K.C → ℤ) (l : σ × K.C) (β₀ : B), top β₀ = l.1 →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = c β₀ l.2 * v (bot β₀, ∅) := by
      intro v l β₀ h₀
      rw [Finset.sum_eq_single β₀ (fun β _ hβ => ite_eq_right fun h => hβ (hs.1 (h.trans h₀.symm)))
        (by simp)]
      exact ite_eq_left h₀
    have hnone : ∀ (v : σ × K.C → ℤ) (l : σ × K.C), (¬∃ β, top β = l.1) →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = 0 := fun v l h =>
      Finset.sum_eq_zero fun β _ => ite_eq_right fun hβ => h ⟨β, hβ⟩
    have h_lin_indep_not_hyp : ∀ l : σ × K.C, DependsOn (fun v : σ × K.C → ℤ =>
        ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0)
          {l : σ × K.C | ∃ β, top β = l.1}ᶜ := by
      intro l v w hvw
      refine Finset.sum_congr rfl fun β _ => ?_
      split_ifs
      · rw [hvw (bot β, ∅) (by simpa using fun β' => hs.2 β' β)]
      · rfl
    have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.IsMatrixLinearLePred z β)) → ∀ l : σ × K.C,
        |((∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0 : ℤ) : ℝ)| ≤
          Real.exp (K.IsMatrixLinearLePred z l - K.val_fld_6270) := by
      intro v core_arithmetic_eq_lem_15176 l
      by_cases hl : ∃ β, top β = l.1
      · obtain ⟨β₀, h₀⟩ := hl
        rw [hsum v l β₀ h₀]
        have hb := core_arithmetic_eq_lem_15176 (bot β₀, ∅)
        have hcb := hc β₀ l.2
        have hoff : cardDef_2 K.x (∅ : K.C) ≤ 2 * K.x * K.r + cardDef_2 K.x l.2 := by
          rw [card_eq_lem_108]; linarith [card_le_lem_512 hx l.2]
        calc |((c β₀ l.2 * v (bot β₀, ∅) : ℤ) : ℝ)|
              = |(c β₀ l.2 : ℝ)| * |(v (bot β₀, ∅) : ℝ)| := by push_cast; exact abs_mul _ _
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (K.IsMatrixLinearLePred z (bot β₀, ∅)) := by gcongr
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.val_fld_6270 +
                (cardDef_2 K.x l.2 - K.val_fld_6270)) := by
              gcongr; simp only [CoreArithmeticNs104.IsMatrixLinearLePred]; linarith
          _ = |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.val_fld_6270) *
                Real.exp (cardDef_2 K.x l.2 - K.val_fld_6270) := by rw [Real.exp_add]; ring
          _ ≤ Real.exp (z (top β₀)) * Real.exp (cardDef_2 K.x l.2 - K.val_fld_6270) := by gcongr
          _ = Real.exp (K.IsMatrixLinearLePred z l - K.val_fld_6270) := by
              rw [← Real.exp_add]; congr 1; simp only [CoreArithmeticNs104.IsMatrixLinearLePred, h₀]; ring
      · rw [hnone v l hl]; simpa using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.IsMatrixLinearLePred z) K.val_fld_6270 IsConvexMeasureExistsPred82).2 {l | ∃ β, top β = l.1}
      (fun v l => ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) h_lin_indep_not_hyp
      (fun v l hl => hnone v l hl) supp_coeff_le_of_mvpoly_poly_lem_80
    exact ⟨g, hg.trans ((exp_le_lem_572 hK hcard).trans (core_arithmetic_le_lem_358 hK))⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end
