module

public import Proofs.Measure.MeasureZmodPrime88
public import Proofs.Measure.MeasureFilterDist28
import Proofs.Measure.MeasurableMeasureIntegralEqZero5
import Proofs.Measure.MeasurableMeasureIntegral104
import Proofs.General.Nnreal45
import Proofs.Metric.DistNnrealEqZero
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Topology.FilterContinuousDistMem2
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureFilterDistLe15
import Proofs.Measure.MeasureFilterDistEq13
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Measure.MeasureZmodFinsetIff2
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureFilterDistEq14
import Proofs.Measure.MeasureSubgroupTendstoDefs2
import Proofs.General.Nnreal35
import Proofs.Topology.TendstoNhdsFilter21
import Proofs.Matrix.MatrixZmodPrimeEq28

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem sum_of_zmod_nnreal_lem (hW : aux_sym_9833.auxDef_5356) {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, aux_sym_9833.AuxNs5949 n (a α))
    (hb : ∀ α, aux_sym_9833.AuxNs5949 n (b α)) (hab : ∀ α i, ∀ μ ∈ aux_decl_165 p, a α i μ ≤ b α i μ)
    {h : (aux_sym_1797 → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h) {δ e : ℝ} (hδ : 0 ≤ δ)
    (h_step_28942 : distDef_23 δ h (aux_sym_9833.Cone.aux_decl_413 S n b))
    (he : ∀ E : aux_sym_1797 → σ → ZMod (p ^ n), AuxNs2909 E →
      aux_sym_6129 (aux_sym_9833.Cone.aux_decl_413 S n b E) (aux_sym_9833.Cone.aux_decl_413 S n a E) - aux_sym_6129 (h E) (aux_sym_9833.Cone.aux_decl_413 S n a E) ≤ e) :
    distDef_23 (√(2 * e + 4 * δ * √(∑ α, aux_sym_9833.Cone.aux_decl_156 p n (a α) (a α)))) (aux_sym_9833.Cone.aux_decl_413 S n a) h := by
  classical
  set P := aux_sym_9833.Cone.aux_decl_413 S n a
  set M := aux_sym_9833.Cone.aux_decl_413 S n b
  set N := √(∑ α, aux_sym_9833.Cone.aux_decl_156 p n (a α) (a α)) with h_step_50861
  have aux_sym_8061 : AuxStruct273 P := aux_sym_9833.Cone.aux_lem_11819 S ha
  have aux_sym_9297 : AuxStruct273 M := aux_sym_9833.Cone.aux_lem_11819 S hb
  have h_step_40482 : Le P P := aux_sym_9833.Cone.aux_lem_3503 S ha ha fun _ _ _ _ => le_rfl
  have h_step_31127 : Le P M := aux_sym_9833.Cone.aux_lem_3503 S ha hb hab
  have aux_sym_6804 : 0 ≤ N := Real.sqrt_nonneg _
  have aux_sym_844 : ∀ F : aux_sym_1797 → σ → ZMod (p ^ n), AuxNs2909 F → aux_sym_2804 (P F) = N := by
    intro F hF
    have h2 : aux_sym_2804 (P F) ^ 2 = ∑ α, aux_sym_9833.Cone.aux_decl_156 p n (a α) (a α) := by
      rw [← aux_sym_10020.aux_sym_2604]; exact aux_sym_9833.Cone.sum_eq_lem_225 S ha ha hF
    rw [h_step_50861, ← h2, Real.sqrt_sq (aux_sym_10020.aux_sym_6881 _)]
  have hba : ∀ α, aux_sym_9833.AuxNs5949 n ((b + a) α) := fun α => by
    obtain ⟨m1, ⟨aux_sym_10729, h1⟩, d1, aux_sym_7014⟩ := hb α
    obtain ⟨aux_sym_1112, ⟨aux_sym_7296, h2⟩, d2, aux_sym_619⟩ := ha α
    refine ⟨fun m => (m1 m).add (aux_sym_1112 m), ⟨aux_sym_10729 + aux_sym_7296, fun m μ => add_le_add (h1 m μ) (h2 m μ)⟩,
      fun m μ => add_le_add (d1 m μ) (d2 m μ), fun m hm => ?_⟩
    simp only [Pi.add_apply, aux_sym_7014 m hm, aux_sym_619 m hm, add_zero]
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, ∀ α, ∀ μ ∈ aux_decl_165 p, a α 0 μ ≤ K := by
    choose c hc using fun α => (ha α).2.1
    exact ⟨∑ α, c α, fun α μ _ =>
      (hc α 0 μ).trans (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ α))⟩
  have h_step_50015 : Le P fun F => K • aux_sym_9505 W F := aux_sym_9833.Cone.of_nnreal_lem_357 S ha hK
  have h_step_46425 : AuxStruct273 fun F : aux_sym_1797 → σ → ZMod (p ^ n) => K • aux_sym_9505 W F := aux_sym_4249.AuxNs4096.AuxNs148.of_nnreal_lem_113 aux_lem_8376 K
  have h_step_53760 : ∀ {Γ₁ : Type} (Z : aux_sym_1797 → Γ₁), aux_sym_1256.aux_sym_34 Z (0 : W.M.F) := by
    intro Γ₁ Z g _
    calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [aux_sym_10020.nnreal_eq_zero_lem_2]
      _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
      _ = 0 := by rw [aux_sym_10020.nnreal_eq_zero_lem_2]
  have h_step_49978 : aux_sym_1256.AuxNs3846 (0 : W.M.F) := by
    intro q _
    exact (aux_sym_10020.aux_eq_zero_lem_1076 q).le
  have aux_sym_6762 : ∀ {Γ₁ Γ₂ : Type} (X : aux_sym_1797 → Γ₁) (f : Γ₁ → Γ₂), auxDef_10189 (fun ω => f (X ω)) X := by
    intro Γ₁ Γ₂ X f ω ω' hω
    exact congrArg f hω
  have aux_sym_5923 : ∀ {Γ₁ Γ₂ : Type} [Fintype Γ₁] [Fintype Γ₂] {Z : aux_sym_1797 → Γ₁} {Z' : aux_sym_1797 → Γ₂}, Indep Z Z' →
      ∀ {x x' y : W.M.F}, aux_sym_1256.AuxNs3846 x → aux_sym_1256.AuxNs3846 x' → aux_sym_1256.AuxNs3846 (x ⊞₂ x') →
      aux_sym_1256.aux_sym_34 Z x → aux_sym_1256.aux_sym_34 Z x' → aux_sym_1256.aux_sym_34 Z' y → (x ⊞₂ y) ⊞₂ x' = (x ⊞₂ x') ⊞₂ y := by
    intro Γ₁ Γ₂ _ _ Z Z' hi x x' y hx hx' hxx fx fx' aux_sym_10730
    have := (dist_eq_lem_155 hi hx hx' hxx fx fx' aux_sym_10730 (h_step_53760 Z')).2.2
    simpa only [aux_sym_10020.aux_sym_4274] using this
  have h_step_10642 : ∀ {Γ₁ Γ₂ : Type} [Fintype Γ₁] [Fintype Γ₂] {Z : aux_sym_1797 → Γ₁} {Z' : aux_sym_1797 → Γ₂}, Indep Z Z' →
      ∀ {x y y' : W.M.F}, aux_sym_1256.AuxNs3846 x → aux_sym_1256.aux_sym_34 Z x → aux_sym_1256.aux_sym_34 Z' y →
      aux_sym_1256.aux_sym_34 Z' y' → (x ⊞₂ y) ⊞₂ y' = x ⊞₂ (y ⊞₂ y') := by
    intro Γ₁ Γ₂ _ _ Z Z' hi x y y' hx fx aux_sym_10730 h_step_11047
    have hx0 : aux_sym_1256.AuxNs3846 (x ⊞₂ 0) := by rwa [aux_sym_10020.aux_sym_4274 x]
    have := (dist_eq_lem_155 hi hx h_step_49978 hx0 fx (h_step_53760 Z) aux_sym_10730 h_step_11047).2.2
    simpa only [aux_sym_10020.aux_sym_4274, aux_sym_10020.aux_sym_3680] using this
  rw [aux_iff_lem_910]
  intro T hT
  obtain ⟨G, hG, h_step_13020⟩ := aux_lem_9289 ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))) hT.1
  have aux_sym_6529 : AuxNs2909 (aux_sym_352 G T) := aux_sym_3104.mpr ⟨hG, hT, h_step_13020⟩
  have mk : ∀ {Δ : Type} [Fintype Δ] [AddCommGroup Δ]
      (f : ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))) × (σ → ZMod (p ^ n)) → Δ),
      (∀ x y, f (x + y) = f x + f y) → Function.Surjective f → AuxNs2909 fun ω => f (G ω, T ω) :=
    fun f hf hs => aux_sym_4249.AuxNs1028.AuxNs2364.aux_lem_15813 aux_sym_6529 f hf hs
  set B : aux_sym_1797 → σ → ZMod (p ^ n) := fun ω => (G ω).1
  set R : aux_sym_1797 → σ → ZMod (p ^ n) := fun ω => (G ω).2
  set B₀ : aux_sym_1797 → σ → ZMod (p ^ n) := fun ω => B ω - R ω
  set T₀ : aux_sym_1797 → σ → ZMod (p ^ n) := fun ω => R ω + T ω
  set B' : aux_sym_1797 → σ → ZMod (p ^ n) := fun ω => B ω + T ω
  have h_step_53742 : AuxNs2909 (aux_sym_352 B T) := mk (fun q => (q.1.1, q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, 0), y.2), by ext <;> simp⟩
  have h_step_38192 : AuxNs2909 (aux_sym_352 T R) := mk (fun q => (q.2, q.1.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((0, y.2), y.1), by ext <;> simp⟩
  have h_step_39422 : AuxNs2909 (aux_sym_352 R T) := mk (fun q => (q.1.2, q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((0, y.1), y.2), by ext <;> simp⟩
  have h_step_3462 : AuxNs2909 (aux_sym_352 T₀ T) := mk (fun q => (q.1.2 + q.2, q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((0, y.1 - y.2), y.2), by ext <;> simp⟩
  have h_step_9306 : AuxNs2909 (aux_sym_352 B₀ R) := mk (fun q => (q.1.1 - q.1.2, q.1.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1 + y.2, y.2), 0), by ext <;> simp⟩
  have h_step_45503 : AuxNs2909 (aux_sym_352 B₀ T₀) := mk (fun q => (q.1.1 - q.1.2, q.1.2 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, 0), y.2), by ext <;> simp⟩
  have h_step_41028 : AuxNs2909 (aux_sym_352 R (aux_sym_352 B₀ T₀)) := mk (fun q => (q.1.2, (q.1.1 - q.1.2, q.1.2 + q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2.1 + y.1, y.1), y.2.2 - y.1), by ext <;> simp⟩
  have h_step_27919 : AuxNs2909 (aux_sym_352 (aux_sym_352 B₀ R) T₀) := mk (fun q => ((q.1.1 - q.1.2, q.1.2), q.1.2 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1.1 + y.1.2, y.1.2), y.2 - y.1.2), by ext <;> simp⟩
  have h_step_32840 : AuxNs2909 (aux_sym_352 B (aux_sym_352 R T₀)) := mk (fun q => (q.1.1, (q.1.2, q.1.2 + q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, y.2.1), y.2.2 - y.2.1), by ext <;> simp⟩
  have h_step_25547 : AuxNs2909 (aux_sym_352 B (aux_sym_352 R T)) := mk (fun q => (q.1.1, (q.1.2, q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, y.2.1), y.2.2), by ext <;> simp⟩
  have h_step_12240 : AuxNs2909 (aux_sym_352 (aux_sym_352 T R) B') := mk (fun q => ((q.2, q.1.2), q.1.1 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2 - y.1.1, y.1.2), y.1.1), by ext <;> simp⟩
  have h_step_51909 : AuxNs2909 (aux_sym_352 T B') := mk (fun q => (q.2, q.1.1 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2 - y.1, 0), y.1), by ext <;> simp⟩
  have h_step_49319 : AuxNs2909 (aux_sym_352 R (aux_sym_352 B T)) := mk (fun q => (q.1.2, (q.1.1, q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2.1, y.1), y.2.2), by ext <;> simp⟩
  have h_step_31404 : AuxNs2909 (aux_sym_352 (aux_sym_352 B T) R) := mk (fun q => ((q.1.1, q.2), q.1.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1.1, y.2), y.1.2), by ext <;> simp⟩
  have h_step_52400 : AuxNs2909 (aux_sym_352 (aux_sym_352 B R) T) := aux_sym_6529
  have hB : AuxNs2909 B := (aux_sym_3104.mp h_step_53742).1
  have h_step_34316 : Indep B T := (aux_sym_3104.mp h_step_53742).2.2
  have hR : AuxNs2909 R := (aux_sym_3104.mp h_step_39422).1
  have h_step_51396 : Indep R T := (aux_sym_3104.mp h_step_39422).2.2
  have hB₀ : AuxNs2909 B₀ := (aux_sym_3104.mp h_step_9306).1
  have hT₀ : AuxNs2909 T₀ := (aux_sym_3104.mp h_step_3462).1
  have hB' : AuxNs2909 B' := (aux_sym_3104.mp h_step_51909).2.1
  have h_step_1783 : Indep T B' := (aux_sym_3104.mp h_step_51909).2.2
  have h_step_34511 := (aux_sym_3104.mp h_step_45503).2.2
  have h_step_39036 := (aux_sym_3104.mp h_step_41028).2.2
  have h_step_4976 := (aux_sym_3104.mp h_step_27919).2.2
  have h_step_23244 := (aux_sym_3104.mp h_step_32840).2.2
  have h_step_18927 := (aux_sym_3104.mp h_step_25547).2.2
  have h_step_43804 := (aux_sym_3104.mp h_step_52400).2.2
  have h_step_7889 := (aux_sym_3104.mp h_step_12240).2.2
  have h_step_44420 := (aux_sym_3104.mp h_step_49319).2.2
  have h_step_4935 := (aux_sym_3104.mp h_step_31404).2.2
  have aux_sym_6520 : ∀ F : aux_sym_1797 → σ → ZMod (p ^ n), AuxNs2909 F → aux_sym_1256.aux_sym_34 F (P F) := fun F hF => aux_sym_8061.eqv.aux_sym_35 hF
  have aux_sym_6060 : ∀ F : aux_sym_1797 → σ → ZMod (p ^ n), AuxNs2909 F → aux_sym_1256.aux_sym_34 F (M F) := fun F hF => aux_sym_9297.eqv.aux_sym_35 hF
  have aux_sym_5389 : ∀ F : aux_sym_1797 → σ → ZMod (p ^ n), AuxNs2909 F → aux_sym_1256.aux_sym_34 F (K • aux_sym_9505 W F) :=
    fun F hF => h_step_46425.eqv.aux_sym_35 hF
  have h_step_20903 : ∀ F : aux_sym_1797 → σ → ZMod (p ^ n), AuxNs2909 F → aux_sym_1256.AuxNs3846 (P F) := fun F hF => aux_sym_8061.aux_sym_3123 F hF
  have iM : ∀ F : aux_sym_1797 → σ → ZMod (p ^ n), AuxNs2909 F → aux_sym_1256.AuxNs3846 (M F) := fun F hF => aux_sym_9297.aux_sym_3123 F hF
  have h_step_43354 : ∀ F : aux_sym_1797 → σ → ZMod (p ^ n), AuxNs2909 F → aux_sym_1256.AuxNs3846 (K • aux_sym_9505 W F) :=
    fun F hF => h_step_46425.aux_sym_3123 F hF
  have aux_sym_3413 : aux_sym_1256.aux_sym_34 T (h T) := hh.aux_sym_35 hT
  have h_step_44678 : aux_sym_1256.aux_sym_34 T₀ (h T₀) := hh.aux_sym_35 hT₀
  have hA : N ^ 2 + ∑ α, aux_sym_9833.Cone.aux_decl_156 p n (b α) (a α) - e ≤
      aux_sym_6129 ((P B₀ ⊞₂ h T₀) ⊞₂ M R) (P B₀ ⊞₂ P T₀) := by
    have h_step_30853 : aux_sym_1256.aux_sym_34 (aux_sym_352 B₀ T₀) (P B₀) := (aux_sym_6520 B₀ hB₀).mono (aux_sym_6762 (aux_sym_352 B₀ T₀) Prod.fst)
    have h_step_24038 : aux_sym_1256.aux_sym_34 (aux_sym_352 B₀ T₀) (P T₀) := (aux_sym_6520 T₀ hT₀).mono (aux_sym_6762 (aux_sym_352 B₀ T₀) Prod.snd)
    have h_step_16988 : aux_sym_1256.aux_sym_34 (aux_sym_352 B₀ T₀) (h T₀) := h_step_44678.mono (aux_sym_6762 (aux_sym_352 B₀ T₀) Prod.snd)
    have e1 : aux_sym_6129 ((P B₀ ⊞₂ h T₀) ⊞₂ M R) (P B₀ ⊞₂ P T₀) = aux_sym_6129 (P B₀ ⊞₂ h T₀) (P B₀ ⊞₂ P T₀) := by
      rw [aux_sym_10020.aux_sym_7494 (P B₀ ⊞₂ h T₀) (M R)]
      exact AuxNs2796.aux_eq_lem_7479 h_step_39036 (iM R hR) (aux_sym_6060 R hR) (AuxNs5947.aux_sym_459 h_step_30853 h_step_16988)
        (AuxNs5947.aux_sym_459 h_step_30853 h_step_24038)
    have e2 : aux_sym_6129 (P B₀) (h T₀) = 0 := by
      have := AuxNs2796.aux_eq_lem_7479 h_step_34511 (h_step_20903 B₀ hB₀) (aux_sym_6520 B₀ hB₀) (h_step_53760 T₀) h_step_44678
      rwa [aux_sym_10020.aux_sym_4274 (P B₀), aux_sym_10020.aux_eq_zero_lem_1076] at this
    have aux_sym_7858 : aux_sym_6129 (P B₀ ⊞₂ h T₀) (P B₀) = N ^ 2 := by
      rw [aux_sym_10020.aux_sym_876, aux_sym_10020.AuxNs3948.aux_eq_lem_5545, e2, aux_sym_844 B₀ hB₀, add_zero]
    have aux_sym_755 : aux_sym_6129 (P B₀ ⊞₂ h T₀) (P T₀) = aux_sym_6129 (h T₀) (P T₀) :=
      AuxNs2796.aux_eq_lem_7479 h_step_34511 (h_step_20903 B₀ hB₀) (aux_sym_6520 B₀ hB₀) h_step_44678 (aux_sym_6520 T₀ hT₀)
    have aux_sym_6595 := he T₀ hT₀
    have aux_sym_8197 : aux_sym_6129 (M T₀) (P T₀) = ∑ α, aux_sym_9833.Cone.aux_decl_156 p n (b α) (a α) := aux_sym_9833.Cone.sum_eq_lem_225 S hb ha hT₀
    have h_step_33036 := aux_sym_10020.aux_lem_27896 (P B₀ ⊞₂ h T₀) (P B₀) (P T₀)
    linarith
  have h_step_21929 : dist ((P B₀ ⊞₂ h T₀) ⊞₂ M R) ((P B ⊞₂ h T) ⊞₂ M R) ≤ δ := by
    have eB : (fun ω => B₀ ω + R ω) = B :=
      funext fun ω => show B ω - R ω + R ω = B ω from sub_add_cancel _ _
    have eT : (fun ω => T ω + R ω) = T₀ :=
      funext fun ω => show T ω + R ω = R ω + T ω from add_comm _ _
    have hle : P B ⊞₂ M R = P B₀ ⊞₂ M R := by rw [← eB]; exact h_step_31127 B₀ R h_step_9306
    have h_step_27897 : dist (h T₀ ⊞₂ M R) (h T ⊞₂ M R) ≤ δ := by rw [← eT]; exact h_step_28942 T R h_step_38192
    have r1 : (P B₀ ⊞₂ h T₀) ⊞₂ M R = P B ⊞₂ (M R ⊞₂ h T₀) := by
      rw [aux_sym_5923 h_step_4976 (h_step_20903 B₀ hB₀) (iM R hR) (aux_sym_4249.AuxNs4096.AuxNs148.aux_lem_26905 aux_sym_8061 aux_sym_9297 h_step_9306)
        ((aux_sym_6520 B₀ hB₀).mono (aux_sym_6762 (aux_sym_352 B₀ R) Prod.fst)) ((aux_sym_6060 R hR).mono (aux_sym_6762 (aux_sym_352 B₀ R) Prod.snd)) h_step_44678, ← hle]
      exact h_step_10642 h_step_23244 (h_step_20903 B hB) (aux_sym_6520 B hB) ((aux_sym_6060 R hR).mono (aux_sym_6762 (aux_sym_352 R T₀) Prod.fst))
        (h_step_44678.mono (aux_sym_6762 (aux_sym_352 R T₀) Prod.snd))
    have r2 : (P B ⊞₂ h T) ⊞₂ M R = P B ⊞₂ (M R ⊞₂ h T) := by
      rw [aux_sym_5923 h_step_43804 (h_step_20903 B hB) (iM R hR) (aux_sym_4249.AuxNs4096.AuxNs148.aux_lem_26905 aux_sym_8061 aux_sym_9297 (aux_sym_3104.mp h_step_52400).1)
        ((aux_sym_6520 B hB).mono (aux_sym_6762 (aux_sym_352 B R) Prod.fst)) ((aux_sym_6060 R hR).mono (aux_sym_6762 (aux_sym_352 B R) Prod.snd)) aux_sym_3413]
      exact h_step_10642 h_step_18927 (h_step_20903 B hB) (aux_sym_6520 B hB) ((aux_sym_6060 R hR).mono (aux_sym_6762 (aux_sym_352 R T) Prod.fst))
        (aux_sym_3413.mono (aux_sym_6762 (aux_sym_352 R T) Prod.snd))
    rw [r1, r2]
    calc dist (P B ⊞₂ (M R ⊞₂ h T₀)) (P B ⊞₂ (M R ⊞₂ h T))
        ≤ dist (P B) (P B) + dist (M R ⊞₂ h T₀) (M R ⊞₂ h T) := aux_sym_10020.dist_lem_19 _ _ _ _
      _ = dist (h T₀ ⊞₂ M R) (h T ⊞₂ M R) := by
          rw [dist_self, zero_add, aux_sym_10020.aux_sym_7494 (M R) (h T₀), aux_sym_10020.aux_sym_7494 (M R) (h T)]
      _ ≤ δ := h_step_27897
  have h_step_18674 : P B₀ ⊞₂ P T₀ = P T₀ ⊞₂ P B' := by
    have h_step_42892 : (fun ω => B₀ ω + T₀ ω) = B' :=
      funext fun ω => show B ω - R ω + (R ω + T ω) = B ω + T ω by abel
    rw [aux_sym_10020.aux_sym_7494 (P T₀) (P B'), ← h_step_42892]
    exact (h_step_40482 B₀ T₀ h_step_45503).symm
  have h_step_5485 : (P T₀ ⊞₂ P B') ⊞₂ K • aux_sym_9505 W (aux_sym_352 B T) = (P R ⊞₂ P B') ⊞₂ K • aux_sym_9505 W (aux_sym_352 B T) := by
    have aux_sym_5181 : Setoid.ker (aux_sym_352 B T) = Setoid.ker (aux_sym_352 T B') := by
      refine Setoid.ext fun ω ω' => ?_
      rw [Setoid.ker_def, Setoid.ker_def]
      constructor
      · intro h1
        have h2 : B ω = B ω' ∧ T ω = T ω' := Prod.mk.inj h1
        show (T ω, B ω + T ω) = (T ω', B ω' + T ω')
        rw [h2.1, h2.2]
      · intro h1
        have h2 : T ω = T ω' ∧ B ω + T ω = B ω' + T ω' := Prod.mk.inj h1
        have h3 := h2.2
        rw [← h2.1] at h3
        show (B ω, T ω) = (B ω', T ω')
        rw [add_right_cancel h3, h2.1]
    have hF : aux_sym_9505 W (aux_sym_352 B T) = aux_sym_9505 W (aux_sym_352 T B') := by unfold aux_sym_9505; rw [aux_sym_5181]
    have h_step_39879 : aux_sym_9505 W (aux_sym_352 T B') = aux_sym_9505 W T ⊞₂ aux_sym_9505 W B' := (aux_sym_9780 h_step_1783).1
    have aux_sym_1742 : aux_sym_1256.aux_sym_34 (aux_sym_352 T R) (K • aux_sym_9505 W T) := (aux_sym_5389 T hT).mono (aux_sym_6762 (aux_sym_352 T R) Prod.fst)
    have n1 := dist_eq_lem_155 h_step_7889 (h_step_20903 T₀ hT₀) (h_step_43354 T hT) (aux_sym_4249.AuxNs4096.AuxNs148.aux_lem_26905 aux_sym_8061 h_step_46425 h_step_3462)
      ((aux_sym_6520 T₀ hT₀).mono (aux_sym_6762 (aux_sym_352 T R) fun q => q.2 + q.1)) aux_sym_1742 (aux_sym_6520 B' hB') (aux_sym_5389 B' hB')
    have aux_sym_6544 := dist_eq_lem_155 h_step_7889 (h_step_20903 R hR) (h_step_43354 T hT) (aux_sym_4249.AuxNs4096.AuxNs148.aux_lem_26905 aux_sym_8061 h_step_46425 h_step_39422)
      ((aux_sym_6520 R hR).mono (aux_sym_6762 (aux_sym_352 T R) Prod.snd)) aux_sym_1742 (aux_sym_6520 B' hB') (aux_sym_5389 B' hB')
    have h_step_45126 : P T₀ ⊞₂ K • aux_sym_9505 W T = P R ⊞₂ K • aux_sym_9505 W T := eq_of_nnreal_lem_301 aux_sym_8061.eqv h_step_50015 hR h_step_51396 id
    rw [hF, h_step_39879, aux_sym_10020.aux_sym_7451, n1.2.2, aux_sym_6544.2.2, h_step_45126]
  obtain ⟨aux_sym_8534, h_step_23733, aux_sym_5603⟩ := AuxNs2909.aux_lem_17258 h_step_53742 h_step_4935
  have h_step_9377 : Loc (aux_sym_352 B T) := h_step_53742.1
  have h_step_40811 := aux_lem_17363 h_step_23733 h_step_9377
    (aux_lem_17363 h_step_23733 h_step_9377 (aux_lem_27129 h_step_23733 ((aux_sym_6520 B hB).mono (aux_sym_6762 (aux_sym_352 B T) Prod.fst)))
      (aux_lem_27129 h_step_23733 (aux_sym_3413.mono (aux_sym_6762 (aux_sym_352 B T) Prod.snd))))
    (aux_lem_4975 h_step_23733 ((aux_sym_6060 R hR).aux_sym_90 aux_sym_5603))
  have h_step_21579 := aux_lem_17363 h_step_23733 h_step_9377 (aux_lem_4975 h_step_23733 ((aux_sym_6520 R hR).aux_sym_90 aux_sym_5603))
    (aux_lem_27129 h_step_23733 ((aux_sym_6520 B' hB').mono (aux_sym_6762 (aux_sym_352 B T) fun q => q.1 + q.2)))
  have h_step_16045 := eq_of_nnreal_lem_479 h_step_23733 h_step_9377 h_step_40811 h_step_21579 K
  have hβ : aux_sym_6129 ((P B ⊞₂ h T) ⊞₂ M R) (P T₀ ⊞₂ P B') ≤ aux_sym_6129 ((P B ⊞₂ h T) ⊞₂ M R) (P R ⊞₂ P B') := by
    have aux_sym_7635 := aux_sym_10020.aux_lem_27896 ((P B ⊞₂ h T) ⊞₂ M R) (P T₀ ⊞₂ P B') (K • aux_sym_9505 W (aux_sym_352 B T))
    rw [h_step_5485, h_step_16045, aux_sym_10020.eq_of_nnreal_lem_359] at aux_sym_7635
    linarith
  have h_step_1523 : aux_sym_6129 ((P B ⊞₂ h T) ⊞₂ M R) (P R ⊞₂ P B') =
      aux_sym_6129 (P B ⊞₂ h T) (P B') + ∑ α, aux_sym_9833.Cone.aux_decl_156 p n (b α) (a α) := by
    have h_step_10000 : aux_sym_1256.AuxNs3846 (M R ⊞₂ P R) := by
      have := (aux_sym_9833.Cone.aux_lem_11819 S hba).aux_sym_3123 R hR
      rwa [aux_sym_9833.Cone.aux_eq_lem_7198 S hb ha hR] at this
    have aux_sym_1186 := dist_eq_lem_155 h_step_44420 (iM R hR) (h_step_20903 R hR) h_step_10000 (aux_sym_6060 R hR) (aux_sym_6520 R hR)
      (AuxNs5947.aux_sym_459 ((aux_sym_6520 B hB).mono (aux_sym_6762 (aux_sym_352 B T) Prod.fst)) (aux_sym_3413.mono (aux_sym_6762 (aux_sym_352 B T) Prod.snd)))
      ((aux_sym_6520 B' hB').mono (aux_sym_6762 (aux_sym_352 B T) fun q => q.1 + q.2))
    have aux_sym_8197 : aux_sym_6129 (M R) (P R) = ∑ α, aux_sym_9833.Cone.aux_decl_156 p n (b α) (a α) := aux_sym_9833.Cone.sum_eq_lem_225 S hb ha hR
    rw [aux_sym_10020.aux_sym_7494 (P B ⊞₂ h T) (M R), aux_sym_1186.2.1, aux_sym_8197]
    ring
  have aux_sym_7014 : aux_sym_6129 (P B) (h T) = 0 := by
    have := AuxNs2796.aux_eq_lem_7479 h_step_34316 (h_step_20903 B hB) (aux_sym_6520 B hB) (h_step_53760 T) aux_sym_3413
    rwa [aux_sym_10020.aux_sym_4274 (P B), aux_sym_10020.aux_eq_zero_lem_1076] at this
  have aux_sym_619 : aux_sym_6129 (P B') (h T) = 0 := by
    have := AuxNs2796.aux_eq_lem_7479 h_step_1783.symm (h_step_20903 B' hB') (aux_sym_6520 B' hB') (h_step_53760 T) aux_sym_3413
    rwa [aux_sym_10020.aux_sym_4274 (P B'), aux_sym_10020.aux_eq_zero_lem_1076] at this
  have h_step_25392 : aux_sym_6129 (P B ⊞₂ h T) (h T) = aux_sym_2804 (h T) ^ 2 := by
    rw [AuxNs2796.aux_eq_lem_7479 h_step_34316 (h_step_20903 B hB) (aux_sym_6520 B hB) aux_sym_3413 aux_sym_3413, aux_sym_10020.aux_sym_2604]
  have aux_sym_4386 : aux_sym_2804 (P B ⊞₂ h T) ^ 2 = N ^ 2 + aux_sym_2804 (h T) ^ 2 := by
    rw [aux_sym_10020.aux_eq_lem_15214, aux_sym_7014, aux_sym_844 B hB]; ring
  have h_step_35584 : aux_sym_2804 (P B' ⊞₂ h T) ^ 2 = N ^ 2 + aux_sym_2804 (h T) ^ 2 := by
    rw [aux_sym_10020.aux_eq_lem_15214, aux_sym_619, aux_sym_844 B' hB']; ring
  have hS0 : aux_sym_2804 (P B₀ ⊞₂ P T₀) ≤ 2 * N := by
    have h0 := aux_sym_10020.dist_lem_19 (P B₀) (P T₀) 0 0
    rw [aux_sym_10020.aux_sym_4274 (0 : W.M.F)] at h0
    have e1 : dist (P B₀) 0 = N := aux_sym_844 B₀ hB₀
    have e2 : dist (P T₀) 0 = N := aux_sym_844 T₀ hT₀
    have aux_sym_7858 : aux_sym_2804 (P B₀ ⊞₂ P T₀) = dist (P B₀ ⊞₂ P T₀) 0 := rfl
    linarith
  have hCS : aux_sym_6129 (P B₀ ⊞₂ P T₀) ((P B₀ ⊞₂ h T₀) ⊞₂ M R) - aux_sym_6129 (P B₀ ⊞₂ P T₀) ((P B ⊞₂ h T) ⊞₂ M R) ≤
      2 * N * δ :=
    (aux_sym_10020.dist_le_lem_5 _ _ _).trans (mul_le_mul hS0 h_step_21929 dist_nonneg (by linarith))
  have c1 := aux_sym_10020.aux_sym_876 (P B₀ ⊞₂ P T₀) ((P B₀ ⊞₂ h T₀) ⊞₂ M R)
  have c2 : aux_sym_6129 (P B₀ ⊞₂ P T₀) ((P B ⊞₂ h T) ⊞₂ M R) = aux_sym_6129 ((P B ⊞₂ h T) ⊞₂ M R) (P T₀ ⊞₂ P B') := by
    rw [aux_sym_10020.aux_sym_876, h_step_18674]
  have h_step_16517 := aux_sym_10020.aux_lem_27896 (P B ⊞₂ h T) (P B') (h T)
  have hd : dist (P B' ⊞₂ h T) (P B ⊞₂ h T) ^ 2 ≤ 2 * e + 4 * δ * N := by
    rw [aux_sym_10020.dist_lem, aux_sym_4386, h_step_35584, aux_sym_10020.aux_sym_876]
    linarith
  refine of_dist_lem_10 aux_sym_8061.eqv aux_sym_3413 hB h_step_34316 ?_
  show dist (P B' ⊞₂ h T) (P B ⊞₂ h T) ≤ √(2 * e + 4 * δ * N)
  calc dist (P B' ⊞₂ h T) (P B ⊞₂ h T) = √(dist (P B' ⊞₂ h T) (P B ⊞₂ h T) ^ 2) :=
        (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √(2 * e + 4 * δ * N) := Real.sqrt_le_sqrt hd

end aux_sym_10207.aux_sym_305
