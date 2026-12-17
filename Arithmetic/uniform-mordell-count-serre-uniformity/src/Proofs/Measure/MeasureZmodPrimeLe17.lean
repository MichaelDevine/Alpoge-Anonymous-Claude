module

public import Proofs.Measure.MeasureZmodPrimeDefs3
public import Proofs.Measure.MeasureZmodPrimeLe10
public import Proofs.Measure.MeasureZmodPrime20
import Proofs.Measure.MeasureZmodPrimeEq16
import Proofs.Measure.MeasurableMeasureIntegrable17

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open AuxNs112 AuxNs2598 AuxNs5822
theorem aux_le_lem_10191 (S : AuxNs3481 K (AuxNs6406 p)) {X : AuxNs112 S.src.a} {X' : AuxNs112 S.tgt.a} (hX : S.d.aux_sym_9908 X X')
    (z : S.tgt.M.F) (hz : aux_sym_6440.AuxNs5301 X'.V X'.V' z) :
    ∃ (T : AuxNs3481 K (AuxNs6406 p)) (E : Ext S T) (Φ : AuxNs473 (X.aux_decl_668 E.i) 0) (Ψ : AuxNs473 (X.aux_decl_668 E.i).aux_decl_343 0), Φ.aux_sym_8606 E.i ∧
      aux_sym_6129 (T.d.aux_sym_4638 (T.src.a.aux_sym_4638 (primeDef_163 p 0 1) Ψ.sig)) (E.i'.aux_sym_4638 z) ≤ aux_sym_6129 (T.d.aux_sym_4638 Φ.sig) (E.i'.aux_sym_4638 z) := by
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  choose Φ Ψ pos var _ _ le using fun n : ℕ =>
    aux_le_lem_6761 S.src.one S.d hX z hz (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := aux_exists_lem_128 (Ultrafilter.of atTop : Ultrafilter ℕ) S
  obtain ⟨Φ', -, ⟨h_step_16995, aux_sym_3847⟩, -, pos', var'⟩ := AuxNs473.aux_lem_21994 E hε Φ
  obtain ⟨Ψ₁, -, ⟨h_step_22592, h_step_21521⟩, -⟩ := AuxNs473.aux_lem_21994 (E.aux_sym_81 (aux_sym_358 p)) (X := X.aux_decl_343) hε Ψ
  obtain ⟨h_step_17131, h_step_41355, -⟩ := aux_eq_lem_4058 (aux_eq_lem_8906 E.i X) Ψ₁
  refine ⟨T, E.toExt, Φ', h_step_17131, ⟨fun Z => pos' Z fun n => pos n Z, fun Y => var' Y fun n => var n Y⟩, ?_⟩
  have h_step_35263 : AuxNs458 (Ultrafilter.of atTop) fun n => S.src.a.aux_sym_4638 (primeDef_163 p 0 1) (Ψ n).sig :=
    h_step_22592.aux_lem_19640 fun n => by rw [AuxStruct247.aux_sym_4638, aux_sym_3844.aux_decl_926, aux_sym_6440.aux_eq_lem_5424]
  have lim : ∀ {x : ℕ → S.src.M.F}, AuxNs458 (Ultrafilter.of atTop) x → Tendsto (fun n => aux_sym_6129 (S.d.aux_sym_4638 (x n)) z)
      (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 (aux_sym_6129 (T.d.aux_sym_4638 (E.U.lim x)) (E.i'.aux_sym_4638 z))) := fun hx => by
    rw [E.aux_eq_lem_6384 hx, E.aux_eq_lem_2926]
    exact E.U'.tendsto_nhds_lem_260 (fun _ => S.tgt.one) (hx.aux_lem_19640 fun n => aux_eq_lem_8936 _ _) (AuxNs458.const z)
  have h := le_of_tendsto_of_tendsto' ((lim h_step_35263).sub hε) (lim h_step_16995) le
  rwa [sub_zero, ← E.aux_eq_lem_13758 _ h_step_22592, ← aux_sym_3847, ← show h_step_17131.sig = E.U.lim _ from h_step_41355.trans h_step_21521] at h
namespace AuxNs2746
variable (σ : AuxNs2746 K p)
theorem aux_lem_8327 {Y γ} (h : σ.AuxNs346 Y γ) : Y.S ^ 2 = γ.measureIntegralDef_2 σ.B.m := by
  obtain ⟨T, E, Φ, -, good, -⟩ := aux_le_lem_10191 σ.S h.aux_sym_1814 0
    (((σ.B.aux_sym_8338 γ).aux_lem_27520.aux_sym_6701 _).2 (by rw [aux_eq_zero_lem_1076, aux_eq_zero_lem_1076, add_zero]))
  have h₁ := (σ.push E).aux_lem_551 (h.push E) Φ
    (aux_le_lem_6864 (aux_lem_25774 (h.push E).compat (good.1 (σ.X.f 2)) (good.1 (σ.X.h 2))))
  rwa [aux_eq_lem_657 σ.S.src.one, AuxNs6157.aux_eq_lem_11968] at h₁
private theorem eq_of_nnreal_lem_33 {l : ℝ≥0} (hl : measureNnrealDef p σ.B.m l) (Φ : AuxNs473 (l • σ.X) 0) (Ψ : AuxNs473 (l • σ.aux_decl_343.X) 0)
    (h : aux_sym_6129 (σ.S.d.aux_sym_4638 (σ.S.src.a.aux_sym_4638 (primeDef_163 p 0 1) Ψ.sig)) (σ.B.aux_sym_5807 (aux_sym_4209.const l).primeDef_69 (aux_sym_4209.const l).auxDef_13334 0) ≤
      aux_sym_6129 (σ.S.d.aux_sym_4638 Φ.sig) (σ.B.aux_sym_5807 (aux_sym_4209.const l).primeDef_69 (aux_sym_4209.const l).auxDef_13334 0)) :
    σ.S.d.aux_sym_4638 Φ.aux_sym_3452 = σ.B.aux_sym_5807 (aux_sym_4209.const l).primeDef_69 (aux_sym_4209.const l).auxDef_13334 0 := by
  set γ : aux_sym_4209 (p := p) := .const l
  obtain ⟨n₁, -, -, e₁, k₁⟩ := σ.aux_lem_5014 hl Φ
  obtain ⟨-, -, -, e₂, k₂⟩ := σ.aux_decl_343.aux_lem_5014 (by rwa [AuxNs6157.aux_eq_lem_10602]) Ψ
  have flip : ∀ δ δ', σ.aux_decl_343.B.aux_sym_5807 δ δ' 1 = σ.B.aux_sym_5807 δ' δ 1 := fun δ δ' => by
    rw [AuxNs6157.aux_sym_5807, AuxNs6157.aux_eq_lem_13704, AuxNs6157.aux_eq_lem_13704, aux_eq_lem_2885, aux_eq_lem_13608, aux_sym_7494, AuxNs6157.aux_sym_5807]
  have h₁ : aux_sym_6129 (σ.S.d.aux_sym_4638 Ψ.aux_sym_3452) (σ.B.aux_sym_5807 γ.primeDef_69 γ.auxDef_13334 1) = 0 :=
    flip _ _ ▸ (AuxNs2332.aux_sym_5807 (fun δ => k₂ δ 1 le_rfl) γ.auxDef_13334 γ.primeDef_69).2
  have h₂ : aux_sym_2804 (σ.B.aux_sym_5807 γ.primeDef_69 γ.auxDef_13334 0) ^ 2 ≤
      aux_sym_6129 (σ.S.d.aux_sym_4638 (σ.S.src.a.aux_sym_4638 (primeDef_163 p 0 1) Ψ.sig)) (σ.B.aux_sym_5807 γ.primeDef_69 γ.auxDef_13334 0) := by
    rw [σ.S.d.aux_eq_lem_14431, ← aux_lem_5775, aux_eq_lem_15209, aux_eq_lem_12625, show σ.S.d.aux_sym_4638 Ψ.sig = _ from e₂, flip, aux_sym_876, ← aux_sym_2604]
    exact (zero_add _).ge.trans ((add_le_add_left ((aux_sym_876 _ _).trans h₁).ge _).trans (aux_lem_27896 _ _ _))
  obtain ⟨k₃, h₃⟩ := (aux_lem_25638 σ.B γ.primeDef_69 γ.auxDef_13334 zero_ne_one).aux_sym_5807 γ.auxDef_13334 γ.primeDef_69
  rw [e₁, aux_sym_876 (_ ⊞₂ _), (σ.B.aux_lem_14124 _ _ 1).aux_lem_27896 (AuxNs2332.aux_sym_5807 (fun δ => k₁ δ 1 le_rfl) _ _).1 k₃, h₃, add_zero,
    aux_sym_876 _ (σ.S.d.aux_sym_4638 Φ.aux_sym_3452)] at h
  refine aux_eq_lem_10541 (le_of_eq ?_) (h₂.trans h)
  rw [AuxNs1852.aux_sym_4638, aux_eq_lem_5348, n₁, σ.aux_lem_8327 (σ.aux_lem_27231 l), ← (σ.B.aux_lem_14124 _ _ 0).aux_sym_4301,
    σ.B.aux_eq_lem_3606 σ.S.tgt.one]
theorem eq_of_nnreal_lem_323 {l : ℝ≥0} (hl : measureNnrealDef p σ.B.m l) :
    ∃ (T : AuxNs3481 K (AuxNs6406 p)) (E : Ext σ.S T) (Φ : AuxNs473 ((l • σ.X).aux_decl_668 E.i) 0), Φ.aux_sym_8606 E.i ∧
      T.d.aux_sym_4638 Φ.aux_sym_3452 = (σ.push E).B.aux_sym_5807 (aux_sym_4209.const l).primeDef_69 (aux_sym_4209.const l).auxDef_13334 0 := by
  set γ : aux_sym_4209 (p := p) := .const l
  have keep := fun δ => (σ.B.aux_sym_258 δ γ).aux_lem_11901
  have hz : aux_sym_6440.AuxNs5301 (σ.B.aux_sym_8338 γ).V (σ.B.aux_sym_8338 γ).V' (σ.B.aux_sym_5807 γ.primeDef_69 γ.auxDef_13334 0) := (σ.B.aux_sym_8338 γ).aux_lem_27520.aux_lem_29127
    (by simpa only [AuxNs4995.zmod_eq_lem_25] using (keep γ.primeDef_69 (0 : ZMod p)).2.1) (keep γ.auxDef_13334 OnePoint.infty).2.2
  obtain ⟨T, E, Φ, Ψ, good, le⟩ := aux_le_lem_10191 σ.S (σ.aux_lem_27231 l).aux_sym_1814 _ hz
  obtain ⟨Φ', h_step_21080, h_step_29648⟩ := aux_eq_lem_4058 (eq_of_nnreal_lem_521 E.i l σ.X) Φ
  obtain ⟨h_step_17131, h_step_35557, -⟩ := aux_eq_lem_4058 ((congrArg AuxNs112.aux_decl_343 (eq_of_nnreal_lem_521 E.i l σ.X)).trans (eq_of_nnreal_lem_296 l _)) Ψ
  have aux_sym_5807 : (σ.push E).B.aux_sym_5807 γ.primeDef_69 γ.auxDef_13334 0 = E.i'.aux_sym_4638 (σ.B.aux_sym_5807 γ.primeDef_69 γ.auxDef_13334 0) := by
    rw [AuxNs6157.aux_sym_5807, AuxNs6157.aux_eq_lem_7663, AuxNs6157.aux_eq_lem_7663]
    exact (aux_sym_1736 _ _ _ _).symm
  refine ⟨T, E, Φ, good, h_step_29648 ▸ (σ.push E).eq_of_nnreal_lem_33 (by rwa [AuxNs6157.aux_eq_lem_11968]) Φ' h_step_17131 ?_⟩
  rwa [aux_sym_5807, h_step_21080, h_step_35557]
private theorem aux_lem_14106 {l : ℝ≥0} (hl : 0 < l) {G γ} (h : σ.AuxNs346 G γ) {C : ℝ≥0} (hG : Le G (C • σ.X)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ∃ Y₁ Y₂, AuxNs3724 (l • σ.X) (ε • G) Y₁ ∧ AuxNs3724 (ε • G) Y₂ (l • σ.X) ∧
      σ.AuxNs346 Y₁ ((aux_sym_4209.const l).add (γ.smul ε)) ∧ σ.AuxNs346 Y₂ ((aux_sym_4209.const l).aux_decl_180 (γ.smul ε)) := by
  obtain ⟨R, hR⟩ := AuxNs4995.aux_sym_385 γ
  have small : ∀ c : ℝ≥0, ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ε * c ≤ l := fun c =>
    (((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).eventually_le_const hl).filter_mono nhdsWithin_le_nhds
  filter_upwards [small C, small R] with ε h₁ h₂
  have cG : AuxNs415 (ε • G) σ.X := by simpa only [AuxNs112.nnreal_eq_lem] using h.compat.symm.smul ε 1
  have aux_sym_8599 := (σ.aux_lem_27231 l).compat.symm
  have c := h.compat.smul l ε
  have h_step_20665 : σ.S.d.aux_sym_9908 (ε • G) (σ.B.aux_sym_8338 (γ.smul ε)) := (h.aux_sym_1814.smul ε).congr ⟨rfl, rfl⟩
    ⟨(σ.B.smul ε γ _ fun _ => rfl).1.symm, (σ.B.smul ε γ _ fun _ => rfl).2.symm⟩
  have le := hG.smul ε
  rw [AuxNs112.eq_of_nnreal_lem_3] at le
  obtain ⟨Y₂, s₂⟩ := le.trans (aux_lem_6993 σ.X h₁) c.symm
  exact ⟨_, Y₂, aux_lem_16033 c, s₂, ⟨((aux_lem_16033 c).aux_sym_258 aux_sym_8599 cG).symm,
      (σ.aux_lem_27231 l).aux_sym_1814.aux_sym_39 h_step_20665 (aux_lem_16033 c) (σ.B.add _ _ _ fun _ => rfl)⟩, (s₂.aux_lem_25335 cG aux_sym_8599).symm,
    h_step_20665.aux_lem_28 (σ.aux_lem_27231 l).aux_sym_1814 s₂ (AuxNs4995.aux_lem_10236 σ.B fun μ hμ =>
      (add_tsub_cancel_of_le ((mul_le_mul_right (hR μ hμ) ε).trans h₂)).symm)⟩
theorem of_nnreal_lem_38 {l : ℝ≥0} (hl : measureNnrealDef p σ.B.m l) {G γ} (h : σ.AuxNs346 G γ) {C : ℝ≥0} (hG : Le G (C • σ.X))
    {N : aux_sym_3844.{0} K} {a' : AuxStruct247 (AuxNs6406 p) N} (i : AuxNs651 σ.S.src.a a') (Φ : AuxNs473 ((l • σ.X).aux_decl_668 i) 0) (hΦ : Φ.aux_sym_8606 i) :
    Φ.AuxNs5286 (G.aux_decl_668 i) 0 := by
  have := σ.B.fin
  have hN : N.aux_sym_127 = 1 := (aux_eq_lem_13353 i.aux_sym_10573.toAuxStruct334).trans σ.S.src.one
  have c : AuxNs415 (G.aux_decl_668 i) ((l • σ.X).aux_decl_668 i) :=
    (aux_iff_lem_1316 i).2 (by simpa only [AuxNs112.nnreal_eq_lem] using h.compat.symm.smul 1 l)
  have h₀ : aux_sym_3781 ((G.aux_decl_668 i).f 0) ((G.aux_decl_668 i).h 0) Φ.H₀ ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (le_of_tendsto_eventually_lem_3 (D := 4 * ((p + 1) * aux_sym_2804 ((G.aux_decl_668 i).f 0)) ^ 2)
      (tendsto_nhds_of_measure_lem_2 σ.B.m σ.B.supp hl γ) ?_) (show (0 : ℝ) < 2 * (p + 1) by positivity)
    filter_upwards [σ.aux_lem_14106 hl.1 h hG] with ε ⟨Y₁, Y₂, s₁, s₂, h₁, h₂⟩
    have le := aux_le_lem_6708 hN (aux_lem_31138 s₁ i) (aux_lem_31138 s₂ i) (hΦ.2 Y₁) (hΦ.2 Y₂)
    rw [aux_eq_lem_657 σ.S.src.one, aux_eq_lem_657 σ.S.src.one, aux_eq_lem_657 σ.S.src.one, σ.aux_lem_8327 h₁, σ.aux_lem_8327 h₂, σ.aux_lem_8327 (σ.aux_lem_27231 l),
      eq_of_nnreal_lem_521 i ε, aux_sym_3781, f, AuxNs112.h, eq_of_nnreal_lem_293, eq_of_nnreal_lem_58, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, aux_eq_lem_14871] at le
    rw [aux_sym_3781]
    linarith
  have hV : aux_sym_6440.AuxNs5301 (G.aux_decl_668 i).V (G.aux_decl_668 i).V' Φ.H₀ :=
    aux_lem_29043 c ((aux_eq_lem_4795 G i).1 ▸ hΦ.1 _) ((aux_eq_lem_4795 G i).2 ▸ hΦ.1 _)
  intro j hj
  interval_cases j
  · exact h₀
  · exact aux_le_lem_6864 (aux_lem_19135 ((aux_lem_22008 _ 0).aux_lem_31647 (neg_nonpos.1 h₀)) hV)
  · exact aux_le_lem_6864 (aux_lem_25774 c (hΦ.1 (G.f 2)) (hΦ.1 (G.h 2)))
end AuxNs2746

end aux_sym_4249.aux_sym_1256
