module

public import Proofs.Measure.MeasureZmodPrimeDefs15
public import Proofs.Measure.MeasureZmodPrimeLe50
public import Proofs.Measure.MeasureZmodPrime89
import Proofs.Measure.MeasureZmodPrimeEq49
import Proofs.Measure.MeasurableMeasureIntegrable88

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open AuxNs112 AuxNs2598 AuxNs5822
private theorem tendsto_nhds_lem_11 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
theorem aux_le_lem_10191 (S : AuxNs3481 K (AuxNs6406 p)) {X : AuxNs112 S.src.a} {X' : AuxNs112 S.tgt.a}
    (hX : S.d.aux_sym_9908 X X')
    (z : S.tgt.M.F) (hz : aux_sym_6440.AuxNs5301 X'.V X'.V' z) :
    ∃ (T : AuxNs3481 K (AuxNs6406 p)) (E : Ext S T) (Φ : AuxNs473 (X.aux_decl_668 E.i) 0) (Ψ : AuxNs473 (X.aux_decl_668 E.i).aux_decl_343 0),
      Φ.aux_sym_8606 E.i ∧ aux_sym_6129 (T.d.aux_sym_4638 (T.src.a.aux_sym_4638 (primeDef_163 p 0 1) Ψ.sig)) (E.i'.aux_sym_4638 z) ≤
        aux_sym_6129 (T.d.aux_sym_4638 Φ.sig) (E.i'.aux_sym_4638 z) := by
  choose Φ Ψ pos var _ _ le using fun n : ℕ =>
    aux_le_lem_6761 S.src.one S.d hX z hz (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := aux_exists_lem_128 (hyperfilter ℕ) S
  obtain ⟨Φ', -, ⟨h_step_16995, hΦ⟩, -, hpos, h_step_18435⟩ := AuxNs473.aux_lem_21994 E tendsto_nhds_lem_11 Φ
  obtain ⟨h_step_17131, -, ⟨h_step_22592, hΨ⟩, -⟩ := AuxNs473.aux_lem_21994 (E.aux_sym_81 (aux_sym_358 p)) tendsto_nhds_lem_11 Ψ
  refine ⟨T, E.toExt, Φ', ?_⟩
  rw [← aux_eq_lem_8906]
  refine ⟨h_step_17131, ⟨fun Z => hpos Z (pos · Z), fun Y => h_step_18435 Y (var · Y)⟩, ?_⟩
  have aux_sym_8248 : AuxNs458 (hyperfilter ℕ) fun n => S.src.a.aux_sym_4638 (primeDef_163 p 0 1) (Ψ n).sig :=
    h_step_22592.aux_lem_19640 fun n => aux_sym_3844.aux_eq_lem_3425 _ _ _
  have lim : ∀ {x : ℕ → S.src.M.F}, AuxNs458 (hyperfilter ℕ) x →
      Tendsto (fun n => aux_sym_6129 (S.d.aux_sym_4638 (x n)) z) (hyperfilter ℕ)
        (𝓝 (aux_sym_6129 (T.d.aux_sym_4638 (E.U.lim x)) (E.i'.aux_sym_4638 z))) :=
    fun hx => by
      rw [E.aux_eq_lem_6384 hx, E.aux_eq_lem_2926]
      exact E.U'.tendsto_nhds_lem_260 (fun _ => S.tgt.one) (hx.aux_lem_19640 fun n => aux_eq_lem_8936 _ _) (AuxNs458.const z)
  have L := (lim aux_sym_8248).sub tendsto_nhds_lem_11
  rw [sub_zero, ← E.aux_eq_lem_13758 _ h_step_22592] at L
  erw [hΦ, hΨ]
  exact le_of_tendsto_of_tendsto' L (lim h_step_16995) le
namespace AuxNs2746
variable (σ : AuxNs2746 K p)
theorem aux_lem_8327 {Y γ} (h : σ.AuxNs346 Y γ) : Y.S ^ 2 = γ.measureIntegralDef_2 σ.B.m := by
  have hc : ∀ i k, AuxNs415 (![Y, σ.X] i) (![Y, σ.X] k) := by
    simp [Fin.forall_fin_two, h.compat, h.compat.symm, AuxNs112.aux_sym_9629]
  choose Φ _ _ aux_sym_4773 _ using fun n : ℕ =>
    aux_le_lem_3686 σ.S.src.one ![Y, σ.X] hc 0 (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := aux_exists_lem_128 (hyperfilter ℕ) σ.S
  obtain ⟨Φ', -, -, hK, -⟩ := AuxNs473.aux_lem_21994 E tendsto_nhds_lem_11 Φ
  have sq := (σ.push E.toExt).aux_lem_551 (h.push E.toExt) Φ' (hK σ.X (aux_sym_4773 · 1) 2 le_rfl)
  rwa [aux_eq_lem_657 σ.S.src.one, AuxNs6157.aux_eq_lem_11968] at sq
private theorem eq_of_nnreal_lem_33 {l : ℝ≥0} (hl : measureNnrealDef p σ.B.m l) (Φ : AuxNs473 (l • σ.X) 0)
    (Ψ : AuxNs473 (l • σ.aux_decl_343.X) 0)
    (h : aux_sym_6129 (σ.S.d.aux_sym_4638 (σ.S.src.a.aux_sym_4638 (primeDef_163 p 0 1) Ψ.sig))
        (σ.B.aux_sym_5807 (aux_sym_4209.const l).primeDef_69 (aux_sym_4209.const l).auxDef_13334 0) ≤
      aux_sym_6129 (σ.S.d.aux_sym_4638 Φ.sig) (σ.B.aux_sym_5807 (aux_sym_4209.const l).primeDef_69 (aux_sym_4209.const l).auxDef_13334 0)) :
    σ.S.d.aux_sym_4638 Φ.aux_sym_3452 = σ.B.aux_sym_5807 (aux_sym_4209.const l).primeDef_69 (aux_sym_4209.const l).auxDef_13334 0 := by
  obtain ⟨n1, -, -, h_step_7331, aux_sym_1099⟩ := σ.aux_lem_5014 hl Φ
  obtain ⟨-, -, -, h_step_54039, h_step_46927⟩ := σ.aux_decl_343.aux_lem_5014 (by simpa using hl) Ψ
  set γ := aux_sym_4209.const (p := p) l
  have aux_sym_9569 := aux_lem_25638 σ.B γ.primeDef_69 γ.auxDef_13334 zero_ne_one
  have aux_sym_7311 : σ.aux_decl_343.B.aux_sym_5807 γ.auxDef_13334 γ.primeDef_69 1 = σ.B.aux_sym_5807 γ.primeDef_69 γ.auxDef_13334 1 := by
    simp only [AuxNs6157.aux_sym_5807, AuxNs6157.aux_eq_lem_13704, aux_eq_lem_2885, aux_eq_lem_13608]
    exact aux_sym_7494 _ _
  have e1 := (σ.B.aux_lem_14124 γ.auxDef_13334 γ.primeDef_69 1).aux_lem_27896 (AuxNs2332.aux_sym_5807 (fun δ => aux_sym_1099 δ 1 le_rfl) _ _).1
    (aux_sym_9569.aux_sym_5807 _ _).1
  rw [← h_step_7331, (aux_sym_9569.aux_sym_5807 _ _).2, add_zero] at e1
  rw [AuxNs1852.aux_eq_lem_14431] at h
  change aux_sym_6129 (σ.S.tgt.a.aux_sym_4638 _ (σ.aux_decl_343.S.d.aux_sym_4638 Ψ.sig)) _ ≤ _ at h
  rw [h_step_54039, aux_sym_7311, aux_lem_7942, aux_lem_5775] at h
  refine aux_eq_lem_10541 (le_of_eq ?_) ?_
  · rw [AuxNs1852.aux_sym_4638, aux_eq_lem_5348, n1, σ.aux_lem_8327 (σ.aux_lem_27231 l), ← σ.B.aux_eq_lem_3606 σ.S.tgt.one γ 0,
      AuxNs6157.integral_eq_lem_35, AuxNs6157.integral_eq_lem_35]
    congr 1
    ext
    ring
  · rw [aux_sym_876, ← e1, aux_sym_876]
    refine le_trans ?_ h
    rw [aux_sym_876]
    refine le_trans (le_of_eq ?_) (aux_lem_27896 _ _ _)
    rw [aux_sym_2604, ← sub_eq_iff_eq_add, sub_self, eq_comm, ← aux_lem_5775, aux_eq_lem_15209, aux_sym_876, ← aux_sym_7311]
    exact (AuxNs2332.aux_sym_5807 (B := σ.aux_decl_343.B) (fun δ => h_step_46927 δ 1 le_rfl) _ _).2
theorem eq_of_nnreal_lem_323 {l : ℝ≥0} (hl : measureNnrealDef p σ.B.m l) :
    ∃ (T : AuxNs3481 K (AuxNs6406 p)) (E : Ext σ.S T) (Φ : AuxNs473 ((l • σ.X).aux_decl_668 E.i) 0), Φ.aux_sym_8606 E.i ∧
      T.d.aux_sym_4638 Φ.aux_sym_3452 = (σ.push E).B.aux_sym_5807 (aux_sym_4209.const l).primeDef_69 (aux_sym_4209.const l).auxDef_13334 0 := by
  set γ := aux_sym_4209.const (p := p) l
  have hc := fun δ => (σ.B.aux_sym_258 δ γ).congr ⟨rfl, rfl⟩ (σ.B.of_nnreal_lem_358 l)
  obtain ⟨T, E, Φ, Ψ, good, le⟩ := aux_le_lem_10191 σ.S (σ.aux_sym_1814.smul l) (σ.B.aux_sym_5807 γ.primeDef_69 γ.auxDef_13334 0)
    ((l • σ.X').aux_lem_27520.aux_lem_29127
      (by simpa [zmodDef_275, AuxNs112.f] using ((hc γ.primeDef_69).aux_lem_11901 (0 : ZMod p)).2.1)
      ((hc γ.auxDef_13334).aux_lem_11901 OnePoint.infty).2.2)
  obtain ⟨Φ₁, s₁, b₁⟩ := aux_eq_lem_4058 (eq_of_nnreal_lem_521 E.i l σ.X) Φ
  obtain ⟨Ψ₁, s₂, -⟩ :=
    aux_eq_lem_4058 ((congrArg AuxNs112.aux_decl_343 (eq_of_nnreal_lem_521 E.i l σ.X)).trans (eq_of_nnreal_lem_296 l _)) Ψ
  have aux_sym_5807 : (σ.push E).B.aux_sym_5807 γ.primeDef_69 γ.auxDef_13334 0 = E.i'.aux_sym_4638 (σ.B.aux_sym_5807 γ.primeDef_69 γ.auxDef_13334 0) := by
    rw [AuxNs6157.aux_sym_5807, AuxNs6157.aux_sym_5807, AuxNs6157.aux_eq_lem_7663, AuxNs6157.aux_eq_lem_7663]
    exact (aux_sym_1736 _ _ _ _).symm
  refine ⟨T, E, Φ, good, ?_⟩
  rw [← b₁]
  exact (σ.push E).eq_of_nnreal_lem_33 (by simpa using hl) Φ₁ Ψ₁ (by rw [s₁, s₂, aux_sym_5807]; exact le)
private theorem aux_lem_14106 {l : ℝ≥0} (hl : 0 < l) {G γ} (h : σ.AuxNs346 G γ) {C : ℝ≥0}
    (hG : Le G (C • σ.X)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ∃ Y₁ Y₂, AuxNs3724 (l • σ.X) (ε • G) Y₁ ∧ AuxNs3724 (ε • G) Y₂ (l • σ.X) ∧
      σ.AuxNs346 Y₁ ((aux_sym_4209.const l).add (γ.smul ε)) ∧ σ.AuxNs346 Y₂ ((aux_sym_4209.const l).aux_decl_180 (γ.smul ε)) := by
  obtain ⟨R, hR⟩ := AuxNs4995.aux_sym_385 γ
  filter_upwards [nhdsWithin_le_nhds
    (((show Continuous fun ε : ℝ≥0 => ε * (C + R) by fun_prop).tendsto' 0 0 (zero_mul _)).eventually
      (gt_mem_nhds hl))] with ε hε
  have hX := (σ.aux_lem_27231 l).compat.symm
  have hG' : AuxNs415 (ε • G) σ.X := by simpa only [AuxNs112.nnreal_eq_lem] using h.compat.symm.smul ε 1
  have hc := h.compat.smul l ε
  have cG : σ.S.d.aux_sym_9908 (ε • G) (σ.B.aux_sym_8338 (γ.smul ε)) := by
    have e := σ.B.smul ε γ (γ.smul ε) fun _ => rfl
    exact (h.aux_sym_1814.smul ε).congr ⟨rfl, rfl⟩ ⟨e.1.symm, e.2.symm⟩
  have h_step_52735 := (mul_le_mul_of_nonneg_left le_self_add zero_le').trans hε.le
  obtain ⟨Y₂, h_step_2773⟩ :=
    (hG.smul ε).trans (by rw [AuxNs112.eq_of_nnreal_lem_3]; exact AuxNs112.aux_lem_6993 σ.X h_step_52735) hc.symm
  refine ⟨_, Y₂, aux_lem_16033 hc, h_step_2773, ⟨((aux_lem_16033 hc).aux_sym_258 hX hG').symm, ?_⟩,
    ⟨(h_step_2773.aux_lem_25335 hG' hX).symm, ?_⟩⟩
  · exact (σ.aux_lem_27231 l).aux_sym_1814.aux_sym_39 cG (aux_lem_16033 hc) (σ.B.add _ _ _ fun _ => rfl)
  · exact cG.aux_lem_28 (σ.aux_lem_27231 l).aux_sym_1814 h_step_2773 (σ.B.aux_lem_4160 fun μ hμ => (add_tsub_cancel_of_le
    ((mul_le_mul_of_nonneg_left ((hR μ hμ).trans le_add_self) zero_le').trans hε.le)).symm)
theorem of_nnreal_lem_38 {l : ℝ≥0} (hl : measureNnrealDef p σ.B.m l) {G γ} (h : σ.AuxNs346 G γ) {C : ℝ≥0}
    (hG : Le G (C • σ.X)) {N : aux_sym_3844.{0} K} {a' : AuxStruct247 (AuxNs6406 p) N} (i : AuxNs651 σ.S.src.a a')
    (Φ : AuxNs473 ((l • σ.X).aux_decl_668 i) 0) (hΦ : Φ.aux_sym_8606 i) :
    Φ.AuxNs5286 (G.aux_decl_668 i) 0 := by
  have hN : N.aux_sym_127 = 1 := (aux_eq_lem_13353 i.aux_sym_10573.toAuxStruct334).trans σ.S.src.one
  have hc : AuxNs415 (G.aux_decl_668 i) ((l • σ.X).aux_decl_668 i) :=
    (aux_iff_lem_1316 i).2 (by simpa only [AuxNs112.nnreal_eq_lem] using h.compat.symm.smul 1 l)
  have := σ.B.fin
  have c0 : 2 * ((p : ℝ) + 1) * aux_sym_3781 ((G.aux_decl_668 i).f 0) ((G.aux_decl_668 i).h 0) Φ.H₀ ≤ 0 := by
    refine le_of_tendsto_eventually_lem_3 (D := 4 * ((p + 1) * aux_sym_2804 ((G.aux_decl_668 i).f 0)) ^ 2)
      (tendsto_nhds_of_measure_lem_2 σ.B.m σ.B.supp hl γ) ?_
    filter_upwards [σ.aux_lem_14106 hl.1 h hG] with ε ⟨Y₁, Y₂, s₁, s₂, h₁, h₂⟩
    have b := aux_le_lem_6708 hN (aux_lem_31138 s₁ i) (aux_lem_31138 s₂ i) (hΦ.2 Y₁) (hΦ.2 Y₂)
    rw [aux_eq_lem_657 σ.S.src.one, aux_eq_lem_657 σ.S.src.one, aux_eq_lem_657 σ.S.src.one, σ.aux_lem_8327 h₁, σ.aux_lem_8327 h₂,
      σ.aux_lem_8327 (σ.aux_lem_27231 l), eq_of_nnreal_lem_521 i ε G, aux_sym_3781, AuxNs112.f, AuxNs112.h, eq_of_nnreal_lem_293, eq_of_nnreal_lem_58,
      eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, aux_eq_lem_14871] at b
    rw [aux_sym_3781, AuxNs112.f, AuxNs112.h]
    nlinarith [b]
  have zero := nonpos_of_mul_nonpos_right c0 (by positivity)
  have h2 := aux_lem_25774 hc (hΦ.1 (G.f 2)) (hΦ.1 (G.h 2))
  have hV := aux_lem_29043 hc (by rw [(aux_eq_lem_4795 G i).1]; exact hΦ.1 G.V)
    (by rw [(aux_eq_lem_4795 G i).2]; exact hΦ.1 G.V')
  have o := aux_lem_22008 (G.aux_decl_668 i) 0
  have h1 :=
    aux_lem_19135 ((o.aux_sym_6701 _).2 (le_antisymm (o.aux_le_lem_6218 _) (by rw [aux_sym_3781] at zero; linarith))) hV
  intro j hj
  interval_cases j
  · exact zero
  · exact aux_le_lem_6864 h1
  · exact aux_le_lem_6864 h2
end AuxNs2746

end aux_sym_4249.aux_sym_1256
