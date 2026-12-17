module

public import Proofs.Measure.MeasureZmodPrimeLe50
public import Proofs.Measure.MeasureZmodPrime89
public import Proofs.Measure.MeasureZmodPrimeExists2
public import Proofs.Measure.MeasurePrimeFilterNeZero3
public import Proofs.Measure.MeasureZmodPrimeEq65
import Proofs.Measure.MeasureLinIndepZmod
import Proofs.Measure.MeasureZmodPrime85

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open AuxNs112
private theorem aux_le_lem_2330 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ u w : X}
    (hu : aux_sym_2804 u ^ 2 ≤ aux_sym_6129 σ u) (hw : aux_sym_2804 w ^ 2 ≤ aux_sym_6129 σ w) (h : aux_sym_6129 u w ≤ 0) :
    aux_sym_2804 u ^ 2 + aux_sym_2804 w ^ 2 ≤ aux_sym_2804 σ ^ 2 := by
  nlinarith [aux_lem_27896 σ u w, aux_eq_lem_15214 u w, (le_abs_self _).trans (aux_le_lem_2748 σ (u ⊞₂ w)),
    sq_nonneg (aux_sym_2804 σ - aux_sym_2804 (u ⊞₂ w)), aux_sym_6881 σ, aux_sym_6881 (u ⊞₂ w)]

open MeasureZmodNs104 in
theorem aux_le_lem_1540 {h_step_47882 O₁ : AuxNs12 K (AuxNs6406 p)} (j : AuxNs651 h_step_47882.a O₁.a) (hc : AuxNs37 h_step_47882.a)
    {ι : Type} [Fintype ι] (𝒢 : ι → AuxNs112 h_step_47882.a) (h : ∀ i k, AuxNs415 (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O₂ : AuxNs12 K (AuxNs6406 p)) (i : AuxNs651 O₁.a O₂.a) (Φ : AuxNs473 (((𝒢 i₀).aux_decl_668 j).aux_decl_668 i) 0),
      (∀ k, Φ.AuxNs5286 (((𝒢 k).aux_decl_668 j).aux_decl_668 i) 0) ∧
      aux_sym_2804 Φ.aux_sym_3452 ^ 2 ≤ (((𝒢 i₀).aux_decl_668 j).aux_decl_668 i).S ^ 2 / 2 := by
  obtain ⟨T, ⟨E⟩⟩ := aux_exists_lem_128 (hyperfilter ℕ) O₁.aux_sym_8607
  choose Φ Ψ hst h_step_47818 h_step_26491 using fun n : ℕ =>
    aux_le_lem_3686 h_step_47882.one 𝒢 h i₀ (Nat.one_div_pos_of_nat (n := n))
  have t0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  obtain ⟨Φ', ⟨aux_sym_8463, hu⟩, ⟨aux_sym_7758, hs⟩, hk, -⟩ :=
    AuxNs473.aux_lem_21994 E t0 fun n => (Φ n).map h_step_47882.one j
  obtain ⟨h_step_17131, ⟨aux_sym_5955, aux_sym_6589⟩, ⟨aux_sym_8248, hw⟩, -⟩ :=
    AuxNs473.aux_lem_21994 (E.aux_sym_81 (aux_sym_358 p)) t0 fun n => (Ψ n).map h_step_47882.one (j.aux_sym_81 (aux_sym_358 p))
  refine ⟨T.src, E.i, Φ', fun k => hk _ fun n => (Φ n).aux_lem_8495 h_step_47882.one j (h_step_47818 n k), ?_⟩
  set g := primeDef_163 p 0 1
  have tg : AuxNs458 (hyperfilter ℕ) fun n => O₁.a.aux_sym_4638 g ((Ψ n).map h_step_47882.one (j.aux_sym_81 (aux_sym_358 p))).aux_sym_3452 :=
    AuxNs458.aux_lem_19640 aux_sym_5955 fun n => aux_sym_3844.aux_eq_lem_3425 _ _ _
  have h_step_4472 : T.src.a.aux_sym_4638 g h_step_17131.aux_sym_3452 = E.U.lim _ := aux_sym_6589 ▸ E.aux_eq_lem_13758 g aux_sym_5955
  have pr : ∀ n, aux_sym_6129 ((Φ n).map h_step_47882.one j).aux_sym_3452 (O₁.a.aux_sym_4638 g ((Ψ n).map h_step_47882.one (j.aux_sym_81 (aux_sym_358 p))).aux_sym_3452) =
      aux_sym_6129 (Φ n).aux_sym_3452 (h_step_47882.a.aux_sym_4638 g (Ψ n).aux_sym_3452) := fun n => by
    rw [AuxNs473.aux_eq_lem_14369, AuxNs473.aux_eq_lem_14369]
    exact (congrArg _ (j.aux_eq_lem_14431 g _).symm).trans (aux_eq_lem_3308 j _ _)
  have hip : aux_sym_6129 Φ'.aux_sym_3452 (T.src.a.aux_sym_4638 g h_step_17131.aux_sym_3452) ≤ 0 := by
    refine le_of_tendsto_of_tendsto' (hu ▸ h_step_4472 ▸ E.U.tendsto_nhds_lem_260 (fun _ => O₁.one) aux_sym_8463 tg)
      (by have := t0.mul (E.U.tendsto_nhds_lem_254 (fun _ => O₁.one) aux_sym_5955); rwa [zero_mul] at this) fun n => ?_
    rw [pr, AuxNs473.aux_eq_lem_14369, aux_eq_lem_3315]
    exact (Φ n).aux_le_lem_4747 h_step_47882.one hc (hst n) (Ψ n)
  have h_step_12413 : aux_sym_2804 (T.src.a.aux_sym_4638 g h_step_17131.aux_sym_3452) ^ 2 ≤ aux_sym_6129 Φ'.sig (T.src.a.aux_sym_4638 g h_step_17131.aux_sym_3452) := by
    rw [AuxNs5822.aux_eq_lem_12625, ← h_step_17131.aux_eq_lem_3890]
    refine le_of_tendsto_of_tendsto'
      (by have := (hw ▸ aux_sym_6589 ▸ E.U.tendsto_nhds_lem_260 (fun _ => O₁.one) aux_sym_8248 aux_sym_5955).sub t0; rwa [sub_zero] at this)
      (hs ▸ h_step_4472 ▸ E.U.tendsto_nhds_lem_260 (fun _ => O₁.one) aux_sym_7758 tg) fun n => ?_
    simp only [AuxNs473.aux_eq_lem_947, AuxNs473.aux_eq_lem_14369]
    change aux_sym_6129 (j.aux_sym_4638 _) (j.aux_sym_4638 _) - _ ≤ aux_sym_6129 (j.aux_sym_4638 _) (O₁.a.aux_sym_4638 g (j.aux_sym_4638 _))
    rw [← j.aux_eq_lem_14431, aux_eq_lem_3308, aux_eq_lem_3308]
    exact h_step_26491 n
  have key := aux_le_lem_2330 (le_of_eq (Φ'.aux_eq_lem_3890).symm) h_step_12413 hip
  have hΨ := h_step_17131.aux_le_lem_4580 T.src.one
  simp only [Φ'.aux_eq_lem_11214 T.src.one, AuxNs5822.aux_eq_lem_12625, aux_eq_lem_657 O₁.one, aux_eq_lem_657 h_step_47882.one,
    aux_eq_lem_5670 h_step_47882.one] at hΨ key ⊢
  linarith

theorem aux_decl_366 (O : AuxNs12 K (AuxNs6406 p)) {ι : Type} [Fintype ι] (𝒢 : ι → AuxNs112 O.a)
    (h : ∀ i k, AuxNs415 (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O' : AuxNs12 K (AuxNs6406 p)) (d : AuxNs1852 O.a O'.a) (𝒢' : ι → AuxNs112 O'.a) (P : AuxNs112 O'.a),
      (∀ i, d.aux_sym_9908 (𝒢 i) (𝒢' i)) ∧ (∀ i, AuxNs415 (𝒢' i) P) ∧ AuxNs6722 (𝒢' i₀) P := by
  obtain ⟨O₁, h_step_47882, d, j, h_step_48657, hc, hd⟩ := aux_exists_lem_227 O 𝒢 h
  obtain ⟨O₂, i, Φ, hk, hb⟩ := aux_le_lem_1540 j hc h_step_48657
    (fun i k => (aux_iff_lem_1316 j).1 ((hd i).aux_sym_258 (hd k) (h i k)).1) i₀
  obtain ⟨T, ⟨σ⟩⟩ := aux_lem_3381 auxDef_5722 O₂.aux_sym_8607
  obtain ⟨Φ₁, hΦ₁⟩ : ∃ Φ₁, Φ₁ = Φ.map O₂.one σ.E.i := ⟨_, rfl⟩
  obtain ⟨h_step_39147, c, b', hg, hb'⟩ := aux_eq_lem_10699 (T.src.aux_sym_81 (aux_sym_1669 p auxDef_5722)) Φ₁.b Φ₁.aux_eq_lem_14750
  obtain ⟨Q, hQ, aux_sym_3399, hs, hdist, h_step_39428⟩ :=
    Φ₁.aux_lem_7597 T.src.one
      (by rw [hΦ₁, AuxNs473.aux_eq_lem_14369, MeasureZmodNs104.aux_eq_lem_3315, aux_eq_lem_657 O₂.one]; exact hb) c hg hb'
  obtain ⟨O', d', P, hP, aux_sym_10693⟩ := AuxNs6656.aux_ne_zero_lem_1064 h_step_39147 Q aux_sym_3399
  have step : ∀ k, ∃ G : AuxNs112 O'.a,
      ((((d.trans i.aux_sym_10573).trans σ.E'.i.aux_sym_10573).trans c).trans d').aux_sym_9908 (𝒢 k) G ∧ AuxNs415 G P ∧
      G.f 0 = d'.aux_sym_4638 (c.aux_sym_4638 (((((h_step_48657 k).aux_decl_668 j).aux_decl_668 i).aux_decl_668 σ.E.i).f 1)) ∧
      ((((h_step_48657 k).aux_decl_668 j).aux_decl_668 i).aux_decl_668 σ.E.i).S ≤ G.S := fun k => by
    obtain ⟨G', hc', hQ'⟩ := h_step_39428 _ (hΦ₁ ▸ Φ.aux_lem_8495 O₂.one σ.E.i (hk k))
    obtain ⟨G, hd', hP'⟩ := aux_sym_10693 G' hQ'
    have aux_sym_10146 := ((((hd k).trans (aux_lem_1547 i _)).trans ((aux_lem_1547 σ.E'.i _).congr ⟨rfl, rfl⟩
      (σ.aux_decl_23 _))).trans hc').trans hd'
    exact ⟨G, aux_sym_10146, hP', by rw [hd'.1, hc'.1, aux_eq_lem_13953, aux_sym_8517],
      ((aux_eq_lem_8527 T.src.one _ auxDef_5722).symm.le.trans (aux_le_lem_3560 T.src.one hc')).trans
        (aux_le_lem_3560 h_step_39147.one hd')⟩
  choose 𝒢' h_step_6688 hcomp hi₀ using step
  refine ⟨O', _, 𝒢', P, h_step_6688, hcomp, of_dist_nnreal_lem O'.one (hcomp i₀)
    (x := ((((h_step_48657 i₀).aux_decl_668 j).aux_decl_668 i).aux_decl_668 σ.E.i).S ^ 2)
    (pow_le_pow_left₀ (aux_sym_6881 _) (hi₀ i₀).2 2) ?_ ?_⟩
  · have h_step_22719 : ∀ s, P.F (zmodDef_275 s) = d'.aux_sym_4638 (Q.F (zmodDef_275 s)) := fun s => hP _ (ne_zero_of_zmod_lem_21 s)
    have hR := le_of_zmod_lem_66 h_step_39147.one d'.toAuxStruct334 fun s => Q.F (zmodDef_275 s)
    change _ ≤ aux_sym_10836 (fun s => P.F (zmodDef_275 s)) ^ 2
    rw [funext h_step_22719, show P.f 0 = d'.aux_sym_4638 (Q.F (e p 0)) from hP _ (aux_ne_zero_lem_5 0), AuxNs1852.aux_sym_4638,
      aux_eq_lem_5348]
    exact hs.trans (pow_le_pow_left₀ (aux_sym_6881 _) hR 2)
  · rw [(hi₀ i₀).1, show P.f 0 = d'.aux_sym_4638 (Q.F (e p 0)) from hP _ (aux_ne_zero_lem_5 0), AuxNs1852.aux_sym_4638,
      AuxNs1852.aux_sym_4638, ← eq_of_nnreal_lem_454, ← hdist]
    exact pow_le_pow_left₀ dist_nonneg (by simpa using (aux_lem_23895 d'.toAuxStruct334).dist_le_mul _ _) 2

end aux_sym_4249.aux_sym_1256
