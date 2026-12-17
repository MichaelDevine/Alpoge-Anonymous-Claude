module

public import Proofs.Measure.MeasureZmodPrimeLe10
public import Proofs.Measure.MeasureZmodPrime20
public import Proofs.Measure.MeasureZmodPrimeExists
public import Proofs.Measure.MeasurePrimeFilterNeZero
public import Proofs.Measure.MeasureZmodPrimeEq20
import Proofs.Measure.MeasureZmodPrime12
import Proofs.Measure.MeasureZmodPrime18

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open AuxNs112
private theorem aux_le_lem_2330 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ u w : X}
    (hu : aux_sym_2804 u ^ 2 ≤ aux_sym_6129 σ u) (hw : aux_sym_2804 w ^ 2 ≤ aux_sym_6129 σ w) (h : aux_sym_6129 u w ≤ 0) : aux_sym_2804 u ^ 2 + aux_sym_2804 w ^ 2 ≤ aux_sym_2804 σ ^ 2 := by
  have h₁ := aux_lem_27896 σ u w
  have h₂ := (le_abs_self _).trans (aux_le_lem_2748 σ (u ⊞₂ w))
  have h₃ := aux_eq_lem_15214 u w
  nlinarith [sq_nonneg (aux_sym_2804 σ - aux_sym_2804 (u ⊞₂ w))]
open MeasureZmodNs104 in
theorem aux_le_lem_1540 {h_step_47882 O₁ : AuxNs12 K (AuxNs6406 p)} (j : AuxNs651 h_step_47882.a O₁.a) (hc : AuxNs37 h_step_47882.a) {ι : Type} [Fintype ι]
    (𝒢 : ι → AuxNs112 h_step_47882.a) (h : ∀ i k, AuxNs415 (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O₂ : AuxNs12 K (AuxNs6406 p)) (i : AuxNs651 O₁.a O₂.a) (Φ : AuxNs473 (((𝒢 i₀).aux_decl_668 j).aux_decl_668 i) 0),
      (∀ k, Φ.AuxNs5286 (((𝒢 k).aux_decl_668 j).aux_decl_668 i) 0) ∧
      aux_sym_2804 Φ.aux_sym_3452 ^ 2 ≤ (((𝒢 i₀).aux_decl_668 j).aux_decl_668 i).S ^ 2 / 2 := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : Tendsto ε (hyperfilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Nat.hyperfilter_le_atTop)
  choose Φ Ψ aux_sym_940 aux_sym_4773 cut using fun n => aux_le_lem_3686 h_step_47882.one 𝒢 h i₀ (ε := ε n) Nat.one_div_pos_of_nat
  have indep := fun n => AuxNs473.aux_le_lem_4747 h_step_47882.one hc (Φ n) (aux_sym_940 n) (Ψ n)
  obtain ⟨T, ⟨E⟩⟩ := aux_exists_lem_128 (hyperfilter ℕ) O₁.aux_sym_8607
  have one : ∀ _ : ℕ, O₁.M.aux_sym_127 = 1 := fun _ => O₁.one
  obtain ⟨Φ', ⟨aux_sym_709, hbl⟩, ⟨h_step_38369, h_step_7331⟩, hK, -⟩ := AuxNs473.aux_lem_21994 E hε fun n => (Φ n).map h_step_47882.one j
  obtain ⟨h_step_17131, ⟨h_step_39520, hbq⟩, ⟨h_step_21459, h_step_54039⟩, -⟩ :=
    AuxNs473.aux_lem_21994 (E.aux_sym_81 (aux_sym_358 p)) hε fun n => (Ψ n).map h_step_47882.one (j.aux_sym_81 (aux_sym_358 p))
  refine ⟨T.src, E.i, Φ', fun k => hK _ fun n => (Φ n).aux_lem_8495 h_step_47882.one j (aux_sym_4773 n k), ?_⟩
  simp only [AuxNs473.aux_eq_lem_14369, AuxNs473.aux_eq_lem_947, AuxNs651.aux_eq_lem_2066] at aux_sym_709 hbl h_step_38369 h_step_7331 h_step_39520 hbq h_step_21459 h_step_54039
  replace hbq : h_step_17131.aux_sym_3452 = E.U.lim fun n => j.aux_sym_4638 (Ψ n).aux_sym_3452 := hbq
  replace h_step_54039 : h_step_17131.sig = E.U.lim fun n => j.aux_sym_4638 (Ψ n).sig := h_step_54039
  obtain ⟨w, hw⟩ : ∃ w, w = T.src.a.aux_sym_4638 (primeDef_163 p 0 1) h_step_17131.aux_sym_3452 := ⟨_, rfl⟩
  have h_step_2761 : w = E.U.lim fun n => j.aux_sym_4638 (h_step_47882.a.aux_sym_4638 (primeDef_163 p 0 1) (Ψ n).aux_sym_3452) := by
    simp only [hw, hbq, E.aux_eq_lem_13758 _ h_step_39520, j.aux_eq_lem_14431]
  have aux_sym_8248 : AuxNs458 (hyperfilter ℕ) (N := fun _ => O₁.M) fun n => j.aux_sym_4638 (h_step_47882.a.aux_sym_4638 (primeDef_163 p 0 1) (Ψ n).aux_sym_3452) :=
    h_step_39520.aux_lem_19640 fun n => by rw [j.aux_eq_lem_14431]; exact aux_sym_3844.aux_eq_lem_3425 _ _ _
  have aux_sym_9502 : aux_sym_2804 w = aux_sym_2804 h_step_17131.aux_sym_3452 := hw ▸ AuxNs5822.aux_eq_lem_12625 _ _ _
  have aux_sym_8686 : aux_sym_6129 Φ'.aux_sym_3452 w ≤ 0 := by
    have lim := hε.mul (E.U.tendsto_nhds_lem_254 one h_step_39520)
    rw [zero_mul] at lim
    rw [hbl, h_step_2761]
    refine le_of_tendsto_of_tendsto' (E.U.tendsto_nhds_lem_260 one aux_sym_709 aux_sym_8248) lim fun n => ?_
    simpa only [aux_eq_lem_3308, aux_eq_lem_3315] using indep n
  have col : aux_sym_2804 w ^ 2 ≤ aux_sym_6129 Φ'.sig w := by
    have lim := (E.U.tendsto_nhds_lem_260 one h_step_21459 h_step_39520).sub hε
    have lim' := E.U.tendsto_nhds_lem_260 one h_step_38369 aux_sym_8248
    rw [sub_zero, ← h_step_54039, ← hbq, h_step_17131.aux_eq_lem_3890, ← aux_sym_9502] at lim
    rw [← h_step_7331, ← h_step_2761] at lim'
    refine le_of_tendsto_of_tendsto' lim lim' fun n => ?_
    simpa only [aux_eq_lem_3308] using cut n
  have sum := aux_le_lem_2330 Φ'.aux_eq_lem_3890.ge col aux_sym_8686
  have low := h_step_17131.aux_le_lem_4580 T.src.one
  rw [aux_eq_lem_657 O₁.one, aux_eq_lem_657 h_step_47882.one, aux_eq_lem_5670 h_step_47882.one] at low
  rw [Φ'.aux_eq_lem_11214 T.src.one, aux_sym_9502] at sum
  rw [aux_eq_lem_657 O₁.one, aux_eq_lem_657 h_step_47882.one] at sum ⊢
  linarith
theorem aux_decl_366 (O : AuxNs12 K (AuxNs6406 p)) {ι : Type} [Fintype ι] (𝒢 : ι → AuxNs112 O.a) (h : ∀ i k, AuxNs415 (𝒢 i) (𝒢 k))
    (i₀ : ι) : ∃ (O' : AuxNs12 K (AuxNs6406 p)) (d : AuxNs1852 O.a O'.a) (𝒢' : ι → AuxNs112 O'.a) (P : AuxNs112 O'.a),
      (∀ i, d.aux_sym_9908 (𝒢 i) (𝒢' i)) ∧ (∀ i, AuxNs415 (𝒢' i) P) ∧ AuxNs6722 (𝒢' i₀) P := by
  obtain ⟨T, ⟨σ⟩⟩ := aux_lem_3381 auxDef_5722 O.aux_sym_8607
  obtain ⟨O₁, h_step_47882, d₁, j, h_step_48657, hc, h₁⟩ := aux_exists_lem_227 T.src (fun i => (𝒢 i).aux_decl_668 σ.E.i)
    fun i k => (aux_iff_lem_1316 _).2 (h i k)
  have h₀ : ∀ i k, AuxNs415 (h_step_48657 i) (h_step_48657 k) := fun i k =>
    (aux_iff_lem_1316 j).1 ((h₁ i).aux_sym_258 (h₁ k) ((aux_iff_lem_1316 _).2 (h i k))).1
  obtain ⟨O₂, i₂, Φ, hK, hb⟩ := aux_le_lem_1540 j hc h_step_48657 h₀ i₀
  obtain ⟨h_step_39147, c, b', hgr, hb'⟩ := aux_eq_lem_10699 (O₂.aux_sym_81 (aux_sym_1669 p auxDef_5722)) Φ.b Φ.aux_eq_lem_14750
  obtain ⟨Q, -, h_step_54295, h_step_14244, hdist, hG⟩ := Φ.aux_lem_7597 O₂.one hb c hgr hb'
  obtain ⟨h_step_54791, h_step_25487, P, hP, hG'⟩ := Q.aux_ne_zero_lem_1064 h_step_39147 h_step_54295
  choose G₃ h_step_32713 hQ using fun k => hG _ (hK k)
  choose h_step_51571 h_step_16145 hcomp using fun k => hG' _ (hQ k)
  have aux_sym_1814 : ∀ k, (σ.E'.i.aux_sym_10573.trans ((d₁.aux_sym_81 _).trans ((i₂.aux_sym_10573.aux_sym_81 _).trans (c.trans h_step_25487)))).aux_sym_9908
      (𝒢 k) (h_step_51571 k) := fun k =>
    ((aux_lem_1547 σ.E'.i (𝒢 k)).congr ⟨rfl, rfl⟩ (σ.aux_decl_23 (𝒢 k))).trans
      (((h₁ k).aux_sym_81 auxDef_5722).trans (((aux_lem_1547 i₂ _).aux_sym_81 auxDef_5722).trans ((h_step_32713 k).trans (h_step_16145 k))))
  refine ⟨h_step_54791, _, h_step_51571, P, aux_sym_1814, hcomp, of_dist_nnreal_lem h_step_54791.one (hcomp i₀)
    (x := (((h_step_48657 i₀).aux_decl_668 j).aux_decl_668 i₂).S ^ 2) ?_ ?_ ?_⟩
  · have h₂ := aux_le_lem_3560 (O₂.aux_sym_81 (aux_sym_1669 p auxDef_5722)).one ((h_step_32713 i₀).trans (h_step_16145 i₀))
    rw [aux_eq_lem_8527 O₂.one] at h₂
    exact pow_le_pow_left₀ dist_nonneg h₂ 2
  · have h₂ := le_of_zmod_lem_66 h_step_39147.one h_step_25487.toAuxStruct334 fun s => Q.F (zmodDef_275 s)
    have h₃ : P.aux_sym_153 = aux_sym_10836 (fun s => h_step_25487.toAuxStruct334.aux_sym_4638 (Q.F (zmodDef_275 s))) ^ 2 := by
      simp only [aux_sym_153, auxDef_10489, aux_sym_10836, fun s => hP _ (ne_zero_of_zmod_lem_21 s)]; rfl
    have h₄ : aux_sym_2804 (P.f 0) = aux_sym_2804 (Q.F (e p 0)) := by
      rw [f, hP _ (aux_ne_zero_lem_5 0)]; exact aux_eq_lem_5348 _ _
    rw [h₃, h₄]
    exact h_step_14244.trans (pow_le_pow_left₀ dist_nonneg h₂ 2)
  · rw [← hdist, f, hP _ (aux_ne_zero_lem_5 0), (h_step_16145 i₀).1, (h_step_32713 i₀).1, aux_eq_lem_13953]
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    have h₂ := (aux_lem_23895 h_step_25487.toAuxStruct334).dist_le_mul (Q.F (e p 0))
      ((((p : ℝ≥0) + 1) / 2) • c.aux_sym_4638 ((((h_step_48657 i₀).aux_decl_668 j).aux_decl_668 i₂).f 1))
    rw [eq_of_nnreal_lem_454] at h₂
    simpa [AuxNs1852.aux_sym_4638] using h₂

end aux_sym_4249.aux_sym_1256
