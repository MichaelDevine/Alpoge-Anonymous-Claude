module

public import Proofs.Measure.MeasurePolyPrimeLe2
public import Proofs.Measure.MeasureZmodPrime39
public import Proofs.Measure.MeasureEventuallyFilter6

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5076
open aux_sym_10020 aux_sym_10033 AuxStruct26 aux_sym_3844

section Ultra
universe u
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, aux_sym_7861 (L i)] {N : Type u} [aux_sym_7861 N]
  (U : aux_sym_7861.AuxNs398 𝒰 L N) {x y z : ∀ i, aux_sym_6440 (L i)} (hx : aux_sym_6440.AuxNs2532 𝒰 x)
include hx

theorem aux_lem_33044 (hy : aux_sym_6440.AuxNs2532 𝒰 y) (h : ∀ i, aux_sym_6440.aux_sym_9799 (x i) (y i)) : aux_sym_6440.aux_sym_9799 (U.aux_decl_25 x) (U.aux_decl_25 y) := by
  rw [aux_sym_6440.aux_sym_9799, ← (U.aux_eq_lem_11431 hx hy).2, funext h]
  exact (U.aux_lem_315 0).2

theorem aux_lem_26091 (hy : aux_sym_6440.AuxNs2532 𝒰 y) (hz : aux_sym_6440.AuxNs2532 𝒰 z) (o : ∀ i, aux_sym_6440.aux_sym_9799 (x i) (y i))
    (h : ∀ i, aux_sym_6440.AuxNs5301 (x i) (y i) (z i)) : aux_sym_6440.AuxNs5301 (U.aux_decl_25 x) (U.aux_decl_25 y) (U.aux_decl_25 z) := by
  have lim := (U.tendsto_nhds_lem_260 hz hx).add (U.tendsto_nhds_lem_260 hz hy)
  simp only [fun i => ((o i).aux_sym_6701 (z i)).1 (h i)] at lim
  exact ((aux_lem_33044 U hx hy o).aux_sym_6701 _).2 (tendsto_nhds_unique lim tendsto_const_nhds)

theorem le_of_eventually_filter_lem_2 {g : ℝ} (hg : 0 < g) {m : ℝ≥0∞} (hm : m ≠ ∞) (h : ∀ᶠ i in (𝒰 : Filter I), AuxNs96 (x i).aux_decl_3 g m)
    (a : ℝ) : (U.aux_decl_25 x).aux_decl_3 {a} ≤ m := by
  have up : (U.aux_decl_25 x).step a ≤ U.cls fun i => (x i).step (a - g / 2) :=
    (U.aux_sym_3316 hx a).trans_le (iInf₂_le _ (by simpa using hg))
  have low : (U.cls fun i => (x i).step (a - g / 2 + g)) ≤ (U.aux_decl_25 x).step (a - g / 2 + g) := by
    rw [U.aux_sym_3316 hx]
    exact le_iInf₂ fun b hb => OrderHomClass.mono U.cls fun i => (x i).anti (le_of_lt hb)
  have bound := le_of_tendsto (b := m.toReal) ((U.tendsto_nhds_lem_153 fun i => (x i).step (a - g / 2)).sub
    (U.tendsto_nhds_lem_153 fun i => (x i).step (a - g / 2 + g))) (h.mono fun i hi => by
      rw [← aux_eq_lem_1606 (x i) (by linarith)]
      exact ENNReal.toReal_mono hm (hi _))
  have sub : ({a} : Set ℝ) ⊆ Set.Ico a (a - g / 2 + g) := by simp; linarith
  refine (measure_mono sub).trans ((ENNReal.toReal_le_toReal (measure_ne_top _ _) hm).1 ?_)
  rw [← measureReal_def, aux_eq_lem_1606 _ (by linarith)]
  linarith [aux_sym_6440.aux_sym_5520 up, aux_sym_6440.aux_sym_5520 low]
end Ultra

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K] {L : OnePoint K → aux_sym_6424 M} {I : Type} {𝒰 : Ultrafilter I} {r : I → ℝ} {ν : I → Measure ℝ}
  (S : ∀ i, AuxNs3481 p L (r i) (ν i)) {ρ : ℝ≥0} (hr : ∀ i, r i ≤ ρ)
include hr

theorem aux_lem_26365 (s : OnePoint K) : aux_sym_6440.AuxNs2532 𝒰 fun i => (S i).T s := fun ε hε => by
  obtain ⟨A, hA⟩ := ((aux_sym_6440.tendsto_nhds_lem_263 (L s)).eventually (ge_mem_nhds (half_pos hε))).exists
  refine ⟨A + ρ, .of_forall fun i => ?_⟩
  obtain ⟨y, hy, aux_sym_3679⟩ := (S i).tail s A
  have := aux_sym_6440.dist_le_of_nnreal_lem_60 (x := (S i).T s) (R := A + ρ) (hy.mono (by push_cast; linarith [hr i]))
  linarith

include S in
theorem aux_lem_376 (aux_sym_10485 : ∀ n : ℕ, ∃ g > 0, ∀ᶠ i in (𝒰 : Filter I), AuxNs96 (ν i) g (2⁻¹ ^ n))
    [∀ i, SFinite (ν i)] (hM : M.aux_sym_127 = 1) : ∃ (M' : aux_sym_3844.{0} K) (φ : M.toAuxStruct26.Hom M'.toAuxStruct26)
      (hφ : ∀ A : M.Sub Unit, aux_sym_6360 (M := M') (φ.app Unit A) = aux_sym_6360 A) (L' : OnePoint K → aux_sym_6424 M'),
      AuxNs1729 p L' ∧ auxDef_6940 p L' ∧ (∀ s, dist (L' s) (aux_decl_926 φ hφ (L s)) ≤ ρ) ∧
      ∀ y, auxDef_1809 L y → auxDef_1809 L' (aux_decl_926 φ hφ y) := by
  have hC : ∀ i, (S i).N.aux_sym_127 ≤ 1 := fun i => (S i).mass.le
  obtain ⟨M', ⟨U⟩⟩ := aux_lem_18631 𝒰 (fun i => (S i).N) 1 hC
  have aux_sym_6996 := aux_lem_26365 (𝒰 := 𝒰) S hr
  have hφ := U.of_eventually_filter_lem_5 (.of_forall fun i => aux_eq_lem_8930 (S i).φ (S i).aux_sym_5413) Unit
  have h_step_8518 : ∀ y, aux_sym_6440.AuxNs2532 𝒰 fun i => aux_decl_926 (S i).φ (S i).aux_sym_5413 y := fun y =>
    .of_measure_eventually_lem (.of_forall fun i => aux_sym_6440.aux_eq_lem_5424 _ _ _ y)
  have diag : ∀ y, aux_decl_926 _ hφ y = U.aux_decl_25 fun i => aux_decl_926 (S i).φ (S i).aux_sym_5413 y := fun y =>
    (U.auxDef_7650 Unit).aux_eq_lem_3521 _ _ _ _ _ _ (fun _ => rfl) y
  refine ⟨M', _, hφ, fun s => U.aux_decl_25 fun i => (S i).T s, ⟨fun s s' h => ?_, fun s => ?_⟩,
    fun s a => ?_, fun s => ?_, fun y => aux_lem_14927 p fun s s' h k => ?_⟩
  · exact aux_lem_33044 _ (aux_sym_6996 _) (aux_sym_6996 _) fun i => (S i).aux_sym_10049.aux_sym_2786 s s' h
  · rw [aux_eq_lem_14147 p _ _ U hC (fun v i => (S i).T v) fun v _ => aux_sym_6996 v]
    simp only [fun i => (S i).aux_sym_10049.aux_sym_4357 s]
  · have : IsProbabilityMeasure (L (aux_sym_138 p s)).aux_decl_3 := isProbabilityMeasure_iff_real.2 ((aux_sym_6440.aux_eq_lem_8542 _).trans hM)
    refine le_zero_iff.1 (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp))
      fun n => ?_)
    obtain ⟨g, hg, h⟩ := aux_sym_10485 n
    exact le_of_eventually_filter_lem_2 _ (aux_sym_6996 _) hg (by simp) (h.mono fun i hi => (S i).law _ ▸ hi.of_measure_ennreal_lem _) a
  · rw [diag]
    exact le_of_tendsto' ((U.auxDef_7650 Unit).tendsto_nhds_lem_268 (aux_sym_6996 s) (h_step_8518 _)) fun i => ((S i).dist_le s).trans (hr i)
  · rw [diag]
    exact aux_lem_26091 _ (aux_sym_6996 _) (aux_sym_6996 _) (h_step_8518 y) (fun i => (S i).aux_sym_10049.aux_sym_2786 s s' h) fun i => (S i).aux_sym_10934 s s' y h k
end aux_sym_4249.aux_sym_1256.AuxNs5076
