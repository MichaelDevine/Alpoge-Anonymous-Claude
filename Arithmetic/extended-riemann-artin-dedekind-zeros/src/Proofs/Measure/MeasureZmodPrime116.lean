module
public import Proofs.Measure.MeasurePolyPrimeLe3
public import Proofs.Measure.MeasureZmodPrime121
public import Proofs.Measure.MeasureEventuallyFilter26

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

theorem aux_lem_33044 (hy : aux_sym_6440.AuxNs2532 𝒰 y) (h : ∀ i, aux_sym_6440.aux_sym_9799 (x i) (y i)) : aux_sym_6440.aux_sym_9799 (U.aux_decl_25 x) (U.aux_decl_25 y) :=
  (U.aux_eq_lem_11431 hx hy).2.symm.trans ((U.eq_of_eventually_lem_4 (.of_forall h)).trans (U.aux_lem_315 0).2)

theorem aux_lem_26091 (hy : aux_sym_6440.AuxNs2532 𝒰 y) (hz : aux_sym_6440.AuxNs2532 𝒰 z) (o : ∀ i, aux_sym_6440.aux_sym_9799 (x i) (y i))
    (h : ∀ i, aux_sym_6440.AuxNs5301 (x i) (y i) (z i)) : aux_sym_6440.AuxNs5301 (U.aux_decl_25 x) (U.aux_decl_25 y) (U.aux_decl_25 z) :=
  ((aux_lem_33044 U hx hy o).aux_sym_6701 _).2 <| tendsto_nhds_unique ((U.tendsto_nhds_lem_260 hz hx).add (U.tendsto_nhds_lem_260 hz hy))
    (tendsto_const_nhds.congr fun i => (((o i).aux_sym_6701 _).1 (h i)).symm)

theorem le_of_eventually_filter_lem_2 {g : ℝ} (hg : 0 < g) {m : ℝ≥0∞} (hm : m ≠ ∞)
    (h : ∀ᶠ i in (𝒰 : Filter I), AuxNs96 (x i).aux_decl_3 g m)
    (a : ℝ) : (U.aux_decl_25 x).aux_decl_3 {a} ≤ m := by
  set c := a + g / 2 with hc
  have top : (U.aux_decl_25 x).step a ≤ U.cls fun i => (x i).step (a - g / 2) :=
    (U.aux_sym_3316 hx a).le.trans (iInf₂_le _ (by simp only [Set.mem_Iio]; linarith))
  have bot : (U.cls fun i => (x i).step c) ≤ (U.aux_decl_25 x).step c := (U.aux_sym_3316 hx c).ge.trans'
    (le_iInf₂ fun b hb => OrderHomClass.mono U.cls fun i => (x i).anti (Set.mem_Iio.1 hb).le)
  have le : (U.aux_decl_25 x).aux_decl_3.real (Set.Ico a c) ≤ m.toReal := by
    rw [aux_eq_lem_1606 _ (by linarith [hc])]
    refine (sub_le_sub (AuxStruct315.aux_sym_5520 top) (AuxStruct315.aux_sym_5520 bot)).trans (le_of_tendsto
      ((U.tendsto_nhds_lem_153 _).sub (U.tendsto_nhds_lem_153 fun i => (x i).step c)) (h.mono fun i hi => ?_))
    rw [← aux_eq_lem_1606 _ (by linarith [hc]), show c = a - g / 2 + g by rw [hc]; ring]
    exact ENNReal.toReal_mono hm (hi _)
  calc (U.aux_decl_25 x).aux_decl_3 {a} ≤ (U.aux_decl_25 x).aux_decl_3 (Set.Ico a c) := measure_mono (by simp [c, hg])
    _ ≤ m := by rw [← ofReal_measureReal, ← ENNReal.ofReal_toReal hm]; exact ENNReal.ofReal_le_ofReal le
end Ultra

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K] {L : OnePoint K → aux_sym_6424 M} {I : Type} {𝒰 : Ultrafilter I} {r : I → ℝ} {ν : I → Measure ℝ}
  (S : ∀ i, AuxNs3481 p L (r i) (ν i)) {ρ : ℝ≥0} (hr : ∀ i, r i ≤ ρ)
include hr

theorem aux_lem_26365 (s : OnePoint K) : aux_sym_6440.AuxNs2532 𝒰 fun i => (S i).T s := by
  refine aux_sym_6440.AuxNs2532.aux_lem_546 fun ε hε => ?_
  obtain ⟨A, hA⟩ := aux_sym_6440.AuxNs2532.of_measure_eventually_lem (𝒰 := 𝒰) (x := fun _ => L s) (.of_forall fun _ => rfl) ε hε
  choose y hy hd using fun i => (S i).tail s A
  refine ⟨y, .aux_lem_250 (A + ρ) (.of_forall fun i => aux_sym_6440.AuxNs381.aux_eq_lem_10710 ((hy i).mono ?_)),
    hA.mono fun i e => (hd i).trans e⟩
  push_cast; linarith [hr i]

include S in
theorem aux_lem_376 (aux_sym_10485 : ∀ n : ℕ, ∃ g > 0, ∀ᶠ i in (𝒰 : Filter I), AuxNs96 (ν i) g (2⁻¹ ^ n))
    [∀ i, SFinite (ν i)] (hM : M.aux_sym_127 = 1) : ∃ (M' : aux_sym_3844.{0} K) (φ : M.toAuxStruct26.Hom M'.toAuxStruct26)
      (hφ : ∀ A : M.Sub Unit, aux_sym_6360 (M := M') (φ.app Unit A) = aux_sym_6360 A) (L' : OnePoint K → aux_sym_6424 M'),
      AuxNs1729 p L' ∧ auxDef_6940 p L' ∧ (∀ s, dist (L' s) (aux_decl_926 φ hφ (L s)) ≤ ρ) ∧
      ∀ y, auxDef_1809 L y → auxDef_1809 L' (aux_decl_926 φ hφ y) := by
  obtain ⟨N, ⟨U⟩⟩ := aux_sym_3844.aux_lem_18631 𝒰 (fun i => (S i).N) 1 fun i => (S i).mass.le
  have hφ : ∀ A : M.Sub Unit, aux_sym_6360 (M := N) ((U.auxDef_219 fun i => (S i).φ).app Unit A) = aux_sym_6360 A := fun A => by
    rw [U.aux_eq_lem_7885, U.aux_sym_3656, aux_eq_lem_694 (g := fun _ => aux_sym_6360 A) (.of_forall fun i => (S i).aux_sym_5413 A), aux_eq_lem_10922]
  have aux_sym_5060 (y : aux_sym_6424 M) : aux_decl_926 _ hφ y = U.aux_decl_25 fun i => aux_decl_926 (S i).φ (S i).aux_sym_5413 y :=
    (U.auxDef_7650 Unit).aux_eq_lem_3521 _ _ _ _ _ _ (fun _ => rfl) y
  have aux_sym_6996 (y : aux_sym_6424 M) : aux_sym_6440.AuxNs2532 𝒰 fun i => aux_decl_926 (S i).φ (S i).aux_sym_5413 y :=
    .of_measure_eventually_lem (.of_forall fun i => aux_eq_lem_3425 _ _ y)
  have aux_sym_2786 s s' (ne : s ≠ s') :=
    aux_lem_33044 (U.auxDef_7650 Unit) (aux_lem_26365 S hr _) (aux_lem_26365 S hr _) fun i => (S i).aux_sym_10049.aux_sym_2786 s s' ne
  have : ∀ s, IsProbabilityMeasure (L s).aux_decl_3 := fun s =>
    isProbabilityMeasure_iff_real.2 ((aux_sym_6440.aux_eq_lem_8542 _).trans hM)
  refine ⟨N, _, hφ, fun s => U.aux_decl_25 fun i => (S i).T s, ⟨aux_sym_2786, fun s => ?_⟩,
    fun s a => ?_, fun s => ?_, fun y => ?_⟩
  · exact (aux_eq_lem_14147 p _ _ U (fun i => (S i).mass.le) (fun v i => (S i).T v) fun v _ => aux_lem_26365 S hr v).trans
      (congrArg U.aux_decl_25 (funext fun i => (S i).aux_sym_10049.aux_sym_4357 s))
  ·
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto'
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)) fun n => ?_)
    obtain ⟨g, hg, h⟩ := aux_sym_10485 n
    exact le_of_eventually_filter_lem_2 (U.auxDef_7650 Unit) (aux_lem_26365 S hr _) hg (ENNReal.pow_ne_top (by norm_num))
      (h.mono fun i e => by rw [(S i).law]; exact e.of_measure_ennreal_lem _) a
  · rw [aux_sym_5060]
    exact le_of_tendsto ((U.auxDef_7650 Unit).tendsto_nhds_lem_268 (aux_lem_26365 S hr s) (aux_sym_6996 _))
      (.of_forall fun i => ((S i).dist_le s).trans (hr i))
  · rw [aux_sym_5060]
    exact aux_lem_14927 p fun s s' ne k => aux_lem_26091 _ (aux_lem_26365 S hr _) (aux_lem_26365 S hr _) (aux_sym_6996 y)
      (fun i => (S i).aux_sym_10049.aux_sym_2786 s s' ne) fun i => (S i).aux_sym_10934 s s' y ne k
end aux_sym_4249.aux_sym_1256.AuxNs5076
