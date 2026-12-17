module

public import Proofs.Measure.MeasureIntegrableIntegralLe64
import Proofs.Measure.MeasurableMeasureIntegrableLe55

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace aux_sym_4249.AuxNs5654
open AuxNs423 AuxNs3889 AuxStruct315
variable {L : Type*} [Lattice L] [AuxNs3889 L]

theorem aux_eq_lem_15853 (s : ℝ) (a b : L) : aux_decl_247 (AuxNs3889.shift s a) (AuxNs3889.shift s b) = aux_decl_247 a b := by
  simp only [aux_eq_lem_3486, aux_eq_lem_7064]

theorem aux_le_lem_8813 (a a' b b' : L) : |rel a b - rel a' b'| ≤ aux_decl_247 a a' + aux_decl_247 b b' := by
  rw [aux_eq_lem_3486, aux_eq_lem_3486, abs_le]
  constructor <;> linarith [aux_le_lem_7259 a a' b, aux_le_lem_7259 a' b' b, aux_le_lem_7259 a' a b',
    aux_le_lem_7259 a b b', aux_le_lem_9282 a a', aux_le_lem_9282 a' a, aux_le_lem_9282 b b', aux_le_lem_9282 b' b]

private theorem integrable_integral_le_of_tendsto_lem {A : ℕ → AuxNs423 L} {a : L}
    (lim : Tendsto (fun n => aux_decl_247 (A n).pt a) atTop (𝓝 0))
    (H : AuxNs423 L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) :
    IntegrableOn (fun r => rel H.pt (shift r a) + rel a (shift r H.pt)) (Ioi 0) ∧
      ∫ r in Ioi 0, (rel H.pt (shift r a) + rel a (shift r H.pt)) ≤ c / 2 := by
  have key : ∀ n r, ‖(AuxNs423.aux_sym_3447 H (A n) r + AuxNs423.aux_sym_3447 (A n) H r) -
      (rel H.pt (shift r a) + rel a (shift r H.pt))‖ ≤ 2 * aux_decl_247 (A n).pt a := fun n r => by
    have h1 := aux_le_lem_8813 H.pt H.pt (shift r (A n).pt) (shift r a)
    have h2 := aux_le_lem_8813 (A n).pt a (shift r H.pt) (shift r H.pt)
    simp only [aux_sym_5233, aux_eq_lem_15853, zero_add, add_zero] at h1 h2
    rw [Real.norm_eq_abs, AuxNs423.aux_sym_3447, AuxNs423.aux_sym_3447, add_sub_add_comm, two_mul]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  refine integrable_integral_le_of_measure_lem (μ := volume.restrict (Ioi 0))
    (f := fun n r => AuxNs423.aux_sym_3447 H (A n) r + AuxNs423.aux_sym_3447 (A n) H r)
    (fun n => (AuxNs423.integrable_lem_15 _ _).add (AuxNs423.integrable_lem_15 _ _))
    (fun n r => add_nonneg (AuxNs423.aux_le_lem_9860 _ _ _) (AuxNs423.aux_le_lem_9860 _ _ _))
    (fun r => tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun n => norm_nonneg _) (key · r) (by simpa using lim.const_mul 2)))
    (hc.mono fun n hn => ?_)
  rw [AuxNs423.aux_sym_4449] at hn
  linarith

theorem dist_le_of_tendsto_eventually_lem {A : ℕ → AuxNs423 L} {B : AuxNs423 L}
    (lim : Tendsto (fun n => aux_decl_247 (A n).pt B.pt) atTop (𝓝 0))
    (H : AuxNs423 L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) : dist H B ^ 2 ≤ c := by
  simp only [AuxNs423.aux_sym_4449, AuxNs423.aux_sym_3447]
  linarith [(integrable_integral_le_of_tendsto_lem lim H hc).2]

theorem eq_of_tendsto_eventually_lem {A : ℕ → AuxNs423 L} {a : L}
    (lim : Tendsto (fun n => aux_decl_247 (A n).pt a) atTop (𝓝 0))
    {c : ℝ} (hc : ∀ᶠ n in atTop, dist o (A n) ^ 2 ≤ c) : ∃ B : AuxNs423 L, B.pt = a := by
  have ha : ∀ s, 0 ≤ s → a ≤ shift s a := fun s hs =>
    AuxStruct315.le_of_tendsto_eventually_lem_5 (a := fun n => (A n).pt) (b := fun n => shift s (A n).pt)
      lim (by simpa only [aux_eq_lem_15853] using lim) (Eventually.of_forall fun n => (A n).chain s hs)
  obtain ⟨hg, -⟩ := integrable_integral_le_of_tendsto_lem lim o hc
  refine ⟨⟨a, ha, ?_, ?_⟩, rfl⟩
  · exact AuxNs423.integrable_lem_79 a AuxNs3889.fld_2838 hg
      fun r => le_add_of_nonneg_left (AuxStruct315.aux_le_lem_9282 _ _)
  · exact AuxNs423.integrable_lem_79 AuxNs3889.base ha hg
      fun r => le_add_of_nonneg_right (AuxStruct315.aux_le_lem_9282 _ _)

theorem aux_lem_25329 : CompleteSpace (AuxNs423 L) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨b, hb⟩ := AuxStruct315.aux_lem_21994 (fun n => (u n).pt) fun ε hε => by
    obtain ⟨k, hk⟩ := Metric.cauchySeq_iff.1 hu (ε / (√(rank L) + 1)) (by positivity)
    refine ⟨k, fun m hm n hn => (AuxNs423.aux_le_lem_9037 _ _).trans_lt ?_⟩
    have := hk m hm n hn
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith [dist_nonneg (x := u m) (y := u n)]
  obtain ⟨R, -, hR⟩ := cauchySeq_bdd hu
  obtain ⟨B, hB⟩ := eq_of_tendsto_eventually_lem (c := (dist o (u 0) + R) ^ 2) hb
    (Eventually.of_forall fun n => by
      gcongr
      linarith [dist_triangle o (u 0) (u n), hR 0 n])
  subst hB
  refine ⟨B, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (by positivity)
  refine ⟨M, fun n hn => ?_⟩
  have h := dist_le_of_tendsto_eventually_lem hb (u n) (c := (ε / 2) ^ 2)
    (eventually_atTop.2 ⟨M, fun m hm => by gcongr; exact (hM n hn m hm).le⟩)
  nlinarith [dist_nonneg (x := u n) (y := B)]

end aux_sym_4249.AuxNs5654
