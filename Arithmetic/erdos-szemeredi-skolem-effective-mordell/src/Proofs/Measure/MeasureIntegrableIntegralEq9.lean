module

public import Proofs.Measure.MeasureIntegrableIntegralLe16
import Proofs.Measure.MeasureIntegrableIntegralLe15

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace aux_sym_4249.AuxNs5654
open AuxNs423 AuxNs3889 AuxStruct315
variable {L : Type*} [Lattice L] [AuxNs3889 L]

theorem aux_eq_lem_15853 (s : ℝ) (a b : L) : aux_decl_247 (AuxNs3889.shift s a) (AuxNs3889.shift s b) = aux_decl_247 a b := by
  rw [aux_eq_lem_3486, aux_eq_lem_3486, aux_eq_lem_7064, aux_eq_lem_7064]

theorem aux_le_lem_8813 (a a' b b' : L) : |rel a b - rel a' b'| ≤ aux_decl_247 a a' + aux_decl_247 b b' := by
  have h₁ := aux_le_lem_7259 a a' b
  have h₂ := aux_le_lem_7259 a' b' b
  have h₃ := aux_le_lem_7259 a' a b'
  have h₄ := aux_le_lem_7259 a b b'
  rw [aux_eq_lem_3486, aux_eq_lem_3486, abs_le]
  constructor <;> linarith [aux_le_lem_9282 a a', aux_le_lem_9282 a' a, aux_le_lem_9282 b b', aux_le_lem_9282 b' b]

private theorem integrable_integral_le_of_tendsto_lem {A : ℕ → AuxNs423 L} {a : L} (lim : Tendsto (fun n => aux_decl_247 (A n).pt a) atTop (𝓝 0))
    (H : AuxNs423 L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) :
    IntegrableOn (fun r => rel H.pt (AuxNs3889.shift r a) + rel a (AuxNs3889.shift r H.pt)) (Ioi 0) ∧
      ∫ r in Ioi 0, (rel H.pt (AuxNs3889.shift r a) + rel a (AuxNs3889.shift r H.pt)) ≤ c / 2 := by
  refine integrable_integral_le_of_measure_lem (f := fun n r => aux_sym_3447 H (A n) r + aux_sym_3447 (A n) H r)
    (fun n => (integrable_lem_15 ..).add (integrable_lem_15 ..))
    (fun n r => add_nonneg (aux_le_lem_9860 ..) (aux_le_lem_9860 ..)) (fun r => Tendsto.add ?_ ?_)
    (hc.mono fun n hn => by rw [aux_sym_4449] at hn; linarith)
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    simpa only [Real.dist_eq, aux_sym_3447, aux_sym_5233, zero_add, aux_eq_lem_15853] using
      aux_le_lem_8813 H.pt H.pt (AuxNs3889.shift r (A n).pt) (AuxNs3889.shift r a)
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    simpa only [Real.dist_eq, aux_sym_3447, aux_sym_5233, add_zero] using
      aux_le_lem_8813 (A n).pt a (AuxNs3889.shift r H.pt) (AuxNs3889.shift r H.pt)

theorem dist_le_of_tendsto_eventually_lem {A : ℕ → AuxNs423 L} {B : AuxNs423 L} (lim : Tendsto (fun n => aux_decl_247 (A n).pt B.pt) atTop (𝓝 0))
    (H : AuxNs423 L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) : dist H B ^ 2 ≤ c := by
  have := (integrable_integral_le_of_tendsto_lem lim H hc).2
  rw [aux_sym_4449]
  simp only [aux_sym_3447]
  linarith

theorem eq_of_tendsto_eventually_lem {A : ℕ → AuxNs423 L} {a : L} (lim : Tendsto (fun n => aux_decl_247 (A n).pt a) atTop (𝓝 0))
    {c : ℝ} (hc : ∀ᶠ n in atTop, dist o (A n) ^ 2 ≤ c) : ∃ B : AuxNs423 L, B.pt = a := by
  have chain : ∀ s, 0 ≤ s → a ≤ AuxNs3889.shift s a := fun s hs =>
    le_of_tendsto_eventually_lem_5 (b := fun n => AuxNs3889.shift s (A n).pt) lim (by simpa only [aux_eq_lem_15853] using lim)
      (Eventually.of_forall fun n => (A n).chain s hs)
  have int := (integrable_integral_le_of_tendsto_lem lim o hc).1
  exact ⟨⟨a, chain, integrable_lem_79 _ fld_2838 int fun r => le_add_of_nonneg_left (aux_le_lem_9282 ..),
    integrable_lem_79 _ chain int fun r => le_add_of_nonneg_right (aux_le_lem_9282 ..)⟩, rfl⟩

theorem aux_lem_25329 : CompleteSpace (AuxNs423 L) := by
  refine Metric.complete_of_cauchySeq_tendsto fun A hA => ?_
  have aux_sym_3169 := Metric.cauchySeq_iff.1 hA
  obtain ⟨a, lim⟩ := aux_lem_21994 (fun n => (A n).pt) fun ε hε => by
    have pos : 0 < √(rank L) + 1 := by positivity
    obtain ⟨k, hk⟩ := aux_sym_3169 (ε / (√(rank L) + 1)) (div_pos hε pos)
    refine ⟨k, fun m hm n hn => (aux_le_lem_9037 ..).trans_lt ?_⟩
    have := (lt_div_iff₀ pos).1 (hk m hm n hn)
    linarith [dist_nonneg (x := A m) (y := A n)]
  obtain ⟨R, -, hR⟩ := hA.isBounded_range.subset_closedBall_lt 0 o
  obtain ⟨B, rfl⟩ := eq_of_tendsto_eventually_lem lim (c := R ^ 2) (Eventually.of_forall fun n =>
    pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall'.1 (hR (mem_range_self n))) 2)
  refine ⟨B, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := aux_sym_3169 (ε / 2) (half_pos hε)
  refine ⟨k, fun n hn => ?_⟩
  have := dist_le_of_tendsto_eventually_lem lim (A n) (c := (ε / 2) ^ 2) ((eventually_ge_atTop k).mono fun m hm =>
    pow_le_pow_left₀ dist_nonneg (hk n hn m hm).le 2)
  exact (le_of_sq_le_sq (by simpa using this) (half_pos hε).le).trans_lt (half_lt_self hε)

end aux_sym_4249.AuxNs5654
