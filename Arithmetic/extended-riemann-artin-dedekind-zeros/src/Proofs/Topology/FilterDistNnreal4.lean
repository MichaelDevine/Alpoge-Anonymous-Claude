module

public import Proofs.Topology.FilterDistFinsetLe3
public import Proofs.Topology.TendstoNhdsFilter33
public import Proofs.Measure.MeasureIntegralFilterExists2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators

namespace aux_sym_10207.aux_sym_141.AuxNs3382

open aux_sym_4249 aux_sym_4249.AuxNs355
open Filter Topology

variable {X : Type*} [MetricSpace X] [AuxNs355 X] [Nonempty X] {ι : Type*}

def aux_sym_181 (s : Finset ι) (x : ι → X) : X := finsetDef_384 s (fun _ => ((s.card : ℝ))⁻¹) x

theorem sum_le_of_nnreal_finset_lem_4 {γ : ℝ≥0 → X} {c : ℝ} (hγ : AuxNs2942 γ c) (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * aux_sym_5047 γ (x i) ≤ aux_sym_5047 γ (finsetDef_384 s w x) := by
  have hb : ∀ t : ℝ≥0, ∑ i ∈ s, w i * distNnrealDef_3 γ (x i) t ≤ distNnrealDef_3 γ (finsetDef_384 s w x) t := by
    intro t
    have hspec := AuxNs3420.dist_sum_le_lem_30 (s := s) (w := w) (x := x) (h0 := h0) (h1 := h1) (γ t)
    have hnn : 0 ≤ ∑ i ∈ s, w i * dist (finsetDef_384 s w x) (x i) ^ 2 :=
      Finset.sum_nonneg fun i hi => mul_nonneg (h0 i hi) (sq_nonneg _)
    have e : ∑ i ∈ s, w i * distNnrealDef_3 γ (x i) t =
        (dist (γ 0) (γ t) ^ 2 - ∑ i ∈ s, w i * dist (γ t) (x i) ^ 2) / (2 * t) := by
      simp only [distNnrealDef_3]
      simp_rw [← mul_div_assoc, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1,
        one_mul, dist_comm (x _) (γ t)]
    rw [e, distNnrealDef_3, dist_comm (finsetDef_384 s w x) (γ t)]
    gcongr
    linarith
  exact le_of_tendsto_of_tendsto' (tendsto_finset_sum s fun i _ => (hγ.tendsto_nhds_lem_40 (x i)).const_mul (w i))
    (hγ.tendsto_nhds_lem_40 _) hb

theorem sum_le_of_finset_lem_7 {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏) (y : aux_sym_6440 𝔏) (s : Finset ι) (w : ι → ℝ)
    [Nonempty v.T.toAuxStruct262.X] (x : ι → v.T.toAuxStruct262.X) (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * v.b y (x i) ≤ v.b y (finsetDef_384 s w x) :=
  sum_le_of_nnreal_finset_lem_4 (v.dist_nnreal_eq_zero_lem y y).2.2.1 s w x h0 h1

theorem mem_of_finset_lem_106 {K : Set X} (hK : AuxNs2133 K) {s : Finset ι} (hs : s.Nonempty) {x : ι → X}
    (hx : ∀ k ∈ s, x k ∈ K) :
    aux_sym_181 s x ∈ K :=
  AuxNs3420.aux_mem_lem_805 (s := s) (w := fun _ => ((s.card : ℝ))⁻¹) (x := x)
    (h0 := fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (h1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hs.card_pos.ne')]) hK hx

theorem dist_le_of_finset_card_lem_2 {K : Set X} (hK : AuxNs2133 K) {s : Finset ι} (hs : s.Nonempty) {x : ι → X}
    (hx : ∀ k ∈ s, x k ∈ K) {β : ι → X → ℝ} {L ε a D : ℝ} (hL : 0 < L)
    (hlip : ∀ k ∈ s, ∀ p ∈ K, ∀ q ∈ K, |β k p - β k q| ≤ L * dist p q)
    (h_step_47938 : ∑ k ∈ s, β k (aux_sym_181 s x) ≤ (s.card : ℝ) * ε) (hβ : ∀ k ∈ s, a - ε ≤ β k (x k))
    (ha : 2 * ε ≤ a) {x' : X} (hD : ∀ k ∈ s, dist x' (x k) ≤ D) :
    dist (aux_sym_181 s x) x' ^ 2 ≤ D ^ 2 - ((a - 2 * ε) / L) ^ 2 := by
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h0 : ∀ i ∈ s, (0 : ℝ) ≤ ((s.card : ℝ))⁻¹ := fun _ _ => inv_nonneg.mpr hn.le
  have h1 : ∑ _i ∈ s, ((s.card : ℝ))⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  have hm : aux_sym_181 s x ∈ K :=
    AuxNs3420.aux_mem_lem_805 (s := s) (w := fun _ => ((s.card : ℝ))⁻¹) (x := x) (h0 := h0) (h1 := h1) hK hx
  have hd : ∀ k ∈ s, a - ε - β k (aux_sym_181 s x) ≤ L * dist (aux_sym_181 s x) (x k) := by
    intro k hk
    have h2 := hlip k hk (x k) (hx k hk) (aux_sym_181 s x) hm
    have h3 := hβ k hk
    rw [dist_comm] at h2
    linarith [le_abs_self (β k (x k) - β k (aux_sym_181 s x))]
  have hsum : (s.card : ℝ) * (a - 2 * ε) ≤ L * ∑ k ∈ s, dist (aux_sym_181 s x) (x k) := by
    have h2 := Finset.sum_le_sum hd
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h2
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun k => dist (aux_sym_181 s x) (x k))
  have e1 : 0 ≤ (s.card : ℝ) * (a - 2 * ε) := mul_nonneg hn.le (by linarith)
  have e2 := pow_le_pow_left₀ e1 hsum 2
  have aux_sym_755 : (s.card : ℝ) * ((s.card : ℝ) * (a - 2 * ε) ^ 2) ≤
      (s.card : ℝ) * (L ^ 2 * ∑ k ∈ s, dist (aux_sym_181 s x) (x k) ^ 2) := by
    calc (s.card : ℝ) * ((s.card : ℝ) * (a - 2 * ε) ^ 2) = ((s.card : ℝ) * (a - 2 * ε)) ^ 2 := by ring
      _ ≤ (L * ∑ k ∈ s, dist (aux_sym_181 s x) (x k)) ^ 2 := e2
      _ = L ^ 2 * (∑ k ∈ s, dist (aux_sym_181 s x) (x k)) ^ 2 := by ring
      _ ≤ L ^ 2 * ((s.card : ℝ) * ∑ k ∈ s, dist (aux_sym_181 s x) (x k) ^ 2) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcs) (sq_nonneg L)
      _ = (s.card : ℝ) * (L ^ 2 * ∑ k ∈ s, dist (aux_sym_181 s x) (x k) ^ 2) := by ring
  have aux_sym_6595 := le_of_mul_le_mul_left aux_sym_755 hn
  have aux_sym_8976 : ((a - 2 * ε) / L) ^ 2 ≤ ((s.card : ℝ))⁻¹ * ∑ k ∈ s, dist (aux_sym_181 s x) (x k) ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity), inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hn]
    calc (a - 2 * ε) ^ 2 * (s.card : ℝ) = (s.card : ℝ) * (a - 2 * ε) ^ 2 := mul_comm _ _
      _ ≤ L ^ 2 * ∑ k ∈ s, dist (aux_sym_181 s x) (x k) ^ 2 := aux_sym_6595
      _ = (∑ k ∈ s, dist (aux_sym_181 s x) (x k) ^ 2) * L ^ 2 := mul_comm _ _
  have hspec : dist x' (aux_sym_181 s x) ^ 2 + ∑ k ∈ s, ((s.card : ℝ))⁻¹ * dist (aux_sym_181 s x) (x k) ^ 2 ≤
      ∑ k ∈ s, ((s.card : ℝ))⁻¹ * dist x' (x k) ^ 2 :=
    AuxNs3420.dist_sum_le_lem_30 (s := s) (w := fun _ => ((s.card : ℝ))⁻¹) (x := x) (h0 := h0) (h1 := h1) x'
  have hQ : ∑ k ∈ s, ((s.card : ℝ))⁻¹ * dist x' (x k) ^ 2 ≤ D ^ 2 := by
    calc ∑ k ∈ s, ((s.card : ℝ))⁻¹ * dist x' (x k) ^ 2 ≤ ∑ _k ∈ s, ((s.card : ℝ))⁻¹ * D ^ 2 :=
          Finset.sum_le_sum fun k hk => by gcongr; exact hD k hk
      _ = D ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  rw [← Finset.mul_sum] at hspec
  rw [dist_comm]
  linarith

end aux_sym_10207.aux_sym_141.AuxNs3382
