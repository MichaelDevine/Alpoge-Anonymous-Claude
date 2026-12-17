module
public import Proofs.Measure.MeasurableMeasureIntegralLe55

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs4040
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_4249.aux_sym_1256.AuxNs5099

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M)

theorem continuous_lem_169 : Continuous fun x : M.F => aux_sym_2804 x := by
  unfold aux_sym_2804
  exact continuous_id.dist continuous_const

theorem integral_of_zmod_tendsto_lem (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) {y : OnePoint (ZMod p) → M.F}
    (d c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hd : ∀ v, aux_sym_5666 p (d v)) (hc : ∀ v, aux_sym_5666 p (c v))
    (aux_sym_6987 aux_sym_3549 : ℕ → OnePoint (ZMod p) → ℝ → ℝ≥0) (hdk : ∀ k v, aux_sym_5666 p (aux_sym_6987 k v)) (h_step_54076 : ∀ k v, aux_sym_5666 p (aux_sym_3549 k v))
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (he1 : ∀ k, e k ≤ 1)
    (happ : ∀ k v, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(aux_sym_6987 k v μ : ℝ) - d v μ| ≤ e k ∧ |(aux_sym_3549 k v μ : ℝ) - c v μ| ≤ e k)
    (hk : ∀ k, aux_sym_2804 (aux_sym_312 p N (fun v => (aux_sym_378 B (aux_sym_6987 k v) v ⊞₂ V B (aux_sym_3549 k v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, nnrealDef_95 N (aux_sym_6987 k) (aux_sym_3549 k) μ ∂B.m + aux_sym_2804 (aux_sym_312 p N y s) ^ 2) :
    aux_sym_2804 (aux_sym_312 p N (fun v => (aux_sym_378 B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, nnrealDef_95 N d c μ ∂B.m + aux_sym_2804 (aux_sym_312 p N y s) ^ 2 := by
  have h_step_46913 : (1 : ℝ) ∈ Set.Ico 1 (p : ℝ) := ⟨le_rfl, by exact_mod_cast (Fact.out : p.Prime).one_lt⟩
  have he0 : ∀ k, 0 ≤ e k := fun k => (abs_nonneg _).trans (happ k OnePoint.infty 1 h_step_46913).1
  set m := √(B.m.real Set.univ)
  have hdist : ∀ k, dist (aux_sym_312 p N (fun v => (aux_sym_378 B (aux_sym_6987 k v) v ⊞₂ V B (aux_sym_3549 k v)) ⊞₂ y v) s)
      (aux_sym_312 p N (fun v => (aux_sym_378 B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ≤ N.card * (3 * (e k * m)) := by
    intro k
    refine (dist_sum_le_lem_34 N s).trans ?_
    calc ∑ v ∈ N, dist ((aux_sym_378 B (aux_sym_6987 k v) v ⊞₂ V B (aux_sym_3549 k v)) ⊞₂ y v) ((aux_sym_378 B (d v) v ⊞₂ V B (c v)) ⊞₂ y v)
        ≤ ∑ _v ∈ N, 3 * (e k * m) := Finset.sum_le_sum fun v _ => by
          refine (dist_lem_19 _ _ _ _).trans ?_
          rw [dist_self, add_zero]
          refine (dist_lem_19 _ _ _ _).trans ?_
          have h1 := dist_le_lem_59 B (hdk k v) (hd v) (ne_zero_of_zmod_lem_21 v) (he0 k) fun μ hμ => (happ k v μ hμ).1
          have h2 := dist_le_lem_86 B (h_step_54076 k v) (hc v) (he0 k) fun μ hμ => (happ k v μ hμ).2
          change dist (B.F (aux_sym_6987 k v) (zmodDef_275 v)) (B.F (d v) (zmodDef_275 v)) + dist (V B (aux_sym_3549 k v)) (V B (c v)) ≤ _
          linarith
      _ = N.card * (3 * (e k * m)) := by simp
  have hL : Tendsto (fun k => aux_sym_2804 (aux_sym_312 p N (fun v => (aux_sym_378 B (aux_sym_6987 k v) v ⊞₂ V B (aux_sym_3549 k v)) ⊞₂ y v) s) ^ 2) atTop
      (𝓝 (aux_sym_2804 (aux_sym_312 p N (fun v => (aux_sym_378 B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ^ 2)) := by
    have hb : Tendsto (fun k => (N.card : ℝ) * (3 * (e k * m))) atTop (𝓝 0) := by
      simpa using ((he.mul_const m).const_mul 3).const_mul (N.card : ℝ)
    have ht := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun k => dist_nonneg) hdist hb)
    exact ((continuous_lem_169.tendsto _).comp ht).pow 2
  choose aux_sym_4596 h_step_16601 using fun v => (hd v).2
  choose aux_sym_2428 h_step_10688 using fun v => (hc v).2
  set D := ∑ v ∈ N, (aux_sym_4596 v : ℝ)
  set C := ∑ v ∈ N, (aux_sym_2428 v : ℝ)
  have hI : Tendsto (fun k => ∫ μ, nnrealDef_95 N (aux_sym_6987 k) (aux_sym_3549 k) μ ∂B.m) atTop
      (𝓝 (∫ μ, nnrealDef_95 N d c μ ∂B.m)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => 2 * (N.card * ((D + 1) / 2 + (C + 1))) ^ 2 + (N.card * (D + 1)) ^ 2 / 2)
      (fun k => (measurable_of_zmod_nnreal_lem N (fun v => (hdk k v).1) fun v => (h_step_54076 k v).1).aestronglyMeasurable)
      (integrable_const _) (fun k => ?_) ?_
    · filter_upwards [aux_mem_lem_1392 B.aux_eq_zero_lem_292] with μ hμ
      rw [Real.norm_of_nonneg (le_of_zmod_nnreal_lem_9 _ _ _ _)]
      refine card_le_of_zmod_nnreal_lem_10 hμ (fun v aux_sym_6589 => ?_) (fun v aux_sym_6589 => ?_)
      · have h1 := le_abs_self ((aux_sym_6987 k v μ : ℝ) - d v μ)
        have h2 : (d v μ : ℝ) ≤ aux_sym_4596 v := by exact_mod_cast h_step_16601 v ⟨μ, hμ, rfl⟩
        have h3 : (aux_sym_4596 v : ℝ) ≤ D :=
          Finset.single_le_sum (f := fun v => (aux_sym_4596 v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) aux_sym_6589
        linarith [(happ k v μ hμ).1, he1 k]
      · have h1 := le_abs_self ((aux_sym_3549 k v μ : ℝ) - c v μ)
        have h2 : (c v μ : ℝ) ≤ aux_sym_2428 v := by exact_mod_cast h_step_10688 v ⟨μ, hμ, rfl⟩
        have h3 : (aux_sym_2428 v : ℝ) ≤ C :=
          Finset.single_le_sum (f := fun v => (aux_sym_2428 v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) aux_sym_6589
        linarith [(happ k v μ hμ).2, he1 k]
    · filter_upwards [aux_mem_lem_1392 B.aux_eq_zero_lem_292] with μ hμ
      have hx : Tendsto (fun k => fun v => aux_sym_6987 k v μ) atTop (𝓝 fun v => d v μ) := tendsto_pi_nhds.2 fun v => by
        rw [← NNReal.tendsto_coe]
        exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _)
          (fun k => by rw [Real.norm_eq_abs]; exact (happ k v μ hμ).1) he)
      have hz : Tendsto (fun k => fun v => aux_sym_3549 k v μ) atTop (𝓝 fun v => c v μ) := tendsto_pi_nhds.2 fun v => by
        rw [← NNReal.tendsto_coe]
        exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _)
          (fun k => by rw [Real.norm_eq_abs]; exact (happ k v μ hμ).2) he)
      have hs : Continuous fun q : (OnePoint (ZMod p) → ℝ≥0) × (OnePoint (ZMod p) → ℝ≥0) =>
          (aux_sym_3839 N (fun v => q.1 v / μ.toNNReal) : ℝ) :=
        (zmod_continuous_of_finset_lem N).comp (continuous_pi fun v => ((continuous_apply v).comp continuous_fst).div_const _)
      have hg : Continuous fun q : (OnePoint (ZMod p) → ℝ≥0) × (OnePoint (ZMod p) → ℝ≥0) =>
          2 * (∑ v ∈ N, ((q.1 v : ℝ) / 2 + q.2 v)) ^ 2 +
            ((μ.toNNReal : ℝ) * (aux_sym_3839 N (fun v => q.1 v / μ.toNNReal) : ℝ)) ^ 2 / 2 :=
        (continuous_const.mul ((continuous_finset_sum _ fun v _ =>
          ((NNReal.continuous_coe.comp ((continuous_apply v).comp continuous_fst)).div_const 2).add
            (NNReal.continuous_coe.comp ((continuous_apply v).comp continuous_snd))).pow 2)).add
          (((continuous_const.mul hs).pow 2).div_const 2)
      have := (hg.tendsto _).comp (hx.prodMk_nhds hz)
      unfold nnrealDef_95
      simp only [NNReal.coe_mul]
      exact this
  exact tendsto_nhds_unique hL ((hI.add_const (aux_sym_2804 (aux_sym_312 p N y s) ^ 2)).congr fun k => (hk k).symm)

theorem integral_of_zmod_nnreal_lem (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, aux_sym_5666 p (d v)) (hc : ∀ v, aux_sym_5666 p (c v)) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ∀ γ, aux_sym_5666 p γ → AuxNs11 B γ (y v)) (s : OnePoint (ZMod p)) :
    aux_sym_2804 (aux_sym_312 p N (fun v => (aux_sym_378 B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, nnrealDef_95 N d c μ ∂B.m + aux_sym_2804 (aux_sym_312 p N y s) ^ 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hδ : ∀ k : ℕ, (0 : ℝ≥0) < (((k : ℝ≥0) + 1) * p)⁻¹ := fun k => by
    have : (0 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  choose aux_sym_6987 aux_sym_3549 hdk h_step_54076 happ hk using fun k : ℕ => aux_lem_14989 B N s hy d c hd hc (hδ k)
  have h_step_44514 : ∀ k : ℕ, (((((k : ℝ≥0) + 1) * p)⁻¹ : ℝ≥0) : ℝ) * p = 1 / ((k : ℝ) + 1) := fun k => by
    push_cast
    field_simp
  refine integral_of_zmod_tendsto_lem B N s d c hd hc aux_sym_6987 aux_sym_3549 hdk h_step_54076 (fun k => 1 / ((k : ℝ) + 1))
    tendsto_one_div_add_atTop_nhds_zero_nat (fun k => ?_) (fun k v μ hμ => ?_) hk
  · rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · rw [← h_step_44514 k]
    exact happ k v μ hμ

end aux_sym_9833.Cone.AuxNs4040
