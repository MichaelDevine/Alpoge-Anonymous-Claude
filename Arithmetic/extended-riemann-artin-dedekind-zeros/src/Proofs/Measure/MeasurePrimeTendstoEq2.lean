module
public import Proofs.Measure.MeasurePrimeFilterLt2
public import Proofs.Measure.MeasurePolyPrime4
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.WittVector.WittMatrixDet25
public import Proofs.Measure.MeasurePrimeFilter16
public import Proofs.Measure.MeasurePrimeFilter17
public import Proofs.Topology.PrimeTendstoEventuallyLe3
public import Proofs.Measure.MeasurePolyTendstoLe4
public import Proofs.Measure.MeasurePolyTendstoLe3
public import Proofs.Measure.MeasureIntegrableIntegralEqZero8
public import Proofs.Measure.MeasurableMeasureIntegrableEq50
public import Proofs.Measure.MeasureIntegrableIntegralLe42

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} {N : AuxNs5727 M}

private theorem dist_eq_lem_150 {L : Type} [aux_sym_7861 L] (e : AuxNs723 L) (a b : aux_sym_6440 L) :
    dist (e • a) (e • b) = dist a b := by
  have hsq : ∀ u v : aux_sym_6440 L, dist u v ^ 2 = aux_sym_6129 u u + aux_sym_6129 v v - 2 * aux_sym_6129 u v := by
    intro u v
    simp only [aux_sym_6129, dist_self]
    ring
  have h2 : dist (e • a) (e • b) ^ 2 = dist a b ^ 2 := by
    rw [hsq, hsq, AuxNs723.aux_sym_3973, AuxNs723.aux_sym_3973, AuxNs723.aux_sym_3973]
  have := congrArg Real.sqrt h2
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at this

theorem aux_ne_zero_lem_856 (aux_sym_6054 : ∀ a, N.up.aux_decl_3 {a} = 0) (h_step_3933 : N.up.aux_sym_181 = 0) (h_step_3918 : N.aux_sym_9054.aux_sym_181 = 0)
    {y : M.F} (hy : y.aux_sym_181 = 0) (hfp : AuxNs3780 N p fun _ (_ : Unit) => y) (x : aux_sym_7932 p → M.F)
    (hx : ∀ s : (aux_sym_7932 p)ˣ, aux_sym_10207.AuxNs2450.eventuallyFilterDef_6 p (fun D => auxDef_4375 (N.tor p D (aux_sym_10207.AuxNs2450.auxDef_10369 D s))⁻¹ • y) (x s)) :
    ∃ ξ : aux_sym_3096 p M, ξ.AuxNs1207 ∧
      (∀ s : aux_sym_7932 p, s ≠ 0 → s ≠ 1 → ξ.aux_sym_347 (s : OnePoint (aux_sym_7932 p)) = x s) ∧
      AuxNs4528.aux_sym_281 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) N.up ξ = -aux_sym_6129 N.aux_sym_9054 y ∧
      AuxNs4528.aux_sym_281 OnePoint.infty N.aux_sym_9054 ξ = -aux_sym_6129 N.up y ∧
      ξ.aux_sym_92 ≤ -aux_sym_6129 N.up y - aux_sym_6129 N.aux_sym_9054 y := by
  classical
  haveI : CompleteSpace (aux_sym_3096 p M) := aux_sym_6440.aux_lem_277
  obtain ⟨c, hc⟩ := hfp
  obtain ⟨D₀, h_step_19176⟩ := eventually_atTop.1 hc
  have hA : ∀ n : ℕ, (0 : ℝ) ≤ ((n : ℝ≥0) : ℝ) := fun n => (n : ℝ≥0).2
  have h_step_30079 : ∀ n : ℕ, ∀ a, a < -((n : ℝ≥0) : ℝ) → (y.aux_decl_133 n).step a = ⊤ := by
    intro n a ha
    rw [aux_sym_6440.aux_sym_7525, if_pos ha.le]
  have h_step_33650 : ∀ n : ℕ, ∀ a, ((n : ℝ≥0) : ℝ) < a → (y.aux_decl_133 n).step a = ⊥ := by
    intro n a ha
    rw [aux_sym_6440.aux_sym_7525, if_neg (by linarith [hA n]), if_neg (not_le.2 ha)]
  have h_step_29336 : ∀ n : ℕ, ∀ D, D₀ ≤ D → N.aux_sym_122 p D (max c 0) (y.aux_decl_133 n) :=
    fun n D hD => AuxNs5758.of_nnreal_lem_419 (h_step_19176 D hD ()) _
  choose ξ hfin h_step_16944 h_step_24159 h_step_43694 aux_sym_4448 using fun n : ℕ =>
    AuxNs5758.aux_le_lem_946 aux_sym_6054 h_step_3933 h_step_3918 (h_step_30079 n) (h_step_33650 n) (h_step_29336 n)
  have h_step_23817 : ∀ (n : ℕ) (s : (aux_sym_7932 p)ˣ), (s : aux_sym_7932 p) ≠ 1 →
      (ξ n).aux_sym_347 ((s : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = (x s).aux_decl_133 n := by
    intro n s hs
    obtain ⟨K, hK⟩ := h_step_16944 n
    obtain ⟨c', hc'⟩ := hx s
    refine aux_sym_10207.AuxNs2450.AuxNs3848.aux_eq_lem_8815 p (c := |K| + |c'|) ?_
    filter_upwards [hc'] with D hD
    have hpos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    have h1 := (hK s hs D).mono (div_le_div_of_nonneg_right (le_abs_self K) hpos.le)
    rw [AuxNs5758.eq_of_nnreal_lem_194] at h1
    have h2 := AuxNs5758.of_nnreal_lem_305 (div_nonneg (abs_nonneg c') hpos.le)
      (hD.mono (div_le_div_of_nonneg_right (le_abs_self c') hpos.le)) (n : ℝ≥0)
    rw [add_div]
    exact h1.trans h2
  have h_step_8265 : ∀ (n : ℕ) (s : (aux_sym_7932 p)ˣ), dist ((x s).aux_decl_133 n) (x s) ≤ dist y (y.aux_decl_133 n) := by
    intro n s
    obtain ⟨c', hc'⟩ := hx s
    have lim : Tendsto (fun D : ℕ => dist y (y.aux_decl_133 n) +
        2 * (|c'| / (p : ℝ) ^ D * √(aux_sym_4249.aux_sym_127 (M.Sub Unit)))) atTop (𝓝 (dist y (y.aux_decl_133 n))) := by
      have := (((aux_sym_10207.AuxNs2450.AuxNs3848.aux_sym_7972 p |c'|).mul_const
        (√(aux_sym_4249.aux_sym_127 (M.Sub Unit)))).const_mul 2).const_add (dist y (y.aux_decl_133 n))
      simpa using this
    refine ge_of_tendsto lim ?_
    filter_upwards [hc'] with D hD
    have hpos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    set g := auxDef_4375 (N.tor p D (aux_sym_10207.AuxNs2450.auxDef_10369 D s))⁻¹ with hg
    have hd : dist (g • y) (x s) ≤ |c'| / (p : ℝ) ^ D * √(aux_sym_4249.aux_sym_127 (M.Sub Unit)) :=
      aux_sym_10207.AuxNs2450.AuxNs3848.dist_le_lem_74 (div_nonneg (abs_nonneg c') hpos.le)
        (hD.mono (div_le_div_of_nonneg_right (le_abs_self c') hpos.le))
    have e1 : dist ((x s).aux_decl_133 n) ((g • y).aux_decl_133 n) ≤ dist (x s) (g • y) := by
      simpa using (aux_sym_6440.of_nnreal_lem_366 (n : ℝ≥0)).dist_le_mul (x s) (g • y)
    have e2 : (g • y).aux_decl_133 n = g • (y.aux_decl_133 n) := (AuxNs5758.eq_of_nnreal_lem_194 _ _ _).symm
    have aux_sym_7858 : dist ((g • y).aux_decl_133 n) (g • y) = dist y (y.aux_decl_133 n) := by
      rw [e2, dist_eq_lem_150, dist_comm]
    have t := dist_triangle4 ((x s).aux_decl_133 n) ((g • y).aux_decl_133 n) (g • y) (x s)
    have aux_sym_755 := dist_comm (x s) (g • y)
    linarith
  set e : ℕ → ℝ := fun n => dist y (y.aux_decl_133 n) with he
  have he0 : Tendsto e atTop (𝓝 0) := aux_sym_6440.tendsto_nhds_lem_263 y
  haveI : Infinite (OnePoint (aux_sym_7932 p)) :=
    Infinite.of_injective (fun a : aux_sym_7932 p => (a : OnePoint (aux_sym_7932 p))) OnePoint.coe_injective
  have h_step_26664 : ∀ᶠ s : OnePoint (aux_sym_7932 p) in cofinite,
      ∃ u : (aux_sym_7932 p)ˣ, (u : aux_sym_7932 p) ≠ 1 ∧ s = ((u : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
    have hfin : ({((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)), ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)), OnePoint.infty} :
        Set (OnePoint (aux_sym_7932 p))).Finite := Set.toFinite _
    rw [Filter.eventually_cofinite]
    refine hfin.subset ?_
    intro s hs
    simp only [Set.mem_setOf_eq] at hs
    induction s using OnePoint.rec with
    | infty => simp
    | coe a =>
      by_contra aux_sym_8036
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at aux_sym_8036
      obtain ⟨h0, h1, -⟩ := aux_sym_8036
      have h_step_51736 : a ≠ 0 := fun h => h0 (by rw [h])
      have h_step_48525 : a ≠ 1 := fun h => h1 (by rw [h])
      exact hs ⟨Units.mk0 a h_step_51736, h_step_48525, rfl⟩
  have hdist : ∀ n m, dist (ξ n) (ξ m) ≤ e n + e m := by
    intro n m
    have key : ∀ a b : M.F, aux_sym_2804 a ^ 2 + aux_sym_2804 b ^ 2 - 2 * aux_sym_6129 a b = dist a b ^ 2 := by
      intro a b
      simp only [aux_sym_6129]
      ring
    have lim : Tendsto (fun s => aux_sym_2804 (ξ n) ^ 2 + aux_sym_2804 (ξ m) ^ 2 - 2 * aux_sym_6129 ((ξ n).aux_sym_347 s) ((ξ m).aux_sym_347 s))
        cofinite (𝓝 (dist (ξ n) (ξ m) ^ 2)) := by
      have := ((AuxNs4528.tendsto_nhds_lem_252 (ξ n) (ξ m)).const_mul 2).const_sub (aux_sym_2804 (ξ n) ^ 2 + aux_sym_2804 (ξ m) ^ 2)
      convert this using 2
      simp only [aux_sym_6129]
      ring
    have hb : ∀ᶠ s in cofinite,
        aux_sym_2804 (ξ n) ^ 2 + aux_sym_2804 (ξ m) ^ 2 - 2 * aux_sym_6129 ((ξ n).aux_sym_347 s) ((ξ m).aux_sym_347 s) ≤ (e n + e m) ^ 2 := by
      filter_upwards [h_step_26664] with s hs
      obtain ⟨u, hu, rfl⟩ := hs
      rw [← AuxNs4528.aux_eq_lem_8989 (ξ n) ((u : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)),
        ← AuxNs4528.aux_eq_lem_8989 (ξ m) ((u : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)), h_step_23817 n u hu, h_step_23817 m u hu, key]
      have t := dist_triangle ((x u).aux_decl_133 n) (x u) ((x u).aux_decl_133 m)
      have h1 := h_step_8265 n u
      have h2 := h_step_8265 m u
      have h3 := dist_comm (x (u : aux_sym_7932 p)) ((x u).aux_decl_133 m)
      have h4 : dist ((x u).aux_decl_133 n) ((x u).aux_decl_133 m) ≤ e n + e m := by
        simp only [he]
        linarith
      gcongr
    have := le_of_tendsto lim hb
    have aux_sym_9403 : 0 ≤ e n := dist_nonneg
    have hem : 0 ≤ e m := dist_nonneg
    nlinarith [dist_nonneg (x := ξ n) (y := ξ m)]
  have h_step_38345 : CauchySeq ξ := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨aux_sym_3759, aux_sym_6804⟩ := eventually_atTop.1 (he0.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨aux_sym_3759, fun m hm n hn => ?_⟩
    have := hdist m n
    linarith [aux_sym_6804 m hm, aux_sym_6804 n hn]
  obtain ⟨h_step_52124, hlim⟩ := cauchySeq_tendsto_of_complete h_step_38345
  have h_step_20218 : Tendsto (fun n : ℕ => y.aux_decl_133 n) atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa [dist_comm] using aux_sym_6440.tendsto_nhds_lem_263 y)
  have h_step_3145 : ∀ s : aux_sym_7932 p, s ≠ 0 → s ≠ 1 → h_step_52124.aux_sym_347 (s : OnePoint (aux_sym_7932 p)) = x s := by
    intro s h0 h1
    have hA' : Tendsto (fun n => (ξ n).aux_sym_347 (s : OnePoint (aux_sym_7932 p))) atTop (𝓝 (h_step_52124.aux_sym_347 s)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => AuxNs4528.dist_le_lem_139 (ξ n) h_step_52124 _)
        (tendsto_iff_dist_tendsto_zero.1 hlim)
    have hB : Tendsto (fun n => (ξ n).aux_sym_347 (s : OnePoint (aux_sym_7932 p))) atTop (𝓝 (x s)) := by
      have aux_sym_6595 : ∀ n, (ξ n).aux_sym_347 (s : OnePoint (aux_sym_7932 p)) = (x s).aux_decl_133 n :=
        fun n => h_step_23817 n (Units.mk0 s h0) h1
      simp_rw [aux_sym_6595]
      exact tendsto_iff_dist_tendsto_zero.2 (by simpa [dist_comm] using aux_sym_6440.tendsto_nhds_lem_263 (x s))
    exact tendsto_nhds_unique hA' hB
  have hc0 : AuxNs4528.aux_sym_281 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) N.up h_step_52124 = -aux_sym_6129 N.aux_sym_9054 y := by
    have h1 := AuxNs2833.tendsto_nhds_lem_195 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) (tendsto_const_nhds (x := N.up)) hlim
    have h2 : Tendsto (fun n => AuxNs4528.aux_sym_281 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) N.up (ξ n)) atTop
        (𝓝 (-aux_sym_6129 N.aux_sym_9054 y)) := by
      simp_rw [h_step_24159]
      exact (AuxNs2833.tendsto_nhds_lem_260 tendsto_const_nhds h_step_20218).neg
    exact tendsto_nhds_unique h1 h2
  have h_step_51065 : AuxNs4528.aux_sym_281 OnePoint.infty N.aux_sym_9054 h_step_52124 = -aux_sym_6129 N.up y := by
    have h1 := AuxNs2833.tendsto_nhds_lem_195 OnePoint.infty (tendsto_const_nhds (x := N.aux_sym_9054)) hlim
    have h2 : Tendsto (fun n => AuxNs4528.aux_sym_281 OnePoint.infty N.aux_sym_9054 (ξ n)) atTop (𝓝 (-aux_sym_6129 N.up y)) := by
      simp_rw [h_step_43694]
      exact (AuxNs2833.tendsto_nhds_lem_260 tendsto_const_nhds h_step_20218).neg
    exact tendsto_nhds_unique h1 h2
  have hb : Tendsto (fun n : ℕ => -aux_sym_6129 N.up (y.aux_decl_133 n) - aux_sym_6129 N.aux_sym_9054 (y.aux_decl_133 n)) atTop
      (𝓝 (-aux_sym_6129 N.up y - aux_sym_6129 N.aux_sym_9054 y)) :=
    (AuxNs2833.tendsto_nhds_lem_260 tendsto_const_nhds h_step_20218).neg.sub
      (AuxNs2833.tendsto_nhds_lem_260 tendsto_const_nhds h_step_20218)
  have hB : 0 ≤ -aux_sym_6129 N.up y - aux_sym_6129 N.aux_sym_9054 y :=
    ge_of_tendsto' hb fun n => le_trans ENNReal.toReal_nonneg (aux_sym_4448 n)
  have h_step_30864 : ∀ n, (ξ n).aux_sym_235 ≤ ENNReal.ofReal (-aux_sym_6129 N.up (y.aux_decl_133 n) - aux_sym_6129 N.aux_sym_9054 (y.aux_decl_133 n)) := by
    intro n
    rw [← ENNReal.ofReal_toReal (hfin n)]
    exact ENNReal.ofReal_le_ofReal (aux_sym_4448 n)
  have hle : h_step_52124.aux_sym_235 ≤ ENNReal.ofReal (-aux_sym_6129 N.up y - aux_sym_6129 N.aux_sym_9054 y) := by
    refine (AuxNs4528.filter_le_of_tendsto_nhds_lem_2 h_step_52124 ξ hlim).trans ?_
    rw [← (ENNReal.tendsto_ofReal hb).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall h_step_30864)
  have h_step_25778 : h_step_52124.AuxNs1207 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have h_step_42094 : h_step_52124.aux_sym_92 ≤ -aux_sym_6129 N.up y - aux_sym_6129 N.aux_sym_9054 y := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal hB] at this
  exact ⟨h_step_52124, h_step_25778, h_step_3145, hc0, h_step_51065, h_step_42094⟩

end aux_sym_10207.AuxNs829
