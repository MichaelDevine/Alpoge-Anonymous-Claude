module

public import Proofs.Measure.MeasureTendstoEventuallyLe14
import Proofs.Measure.MeasureFilterDistMem
import Proofs.Topology.TendstoEventuallyNhds20
import Proofs.Topology.TendstoEventuallyNhdsLe16
import Proofs.Topology.CoprimeTendstoEventuallyLe

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020 AuxStruct315

namespace AuxStruct10
variable {R : AuxNs6363} {S : AuxStruct10 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.AuxNs4330}

theorem finset_sum_mem_lem_43 {y y' : S.A.M.F} {ρ ρ' : ℕ} (h : aux_sym_10033.AuxNs2652 y ρ) (h' : aux_sym_10033.AuxNs2652 y' ρ')
    (hc : auxDef_7304 y y') (φ : S.A.M.Sub Unit → ℝ) :
    aux_sym_10033.AuxNs2652 (y ⊞₂ y') (ρ + ρ') ∧ ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂
        y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i)
          := by
  exact ⟨h.box h', MeasureFilterNs27.finset_sum_mem_lem_58 h h' hc φ⟩

theorem aux_sym_96.eq_of_eventually_filter_lem_5 (h : S.aux_sym_96 y x.1) (h' : S.aux_sym_96 y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), auxDef_7304 (y i) (y' i)) : S.ht (fun i => y i ⊞₂ y' i) = S.ht y +
        S.ht y' := by
  obtain ⟨ρ, hρ, -⟩ := h.1.range
  obtain ⟨ρ', h_step_39170, -⟩ := h'.1.range
  refine aux_eq_lem_6276 (((aux_sym_7570.tendsto_nhds_le_lem_24 h.1).1.add (aux_sym_7570.tendsto_nhds_le_lem_24 h'.1).1).congr' ?_)
  filter_upwards [hc] with i hi
  rw [MeasureFilterNs27.aux_lem_14374 S.d (h.1.fin i) (h'.1.fin i) (hρ i) (h_step_39170 i) hi, add_div]

private theorem aux_sym_96.aux_lem_29105 (h : S.aux_sym_96 y x.1) (a : ℕ) : ∃ w, S.aux_sym_96 w (S.aux_decl_133 a x).1 ∧
    (∀ i, aux_sym_10033.AuxNs2652 (w i) (2 * a * S.lam i)) ∧ ∀ i, MeasureFilterNs27.AuxNs5889 (w i) (y i) := by
  obtain ⟨ρ, hρ, -⟩ := h.1.range
  choose w aux_sym_7538 hD hd hI hs using fun i =>
    MeasureFilterNs27.aux_lem_29105 S.d (h.1.fin i) (hρ i) ((a : ℝ≥0) * S.lam i)
  have hI' : ∀ i, aux_sym_10033.AuxNs2652 (w i) (2 * a * S.lam i) := fun i => by
    simpa [mul_assoc, ← Nat.cast_mul] using hI i
  obtain ⟨y', hy', -, hdist, -⟩ := aux_sym_96.aux_decl_133 (S := S) h (a : ℝ≥0)
  have h5 : ∀ i, dist (y' i) (w i) ≤ 5 := fun i => by
    linarith [(dist_triangle_right _ _ _).trans (add_le_add (hdist i) (hd i))]
  have hm : aux_sym_4249.aux_sym_127 (S.A.M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_eq_lem_7075, S.A.mass]; simp
  have h_step_47938 : ∀ i, |(w i).aux_sym_181 - (y' i).aux_sym_181| ≤ 5 := fun i => abs_le_of_sq_le_sq (by
    nlinarith [aux_sym_6440.dist_eq_lem_100 hm (w i) (y' i), dist_comm (w i) (y' i), h5 i,
      dist_nonneg (x := w i) (y := y' i)]) (by norm_num)
  have adm : S.aux_sym_7570 w :=
    { fin := aux_sym_7538
      range := ⟨fun i => 2 * a * S.lam i, hI',
        ((AuxNs2793.filter_lem_14 S).const_mul_left (2 * a : ℝ)).congr_left
          fun i => by push_cast; ring⟩
      mean := AuxNs2793.filter_of_tendsto_nhds_lem S (by simpa [sub_div] using
        (AuxNs2793.tendsto_nhds_of_eventually_lem_15 S (.of_forall h_step_47938)).add hy'.1.mean.tendsto_div_nhds_zero)
      height := (Asymptotics.isBigO_of_le _ fun i => by
        simpa [abs_of_nonneg, S.d.aux_sym_3481, aux_sym_7538 i, h.1.fin i] using hD i).trans h.1.height }
  exact ⟨w, aux_sym_96.aux_lem_546 hy' adm (AuxNs2793.tendsto_nhds_of_eventually_lem_15 S
    (.of_forall fun i => by rw [abs_of_nonneg dist_nonneg]; exact h5 i)), hI', hs⟩

private theorem tendsto_nhds_lem_299 {w : ℕ → S.A.M.F} (h : S.aux_sym_96 y x.1) (hw : S.aux_sym_96 w z.1) {ρ r : ℕ →
    ℕ} {c : ℕ}
    (int : ∀ i, aux_sym_10033.AuxNs2652 (y i) (ρ i)) (aux_sym_3811 : ∀ i, aux_sym_10033.AuxNs2652 (w i) (r i)) (hρ : ∀ i, ρ i ≤ c *
        S.lam i)
    (hr : ∀ i, r i ≤ c * S.lam i) :
    Tendsto (fun i => S.d.aux_sym_8246 (y i) (w i) (ρ i) (r i) (u₀ R i) / ((S.lam i : ℝ) ^ 2 * Real.log
        (u₀ R i)))
      (R.U : Filter ℕ) (𝓝 (S.aux_sym_5482 x z)) := by
  have key := (S.aux_lem_29949 aux_eq_lem_10881.1).aux_sym_8246 x z y w ρ r c (fun i => (u₀ R i : ℚ)) 1 h hw
    (.of_forall fun i => ⟨int i, aux_sym_3811 i, by exact_mod_cast hρ i, by exact_mod_cast hr i, by
      rw [Nat.abs_cast]
      exact_mod_cast (Nat.one_le_ceil_iff.mpr (Real.exp_pos _) : 1 ≤ u₀ R i)⟩)
          (tendsto_const_nhds.congr' ?_)
  · simpa [aux_sym_5482] using key
  filter_upwards [AuxNs2793.aux_le_lem_4201 R] with i aux_sym_5952
  simp [div_self (Real.log_pos (show (1 : ℝ) < u₀ R i from
    (Real.one_lt_exp_iff.mpr (by linarith)).trans_le (Nat.le_ceil _))).ne']

private theorem of_eventually_filter_lem_15 (h : S.aux_sym_96 y x.1) (h' : S.aux_sym_96 y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), auxDef_7304 (y i) (y' i)) (z : S.X) (a : ℕ) :
    S.aux_sym_5482 (S.aux_decl_133 a x ⊞ S.aux_decl_133 a x') (S.aux_decl_133 a z) =
      S.aux_sym_5482 (S.aux_decl_133 a x) (S.aux_decl_133 a z) + S.aux_sym_5482 (S.aux_decl_133 a x') (S.aux_decl_133 a z) := by
  obtain ⟨w, hw, aux_sym_5892, aux_sym_2220⟩ := aux_sym_96.aux_lem_29105 h a
  obtain ⟨w', hw', h_step_47260, h_step_14492⟩ := aux_sym_96.aux_lem_29105 h' a
  obtain ⟨v, aux_sym_6589, aux_sym_1850, -⟩ := aux_sym_96.aux_lem_29105 (S.aux_lem_28598 z) a
  have t := fun i => le_refl (2 * a * S.lam i)
  refine tendsto_nhds_unique (tendsto_nhds_lem_299 (hw.box hw').1 aux_sym_6589 (fun i => (aux_sym_5892 i).box (h_step_47260 i)) aux_sym_1850
    (c := 4 * a) (by intro; ring_nf; rfl) (by intro; nlinarith))
    (((tendsto_nhds_lem_299 hw aux_sym_6589 aux_sym_5892 aux_sym_1850 t t).add (tendsto_nhds_lem_299 hw' aux_sym_6589 h_step_47260 aux_sym_1850 t t)).congr' ?_)
  filter_upwards [hc] with i hi
  rw [MeasureFilterNs27.aux_eq_lem_13767 S.d (aux_sym_5892 i) (h_step_47260 i) ((aux_sym_2220 i).aux_lem_32116 (h_step_14492 i) hi), add_div]

theorem aux_sym_96.eq_of_eventually_filter_lem_2 (h : S.aux_sym_96 y x.1) (h' : S.aux_sym_96 y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), auxDef_7304 (y i) (y' i)) (z : S.X) : S.aux_sym_5482 (x ⊞ x') z = S.aux_sym_5482 x z +
        S.aux_sym_5482 x' z := by
  have hl := S.aux_sym_8186 (aux_eq_lem_10881 (R := R)).1
  have aux_sym_6077 : ∀ u : S.X, Tendsto (fun a : ℕ => S.aux_decl_133 a u) atTop (𝓝 u) :=
    fun u => (S.aux_sym_5583 u).comp tendsto_natCast_atTop_atTop
  have aux_sym_3795 := (hl.continuous_lem_66.tendsto z).comp (aux_sym_6077 z)
  have L := hl.tendsto_nhds_of_filter_lem_9 ((AuxNs4291.continuous_lem_69.tendsto _).comp ((aux_sym_6077 x).prodMk_nhds (aux_sym_6077 x'))) aux_sym_3795
  exact tendsto_nhds_unique L (((hl.tendsto_nhds_of_filter_lem_9 (aux_sym_6077 x) aux_sym_3795).add (hl.tendsto_nhds_of_filter_lem_9 (aux_sym_6077 x') aux_sym_3795)).congr
    fun a => (of_eventually_filter_lem_15 h h' hc z a).symm)

private theorem log_sum_le_lem_47 (U U' : S.A.M.Sub Unit) :
    0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.auxDef_9267 ℓ U U' :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    ENNReal.toReal_nonneg

private theorem aux_le_lem_5144 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ S.lam i * R.J i := by
  filter_upwards [R.hU (S.aux_sym_9372.eventually_ge_atTop 1), R.hU (R.aux_sym_5952.eventually_ge_atTop 1)]
    with i h₁ h₂
  have : (1 : ℝ) ≤ S.lam i := by exact_mod_cast h₁
  nlinarith

theorem aux_sym_2464.tendsto_nhds_lem_54 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') : Tendsto (fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.auxDef_9267 ℓ (T i) (T' i)) / (S.lam i * R.J i)) (R.U : Filter
        ℕ)
    (𝓝 (S.aux_decl_345 T T')) := by
  have e := ((h.aux_decl_213 h').tendsto_nhds_lem_82.add (h.aux_decl_208 h').tendsto_nhds_lem_82).sub (h.tendsto_nhds_lem_82.add h'.tendsto_nhds_lem_82)
  refine tendsto_nhds_lem_109 _ (C := S.aux_sym_92 (T ⊔ T') + S.aux_sym_92 (T ⊓ T') - (S.aux_sym_92 T + S.aux_sym_92 T') + 5) ?_
  filter_upwards [e.eventually (gt_mem_nhds (lt_add_one _)), S.aux_le_lem_5144] with i hi h1
  have hp : (0 : ℝ) < S.lam i * R.J i := by linarith
  have hs := S.d.aux_lem_171 (h.word i) (h'.word i)
  simp only [Pi.sup_apply, Pi.inf_apply, Fintype.card_unit, ← add_div, ← sub_div,
    div_lt_iff₀ hp] at hi hs
  rw [abs_of_nonneg (div_nonneg (log_sum_le_lem_47 _ _) hp.le), div_le_iff₀ hp]
  push_cast at hs
  linarith

theorem aux_sym_2464.aux_le_lem_4095 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') : 0 ≤ S.aux_decl_345 T T' :=
  ge_of_tendsto (h.tendsto_nhds_lem_54 h') (S.aux_le_lem_5144.mono fun _ hi =>
    div_nonneg (log_sum_le_lem_47 _ _) (by linarith))

private theorem aux_sym_2464.tendsto_nhds_lem_59 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') :
    Tendsto (fun i => S.d.logSumDef_11 (S.aux_sym_10370 T i) (S.aux_sym_10370 T' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U :
        Filter ℕ)
      (𝓝 (S.aux_sym_92 (T ⊔ T') + S.aux_sym_92 (T ⊓ T') - S.aux_sym_92 T - S.aux_sym_92 T' - S.aux_decl_345 T T')) := by
  refine Tendsto.congr' ?_ (((((h.aux_decl_213 h').tendsto_nhds_lem_82.add (h.aux_decl_208 h').tendsto_nhds_lem_82).sub
    h.tendsto_nhds_lem_82).sub h'.tendsto_nhds_lem_82).sub (h.tendsto_nhds_lem_54 h'))
  filter_upwards [aux_le_lem_5144 (S := S)] with i hi
  rw [aux_sym_10370, aux_sym_10370, MeasureFilterNs27.log_sum_of_nnreal_lem S.d (h.word i) (h'.word i)]
  simp only [Pi.sup_apply, Pi.inf_apply, NNReal.coe_natCast]
  field_simp

private theorem aux_lem_11071 (le : T' ≤ T) (i : ℕ) : auxDef_7304 (S.aux_sym_10370 T i) (S.aux_sym_10370 T' i) :=
  ((MeasureFilterNs27.of_nnreal_lem_256 _ _).aux_sym_366 _).aux_lem_32116 ((MeasureFilterNs27.of_nnreal_lem_256 _ _).aux_sym_366 _)
    (MeasureFilterNs27.aux_lem_28177 (le i))

theorem aux_sym_2464.aux_le_lem_8233 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') (z : S.X) :
    S.AuxNs5395 z T + S.AuxNs5395 z T' + S.aux_decl_345 T T' ≤ S.AuxNs5395 z (T ⊔ T') + S.AuxNs5395 z (T ⊓ T') := by
  have key := le_of_tendsto_eventually_lem_9 (S := S) (c := 1) (aux_eq_lem_10881 (R := R)).1 rfl (S.aux_decl_135.ν (P₀ R) z)
    h.aux_lem_21023 h'.aux_lem_21023 (by simpa using aux_lem_8494 T) (by simpa using aux_lem_8494 T')
    (.of_forall fun _ => le_rfl) (h.tendsto_nhds_lem_59 h')
  have := (h.aux_decl_213 h').aux_lem_21023.eq_of_eventually_filter_lem_2 (h.aux_decl_208 h').aux_lem_21023 (.of_forall (aux_lem_11071 inf_le_sup)) z
  rw [(aux_eq_lem_10881 (R := R)).2, one_mul] at key
  rw [← h.aux_eq_lem_13121 h'] at this
  change S.aux_sym_5482 _ z + S.aux_sym_5482 _ z - S.aux_sym_5482 _ z ≤ _ at key
  simp only [AuxNs5395]
  linarith

theorem aux_sym_226 (S : AuxStruct10 R) : S.aux_decl_135.AuxStruct286 := by
  intro u u' ξ aux_sym_444 x z hu hu' e
  set t : ℝ := ξ * (aux_sym_360.inf u).depth R
  have t0 : 0 ≤ t := mul_nonneg ξ.2 (hu.2.2 u rfl).le
  set c : ℕ → ℕ := fun i => ⌈Real.exp (t * R.J i)⌉₊
  have hac : ∀ i, 0 < 1 ∧ 1 ≤ c i := fun i => ⟨one_pos, Nat.one_le_ceil_iff.2 (Real.exp_pos _)⟩
  have b : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ t * R.J i ≤ Real.log (c i) ∧
      Real.log (c i) ≤ t * R.J i + Real.log 2 := (AuxNs2793.aux_le_lem_4201 R).mono fun i h => by
    have := Real.one_le_exp (mul_nonneg t0 (by linarith) : 0 ≤ t * R.J i)
    have : (c i : ℝ) < Real.exp (t * R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h3 : Real.exp (t * R.J i) ≤ c i := Nat.le_ceil _
    refine ⟨h, (Real.le_log_iff_exp_le (by linarith)).2 h3, ?_⟩
    rw [← Real.log_exp (t * R.J i), ← Real.log_mul (Real.exp_pos _).ne' two_ne_zero]
    exact Real.log_le_log (by linarith) (by linarith)
  have hc : R.AuxNs408 (aux_sym_2745 c) := ⟨t + 1, b.mono fun i hi => by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), ← Real.exp_log (Nat.cast_pos.2 (hac
        i).2)]
    exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_lt_d9, hi.1, hi.2.2])⟩
  have hs : R.aux_decl_53 (fun i => Real.log (c i / ((1 : ℕ) : ℝ))) = t := R.aux_eq_lem_283 <| by
    simp only [Nat.cast_one, div_one]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((tendsto_const_nhds (x := Real.log 2)).div_atTop
          AuxNs6363.tendsto_filter_lem_9).const_add t)
      (b.mono fun i hi => by rw [le_div_iff₀ (by linarith)]; exact hi.2.1)
      (b.mono fun i hi => ?_)
    rw [div_le_iff₀ (by linarith [hi.1]), add_mul, div_mul_cancel₀ _ (by linarith [hi.1])]
    linarith [hi.2.2]
  exact (S.aux_sym_8821 hac hc u ξ x z hu hs).symm.trans (S.aux_sym_8821 hac hc u' aux_sym_444 x z hu' (hs.trans e))

end AuxStruct10
end aux_sym_4249.AuxNs1028
