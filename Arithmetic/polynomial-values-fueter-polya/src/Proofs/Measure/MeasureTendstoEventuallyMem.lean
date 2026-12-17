module

public import Proofs.Measure.MeasureTendstoEventuallyLe5
import Proofs.Measure.MeasureFilterDistLe10
import Proofs.Topology.TendstoEventuallyNhds2
import Proofs.Topology.TendstoEventuallyNhdsLe
import Proofs.Topology.TendstoEventuallyNhdsLe3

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
    aux_sym_10033.AuxNs2652 (y ⊞₂ y') (ρ + ρ') ∧ ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) :=
  ⟨h.box h', MeasureFilterNs27.finset_sum_mem_lem_58 h h' hc φ⟩

theorem aux_sym_96.eq_of_eventually_filter_lem_5 (h : S.aux_sym_96 y x.1) (h' : S.aux_sym_96 y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), auxDef_7304 (y i) (y' i)) : S.ht (fun i => y i ⊞₂ y' i) = S.ht y + S.ht y' := by
  obtain ⟨ρ, aux_sym_5829, -⟩ := h.1.range
  obtain ⟨ρ', aux_sym_10838, -⟩ := h'.1.range
  refine aux_eq_lem_6276 (((aux_sym_7570.tendsto_nhds_le_lem_24 h.1).1.add (aux_sym_7570.tendsto_nhds_le_lem_24 h'.1).1).congr' ?_)
  filter_upwards [hc] with i hi
  rw [MeasureFilterNs27.aux_lem_14374 S.d (h.1.fin i) (h'.1.fin i) (aux_sym_5829 i) (aux_sym_10838 i) hi, add_div]

private theorem aux_sym_96.aux_lem_29105 (h : S.aux_sym_96 y x.1) (a : ℕ) : ∃ w, S.aux_sym_96 w (S.aux_decl_133 a x).1 ∧
    (∀ i, aux_sym_10033.AuxNs2652 (w i) (2 * a * S.lam i)) ∧ ∀ i, MeasureFilterNs27.AuxNs5889 (w i) (y i) := by
  obtain ⟨ρ, aux_sym_5829, -⟩ := h.1.range
  obtain ⟨v, aux_sym_6589, le, close, -⟩ := aux_sym_96.aux_decl_133 h a
  choose w fin hD aux_sym_3679 int steps using fun i => MeasureFilterNs27.aux_lem_29105 S.d (h.1.fin i) (aux_sym_5829 i) (a * S.lam i)
  have aux_sym_3811 : ∀ i, aux_sym_10033.AuxNs2652 (w i) (2 * a * S.lam i) := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast, mul_assoc] using int i
  refine ⟨w, (TendstoEventuallyNs4.le_of_tendsto_eventually_lem_7 aux_sym_6589 fin aux_sym_3811 ?_ (AuxNs2793.tendsto_nhds_of_eventually_lem_15 S (c := 5) (.of_forall fun i => ?_))
    (c := S.ht y) fun ε hε => ?_).1, aux_sym_3811, steps⟩
  · simpa only [Nat.cast_mul] using (AuxNs2793.filter_lem_14 S).const_mul_left ((2 : ℕ) * a : ℝ)
  · rw [abs_of_nonneg dist_nonneg]
    linarith [dist_triangle_right (v i) (w i) ((y i).aux_decl_133 (a * S.lam i)).aux_sym_2728, close i, aux_sym_3679 i]
  · filter_upwards [(aux_sym_7570.tendsto_nhds_le_lem_24 h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), AuxNs2793.aux_lem_21404 S]
      with i hi pos
    exact (div_le_div_of_nonneg_right (hD i) pos.le).trans hi

private theorem tendsto_nhds_lem_299 {w : ℕ → S.A.M.F} (h : S.aux_sym_96 y x.1) (hw : S.aux_sym_96 w z.1) {ρ r : ℕ → ℕ} {c : ℕ}
    (int : ∀ i, aux_sym_10033.AuxNs2652 (y i) (ρ i)) (aux_sym_3811 : ∀ i, aux_sym_10033.AuxNs2652 (w i) (r i)) (hρ : ∀ i, ρ i ≤ c * S.lam i)
    (hr : ∀ i, r i ≤ c * S.lam i) :
    Tendsto (fun i => S.d.aux_sym_8246 (y i) (w i) (ρ i) (r i) (u₀ R i) / ((S.lam i : ℝ) ^ 2 * Real.log (u₀ R i)))
      (R.U : Filter ℕ) (𝓝 (S.aux_sym_5482 x z)) := by
  have ok : (P₀ R).AuxNs149 R := aux_eq_lem_10881.1
  have lim := (S.aux_lem_29949 ok).aux_sym_8246 x z y w ρ r c (fun i => u₀ R i) 1 h hw ?_ (tendsto_const_nhds.congr' ?_)
  · rwa [one_smul] at lim
  · filter_upwards [ok.1] with i hi
    refine ⟨int i, aux_sym_3811 i, by exact_mod_cast hρ i, by exact_mod_cast hr i, ?_⟩
    rw [Nat.abs_cast]
    exact_mod_cast one_le_two.trans hi
  · filter_upwards [ok.eventually_filter_lt_lem] with i hi
    rw [Rat.cast_natCast, Nat.abs_cast, NNReal.coe_one]
    exact (div_self hi.ne').symm

private theorem of_eventually_filter_lem_15 (h : S.aux_sym_96 y x.1) (h' : S.aux_sym_96 y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), auxDef_7304 (y i) (y' i)) (z : S.X) (a : ℕ) :
    S.aux_sym_5482 (S.aux_decl_133 a x ⊞ S.aux_decl_133 a x') (S.aux_decl_133 a z) =
      S.aux_sym_5482 (S.aux_decl_133 a x) (S.aux_decl_133 a z) + S.aux_sym_5482 (S.aux_decl_133 a x') (S.aux_decl_133 a z) := by
  obtain ⟨v, aux_sym_6589, int, steps⟩ := h.aux_lem_29105 a
  obtain ⟨v', hv', aux_sym_3811, steps'⟩ := h'.aux_lem_29105 a
  obtain ⟨w, hw, h_step_55957, -⟩ := (S.aux_lem_28598 z).aux_lem_29105 a
  have aux_sym_8482 : ∀ i, 2 * a * S.lam i ≤ 4 * a * S.lam i := fun i => by gcongr; norm_num
  have aux_sym_545 := tendsto_nhds_lem_299 (x := S.aux_decl_133 a x ⊞ S.aux_decl_133 a x') (aux_sym_6589.box hv').1 hw (c := 4 * a)
    (fun i => (int i).box (aux_sym_3811 i)) h_step_55957 (fun i => le_of_eq (by ring)) aux_sym_8482
  refine tendsto_nhds_unique aux_sym_545 (((tendsto_nhds_lem_299 aux_sym_6589 hw int h_step_55957 aux_sym_8482 aux_sym_8482).add
    (tendsto_nhds_lem_299 hv' hw aux_sym_3811 h_step_55957 aux_sym_8482 aux_sym_8482)).congr' ?_)
  filter_upwards [hc] with i hi
  rw [MeasureFilterNs27.aux_eq_lem_13767 S.d (int i) (aux_sym_3811 i) ((steps i).aux_lem_32116 (steps' i) hi), add_div]

theorem aux_sym_96.eq_of_eventually_filter_lem_2 (h : S.aux_sym_96 y x.1) (h' : S.aux_sym_96 y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), auxDef_7304 (y i) (y' i)) (z : S.X) : S.aux_sym_5482 (x ⊞ x') z = S.aux_sym_5482 x z + S.aux_sym_5482 x' z := by
  have aux_sym_8186 := S.aux_sym_8186 (aux_eq_lem_10881 (R := R)).1
  have clip : ∀ x : S.X, Tendsto (fun a : ℕ => S.aux_decl_133 a x) atTop (𝓝 x) := fun x =>
    (S.aux_sym_5583 x).comp tendsto_natCast_atTop_atTop
  have point := (aux_sym_8186.continuous_lem_137.tendsto z).comp (clip z)
  have box : Tendsto (fun a : ℕ => S.aux_decl_133 a x ⊞ S.aux_decl_133 a x') atTop (𝓝 (x ⊞ x')) :=
    (AuxNs4291.continuous_lem_69.tendsto (x, x')).comp (f := fun a : ℕ => (S.aux_decl_133 a x, S.aux_decl_133 a x'))
      ((clip x).prodMk_nhds (clip x'))
  exact tendsto_nhds_unique (aux_sym_8186.tendsto_nhds_of_filter_lem_9 box point)
    (((aux_sym_8186.tendsto_nhds_of_filter_lem_9 (clip x) point).add (aux_sym_8186.tendsto_nhds_of_filter_lem_9 (clip x') point)).congr fun a =>
      (of_eventually_filter_lem_15 h h' hc z a).symm)

private theorem log_sum_le_lem_47 (U U' : S.A.M.Sub Unit) :
    0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.auxDef_9267 ℓ U U' :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem aux_le_lem_5144 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ S.lam i * R.J i :=
  S.eventually_filter_le_lem_83.mono fun _ hi => one_le_mul_of_one_le_of_one_le hi.1 hi.2

theorem aux_sym_2464.tendsto_nhds_lem_54 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') : Tendsto (fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.auxDef_9267 ℓ (T i) (T' i)) / (S.lam i * R.J i)) (R.U : Filter ℕ)
    (𝓝 (S.aux_decl_345 T T')) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine tendsto_nhds_lem_109 R.U (C := C + C' + 4) ?_
  filter_upwards [hC, hC', aux_le_lem_5144 (S := S)] with i hi hi' one
  have sup := S.d.aux_lem_171 (h.word i) (h'.word i)
  rw [Fintype.card_unit, Nat.cast_one] at sup
  rw [abs_of_nonneg (div_nonneg (log_sum_le_lem_47 _ _) (by linarith)), div_le_iff₀ (by linarith)]
  linarith [S.d.nonpos _ ((h.word i).sup (h'.word i)), S.d.nonpos _ ((h.word i).inf (h'.word i))]

theorem aux_sym_2464.aux_le_lem_4095 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') : 0 ≤ S.aux_decl_345 T T' :=
  ge_of_tendsto (h.tendsto_nhds_lem_54 h') ((aux_le_lem_5144 (S := S)).mono fun _ one =>
    div_nonneg (log_sum_le_lem_47 _ _) (by linarith))

private theorem aux_sym_2464.tendsto_nhds_lem_59 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') :
    Tendsto (fun i => S.d.logSumDef_11 (S.aux_sym_10370 T i) (S.aux_sym_10370 T' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.aux_sym_92 (T ⊔ T') + S.aux_sym_92 (T ⊓ T') - S.aux_sym_92 T - S.aux_sym_92 T' - S.aux_decl_345 T T')) := by
  refine ((((((h.aux_decl_213 h').tendsto_nhds_lem_82.add (h.aux_decl_208 h').tendsto_nhds_lem_82).sub h.tendsto_nhds_lem_82).sub h'.tendsto_nhds_lem_82).sub
    (h.tendsto_nhds_lem_54 h'))).congr' ?_
  filter_upwards [S.aux_le_lem_6335] with i one
  rw [aux_sym_10370, aux_sym_10370, MeasureFilterNs27.log_sum_of_nnreal_lem S.d (h.word i) (h'.word i), NNReal.coe_natCast, sq, mul_assoc,
    mul_div_mul_left _ _ (by linarith)]
  simp only [← add_div, ← sub_div, Pi.sup_apply, Pi.inf_apply]

private theorem aux_lem_11071 (le : T' ≤ T) (i : ℕ) : auxDef_7304 (S.aux_sym_10370 T i) (S.aux_sym_10370 T' i) :=
  ((MeasureFilterNs27.of_nnreal_lem_256 _ _).aux_sym_366 _).aux_lem_32116 ((MeasureFilterNs27.of_nnreal_lem_256 _ _).aux_sym_366 _) (MeasureFilterNs27.aux_lem_28177 (le i))

theorem aux_sym_2464.aux_le_lem_8233 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') (z : S.X) :
    S.AuxNs5395 z T + S.AuxNs5395 z T' + S.aux_decl_345 T T' ≤ S.AuxNs5395 z (T ⊔ T') + S.AuxNs5395 z (T ⊓ T') := by
  have col := le_of_tendsto_eventually_lem_9 (c := 1) aux_eq_lem_10881.1 rfl (S.aux_decl_135.ν (P₀ R) z) h.aux_lem_21023 h'.aux_lem_21023
    (fun i => (one_mul (S.lam i)).symm ▸ aux_lem_8494 T i) (fun i => (one_mul (S.lam i)).symm ▸ aux_lem_8494 T' i)
    (.of_forall fun _ => le_rfl) (h.tendsto_nhds_lem_59 h')
  rw [aux_eq_lem_10881.2, one_mul, h.aux_eq_lem_13121 h'] at col
  have chain := (h.aux_decl_213 h').aux_lem_21023.eq_of_eventually_filter_lem_2 (h.aux_decl_208 h').aux_lem_21023 (.of_forall (aux_lem_11071 inf_le_sup)) z
  change S.aux_sym_5482 _ z + S.aux_sym_5482 _ z - S.aux_sym_5482 _ z ≤ _ at col
  simp only [AuxNs5395]
  linarith

theorem aux_sym_226 (S : AuxStruct10 R) : S.aux_decl_135.AuxStruct286 := by
  intro u u' ξ aux_sym_444 x z hu hu' e
  have size : R.aux_decl_53 (fun i => Real.log (u₀ R i / (1 : ℕ))) = 1 := by
    simp only [Nat.cast_one, div_one]
    exact aux_eq_lem_10881.2
  have aux_sym_5421 : ∀ {u : ℕ → ℕ} (ξ 𝔡 : ℝ≥0), (aux_sym_360.inf u).AuxNs149 R → (𝔡 : ℝ) = (aux_sym_360.inf u).depth R →
      (aux_sym_360.inf u).depth R * (S.aux_sym_195 _).aux_sym_5047 x ((S.aux_sym_195 (.inf u)).ν (ξ • z)) =
        S.aux_sym_10956 (fun _ => 1) (u₀ R) x ((ξ * 𝔡) • z) := fun {u} ξ 𝔡 hu h_step_11634 => by
    have ne : 𝔡 ≠ 0 := (NNReal.coe_pos.1 (h_step_11634 ▸ hu.2.2 u rfl)).ne'
    rw [S.aux_sym_8821 (c := u₀ R) (fun i => ⟨one_pos, Nat.ceil_pos.2 (Real.exp_pos _)⟩) aux_eq_lem_10881.1.2.1 u 𝔡⁻¹ x _ hu
      (by rw [size, ← h_step_11634, ← NNReal.coe_mul, inv_mul_cancel₀ ne, NNReal.coe_one]), ← mul_smul, mul_comm ξ,
      inv_mul_cancel_left₀ ne]
  lift (aux_sym_360.inf u).depth R to ℝ≥0 using (hu.2.2 u rfl).le with 𝔡 h_step_11634
  lift (aux_sym_360.inf u').depth R to ℝ≥0 using (hu'.2.2 u' rfl).le with h_step_52722 h_step_30205
  rw [h_step_11634, h_step_30205]
  refine (aux_sym_5421 ξ 𝔡 hu h_step_11634).trans (Eq.trans ?_ (aux_sym_5421 aux_sym_444 h_step_52722 hu' h_step_30205).symm)
  rw [show ξ * 𝔡 = aux_sym_444 * h_step_52722 by exact_mod_cast e]

end AuxStruct10
end aux_sym_4249.AuxNs1028
