module
public import Proofs.Measure.MeasureFilterNnreal4
public import Proofs.Topology.PrimeEventuallyFilter10
public import Proofs.Measure.MeasureTendstoEventually22
import Proofs.Topology.TendstoEventuallyNhds20
import Proofs.Topology.PrimeCoprimeTendstoIff

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028
namespace AuxNs2304
variable {R : AuxNs6363} (S : AuxStruct10 R) {f : ℕ → ℝ}

theorem eventually_filter_le_lem_5 {n : ℕ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ n) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i ^ (n + 1) := by
  obtain ⟨C, hC⟩ := h.bound
  filter_upwards [hC, (R.aux_sym_5952.mono_left R.hU).eventually_ge_atTop (max C 1)] with i hi aux_sym_5952
  have h0 : 0 ≤ R.J i := le_trans zero_le_one ((le_max_right _ _).trans aux_sym_5952)
  rw [Real.norm_of_nonneg (pow_nonneg h0 n)] at hi
  calc f i ≤ ‖f i‖ := Real.le_norm_self _
    _ ≤ C * R.J i ^ n := hi
    _ ≤ R.J i * R.J i ^ n := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans aux_sym_5952) (pow_nonneg h0 n)
    _ = R.J i ^ (n + 1) := by ring

theorem aux_le_lem_46 (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have aux_sym_7269 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp
    (R.aux_sym_5952.mono_left R.hU)).eventually_ge_atTop C
  filter_upwards [hC, AuxNs2793.aux_le_lem_4201 R, aux_sym_7269] with i hi aux_sym_5952 hC'
  have hp : 0 ≤ R.J i ^ (1 / 10 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hp] at hi
  calc f i ≤ ‖f i‖ := Real.le_norm_self _
    _ ≤ C * R.J i ^ (1 / 10 : ℝ) := hi
    _ ≤ R.J i ^ (9 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right hC' hp
    _ = R.J i := by
      rw [← Real.rpow_add (by linarith)]
      norm_num

theorem eventually_filter_le_lem_55 : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i := by
  filter_upwards [R.hU S.aux_sym_1290, AuxNs2793.aux_le_lem_4201 R] with i hi aux_sym_5952
  calc (S.lam i : ℝ) ^ 2 ≤ (R.J i ^ (1 / 20 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2
    _ = R.J i ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    _ ≤ R.J i :=
      (Real.rpow_le_rpow_of_exponent_le aux_sym_5952 (by norm_num : (1 / 10 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)

variable {S} in
theorem filter_lem_3 {y} (h : S.aux_sym_7570 y) : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 2 := by
  refine h.height.trans (.of_bound' ?_)
  filter_upwards [eventually_filter_le_lem_55 S, AuxNs2793.aux_le_lem_4201 R] with i hi aux_sym_5952
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by linarith)), Real.norm_of_nonneg (sq_nonneg _), sq (R.J i)]
  exact mul_le_mul_of_nonneg_right hi (by linarith)

theorem tendsto_nhds_lem_193 (c : ℝ) :
    Tendsto (fun i => c / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (AuxNs2793.aux_sym_9372 S))

variable {S} {P : ℕ → ℕ} {ℓ : ℕ → Nat.Primes} {x z : S.X} {y y' : ℕ → S.A.M.F}

theorem tendsto_nhds_of_filter_lem_9 (hP : (aux_sym_360.fin P).AuxNs149 R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.aux_sym_96 y x.1) {n}
    (hn : S.AuxNs5439 P n) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) (n i (ℓ i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 ((S.aux_sym_195 (.fin P)).aux_sym_5047 x (S.aux_sym_283 P n))) := by
  refine ((S.aux_lem_26901 hP).tendsto_fld x y n hy hn).congr' ?_
  filter_upwards [hℓ] with i hi
  have aux_sym_5417 : Real.log ((ℓ i : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (ℓ i).2.one_lt)).ne'
  simp only [hi, AuxStruct10.aux_eq_lem_5266, Finset.sum_singleton]
  exact mul_div_mul_left _ _ aux_sym_5417

theorem tendsto_nhds_of_eventually_lem_13 (hP : (aux_sym_360.fin P).AuxNs149 R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.aux_sym_96 y x.1)
    (hy' : S.aux_sym_96 y' z.1) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) ((S.A.pl (ℓ i)).aux_sym_344 (y' i)) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 ((S.aux_sym_195 (.fin P)).aux_sym_5047 x ((S.aux_sym_195 (.fin P)).ν z))) := by
  obtain ⟨hn, hν⟩ := (S.aux_lem_26901 hP).fld_893 z y' hy'
  rw [hν]
  refine (tendsto_nhds_of_filter_lem_9 hP hℓ hy hn).congr' ?_
  filter_upwards [hℓ] with i hi
  simp only [hi, Nat.Prime.factorization_self (ℓ i).2, Nat.cast_one, one_smul]

private theorem aux_lem_15416 {y y' : ℕ → S.A.M.F} (h : S.aux_sym_7570 y) (h' : S.aux_sym_7570 y') : ∃ ρ : ℕ → ℕ,
    ∀ᶠ i in (R.U : Filter ℕ), S.A.AuxNs1526 (y i) ∧ S.A.AuxNs1526 (y' i) ∧ aux_sym_10033.AuxNs2652 (y i) (ρ i) ∧ aux_sym_10033.AuxNs2652 (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3 := by
  obtain ⟨ρ, aux_sym_5829, hρ⟩ := h.range
  obtain ⟨ρ', aux_sym_10838, h_step_39170⟩ := h'.range
  refine ⟨fun i => ρ i + ρ' i + 1, ?_⟩
  filter_upwards [aux_le_lem_46 ((hρ.add h_step_39170).add (AuxNs2793.filter_lem_28 R 1)),
    eventually_filter_le_lem_5 (filter_lem_3 h), eventually_filter_le_lem_5 (filter_lem_3 h')] with i hi hD hD'
  exact ⟨h.fin i, h'.fin i, (aux_sym_5829 i).mono (by omega), (aux_sym_10838 i).mono (by omega), by omega,
    by exact_mod_cast hi, hD, hD'⟩

theorem aux_lem_6965 (x z : S.X) : R.AuxNs4317 fun P => S.aux_decl_135.auxDef_10938 (.fin P) x z := by
  have hy := S.aux_lem_28598 x
  have hy' := S.aux_lem_28598 z
  have aux_sym_903 := (AuxStruct10.aux_sym_96.box hy hy').1
  obtain ⟨ρ, hρ⟩ := aux_lem_15416 hy.1 hy'.1
  refine ((AuxNs6363.eventually_filter_eq_lem_15 (AuxStruct10.eventually_dist_le_of_filter_lem hρ)).aux_decl_400 AuxNs6363.aux_lem_22127).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ => ?_
  intro p
  obtain ⟨n, hn, rfl⟩ := (S.aux_lem_26901 hP).surj p
  have aux_sym_3679 := hℓ.mono fun i hi => hi.1
  have lim := ((tendsto_nhds_of_filter_lem_9 hP aux_sym_3679 hy hn).add (tendsto_nhds_of_filter_lem_9 hP aux_sym_3679 hy' hn)).sub (tendsto_nhds_lem_193 S 1)
  rw [sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim (tendsto_nhds_of_filter_lem_9 (x := x ⊞ z) hP aux_sym_3679 aux_sym_903 hn) ?_
  filter_upwards [hℓ, hρ, AuxNs2793.aux_le_lem_4201 R] with i hi hr aux_sym_5952
  obtain ⟨-, hc, -⟩ := hi
  obtain ⟨aux_sym_10730, h_step_11047, ly, h_step_46300, -⟩ := hr
  have key := S.d.aux_le_lem_4988 one_pos aux_sym_10730 h_step_11047 (aux_iff_lem_984.2 ly) (aux_iff_lem_984.2 h_step_46300) (ℓ i)
    (n i (ℓ i)) (hn.1 i (ℓ i))
  have one := hc.trans (div_le_one_of_le₀ (one_le_pow₀ aux_sym_5952) (sq_nonneg _))
  rw [← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

theorem aux_lem_992 {σ : Type} [Fintype σ] {Z : σ → auxDef_6683} (aux_sym_5944 : AuxStruct239.AuxStruct302 R Z) :
    R.AuxNs4317 fun P => S.aux_decl_135.AuxNs259 (.fin P) (Set.range (S.K Z)) := by
  obtain ⟨T, h_step_13241, h_step_23456⟩ := TopologicalSpace.exists_countable_dense (σ × Fin R.n → ℝ≥0)
  have aux_sym_1882 : R.AuxNs4317 fun P => ∀ q ∈ T ×ˢ T, S.aux_decl_135.auxDef_10938 (.fin P) (S.K Z q.1) (S.K Z q.2) :=
    AuxNs6363.AuxNs4317.aux_decl_65 (h_step_13241.prod h_step_13241) fun q _ => aux_lem_6965 (S.K Z q.1) (S.K Z q.2)
  refine (aux_sym_1882.aux_decl_400 AuxNs6363.aux_lem_22127).mono fun P ⟨h, hP⟩ => ?_
  exact AuxStruct239.aux_lem_2496 S.aux_decl_135 hP aux_sym_5944
    (AuxStruct239.of_nnreal_lem_158 S.aux_decl_135 hP aux_sym_5944 h_step_23456 fun a ha b hb => h (a, b) ⟨ha, hb⟩)

end AuxNs2304
end aux_sym_4249.AuxNs1028
