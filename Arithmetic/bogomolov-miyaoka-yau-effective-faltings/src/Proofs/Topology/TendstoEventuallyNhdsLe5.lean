module

public import Proofs.Measure.MeasureFilterNnreal4
public import Proofs.Topology.PrimeEventuallyFilter
public import Proofs.Measure.MeasureTendstoEventually3
import Proofs.Topology.TendstoEventuallyNhds2
import Proofs.Topology.PrimeTendstoEventuallyIff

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
  filter_upwards [hC, AuxNs6363.tendsto_filter_lem_9.eventually_ge_atTop C, AuxNs2793.aux_le_lem_4201 R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ n)] at hi
  rw [pow_succ']
  exact (le_abs_self _).trans (hi.trans (by gcongr))

theorem aux_le_lem_46 (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have aux_sym_7269 := ((tendsto_rpow_atTop (y := 9 / 10) (by norm_num)).comp (AuxNs6363.tendsto_filter_lem_9 (R := R))).eventually_ge_atTop C
  filter_upwards [hC, aux_sym_7269, AuxNs2793.aux_le_lem_4201 R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ (1 / 10 : ℝ))] at hi
  refine (le_abs_self _).trans (hi.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq ?_))
  rw [Function.comp, ← Real.rpow_add (by linarith)]
  norm_num

theorem eventually_filter_le_lem_55 : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i := by
  filter_upwards [R.hU S.aux_sym_1290, AuxNs2793.aux_le_lem_4201 R] with i hi aux_sym_5952
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  exact (Real.rpow_le_rpow_of_exponent_le aux_sym_5952 (by norm_num)).trans_eq (Real.rpow_one _)

variable {S} in
theorem filter_lem_3 {y} (h : S.aux_sym_7570 y) : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 2 := by
  refine h.height.trans (.of_bound' ?_)
  filter_upwards [eventually_filter_le_lem_55 S, AuxNs2793.aux_le_lem_4201 R] with i hi aux_sym_5952
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), sq (R.J i)]
  gcongr

theorem tendsto_nhds_lem_193 (c : ℝ) : Tendsto (fun i => c / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (AuxNs2793.aux_sym_9372 S))

variable {S} {P : ℕ → ℕ} {ℓ : ℕ → Nat.Primes} {x z : S.X} {y y' : ℕ → S.A.M.F}

theorem tendsto_nhds_of_filter_lem_9 (hP : (aux_sym_360.fin P).AuxNs149 R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.aux_sym_96 y x.1) {n}
    (hn : S.AuxNs5439 P n) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) (n i (ℓ i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 ((S.aux_sym_195 (.fin P)).aux_sym_5047 x (S.aux_sym_283 P n))) := by
  refine ((S.aux_lem_26901 hP).tendsto_fld x y n hy hn).congr' (hℓ.mono fun i hi => ?_)
  have log : Real.log (ℓ i) ≠ 0 := (Real.log_pos (by exact_mod_cast (ℓ i).2.one_lt)).ne'
  simp only [hi, AuxStruct10.aux_eq_lem_5266, Finset.sum_singleton, mul_div_mul_left _ _ log]

theorem tendsto_nhds_of_eventually_lem_13 (hP : (aux_sym_360.fin P).AuxNs149 R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.aux_sym_96 y x.1)
    (hy' : S.aux_sym_96 y' z.1) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) ((S.A.pl (ℓ i)).aux_sym_344 (y' i)) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 ((S.aux_sym_195 (.fin P)).aux_sym_5047 x ((S.aux_sym_195 (.fin P)).ν z))) := by
  obtain ⟨aux_sym_2926, e⟩ := (S.aux_lem_26901 hP).fld_893 z y' hy'
  rw [e]
  refine (tendsto_nhds_of_filter_lem_9 hP hℓ hy aux_sym_2926).congr' (hℓ.mono fun i hi => ?_)
  simp only [hi, (ℓ i).2.factorization_self, Nat.cast_one, one_smul]

theorem aux_lem_6965 (x z : S.X) : R.AuxNs4317 fun P => S.aux_decl_135.auxDef_10938 (.fin P) x z := by
  have hy := S.aux_lem_28598 x
  have hy' := S.aux_lem_28598 z
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨ρ', aux_sym_3811, h_step_39170⟩ := hy'.1.range
  have both : ∀ i, aux_sym_10033.AuxNs2652 (S.rep x i) (ρ i + ρ' i + 1) ∧ aux_sym_10033.AuxNs2652 (S.rep z i) (ρ i + ρ' i + 1) :=
    fun i => ⟨(int i).mono (by omega), (aux_sym_3811 i).mono (by omega)⟩
  have small := AuxStruct10.eventually_dist_le_of_filter_lem (S := S) (y := S.rep x) (y' := S.rep z) (ρ := fun i => ρ i + ρ' i + 1) (by
    filter_upwards [aux_le_lem_46 ((hρ.add h_step_39170).add (AuxNs2793.filter_lem_28 R 1)), eventually_filter_le_lem_5 (filter_lem_3 hy.1),
      eventually_filter_le_lem_5 (filter_lem_3 hy'.1)] with i h₁ h₂ h₃
    exact ⟨hy.1.fin i, hy'.1.fin i, (both i).1, (both i).2, by omega, by exact_mod_cast h₁, h₂, h₃⟩)
  refine ((AuxNs6363.eventually_filter_eq_lem_15 small).aux_decl_400 AuxNs6363.aux_lem_22127).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ p => ?_
  obtain ⟨n, hn, rfl⟩ := (S.aux_lem_26901 hP).surj p
  have eq := hℓ.mono fun _ => And.left
  have left := ((tendsto_nhds_of_filter_lem_9 hP eq hy hn).add (tendsto_nhds_of_filter_lem_9 hP eq hy' hn)).sub (tendsto_nhds_lem_193 S 1)
  rw [sub_zero] at left
  refine le_of_tendsto_of_tendsto left (tendsto_nhds_of_filter_lem_9 (x := x ⊞ z) hP eq (hy.box hy').1 hn) ?_
  filter_upwards [hℓ, AuxNs2793.aux_le_lem_4201 R] with i hi aux_sym_5952
  have col := S.d.aux_le_lem_4988 one_pos (hy.1.fin i) (hy'.1.fin i) (aux_iff_lem_984.2 (both i).1)
    (aux_iff_lem_984.2 (both i).2) (ℓ i) (n i (ℓ i)) (hn.1 i _)
  have one : 1 / R.J i ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ aux_sym_5952) (by positivity)
  rw [← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [hi.2.1]) (by positivity)

theorem aux_lem_992 {σ : Type} [Fintype σ] {Z : σ → auxDef_6683} (aux_sym_5944 : AuxStruct239.AuxStruct302 R Z) :
    R.AuxNs4317 fun P => S.aux_decl_135.AuxNs259 (.fin P) (Set.range (S.K Z)) := by
  obtain ⟨T, count, dense⟩ := TopologicalSpace.exists_countable_dense (σ × Fin R.n → ℝ≥0)
  have aux_sym_10824 := AuxNs6363.AuxNs4317.aux_decl_65 count fun a _ => AuxNs6363.AuxNs4317.aux_decl_65 count fun b _ =>
    aux_lem_6965 (S.K Z a) (S.K Z b)
  exact (aux_sym_10824.aux_decl_400 AuxNs6363.aux_lem_22127).mono fun P ⟨h, hP⟩ =>
    S.aux_decl_135.aux_lem_2496 hP aux_sym_5944 (S.aux_decl_135.of_nnreal_lem_158 hP aux_sym_5944 dense h)

end AuxNs2304
end aux_sym_4249.AuxNs1028
