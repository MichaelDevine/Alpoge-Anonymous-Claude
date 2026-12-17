module

public import Proofs.Measure.MeasurableMeasureZmod6

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] (D : AuxNs413 W)
namespace AuxNs413
variable {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, aux_sym_5666 p (γ α))
  {E : σ → aux_sym_1797 → ZMod p} (hE : AuxNs2909 fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : aux_sym_6440.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.aux_sym_2265 (γ α) (E α)))
include rep

omit [W.IsDense] [IsFiniteMeasure ν] hγ hE in
private theorem sum_ne_lem_2 (j : σ) :
    Φ.Rep (fun ω => ∑ i, X i ω - X j ω) (D.aux_sym_2836 (fun i : {i // i ≠ j} => γ i) fun i => E i) := by
  have e : ∀ ω, ∑ i, X i ω - X j ω = ∑ i : {i // i ≠ j}, X i ω := fun ω => by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j, add_sub_cancel_left]
  simpa only [e, aux_sym_2836] using sum_mem_of_measurable_measure_lem (Φ := Φ) Finset.univ fun i : {i // i ≠ j} => rep i

private theorem sum_lem_92 (j : σ) : AuxNs6731 ν fun ω => ∑ i, X i ω - X j ω :=
  have aux_sym_7527 := fun α => D.aux_lem_13031 (hγ α) (hE.aux_sym_62 α) (rep α)
  (AuxNs6731.aux_sym_39 _ fun α _ => aux_sym_7527 α).aux_sym_60 (aux_sym_7527 j)

private theorem aux_sym_2999 (j : σ) (n : ℕ) : ∫ ω, X j ω * (∑ i, X i ω - X j ω) ^ n ∂ν = 0 := by
  have aux_sym_4795 := hE.aux_sym_89 (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.of_nnreal_lem_146 (fun i : {i // i ≠ j} => hγ i) aux_sym_4795
  have aux_sym_8686 := D.aux_eq_zero_lem_2042 (hγ j) hE (fun i : {i // i ≠ j} => i.2) fix
  exact D.integral_eq_zero_of_measurable_integrable_lem (hγ j) (hE.aux_sym_62 j) aux_sym_4795.1 fix fix aux_sym_8686 aux_sym_8686 (rep j) (D.sum_ne_lem_2 rep j)
    (D.sum_ne_lem_2 rep j) (F := fun q => q.1 ^ n) (by fun_prop)
    ((D.aux_lem_13031 (hγ j) (hE.aux_sym_62 j) (rep j)).mul ((D.sum_lem_92 hγ hE rep j).pow n)).integrable_lem

private theorem sum_lem_7 (hp : 3 ≤ p) (j : σ) (n : ℕ) : ∫ ω, X j ω ^ 2 * (∑ i, X i ω - X j ω) ^ n ∂ν =
    aux_sym_2804 (D.aux_sym_2265 (γ j) (E j)) ^ 2 * ∫ ω, (∑ i, X i ω - X j ω) ^ n ∂ν := by
  have others := (D.sum_lem_92 hγ hE rep j).pow n
  exact aux_sym_6440.Flat.integral_eq_of_measurable_integrable_lem_2 (rep j) (D.sum_ne_lem_2 rep j) (fun a => D.aux_eq_lem_12283 (fun i : {i // i ≠ j} => hγ i)
    (hE.aux_sym_89 (Equiv.optionSubtypeNe j).injective) a hp (hγ j)) (F := fun t => t ^ n) (by fun_prop)
    (((D.aux_lem_13031 (hγ j) (hE.aux_sym_62 j) (rep j)).pow 2).mul others).integrable_lem others.integrable_lem

private theorem integral_sum_le_lem (hp : 3 ≤ p) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν ≤ (2 * m + 1) * ((1 + δ) ^ (2 * m) *
      ((∑ j, aux_sym_2804 (D.aux_sym_2265 (γ j) (E j)) ^ 2) * ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂ν) +
        (1 + δ⁻¹) ^ (2 * m) * ∑ j, ∫ t, t ^ (2 * m + 2) ∂(D.aux_sym_2265 (γ j) (E j)).aux_decl_3) := by
  simp only [fun j => aux_sym_6440.Flat.integral_eq_lem_42 (rep j) (F := fun t => t ^ (2 * m + 2)) (by fun_prop)]
  exact integral_sum_le_lem_5 (fun α => D.aux_lem_13031 (hγ α) (hE.aux_sym_62 α) (rep α)) (fun _ => sq_nonneg _) hδ m
    (D.aux_sym_2999 hγ hE rep) fun j => D.sum_lem_7 hγ hE rep hp j _
end Flat

theorem integrable_lem_81 (n : ℕ) : Integrable (fun t : ℝ => t ^ n) (D.aux_sym_2836 γ E).aux_decl_3 := by
  obtain ⟨ν, _, Φ, rep⟩ := D.aux_lem_3230 hE id γ hγ
  exact (aux_sym_6440.Flat.integrable_lem_68 (sum_mem_of_measurable_measure_lem _ rep) (by fun_prop)).2
    ((AuxNs6731.aux_sym_39 _ fun α _ => D.aux_lem_13031 (hγ α) (hE.aux_sym_62 α) (rep α)).pow n).integrable_lem

theorem sum_le_lem_436 : ∑ α, aux_sym_2804 (D.aux_sym_2265 (γ α) (E α)) ^ 2 ≤ aux_sym_2804 (D.aux_sym_2836 γ E) ^ 2 := by
  rw [← aux_sym_2604 (D.aux_sym_2836 γ E)]
  refine (Finset.sum_le_sum fun α _ => ?_).trans (sum_lem_175 _ _ _)
  rw [aux_sym_876, ← aux_sym_2604]
  refine le_trans ?_ (sum_lem_175 _ _ _)
  exact Finset.single_le_sum (f := fun β => aux_sym_6129 (D.aux_sym_2265 (γ α) (E α)) (D.aux_sym_2265 (γ β) (E β))) (fun β _ =>
    aux_le_lem_4315 (D.aux_sym_2841 (hγ α)) (D.le (hγ α) (hγ α) fun _ _ => le_rfl) (hE.aux_sym_62 α) ((D.aux_sym_9578 (hγ β) hE β).aux_lem_32935 hE.1))
    (Finset.mem_univ α)

omit [W.IsDense] [Fintype σ] [DecidableEq σ] hE in
private theorem eq_of_zmod_lem_124 (α : σ) {e e' : aux_sym_1797 → ZMod p} (he : AuxNs2909 e) (aux_sym_7719 : AuxNs2909 e') :
    (D.aux_sym_2265 (γ α) e).aux_decl_3 = (D.aux_sym_2265 (γ α) e').aux_decl_3 := by
  obtain ⟨g, rfl⟩ := conj' he.1 aux_sym_7719.1 fun c => (he.2 c).trans (aux_sym_7719.2 c).symm
  rw [← D.eqv _ (hγ α) g e he, (aux_eq_lem_2011 g _).1]

theorem integral_sum_le_lem_4 (hp : 3 ≤ p) (m N : ℕ) {t : ℝ} (ht : t = ((p : ℝ) ^ N)⁻¹) :
    ∫ s, s ^ (2 * m + 2) ∂(D.aux_sym_2836 γ E).aux_decl_3 ≤ (2 * m + 1) * ((1 + t) ^ (2 * m) *
      ((∑ α, aux_sym_2804 (D.aux_sym_2265 (γ α) (E α)) ^ 2) * ∫ s, s ^ (2 * m) ∂(D.aux_sym_2836 γ E).aux_decl_3) +
        (t ^ 2 + t) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.aux_sym_2265 (γ α) (E α)).aux_decl_3) := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  have tpos : 0 < t := by rw [ht]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (2 * (2 * N)) := ⟨_, rfl⟩
  have aux_sym_2003 : (t ^ 2) ^ 2 * q = 1 := by
    rw [ht, hq, ← pow_mul, inv_pow, ← pow_mul, Nat.cast_pow, show N * (2 * 2) = 2 * (2 * N) by ring]
    exact inv_mul_cancel₀ (by positivity)
  have root : (((NNReal.sqrt q)⁻¹ : ℝ≥0) : ℝ) = t ^ 2 := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, eq_inv_of_mul_eq_one_right aux_sym_2003, Real.sqrt_inv,
      Real.sqrt_sq (sq_nonneg t), inv_inv]
  obtain ⟨E', h_step_42058⟩ := zmod_exists_of_prime_lem_2 p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.aux_decl_196 (fun _ => q) (fun _ => hq ▸ pow_pos pos _) hE h_step_42058
  obtain ⟨ν, _, Φ, rep⟩ := D.aux_lem_3230 h_step_42058 id (fun j => γ j.1) fun j => hγ j.1
  have left : aux_sym_3844.aux_decl_926 φ hφ (aux_sym_4518 Finset.univ fun α => x (α, ⟨γ α, hγ α⟩)) = D.aux_sym_2836 γ E := by
    rw [eq_of_finset_lem_145]
    exact congrArg _ (funext fun α => (hx α ⟨γ α, hγ α⟩).1)
  have right : Φ.Rep (fun ω => ∑ α, t ^ 2 * ∑ l, ω ⟨α, l⟩)
      (aux_sym_3844.aux_decl_926 ψ hψ (aux_sym_4518 Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))) := by
    rw [eq_of_finset_lem_145]
    refine sum_mem_of_measurable_measure_lem _ fun α => ?_
    simp only [(hx α ⟨γ α, hγ α⟩).2, D.aux_eq_lem_16186 (hγ α) (h_step_42058.aux_sym_62 _) hq, ← root]
    exact Φ.smul _ (sum_mem_of_measurable_measure_lem _ fun l => rep ⟨α, l⟩)
  have moment : ∀ n : ℕ, ∫ s, s ^ n ∂(D.aux_sym_2836 γ E).aux_decl_3 = (t ^ 2) ^ n * ∫ ω, (∑ j, ω j) ^ n ∂ν := fun n => by
    rw [← left, aux_eq_lem_3425, ← aux_eq_lem_3425 ψ hψ, aux_sym_6440.Flat.integral_eq_lem_42 right (by fun_prop), ← integral_const_mul]
    simp only [← Finset.mul_sum, mul_pow, Fintype.sum_sigma]
  have aux_sym_8186 : ∀ j : Σ _ : σ, Fin q, (D.aux_sym_2265 (γ j.1) (E' j)).aux_decl_3 = (D.aux_sym_2265 (γ j.1) (E j.1)).aux_decl_3 := fun j =>
    D.eq_of_zmod_lem_124 hγ j.1 (h_step_42058.aux_sym_62 j) (hE.aux_sym_62 j.1)
  have main := D.integral_sum_le_lem (fun j => hγ j.1) h_step_42058 rep hp tpos m
  simp only [aux_sym_6440.integral_eq_lem_94, aux_sym_8186, Fintype.sum_sigma (fun j : Σ _ : σ, Fin q => ∫ s, _ ∂(D.aux_sym_2265 (γ j.1) (E j.1)).aux_decl_3),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at main
  rw [moment, moment]
  refine (mul_le_mul_of_nonneg_left main (by positivity)).trans_eq ?_
  have split : t ^ 2 + t = t ^ 2 * (1 + t⁻¹) := by field_simp
  simp only [aux_sym_6440.integral_eq_lem_94, split, mul_pow (t ^ 2), pow_add (t ^ 2)]
  linear_combination (2 * m + 1) * (t ^ 2) ^ (2 * m) * ((1 + t) ^ (2 * m) *
    ((∑ α, ∫ s, s ^ 2 ∂(D.aux_sym_2265 (γ α) (E α)).aux_decl_3) * ∫ ω, (∑ j, ω j) ^ (2 * m) ∂ν) +
      (1 + t⁻¹) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.aux_sym_2265 (γ α) (E α)).aux_decl_3) * aux_sym_2003

theorem aux_le_lem_7071 (hp : 3 ≤ p) {m : ℕ} (hm : m ≠ 0) : ∫ s, s ^ (2 * m + 2) ∂(D.aux_sym_2836 γ E).aux_decl_3 ≤
    (2 * m + 1) * (aux_sym_2804 (D.aux_sym_2836 γ E) ^ 2 * ∫ s, s ^ (2 * m) ∂(D.aux_sym_2836 γ E).aux_decl_3) := by
  set c := ∑ α, aux_sym_2804 (D.aux_sym_2265 (γ α) (E α)) ^ 2
  set M := ∫ s, s ^ (2 * m) ∂(D.aux_sym_2836 γ E).aux_decl_3
  set R := ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.aux_sym_2265 (γ α) (E α)).aux_decl_3
  have small : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (by omega))).inv_tendsto_atTop
  have cont : Continuous fun t : ℝ => (2 * m + 1) * ((1 + t) ^ (2 * m) * (c * M) + (t ^ 2 + t) ^ (2 * m) * R) := by
    fun_prop
  have le := ge_of_tendsto' ((cont.tendsto 0).comp small) fun N => D.integral_sum_le_lem_4 hγ hE hp m N rfl
  have hM : 0 ≤ M := integral_nonneg fun s => (even_two_mul m).pow_nonneg s
  simp only [add_zero, one_pow, one_mul, zero_pow two_ne_zero, zero_pow (mul_ne_zero two_ne_zero hm), zero_mul] at le
  exact le.trans (by gcongr; exact D.sum_le_lem_436 hγ hE)

theorem aux_lem_9637 (hp : 3 ≤ p) : AuxNs3858 (D.aux_sym_2836 γ E) := fun k => by
  refine ⟨D.integrable_lem_81 hγ hE _, ?_⟩
  induction k with
  | zero => simpa using ((aux_sym_6440.aux_eq_lem_8542 (D.aux_sym_2836 γ E)).trans W.mass).le
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp [aux_sym_6440.integral_eq_lem_94]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    refine (D.aux_le_lem_7071 hγ hE hp hm).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) (by positivity)).trans_eq ?_)
    rw [show 2 * (n + 1 + 1) - 1 = 2 * n + 1 + 2 by omega, show 2 * n.succ - 1 = 2 * n + 1 by omega,
      Nat.doubleFactorial_add_two]
    push_cast
    ring
end AuxNs413

end aux_sym_4249.aux_sym_1256
