module

public import Proofs.Measure.MeasurableMeasureIntegrableNe
public import Proofs.Measure.MeasurableMeasureIntegrableDefs2
import all Proofs.Measure.MeasurableMeasureIntegrableNe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_1256 aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] (D : AuxNs413 W)
  {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, aux_sym_5666 p (γ α))
  {E : σ → aux_sym_1797 → ZMod p} (hE : AuxNs2909 fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : aux_sym_6440.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.aux_sym_2265 (γ α) (E α)))
include rep

private theorem integral_sum_eq_zero_lem (j : σ) {F : ℝ → ℝ} (hF : AuxNs4784 F) : ∫ ω, X j ω * F (∑ i, X i ω - X j ω) ∂ν = 0 := by
  have aux_sym_4795 := hE.aux_sym_89 (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.of_nnreal_lem_146 (fun i : {i // i ≠ j} => hγ i) aux_sym_4795
  have aux_sym_8686 := D.aux_eq_zero_lem_2042 (hγ j) hE (fun i : {i // i ≠ j} => i.2) fix
  exact D.integral_eq_zero_of_measurable_integrable_lem (hγ j) (hE.aux_sym_62 j) aux_sym_4795.1 fix fix aux_sym_8686 aux_sym_8686 (rep j) (D.sum_ne_lem_2 rep j)
    (D.sum_ne_lem_2 rep j) (hF.aux_sym_8596.comp measurable_fst)
    (hF.aux_sym_75 (D.aux_lem_13031 (hγ j) (hE.aux_sym_62 j) (rep j)).integrable_lem (D.sum_lem_92 hγ hE rep j).aux_sym_8596)

private theorem integral_sum_lem (hp : 3 ≤ p) (j : σ) {F : ℝ → ℝ} (hF : AuxNs4784 F) :
    ∫ ω, X j ω ^ 2 * F (∑ i, X i ω - X j ω) ∂ν =
      aux_sym_2804 (D.aux_sym_2265 (γ j) (E j)) ^ 2 * ∫ ω, F (∑ i, X i ω - X j ω) ∂ν := by
  have others := (D.sum_lem_92 hγ hE rep j).aux_sym_8596
  exact aux_sym_6440.Flat.integral_eq_of_measurable_integrable_lem_2 (rep j) (D.sum_ne_lem_2 rep j) (fun a => D.aux_eq_lem_12283 (fun i : {i // i ≠ j} => hγ i)
    (hE.aux_sym_89 (Equiv.optionSubtypeNe j).injective) a hp (hγ j)) hF.aux_sym_8596
    (hF.aux_sym_75 ((D.aux_lem_13031 (hγ j) (hE.aux_sym_62 j) (rep j)).pow 2).integrable_lem others) (hF.integrable_lem others)

private theorem integral_sum_le_lem_3 (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : AuxNs6854 f f' L) :
    |∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν - (∑ j, aux_sym_2804 (D.aux_sym_2265 (γ j) (E j)) ^ 2) * ∫ ω, f' (∑ i, X i ω) ∂ν| ≤
      L * ∑ j, (∫ t, |t| ^ 3 ∂(D.aux_sym_2265 (γ j) (E j)).aux_decl_3 +
        aux_sym_2804 (D.aux_sym_2265 (γ j) (E j)) ^ 2 * ∫ t, |t| ∂(D.aux_sym_2265 (γ j) (E j)).aux_decl_3) := by
  simp only [fun j => aux_sym_6440.Flat.integral_eq_lem_42 (rep j) (F := fun t => |t| ^ 3) (by fun_prop),
    fun j => aux_sym_6440.Flat.integral_eq_lem_42 (rep j) (F := fun t => |t|) (by fun_prop)]
  exact h.aux_lem_504 (fun α => D.aux_lem_13031 (hγ α) (hE.aux_sym_62 α) (rep α)) (fun _ => sq_nonneg _)
    (fun j => integral_sum_eq_zero_lem D hγ hE rep j h.bdd) fun j => integral_sum_lem D hγ hE rep hp j h.fld_1961
end Flat

private theorem aux_lem_8330 {N q : ℕ} (hq : q = p ^ (2 * N)) : ∃ (E' : (Σ _ : σ, Fin q) → aux_sym_1797 → ZMod p)
    (_ : AuxNs2909 fun ω j => E' j ω) (ν : Measure ((Σ _ : σ, Fin q) → ℝ)) (_ : IsFiniteMeasure ν)
    (Φ : aux_sym_6440.Flat (W.M.Sub Unit) ν), (∀ j, Φ.Rep (fun ω => ω j) (D.aux_sym_2265 (γ j.1) (E' j))) ∧
      ∀ F : ℝ → ℝ, Measurable F → ∫ s, F s ∂(D.aux_sym_2836 γ E).aux_decl_3 = ∫ ω, F (((p : ℝ) ^ N)⁻¹ * ∑ j, ω j) ∂ν := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  have root : (((NNReal.sqrt q)⁻¹ : ℝ≥0) : ℝ) = ((p : ℝ) ^ N)⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (by positivity)]
  obtain ⟨E', h_step_42058⟩ := zmod_exists_of_prime_lem_2 p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.aux_decl_196 (fun _ => q) (fun _ => hq ▸ pow_pos pos _) hE h_step_42058
  obtain ⟨ν, fin, Φ, rep⟩ := D.aux_lem_3230 h_step_42058 id (fun j => γ j.1) fun j => hγ j.1
  have left : aux_sym_3844.aux_decl_926 φ hφ (aux_sym_4518 Finset.univ fun α => x (α, ⟨γ α, hγ α⟩)) = D.aux_sym_2836 γ E := by
    rw [eq_of_finset_lem_145]
    exact congrArg _ (funext fun α => (hx α ⟨γ α, hγ α⟩).1)
  have right : Φ.Rep (fun ω => ∑ α, ((p : ℝ) ^ N)⁻¹ * ∑ l, ω ⟨α, l⟩)
      (aux_sym_3844.aux_decl_926 ψ hψ (aux_sym_4518 Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))) := by
    rw [eq_of_finset_lem_145]
    refine sum_mem_of_measurable_measure_lem _ fun α => ?_
    simp only [(hx α ⟨γ α, hγ α⟩).2, D.aux_eq_lem_16186 (hγ α) (h_step_42058.aux_sym_62 _) hq, ← root]
    exact Φ.smul _ (sum_mem_of_measurable_measure_lem _ fun l => rep ⟨α, l⟩)
  refine ⟨E', h_step_42058, ν, fin, Φ, rep, fun F hF => ?_⟩
  rw [← left, aux_eq_lem_3425, ← aux_eq_lem_3425 ψ hψ, aux_sym_6440.Flat.integral_eq_lem_42 right hF]
  simp only [← Finset.mul_sum, Fintype.sum_sigma]

private theorem integral_sum_le_lem_2 (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : AuxNs6854 f f' L) (N : ℕ) :
    |∫ s, s * f s ∂(D.aux_sym_2836 γ E).aux_decl_3 - (∑ α, aux_sym_2804 (D.aux_sym_2265 (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.aux_sym_2836 γ E).aux_decl_3| ≤
      ((p : ℝ) ^ N)⁻¹ * (L * ∑ α, (∫ t, |t| ^ 3 ∂(D.aux_sym_2265 (γ α) (E α)).aux_decl_3 +
        aux_sym_2804 (D.aux_sym_2265 (γ α) (E α)) ^ 2 * ∫ t, |t| ∂(D.aux_sym_2265 (γ α) (E α)).aux_decl_3)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (2 * N) := ⟨_, rfl⟩
  obtain ⟨E', h_step_42058, ν, _, Φ, rep, law⟩ := aux_lem_8330 D hγ hE hq
  obtain ⟨u, hu⟩ : ∃ u, u = ((p : ℝ) ^ N)⁻¹ := ⟨_, rfl⟩
  have aux_sym_7870 : 0 < u := by rw [hu]; positivity
  have aux_sym_1952 : u ^ 2 * q = 1 := by
    rw [hu, hq, inv_pow, ← pow_mul, Nat.cast_pow, mul_comm N 2]
    exact inv_mul_cancel₀ (by positivity)
  have aux_sym_8186 : ∀ j : Σ _ : σ, Fin q, (D.aux_sym_2265 (γ j.1) (E' j)).aux_decl_3 = (D.aux_sym_2265 (γ j.1) (E j.1)).aux_decl_3 := fun j =>
    D.eq_of_zmod_lem_124 hγ j.1 (h_step_42058.aux_sym_62 j) (hE.aux_sym_62 j.1)
  have aux_sym_5050 : ∀ g : σ → ℝ, ∑ j : Σ _ : σ, Fin q, g j.1 = q * ∑ α, g α := fun g => by
    simp [Fintype.sum_sigma, Finset.mul_sum]
  have main := integral_sum_le_lem_3 D (fun j => hγ j.1) h_step_42058 rep hp (h.aux_sym_226 u)
  simp only [aux_sym_6440.integral_eq_lem_94, aux_sym_8186] at main
  rw [aux_sym_5050 fun α => ∫ a, a ^ 2 ∂(D.aux_sym_2265 (γ α) (E α)).aux_decl_3, aux_sym_5050 fun α => ∫ t, |t| ^ 3 ∂(D.aux_sym_2265 (γ α) (E α)).aux_decl_3 +
    (∫ a, a ^ 2 ∂(D.aux_sym_2265 (γ α) (E α)).aux_decl_3) * ∫ t, |t| ∂(D.aux_sym_2265 (γ α) (E α)).aux_decl_3, integral_const_mul] at main
  rw [law (fun s => s * f s) (measurable_id'.mul h.bdd.aux_sym_8596), law _ h.fld_1961.aux_sym_8596, ← hu]
  simp only [aux_sym_6440.integral_eq_lem_94, mul_assoc u, integral_const_mul]
  have aux_sym_9348 := mul_le_mul_of_nonneg_left main aux_sym_7870.le
  rw [← abs_of_pos aux_sym_7870, ← abs_mul, abs_of_pos aux_sym_7870] at aux_sym_9348
  convert aux_sym_9348 using 1
  · congr 1
    linear_combination ((∑ α, ∫ a, a ^ 2 ∂(D.aux_sym_2265 (γ α) (E α)).aux_decl_3) * ∫ ω, f' (u * ∑ j, ω j) ∂ν) * aux_sym_1952
  · linear_combination -(u * L * ∑ α, (∫ t, |t| ^ 3 ∂(D.aux_sym_2265 (γ α) (E α)).aux_decl_3 +
      (∫ a, a ^ 2 ∂(D.aux_sym_2265 (γ α) (E α)).aux_decl_3) * ∫ t, |t| ∂(D.aux_sym_2265 (γ α) (E α)).aux_decl_3)) * aux_sym_1952

theorem integral_sum_lem_3 (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : AuxNs6854 f f' L) :
    ∫ s, s * f s ∂(D.aux_sym_2836 γ E).aux_decl_3 = (∑ α, aux_sym_2804 (D.aux_sym_2265 (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.aux_sym_2836 γ E).aux_decl_3 := by
  have small : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (by omega))).inv_tendsto_atTop
  have le := ge_of_tendsto' (small.mul_const _) (integral_sum_le_lem_2 D hγ hE hp h)
  rwa [zero_mul, abs_nonpos_iff, sub_eq_zero] at le

end aux_sym_4249.AuxNs4096
