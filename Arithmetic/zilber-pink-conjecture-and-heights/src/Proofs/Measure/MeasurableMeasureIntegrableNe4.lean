module

public import Proofs.Measure.MeasurableMeasureZmod52

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (AuxNs3858 aux_eq_lem_2011)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] (D : AuxNs413 W)
namespace AuxNs413
variable {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, aux_sym_5666 p (γ α))
  {E : σ → aux_sym_1797 → ZMod p} (hE : AuxNs2909 fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : aux_sym_6440.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.aux_sym_2265 (γ α) (E α)))
include rep
omit [W.IsDense] [IsFiniteMeasure ν] hγ hE in
private theorem sum_ne_lem_2 (j : σ) :
    Φ.Rep (fun ω => ∑ i, X i ω - X j ω) (D.aux_sym_2836 (fun i : {i // i ≠ j} => γ i) fun i => E i) := by
  have e : (fun ω => ∑ i, X i ω - X j ω) = fun ω => ∑ i : {i // i ≠ j}, X i ω := funext fun ω => by
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ j)]
    exact Finset.sum_subtype _ (by simp) _
  rw [e]
  exact sum_mem_of_measurable_measure_lem _ fun i => rep i
private theorem sum_lem_92 (j : σ) : AuxNs6731 ν fun ω => ∑ i, X i ω - X j ω :=
  (AuxNs6731.aux_sym_39 _ fun i _ => D.aux_lem_13031 (hγ i) (hE.aux_sym_62 i) (rep i)).aux_sym_60
    (D.aux_lem_13031 (hγ j) (hE.aux_sym_62 j) (rep j))
private theorem aux_sym_2999 (j : σ) (n : ℕ) : ∫ ω, X j ω * (∑ i, X i ω - X j ω) ^ n ∂ν = 0 := by
  have hR := hE.aux_sym_89 (τ := {i // i ≠ j}) Subtype.val_injective
  have aux_sym_10730 := D.of_nnreal_lem_146 (fun i : {i // i ≠ j} => hγ i) hR
  have h_step_55211 := D.aux_eq_zero_lem_2042 (hγ j) hE (i := Subtype.val) (fun t => t.2) aux_sym_10730
  have r := D.sum_ne_lem_2 rep j
  exact D.integral_eq_zero_of_measurable_integrable_lem (hγ j) (hE.aux_sym_62 j) hR.1 aux_sym_10730 aux_sym_10730 h_step_55211 h_step_55211 (rep j) r r
    (F := (·.1 ^ n)) (by fun_prop)
    ((D.aux_lem_13031 (hγ j) (hE.aux_sym_62 j) (rep j)).mul ((D.sum_lem_92 hγ hE rep j).pow n)).integrable_lem
private theorem sum_lem_7 (hp : 3 ≤ p) (j : σ) (n : ℕ) :
    ∫ ω, X j ω ^ 2 * (∑ i, X i ω - X j ω) ^ n ∂ν =
    aux_sym_2804 (D.aux_sym_2265 (γ j) (E j)) ^ 2 * ∫ ω, (∑ i, X i ω - X j ω) ^ n ∂ν := by
  have hO := D.sum_lem_92 hγ hE rep j
  exact aux_sym_6440.Flat.integral_eq_of_measurable_integrable_lem_2 (rep j) (D.sum_ne_lem_2 rep j) (fun a => D.aux_eq_lem_12283
    (fun i : {i // i ≠ j} => hγ i) (hE.aux_sym_89 (Equiv.optionSubtypeNe j).injective) a hp (hγ j))
    (F := (· ^ n)) (by fun_prop)
    (((D.aux_lem_13031 (hγ j) (hE.aux_sym_62 j) (rep j)).pow 2).mul (hO.pow n)).integrable_lem (hO.pow n).integrable_lem
private theorem integral_sum_le_lem (hp : 3 ≤ p) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν ≤ (2 * m + 1) * ((1 + δ) ^ (2 * m) *
      ((∑ j, ∫ ω, X j ω ^ 2 ∂ν) * ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂ν) +
        (1 + δ⁻¹) ^ (2 * m) * ∑ j, ∫ ω, X j ω ^ (2 * m + 2) ∂ν) :=
  integral_sum_le_lem_5 (fun j => D.aux_lem_13031 (hγ j) (hE.aux_sym_62 j) (rep j))
    (fun j => integral_nonneg fun ω => sq_nonneg _) hδ m (D.aux_sym_2999 hγ hE rep) fun j =>
      aux_sym_6440.Flat.aux_sym_9005 (rep j) ▸ D.sum_lem_7 hγ hE rep hp j (2 * m)
end Flat

theorem integrable_lem_81 (n : ℕ) : Integrable (fun t : ℝ => t ^ n) (D.aux_sym_2836 γ E).aux_decl_3 := by
  obtain ⟨ν, _, Φ, rep⟩ := D.aux_lem_3230 hE (·) γ hγ
  exact (aux_sym_6440.Flat.integrable_lem_68 (sum_mem_of_measurable_measure_lem _ rep) (by fun_prop)).2
    ((AuxNs6731.aux_sym_39 _ fun i _ => D.aux_lem_13031 (hγ i) (hE.aux_sym_62 i) (rep i)).pow n).integrable_lem
theorem sum_le_lem_436 : ∑ α, aux_sym_2804 (D.aux_sym_2265 (γ α) (E α)) ^ 2 ≤ aux_sym_2804 (D.aux_sym_2836 γ E) ^ 2 := by
  obtain ⟨ν, _, Φ, rep⟩ := D.aux_lem_3230 hE (·) γ hγ
  have hX := fun α => D.aux_lem_13031 (hγ α) (hE.aux_sym_62 α) (rep α)
  have hU := AuxNs6731.aux_sym_39 Finset.univ fun α _ => hX α
  rw [aux_sym_2836, aux_sym_6440.Flat.aux_sym_9005 (sum_mem_of_measurable_measure_lem Finset.univ rep)]
  refine le_of_eq ?_
  calc ∑ α, aux_sym_2804 (D.aux_sym_2265 (γ α) (E α)) ^ 2 = ∑ α, ∫ ω, ω α * ∑ i, ω i ∂ν :=
        Finset.sum_congr rfl fun α _ => ?_
    _ = _ := by
      rw [← integral_finsetSum _ fun α _ => ((hX α).mul hU).integrable_lem]
      simp only [← Finset.sum_mul, sq]
  rw [aux_sym_6440.Flat.aux_sym_9005 (rep α), eq_comm, ← sub_eq_zero,
    ← integral_sub ((hX α).mul hU).integrable_lem ((hX α).pow 2).integrable_lem]
  simpa [mul_sub, sq] using D.aux_sym_2999 hγ hE rep α 1
omit [W.IsDense] [Fintype σ] [DecidableEq σ] hE in
private theorem eq_of_zmod_lem_124 (α : σ) {e e' : aux_sym_1797 → ZMod p} (he : AuxNs2909 e) (aux_sym_7719 : AuxNs2909 e') :
    (D.aux_sym_2265 (γ α) e).aux_decl_3 = (D.aux_sym_2265 (γ α) e').aux_decl_3 := by
  obtain ⟨g, hg⟩ := conj' he.1 aux_sym_7719.1 fun c => (he.2 c).trans (aux_sym_7719.2 c).symm
  rw [← hg, ← D.eqv (γ α) (hγ α) g e he]
  exact (aux_eq_lem_2011 g _).1.symm
theorem integral_sum_le_lem_4 (hp : 3 ≤ p) (m N : ℕ) {t : ℝ} (ht : t = ((p : ℝ) ^ N)⁻¹) :
    ∫ s, s ^ (2 * m + 2) ∂(D.aux_sym_2836 γ E).aux_decl_3 ≤ (2 * m + 1) * ((1 + t) ^ (2 * m) *
      ((∑ α, aux_sym_2804 (D.aux_sym_2265 (γ α) (E α)) ^ 2) * ∫ s, s ^ (2 * m) ∂(D.aux_sym_2836 γ E).aux_decl_3) +
        (t ^ 2 + t) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.aux_sym_2265 (γ α) (E α)).aux_decl_3) := by
  have u0 : (0 : ℝ) < (p : ℝ) ^ N := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) N
  have t0 : 0 < t := ht ▸ inv_pos.2 u0
  generalize hq : p ^ (4 * N) = q
  obtain ⟨E', h_step_42058⟩ := zmod_exists_of_prime_lem_2 p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ :=
    D.aux_decl_196 (fun _ => q) (fun _ => hq ▸ pow_pos (Fact.out : p.Prime).pos _) hE h_step_42058
  generalize hc : (NNReal.sqrt q)⁻¹ = c
  have aux_sym_8218 : (c : ℝ) = t ^ 2 := by
    rw [← hc, NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, ← hq, Nat.cast_pow, ht,
      show (p : ℝ) ^ (4 * N) = (((p : ℝ) ^ N) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
      inv_pow]
  have e1 : (c : ℝ) ^ 2 * q = 1 := by
    rw [aux_sym_8218, ht, ← hq, Nat.cast_pow, ← mul_inv_cancel₀ (pow_ne_zero 4 u0.ne')]
    ring
  have law := (aux_eq_lem_3425 φ hφ (aux_sym_4518 Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))).trans
    (aux_eq_lem_3425 ψ hψ _).symm
  simp only [eq_of_finset_lem_145, hx, hc,
    D.aux_eq_lem_16186 (hγ _) (h_step_42058.aux_sym_62 _) (n := 2 * N) (hq.symm.trans (by ring))] at law
  obtain ⟨ν, _, Φ, rep⟩ := D.aux_lem_3230 h_step_42058 (·) (fun j => γ j.1) fun j => hγ j.1
  have aux_sym_7527 : ∀ k : ℕ, ∫ s, s ^ k ∂(D.aux_sym_2836 γ E).aux_decl_3 = ∫ ω, (∑ j, (c : ℝ) * ω j) ^ k ∂ν := fun k => by
    rw [aux_sym_2836, law, aux_sym_6440.Flat.integral_eq_lem_42
      (sum_mem_of_measurable_measure_lem _ fun α => Φ.smul c (sum_mem_of_measurable_measure_lem _ fun l => rep ⟨α, l⟩)) (F := (· ^ k)) (by fun_prop)]
    simp only [Fintype.sum_sigma, Finset.mul_sum]
  have aux_sym_2756 : ∀ (j : Σ _ : σ, Fin q) k, ∫ ω, ((c : ℝ) * ω j) ^ k ∂ν =
      (c : ℝ) ^ k * ∫ s, s ^ k ∂(D.aux_sym_2265 (γ j.1) (E j.1)).aux_decl_3 := fun j k => by
    rw [← D.eq_of_zmod_lem_124 hγ j.1 (h_step_42058.aux_sym_62 j) (hE.aux_sym_62 j.1), aux_sym_6440.Flat.integral_eq_lem_42 (rep j) (F := (· ^ k))
      (by fun_prop), ← integral_const_mul]
    simp only [mul_pow]
  have key := D.integral_sum_le_lem (X := fun j (ω : _ → ℝ) => c * ω j) (fun j => (hγ j.1).smul c) h_step_42058
    (fun j => by rw [D.smul (hγ j.1) (h_step_42058.aux_sym_62 j) c]; exact Φ.smul c (rep j)) hp t0 m
  simp only [aux_sym_2756, Fintype.sum_sigma, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at key
  rw [← mul_assoc ((c : ℝ) ^ 2), e1, one_mul, ← mul_assoc ((c : ℝ) ^ (2 * m + 2)), show (c : ℝ) ^
    (2 * m + 2) * q = c ^ (2 * m) by linear_combination (c : ℝ) ^ (2 * m) * e1] at key
  simp only [aux_sym_7527, aux_sym_6440.integral_eq_lem_94, Fintype.sum_sigma, ← Finset.mul_sum]
  refine key.trans_eq ?_
  rw [show t ^ 2 + t = (1 + t⁻¹) * c by
    rw [aux_sym_8218, add_mul, one_mul, sq, ← mul_assoc, inv_mul_cancel₀ t0.ne', one_mul], mul_pow]
  ring
theorem aux_le_lem_7071 (hp : 3 ≤ p) {m : ℕ} (hm : m ≠ 0) : ∫ s, s ^ (2 * m + 2) ∂(D.aux_sym_2836 γ E).aux_decl_3 ≤
    (2 * m + 1) * (aux_sym_2804 (D.aux_sym_2836 γ E) ^ 2 * ∫ s, s ^ (2 * m) ∂(D.aux_sym_2836 γ E).aux_decl_3) := by
  have ht : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have key : ∀ a b r : ℝ, (∀ N : ℕ, a ≤ (fun t : ℝ => (2 * m + 1) * ((1 + t) ^ (2 * m) * b +
      (t ^ 2 + t) ^ (2 * m) * r)) ((p : ℝ) ^ N)⁻¹) → a ≤ (2 * m + 1) * b := fun a b r h =>
    (ge_of_tendsto' (((by fun_prop : Continuous fun t : ℝ => (2 * m + 1) * ((1 + t) ^ (2 * m) * b +
      (t ^ 2 + t) ^ (2 * m) * r)).tendsto 0).comp ht) h).trans_eq (by simp [hm])
  exact (key _ _ _ fun N => D.integral_sum_le_lem_4 hγ hE hp m N rfl).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (D.sum_le_lem_436 hγ hE)
      (integral_nonneg fun s => (even_two_mul m).pow_nonneg s)) (by positivity))
theorem aux_lem_9637 (hp : 3 ≤ p) : AuxNs3858 (D.aux_sym_2836 γ E) := fun k => ⟨D.integrable_lem_81 hγ hE _, by
  induction k with
  | zero => simp [(aux_sym_6440.aux_eq_lem_8542 (D.aux_sym_2836 γ E)).trans W.mass]
  | succ k ih =>
    rcases k with _ | k
    · simp [aux_sym_6440.integral_eq_lem_94]
    refine (D.aux_le_lem_7071 hγ hE hp k.succ_ne_zero).trans <| (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ih (by positivity)) (by positivity)).trans_eq ?_
    rw [show 2 * (k + 1 + 1) - 1 = 2 * k + 1 + 2 by omega,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_two]
    push_cast
    ring⟩
end AuxNs413

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
