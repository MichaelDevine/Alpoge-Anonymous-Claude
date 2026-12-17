module
public import Proofs.ZMod.ZmodPrimeNnreal41
public import Proofs.ZMod.ZmodPrimeExp4
public import Proofs.Metric.ZmodPrimeDistLe23
public import Proofs.Measure.MeasurableMeasureFinsetLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157


@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10033 aux_sym_9833.Cone

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D)
  {n : ℕ} {T aux_sym_1872 : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

namespace MatrixZmodNs3

theorem eq_of_zmod_lem_345 {σ : Type} [DecidableEq σ] {m : ℕ} {X Y : σ → aux_sym_1797 → ZMod m} {ω ω' : aux_sym_1797}
    (h : ∀ α, X α ω = Y α ω') (i j : σ) (c : ZMod m) (α : σ) :
    zmodDef_11 X i j c α ω = zmodDef_11 Y i j c α ω' := by
  by_cases hα : α = i
  · rw [hα]; simp [zmodDef_11, h]
  · simp [zmodDef_11, Function.update_of_ne hα, h]

theorem eq_of_zmod_lem_90 {σ : Type} [DecidableEq σ] {m : ℕ} (X : σ → aux_sym_1797 → ZMod m) {i j : σ} (hij : i ≠ j)
    (c : ZMod m) (α : σ) (ω : aux_sym_1797) : zmodDef_11 (zmodDef_11 X i j c) i j (-c) α ω = X α ω := by
  by_cases hα : α = i
  · rw [hα]; simp [zmodDef_11, Function.update_of_ne hij.symm]
  · simp [zmodDef_11, Function.update_of_ne hα]

theorem sum_le_lem_240 {ι : Type} (s : Finset ι) (A : ι → aux_sym_1797 → Prop) :
    aux_sym_297 (fun ω => ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, aux_sym_297 (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact le_of_eq (aux_sym_1069.aux_eq_zero_lem_86 fun ω ⟨k, hk, _⟩ => by simp at hk)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (AuxNs325.aux_le_lem_2945 (B := A a) (C := fun ω => ∃ k ∈ s, A k ω) fun ω h1 h2 h3 => ?_).trans
      (add_le_add le_rfl ih)
    obtain ⟨k, hk, hA⟩ := h3
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact h1 hA
    · exact h2 ⟨k, hk, hA⟩

theorem zmod_eq_of_option_lem (hij : i ≠ j) (E : I → aux_sym_1797 → ZMod (p ^ n)) (s : Option ℤ) :
    zmodDef_11 E i j (s.elim 0 fun s => (s : ZMod (p ^ n))) (s.elim j fun _ => i) = zmodOptionDef_4 E i j s := by
  rcases s with _ | s
  · funext ω; simp [zmodDef_11, zmodOptionDef_4, Function.update_of_ne hij.symm]
  · funext ω; simp [zmodDef_11, zmodOptionDef_4]

theorem eq_of_option_lem_55 (s : Option ℤ) :
    ((s.elim j fun _ => i) = i ∨ (s.elim j fun _ => i) = j) ∧
      ((s.elim i fun _ => j) = i ∨ (s.elim i fun _ => j) = j) := by
  rcases s with _ | s <;> simp

theorem ne_of_option_lem_3 (hij : i ≠ j) (s : Option ℤ) : (s.elim i fun _ => j) ≠ (s.elim j fun _ => i) := by
  rcases s with _ | s
  · exact hij
  · exact hij.symm

theorem zmod_of_option_lem (hij : i ≠ j) (G : I → aux_sym_1797 → ZMod (p ^ n)) (s : Option ℤ) :
    AuxNs6901 (zmodDef_11 G i j (-(s.elim 0 fun s => (s : ZMod (p ^ n)))) i)
      (zmodDef_11 G i j (-(s.elim 0 fun s => (s : ZMod (p ^ n)))) j) (zmodOptionDef_3 p s)
      (G (s.elim j fun _ => i)) (G (s.elim i fun _ => j)) := by
  rcases s with _ | s
  · refine ⟨!![0, 1; 1, 0], by simp [Matrix.det_fin_two], ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [aux_sym_378, Fin.sum_univ_two, zmodDef_11, Function.update_of_ne hij.symm]
    · funext ω; simp [aux_sym_378, Fin.sum_univ_two, zmodDef_11]
    · simp [aux_sym_4010, zmodOptionDef_3, zmodDef_11, Function.update_of_ne hij.symm]
  · refine ⟨!![1, (s : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two], ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [aux_sym_378, Fin.sum_univ_two, zmodDef_11, Function.update_of_ne hij.symm]
    · funext ω; simp [aux_sym_378, Fin.sum_univ_two, zmodDef_11, Function.update_of_ne hij.symm]
    · rcases n with _ | n'
      · have hs : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
        rw [Units.val_one, one_mul]; exact congrArg (aux_sym_1611 p 0) (Subsingleton.elim _ _)
      · rw [zmod_eq_lem_209, zmod_eq_lem_209, Units.val_one, one_mul]
        simp [aux_sym_4010, zmodOptionDef_3, zmodDef_11, Function.update_of_ne hij.symm, map_add, map_mul, map_intCast,
          ZMod.natCast_val]

open Classical in
theorem card_le_of_zmod_log_lem_3 (hij : i ≠ j) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, AuxNs5949 n (b α)) (aux_sym_6184 : ∀ α m μ, (b α m μ : ℝ) ≤ aux_sym_1872) (h_step_19939 : 0 ≤ aux_sym_1872)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_step_13612 : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E E'' : I → aux_sym_1797 → ZMod (p ^ n)) (hE : AuxNs2909 fun ω α => E α ω) (h_step_311 : AuxNs2909 fun ω α => E'' α ω)
    (h_step_45126 : ∀ (s : ZMod (p ^ n)) α, aux_sym_297 (fun ω => zmodDef_11 E i j s α ω ≠ zmodDef_11 E'' i j s α ω) ≤
      8 * Fintype.card I * τ)
    (N' : Finset (OnePoint (ZMod p))) (w : OnePoint (ZMod p)) (u : W.M.F) (hu : aux_sym_2804 u ≤ 2 * aux_sym_1872 * T) :
    aux_sym_2804 (Cone.aux_sym_8794 N' (Function.update (auxDef_1360 (zmodNnrealDef_33 S n b E i j)) w u)) ^ 2 ≤
      aux_sym_2804 (Cone.aux_sym_8794 N' (Function.update (auxDef_1360 (zmodNnrealDef_33 S n b E'' i j)) w u)) ^ 2 +
        16 * N'.card ^ 2 * aux_sym_1872 ^ 2 * T ^ 2 * aux_sym_2300 (8 * Fintype.card I * τ) (3 * T ^ 2) := by
  set ε := 8 * (Fintype.card I : ℝ) * τ with hε
  set φ := aux_sym_2300 ε (3 * T ^ 2) with hφ
  have hε0 : 0 ≤ ε := by positivity
  have h_step_1004 : 0 ≤ φ := Real.sqrt_nonneg _
  have aux_sym_4786 : 0 ≤ T := by linarith
  have h_step_2350 : ∀ α, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p, b α 0 μ ≤ aux_sym_1872.toNNReal := fun α μ _ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h_step_19939]; exact aux_sym_6184 α 0 μ
  have h_step_26612 : √(Fintype.card I : ℝ) * aux_sym_2300 ε (n * Real.log p) ≤ T * φ := by
    have h1 : √(Fintype.card I : ℝ) ≤ T := by
      rw [Real.sqrt_le_left aux_sym_4786]; nlinarith
    have h2 : aux_sym_2300 ε (n * Real.log p) ≤ φ := by
      simp only [hφ, aux_sym_2300]
      apply Real.sqrt_le_sqrt
      have : (n : ℝ) * Real.log p ≤ 3 * T ^ 2 := by nlinarith
      nlinarith
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) aux_sym_4786
  have hdist : ∀ s : ℤ, dist (zmodNnrealDef_33 S n b E i j s) (zmodNnrealDef_33 S n b E'' i j s) ≤ 4 * aux_sym_1872 * T * φ := by
    intro s
    have := dist_log_le_of_zmod_lem_4 S b hb h_step_2350 hij hE h_step_311 hε0 (by linarith) h_step_45126 s
    rw [Real.coe_toNNReal _ h_step_19939] at this
    calc _ ≤ _ := this
      _ ≤ 4 * aux_sym_1872 * (T * φ) := by gcongr
      _ = _ := by ring
  have h_step_14260 : ∀ (E₀ : I → aux_sym_1797 → ZMod (p ^ n)), (AuxNs2909 fun ω α => E₀ α ω) → ∀ s : ℤ,
      aux_sym_2804 (zmodNnrealDef_33 S n b E₀ i j s) ≤ aux_sym_1872 * T := by
    intro E₀ h_step_35869 s
    have hu := of_zmod_lem_68 hij h_step_35869 (s : ZMod (p ^ n))
    have := Cone.log_card_le_of_nnreal_lem_3 S hb h_step_2350 hu
    rw [Real.coe_toNNReal _ h_step_19939] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ h_step_19939)
    rw [Real.sqrt_le_left aux_sym_4786]
    have : (Fintype.card I : ℝ) * n * Real.log p ≤ T * T := by
      rw [mul_assoc]; exact mul_le_mul hcard hn (by positivity) aux_sym_4786
    nlinarith
  set z := Function.update (auxDef_1360 (zmodNnrealDef_33 S n b E i j)) w u with hz
  set h_step_48239 := Function.update (auxDef_1360 (zmodNnrealDef_33 S n b E'' i j)) w u with h_step_27525
  have h_step_43703 : ∀ v, dist (z v) (h_step_48239 v) ≤ 4 * aux_sym_1872 * T * φ := by
    intro v
    by_cases aux_sym_6589 : v = w
    · rw [aux_sym_6589, hz, h_step_27525, Function.update_self, Function.update_self, dist_self]; positivity
    rw [hz, h_step_27525, Function.update_of_ne aux_sym_6589, Function.update_of_ne aux_sym_6589]
    cases v with
    | infty => show dist (0 : W.M.F) 0 ≤ _; rw [dist_self]; positivity
    | coe v0 => exact hdist _
  have h_step_45960 : ∀ v, aux_sym_2804 (z v) + aux_sym_2804 (h_step_48239 v) ≤ 4 * aux_sym_1872 * T := by
    intro v
    by_cases aux_sym_6589 : v = w
    · rw [aux_sym_6589, hz, h_step_27525, Function.update_self, Function.update_self]; linarith
    rw [hz, h_step_27525, Function.update_of_ne aux_sym_6589, Function.update_of_ne aux_sym_6589]
    cases v with
    | infty =>
      have h0 : aux_sym_2804 (0 : W.M.F) = 0 := dist_self _
      show aux_sym_2804 (0 : W.M.F) + aux_sym_2804 (0 : W.M.F) ≤ _
      rw [h0]; nlinarith [mul_nonneg h_step_19939 aux_sym_4786]
    | coe v0 =>
      change aux_sym_2804 (zmodNnrealDef_33 S n b E i j (v0.val : ℤ)) + aux_sym_2804 (zmodNnrealDef_33 S n b E'' i j (v0.val : ℤ)) ≤ _
      have := h_step_14260 E hE (v0.val : ℤ)
      have := h_step_14260 E'' h_step_311 (v0.val : ℤ)
      have : 0 ≤ aux_sym_1872 * T := mul_nonneg h_step_19939 aux_sym_4786
      linarith
  have key := dist_sum_le_of_zmod_lem_4 N' z h_step_48239 OnePoint.infty
  rw [AuxNs5447.eq_of_zmod_finset_lem_4, AuxNs5447.eq_of_zmod_finset_lem_4] at key
  have hs1 : ∑ v ∈ N', dist (z v) (h_step_48239 v) ≤ N'.card * (4 * aux_sym_1872 * T * φ) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => h_step_43703 v
  have aux_sym_4074 : ∑ v ∈ N', (aux_sym_2804 (z v) + aux_sym_2804 (h_step_48239 v)) ≤ N'.card * (4 * aux_sym_1872 * T) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => h_step_45960 v
  have h_step_37202 : 0 ≤ ∑ v ∈ N', dist (z v) (h_step_48239 v) := Finset.sum_nonneg fun _ _ => dist_nonneg
  have aux_sym_8200 := mul_le_mul hs1 aux_sym_4074 (Finset.sum_nonneg fun v _ => add_nonneg dist_nonneg dist_nonneg)
    (by positivity)
  nlinarith [aux_sym_8200, key]

end MatrixZmodNs3

end aux_sym_9833.Field
