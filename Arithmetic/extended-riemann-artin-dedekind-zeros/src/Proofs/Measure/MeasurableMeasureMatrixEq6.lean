module
public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Matrix.MatrixDetFinsetMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.AuxNs1394
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.aux_sym_142

variable {w : aux_sym_9833.AuxNs1686}

section h_step_25443

private theorem aux_eq_lem_12784 {g : aux_sym_6503} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.aux_sym_2084 i) (hj : μ ∈ g.aux_sym_2084 j) : i = j := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.aux_sym_2084 a → μ ∈ g.aux_sym_2084 b → False := by
    intro a b hab ha hb
    unfold aux_sym_6503.aux_sym_2084 at ha hb
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have h1 : Real.exp (((a : ℝ) + 1) * g.η) ≤ Real.exp ((b : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hab' g.fld_2681.le)
    have h2 := mul_le_mul_of_nonneg_left h1 g.fld_2271.le
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key h hi hj).elim
  · exact h
  · exact (key h hj hi).elim

open Classical in
private theorem nnreal_eq_lem_52 (g : aux_sym_6503) (f : ℕ → ℕ) {r : ℕ} (hr : 1 ≤ r) (l : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    (10 * r : ℝ≥0) * nnrealFinsetIndicatorDef_3 g f r l j μ = aux_sym_305.aux_sym_2849 r (finsetSumDef_115 g f) l j μ := by
  have h_step_42554 : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  unfold nnrealFinsetIndicatorDef_3 aux_sym_305.aux_sym_2849 finsetSumDef_115
  by_cases hμ : ∃ i ∈ Finset.range g.K, μ ∈ g.aux_sym_2084 i
  · obtain ⟨i₀, hi₀, hμ₀⟩ := hμ
    have hoff : ∀ i ∈ Finset.range g.K, i ≠ i₀ → μ ∉ g.aux_sym_2084 i := fun i _ aux_sym_8036 h_step_27829 =>
      aux_sym_8036 (aux_eq_lem_12784 h_step_27829 hμ₀)
    rw [Finset.sum_eq_single i₀ (fun i hi aux_sym_8036 => by
      split_ifs
      · rw [Set.indicator_of_notMem (hoff i hi aux_sym_8036), _root_.smul_zero]
      · rfl) (fun h => absurd hi₀ h)]
    rw [Finset.sum_eq_single i₀ (fun i hi aux_sym_8036 => by rw [if_neg (hoff i hi aux_sym_8036)]) (fun h => absurd hi₀ h)]
    rw [if_pos hμ₀]
    split_ifs with hj
    · rw [Set.indicator_of_mem hμ₀, Pi.one_apply, smul_eq_mul, mul_one, mul_div_cancel₀ _ h_step_42554]
    · exact mul_zero _
  · push_neg at hμ
    have h0 : ∀ i ∈ Finset.range g.K, (if μ ∈ g.aux_sym_2084 i then f i else 0) = 0 := fun i hi => by
      rw [if_neg (hμ i hi)]
    rw [Finset.sum_eq_zero h0, Finset.sum_eq_zero (fun i hi => by
      split_ifs
      · rw [Set.indicator_of_notMem (hμ i hi), _root_.smul_zero]
      · rfl)]
    simp

open Classical in
private theorem aux_lem_6487 (g : aux_sym_6503) (f : ℕ → ℕ) {r n : ℕ} (aux_sym_875 : ∀ i, f i ≤ n) (l : Fin (r + 1)) :
    AuxNs5949 n (aux_sym_305.aux_sym_2849 r (finsetSumDef_115 g f) l) := by
  have hmeas : Measurable (finsetSumDef_115 g f) := by
    unfold finsetSumDef_115
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite (by unfold aux_sym_6503.aux_sym_2084; exact measurableSet_Ioc) measurable_const measurable_const
  have hle : ∀ μ, finsetSumDef_115 g f μ ≤ n := by
    intro μ
    unfold finsetSumDef_115
    by_cases hμ : ∃ i ∈ Finset.range g.K, μ ∈ g.aux_sym_2084 i
    · obtain ⟨i₀, hi₀, hμ₀⟩ := hμ
      rw [Finset.sum_eq_single i₀ (fun i _ aux_sym_8036 => by
        rw [if_neg (fun h_step_27829 => aux_sym_8036 (aux_eq_lem_12784 h_step_27829 hμ₀))]) (fun h => absurd hi₀ h), if_pos hμ₀]
      exact aux_sym_875 i₀
    · push_neg at hμ
      rw [Finset.sum_eq_zero fun i hi => by rw [if_neg (hμ i hi)]]
      exact Nat.zero_le _
  refine ⟨fun j => ?_, ⟨(6 * r : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold aux_sym_305.aux_sym_2849
    exact (measurable_from_nat (f := fun d : ℕ => if j < d then
      (((5 * r + (r - ((l : ℕ) + j)) - ((l : ℕ) + j + 1 - d) : ℕ) : ℝ≥0)) else 0)).comp hmeas
  · unfold aux_sym_305.aux_sym_2849
    split_ifs
    · have : (5 * r + (r - ((l : ℕ) + j)) - ((l : ℕ) + j + 1 - finsetSumDef_115 g f μ) : ℕ) ≤ 6 * r := by omega
      exact_mod_cast this
    · exact zero_le'
  · unfold aux_sym_305.aux_sym_2849
    split_ifs with h1 h2
    · have : (5 * r + (r - ((l : ℕ) + (j + 1))) - ((l : ℕ) + (j + 1) + 1 - finsetSumDef_115 g f μ) : ℕ) ≤
          5 * r + (r - ((l : ℕ) + j)) - ((l : ℕ) + j + 1 - finsetSumDef_115 g f μ) := by omega
      exact_mod_cast this
    · exact absurd (by omega) h2
    · exact zero_le'
    · exact le_rfl
  · funext μ
    unfold aux_sym_305.aux_sym_2849
    rw [if_neg (by have := hle μ; omega)]
    rfl

private theorem aux_lem_29350 (g : aux_sym_6503) (f : ℕ → ℕ) {r n : ℕ} (hr : 1 ≤ r) (aux_sym_875 : ∀ i, f i ≤ n)
    (l : Fin (r + 1)) : AuxNs5949 n (nnrealFinsetIndicatorDef_3 g f r l) := by
  have h_step_42554 : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  have heq : nnrealFinsetIndicatorDef_3 g f r l = fun j μ => (10 * r : ℝ≥0)⁻¹ * aux_sym_305.aux_sym_2849 r (finsetSumDef_115 g f) l j μ := by
    funext j μ
    rw [← nnreal_eq_lem_52 g f hr l j μ, ← mul_assoc, inv_mul_cancel₀ h_step_42554, one_mul]
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := aux_lem_6487 g f aux_sym_875 l
  rw [heq]
  refine ⟨fun j => (h1 j).const_mul _, ⟨(10 * r : ℝ≥0)⁻¹ * B, fun j μ => mul_le_mul_of_nonneg_left (hB j μ) zero_le'⟩,
    fun j μ => mul_le_mul_of_nonneg_left (h3 j μ) zero_le', fun j hj => ?_⟩
  funext μ
  show (10 * r : ℝ≥0)⁻¹ * aux_sym_305.aux_sym_2849 r (finsetSumDef_115 g f) l j μ = 0
  rw [h4 j hj]
  simp

end h_step_25443

theorem nnreal_of_zmod_lem_4 (g : aux_sym_6503) (f : ℕ → ℕ) {r n : ℕ} (hr : 1 ≤ r) (aux_sym_875 : ∀ i, f i ≤ n) (P : Nat.Primes)
    {E : aux_sym_1797 → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) :
    (10 * r : ℝ≥0) • aux_sym_86.aux_sym_8110 (w := w) P n (fun _ : Unit => fun l : Fin (r + 1) => nnrealFinsetIndicatorDef_3 g f r l) E (some 0) =
      zmodDef_54 (w := w) n (aux_sym_305.aux_sym_2849 r (finsetSumDef_115 g f)) P E := by
  unfold aux_sym_86.aux_sym_8110 zmodDef_54
  split_ifs with h7
  · have aux_sym_903 : ∀ u : Unit → (w.core P).W'.M.F, aux_sym_4518 Finset.univ u = u () := by
      intro u
      unfold aux_sym_4518
      rw [Finset.univ_unique, Finset.toList_singleton]
      simp [aux_sym_10020.aux_sym_4274]
    rw [aux_sym_903]
    show (10 * r : ℝ≥0) • zmodDef_34 (w.sys P h7) n (fun l : Fin (r + 1) => nnrealFinsetIndicatorDef_3 g f r l)
      (fun o l => E o ((), l)) 0 = _
    unfold zmodDef_34
    have h_step_19844 : (fun ω => aux_sym_8814 (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) (fun l : Fin (r + 1) => E ω ((), l))) =
        fun ω l => E ω ((), l) := by
      funext ω
      rw [Int.cast_zero]
      unfold aux_sym_8814
      rw [aux_sym_10207.AuxNs829.aux_eq_lem_9915, Matrix.one_mulVec]
    rw [h_step_19844]
    let e : (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := fun z l => z ((), l), invFun := fun z x => z x.2,
        left_inv := fun z => funext fun x => by cases x; rfl, right_inv := fun z => rfl }
    have hF : AuxNs2909 fun ω l => E ω ((), l) := aux_sym_1069.aux_lem_17925 hE e
    rw [← aux_sym_9833.Cone.eq_of_nnreal_lem_142 (S := w.sys P h7) (hA := fun l => aux_lem_29350 g f hr aux_sym_875 l) (t := (10 * r : ℝ≥0)) (hF := hF)]
    congr 1
    funext l j μ
    exact nnreal_eq_lem_52 g f hr l j μ
  · simp

end aux_sym_10207.aux_sym_142.AuxNs1394
