module
public import Proofs.CoreArithmetic.CoreArithmeticNs242FinPlaceLog

@[expose] public section

namespace CoreArithmeticNs242

open AbcStatement Corollaries Polynomial

private theorem discr_abs_le_lem_22 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(NumberField.discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
  exact_mod_cast h

private theorem log_le_lem_490 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ logarithmicRadical x := by
  unfold logarithmicRadical
  refine div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => ?_) (Nat.cast_nonneg _)
  exact Real.log_natCast_nonneg _

theorem core_arithmetic_eq_lem_20890 {d : ℕ} {ε ε' A A' : ℝ} (h : ArtinGaloisNs1958 d ε A) (hε : ε ≤ ε') (hA : A ≤ A') :
    ArtinGaloisNs1958 d ε' A' := by
  intro F _ _ hd x hx0 hx1
  have h1 := h F hd x hx0 hx1
  have hn := log_le_lem_490 x
  have hD : 0 ≤ 1 + Real.log |(NumberField.discr F : ℝ)| := by
    linarith [discr_abs_le_lem_22 F]
  have h2 : (1 + ε) * logarithmicRadical x ≤ (1 + ε') * logarithmicRadical x :=
    mul_le_mul_of_nonneg_right (by linarith) hn
  have h3 : A * (1 + Real.log |(NumberField.discr F : ℝ)|) ≤
      A' * (1 + Real.log |(NumberField.discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right hA hD
  linarith

theorem core_arithmetic_exists_lem_536 {ε : ℝ} (h : IsAbelianHeightsExistsPred262 ε) : ∃ a : ℕ → ℕ, ∀ d, ArtinGaloisNs1958 d ε (a d) := by
  choose A hA using h
  exact ⟨fun d => ⌈A d⌉₊, fun d => core_arithmetic_eq_lem_20890 (hA d) le_rfl (Nat.le_ceil _)⟩

theorem core_arithmetic_eq_lem_17302 (h : Uniform2) : ∃ A : ℕ → ℕ → ℕ, IsFinPlaceLogHeightDiscrNeZeroPred A := by
  have hU : ∀ n : ℕ, IsAbelianHeightsExistsPred262 (1 / ((n : ℝ) + 1)) := fun n => h _ (by positivity)
  choose A hA using fun d n => hU n d
  exact ⟨fun d n => ⌈A d n⌉₊, fun d n => core_arithmetic_eq_lem_20890 (hA d n) le_rfl (Nat.le_ceil _)⟩

theorem core_arithmetic_prop_lem_472 {s : ℕ → ℕ → ℕ} (h : IsCoreArithmeticEqPred246 s) :
    IsNcardAbsExistsPred2 := by
  intro f hf
  refine ⟨s f.natDegree (∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).natAbs),
    fun x y m hy hfx => h _ _ f le_rfl (fun i => ?_) hf x y m hy hfx⟩
  rw [Int.abs_eq_natAbs]
  by_cases hi : i ≤ f.natDegree
  · have := Finset.single_le_sum (f := fun j => (f.coeff j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    exact_mod_cast this
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]
    simp only [Int.natAbs_zero, Nat.cast_zero]
    positivity

theorem computable_prop_lem_150 (h : IsComputableExistsPred148) :
    ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ IsFinPlaceLogHeightDiscrNeZeroPred A := by
  obtain ⟨A, hA, h_le_hyp_8720⟩ := h
  exact ⟨A, hA, fun d n => by simpa using h_le_hyp_8720 d n⟩

end CoreArithmeticNs242
