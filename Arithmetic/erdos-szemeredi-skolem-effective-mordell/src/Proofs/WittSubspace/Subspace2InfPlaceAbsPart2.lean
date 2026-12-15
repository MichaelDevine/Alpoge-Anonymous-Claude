module
public import Proofs.WittSubspace.Subspace2InfPlaceFinPart3

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

theorem inf_place_abs_sum_eq_lem (w : InfinitePlace ℚ) (k : ℤ) : w (k : ℚ) = |(k : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]

theorem inf_place_finrank_eq_of_sum_lem_6 : ∑ v : InfinitePlace ℚ, v.mult = 1 := by
  rw [InfinitePlace.sum_mult_eq, Module.finrank_self]

theorem inf_place_sum_le_lem_4 (w : InfinitePlace ℚ) : w.mult = 1 := by
  have hle : w.mult ≤ ∑ v : InfinitePlace ℚ, v.mult :=
    Finset.single_le_sum (fun v _ => Nat.zero_le v.mult) (Finset.mem_univ w)
  have hpos : 0 < w.mult := w.mult_pos
  rw [inf_place_finrank_eq_of_sum_lem_6] at hle
  omega

theorem inf_place_card_eq_lem : Fintype.card (InfinitePlace ℚ) = 1 := by
  have hs := inf_place_finrank_eq_of_sum_lem_6
  simp only [inf_place_sum_le_lem_4, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one] at hs
  exact hs

theorem inf_place_fin_place_card_le_lem : Nonempty (InfinitePlace ℚ) :=
  Fintype.card_pos_iff.mp (by rw [inf_place_card_eq_lem]; exact Nat.one_pos)

theorem witt_subspace_le_of_fin_place_lem_24 (v : FinitePlace ℚ) (k : ℤ) : v (k : ℚ) ≤ 1 := by
  have h := FinitePlace.norm_le_one ℚ v.maximalIdeal (k : 𝓞 ℚ)
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  simpa using h

theorem fin_place_ideal_eq_lem (v : FinitePlace ℚ) : v (1 : ℚ) = 1 := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply, map_one, norm_one]

theorem witt_subspace_eq_of_fin_place_lem_40 {n : ℕ} (v : FinitePlace ℚ) (z : Fin n → ℤ) (i₀ : Fin n)
    (h1 : z i₀ = 1) : finiteNorm v (fun i => (z i : ℚ)) = 1 := by
  have : Nonempty (Fin n) := ⟨i₀⟩
  apply le_antisymm
  · exact ciSup_le fun i => witt_subspace_le_of_fin_place_lem_24 v (z i)
  · have h := le_ciSup (Set.finite_range fun i => v (z i : ℚ)).bddAbove i₀
    simp only [h1, Int.cast_one, fin_place_ideal_eq_lem] at h
    exact h

theorem witt_subspace_eq_of_inf_place_lem_32 {n : ℕ} (w : InfinitePlace ℚ) (z : Fin n → ℤ) :
    infiniteNorm w (fun i => (z i : ℚ)) = absDef_380 z := by
  unfold infiniteNorm absDef_380
  simp only [inf_place_abs_sum_eq_lem]

theorem witt_subspace_eq_lem_248 {n : ℕ} (z : Fin n → ℤ) (i₀ : Fin n) (h1 : z i₀ = 1) :
    relativeLogHeight (fun i => (z i : ℚ)) = absDef_380 z := by
  have hw : ∀ w : InfinitePlace ℚ, infiniteNorm w (fun i => (z i : ℚ)) ^ w.mult = absDef_380 z := fun w => by
    rw [inf_place_sum_le_lem_4, pow_one, witt_subspace_eq_of_inf_place_lem_32]
  unfold relativeLogHeight
  rw [finprod_congr fun v => witt_subspace_eq_of_fin_place_lem_40 v z i₀ h1, finprod_one, mul_one,
    Finset.prod_congr rfl fun w _ => hw w, Finset.prod_const, Finset.card_univ,
    inf_place_card_eq_lem, pow_one]

theorem log_eq_lem_150 {n : ℕ} (z : Fin n → ℤ) (i₀ : Fin n) (h1 : z i₀ = 1) :
    affineHeight (fun i => (z i : ℚ)) = Real.log (absDef_380 z) := by
  unfold affineHeight
  rw [witt_subspace_eq_lem_248 z i₀ h1, Module.finrank_self, Nat.cast_one, div_one]

theorem witt_subspace_eq_of_abs_lem {n : ℕ} (z : Fin n → ℤ) (M : ℝ) (j : Fin n) (hj : |(z j : ℝ)| = M)
    (h : ∀ i, |(z i : ℝ)| ≤ M) : absDef_380 z = M := by
  have : Nonempty (Fin n) := ⟨j⟩
  apply le_antisymm (ciSup_le h)
  rw [← hj]
  exact le_ciSup (Set.finite_range fun i => |(z i : ℝ)|).bddAbove j

theorem discr_log_abs_exists_lem : Real.log |(discr ℚ : ℝ)| = 0 := by
  rw [NumberField.discr_rat]; simp

theorem log_exp_le_lem_60 (B : ℝ) : ∃ N : ℕ, 1 ≤ N ∧ B < Real.log N := by
  refine ⟨⌈Real.exp B⌉₊ + 1, by omega, ?_⟩
  have h : Real.exp B < ((⌈Real.exp B⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (Real.exp B)]
  have := Real.log_lt_log (Real.exp_pos B) h
  rwa [Real.log_exp] at this

def wittSubspaceDef_626 : Fin 3 → Fin 3 → ℚ := fun r => Pi.single r 1

theorem lin_indep_eq_lem_22 (r : Fin 3) (x : Fin 3 → ℚ) : wittSubspaceDef_626 r ⬝ᵥ x = x r := by
  simp [wittSubspaceDef_626, dotProduct, Pi.single_apply]

theorem fin_place_lin_indep_eq_lem : LinearIndependent ℚ wittSubspaceDef_626 := by
  convert (Pi.basisFun ℚ (Fin 3)).linearIndependent using 1
  funext r
  simp [wittSubspaceDef_626]

theorem fin_place_eq_lem_14 :
    Frames2 wittSubspaceDef_626 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) :=
  ⟨fun _ => fin_place_lin_indep_eq_lem, fun v core_arithmetic_eq_lem_15176 => by simp at core_arithmetic_eq_lem_15176⟩

theorem witt_subspace_eq_zero_lem_248 (r : Fin 3) : formHeight (wittSubspaceDef_626 r) = 0 := by
  have e : (Fin.cons 1 (wittSubspaceDef_626 r) : Fin (3 + 1) → ℚ) =
      fun i => (((Fin.cons (1 : ℤ) (Pi.single r (1 : ℤ)) : Fin (3 + 1) → ℤ) i : ℤ) : ℚ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · by_cases h : j = r <;> simp [wittSubspaceDef_626, h]
  have hb : ∀ i, |(((Fin.cons (1 : ℤ) (Pi.single r (1 : ℤ)) : Fin (3 + 1) → ℤ) i : ℤ) : ℝ)| ≤ 1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · by_cases h : j = r <;> simp [h]
  unfold formHeight
  rw [e, log_eq_lem_150 _ 0 (by simp), witt_subspace_eq_of_abs_lem _ 1 0 (by simp) hb, Real.log_one]

theorem fin_place_eq_zero_lem_4 : listHeight wittSubspaceDef_626 = 0 := by
  unfold listHeight
  simp [witt_subspace_eq_zero_lem_248]

theorem fin_place_log_eq_lem_6 : complexAnalyticDef_2 wittSubspaceDef_626 (∅ : Finset (FinitePlace ℚ)) = 1 := by
  unfold complexAnalyticDef_2 finPlaceIdealNormIdealDef_4
  rw [fin_place_eq_zero_lem_4, discr_log_abs_exists_lem, Finset.prod_empty, Real.log_one]
  norm_num

theorem fin_place_eq_zero_lem_6 : discrLogAbsDef_8 wittSubspaceDef_626 = 1 := by
  unfold discrLogAbsDef_8
  rw [fin_place_eq_zero_lem_4, discr_log_abs_exists_lem]
  norm_num

theorem fin_place_eq_zero_lem_2 (x : Fin 3 → ℚ) (hx : x 2 = 0) :
    lhs wittSubspaceDef_626 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) x = 0 := by
  obtain ⟨w⟩ := inf_place_fin_place_card_le_lem
  have h0 : w (0 : ℚ) = 0 := by simp
  unfold lhs
  rw [Finset.prod_empty, mul_one]
  refine Finset.prod_eq_zero (Finset.mem_univ w) (Finset.prod_eq_zero (Finset.mem_univ 2) ?_)
  simp only [id, lin_indep_eq_lem_22, hx, inf_place_sum_le_lem_4, pow_one]
  rw [h0, zero_div]

def wittSubspaceDef_364 (N : ℕ) : Fin 3 → ℤ := ![1, N, 0]

def wittSubspaceDef_230 : Fin 3 → ℤ := ![0, 0, 1]

def IsWittSubspaceLePred12 (N : ℕ) : Fin 3 → ℤ := ![1, N, -((N : ℤ) + 1)]

theorem witt_subspace_lt_lem_80 (N : ℕ) (hN : 1 ≤ N) : absDef_380 (wittSubspaceDef_364 N) = N := by
  refine witt_subspace_eq_of_abs_lem _ _ 1 (by simp [wittSubspaceDef_364]) fun i => ?_
  fin_cases i <;> simp [wittSubspaceDef_364, hN]

theorem witt_subspace_lt_lem_110 : absDef_380 wittSubspaceDef_230 = 1 := by
  refine witt_subspace_eq_of_abs_lem _ _ 2 (by simp [wittSubspaceDef_230]) fun i => ?_
  fin_cases i <;> simp [wittSubspaceDef_230]

theorem witt_subspace_le_lem_66 (N : ℕ) : absDef_380 (IsWittSubspaceLePred12 N) = (N : ℝ) + 1 := by
  have h0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  have hj : |((IsWittSubspaceLePred12 N 2 : ℤ) : ℝ)| = (N : ℝ) + 1 := by
    show |(((-((N : ℤ) + 1)) : ℤ) : ℝ)| = _
    push_cast
    rw [abs_neg, abs_of_nonneg h0]
  refine witt_subspace_eq_of_abs_lem _ _ 2 hj fun i => ?_
  fin_cases i
  · simp [IsWittSubspaceLePred12]
  · simp [IsWittSubspaceLePred12]
  · exact hj.le

theorem witt_subspace_ne_zero_of_fin_place_lem_6 (t : ℕ) (B : ℝ) :
    ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
      lhs wittSubspaceDef_626 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) x ≤
        relativeLogHeight x ^ (-(((3 : ℕ) : ℝ) + 1 / ((t : ℝ) + 1))) ∧
      B < affineHeight x ∧ ∃ y : Fin 3 → ℚ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y = 0 := by
  obtain ⟨N, hN, hB⟩ := log_exp_le_lem_60 B
  refine ⟨fun i => (wittSubspaceDef_364 N i : ℚ), ?_, ?_, ?_, fun i => (wittSubspaceDef_230 i : ℚ), ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [wittSubspaceDef_364] at this
  · rw [fin_place_eq_zero_lem_2 _ (by simp [wittSubspaceDef_364]),
      witt_subspace_eq_lem_248 (wittSubspaceDef_364 N) 0 (by simp [wittSubspaceDef_364]), witt_subspace_lt_lem_80 N hN]
    positivity
  · rwa [log_eq_lem_150 (wittSubspaceDef_364 N) 0 (by simp [wittSubspaceDef_364]), witt_subspace_lt_lem_80 N hN]
  · intro h
    have := congrFun h 2
    simp [wittSubspaceDef_230] at this
  · simp [dotProduct, Fin.sum_univ_three, wittSubspaceDef_364, wittSubspaceDef_230]
  · rw [log_eq_lem_150 wittSubspaceDef_230 2 (by simp [wittSubspaceDef_230]), witt_subspace_lt_lem_110, Real.log_one]

theorem witt_subspace_ne_zero_of_fin_place_finrank_lem (t A : ℕ) :
    Module.finrank ℚ ℚ = 1 ∧
      Frames2 wittSubspaceDef_626 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) ∧
      ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
        lhs wittSubspaceDef_626 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) x ≤
          relativeLogHeight x ^ (-(((3 : ℕ) : ℝ) + 1 / ((t : ℝ) + 1))) ∧
        (A : ℝ) * complexAnalyticDef_2 wittSubspaceDef_626 (∅ : Finset (FinitePlace ℚ)) < affineHeight x ∧
        ∃ y : Fin 3 → ℚ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧
          affineHeight y ≤ A * complexAnalyticDef_2 wittSubspaceDef_626 (∅ : Finset (FinitePlace ℚ)) := by
  obtain ⟨x, hx, hl, hB, y, hy, hxy, hy0⟩ :=
    witt_subspace_ne_zero_of_fin_place_lem_6 t ((A : ℝ) * complexAnalyticDef_2 wittSubspaceDef_626 (∅ : Finset (FinitePlace ℚ)))
  refine ⟨Module.finrank_self ℚ, fin_place_eq_lem_14, x, hx, hl, hB, y, hy, hxy, ?_⟩
  rw [hy0, fin_place_log_eq_lem_6]
  positivity

theorem log_ne_zero_of_finrank_lin_indep_lem (t A : ℕ) :
    Module.finrank ℚ ℚ = 1 ∧ LinearIndependent ℚ (fun i : Fin 3 => wittSubspaceDef_626 (id i)) ∧
      ∃ x : Fin 3 → ℤ, x ≠ 0 ∧
        ∏ i : Fin 3, ‖∑ j : Fin 3, (Rat.castHom ℂ) (wittSubspaceDef_626 (id i) j) * (x j : ℂ)‖ ≤
          absDef_380 x ^ (-(1 / ((t : ℝ) + 1))) ∧
        (A : ℝ) * discrLogAbsDef_8 wittSubspaceDef_626 < Real.log (absDef_380 x) ∧
        ∃ y : Fin 3 → ℤ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ Real.log (absDef_380 y) ≤ A * discrLogAbsDef_8 wittSubspaceDef_626 := by
  obtain ⟨N, hN, hB⟩ := log_exp_le_lem_60 ((A : ℝ) * discrLogAbsDef_8 wittSubspaceDef_626)
  refine ⟨Module.finrank_self ℚ, fin_place_lin_indep_eq_lem, wittSubspaceDef_364 N, ?_, ?_, ?_,
    wittSubspaceDef_230, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [wittSubspaceDef_364] at this
  · rw [Finset.prod_eq_zero (Finset.mem_univ 2)
      (by simp [wittSubspaceDef_626, Pi.single_apply, wittSubspaceDef_364]),
      witt_subspace_lt_lem_80 N hN]
    positivity
  · rwa [witt_subspace_lt_lem_80 N hN]
  · intro h
    have := congrFun h 2
    simp [wittSubspaceDef_230] at this
  · simp [dotProduct, Fin.sum_univ_three, wittSubspaceDef_364, wittSubspaceDef_230]
  · rw [witt_subspace_lt_lem_110, Real.log_one, fin_place_eq_zero_lem_6]
    positivity

theorem witt_subspace_eq_zero_of_sum_lem_6 (N : ℕ) : ∑ i : Fin 3, (IsWittSubspaceLePred12 N i : ℚ) = 0 := by
  simp [Fin.sum_univ_three, IsWittSubspaceLePred12]
  ring

theorem witt_subspace_prop_lem_212 (N : ℕ) (hN : 1 ≤ N) :
    IsSumNeZeroPred34 (n := 2) (fun i : Fin 3 => (IsWittSubspaceLePred12 N i : ℚ)) := by
  have hN' : (1 : ℚ) ≤ N := by exact_mod_cast hN
  intro I coeff_ne_zero_of_val_lem huniv
  have e : ∑ i ∈ I, (IsWittSubspaceLePred12 N i : ℚ) =
      ∑ i : Fin 3, if i ∈ I then (IsWittSubspaceLePred12 N i : ℚ) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e, Fin.sum_univ_three]
  by_cases h0 : (0 : Fin 3) ∈ I <;> by_cases h1 : (1 : Fin 3) ∈ I <;>
    by_cases h2 : (2 : Fin 3) ∈ I
  · exact absurd (Finset.eq_univ_of_forall fun i => by fin_cases i <;> assumption) huniv
  all_goals first
    | (obtain ⟨i, hi⟩ := coeff_ne_zero_of_val_lem; fin_cases i <;> contradiction)
    | (simp only [h0, h1, h2, ite_true, ite_false]
       simp only [IsWittSubspaceLePred12, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
         Matrix.cons_val_two, Matrix.tail_cons]
       push_cast
       intro h
       linarith)

theorem sum_eq_zero_lem_66 (B : ℝ) :
    ∃ x : Fin 3 → ℚ, ∑ i, x i = 0 ∧ IsSumNeZeroPred34 (n := 2) x ∧ B < affineHeight x := by
  obtain ⟨N, hN, hB⟩ := log_exp_le_lem_60 B
  refine ⟨fun i => (IsWittSubspaceLePred12 N i : ℚ), witt_subspace_eq_zero_of_sum_lem_6 N,
    witt_subspace_prop_lem_212 N hN, ?_⟩
  rw [log_eq_lem_150 (IsWittSubspaceLePred12 N) 0 (by simp [IsWittSubspaceLePred12]), witt_subspace_le_lem_66 N]
  exact hB.trans (Real.log_lt_log (by exact_mod_cast hN) (by linarith))


theorem witt_subspace_exists_lem_42 {n : ℕ} (y : Fin n → ℚ) (hy : y ≠ 0) :
    ∃ (c : ℚ) (z : Fin n → ℤ), c ≠ 0 ∧ Finset.univ.gcd z = 1 ∧ y = c • fun i => (z i : ℚ) := by
  classical
  have hD : (∏ j, ((y j).den : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by exact_mod_cast (y j).den_ne_zero
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℤ, ∀ i, (w i : ℚ) = (∏ j, ((y j).den : ℚ)) * y i := by
    refine ⟨fun i => (y i).num * ∏ j ∈ Finset.univ.erase i, ((y j).den : ℤ), fun i => ?_⟩
    have hp : ((y i).den : ℚ) * ∏ j ∈ Finset.univ.erase i, ((y j).den : ℚ) =
        ∏ j, ((y j).den : ℚ) :=
      Finset.mul_prod_erase _ (fun j => ((y j).den : ℚ)) (Finset.mem_univ i)
    push_cast
    rw [← hp, ← Rat.mul_den_eq_num]
    ring
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  have : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨z, hz, hgcd⟩ := Finset.extract_gcd w Finset.univ_nonempty
  have hg : ((Finset.univ.gcd w : ℤ) : ℚ) ≠ 0 := by
    intro h0
    have h1 : w i₀ = 0 :=
      Finset.gcd_eq_zero_iff.mp (by exact_mod_cast h0) i₀ (Finset.mem_univ _)
    have h2 := hw i₀
    rw [h1, Int.cast_zero] at h2
    exact mul_ne_zero hD hi₀ h2.symm
  refine ⟨((Finset.univ.gcd w : ℤ) : ℚ) / ∏ j, ((y j).den : ℚ), z, div_ne_zero hg hD, hgcd, ?_⟩
  funext i
  have h1 := hw i
  rw [hz i (Finset.mem_univ i)] at h1
  push_cast at h1
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hD]
  linear_combination -h1

private theorem witt_subspace_eq_lem_2532 {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K)
    (hx : x ≠ 0) : relativeLogHeight x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem log_abs_eq_lem_24 {n : ℕ} [Nonempty (Fin n)] (c : ℚ) (z : Fin n → ℤ) (hc : c ≠ 0)
    (hz : Finset.univ.gcd z = 1) :
    affineHeight (c • fun i => (z i : ℚ)) = Real.log (((⨆ i, |z i| : ℤ)) : ℝ) := by
  have h_step_hyp_21172 : (fun i => (z i : ℚ)) ≠ 0 := by
    intro h
    apply one_ne_zero (α := ℤ)
    rw [← hz]
    refine Finset.gcd_eq_zero_iff.mpr fun i _ => ?_
    have := congrFun h i
    simpa using this
  unfold affineHeight
  rw [witt_subspace_eq_lem_2532 _ (smul_ne_zero hc h_step_hyp_21172), Height.mulHeight_smul_eq_mulHeight _ hc,
    Module.finrank_self, Nat.cast_one, div_one,
    show (fun i => (z i : ℚ)) = Int.cast ∘ z from rfl, Rat.mulHeight_eq_max_abs_of_gcd_eq_one hz]

def IsAbsEqZeroPred14 (N : ℕ) : Fin 3 → ℤ := ![1, N, (N : ℤ) ^ 2]

theorem witt_subspace_eq_zero_of_abs_lem (N : ℕ) (hN : 1 ≤ N) (a b c : ℤ) (ha : |a| < N)
    (hb : |b| < N) (h : a + b * N + c * (N : ℤ) ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have val_fld_4070 : (N : ℤ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have ha0 : a = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-(b + c * N), by linear_combination h⟩ ha
  subst ha0
  have h' : b + c * N = 0 := by
    have h2 : (N : ℤ) * (b + c * N) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left val_fld_4070
  have polynomial_rings_eq_lem_496 : b = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-c, by linear_combination h'⟩ hb
  subst polynomial_rings_eq_lem_496
  refine ⟨rfl, rfl, ?_⟩
  have h3 : c * N = 0 := by linear_combination h'
  exact (mul_eq_zero.mp h3).resolve_right val_fld_4070

theorem log_le_lem_300 (N : ℕ) (hN : 1 ≤ N) (y : Fin 3 → ℚ) (hy : y ≠ 0)
    (hyx : y ⬝ᵥ (fun i => (IsAbsEqZeroPred14 N i : ℚ)) = 0) : Real.log N ≤ affineHeight y := by
  obtain ⟨c, z, hc, hz, hyz⟩ := witt_subspace_exists_lem_42 y hy
  subst hyz
  rw [log_abs_eq_lem_24 c z hc hz]
  have hrel : z 0 + z 1 * N + z 2 * (N : ℤ) ^ 2 = 0 := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, IsAbsEqZeroPred14,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at hyx
    push_cast at hyx
    have h1 : c * (((z 0 + z 1 * N + z 2 * (N : ℤ) ^ 2 : ℤ)) : ℚ) = 0 := by
      push_cast
      linear_combination hyx
    exact_mod_cast (mul_eq_zero.mp h1).resolve_left hc
  have hM : ∀ i, |z i| ≤ ⨆ j, |z j| := fun i =>
    le_ciSup (Set.finite_range fun j => |z j|).bddAbove i
  have hNM : (N : ℤ) ≤ ⨆ j, |z j| := by
    refine not_lt.mp fun hlt => ?_
    obtain ⟨h0, h1, h2⟩ := witt_subspace_eq_zero_of_abs_lem N hN (z 0) (z 1) (z 2)
      ((hM 0).trans_lt hlt) ((hM 1).trans_lt hlt) hrel
    have h3 : Finset.univ.gcd z = 0 :=
      Finset.gcd_eq_zero_iff.mpr fun i _ => by fin_cases i <;> assumption
    rw [hz] at h3
    exact one_ne_zero h3
  exact Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hNM)

theorem witt_subspace_le_lem_586 (N : ℕ) (hN : 1 ≤ N) : absDef_380 (IsAbsEqZeroPred14 N) = (N : ℝ) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have prop_fld_854 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hj : |((IsAbsEqZeroPred14 N 2 : ℤ) : ℝ)| = (N : ℝ) ^ 2 := by
    show |((((N : ℤ) ^ 2) : ℤ) : ℝ)| = _
    push_cast
    exact abs_of_nonneg (by positivity)
  refine witt_subspace_eq_of_abs_lem _ _ 2 hj fun i => ?_
  fin_cases i
  · show |(((1 : ℤ)) : ℝ)| ≤ _
    rw [Int.cast_one, abs_one]
    exact hN2
  · show |(((N : ℤ)) : ℝ)| ≤ _
    rw [Int.cast_natCast, Nat.abs_cast]
    exact prop_fld_854
  · exact hj.le

theorem witt_subspace_exists_lem_22 : infPlaceFinPlaceDiscrDef wittSubspaceDef_626 = 1 := by
  unfold infPlaceFinPlaceDiscrDef
  rw [fin_place_eq_zero_lem_4, discr_log_abs_exists_lem]
  norm_num

theorem witt_subspace_ne_zero_lem_236 (A : ℕ) :
    ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
      (∀ y : Fin 3 → ℚ, y ≠ 0 → affineHeight y ≤ A * infPlaceFinPlaceDiscrDef wittSubspaceDef_626 → y ⬝ᵥ x ≠ 0) ∧
      (A : ℝ) * infPlaceFinPlaceDiscrDef wittSubspaceDef_626 < affineHeight x := by
  obtain ⟨N, hN, hB⟩ := log_exp_le_lem_60 ((A : ℝ) * infPlaceFinPlaceDiscrDef wittSubspaceDef_626)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨fun i => (IsAbsEqZeroPred14 N i : ℚ), ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [IsAbsEqZeroPred14] at this
  · intro y hy hyA hyx
    have := log_le_lem_300 N hN y hy hyx
    linarith
  · rw [log_eq_lem_150 (IsAbsEqZeroPred14 N) 0 (by simp [IsAbsEqZeroPred14]), witt_subspace_le_lem_586 N hN]
    exact hB.trans_le (Real.log_le_log (by linarith) (by nlinarith))

end Arithmetic2.Roth.Subspace2
