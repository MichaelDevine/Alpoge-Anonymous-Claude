import Proofs.WittSubspace.ParshinWittSubspaceNs18
import Proofs.CoreArithmetic.WittSubspaceNs2Low

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

def IsFinPlaceLePred4 : Prop := IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ C => ∀ (X : Frame ArtinGaloisStruct462 K) (s N g ν : ℕ) (b : Fin s → ArtinGaloisStruct462)
  (l : FinitePlace F) (W : Finset ℕ) (G : ∀ w, Fin (dim g w) → K), MatrixLinearStruct222 C X b N → genus ArtinGaloisStruct462 K = g → 2 ≤ g →
  (∀ w ∈ W, 2 ≤ w) → l N.factorial = 1 → IsSubmoduleSumIffPred2 C X g l ν G → ∀ v β, WittSubspaceWeightNs2 v l → ⇑v = matrix_linear_le_lem_4 β → CoreArithmeticNs3170 β X b W G ν

def IsFinPlaceLePred : Prop := IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ C => ∀ (X : Frame ArtinGaloisStruct462 K) (s g ν : ℕ) (b : Fin s → ArtinGaloisStruct462)
  (l : FinitePlace F) (W : Finset ℕ) (e G : ∀ w, Fin (dim g w) → K) (v₀ : AbsoluteValue ArtinGaloisStruct462 ℝ) (t κ : ℝ),
  MatrixLinearNs118 X b → genus ArtinGaloisStruct462 K = g → 2 ≤ g → (∀ w ∈ W, 2 ≤ w) → 2 ∈ W → (∀ w ∈ W, ∀ j, C.WittSubspaceNs42 F (e w j)) →
  (∀ w ∈ W, ∀ j, C.WittSubspaceNs42 F (G w j)) → (∀ v β, WittSubspaceWeightNs2 v l → ⇑v = matrix_linear_le_lem_4 β → CoreArithmeticNs3170 β X b W G ν) → IsNonarchimedean v₀ → 0 < t →
  (∀ a : F, v₀ (up a) = l a ^ t) → (∀ w ∈ W, MatrixLinearExpansionNs v₀ X b w (e w) (t * κ)) →
  ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ w i j, l (c₀ w i j) ≤ Real.exp κ) ∧
    ∀ (c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (ρ : F), l ρ < 1 →
      (∀ w ∈ W, ∀ i j, l (c w i j - c₀ w i j) * Real.exp κ ≤ l ρ) → (∀ w ∈ W, (c w).det ≠ 0) ∧
        (∀ v β, WittSubspaceWeightNs2 v l → ⇑v = matrix_linear_le_lem_4 β → CoreArithmeticNs3170 β X b W (matrix_linear_eq_lem_120 e c) ν) ∧ ∀ v, WittSubspaceWeightNs2 v l → ∀ w ∈ W,
          ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) ArtinGaloisStruct462,
            (∀ i j, v (A i j) ≤ v (up ρ)) ∧ ∀ i, matrix_linear_eq_lem_120 e c w i = G w i + ∑ j, A i j • G w j

section

variable {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] {v : AbsoluteValue ArtinGaloisStruct462 ℝ} (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {N : ℕ}
  {e e' : Fin N → K} {t t' : ℕ → ℝ} {X : Frame ArtinGaloisStruct462 K} {s : ℕ} {b : Fin s → ArtinGaloisStruct462}

include core_arithmetic_eq_lem_15176

theorem log_card_sum_le_lem_2 {ι : Type} (s : Finset ι) (a : ι → ArtinGaloisStruct462) {t : ℝ} (ht : 0 ≤ t) (h : ∀ i ∈ s, v (a i) ≤ t) :
    v (∑ i ∈ s, a i) ≤ t :=
  Finset.sum_induction a (fun y => v y ≤ t) (fun a b ha hb => (core_arithmetic_eq_lem_15176 a b).trans (max_le ha hb)) (by simpa) h

theorem sum_prop_lem_2 {r : ℕ} (c : Fin r → ArtinGaloisStruct462) {ψ : K} {φ : Fin r → K} (h₀ : Parshin.ConvexMeasureNs240 v e N t ψ)
    (h : ∀ i, Parshin.ConvexMeasureNs240 v e N t' (φ i)) (hc : ∀ i j, v (c i) * t' j ≤ t j) : Parshin.ConvexMeasureNs240 v e N t (ψ + ∑ i, c i • φ i) := by
  choose a h1 h2 using h
  obtain ⟨a₀, rfl, h3⟩ := h₀
  refine ⟨fun j => a₀ j + ∑ i, c i * a i j, ?_, fun j hj => (core_arithmetic_eq_lem_15176 _ _).trans (max_le (h3 j hj)
    (log_card_sum_le_lem_2 core_arithmetic_eq_lem_15176 _ _ ((v.nonneg _).trans (h3 j hj)) fun i _ => ?_))⟩
  · simp only [h1, add_smul, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
  · rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (h2 i j hj) (v.nonneg _)).trans (hc i j)

theorem matrix_linear_prop_of_lin_indep_matrix_lem {w ν : ℕ} (li : LinearIndependent ArtinGaloisStruct462 e) (n1 : MatrixLinearExpansionNs v X b w e 0) (polynomial_rings_not_lem_24 : MatrixLinearExpansionNs v X b w e' 0)
    {A : Matrix (Fin N) (Fin N) ArtinGaloisStruct462} (he : ∀ i, e' i = e i + ∑ j, A i j • e j) (ht : ∀ j, t j ≤ 1)
    (hA : ∀ i j, v (A i j) ≤ t j) (h_ne_hyp_304 : ∀ j < ν, t j ≤ t' j) {φ : K} (h : Parshin.ConvexMeasureNs240 v e N t φ) : Parshin.ConvexMeasureNs240 v e' ν t' φ := by
  obtain ⟨c, rfl, hc⟩ := h
  obtain ⟨c', h'⟩ := (Submodule.mem_span_range_iff_exists_fun ArtinGaloisStruct462).1
    (show ∑ j, c j • e j ∈ Submodule.span ArtinGaloisStruct462 (.range e') by
      rw [polynomial_rings_not_lem_24.1, ← n1.1]; exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have int : ∀ i, v (c' i) ≤ 1 := fun i => by
    have a1 := (polynomial_rings_not_lem_24.2 c').1
    have a2 := (n1.2 c).2
    rw [Real.exp_zero, one_mul] at a1 a2
    rw [h'] at a1
    exact (le_ciSup (Finite.bddAbove_range fun i => v (c' i)) i).trans (a1.trans (a2.trans
      (Real.iSup_le (fun j => (hc j j.2).trans (ht j)) zero_le_one)))
  have eq : ∀ j, c' j + ∑ i, c' i * A i j = c j := Fintype.linearIndependent_iffₛ.1 li _ _ (by
    rw [← h']
    simp only [he, smul_add, add_smul, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm])
  refine ⟨c', h'.symm, fun j hj => le_trans ?_ (h_ne_hyp_304 j hj)⟩
  rw [eq_sub_of_add_eq (eq j), sub_eq_add_neg]
  refine (core_arithmetic_eq_lem_15176 _ _).trans (max_le (hc j j.2) ?_)
  rw [v.map_neg]
  refine log_card_sum_le_lem_2 core_arithmetic_eq_lem_15176 _ _ ((v.nonneg _).trans (hc j j.2)) fun i _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (int i)).trans (hA i j)

theorem matrix_linear_prop_of_lin_indep_matrix_lem_2 {g n₀ n₁ ν T : ℕ} {G G' : ∀ w, Fin (dim g w) → K} {q : ArtinGaloisStruct462} {m : ℕ → ℕ} (hq : v q ≤ 1)
    (hm : ∀ j, m j ≤ T + 1) (li : LinearIndependent ArtinGaloisStruct462 (G (2 * n₀ + n₁ + 1)))
    (n1 : MatrixLinearExpansionNs v X b (2 * n₀ + n₁ + 1) (G (2 * n₀ + n₁ + 1)) 0)
    (polynomial_rings_not_lem_24 : MatrixLinearExpansionNs v X b (2 * n₀ + n₁ + 1) (G' (2 * n₀ + n₁ + 1)) 0)
    (hA : ∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) ArtinGaloisStruct462,
      (∀ i j, v (A i j) ≤ v q ^ (T + 1)) ∧ ∀ i, G' w i = G w i + ∑ j, A i j • G w j)
    (h : IsMatrixLinearPropPred40 v X n₀ n₁ G q ν m) : MatrixLinearReductionNs v X n₀ n₁ G' q ν m 0 := by
  have q0 := v.nonneg q
  have witt_subspace_eq_lem_336 : ∀ k, v q ^ k ≤ 1 := fun k => pow_le_one₀ q0 hq
  have core_arithmetic_exists_lem_182 : v q ^ (T + 1) ≤ v q := by simpa using pow_le_pow_of_le_one q0 hq (Nat.le_add_left 1 T)
  have lin : ∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, ∀ (t t' : ℕ → ℝ) (f : K →ₗ[ArtinGaloisStruct462] K) i, (∀ j, 0 ≤ t' j ∧ v q ^ (T + 1) * t' j ≤ t j) →
      Parshin.ConvexMeasureNs240 v (G (2 * n₀ + n₁ + 1)) _ t (f (G w i)) → (∀ j, Parshin.ConvexMeasureNs240 v (G (2 * n₀ + n₁ + 1)) _ t' (f (G w j))) →
        Parshin.ConvexMeasureNs240 v (G (2 * n₀ + n₁ + 1)) (dim g (2 * n₀ + n₁ + 1)) t (f (G' w i)) := fun w hw t t' f i ht h1 h2 => by
    obtain ⟨A, a1, a2⟩ := hA w hw
    simp only [a2, map_add, map_sum, map_smul]
    exact sum_prop_lem_2 core_arithmetic_eq_lem_15176 _ h1 h2 fun k j => (mul_le_mul_of_nonneg_right (a1 i k) (ht j).1).trans (ht j).2
  have tensor_liouville_prop_lem_228 := fun w hw (t : ℕ → ℝ) (ht : ∀ j, 0 ≤ t j) f i h =>
    lin w hw t t f i (fun j => ⟨ht j, mul_le_of_le_one_left (ht j) (witt_subspace_eq_lem_336 _)⟩) (h i) h
  obtain ⟨A, a1, a2⟩ := hA (2 * n₀ + n₁ + 1) (by simp [convex_measure_le_of_zmod_lem])
  refine ⟨fun i i' l => ?_, fun i l hi => ?_⟩
  · have t0 : ∀ j, 0 ≤ if j < ν then v q ^ m j else 1 := fun j => by split_ifs <;> positivity
    refine matrix_linear_prop_of_lin_indep_matrix_lem core_arithmetic_eq_lem_15176 li n1 polynomial_rings_not_lem_24 a2 (t := fun j => if j < ν then v q ^ m j else 1)
      (fun j => by split_ifs <;> simp [witt_subspace_eq_lem_336]) (fun i j => (a1 i j).trans ?_) (fun j hj => by simp [hj]) ?_
    · split_ifs
      exacts [pow_le_pow_of_le_one q0 hq (hm j), witt_subspace_eq_lem_336 _]
    refine tensor_liouville_prop_lem_228 n₁ (by simp [convex_measure_le_of_zmod_lem]) _ t0 (.mulLeft ArtinGaloisStruct462 _) l fun l => ?_
    refine tensor_liouville_prop_lem_228 n₀ (by simp [convex_measure_le_of_zmod_lem]) _ t0 (.mulRight ArtinGaloisStruct462 (G n₁ l) ∘ₗ
      (.mulLeft ArtinGaloisStruct462 (G' n₀ i) ∘ₗ X.D - .mulRight ArtinGaloisStruct462 (X.D (G' n₀ i)))) i' fun i' => ?_
    exact tensor_liouville_prop_lem_228 n₀ (by simp [convex_measure_le_of_zmod_lem]) _ t0 (.mulRight ArtinGaloisStruct462 (G n₁ l) ∘ₗ
      (.mulRight ArtinGaloisStruct462 (X.D (G n₀ i')) - .mulLeft ArtinGaloisStruct462 (G n₀ i') ∘ₗ X.D)) i fun i => h.wr i i' l
  · have t1 : ∀ (p : Prop) [Decidable p], v q ≤ (if p then v q else 1) ∧ (if p then v q else 1) ≤ 1 := fun p _ => by
      split_ifs <;> simp [hq]
    refine matrix_linear_prop_of_lin_indep_matrix_lem core_arithmetic_eq_lem_15176 li n1 polynomial_rings_not_lem_24 a2 (t := fun j => if ν ≤ i ∧ j < ν then v q else 1) (fun j => (t1 _).2)
      (fun i j => (a1 i j).trans (core_arithmetic_exists_lem_182.trans (t1 _).1)) (fun j hj => by simp [hi, hj]) ?_
    refine tensor_liouville_prop_lem_228 _ (by simp [convex_measure_le_of_zmod_lem]) _ (fun j => q0.trans (t1 _).1) (.mulLeft ArtinGaloisStruct462 _) l fun l => ?_
    exact lin 2 (by simp [convex_measure_le_of_zmod_lem]) _ (fun _ => 1) (.mulRight ArtinGaloisStruct462 (G _ l)) i
      (fun j => ⟨zero_le_one, (mul_one _).trans_le (core_arithmetic_exists_lem_182.trans (t1 _).1)⟩) (h.sq i l)
      fun i => (h.sq i l).imp fun c h => ⟨h.1, fun j hj => (h.2 j hj).trans (t1 _).2⟩

end

theorem matrix_linear_prop_lem_2556 (hPL : WittSubspaceNs188) (prop_fld_480 : IsContMatrixAbsExistsPred2) (h_finrank_le_hyp_28 : IsValLePred20) (h_step_hyp_31214 : IsValAbsExistsPred8) (hW : MatrixLinearNs758) (hO : IsLinIndepSubmoduleSumExistsPred) :
    IsFinPlaceLePred4 := by
  intro F K _ _ _ _ _ _ n C X s N g ν b l W G hP hgen hg val_fld_2744 h_log_ne_zero_hyp ⟨T, h1, h2⟩ v β hA core_arithmetic_eq_lem_15176
  obtain ⟨P⟩ := hPL.IsDisjointAbsPrimeEventuallyPred F
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem X ≤ N := by have := hP.le; omega
  have h_ne_zero_hyp_1262 : ∀ x, v x = (β x : ℝ) := fun x => congrFun core_arithmetic_eq_lem_15176 x
  have h_card_hyp_180 : v (N.factorial : ArtinGaloisStruct462) = 1 := hA.witt_subspace_eq_lem_4 h_log_ne_zero_hyp
  have h_le_hyp_9822 : β (N.factorial : ArtinGaloisStruct462) = 1 := by
    have := h_card_hyp_180; rw [h_ne_zero_hyp_1262] at this; exact_mod_cast this
  have hvp : v (P.p l : ArtinGaloisStruct462) < 1 := hA.witt_subspace_lt_lem_6 (P.lt l)
  have h_step_hyp_47598 : β (P.p l : ArtinGaloisStruct462) < 1 := by
    have := hvp; rw [h_ne_zero_hyp_1262] at this; exact_mod_cast this
  have hp0 : P.p l ≠ 0 := (P.prime l).ne_zero
  obtain ⟨hCA, hCB⟩ := h2 v (fun a => hA.matrix_linear_le_lem_42 a)
  have matrix_linear_eq_lem_10600 : ∀ c, ∀ ρ > 0, ∀ μ, ArtinGaloisNs88 β X.x c ρ μ → ∃ θ : K, θ ≠ 0 ∧ (μ θ : ℝ) * ρ ≤ 1 ∧
      (∀ w ≥ 2, ∀ j, μ (G w j / θ ^ w) ≤ 1) ∧ ({φ ∈ μ.valuationSubring | C.WittSubspaceNs42 F φ} ∉ T →
        (∀ w ≥ 2, ∀ j, ∃ a, μ (G w j / θ ^ w - algebraMap ArtinGaloisStruct462 K a) < 1) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → (μ (G 2 j) : ℝ) * ρ ^ 2 < 1) := by
    intro c ρ hρ μ hD
    obtain ⟨hL, -, hS⟩ := h_finrank_le_hyp_28 K X s b hP.branch v β N core_arithmetic_eq_lem_15176 IsPolyCoeffNatDegLePred6 c ρ hρ μ hD
    obtain ⟨θ, h_ne_zero_hyp_2022, h_mem_hyp_1158, h_le_hyp_9408, h_step_hyp_27948⟩ := hCB _ hL
    have hE := μ.isEquiv_valuation_valuationSubring
    refine ⟨θ, h_ne_zero_hyp_2022, ?_, fun w hw j => h_le_hyp_9408 w hw j, fun hT => ?_⟩
    · have := (hS 1 θ).1 h_mem_hyp_1158
      rwa [h_card_hyp_180, one_pow, one_mul, pow_one] at this
    · obtain ⟨h3, h4⟩ := h_step_hyp_27948 hT
      refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
      · obtain ⟨a, ha⟩ := h3 w hw j
        exact ⟨a, hE.lt_one_iff_lt_one.2 ((ValuationSubring.mem_nonunits_iff _).1 ha)⟩
      · have := (hS 2 (G 2 j)).2 (h4 j hj)
        rwa [h_card_hyp_180, one_pow, one_mul] at this
  refine ⟨fun w hw => ?_, fun w hw j c ρ hρ μ hD => ?_, fun i => ?_⟩
  · have core_arithmetic_exists_lem_718 := val_fld_2744 w hw
    rw [← core_arithmetic_eq_lem_15176]
    refine hO K X s b hP.branch v β N w _ (P.p l) (G w) core_arithmetic_eq_lem_15176 IsPolyCoeffNatDegLePred6 h_card_hyp_180 hp0 hvp (by omega)
      (((prop_fld_480 K X).1 g w hgen hg core_arithmetic_exists_lem_718).2 _ (h1 w core_arithmetic_exists_lem_718).1) (h1 w core_arithmetic_exists_lem_718).1 (fun j c ρ hρ μ hD => ?_) (hCA w core_arithmetic_exists_lem_718)
    obtain ⟨θ, h_ne_zero_hyp_2022, h_le_hyp_10488, h_le_hyp_9408, -⟩ := matrix_linear_eq_lem_10600 c ρ hρ μ hD
    exact CoreArithmeticNs1280.low h_ne_zero_hyp_2022 hρ h_le_hyp_10488 (h_le_hyp_9408 w core_arithmetic_exists_lem_718 j)
  · obtain ⟨θ, h_ne_zero_hyp_2022, h_le_hyp_10488, h_le_hyp_9408, -⟩ := matrix_linear_eq_lem_10600 c ρ hρ μ hD
    exact CoreArithmeticNs1280.low h_ne_zero_hyp_2022 hρ h_le_hyp_10488 (h_le_hyp_9408 w (val_fld_2744 w hw) j)
  · have hR := h_step_hyp_31214 F K n C X s N b β (P.p l) T i hP hp0 h_step_hyp_47598
    refine ⟨hR.toFinset, fun ρ hρ h_step_hyp_4080 μ hD => ?_⟩
    have hT : {φ ∈ μ.valuationSubring | C.WittSubspaceNs42 F φ} ∉ T := fun h => h_step_hyp_4080 (hR.mem_toFinset.2 ⟨hρ, μ, hD, h⟩)
    obtain ⟨θ, h_ne_zero_hyp_2022, h_le_hyp_10488, h_le_hyp_9408, h_step_hyp_27948⟩ := matrix_linear_eq_lem_10600 (b i) ρ hρ μ hD
    obtain ⟨h3, h4⟩ := h_step_hyp_27948 hT
    refine ⟨fun w hw j j' => ?_, h4⟩
    have core_arithmetic_exists_lem_718 := val_fld_2744 w hw
    obtain ⟨a, ha⟩ := h3 w core_arithmetic_exists_lem_718 j
    obtain ⟨a', ha'⟩ := h3 w core_arithmetic_exists_lem_718 j'
    exact hW K X s b hP.branch β N w IsPolyCoeffNatDegLePred6 h_le_hyp_9822 (b i) ρ hρ μ hD θ (G w j) (G w j') a a' h_ne_zero_hyp_2022 h_le_hyp_10488
      (h_le_hyp_9408 w core_arithmetic_exists_lem_718 j) (h_le_hyp_9408 w core_arithmetic_exists_lem_718 j') ha ha'

theorem matrix_linear_eq_lem_11150 (T : Val.CoreArithmeticNs134) (hR : IsLinIndepSumEqZeroPred) (hF : IsContMatrixAbsExistsPred2) (hM : IsMatrixSumExistsPred18) : IsFinPlaceLePred := by
  intro F K _ _ _ _ _ _ n C X s g ν b l W e G v₀ t κ hP hg h2 hW h_eq_hyp_4844 he CoreArithmeticNs3954 G2 core_arithmetic_eq_lem_15176 ht h_step_hyp_914 hn
  have a₀ : WittSubspaceWeightNs2 v₀ l := ⟨core_arithmetic_eq_lem_15176, t, ht, h_step_hyp_914⟩
  obtain ⟨β₀, hβ₀⟩ := T.val_fld_5240 ArtinGaloisStruct462 v₀ (abs_sum_le_lem_98 core_arithmetic_eq_lem_15176)
  have li := fun w hw => ((hF K X).1 g w hg h2 (hW w hw)).2
  have co : ∀ w ∈ W, ∀ (f f' : Fin (dim g w) → K) (δ δ' : ℝ), δ + δ' = t * κ → MatrixLinearExpansionNs v₀ X b w f δ →
      MatrixLinearExpansionNs v₀ X b w f' δ' → (∀ j, C.WittSubspaceNs42 F (f j)) → (∀ j, C.WittSubspaceNs42 F (f' j)) →
      ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
        ∀ i, f' i = ∑ j, up (c i j) • f j := by
    intro w hw f f' δ δ' hδ n1 polynomial_rings_not_lem_24 r1 r2
    have : ∀ i, ∃ c : Fin (dim g w) → F, (∀ j, l (c j) ≤ Real.exp κ) ∧ f' i = ∑ j, up (c j) • f j := fun i => by
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ArtinGaloisStruct462).1
        (show f' i ∈ Submodule.span ArtinGaloisStruct462 (.range f) by rw [n1.1, ← polynomial_rings_not_lem_24.1]; exact Submodule.subset_span ⟨i, rfl⟩)
      choose c hc using (hR F K n C).2.1 _ f a (li w hw f n1.1) r1 (ha ▸ r2 i)
      refine ⟨c, fun j => ?_, by simp only [hc, ha]⟩
      have mvpoly_poly_eq_lem_1986 := (le_ciSup (Finite.bddAbove_range fun j => v₀ (a j)) j).trans (n1.2 a).1
      have polynomial_rings_eq_lem_4406 := (polynomial_rings_not_lem_24.2 (Pi.single i 1)).2
      rw [show ∑ j, (Pi.single i 1 : _ → ArtinGaloisStruct462) j • f' j = f' i by simp [Pi.single_apply]] at polynomial_rings_eq_lem_4406
      rw [ha] at mvpoly_poly_eq_lem_1986
      rw [← Real.rpow_le_rpow_iff (apply_nonneg _ _) (Real.exp_pos _).le ht, ← h_step_hyp_914, hc, ← Real.exp_mul, mul_comm, ← hδ,
        Real.exp_add]
      exact mvpoly_poly_eq_lem_1986.trans (mul_le_mul_of_nonneg_left (polynomial_rings_eq_lem_4406.trans (mul_le_of_le_one_right (Real.exp_pos _).le
        (witt_subspace_le_lem_506 v₀ i))) (Real.exp_pos _).le)
    choose c h1 h2 using this
    exact ⟨c, h1, h2⟩
  have h_le_hyp_672 : ∀ w ∈ W, MatrixLinearExpansionNs v₀ X b w (G w) 0 := fun w hw => hβ₀ ▸ (G2 v₀ β₀ a₀ hβ₀).sum_ne_zero_of_abs_lem w hw
  have : ∀ w, ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
      (w ∈ W → ∀ i, G w i = ∑ j, up (c i j) • e w j) := fun w => by
    by_cases hw : w ∈ W
    · exact (co w hw _ _ _ 0 (add_zero _) (hn w hw) (h_le_hyp_672 w hw) (he w hw) (CoreArithmeticNs3954 w hw)).imp fun c h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, fun i j => by simpa using (Real.exp_pos _).le, fun h => absurd h hw⟩
  choose c₀ h₀ h₁ using this
  refine ⟨c₀, h₀, fun c ρ hρ hc => ?_⟩
  have mat : ∀ v, WittSubspaceWeightNs2 v l → ∀ w ∈ W, ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) ArtinGaloisStruct462,
      (∀ i j, v (A i j) ≤ v (up ρ)) ∧ ∀ i, matrix_linear_eq_lem_120 e c w i = G w i + ∑ j, A i j • G w j := fun v core_arithmetic_eq_lem_15176 w hw => by
    obtain ⟨c', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := co w hw _ _ 0 _ (zero_add _) (h_le_hyp_672 w hw) (hn w hw) (CoreArithmeticNs3954 w hw) (he w hw)
    refine ⟨fun i k => ∑ j, up ((c w i j - c₀ w i j) * c' j k), fun i k => log_card_sum_le_lem_2 core_arithmetic_eq_lem_15176.1 _ _ (v.nonneg _) fun j _ => ?_,
      fun i => ?_⟩
    · rw [core_arithmetic_eq_lem_15176.val_iff_lem, map_mul]
      exact (mul_le_mul_of_nonneg_left (mvpoly_poly_eq_lem_1986 j k) (apply_nonneg _ _)).trans (hc w hw i j)
    · simp only [Finset.sum_smul, map_mul, mul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, ← polynomial_rings_eq_lem_4406]
      rw [h₁ w hw i, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← add_smul, ← map_add, add_sub_cancel]
  have good : ∀ v β, WittSubspaceWeightNs2 v l → ⇑v = matrix_linear_le_lem_4 β → CoreArithmeticNs3170 β X b W (matrix_linear_eq_lem_120 e c) ν := fun v β core_arithmetic_eq_lem_15176 hβ =>
    hM K X s b hP β W g ν G _ h_eq_hyp_4844 (G2 v β core_arithmetic_eq_lem_15176 hβ) fun w hw => (mat v core_arithmetic_eq_lem_15176 w hw).imp fun A h => ⟨fun i j => by
      have := (h.1 i j).trans_lt ((core_arithmetic_eq_lem_15176.val_lt_of_irred_lem ρ).2 hρ)
      rw [hβ] at this
      exact_mod_cast this, h.2⟩
  refine ⟨fun w hw h => ?_, good, mat⟩
  obtain ⟨a, a0, a1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  refine a0 (funext fun i => (map_eq_zero (algebraMap F ArtinGaloisStruct462)).1 (Fintype.linearIndependent_iff.1
    (li w hw _ ((good v₀ β₀ a₀ hβ₀).sum_ne_zero_of_abs_lem w hw).1) (fun i => up (a i)) ?_ i))
  simp only [Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_smul, ← map_sum, show ∑ i, a i * c w i j = 0 from congrFun a1 j, map_zero, zero_smul]

end Arithmetic2.Parshin.WittSubspaceNs2
