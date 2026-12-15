module
public import Proofs.MatrixLinear.SharpFormLogHeightSubmodule

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Matrix Height Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664
open Fintype (card)

private lemma matrix_linear_le_of_submodule_lem_34 {ν : Type} [Fintype ν] {W : Submodule ℚ (ν → ℚ)} {b : ℝ}
    (hW : IsLinIndepSubmoduleMatrixExistsPred2 W b) : 0 ≤ b := by
  obtain ⟨m, B, -, -, hB⟩ := hW
  exact le_trans (by unfold logHeightSubmoduleDetDef; exact logHeight_nonneg _) hB

private lemma matrix_linear_prop_of_submodule_lem_106 {ν : Type} [Fintype ν] {W : Submodule ℚ (ν → ℚ)} {b b' : ℝ}
    (hW : IsLinIndepSubmoduleMatrixExistsPred2 W b) (hb : b ≤ b') : IsLinIndepSubmoduleMatrixExistsPred2 W b' := by
  obtain ⟨m, B, h1, h2, h3⟩ := hW
  exact ⟨m, B, h1, h2, h3.trans hb⟩

private lemma submodule_prop_lem_22 {ν : Type} [Fintype ν] {b : ℝ} (hb : 0 ≤ b) :
    IsLinIndepSubmoduleMatrixExistsPred2 (⊥ : Submodule ℚ (ν → ℚ)) b := by
  refine ⟨0, 0, linearIndependent_empty_type, ?_, ?_⟩
  · simp [Set.range_eq_empty]
  · unfold logHeightSubmoduleDetDef
    rw [logHeight_eq_zero_of_subsingleton]
    exact hb

private lemma matrix_linear_eq_lem_13408 (𝒢 : Germ ℚ) {κ ν : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) :
    𝒢.IsSubmoduleAbsExistsPred70 v Ψ 0 = ⊥ := by
  unfold Germ.IsSubmoduleAbsExistsPred70
  simp

private lemma matrix_linear_le_lem_1578 (𝒢 : Germ ℚ) {κ ν : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K)
    {i j : ℕ} (hij : i ≤ j) : 𝒢.IsSubmoduleAbsExistsPred70 v Ψ i ≤ 𝒢.IsSubmoduleAbsExistsPred70 v Ψ j := by
  unfold Germ.IsSubmoduleAbsExistsPred70
  apply Submodule.span_mono
  rintro x ⟨ℓ, hℓ, rfl⟩
  exact ⟨ℓ, lt_of_lt_of_le hℓ hij, rfl⟩

private lemma matrix_linear_mem_lem_2712 (𝒢 : Germ ℚ) {κ ν : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (Ψ : ν → 𝒢.K) : 𝒢.z.val ∘ Ψ ∈ 𝒢.IsSubmoduleAbsExistsPred70 v Ψ 1 :=
  Submodule.subset_span ⟨[], by simp, rfl⟩

private lemma matrix_linear_prop_lem_2456 (𝒢 : Germ ℚ) {ι ι' κ ν : Type} [Fintype ν] (g : ι → 𝒢.K)
    (F : ι' → 𝒢.K) (e : ι → ι') (he : ∀ k, F (e k) = g k) (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (Ψ : ν → 𝒢.K) (j : ℕ) (hg : 𝒢.IsMatrixAbsSumExistsPred2 g v Ψ j) : 𝒢.IsMatrixAbsSumExistsPred2 F v Ψ j := by
  intro w
  obtain ⟨m, b, Q, h1, h2, h3, h4, h5⟩ := hg w
  refine ⟨m, b, Q, h1, h2, h3, fun i l => ?_, h5⟩
  obtain ⟨k, c, hk, hw⟩ := h4 i l
  exact ⟨e k, c, by rw [he]; exact hk, by rw [he]; exact hw⟩

private lemma finrank_exists_of_submodule_lem_16 {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (O : ℕ → Submodule ℚ V) (hmono : ∀ i j, i ≤ j → O i ≤ O j) (h1 : O 1 ≠ ⊥) :
    ∃ j, 1 ≤ j ∧ j ≤ Module.finrank ℚ V ∧ O j = O (j + 1) := by
  by_contra hno
  push Not at hno
  have key : ∀ t, t ≤ Module.finrank ℚ V → t + 1 ≤ Module.finrank ℚ (O (t + 1)) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact Nat.pos_of_ne_zero fun h => h1 (Submodule.finrank_eq_zero.mp h)
    | succ t ih =>
      intro ht
      have hlt : O (t + 1) < O (t + 1 + 1) :=
        lt_of_le_of_ne (hmono _ _ (by omega)) (hno (t + 1) (by omega) ht)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have := ih (by omega)
      omega
  have := key _ le_rfl
  have := Submodule.finrank_le (O (Module.finrank ℚ V + 1))
  omega

private lemma log_abs_le_lem_174 (A : ℕ) (hA : 4 ≤ A) : 4 * A + 8 ≤ 2 ^ (A + 1) := by
  induction A, hA using Nat.le_induction with
  | base => norm_num
  | succ A hA ih =>
    rw [pow_succ]
    linarith

private lemma matrix_linear_lt_of_log_lem (A L' X : ℕ) (J : ℝ) (hA : 4 ≤ A) (h_le_hyp_11758 : A ≤ L') (hX : 2 ≤ X)
    (matrix_eq_zero_lem_168 : ((2 ^ size L' : ℕ) : ℝ) * Real.log X ≤ J) : 100 * (A : ℝ) ^ 4 < J := by
  have h1 : A < 2 ^ A := Nat.lt_two_pow_self
  have h2 : 4 * A + 8 ≤ 2 ^ (A + 1) := log_abs_le_lem_174 A hA
  have h3 : 2 ^ (A + 1) ≤ 2 ^ 2 ^ A := Nat.pow_le_pow_right (by norm_num) h1
  have h4 : 2 ^ 2 ^ A ≤ size L' := by
    unfold size
    exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h_le_hyp_11758)
  have h5 : 200 * A ^ 4 ≤ 2 ^ size L' := by
    calc 200 * A ^ 4 ≤ 2 ^ 8 * (2 ^ A) ^ 4 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h1.le 4)
      _ = 2 ^ (4 * A + 8) := by ring
      _ ≤ 2 ^ size L' := Nat.pow_le_pow_right (by norm_num) (le_trans h2 (h3.trans h4))
  have h_log_eq_hyp_6 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h_log_le_hyp_386 : Real.log 2 ≤ Real.log X :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have core_arithmetic_eq_lem_23628 : 200 * (A : ℝ) ^ 4 ≤ ((2 ^ size L' : ℕ) : ℝ) := by exact_mod_cast h5
  have h_ne_zero_hyp_1938 : (0 : ℝ) < A := by
    have : (4 : ℝ) ≤ A := by exact_mod_cast hA
    linarith
  have h7 : 200 * (A : ℝ) ^ 4 * Real.log X ≤ J :=
    le_trans (mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_23628 (by linarith)) matrix_eq_zero_lem_168
  have h_dvd_hyp_98 : 100 * (A : ℝ) ^ 4 < 200 * A ^ 4 * Real.log X := by nlinarith [pow_pos h_ne_zero_hyp_1938 4]
  linarith

private lemma polynomial_rings_le_lem_198 (A n h k r : ℕ) (J : ℝ) (hA : 16 ≤ A) (hn : 2 ≤ n) (hnA : n ≤ A) (hh : h ≤ A)
    (core_arithmetic_exists_lem_758 : 0 < k) (hk : k ≤ A) (hr : r ≤ A) (matrix_eq_zero_lem_168 : 100 * (A : ℝ) ^ 4 < J) :
    0 ≤ Real.log n + r * Real.log 12 ∧
      (k : ℝ) * ((2 * h * k + 1) * (Real.log n + r * Real.log 12) + 2 * n) < J ∧
      3 * (n : ℝ) ^ 2 ≤ J ∧ Real.log n + r * Real.log 12 < J / k := by
  have h_step_hyp_11562 : (16 : ℝ) ≤ A := by exact_mod_cast hA
  have hnR : (n : ℝ) ≤ A := by exact_mod_cast hnA
  have h_le_hyp_9254 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h_step_hyp_11556 : (h : ℝ) ≤ A := by exact_mod_cast hh
  have h_le_hyp_14672 : (k : ℝ) ≤ A := by exact_mod_cast hk
  have hrR : (r : ℝ) ≤ A := by exact_mod_cast hr
  have h_lt_hyp_660 : (0 : ℝ) < k := by exact_mod_cast core_arithmetic_exists_lem_758
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ A := by linarith
  have h_card_le_hyp_258 : Real.log n ≤ n := Real.log_le_self (Nat.cast_nonneg _)
  have h_log_le_hyp_1000 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have h_log_le_hyp_244 : Real.log 12 ≤ 12 := Real.log_le_self (by norm_num)
  have h_log_le_hyp_416 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  generalize hS : Real.log n + r * Real.log 12 = S
  have hS0 : 0 ≤ S := hS ▸ add_nonneg h_log_le_hyp_1000 (mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_416)
  have hSA : S ≤ 13 * A := by
    have := mul_le_mul hrR h_log_le_hyp_244 h_log_le_hyp_416 h_ne_zero_hyp_1368
    linarith
  have hA2 : (A : ℝ) ^ 2 ≤ A ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have val_fld_5760 : (0 : ℝ) ≤ A ^ 4 := by positivity
  have h_eq_hyp_322 : (k : ℝ) * ((2 * h * k + 1) * S + 2 * n) < J := by
    have e0 : (h : ℝ) * k ≤ A * A := mul_le_mul h_step_hyp_11556 h_le_hyp_14672 (Nat.cast_nonneg _) h_ne_zero_hyp_1368
    have e1 : (2 * h * k + 1 : ℝ) ≤ 2 * A * A + 1 := by linarith only [e0]
    have e2 : (2 * h * k + 1 : ℝ) * S ≤ (2 * A * A + 1) * (13 * A) :=
      mul_le_mul e1 hSA hS0 (by positivity)
    have matrix_linear_eq_lem_9940 : (k : ℝ) * ((2 * h * k + 1) * S + 2 * n) ≤ A * ((2 * A * A + 1) * (13 * A) + 2 * A) :=
      mul_le_mul h_le_hyp_14672 (by linarith only [e2, hnR]) (by positivity) h_ne_zero_hyp_1368
    have matrix_linear_eq_lem_662 : (A : ℝ) * ((2 * A * A + 1) * (13 * A) + 2 * A) = 26 * A ^ 4 + 15 * A ^ 2 := by ring
    linarith only [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, hA2, val_fld_5760, matrix_eq_zero_lem_168]
  refine ⟨hS0, h_eq_hyp_322, ?_, ?_⟩
  · have : (n : ℝ) ^ 2 ≤ (A : ℝ) ^ 2 := by gcongr
    linarith only [this, hA2, val_fld_5760, matrix_eq_zero_lem_168]
  · rw [lt_div_iff₀ h_lt_hyp_660]
    have matrix_linear_eq_lem_8308 : (k : ℝ) * S ≤ k * ((2 * h * k + 1) * S + 2 * n) := by
      apply mul_le_mul_of_nonneg_left _ h_lt_hyp_660.le
      have : 0 ≤ (2 * h * k : ℝ) * S := by positivity
      linarith only [this, h_le_hyp_9254]
    linarith only [matrix_linear_eq_lem_8308, h_eq_hyp_322]

theorem matrix_linear_eq_lem_8714 : IsMatrixLinearEqPred1376 := by
  intro hD h_step_hyp_21180 hIB val_fld_4704 h_step_hyp_53534 hSR 𝒢 a a' k h j₀ X L r J ι ν _ _ f v Ψ hk hka ha' prop_fld_236 hhk h_eq_hyp_3882 primeDef_116
    h_step_hyp_46974 hli hcomm h_step_hyp_33532 h_step_hyp_6800
  classical
  obtain ⟨hsA, h_le_hyp_11758, h_le_hyp_4022, hX2, -⟩ := id h_eq_hyp_3882
  obtain ⟨h_eventually_hyp_224, hDL⟩ := (h_step_hyp_21180 ℚ 𝒢 a' X L).2.2.2.2.2.2 _ _ h_eq_hyp_3882
  have h_le_hyp_12486 : 1 ≤ j₀ := by omega
  have deriv_coeff_nat_deg_le_lem_6 : 1 ≤ j₀ ^ r := Nat.one_le_pow _ _ h_le_hyp_12486
  have hn2 : 2 ≤ card ν := by omega
  have h_le_hyp_11416 : 1 ≤ card ν ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hnA : card ν ≤ a' := h_step_hyp_33532.1
  have h_norm_lt_hyp_22 : 16 * (h + 1) ≤ 16 * card ν ^ 6 * (h + 1) := by
    calc 16 * (h + 1) = 16 * 1 * (h + 1) := by ring
      _ ≤ 16 * card ν ^ 6 * (h + 1) := by gcongr
  have abelianHeightsDef_168 : h ≤ a' := by omega
  have h_step_hyp_62032 : k ≤ a' := by omega
  have h_le_hyp_6250 : 16 ≤ a' := by omega
  have hnn : card ν ≤ card ν ^ 6 := by
    calc card ν = card ν ^ 1 := (pow_one _).symm
      _ ≤ card ν ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have core_arithmetic_eq_lem_23628 : 16 * card ν ^ 6 ≤ 16 * card ν ^ 6 * (h + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hnlt : card ν < a' := by omega
  have h_le_hyp_4648 : 4 * card ν ^ 4 ≤ a' := by
    have : card ν ^ 4 ≤ card ν ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have h_le_hyp_3174 : r ≤ a' := by
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    have := primeDef_116.1.1
    omega
  have h_tendsto_hyp_12 : ∀ i ≤ 6, sumDef_256 a' i ≤ sumDef_256 a' 6 := fun i hi => by
    unfold sumDef_256
    exact Nat.pow_le_pow_right (by omega) hi
  have h_le_hyp_8426 : sumDef_256 a' 5 + sumDef_256 a' 2 ≤ sumDef_256 a' 6 := by
    unfold sumDef_256
    generalize hB' : 1000 * (a' + 1) = B
    have hB : 2 ≤ B := by omega
    have h_le_hyp_6742 : B ^ 2 ≤ B ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    calc B ^ 5 + B ^ 2 ≤ B ^ 5 * 2 := by omega
      _ ≤ B ^ 5 * B := Nat.mul_le_mul_left _ hB
      _ = B ^ 6 := (pow_succ B 5).symm
  have ready : ∀ c k₁, c + sumDef_256 a' k₁ ≤ sumDef_256 a' 6 → 𝒢.SchemesCurvesNs180 a' X (L + c) k₁ := fun c k₁ hc =>
    (hDL a' (L + c) (L + c) hsA (by omega) (by omega)).2.1 k₁ (by omega)
  have h_eq_hyp_6070 : 100 * (a' : ℝ) ^ 4 < J :=
    matrix_linear_lt_of_log_lem a' (L + sumDef_256 a' 6) X J (by omega) (by omega) hX2 h_eventually_hyp_224
  clear h_eventually_hyp_224
  have h_step_hyp_51218 : 𝒢.SchemesCurvesNs180 a' X L 5 := by simpa using ready 0 5 (by simpa using h_tendsto_hyp_12 5 (by norm_num))
  have h_step_hyp_53540 : 𝒢.SchemesCurvesNs180 a' X L 4 := by simpa using ready 0 4 (by simpa using h_tendsto_hyp_12 4 (by norm_num))
  have h_step_hyp_57494 : 𝒢.SchemesCurvesNs180 a' X (L + sumDef_256 a' 5) 2 := ready _ 2 h_le_hyp_8426
  have h_le_hyp_15340 : sumDef_256 a' 5 ≤ sumDef_256 a' 6 := h_tendsto_hyp_12 5 (by norm_num)
  clear hDL h_tendsto_hyp_12 h_le_hyp_8426 ready
  have h_le_hyp_10992 : ∀ L₀ L₁ g, L₀ ≤ L₁ → 𝒢.MatrixLinearNs2330 X L₀ g → 𝒢.MatrixLinearNs2330 X L₁ g := fun L₀ L₁ g hL hg =>
    (h_step_hyp_21180 ℚ 𝒢 a' X L₀).1 X L₁ g (by omega) le_rfl hL hg
  have h_step_hyp_31316 : ∀ l, 𝒢.MatrixLinearNs2330 X L (Ψ l) := fun l => (h_step_hyp_33532.2 l).1
  have h_le_hyp_15188 := (hIB 𝒢 a' X L (card ν + 1) (Fin r) ν v Ψ h_step_hyp_53540 hnA (by omega) h_step_hyp_46974 h_step_hyp_31316).1
  have : Nonempty ν := Fintype.card_pos_iff.mp (by omega)
  have h_eq_hyp_3550 : 𝒢.z.val ∘ Ψ ≠ 0 := fun h0 =>
    (h_step_hyp_33532.2 (Classical.arbitrary ν)).2 (congrFun h0 (Classical.arbitrary ν))
  obtain ⟨hS0, h_eq_hyp_322, h_step_hyp_46832, h_disjoint_hyp_10⟩ := polynomial_rings_le_lem_198 a' (card ν) h k r J h_le_hyp_6250 hn2 hnA abelianHeightsDef_168 hk h_step_hyp_62032 h_le_hyp_3174 h_eq_hyp_6070
  have h_ne_zero_hyp_280 : 0 ≤ (card ν : ℝ) * h * J + card ν ^ 2 := by
    have : 0 < J := by linarith only [h_step_hyp_46832, show (0:ℝ) < card ν ^ 2 by positivity]
    positivity
  have h_lt_hyp_660 : (0 : ℝ) < k := by exact_mod_cast hk
  have step : ∀ j ≤ card ν,
      (∀ i ≤ j, IsLinIndepSubmoduleMatrixExistsPred2 (𝒢.IsSubmoduleAbsExistsPred70 v Ψ i) ((card ν : ℝ) * h * J + card ν ^ 2)) →
      ¬ 𝒢.IsExpExistsPred6 a' X (L + sumDef_256 a' 6) J f v (J / k) →
      IsLinIndepSubmoduleMatrixExistsPred2 (𝒢.IsSubmoduleAbsExistsPred70 v Ψ (j + 1)) ((card ν : ℝ) * h * J + card ν ^ 2) ∧
        𝒢.IsSubmoduleAbsExistsPred70 v Ψ (j + 1) ≠ ⊤ := by
    intro j hj hS hno
    have hch := fun i : Fin (j + 1) => val_fld_4704 𝒢 a' X L i ((card ν : ℝ) * h * J + card ν ^ 2)
      (Fin r) ν v Ψ h_step_hyp_51218 h_le_hyp_4648 (by have := i.isLt; omega) h_step_hyp_46974 h_step_hyp_31316 (hS i (by have := i.isLt; omega))
    choose N g hgU h_le_hyp_6738 h_poly_hyp_80 using hch
    let e := Fintype.equivFin (Σ i : Fin (j + 1), Fin (N i))
    let f' : Fin (card (Σ i : Fin (j + 1), Fin (N i))) → 𝒢.K := fun m => g (e.symm m).1 (e.symm m).2
    have hcard : card (Σ i : Fin (j + 1), Fin (N i)) ≤ (j + 1) * (4 * card ν ^ 4) := by
      rw [Fintype.card_sigma]
      calc ∑ i, card (Fin (N i)) ≤ ∑ _i : Fin (j + 1), 4 * card ν ^ 4 :=
            Finset.sum_le_sum fun i _ => (hgU i).1
        _ = (j + 1) * (4 * card ν ^ 4) := by simp
    have h_card_le_hyp_198 : card (Σ i : Fin (j + 1), Fin (N i)) ≤ 8 * card ν ^ 5 := by
      have matrix_linear_eq_lem_662 : (j + 1) * (4 * card ν ^ 4) ≤ (2 * card ν) * (4 * card ν ^ 4) :=
        Nat.mul_le_mul_right _ (by omega)
      have matrix_linear_eq_lem_8308 : 2 * card ν * (4 * card ν ^ 4) = 8 * card ν ^ 5 := by ring
      omega
    have h_step_hyp_14062 : ∀ x, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a' 5) (Sum.elim f f' x) := by
      rintro (l | m)
      · exact h_le_hyp_10992 _ _ _ (by omega) (primeDef_116.1.2 l).1
      · exact ((hgU (e.symm m).1).2 (e.symm m).2).1
    have h_step_hyp_52122 : ∀ x, 𝒢.z.val (Sum.elim f f' x) ≠ 0 := by
      rintro (l | m)
      · exact (primeDef_116.1.2 l).2
      · exact ((hgU (e.symm m).1).2 (e.symm m).2).2
    have h_lt_hyp_1466 : 0 ≤ J := by linarith only [h_step_hyp_46832, show (0 : ℝ) ≤ card ν ^ 2 by positivity]
    have h_step_hyp_34382 : 𝒢.CoreArithmeticNs172 a' X (L + sumDef_256 a' 6) J (Sum.elim f f') := by
      refine ⟨⟨?_, fun x => ⟨h_le_hyp_10992 _ _ _ (by omega) (h_step_hyp_14062 x), h_step_hyp_52122 x⟩⟩, ?_⟩
      · rw [Fintype.card_sum, Fintype.card_fin]
        have := primeDef_116.1.1
        have : card ν ^ 5 ≤ card ν ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
        omega
      · rw [Fintype.sum_sum_type]
        have h1 := primeDef_116.2
        have h2 : ∑ m, logHeight₁ (𝒢.z.val (f' m)) ≤ (card (Σ i : Fin (j + 1), Fin (N i)) : ℝ) *
            ((card ν : ℝ) * h * J + card ν ^ 2 + 5 * card ν ^ 3) := by
          calc ∑ m, logHeight₁ (𝒢.z.val (f' m)) ≤ ∑ _m : Fin (card (Σ i : Fin (j + 1), Fin (N i))),
                ((card ν : ℝ) * h * J + card ν ^ 2 + 5 * card ν ^ 3) :=
                Finset.sum_le_sum fun m _ => h_le_hyp_6738 (e.symm m).1 (e.symm m).2
            _ = _ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hc : (card (Σ i : Fin (j + 1), Fin (N i)) : ℝ) ≤ 8 * card ν ^ 5 := by
          exact_mod_cast h_card_le_hyp_198
        have val_fld_2864 : (0 : ℝ) ≤ card ν * h * J + card ν ^ 2 + 5 * card ν ^ 3 := by positivity
        have p1 := mul_le_mul_of_nonneg_right hc val_fld_2864
        have core_arithmetic_ne_zero_lem_70 : (16 : ℝ) * card ν ^ 6 * (3 * card ν ^ 2) ≤ 16 * card ν ^ 6 * J :=
          mul_le_mul_of_nonneg_left h_step_hyp_46832 (by positivity)
        have matrix_linear_le_lem_512 : (card ν : ℝ) ^ 7 ≤ card ν ^ 8 :=
          pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ card ν by omega)) (by norm_num)
        have core_arithmetic_iff_lem_736 : (0 : ℝ) ≤ card ν ^ 6 * h * J := by positivity
        have h_le_hyp_9980 : (a : ℝ) + 16 * card ν ^ 6 * (h + 1) ≤ a' := by exact_mod_cast ha'
        have h_eq_hyp_1504 := mul_le_mul_of_nonneg_right h_le_hyp_9980 h_lt_hyp_1466
        simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2 ⊢
        linarith only [h1, h2, p1, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, h_eq_hyp_1504]
    have h_le_hyp_3836 : ∀ i ≤ j, 𝒢.IsMatrixAbsSumExistsPred2 (Sum.elim f f') v Ψ i := by
      intro i hi
      refine matrix_linear_prop_lem_2456 𝒢 (g ⟨i, by omega⟩) (Sum.elim f f')
        (fun p => Sum.inr (e ⟨⟨i, by omega⟩, p⟩)) (fun p => ?_) v Ψ i (h_poly_hyp_80 ⟨i, by omega⟩)
      simp only [f', Sum.elim_inr]
      rw [Equiv.symm_apply_apply]
    have h_lin_indep_hyp_84 : LinearIndependent ℚ (𝒢.polynomial_rings_eq_lem_4394 v (Sum.elim f f')).row := by
      apply LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ (Sum.inl : ι → ι ⊕ _))
      exact hli
    rcases hD (ι ⊕ Fin (card (Σ i : Fin (j + 1), Fin (N i)))) (Fin r) (𝒢.z.val ∘ Sum.elim f f')
      (𝒢.polynomial_rings_eq_lem_4394 v (Sum.elim f f')) (Real.exp (J / k)) (fun x => h_step_hyp_52122 x) h_lin_indep_hyp_84 (Real.exp_pos _)
      with h_mem_hyp_232 | hSB
    · exact (hno ⟨_, f', h_step_hyp_34382, h_mem_hyp_232⟩).elim
    have h_mem_hyp_3406 : ∀ x, Sum.elim f f' x ∈ 𝒢.z.A ∧ 𝒢.z.val (Sum.elim f f' x) ≠ 0 ∧
        ∀ i, v i (Sum.elim f f' x) ∈ 𝒢.z.A := fun x =>
      ⟨(h_step_hyp_14062 x).1, h_step_hyp_52122 x, fun i => ((h_step_hyp_21180 ℚ 𝒢 a' X (L + sumDef_256 a' 5)).2.2.2.2.2.1 _ (v i) h_step_hyp_57494
        (h_step_hyp_14062 x) fun t => h_le_hyp_10992 _ _ _ (by omega) (h_step_hyp_46974.2 i t)).1⟩
    have h_step_hyp_16814 : ∀ ℓ : List (Fin r), ℓ.length ≤ j → ∀ l, submoduleDef_156 v ℓ (Ψ l) ∈ 𝒢.z.A :=
      fun ℓ hℓ l => (h_le_hyp_15188 ℓ (by omega) l).1
    obtain ⟨p, hp, h_eq_hyp_1224⟩ := h_step_hyp_53534 𝒢 j _ (Fin r) ν (Sum.elim f f') v Ψ
      (12 ^ card (Fin r) / Real.exp (J / k)) h_mem_hyp_3406 h_step_hyp_16814 h_le_hyp_3836 (by positivity) hcomm h_eq_hyp_3550 hSB
    have core_arithmetic_le_lem_1142 : (card ν : ℝ) ≠ 0 := by exact_mod_cast (show card ν ≠ 0 by omega)
    have diff_on_diff_exists_lem_8 : Real.log (card ν * (12 ^ card (Fin r) / Real.exp (J / k))) =
        (Real.log (card ν) + r * Real.log 12) - J / k := by
      rw [Fintype.card_fin, Real.log_mul core_arithmetic_le_lem_1142 (by positivity), Real.log_div (by positivity)
        (by positivity), Real.log_pow, Real.log_exp]
      ring
    rw [diff_on_diff_exists_lem_8] at h_eq_hyp_1224
    have hm : Module.finrank ℚ (𝒢.IsSubmoduleAbsExistsPred70 v Ψ (j + 1)) ≤ card ν :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℚ)
    have hlh : (Module.finrank ℚ (𝒢.IsSubmoduleAbsExistsPred70 v Ψ (j + 1)) : ℝ) * logHeight (𝒢.z.val ∘ Ψ) ≤
        card ν * (h * J) := by
      calc _ ≤ (Module.finrank ℚ (𝒢.IsSubmoduleAbsExistsPred70 v Ψ (j + 1)) : ℝ) * (h * J) :=
            mul_le_mul_of_nonneg_left h_step_hyp_6800 (Nat.cast_nonneg _)
        _ ≤ card ν * (h * J) := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
    have hpS : (p : ℝ) * (Real.log (card ν) + r * Real.log 12 - J / k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith only [h_disjoint_hyp_10])
    refine ⟨matrix_linear_prop_of_submodule_lem_106 h_eq_hyp_1224 (by linarith only [hlh, hpS]), fun htop => ?_⟩
    have hmn : Module.finrank ℚ (𝒢.IsSubmoduleAbsExistsPred70 v Ψ (j + 1)) = card ν := by
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card]
    have hp' := hp j₀
    rw [hmn, Fintype.card_fin] at hp'
    have h2p : card ν * (2 * h * k + 1) ≤ 2 * p := by
      have core_arithmetic_eq_lem_18972 : card ν ≤ 2 * (card ν - j₀ ^ r) := by
        generalize j₀ ^ r = t at prop_fld_236 ⊢
        omega
      calc card ν * (2 * h * k + 1) ≤ card ν * j₀ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hhk)
        _ ≤ 2 * (card ν - j₀ ^ r) * j₀ := Nat.mul_le_mul_right _ core_arithmetic_eq_lem_18972
        _ = 2 * ((card ν - j₀ ^ r) * j₀) := by ring
        _ ≤ 2 * p := Nat.mul_le_mul_left _ hp'
    have hnn := matrix_linear_le_of_submodule_lem_34 h_eq_hyp_1224
    rw [hmn] at hnn
    have hnpos : (0 : ℝ) < card ν := by exact_mod_cast (show 0 < card ν by omega)
    have h_le_hyp_10184 : (card ν : ℝ) * (2 * h * k + 1) ≤ 2 * p := by exact_mod_cast h2p
    generalize h_step_hyp_43226 : Real.log (card ν) + r * Real.log 12 = S at hnn h_disjoint_hyp_10 h_eq_hyp_322
    have hc : 0 < J / k - S := by linarith only [h_disjoint_hyp_10]
    have h1 : (p : ℝ) * (J / k - S) ≤ card ν * h * J + card ν ^ 2 := by
      have := mul_le_mul_of_nonneg_left h_step_hyp_6800 (Nat.cast_nonneg (card ν))
      linarith only [hnn, this]
    have h3 : (card ν : ℝ) * (2 * h * k + 1) * (J / k - S) ≤ 2 * (card ν * h * J + card ν ^ 2) := by
      have := mul_le_mul_of_nonneg_right h_le_hyp_10184 hc.le
      linarith only [this, h1]
    have h4 : (2 * h * k + 1) * (J / k - S) ≤ 2 * h * J + 2 * card ν := by
      have h_eq_hyp_5750 : (card ν : ℝ) * ((2 * h * k + 1) * (J / k - S)) ≤
          card ν * (2 * h * J + 2 * card ν) := by
        linarith only [h3]
      exact le_of_mul_le_mul_left h_eq_hyp_5750 hnpos
    have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left h4 h_lt_hyp_660.le
    have h_le_hyp_7752 : (k : ℝ) * (J / k) = J := by field_simp
    have h5 : (k : ℝ) * ((2 * h * k + 1) * (J / k - S)) =
        (2 * h * k + 1) * (k * (J / k)) - k * (2 * h * k + 1) * S := by
      ring
    rw [h_le_hyp_7752] at h5
    linarith only [core_arithmetic_eq_lem_23628, h5, h_eq_hyp_322]
  by_cases hSA : 𝒢.IsExpExistsPred6 a' X (L + sumDef_256 a' 6) J f v (J / k)
  · exact Or.inl hSA
  right
  have card_le_lem_1152 : ∀ j ≤ card ν, ∀ i ≤ j,
      IsLinIndepSubmoduleMatrixExistsPred2 (𝒢.IsSubmoduleAbsExistsPred70 v Ψ i) ((card ν : ℝ) * h * J + card ν ^ 2) ∧ 𝒢.IsSubmoduleAbsExistsPred70 v Ψ i ≠ ⊤ := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      obtain rfl : i = 0 := by omega
      rw [matrix_linear_eq_lem_13408]
      exact ⟨submodule_prop_lem_22 h_ne_zero_hyp_280, bot_ne_top⟩
    | succ j ih =>
      intro hj i hi
      have IH := ih (by omega)
      rcases Nat.lt_or_ge i (j + 1) with hi' | hi'
      · exact IH i (by omega)
      · obtain rfl : i = j + 1 := by omega
        exact step j (by omega) (fun i hi => (IH i hi).1) hSA
  have h1 : 𝒢.IsSubmoduleAbsExistsPred70 v Ψ 1 ≠ ⊥ := fun h0 => by
    have := matrix_linear_mem_lem_2712 𝒢 v Ψ
    rw [h0, Submodule.mem_bot] at this
    exact h_eq_hyp_3550 this
  obtain ⟨j, hj1, hjn, h_sum_mem_hyp_144⟩ := finrank_exists_of_submodule_lem_16 (fun j => 𝒢.IsSubmoduleAbsExistsPred70 v Ψ j)
    (fun i j hij => matrix_linear_le_lem_1578 𝒢 v Ψ hij) h1
  rw [Module.finrank_fintype_fun_eq_card] at hjn
  obtain ⟨h_step_hyp_10194, hTop⟩ := card_le_lem_1152 j hjn j le_rfl
  obtain ⟨y, hy0, hsum, hy⟩ := hSR 𝒢 a' X L j _ (Fin r) ν v Ψ h_step_hyp_51218 hnA (by omega) (by omega) h_step_hyp_46974
    h_step_hyp_31316 h_step_hyp_10194 h_sum_mem_hyp_144 hTop
  refine ⟨y, hy0, hsum, fun l =>
    ⟨h_le_hyp_10992 _ _ _ (by omega) (hy l).1, (hy l).2.1.trans ?_, (hy l).2.2⟩⟩
  push_cast
  linarith only [h_step_hyp_46832, show (0 : ℝ) ≤ card ν ^ 2 by positivity]

end Arithmetic2.V.SharpForm
