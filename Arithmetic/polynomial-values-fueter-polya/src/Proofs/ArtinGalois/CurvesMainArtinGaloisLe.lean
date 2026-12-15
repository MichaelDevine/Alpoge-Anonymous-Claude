module
public import Proofs.ArtinGalois.CurvesTableMatrixSum28
import Proofs.ArtinGalois.CurvesArtinGalois2054Part3
import Proofs.ArtinGalois.CurvesValuesArtinGaloisLe

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField AbcStatement Finset
open CombinatoricsGraphArithNs

section Main
variable {F : Type} [Field F] [NumberField F]

private theorem artin_galois_le_lem_850 {g : ℕ} (hg : 1 ≤ g) {H : ℝ} (hH : 0 ≤ H) :
    logDef_46 g H ≤ ((g : ℝ) + 2) ^ (g + 2) * (1 + H) := by
  unfold logDef_46
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := log_prime_le_lem
  rcases Nat.lt_or_ge g 3 with h | h
  · interval_cases g
    · have h4 : Real.log (2 * ((1 : ℕ) : ℝ) + 2) = 2 * Real.log 2 := by
        rw [show (2 * ((1 : ℕ) : ℝ) + 2) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [h4]
      norm_num
      nlinarith
    · have core_arithmetic_eq_lem_23628 : Real.log (2 * ((2 : ℕ) : ℝ) + 2) ≤ 3 * Real.log 2 := by
        rw [← Real.log_rpow (by norm_num)]
        exact Real.log_le_log (by norm_num) (by norm_num)
      norm_num at core_arithmetic_eq_lem_23628 ⊢
      nlinarith
  · have hg3 : (3 : ℝ) ≤ g := by exact_mod_cast h
    have hL : Real.log (2 * (g : ℝ) + 2) ≤ 2 * g + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * g + 2 by linarith)
      linarith
    have h_le_hyp_4022 : 0 ≤ Real.log (2 * (g : ℝ) + 2) := Real.log_nonneg (by linarith)
    have deriv_coeff_nat_deg_le_lem_6 : ((g : ℝ) + 2) ^ 5 ≤ ((g : ℝ) + 2) ^ (g + 2) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hA : (2 * (g : ℝ) ^ 3 + 2 * g ^ 2 + 2 * g + 1) ≤ ((g : ℝ) + 2) ^ 5 := by
      nlinarith [pow_pos (show (0 : ℝ) < g by linarith) 5, pow_pos (show (0 : ℝ) < g by linarith) 4,
        pow_pos (show (0 : ℝ) < g by linarith) 3]
    have hB : (2 * (g : ℝ) ^ 3 + g ^ 2 + 2 * g + 3) * (2 * g + 1) ≤ ((g : ℝ) + 2) ^ 5 := by
      nlinarith [pow_pos (show (0 : ℝ) < g by linarith) 5, pow_pos (show (0 : ℝ) < g by linarith) 4,
        pow_pos (show (0 : ℝ) < g by linarith) 3]
    have hC : (2 * (g : ℝ) ^ 3 + g ^ 2 + 2 * g + 3) * Real.log (2 * g + 2) ≤
        (2 * (g : ℝ) ^ 3 + g ^ 2 + 2 * g + 3) * (2 * g + 1) := by gcongr
    have hpos : (0 : ℝ) ≤ ((g : ℝ) + 2) ^ 5 := by positivity
    nlinarith

private theorem coeff_le_lem_90 (c : F) (j : ℕ) : ht ((C c : F[X]).coeff j) ≤ ht c := by
  rw [coeff_C]
  split_ifs
  · exact le_rfl
  · simp [log_height_le_lem_88]

private theorem coeff_le_lem_40 (c : F) (k j : ℕ) :
    ht ((C c * X ^ k : F[X]).coeff j) ≤ ht c := by
  rw [coeff_C_mul_X_pow]
  split_ifs
  · exact le_rfl
  · simp [log_height_le_lem_88]

private theorem coeff_le_lem_188 (k j : ℕ) : ht ((X ^ k : F[X]).coeff j) ≤ 0 := by
  rw [coeff_X_pow]
  split_ifs <;> simp

private theorem coeff_abs_le_lem_46 (v : F) (j : ℕ) : ht ((X - C v : F[X]).coeff j) ≤ ht v := by
  rw [coeff_sub, coeff_X, coeff_C]
  rcases j with _ | _ | j <;> simp [log_height_le_lem_88]

private theorem log_coeff_abs_le_lem (v : F) (j : ℕ) : ht ((C v - X : F[X]).coeff j) ≤ ht v := by
  rw [coeff_sub, coeff_X, coeff_C]
  rcases j with _ | _ | j <;> simp [log_height_le_lem_88]

private theorem log_le_lem_392 {e g : ℕ} (he : e ≤ g) : ht (e : F) ≤ Real.log (g + 1) := by
  have h := log_abs_le_lem_132 (F := F) (e : ℤ)
  push_cast at h
  rw [h]
  apply Real.log_le_log (by positivity)
  rw [abs_of_nonneg (by positivity)]
  have : (e : ℝ) ≤ g := by exact_mod_cast he
  apply max_le <;> linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]

end Main

section Cases
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem artin_galois_prop_of_log_card_lem_12 {G : ℕ → ℕ} (hG : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G) {ι : Type} [Fintype ι]
    {t y : K} (matrix_linear_mem_lem_1702 : Transcendental F t) {g : ℕ} (hg2 : 2 ≤ g) (hc : Fintype.card ι ≤ g)
    {H Hc : ℝ} (hH : 0 ≤ H) (h_le_hyp_8412 : 0 ≤ Hc)
    (h_le_hyp_3034 : Hc ≤ 2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * Real.log (g + 1))
    (f : ι → K) (hf : ∀ l, CoreArithmeticNs42 F t y g H (f l)) (P : ι → F[X]) (hP : ∀ l, (P l).natDegree ≤ g)
    (h_step_hyp_40060 : ∀ l j, ht ((P l).coeff j) ≤ Hc) (E : F[X]) (h_step_hyp_4904 : E ≠ 0) (hE : E.natDegree ≤ 1)
    (h_ideal_hyp_78 : ∀ j, ht (E.coeff j) ≤ Hc) :
    CoreArithmeticNs42 F t y (G g) (G g * (1 + H)) ((∑ l, aeval t (P l) * f l) / aeval t E) := by
  classical
  have h_le_hyp_724 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h_le_hyp_15004 : ((g : ℝ) + 2) ^ (g + 2) ≤ G g := by exact_mod_cast h_le_hyp_724
  refine artin_galois_prop_lem_2054 (card_prop_of_coeff_nat_deg_lem matrix_linear_mem_lem_1702 (by omega) hH h_le_hyp_8412 f hf P hP h_step_hyp_40060 E h_step_hyp_4904 hE h_ideal_hyp_78) ?_ ?_
  · calc (Fintype.card ι + 2) * g + 1 ≤ (g + 2) * g + 1 := by gcongr
      _ ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := h_le_hyp_724
  · calc _ ≤ ((g : ℝ) + 2) ^ (g + 2) * (1 + H) := log_le_lem_1566 hg2 hc hH h_le_hyp_8412 h_le_hyp_3034
      _ ≤ G g * (1 + H) := by gcongr

variable {G : ℕ → ℕ} {𝓑 : CombinatoricsGraphNs10 F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
  {q : 𝓑.WittSubspaceNs16 → points_2 F K}

private theorem log_le_lem_1332 (hg : 1 ≤ g) (hH : 0 ≤ H) :
    H ≤ 2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * Real.log (g + 1) := by
  have : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have h_le_hyp_4022 : 0 ≤ Real.log ((g : ℝ) + 1) := Real.log_nonneg (by linarith)
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) this 3]

private theorem artin_galois_prop_lem_2862 (hG : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G) (hS : Sized2 𝓑 P₀ y g H) (hg2 : 2 ≤ g)
    (a : 𝓑.WittSubspaceNs16) :
    CoreArithmeticNs42 F 𝓑.t y (G g) (G g * (1 + H)) (𝓑.s a) := by
  have hH : 0 ≤ H := artin_galois_le_lem_1062 hS
  have hk : (a.2 : ℕ) ≤ g := by
    have := a.2.isLt
    have := hS.card_le_lem_162 a.1
    omega
  have key := artin_galois_prop_of_log_card_lem_12 hG (ι := Unit) 𝓑.transcendental hg2 (by simp; omega) hH le_rfl
    (le_trans hH (log_le_lem_1332 (by omega) hH)) (fun _ => 𝓑.dual a.1)
    (fun _ => (hS.basis a.1).2)
    (fun _ => X ^ (a.2 : ℕ)) (fun _ => (natDegree_X_pow_le _).trans hk)
    (fun _ j => coeff_le_lem_188 _ j) 1 one_ne_zero (by simp)
    (fun j => by rw [coeff_one]; split_ifs <;> simp)
  simpa [CombinatoricsGraphNs10.s] using key

private theorem artin_galois_prop_of_card_lem_70 (hG : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G) (hS : Sized2 𝓑 P₀ y 1 H) {e : ℕ}
    (he : e ≤ Fintype.card 𝓑.WittSubspaceNs16) (a b : Fin (𝓑.m + 1)) :
    CoreArithmeticNs42 F 𝓑.t y (G 1) (G 1 * (1 + H)) (matrixSumDef_28 𝓑 e a b) := by
  have hH : 0 ≤ H := artin_galois_le_lem_1062 hS
  have hm0 : 𝓑.m = 0 := by have := artin_galois_le_lem_3576 hS; omega
  have core_arithmetic_le_lem_1142 : Fintype.card 𝓑.WittSubspaceNs16 = 0 := card_eq_zero_lem_20 hS
  have he0 : e = 0 := by omega
  subst he0
  have h_step_hyp_4904 : (C ((0 : ℕ) : F) - X : F[X]) ≠ 0 := by
    rw [Nat.cast_zero, map_zero, zero_sub, neg_ne_zero]
    exact X_ne_zero
  have val_fld_2826 : (C ((0 : ℕ) : F) - X : F[X]).natDegree ≤ 1 := by
    rw [Nat.cast_zero, map_zero, zero_sub, natDegree_neg, natDegree_X]
  have key := log_prop_of_coeff_nat_deg_lem 𝓑.transcendental hH le_rfl (hS.basis 0).2
    ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) (C ((0 : ℕ) : F) - X) h_step_hyp_4904 val_fld_2826
    (fun j => (log_coeff_abs_le_lem _ j).trans (by simp))
  have hsum : (∑ l, 𝓑.dual l * algebraMap F K ((𝓑.table l b a).eval ((0 : ℕ) : F))) =
      𝓑.dual 0 * algebraMap F K ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) :=
    Finset.sum_eq_single 0
      (fun l _ hl => absurd (Fin.ext (by rw [Fin.val_zero]; have := l.isLt; omega)) hl)
      (by simp)
  have heq : matrixSumDef_28 𝓑 0 a b =
      algebraMap F K ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) * 𝓑.dual 0 /
        aeval 𝓑.t (C ((0 : ℕ) : F) - X) := by
    simp only [matrixSumDef_28]
    rw [hsum, mul_comm]
    simp
  rw [heq]
  have val_fld_2938 : (1 + 2) ^ (1 + 2) ≤ G 1 := hG.2 1
  refine artin_galois_prop_lem_2054 key (by omega) ?_
  have h_log_le_hyp_540 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have h_exists_hyp_210 : ht ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) ≤ 3 * H + 2 := by
    have := log_le_lem_1512 hS 0 b a 0
    simp only [Nat.cast_zero, Real.log_zero, mul_zero, add_zero, Nat.cast_one] at this ⊢
    norm_num at this
    linarith
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := log_prime_le_lem
  have h_le_hyp_12944 : (27 : ℝ) ≤ G 1 := by exact_mod_cast val_fld_2938
  nlinarith

private theorem artin_galois_prop_of_card_lem_90 (hG : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G) (hS : Sized2 𝓑 P₀ y g H) (hg2 : 2 ≤ g) {e : ℕ}
    (he : e ≤ Fintype.card 𝓑.WittSubspaceNs16) (a b : Fin (𝓑.m + 1)) :
    CoreArithmeticNs42 F 𝓑.t y (G g) (G g * (1 + H)) (matrixSumDef_28 𝓑 e a b) := by
  have hH : 0 ≤ H := artin_galois_le_lem_1062 hS
  have hm : 𝓑.m + 1 ≤ g := artin_galois_le_lem_3576 hS
  have hn : Fintype.card 𝓑.WittSubspaceNs16 ≤ g := hS.card_le
  set L := Real.log ((g : ℝ) + 1) with hL
  have h_le_hyp_4022 : 0 ≤ L := Real.log_nonneg (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have h_log_le_hyp_92 : Real.log e ≤ L := by
    rcases Nat.eq_zero_or_pos e with he0 | he0
    · rw [he0, Nat.cast_zero, Real.log_zero]
      exact h_le_hyp_4022
    · exact Real.log_le_log (by exact_mod_cast he0)
        (by have : (e : ℝ) ≤ g := by exact_mod_cast he.trans hn
            linarith)
  have h_log_eq_hyp_6 : Real.log (2 * g + 1) ≤ 2 * L := by
    have hp : Real.log (((g : ℝ) + 1) ^ 2) = 2 * Real.log ((g : ℝ) + 1) := by
      rw [Real.log_pow]; norm_num
    rw [hL, ← hp]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h_log_le_hyp_550 : L ≤ Real.log (2 * g + 1) :=
    Real.log_le_log (by positivity) (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have h_log_le_hyp_1222 : 0 ≤ Real.log e := Real.log_natCast_nonneg e
  set Hc : ℝ := (2 * g + 1) * H + g * (2 * g + 1) * Real.log e + Real.log (2 * g + 1) with h_ne_zero_hyp_124
  have t1 : 0 ≤ (2 * (g : ℝ) + 1) * H := mul_nonneg (by positivity) hH
  have t2 : 0 ≤ (g : ℝ) * (2 * g + 1) * Real.log e := mul_nonneg (by positivity) h_log_le_hyp_1222
  have h_le_hyp_8412 : 0 ≤ Hc := by rw [h_ne_zero_hyp_124]; linarith
  have h_le_hyp_3034 : Hc ≤ 2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * L := by
    have h_le_hyp_13472 : (2 : ℝ) ≤ g := by exact_mod_cast hg2
    have h1 : (2 * (g : ℝ) + 1) * H ≤ 2 * g ^ 3 * H := by
      apply mul_le_mul_of_nonneg_right _ hH
      have h4 : (0 : ℝ) ≤ (g : ℝ) ^ 2 - 4 := by nlinarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ g) h4]
    have h2 : (g : ℝ) * (2 * g + 1) * Real.log e ≤ g * (2 * g + 1) * L := by
      gcongr
    nlinarith
  have h_ideal_hyp_78 : ∀ j, ht ((C (e : F) - X : F[X]).coeff j) ≤ Hc := fun j =>
    (log_coeff_abs_le_lem _ j).trans ((log_le_lem_392 (he.trans hn)).trans (by rw [h_ne_zero_hyp_124]; linarith))
  have h_step_hyp_4904 : (C (e : F) - X : F[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p : F[X] => p.coeff 1) h
    simp at this
  have val_fld_2826 : (C (e : F) - X : F[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
  have key := artin_galois_prop_of_log_card_lem_12 hG (ι := Fin (𝓑.m + 1)) 𝓑.transcendental hg2 (by simp; omega)
    hH h_le_hyp_8412 h_le_hyp_3034 (fun l => 𝓑.dual l) (fun l => (hS.basis l).2)
    (fun l => C ((𝓑.table l b a).eval (e : F))) (fun l => (natDegree_C _).le.trans (by omega))
    (fun l j => (coeff_le_lem_90 _ j).trans (log_le_lem_1512 hS l b a e)) (C (e : F) - X) h_step_hyp_4904 val_fld_2826 h_ideal_hyp_78
  have heq : matrixSumDef_28 𝓑 e a b =
      (∑ l, aeval 𝓑.t (C ((𝓑.table l b a).eval (e : F))) * 𝓑.dual l) /
        aeval 𝓑.t (C (e : F) - X) := by
    simp [matrixSumDef_28, aeval_C, mul_comm]
  rw [heq]
  exact key

private theorem artin_galois_prop_lem_1320 (hG : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G) (hS : Sized2 𝓑 P₀ y g H)
    (hq : ∀ j, WittSubspaceSystemNs 𝓑 y H (q j))
    (hg2 : 2 ≤ g) (j : 𝓑.WittSubspaceNs16) : CoreArithmeticNs42 F 𝓑.t y (G g) (G g * (1 + H)) (sumDef_262 𝓑 q j) := by
  have hH : 0 ≤ H := artin_galois_le_lem_1062 hS
  have hn : Fintype.card 𝓑.WittSubspaceNs16 ≤ g := hS.card_le
  have h_le_hyp_4022 : 0 ≤ Real.log ((g : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_le_hyp_8412 : 0 ≤ 2 * ((g : ℝ) ^ 3 * H + g * Real.log (g + 1)) := by positivity
  have hX : 2 * ((g : ℝ) ^ 3 * H + g * Real.log (g + 1)) ≤
      2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * Real.log (g + 1) := by
    have : (2 * (g : ℝ)) * Real.log (g + 1) ≤ (2 * g ^ 2 + g + 2) * Real.log (g + 1) := by
      apply mul_le_mul_of_nonneg_right _ h_le_hyp_4022
      nlinarith
    nlinarith
  have key := artin_galois_prop_of_log_card_lem_12 hG (ι := 𝓑.WittSubspaceNs16) 𝓑.transcendental hg2 hn hH h_le_hyp_8412 hX
    (fun a => 𝓑.dual a.1) (fun a => (hS.basis a.1).2)
    (fun a => C (matrixDef_728 𝓑 q a j) * X ^ (a.2 : ℕ))
    (fun a => (natDegree_C_mul_X_pow_le _ _).trans (by
      have := a.2.isLt
      have := hS.card_le_lem_162 a.1
      omega))
    (fun a i => (coeff_le_lem_40 _ _ _).trans (log_le_lem_1492 hS hq a j))
    1 one_ne_zero (by simp)
    (fun i => by rw [coeff_one]; split_ifs <;> simpa using h_le_hyp_8412)
  have heq : sumDef_262 𝓑 q j = (∑ a, aeval 𝓑.t (C (matrixDef_728 𝓑 q a j) *
      X ^ (a.2 : ℕ)) * 𝓑.dual a.1) / aeval 𝓑.t (1 : F[X]) := by
    simp [sumDef_262, CombinatoricsGraphNs10.s, aeval_C, mul_assoc]
  rw [heq]
  exact key

private theorem artin_galois_prop_lem_1872 (hG : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G) (hS : Sized2 𝓑 P₀ y g H)
    (hq : ∀ j, WittSubspaceSystemNs 𝓑 y H (q j))
    (hg2 : 2 ≤ g) (j : 𝓑.WittSubspaceNs16) : CoreArithmeticNs42 F 𝓑.t y (G g) (G g * (1 + H)) (sumDef_316 𝓑 q j) := by
  have hH : 0 ≤ H := artin_galois_le_lem_1062 hS
  have hm : 𝓑.m + 1 ≤ g := artin_galois_le_lem_3576 hS
  have core_arithmetic_eq_lem_15176 : ∀ f, (f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual) →
      ht (value_2 (q j) f) ≤ H := fun f hf => ((hq j).2.2 f hf).2
  have key := artin_galois_prop_of_log_card_lem_12 hG (ι := Fin (𝓑.m + 1)) 𝓑.transcendental hg2 (by simp; omega) hH
    hH (log_le_lem_1332 (by omega) hH) (fun l => 𝓑.ω l) (fun l => (hS.basis l).1)
    (fun l => C (value_2 (q j) (𝓑.dual l))) (fun l => (natDegree_C _).le.trans (by omega))
    (fun l i => (coeff_le_lem_90 _ i).trans (core_arithmetic_eq_lem_15176 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))))
    (X - C (value_2 (q j) 𝓑.t)) (X_sub_C_ne_zero _) (natDegree_X_sub_C _).le
    (fun i => (coeff_abs_le_lem_46 _ i).trans (core_arithmetic_eq_lem_15176 _ (Or.inl rfl)))
  have heq : sumDef_316 𝓑 q j = (∑ l, aeval 𝓑.t (C (value_2 (q j) (𝓑.dual l))) * 𝓑.ω l) /
      aeval 𝓑.t (X - C (value_2 (q j) 𝓑.t)) := by
    simp [sumDef_316, aeval_C]
  rw [heq]
  exact key

private theorem artin_galois_le_lem_3502 {n M g : ℕ} (hn : n ≤ g) (hM : M ≤ g) (hg : 1 ≤ g) :
    (1 + 2 * M + n + (n + 1) * (M * M)) + n * (1 + 2 * M + n + (n + 1) * (M * M)) + 2 * n +
      n * n + (n + 1) * n + 2 * (n + 1) ≤ (g + 2) ^ (g + 2) :=
  calc _ ≤ (1 + 2 * g + g + (g + 1) * (g * g)) + g * (1 + 2 * g + g + (g + 1) * (g * g)) + 2 * g +
        g * g + (g + 1) * g + 2 * (g + 1) := by gcongr
    _ = g ^ 4 + 2 * g ^ 3 + 6 * g ^ 2 + 9 * g + 3 := by ring
    _ ≤ (g + 2) ^ (g + 2) := card_ncard_sum_le_lem hg

end Cases

theorem artin_galois_le_lem_3610 : IsCardExistsPred102 := by
  classical
  intro G hG F K _ _ _ _ 𝓑 P₀ y g H q hS hq hN
  have hm : 𝓑.m + 1 ≤ g := artin_galois_le_lem_3576 hS
  have hH : 0 ≤ H := artin_galois_le_lem_1062 hS
  have hg1 : 1 ≤ g := by omega
  have hn : Fintype.card 𝓑.WittSubspaceNs16 ≤ g := hS.card_le
  have h_le_hyp_724 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h_le_hyp_15004 : ((g : ℝ) + 2) ^ (g + 2) ≤ G g := by exact_mod_cast h_le_hyp_724
  have h_le_hyp_13138 : g + 1 ≤ G g := by
    calc g + 1 ≤ (g + 2) ^ 1 := by rw [pow_one]; omega
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := h_le_hyp_724
  have h_mem_hyp_1742 : (0 : ℝ) ≤ 1 + H := by linarith
  set n := Fintype.card 𝓑.WittSubspaceNs16 with h_step_hyp_57984
  set L := Real.log ((g : ℝ) + 1) with hL
  have h_le_hyp_4022 : 0 ≤ L := Real.log_nonneg (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  let h_step_hyp_17244 : Finset K := {𝓑.t}
  let h_step_hyp_2464 : Finset K := univ.image 𝓑.ω
  let h_step_hyp_51914 : Finset K := univ.image 𝓑.dual
  let h_step_hyp_13154 : Finset K := univ.image 𝓑.s
  let h_step_hyp_59912 : Finset K := ((range (n + 1)) ×ˢ (univ : Finset (Fin (𝓑.m + 1) × Fin (𝓑.m + 1)))).image
      (fun p => matrixSumDef_28 𝓑 p.1 p.2.1 p.2.2)
  let fs : Finset K := h_step_hyp_17244 ∪ h_step_hyp_2464 ∪ h_step_hyp_51914 ∪ h_step_hyp_13154 ∪ h_step_hyp_59912
  let val_prod_le_lem : Finset F := ((univ : Finset 𝓑.WittSubspaceNs16) ×ˢ fs).image (fun p => value_2 (q p.1) p.2)
  let matrix_linear_eventually_lem_72 : Finset F :=
    (univ : Finset (𝓑.WittSubspaceNs16 × 𝓑.WittSubspaceNs16)).image (fun p => matrixDef_728 𝓑 q p.1 p.2)
  let diffs : Finset F := (range (n + 1) ×ˢ (univ : Finset 𝓑.WittSubspaceNs16)).image
    (fun p : ℕ × 𝓑.WittSubspaceNs16 => ((p.1 : F) - value_2 (q p.2) 𝓑.t)⁻¹)
  let prods : Finset F := (range (n + 1)).image (fun e : ℕ => ∏ j, ((e : F) - value_2 (q j) 𝓑.t))
  let h_step_hyp_62592 : Finset F :=
    (range (n + 1)).image (fun e : ℕ => (∏ j, ((e : F) - value_2 (q j) 𝓑.t))⁻¹)
  let cs : Finset F := val_prod_le_lem ∪ matrix_linear_eventually_lem_72 ∪ diffs ∪ prods ∪ h_step_hyp_62592
  let h_step_hyp_41946 : Finset K := univ.image (sumDef_262 𝓑 q)
  let h_step_hyp_24 : Finset K := univ.image (sumDef_316 𝓑 q)
  let Γ : Finset K := fs ∪ h_step_hyp_41946 ∪ h_step_hyp_24 ∪ cs.image (algebraMap F K)
  have h_mem_hyp_1490 : ∀ f ∈ fs, f = 𝓑.t ∨ (∃ l, f = 𝓑.ω l ∨ f = 𝓑.dual l) ∨ (∃ a, f = 𝓑.s a) ∨
      ∃ e ≤ n, ∃ a b, f = matrixSumDef_28 𝓑 e a b := by
    intro f hf
    rcases mem_union.1 hf with hf | hF
    · rcases mem_union.1 hf with hf | hS'
      · rcases mem_union.1 hf with hf | hD
        · rcases mem_union.1 hf with hT | hW
          · exact Or.inl (mem_singleton.1 hT)
          · obtain ⟨l, -, rfl⟩ := mem_image.1 hW
            exact Or.inr (Or.inl ⟨l, Or.inl rfl⟩)
        · obtain ⟨l, -, rfl⟩ := mem_image.1 hD
          exact Or.inr (Or.inl ⟨l, Or.inr rfl⟩)
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hS'
        exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
    · obtain ⟨⟨e, a, b⟩, hp, rfl⟩ := mem_image.1 hF
      have he := mem_range.1 (mem_product.1 hp).1
      exact Or.inr (Or.inr (Or.inr ⟨e, by omega, a, b, rfl⟩))
  have hcs : ∀ c ∈ cs, IsCardProdExistsPred10 𝓑 q c := by
    intro c hc
    rcases mem_union.1 hc with hc | hc
    · rcases mem_union.1 hc with hc | hc
      · rcases mem_union.1 hc with hc | hc
        · rcases mem_union.1 hc with hc | hc
          · obtain ⟨⟨j, f⟩, hp, rfl⟩ := mem_image.1 hc
            exact Or.inl ⟨j, f, h_mem_hyp_1490 f (mem_product.1 hp).2, rfl⟩
          · obtain ⟨⟨a, j⟩, -, rfl⟩ := mem_image.1 hc
            exact Or.inr (Or.inl ⟨a, j, rfl⟩)
        · obtain ⟨⟨e, j⟩, hp, rfl⟩ := mem_image.1 hc
          have he := mem_range.1 (mem_product.1 hp).1
          exact Or.inr (Or.inr ⟨e, by omega, Or.inl ⟨j, rfl⟩⟩)
      · obtain ⟨e, he, rfl⟩ := mem_image.1 hc
        have he := mem_range.1 he
        exact Or.inr (Or.inr ⟨e, by omega, Or.inr (Or.inl rfl)⟩)
    · obtain ⟨e, he, rfl⟩ := mem_image.1 hc
      have he := mem_range.1 he
      exact Or.inr (Or.inr ⟨e, by omega, Or.inr (Or.inr rfl)⟩)
  have hconst : ∀ c ∈ cs, CoreArithmeticNs42 F 𝓑.t y (G g) (G g * (1 + H)) (algebraMap F K c) := by
    intro c hc
    refine artin_galois_prop_lem_2054 (coeff_lt_lem_8 𝓑.t y c) (Nat.zero_le _) ?_
    calc ht c ≤ logDef_46 g H := artin_galois_le_lem_3164 hS hq hN (hcs c hc)
      _ ≤ ((g : ℝ) + 2) ^ (g + 2) * (1 + H) := artin_galois_le_lem_850 hg1 hH
      _ ≤ G g * (1 + H) := by gcongr
  have hbasis : ∀ f, CoreArithmeticNs42 F 𝓑.t y g H f → CoreArithmeticNs42 F 𝓑.t y (G g) (G g * (1 + H)) f := by
    intro f hf
    refine artin_galois_prop_lem_2054 hf (by omega) ?_
    have : (g : ℝ) + 1 ≤ G g := by exact_mod_cast h_le_hyp_13138
    nlinarith
  have hempty : g = 1 → IsEmpty 𝓑.WittSubspaceNs16 := by
    intro h1
    subst h1
    exact Fintype.card_eq_zero_iff.1 (card_eq_zero_lem_20 hS)
  have h_step_hyp_25854 : ∀ f, (f = 𝓑.t ∨ (∃ l, f = 𝓑.ω l ∨ f = 𝓑.dual l) ∨ (∃ a, f = 𝓑.s a) ∨
      ∃ e ≤ n, ∃ a b, f = matrixSumDef_28 𝓑 e a b) → f ∈ fs := by
    rintro f (rfl | ⟨l, rfl | rfl⟩ | ⟨a, rfl⟩ | ⟨e, he, a, b, rfl⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_singleton_self _))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_univ l)))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_univ l))))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ a)))
    · exact mem_union_right _ (mem_image.2 ⟨(e, a, b), mem_product.2 ⟨mem_range.2 (by omega),
        mem_univ _⟩, rfl⟩)
  have hcs' : ∀ c, IsCardProdExistsPred10 𝓑 q c → c ∈ cs := by
    rintro c (⟨j, f, hf, rfl⟩ | ⟨a, j, rfl⟩ | ⟨e, he, ⟨j, rfl⟩ | rfl | rfl⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_image.2 ⟨(j, f), mem_product.2 ⟨mem_univ _, h_step_hyp_25854 f hf⟩, rfl⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.2 ⟨(a, j), mem_univ _, rfl⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.2 ⟨(e, j), mem_product.2 ⟨mem_range.2 (by omega), mem_univ _⟩, rfl⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨e, mem_range.2 (by omega), rfl⟩))
    · exact mem_union_right _ (mem_image.2 ⟨e, mem_range.2 (by omega), rfl⟩)
  refine ⟨Γ, ?_, ?_, ?_, by omega⟩
  ·
    have c1 : Γ.card ≤ (fs ∪ h_step_hyp_41946 ∪ h_step_hyp_24).card + (cs.image (algebraMap F K)).card := card_union_le _ _
    have c2 : (fs ∪ h_step_hyp_41946 ∪ h_step_hyp_24).card ≤ (fs ∪ h_step_hyp_41946).card + h_step_hyp_24.card := card_union_le _ _
    have matrix_linear_eq_lem_12938 : (fs ∪ h_step_hyp_41946).card ≤ fs.card + h_step_hyp_41946.card := card_union_le _ _
    have combinatoricsGraphDef_634 : fs.card ≤ (h_step_hyp_17244 ∪ h_step_hyp_2464 ∪ h_step_hyp_51914 ∪ h_step_hyp_13154).card + h_step_hyp_59912.card := card_union_le _ _
    have combinatoricsGraphDef_290 : (h_step_hyp_17244 ∪ h_step_hyp_2464 ∪ h_step_hyp_51914 ∪ h_step_hyp_13154).card ≤ (h_step_hyp_17244 ∪ h_step_hyp_2464 ∪ h_step_hyp_51914).card + h_step_hyp_13154.card := card_union_le _ _
    have polynomial_rings_prop_lem_1164 : (h_step_hyp_17244 ∪ h_step_hyp_2464 ∪ h_step_hyp_51914).card ≤ (h_step_hyp_17244 ∪ h_step_hyp_2464).card + h_step_hyp_51914.card := card_union_le _ _
    have matrix_linear_prop_lem_1382 : (h_step_hyp_17244 ∪ h_step_hyp_2464).card ≤ h_step_hyp_17244.card + h_step_hyp_2464.card := card_union_le _ _
    have matrix_linear_prop_lem_1058 : h_step_hyp_17244.card = 1 := card_singleton _
    have matrix_linear_eq_lem_12148 : h_step_hyp_2464.card ≤ 𝓑.m + 1 := card_image_le.trans (by simp)
    have matrix_linear_le_lem_1420 : h_step_hyp_51914.card ≤ 𝓑.m + 1 := card_image_le.trans (by simp)
    have core_arithmetic_eq_lem_17624 : h_step_hyp_13154.card ≤ n := card_image_le.trans (by simp [h_step_hyp_57984])
    have h_le_hyp_14082 : h_step_hyp_59912.card ≤ (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1)) :=
      card_image_le.trans (by simp [card_product])
    have h_eq_hyp_2200 : h_step_hyp_41946.card ≤ n := card_image_le.trans (by simp [h_step_hyp_57984])
    have h_step_hyp_60294 : h_step_hyp_24.card ≤ n := card_image_le.trans (by simp [h_step_hyp_57984])
    have h_step_hyp_40888 : (cs.image (algebraMap F K)).card ≤ cs.card := card_image_le
    have h_step_hyp_22272 : cs.card ≤ (val_prod_le_lem ∪ matrix_linear_eventually_lem_72 ∪ diffs ∪ prods).card + h_step_hyp_62592.card := card_union_le _ _
    have h_step_hyp_21560 : (val_prod_le_lem ∪ matrix_linear_eventually_lem_72 ∪ diffs ∪ prods).card ≤ (val_prod_le_lem ∪ matrix_linear_eventually_lem_72 ∪ diffs).card + prods.card :=
      card_union_le _ _
    have h_step_hyp_1872 : (val_prod_le_lem ∪ matrix_linear_eventually_lem_72 ∪ diffs).card ≤ (val_prod_le_lem ∪ matrix_linear_eventually_lem_72).card + diffs.card := card_union_le _ _
    have h_step_hyp_23100 : (val_prod_le_lem ∪ matrix_linear_eventually_lem_72).card ≤ val_prod_le_lem.card + matrix_linear_eventually_lem_72.card := card_union_le _ _
    have h_step_hyp_53424 : val_prod_le_lem.card ≤ n * fs.card := card_image_le.trans (by simp [card_product, h_step_hyp_57984])
    have h_step_hyp_43526 : matrix_linear_eventually_lem_72.card ≤ n * n := card_image_le.trans (by simp [h_step_hyp_57984])
    have h_card_le_hyp_422 : diffs.card ≤ (n + 1) * n := card_image_le.trans (by simp [card_product, h_step_hyp_57984])
    have h_le_hyp_7558 : prods.card ≤ n + 1 := card_image_le.trans (by simp)
    have h_eq_hyp_1380 : h_step_hyp_62592.card ≤ n + 1 := card_image_le.trans (by simp)
    have h_step_hyp_37598 : val_prod_le_lem.card ≤ n * (1 + 2 * (𝓑.m + 1) + n + (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1))) :=
      h_step_hyp_53424.trans (Nat.mul_le_mul_left _ (by omega))
    calc Γ.card ≤ (1 + 2 * (𝓑.m + 1) + n + (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1))) +
          n * (1 + 2 * (𝓑.m + 1) + n + (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1))) + 2 * n + n * n +
          (n + 1) * n + 2 * (n + 1) := by omega
      _ ≤ (g + 2) ^ (g + 2) := artin_galois_le_lem_3502 hn hm hg1
      _ ≤ G g := h_le_hyp_724
  ·
    intro f hf
    have h_step_hyp_44150 : G g ≤ G (G g) := hG.1 (by omega)
    suffices h : CoreArithmeticNs42 F 𝓑.t y (G g) (G g * (1 + H)) f from
      artin_galois_prop_lem_2054 h h_step_hyp_44150 (by gcongr)
    have hGH : (0 : ℝ) ≤ G g * (1 + H) := mul_nonneg (Nat.cast_nonneg _) h_mem_hyp_1742
    rcases mem_union.1 hf with hf | hc
    · rcases mem_union.1 hf with hf | hk
      · rcases mem_union.1 hf with hf | hp
        · rcases mem_union.1 hf with hf | hF
          · rcases mem_union.1 hf with hf | hS'
            · rcases mem_union.1 hf with hf | hD
              · rcases mem_union.1 hf with hT | hW
                · rw [mem_singleton.1 hT]
                  exact artin_galois_prop_lem_2054 (artin_galois_exists_lem_984 𝓑.t y) (by omega) hGH
                · obtain ⟨l, -, rfl⟩ := mem_image.1 hW
                  exact hbasis _ (hS.basis l).1
              · obtain ⟨l, -, rfl⟩ := mem_image.1 hD
                exact hbasis _ (hS.basis l).2
            · obtain ⟨a, -, rfl⟩ := mem_image.1 hS'
              rcases Nat.lt_or_ge g 2 with hg2 | hg2
              · exact ((hempty (by omega)).false a).elim
              · exact artin_galois_prop_lem_2862 hG hS hg2 a
          · obtain ⟨⟨e, a, b⟩, hp, rfl⟩ := mem_image.1 hF
            have he : e ≤ n := Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 hp).1)
            rcases Nat.lt_or_ge g 2 with hg2 | hg2
            · have h_step_hyp_16280 : g = 1 := by omega
              subst h_step_hyp_16280
              exact artin_galois_prop_of_card_lem_70 hG hS         he a b
            · exact artin_galois_prop_of_card_lem_90 hG hS hg2 he a b
        · obtain ⟨j, -, rfl⟩ := mem_image.1 hp
          rcases Nat.lt_or_ge g 2 with hg2 | hg2
          · exact ((hempty (by omega)).false j).elim
          · exact artin_galois_prop_lem_1320 hG hS hq hg2 j
      · obtain ⟨j, -, rfl⟩ := mem_image.1 hk
        rcases Nat.lt_or_ge g 2 with hg2 | hg2
        · exact ((hempty (by omega)).false j).elim
        · exact artin_galois_prop_lem_1872 hG hS hq hg2 j
    · obtain ⟨c, hc', rfl⟩ := mem_image.1 hc
      exact hconst c hc'
  ·
    have h_mem_hyp_4288 : ∀ f ∈ fs, f ∈ Γ := fun f h =>
      mem_union_left _ (mem_union_left _ (mem_union_left _ h))
    refine ⟨h_mem_hyp_4288 _ (h_step_hyp_25854 _ (Or.inl rfl)),
      fun l => ⟨h_mem_hyp_4288 _ (h_step_hyp_25854 _ (Or.inr (Or.inl ⟨l, Or.inl rfl⟩))),
      h_mem_hyp_4288 _ (h_step_hyp_25854 _ (Or.inr (Or.inl ⟨l, Or.inr rfl⟩)))⟩,
      fun a => h_mem_hyp_4288 _ (h_step_hyp_25854 _ (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))), fun j => ⟨?_, ?_⟩,
      fun e he a b => h_mem_hyp_4288 _ (h_step_hyp_25854 _ (Or.inr (Or.inr (Or.inr ⟨e, he, a, b, rfl⟩)))),
      fun c hc => mem_union_right _ (mem_image_of_mem _ (hcs' c hc))⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_univ j))))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))

end Corollaries.Curves
