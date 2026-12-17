module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly64
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly75
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe48

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_4157 Finset
open AuxNs6523

section Main
variable {F : Type} [Field F] [NumberField F]

private theorem aux_le_lem_2547 {g : ℕ} (hg : 1 ≤ g) {H : ℝ} (hH : 0 ≤ H) :
    aux_decl_725 g H ≤ ((g : ℝ) + 2) ^ (g + 2) * (1 + H) := by
  unfold aux_decl_725
  have aux_sym_7560 := log_le_lem_320
  rcases Nat.lt_or_ge g 3 with h | h
  · interval_cases g
    · have h4 : Real.log (2 * ((1 : ℕ) : ℝ) + 2) = 2 * Real.log 2 := by
        rw [show (2 * ((1 : ℕ) : ℝ) + 2) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [h4]
      norm_num
      nlinarith
    · have aux_sym_10106 : Real.log (2 * ((2 : ℕ) : ℝ) + 2) ≤ 3 * Real.log 2 := by
        rw [← Real.log_rpow (by norm_num)]
        exact Real.log_le_log (by norm_num) (by norm_num)
      norm_num at aux_sym_10106 ⊢
      nlinarith
  · have hg3 : (3 : ℝ) ≤ g := by exact_mod_cast h
    have hL : Real.log (2 * (g : ℝ) + 2) ≤ 2 * g + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * g + 2 by linarith)
      linarith
    have h_step_14704 : 0 ≤ Real.log (2 * (g : ℝ) + 2) := Real.log_nonneg (by linarith)
    have aux_sym_5406 : ((g : ℝ) + 2) ^ 5 ≤ ((g : ℝ) + 2) ^ (g + 2) :=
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

private theorem coeff_le_lem_25 (c : F) (j : ℕ) : ht ((C c : F[X]).coeff j) ≤ ht c := by
  rw [coeff_C]
  split_ifs
  · exact le_rfl
  · simp [aux_sym_6339]

private theorem poly_coeff_le_lem_8 (c : F) (k j : ℕ) :
    ht ((C c * X ^ k : F[X]).coeff j) ≤ ht c := by
  rw [coeff_C_mul_X_pow]
  split_ifs
  · exact le_rfl
  · simp [aux_sym_6339]

private theorem poly_coeff_le_lem_74 (k j : ℕ) : ht ((X ^ k : F[X]).coeff j) ≤ 0 := by
  rw [coeff_X_pow]
  split_ifs <;> simp

private theorem poly_coeff_le_lem_50 (v : F) (j : ℕ) : ht ((X - C v : F[X]).coeff j) ≤ ht v := by
  rw [coeff_sub, coeff_X, coeff_C]
  rcases j with _ | _ | j <;> simp [aux_sym_6339]

private theorem poly_coeff_le_lem_70 (v : F) (j : ℕ) : ht ((C v - X : F[X]).coeff j) ≤ ht v := by
  rw [coeff_sub, coeff_X, coeff_C]
  rcases j with _ | _ | j <;> simp [aux_sym_6339]

private theorem aux_sym_2843 {e g : ℕ} (he : e ≤ g) : ht (e : F) ≤ Real.log (g + 1) := by
  have h := log_lem_44 (F := F) (e : ℤ)
  push_cast at h
  rw [h]
  apply Real.log_le_log (by positivity)
  rw [abs_of_nonneg (by positivity)]
  have : (e : ℝ) ≤ g := by exact_mod_cast he
  apply max_le <;> linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]

end Main

section Cases
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem aeval_sum_of_poly_lem_3 {G : ℕ → ℕ} (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {ι : Type} [Fintype ι]
    {t y : K} (aux_sym_6778 : Transcendental F t) {g : ℕ} (hg2 : 2 ≤ g) (hc : Fintype.card ι ≤ g)
    {H Hc : ℝ} (hH : 0 ≤ H) (h_step_30118 : 0 ≤ Hc)
    (h_step_11185 : Hc ≤ 2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * Real.log (g + 1))
    (f : ι → K) (hf : ∀ l, aux_sym_96 F t y g H (f l)) (P : ι → F[X]) (hP : ∀ l, (P l).natDegree ≤ g)
    (h_step_35345 : ∀ l j, ht ((P l).coeff j) ≤ Hc) (E : F[X]) (h_step_4308 : E ≠ 0) (hE : E.natDegree ≤ 1)
    (h_step_29080 : ∀ j, ht (E.coeff j) ≤ Hc) :
    aux_sym_96 F t y (G g) (G g * (1 + H)) ((∑ l, aeval t (P l) * f l) / aeval t E) := by
  classical
  have h_step_2695 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h_step_54496 : ((g : ℝ) + 2) ^ (g + 2) ≤ G g := by exact_mod_cast h_step_2695
  refine aux_lem_21971 (log_card_of_poly_lem aux_sym_6778 (by omega) hH h_step_30118 f hf P hP h_step_35345 E h_step_4308 hE h_step_29080) ?_ ?_
  · calc (Fintype.card ι + 2) * g + 1 ≤ (g + 2) * g + 1 := by gcongr
      _ ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := h_step_2695
  · calc _ ≤ ((g : ℝ) + 2) ^ (g + 2) * (1 + H) := log_le_lem_836 hg2 hc hH h_step_30118 h_step_11185
      _ ≤ G g * (1 + H) := by gcongr

variable {G : ℕ → ℕ} {𝓑 : AuxNs143 F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
  {q : 𝓑.AuxNs73 → aux_decl_252 F K}

private theorem log_le_lem_718 (hg : 1 ≤ g) (hH : 0 ≤ H) :
    H ≤ 2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * Real.log (g + 1) := by
  have : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have h_step_14704 : 0 ≤ Real.log ((g : ℝ) + 1) := Real.log_nonneg (by linarith)
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) this 3]

private theorem aux_lem_30601 (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (hS : AuxNs302 𝓑 P₀ y g H) (hg2 : 2 ≤ g)
    (a : 𝓑.AuxNs73) :
    aux_sym_96 F 𝓑.t y (G g) (G g * (1 + H)) (𝓑.s a) := by
  have hH : 0 ≤ H := le_of_poly_lem_35 hS
  have hk : (a.2 : ℕ) ≤ g := by
    have := a.2.isLt
    have := hS.aux_sym_1636 a.1
    omega
  have key := aeval_sum_of_poly_lem_3 hG (ι := Unit) 𝓑.transcendental hg2 (by simp; omega) hH le_rfl
    (le_trans hH (log_le_lem_718 (by omega) hH)) (fun _ => 𝓑.dual a.1)
    (fun _ => (hS.basis a.1).2)
    (fun _ => X ^ (a.2 : ℕ)) (fun _ => (natDegree_X_pow_le _).trans hk)
    (fun _ j => poly_coeff_le_lem_74 _ j) 1 one_ne_zero (by simp)
    (fun j => by rw [coeff_one]; split_ifs <;> simp)
  simpa [AuxNs143.s] using key

private theorem of_card_lem_72 (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (hS : AuxNs302 𝓑 P₀ y 1 H) {e : ℕ}
    (he : e ≤ Fintype.card 𝓑.AuxNs73) (a b : Fin (𝓑.m + 1)) :
    aux_sym_96 F 𝓑.t y (G 1) (G 1 * (1 + H)) (algHomEvalSumDef_5 𝓑 e a b) := by
  have hH : 0 ≤ H := le_of_poly_lem_35 hS
  have hm0 : 𝓑.m = 0 := by have := le_of_poly_lem_127 hS; omega
  have aux_sym_1930 : Fintype.card 𝓑.AuxNs73 = 0 := card_eq_zero_of_poly_lem hS
  have he0 : e = 0 := by omega
  subst he0
  have h_step_4308 : (C ((0 : ℕ) : F) - X : F[X]) ≠ 0 := by
    rw [Nat.cast_zero, map_zero, zero_sub, neg_ne_zero]
    exact X_ne_zero
  have aux_sym_4735 : (C ((0 : ℕ) : F) - X : F[X]).natDegree ≤ 1 := by
    rw [Nat.cast_zero, map_zero, zero_sub, natDegree_neg, natDegree_X]
  have key := alg_hom_log_of_poly_lem 𝓑.transcendental hH le_rfl (hS.basis 0).2
    ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) (C ((0 : ℕ) : F) - X) h_step_4308 aux_sym_4735
    (fun j => (poly_coeff_le_lem_70 _ j).trans (by simp))
  have hsum : (∑ l, 𝓑.dual l * algebraMap F K ((𝓑.table l b a).eval ((0 : ℕ) : F))) =
      𝓑.dual 0 * algebraMap F K ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) :=
    Finset.sum_eq_single 0
      (fun l _ hl => absurd (Fin.ext (by rw [Fin.val_zero]; have := l.isLt; omega)) hl)
      (by simp)
  have heq : algHomEvalSumDef_5 𝓑 0 a b =
      algebraMap F K ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) * 𝓑.dual 0 /
        aeval 𝓑.t (C ((0 : ℕ) : F) - X) := by
    simp only [algHomEvalSumDef_5]
    rw [hsum, mul_comm]
    simp
  rw [heq]
  have aux_sym_4939 : (1 + 2) ^ (1 + 2) ≤ G 1 := hG.2 1
  refine aux_lem_21971 key (by omega) ?_
  have h_step_27671 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have h_step_24489 : ht ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) ≤ 3 * H + 2 := by
    have := log_eval_le_of_poly_lem hS 0 b a 0
    simp only [Nat.cast_zero, Real.log_zero, mul_zero, add_zero, Nat.cast_one] at this ⊢
    norm_num at this
    linarith
  have aux_sym_7560 := log_le_lem_320
  have h_step_46551 : (27 : ℝ) ≤ G 1 := by exact_mod_cast aux_sym_4939
  nlinarith

private theorem of_card_lem_91 (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (hS : AuxNs302 𝓑 P₀ y g H) (hg2 : 2 ≤ g) {e : ℕ}
    (he : e ≤ Fintype.card 𝓑.AuxNs73) (a b : Fin (𝓑.m + 1)) :
    aux_sym_96 F 𝓑.t y (G g) (G g * (1 + H)) (algHomEvalSumDef_5 𝓑 e a b) := by
  have hH : 0 ≤ H := le_of_poly_lem_35 hS
  have hm : 𝓑.m + 1 ≤ g := le_of_poly_lem_127 hS
  have hn : Fintype.card 𝓑.AuxNs73 ≤ g := hS.card_le
  set L := Real.log ((g : ℝ) + 1) with hL
  have h_step_14704 : 0 ≤ L := Real.log_nonneg (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have h_step_4614 : Real.log e ≤ L := by
    rcases Nat.eq_zero_or_pos e with he0 | he0
    · rw [he0, Nat.cast_zero, Real.log_zero]
      exact h_step_14704
    · exact Real.log_le_log (by exact_mod_cast he0)
        (by have : (e : ℝ) ≤ g := by exact_mod_cast he.trans hn
            linarith)
  have h_step_11388 : Real.log (2 * g + 1) ≤ 2 * L := by
    have hp : Real.log (((g : ℝ) + 1) ^ 2) = 2 * Real.log ((g : ℝ) + 1) := by
      rw [Real.log_pow]; norm_num
    rw [hL, ← hp]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h_step_28347 : L ≤ Real.log (2 * g + 1) :=
    Real.log_le_log (by positivity) (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have h_step_56149 : 0 ≤ Real.log e := Real.log_natCast_nonneg e
  set Hc : ℝ := (2 * g + 1) * H + g * (2 * g + 1) * Real.log e + Real.log (2 * g + 1) with h_step_3871
  have t1 : 0 ≤ (2 * (g : ℝ) + 1) * H := mul_nonneg (by positivity) hH
  have t2 : 0 ≤ (g : ℝ) * (2 * g + 1) * Real.log e := mul_nonneg (by positivity) h_step_56149
  have h_step_30118 : 0 ≤ Hc := by rw [h_step_3871]; linarith
  have h_step_11185 : Hc ≤ 2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * L := by
    have h_step_48572 : (2 : ℝ) ≤ g := by exact_mod_cast hg2
    have h1 : (2 * (g : ℝ) + 1) * H ≤ 2 * g ^ 3 * H := by
      apply mul_le_mul_of_nonneg_right _ hH
      have h4 : (0 : ℝ) ≤ (g : ℝ) ^ 2 - 4 := by nlinarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ g) h4]
    have h2 : (g : ℝ) * (2 * g + 1) * Real.log e ≤ g * (2 * g + 1) * L := by
      gcongr
    nlinarith
  have h_step_29080 : ∀ j, ht ((C (e : F) - X : F[X]).coeff j) ≤ Hc := fun j =>
    (poly_coeff_le_lem_70 _ j).trans ((aux_sym_2843 (he.trans hn)).trans (by rw [h_step_3871]; linarith))
  have h_step_4308 : (C (e : F) - X : F[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p : F[X] => p.coeff 1) h
    simp at this
  have aux_sym_4735 : (C (e : F) - X : F[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
  have key := aeval_sum_of_poly_lem_3 hG (ι := Fin (𝓑.m + 1)) 𝓑.transcendental hg2 (by simp; omega)
    hH h_step_30118 h_step_11185 (fun l => 𝓑.dual l) (fun l => (hS.basis l).2)
    (fun l => C ((𝓑.table l b a).eval (e : F))) (fun l => (natDegree_C _).le.trans (by omega))
    (fun l j => (coeff_le_lem_25 _ j).trans (log_eval_le_of_poly_lem hS l b a e)) (C (e : F) - X) h_step_4308 aux_sym_4735 h_step_29080
  have heq : algHomEvalSumDef_5 𝓑 e a b =
      (∑ l, aeval 𝓑.t (C ((𝓑.table l b a).eval (e : F))) * 𝓑.dual l) /
        aeval 𝓑.t (C (e : F) - X) := by
    simp [algHomEvalSumDef_5, aeval_C, mul_comm]
  rw [heq]
  exact key

private theorem aux_lem_13319 (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (hS : AuxNs302 𝓑 P₀ y g H)
    (hq : ∀ j, AuxNs5089 𝓑 y H (q j))
    (hg2 : 2 ≤ g) (j : 𝓑.AuxNs73) : aux_sym_96 F 𝓑.t y (G g) (G g * (1 + H)) (algHomSumDef_2 𝓑 q j) := by
  have hH : 0 ≤ H := le_of_poly_lem_35 hS
  have hn : Fintype.card 𝓑.AuxNs73 ≤ g := hS.card_le
  have h_step_14704 : 0 ≤ Real.log ((g : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_step_30118 : 0 ≤ 2 * ((g : ℝ) ^ 3 * H + g * Real.log (g + 1)) := by positivity
  have hX : 2 * ((g : ℝ) ^ 3 * H + g * Real.log (g + 1)) ≤
      2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * Real.log (g + 1) := by
    have : (2 * (g : ℝ)) * Real.log (g + 1) ≤ (2 * g ^ 2 + g + 2) * Real.log (g + 1) := by
      apply mul_le_mul_of_nonneg_right _ h_step_14704
      nlinarith
    nlinarith
  have key := aeval_sum_of_poly_lem_3 hG (ι := 𝓑.AuxNs73) 𝓑.transcendental hg2 hn hH h_step_30118 hX
    (fun a => 𝓑.dual a.1) (fun a => (hS.basis a.1).2)
    (fun a => C (matrixDef_272 𝓑 q a j) * X ^ (a.2 : ℕ))
    (fun a => (natDegree_C_mul_X_pow_le _ _).trans (by
      have := a.2.isLt
      have := hS.aux_sym_1636 a.1
      omega))
    (fun a i => (poly_coeff_le_lem_8 _ _ _).trans (log_le_of_poly_lem_7 hS hq a j))
    1 one_ne_zero (by simp)
    (fun i => by rw [coeff_one]; split_ifs <;> simpa using h_step_30118)
  have heq : algHomSumDef_2 𝓑 q j = (∑ a, aeval 𝓑.t (C (matrixDef_272 𝓑 q a j) *
      X ^ (a.2 : ℕ)) * 𝓑.dual a.1) / aeval 𝓑.t (1 : F[X]) := by
    simp [algHomSumDef_2, AuxNs143.s, aeval_C, mul_assoc]
  rw [heq]
  exact key

private theorem aux_lem_19935 (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (hS : AuxNs302 𝓑 P₀ y g H)
    (hq : ∀ j, AuxNs5089 𝓑 y H (q j))
    (hg2 : 2 ≤ g) (j : 𝓑.AuxNs73) : aux_sym_96 F 𝓑.t y (G g) (G g * (1 + H)) (algHomSumDef_4 𝓑 q j) := by
  have hH : 0 ≤ H := le_of_poly_lem_35 hS
  have hm : 𝓑.m + 1 ≤ g := le_of_poly_lem_127 hS
  have aux_sym_6589 : ∀ f, (f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual) →
      ht (aux_sym_42 (q j) f) ≤ H := fun f hf => ((hq j).2.2 f hf).2
  have key := aeval_sum_of_poly_lem_3 hG (ι := Fin (𝓑.m + 1)) 𝓑.transcendental hg2 (by simp; omega) hH
    hH (log_le_lem_718 (by omega) hH) (fun l => 𝓑.ω l) (fun l => (hS.basis l).1)
    (fun l => C (aux_sym_42 (q j) (𝓑.dual l))) (fun l => (natDegree_C _).le.trans (by omega))
    (fun l i => (coeff_le_lem_25 _ i).trans (aux_sym_6589 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))))
    (X - C (aux_sym_42 (q j) 𝓑.t)) (X_sub_C_ne_zero _) (natDegree_X_sub_C _).le
    (fun i => (poly_coeff_le_lem_50 _ i).trans (aux_sym_6589 _ (Or.inl rfl)))
  have heq : algHomSumDef_4 𝓑 q j = (∑ l, aeval 𝓑.t (C (aux_sym_42 (q j) (𝓑.dual l))) * 𝓑.ω l) /
      aeval 𝓑.t (X - C (aux_sym_42 (q j) 𝓑.t)) := by
    simp [algHomSumDef_4, aeval_C]
  rw [heq]
  exact key

private theorem aux_le_lem_9964 {n M g : ℕ} (hn : n ≤ g) (hM : M ≤ g) (hg : 1 ≤ g) :
    (1 + 2 * M + n + (n + 1) * (M * M)) + n * (1 + 2 * M + n + (n + 1) * (M * M)) + 2 * n +
      n * n + (n + 1) * n + 2 * (n + 1) ≤ (g + 2) ^ (g + 2) :=
  calc _ ≤ (1 + 2 * g + g + (g + 1) * (g * g)) + g * (1 + 2 * g + g + (g + 1) * (g * g)) + 2 * g +
        g * g + (g + 1) * g + 2 * (g + 1) := by gcongr
    _ = g ^ 4 + 2 * g ^ 3 + 6 * g ^ 2 + 9 * g + 3 := by ring
    _ ≤ (g + 2) ^ (g + 2) := aux_le_lem_1155 hg

end Cases

theorem aux_lem_31958 : numberFieldPolyFinsetDef_8 := by
  classical
  intro G hG F K _ _ _ _ 𝓑 P₀ y g H q hS hq hN
  have hm : 𝓑.m + 1 ≤ g := le_of_poly_lem_127 hS
  have hH : 0 ≤ H := le_of_poly_lem_35 hS
  have hg1 : 1 ≤ g := by omega
  have hn : Fintype.card 𝓑.AuxNs73 ≤ g := hS.card_le
  have h_step_2695 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h_step_54496 : ((g : ℝ) + 2) ^ (g + 2) ≤ G g := by exact_mod_cast h_step_2695
  have h_step_47354 : g + 1 ≤ G g := by
    calc g + 1 ≤ (g + 2) ^ 1 := by rw [pow_one]; omega
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := h_step_2695
  have h_step_21721 : (0 : ℝ) ≤ 1 + H := by linarith
  set n := Fintype.card 𝓑.AuxNs73 with h_step_51294
  set L := Real.log ((g : ℝ) + 1) with hL
  have h_step_14704 : 0 ≤ L := Real.log_nonneg (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  let h_step_15219 : Finset K := {𝓑.t}
  let h_step_2114 : Finset K := univ.image 𝓑.ω
  let h_step_45976 : Finset K := univ.image 𝓑.dual
  let h_step_11602 : Finset K := univ.image 𝓑.s
  let h_step_53026 : Finset K := ((range (n + 1)) ×ˢ (univ : Finset (Fin (𝓑.m + 1) × Fin (𝓑.m + 1)))).image
      (fun p => algHomEvalSumDef_5 𝓑 p.1 p.2.1 p.2.2)
  let fs : Finset K := h_step_15219 ∪ h_step_2114 ∪ h_step_45976 ∪ h_step_11602 ∪ h_step_53026
  let aux_sym_5600 : Finset F := ((univ : Finset 𝓑.AuxNs73) ×ˢ fs).image (fun p => aux_sym_42 (q p.1) p.2)
  let aux_sym_4583 : Finset F :=
    (univ : Finset (𝓑.AuxNs73 × 𝓑.AuxNs73)).image (fun p => matrixDef_272 𝓑 q p.1 p.2)
  let diffs : Finset F := (range (n + 1) ×ˢ (univ : Finset 𝓑.AuxNs73)).image
    (fun p : ℕ × 𝓑.AuxNs73 => ((p.1 : F) - aux_sym_42 (q p.2) 𝓑.t)⁻¹)
  let prods : Finset F := (range (n + 1)).image (fun e : ℕ => ∏ j, ((e : F) - aux_sym_42 (q j) 𝓑.t))
  let h_step_55416 : Finset F :=
    (range (n + 1)).image (fun e : ℕ => (∏ j, ((e : F) - aux_sym_42 (q j) 𝓑.t))⁻¹)
  let cs : Finset F := aux_sym_5600 ∪ aux_sym_4583 ∪ diffs ∪ prods ∪ h_step_55416
  let h_step_37004 : Finset K := univ.image (algHomSumDef_2 𝓑 q)
  let h_step_22 : Finset K := univ.image (algHomSumDef_4 𝓑 q)
  let Γ : Finset K := fs ∪ h_step_37004 ∪ h_step_22 ∪ cs.image (algebraMap F K)
  have h_step_18389 : ∀ f ∈ fs, f = 𝓑.t ∨ (∃ l, f = 𝓑.ω l ∨ f = 𝓑.dual l) ∨ (∃ a, f = 𝓑.s a) ∨
      ∃ e ≤ n, ∃ a b, f = algHomEvalSumDef_5 𝓑 e a b := by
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
  have hcs : ∀ c ∈ cs, cardProdDef_3 𝓑 q c := by
    intro c hc
    rcases mem_union.1 hc with hc | hc
    · rcases mem_union.1 hc with hc | hc
      · rcases mem_union.1 hc with hc | hc
        · rcases mem_union.1 hc with hc | hc
          · obtain ⟨⟨j, f⟩, hp, rfl⟩ := mem_image.1 hc
            exact Or.inl ⟨j, f, h_step_18389 f (mem_product.1 hp).2, rfl⟩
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
  have hconst : ∀ c ∈ cs, aux_sym_96 F 𝓑.t y (G g) (G g * (1 + H)) (algebraMap F K c) := by
    intro c hc
    refine aux_lem_21971 (alg_hom_lem_25 𝓑.t y c) (Nat.zero_le _) ?_
    calc ht c ≤ aux_decl_725 g H := le_of_poly_lem_113 hS hq hN (hcs c hc)
      _ ≤ ((g : ℝ) + 2) ^ (g + 2) * (1 + H) := aux_le_lem_2547 hg1 hH
      _ ≤ G g * (1 + H) := by gcongr
  have hbasis : ∀ f, aux_sym_96 F 𝓑.t y g H f → aux_sym_96 F 𝓑.t y (G g) (G g * (1 + H)) f := by
    intro f hf
    refine aux_lem_21971 hf (by omega) ?_
    have : (g : ℝ) + 1 ≤ G g := by exact_mod_cast h_step_47354
    nlinarith
  have hempty : g = 1 → IsEmpty 𝓑.AuxNs73 := by
    intro h1
    subst h1
    exact Fintype.card_eq_zero_iff.1 (card_eq_zero_of_poly_lem hS)
  have h_step_22853 : ∀ f, (f = 𝓑.t ∨ (∃ l, f = 𝓑.ω l ∨ f = 𝓑.dual l) ∨ (∃ a, f = 𝓑.s a) ∨
      ∃ e ≤ n, ∃ a b, f = algHomEvalSumDef_5 𝓑 e a b) → f ∈ fs := by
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
  have hcs' : ∀ c, cardProdDef_3 𝓑 q c → c ∈ cs := by
    rintro c (⟨j, f, hf, rfl⟩ | ⟨a, j, rfl⟩ | ⟨e, he, ⟨j, rfl⟩ | rfl | rfl⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_image.2 ⟨(j, f), mem_product.2 ⟨mem_univ _, h_step_22853 f hf⟩, rfl⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.2 ⟨(a, j), mem_univ _, rfl⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.2 ⟨(e, j), mem_product.2 ⟨mem_range.2 (by omega), mem_univ _⟩, rfl⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨e, mem_range.2 (by omega), rfl⟩))
    · exact mem_union_right _ (mem_image.2 ⟨e, mem_range.2 (by omega), rfl⟩)
  refine ⟨Γ, ?_, ?_, ?_, by omega⟩
  ·
    have c1 : Γ.card ≤ (fs ∪ h_step_37004 ∪ h_step_22).card + (cs.image (algebraMap F K)).card := card_union_le _ _
    have c2 : (fs ∪ h_step_37004 ∪ h_step_22).card ≤ (fs ∪ h_step_37004).card + h_step_22.card := card_union_le _ _
    have aux_sym_10146 : (fs ∪ h_step_37004).card ≤ fs.card + h_step_37004.card := card_union_le _ _
    have aux_sym_10046 : fs.card ≤ (h_step_15219 ∪ h_step_2114 ∪ h_step_45976 ∪ h_step_11602).card + h_step_53026.card := card_union_le _ _
    have aux_sym_4544 : (h_step_15219 ∪ h_step_2114 ∪ h_step_45976 ∪ h_step_11602).card ≤ (h_step_15219 ∪ h_step_2114 ∪ h_step_45976).card + h_step_11602.card := card_union_le _ _
    have aux_sym_6327 : (h_step_15219 ∪ h_step_2114 ∪ h_step_45976).card ≤ (h_step_15219 ∪ h_step_2114).card + h_step_45976.card := card_union_le _ _
    have aux_sym_6317 : (h_step_15219 ∪ h_step_2114).card ≤ h_step_15219.card + h_step_2114.card := card_union_le _ _
    have aux_sym_4986 : h_step_15219.card = 1 := card_singleton _
    have aux_sym_9575 : h_step_2114.card ≤ 𝓑.m + 1 := card_image_le.trans (by simp)
    have aux_sym_6475 : h_step_45976.card ≤ 𝓑.m + 1 := card_image_le.trans (by simp)
    have aux_sym_7589 : h_step_11602.card ≤ n := card_image_le.trans (by simp [h_step_51294])
    have h_step_50904 : h_step_53026.card ≤ (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1)) :=
      card_image_le.trans (by simp [card_product])
    have h_step_12742 : h_step_37004.card ≤ n := card_image_le.trans (by simp [h_step_51294])
    have h_step_53357 : h_step_22.card ≤ n := card_image_le.trans (by simp [h_step_51294])
    have h_step_36117 : (cs.image (algebraMap F K)).card ≤ cs.card := card_image_le
    have h_step_19698 : cs.card ≤ (aux_sym_5600 ∪ aux_sym_4583 ∪ diffs ∪ prods).card + h_step_55416.card := card_union_le _ _
    have h_step_19068 : (aux_sym_5600 ∪ aux_sym_4583 ∪ diffs ∪ prods).card ≤ (aux_sym_5600 ∪ aux_sym_4583 ∪ diffs).card + prods.card :=
      card_union_le _ _
    have h_step_1624 : (aux_sym_5600 ∪ aux_sym_4583 ∪ diffs).card ≤ (aux_sym_5600 ∪ aux_sym_4583).card + diffs.card := card_union_le _ _
    have h_step_20451 : (aux_sym_5600 ∪ aux_sym_4583).card ≤ aux_sym_5600.card + aux_sym_4583.card := card_union_le _ _
    have h_step_47305 : aux_sym_5600.card ≤ n * fs.card := card_image_le.trans (by simp [card_product, h_step_51294])
    have h_step_38433 : aux_sym_4583.card ≤ n * n := card_image_le.trans (by simp [h_step_51294])
    have h_step_54921 : diffs.card ≤ (n + 1) * n := card_image_le.trans (by simp [card_product, h_step_51294])
    have h_step_27012 : prods.card ≤ n + 1 := card_image_le.trans (by simp)
    have h_step_8032 : h_step_55416.card ≤ n + 1 := card_image_le.trans (by simp)
    have h_step_33191 : aux_sym_5600.card ≤ n * (1 + 2 * (𝓑.m + 1) + n + (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1))) :=
      h_step_47305.trans (Nat.mul_le_mul_left _ (by omega))
    calc Γ.card ≤ (1 + 2 * (𝓑.m + 1) + n + (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1))) +
          n * (1 + 2 * (𝓑.m + 1) + n + (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1))) + 2 * n + n * n +
          (n + 1) * n + 2 * (n + 1) := by omega
      _ ≤ (g + 2) ^ (g + 2) := aux_le_lem_9964 hn hm hg1
      _ ≤ G g := h_step_2695
  ·
    intro f hf
    have h_step_39004 : G g ≤ G (G g) := hG.1 (by omega)
    suffices h : aux_sym_96 F 𝓑.t y (G g) (G g * (1 + H)) f from
      aux_lem_21971 h h_step_39004 (by gcongr)
    have hGH : (0 : ℝ) ≤ G g * (1 + H) := mul_nonneg (Nat.cast_nonneg _) h_step_21721
    rcases mem_union.1 hf with hf | hc
    · rcases mem_union.1 hf with hf | hk
      · rcases mem_union.1 hf with hf | hp
        · rcases mem_union.1 hf with hf | hF
          · rcases mem_union.1 hf with hf | hS'
            · rcases mem_union.1 hf with hf | hD
              · rcases mem_union.1 hf with hT | hW
                · rw [mem_singleton.1 hT]
                  exact aux_lem_21971 (aux_lem_31758 𝓑.t y) (by omega) hGH
                · obtain ⟨l, -, rfl⟩ := mem_image.1 hW
                  exact hbasis _ (hS.basis l).1
              · obtain ⟨l, -, rfl⟩ := mem_image.1 hD
                exact hbasis _ (hS.basis l).2
            · obtain ⟨a, -, rfl⟩ := mem_image.1 hS'
              rcases Nat.lt_or_ge g 2 with hg2 | hg2
              · exact ((hempty (by omega)).false a).elim
              · exact aux_lem_30601 hG hS hg2 a
          · obtain ⟨⟨e, a, b⟩, hp, rfl⟩ := mem_image.1 hF
            have he : e ≤ n := Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 hp).1)
            rcases Nat.lt_or_ge g 2 with hg2 | hg2
            · have h_step_14340 : g = 1 := by omega
              subst h_step_14340
              exact of_card_lem_72 hG hS         he a b
            · exact of_card_lem_91 hG hS hg2 he a b
        · obtain ⟨j, -, rfl⟩ := mem_image.1 hp
          rcases Nat.lt_or_ge g 2 with hg2 | hg2
          · exact ((hempty (by omega)).false j).elim
          · exact aux_lem_13319 hG hS hq hg2 j
      · obtain ⟨j, -, rfl⟩ := mem_image.1 hk
        rcases Nat.lt_or_ge g 2 with hg2 | hg2
        · exact ((hempty (by omega)).false j).elim
        · exact aux_lem_19935 hG hS hq hg2 j
    · obtain ⟨c, hc', rfl⟩ := mem_image.1 hc
      exact hconst c hc'
  ·
    have h_step_55127 : ∀ f ∈ fs, f ∈ Γ := fun f h =>
      mem_union_left _ (mem_union_left _ (mem_union_left _ h))
    refine ⟨h_step_55127 _ (h_step_22853 _ (Or.inl rfl)),
      fun l => ⟨h_step_55127 _ (h_step_22853 _ (Or.inr (Or.inl ⟨l, Or.inl rfl⟩))),
      h_step_55127 _ (h_step_22853 _ (Or.inr (Or.inl ⟨l, Or.inr rfl⟩)))⟩,
      fun a => h_step_55127 _ (h_step_22853 _ (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))), fun j => ⟨?_, ?_⟩,
      fun e he a b => h_step_55127 _ (h_step_22853 _ (Or.inr (Or.inr (Or.inr ⟨e, he, a, b, rfl⟩)))),
      fun c hc => mem_union_right _ (mem_image_of_mem _ (hcs' c hc))⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_univ j))))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))

end AuxNs3019.AuxNs6255
