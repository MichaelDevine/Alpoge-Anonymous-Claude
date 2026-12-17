import Proofs.MvPolynomial.MvpolyMatrixDetEq71
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixSubmodule8
import Proofs.Calculus.ComplexDerivDistEq5
import Proofs.Matrix.MatrixSubmoduleLinIndep17
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.J
open Matrix Complex Filter Topology Metric aux_sym_2281.B aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_2902.Ab aux_sym_6671.aux_sym_7103.P
open aux_sym_6671.W (aux_decl_266 aux_decl_190 Int AuxNs292 auxDef_194 aux_sym_8415 auxDef_2239 AuxStruct50 AuxNs79 aux_sym_2804 AuxNs5263 aux_sym_995 aux_sym_4831 aux_sym_10481 aux_sym_3402 aux_sym_816 aux_sym_1372 matrixDef_334)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_2902.MvpolyMatrixNs39 (aux_sym_7230 aux_sym_911)
open aux_sym_6671.N.MatrixDetNs5 (subalgebraComplexAnalyticDef_2)
open MvPolynomial (eval aeval IsHomogeneous)
open aux_sym_9078.aux_sym_3096
open aux_sym_9078 (ex)
variable {D : AuxStruct54} {M k : ℕ} {f : aux_sym_3583 D.n ℝ → ℂ} {x y : aux_sym_3583 D.n ℝ}
theorem aux_le_lem_6188 (aux_sym_3714 : aux_sym_4729.W.AuxNs525.submoduleDef_23) (cn : auxDef_10560) (tr : aux_sym_10769) (aux_sym_4494 : auxDef_8510) (nd : aux_sym_3402) {D₀ : AuxStruct54} (s₀ : auxDef_194 D₀) (n : ℕ) : aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n)) (aux_sym_4729.aux_sym_10314.aux_sym_326 3) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => ∀ (D : AuxStruct54) ι (X Z k : ℕ) f, auxDef_194 D →
    D.n ≤ n → aux_sym_8415 D₀ D ι X X → 0 < k → f ∈ D.aux_sym_4913 → (∀ y ∈ D.X, aux_sym_2804 D k f y ≤ 1) → ∀ x, AuxNs5263 D Z x →
      ∃ y, AuxNs5263 D ((X + 2) ^ c) y ∧ aux_sym_2804 D k f x ≤ (X + Z + 2) ^ (c * k) * aux_sym_2804 D k f y := .up (.aux_sym_1392 (j := 892) (aux_lem_5152 cn tr aux_sym_4494 nd s₀ n) fun R _ s =>
  ⟨aux_sym_4729.A 892 R, le_refl (aux_sym_4729.A 892 R), aux_sym_4729.W.AuxNs525.aux_lem_5152 aux_sym_3714 (aux_sym_4729.aux_sym_10314.aux_iff_lem_965.1 s.1) s.2 s₀⟩)
theorem complex_deriv_eq_zero_lem_11 (aux_sym_1912 : aux_sym_9078.aux_sym_5345) (n : ℕ) : aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n) (aux_sym_4729.aux_sym_10314.aux_sym_326 3) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (C : ℕ) => ∀ e ≤ n, ∀ m : ℕ, ∃ E : Finset (Fin e → ℂ), ↑E ⊆ ball (0 : Fin e → ℂ) 1 ∧
    E.card ≤ C * (m + 1) ^ e ∧ ∀ (f : (Fin e → ℂ) → ℂ) (s : ℝ), DifferentiableOn ℂ f (ball 0 1) → (∀ x ∈ E, f x = 0) →
      (∀ x ∈ ball 0 1, ‖f x‖ ≤ s) → ∀ x, ‖x‖ ≤ 1 / 4 → ‖f x‖ ≤ s * (1 / 2) ^ m := ⟨((n + 9) * (n + 9)) ^ n, aux_sym_4729.aux_sym_10314.AuxNs5923.aux_eq_zero_lem_1655 n⟩
theorem aux_lem_22585 (aux_sym_3714 : aux_sym_4729.W.AuxNs525.submoduleDef_23) (ch : N.aux_sym_8136) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (cn : auxDef_10560) (aux_sym_6249 : aux_sym_4547) (aux_sym_2926 : auxDef_9742) (co : AuxNs317.auxDef_7998) (aux_sym_1912 : aux_sym_9078.aux_sym_5345) : auxDef_1984 := by
  intro tr aux_sym_2468 _ nu hl aux_sym_4494 aux_sym_5344 aux_sym_7769 nd aux_sym_8905 aux_sym_1771 D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := aux_le_lem_6188 aux_sym_3714 cn tr aux_sym_4494 nd s₀ n
  obtain ⟨c₂, -, H₂⟩ := nu n
  obtain ⟨c₃, p₃, H₃⟩ := hl n
  obtain ⟨c₄, H₄⟩ := aux_sym_5344 n
  obtain ⟨h_step_17870, h_step_51510⟩ := aux_sym_7769 n
  obtain ⟨c₆, h_step_8006⟩ := aux_sym_8905 n
  obtain ⟨h_step_6337, h_step_40376⟩ := aux_sym_1771 n
  obtain ⟨h_step_28687, h_step_26739⟩ := complex_deriv_eq_zero_lem_11 aux_sym_1912 n
  obtain ⟨h_step_15014, h_step_29318⟩ : aux_sym_4729.aux_sym_10314.aux_sym_5800 fun W => W + (W + 3) ^ h_step_17870 := .aux_decl_157 <| show aux_sym_5800 _ from by pb
  obtain ⟨e, he⟩ : aux_sym_4729.aux_sym_10314.aux_sym_5800 fun V => ((V + 1 + (V ^ c₁ + 4 * c₃)) ^ h_step_6337 * h_step_28687) ^ 2 * ((h_step_15014 * c₁ + c₂ + 2) * ((V + (V + 1) ^ c₄) ^ c₆ + 1) *
    (2 * n + 1)) ^ (2 * n) * (2 * (V + ((V + (V + 1) ^ c₄) ^ c₆ + 1))) := .aux_decl_157 <| show aux_sym_5800 _ from by pb
  refine ⟨e, fun D ι X k j f aux_sym_2891 hn aux_sym_10091 a li => le_trans ?_ (Nat.mul_le_mul_right _ (he (X + 2) (by omega)))⟩
  have dt := aux_sym_10091.2.2.2.2.1
  have aux_sym_7635 : D.AuxNs199 D 1 := (show aux_sym_5088 (1 : aux_sym_5527 D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one) ▸
    (lv D 3).2 1 (aux_sym_298.aux_sym_9507.aux_lem_7335 (D.aux_sym_5807 3).one_mem)
  have aux_sym_9054 : ∀ B, 0 < B → matrixDef_334 B (1 : aux_sym_5046 D.n ℚ) := fun B p => ⟨1, one_pos, p, fun i j => by rw [one_apply]; split_ifs <;> simp⟩
  have l1 : AuxNs5727 D (D.aux_sym_5807 3) 1 := ⟨le_rfl, by simp, by simp⟩
  obtain ⟨y₁, -, t₁, -⟩ := H₄ D X hn aux_sym_2891 dt 1 1 _ aux_sym_7635 (aux_sym_9054 1 one_pos) (aux_sym_773.ge aux_sym_4150)
  beta_reduce
  obtain ⟨u₀, u1, aux_sym_8753, aux_sym_10939⟩ := h_step_8006 D X hn aux_sym_2891 dt _ ((X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1) y₁ 1 0 t₁
    (le_add_right (congrArg (· ^ c₆) (add_right_comm _ _ _)).le) (by simp) (by simp)
  have aux_sym_5336 : 1 < (X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1 := Nat.succ_lt_succ (by positivity)
  generalize (X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1 = k₀ at u1 aux_sym_8753 aux_sym_10939 aux_sym_5336 ⊢
  have u4 : u₀ y₁ ≠ 0 := fun z => by
    have := aux_sym_10939 y₁ ⟨t₁.1, by rw [sub_self, zero_dotProduct]; positivity⟩
    have q := one_lt_pow₀ ((Nat.one_lt_cast (α := ℝ)).2 aux_sym_5336) three_ne_zero
    simp only [z, zero_mul, zero_div, ContinuousLinearMap.zero_apply, sub_zero, zero_sub, norm_neg, norm_one] at this
    exact this.not_gt ((div_lt_one (one_pos.trans q)).2 q)
  have h_step_45198 := aux_sym_2926 D k₀ u₀ (by omega) ⟨c₆ ^ 2, fun y m => by
    rw [← Real.sq_sqrt (show 0 ≤ aux_decl_156 D y ^ k₀ from pow_nonneg (norm_nonneg _) _), ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (aux_sym_8753 y m) 2⟩
  obtain ⟨s, s1, s2⟩ := h_step_40376 D X hn aux_sym_2891 dt _ 1 ((X + 2) ^ c₁ + 4 * c₃) l1
  have : ∀ p ∈ D.X, ∃ β χ, AuxStruct76 c₃ D 1 p (d := aux_decl_190 D) β χ := fun p m => by
    obtain ⟨d, -, e, h⟩ := H₃ D hn 1 p ⟨⟨⟨by simp, by simp⟩, by simp⟩, mul_one _, one_mulVec _, m⟩
    obtain rfl := e rfl
    exact h
  choose! β χ hc using this
  have en : aux_decl_190 D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  have aux_sym_3055 := Nat.lt_pow_succ_log_self one_lt_two (X + (k + k₀) + 2)
  have aux_sym_2416 := Nat.pow_log_le_self 2 (X + (k + k₀) + 1).succ_ne_zero
  generalize Nat.log 2 (X + (k + k₀) + 2) = l at aux_sym_3055 aux_sym_2416
  have K0 : 0 < k + k₀ := by omega
  obtain ⟨E, -, e2, aux_sym_7858⟩ := h_step_26739 _ en (((l + 1) * h_step_15014 * c₁ + c₂ + 1) * (k + k₀))
  refine aux_le_lem_6716 (l := l + 1) en (le_trans (not_lt.1 fun lt => ?_) ((Nat.mul_le_mul (s1.trans_eq (congrArg (· ^ h_step_6337) (by ring))) e2).trans_eq
    (mul_assoc _ _ _).symm)) (((Nat.add_le_add_left K0 _).trans_eq (add_one_mul _ _).symm).trans ((Nat.mul_le_mul
      (show _ ≤ (h_step_15014 * c₁ + c₂ + 2) * (l + 1) by nlinarith [Nat.zero_le (c₂ * l)]) (show _ ≤ k₀ * (k + 1) by nlinarith)).trans_eq
        (by ring))) (by rw [pow_succ]; nlinarith [Nat.zero_le (X * k), Nat.zero_le (k₀ * k)])
  obtain ⟨u, hu, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun q : LinearIndependent ℂ fun i (p : s × E) => f i (χ p.1.1.2 p.2) =>
    lt.not_ge (by simpa using q.fintype_card_le_finrank)
  have g : D.AuxStruct153 3 k fun x => ∑ i, u i * f i x := aux_iff_lem_1079.1 (sum_lem_197 (fun i => aux_lem_14809 le_rfl (a i)) u)
  obtain ⟨x₀, m₀, n₀⟩ : ∃ x ∈ D.X, (∑ i, u i * f i x) * u₀ x ≠ 0 := by
    by_contra! z
    exact (aux_sym_4779 aux_sym_10256 _ g.1 _ u1.1 z).elim (fun q => hi (Fintype.linearIndependent_iff.1 li u (funext fun x =>
      (Finset.sum_apply _ _ _).trans (q _ x.2)) i)) fun q => u4 (q _ t₁.1)
  obtain ⟨z, f1, f2, x, m, aux_sym_2616⟩ := complex_le_lem_11 cn (aux_lem_6664 g u1) (aux_lem_18513 ch cn aux_sym_6249 co (aux_lem_6664 g u1) (AuxNs317.aux_lem_19330 aux_sym_6249 three_pos g h_step_45198)) m₀ n₀
  have v0 : ∀ p ∈ s, ∀ a ∈ E, (z • fun x => (∑ i, u i * f i x) * u₀ x) (χ p.2 a) = 0 := fun p o a o' => mul_eq_zero_of_right _
    (mul_eq_zero_of_left ((Finset.sum_apply _ _ _).symm.trans (congrFun hu (⟨p, o⟩, ⟨a, o'⟩))) _)
  generalize (z • fun x => (∑ i, u i * f i x) * u₀ x) = F at f1 f2 aux_sym_2616 v0
  obtain ⟨y, t, q⟩ := H₁ D ι X _ _ F aux_sym_2891 hn aux_sym_10091 K0 f1.1 f2 x (by_contra fun aux_sym_4826 => (aux_sym_2616.trans_le (h_step_51510 D X hn aux_sym_2891 dt _ 1 1 1 _ 1 F l1 aux_sym_7635
    (mul_one _) (aux_sym_9054 1 one_pos) K0 (aux_lem_14809 le_rfl f1) (fun y m => f2 y m.1) x (aux_sym_773.ge m) aux_sym_4826)).not_gt (by
      rw [Nat.cast_one]; linarith [Real.exp_neg_one_lt_d9]))
  obtain ⟨γ, i, p, hp, -, -, cl⟩ := s2 1 y aux_sym_7635 (aux_sym_9054 _ (by omega)) (aux_sym_773.ge t.1).2 (aux_lem_29221 t (Nat.le_add_right _ _))
  have := aux_decl_367 cn aux_sym_2468 (fun x m y m' => let h := H₂ D hn x m y m'; ⟨h.1, h.2.1, h.2.2.1⟩) (hc _ cl.1) f1.1 f2 (fun r d => aux_sym_7858 _ r d
    fun a o => by rw [aux_sym_3836, v0 p hp a o, zero_mul, zero_div]) (aux_sym_9938 (aux_sym_298.aux_sym_9507.aux_lem_7335 i) t.1)
      ((mul_le_mul_of_nonneg_left cl.2 c₃.cast_nonneg).trans (by
        have : (1 : ℝ) ≤ c₃ := Nat.one_le_cast.2 p₃
        have := Nat.cast_nonneg (α := ℝ) ((X + 2) ^ c₁)
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith))
  rw [aux_eq_lem_3502 cn f1 i t.1] at this
  refine (aux_sym_2616.trans_le (q.trans (mul_le_mul_of_nonneg_left this (by positivity)))).not_ge (aux_le_lem_4424 (by positivity) ?_ K0)
  rw [pow_mul]
  exact_mod_cast le_trans (by beta_reduce; rw [show X + (k + k₀) + 2 + 3 = X + 1 + 1 + (k + k₀) + 1 + 2 by ring]; omega)
    ((h_step_29318 (X + (k + k₀) + 2) (by omega)).trans (Nat.pow_le_pow_left aux_sym_3055.le _))
end aux_sym_6671.aux_sym_10278.J
