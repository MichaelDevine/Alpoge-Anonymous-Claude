import Proofs.Finset.ExpFinsetCardEq2
import Proofs.Matrix.MatrixComplexAnalyticLe
import Proofs.Matrix.MatrixDetComplex39

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_3620
namespace AuxNs931
open aux_sym_9078 Finset Matrix AuxNs6402.A
open AuxNs6402 (aux_sym_6047 W listDef_44)
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184)
open scoped ContDiff Real
variable {g : ℕ}

theorem complex_lem_265 {X : Type} {P : (X → ℂ) → Prop} (hc : ∀ z, P fun _ => z) {S : X → aux_sym_3628 g} (hS : ∀ i j, P fun x => S x i j)
    (a a' : Fin g ⊕ Fin g) : P fun x => (fromBlocks 1 (S x) 0 1 : AuxNs196 g ℂ) a a' := by
  rcases a with a | a <;> rcases a' with a' | a'
  exacts [hc _, hS _ _, hc _, hc _]

theorem of_complex_lem_711 {X : Type} {P : (X → ℂ) → Prop} {w : X → complexDef_360 g} (hw : ∀ p, P fun x => w x p) (i j : Fin g) :
    P fun x => sym (w x) i j := by
  obtain ⟨p, hp⟩ := aux_eq_lem_2858 i j
  simp only [hp]
  exact hw p

theorem aux_lem_7206 {b : ℕ} (hg : g + 14 ≤ b) : listDef_44 b (aux_sym_1764 g) :=
  aux_lem_3265 ((AuxNs6402.A.aux_lem_12351.1 _ _ _ 0).2.2.2.2.2.2.1 (aux_mem_lem_912 g).1).1 hg

variable {M b B : ℕ} {ν : Type} [Fintype ν] {φ : ν → complexDef_360 g → ℂ} {ψ : complexDef_360 g → complexDef_360 g} {δ : aux_sym_6959 g → complexDef_360 g → complexDef_360 g}
  {G : complexDef_360 g → AuxNs196 g ℂ} {s : complexDef_360 g → ℂ} {T : (AuxStruct232 g → ℝ) → complexDef_360 g} {L : List (aux_sym_6047 (AuxStruct232 g))}

theorem complex_deriv_eq_lem_35 (aux_sym_3156 : ContDiff ℝ ω T) (aux_sym_9411 : ∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => aux_sym_178 t k) t ξ • δ k (T t))
    {f : complexDef_360 g → ℂ} {t : AuxStruct232 g → ℝ} (hf : DifferentiableAt ℂ f (T t)) (j : AuxStruct232 g) :
    derivDef_5 j (fun t => f (T t)) t = ∑ k, derivDef_5 j (fun t => aux_sym_178 t k) t * fderiv ℂ f (T t) (δ k (T t)) := by
  rw [derivDef_5, (complex_deriv_eq_lem_20 hf (aux_sym_3156.differentiable (by simp) t) _).2, aux_sym_9411, map_sum]
  simp only [map_smul, smul_eq_mul, derivDef_5]

omit [Fintype ν] in
theorem of_complex_lem_242 (h_step_3116 : mvpolyComplexNormDef_13) (aux_sym_10769 : ∀ t, T t ∈ aux_sym_6687 g) (hφ : ∀ a, aux_sym_5576 L 1 fun t => φ a (T t)) {f : complexDef_360 g → ℂ} (hf : aux_sym_360 φ b f) :
    aux_sym_5576 L b fun t => f (T t) := by
  obtain ⟨P, h1, h2⟩ := hf
  simp only [h2 _ (aux_sym_10769 _)]
  exact aux_lem_31096 ((h_step_3116 _ L 1 b 0 0).2.2.2.1 ν _ P hφ h1) (mul_one b).le

theorem aux_sym_6716 (aux_sym_5653 : listDef_32) (adj : auxDef_3765) (h_step_3116 : mvpolyComplexNormDef_13) (h : MvpolyDetComplexStruct M b φ ψ δ G s) (hg : g + 14 ≤ b) (hB : 16 * (b * b) ≤ B)
    (aux_sym_3156 : ContDiff ℝ ω T) (aux_sym_10769 : ∀ t, T t ∈ aux_sym_6687 g ∧ T t + ψ (T t) = aux_sym_178 t)
    (aux_sym_9411 : ∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => aux_sym_178 t k) t ξ • δ k (T t)) :
    ∃ L, (∀ u ∈ aux_sym_1764 g, u ∈ L) ∧ (∀ a, aux_sym_5576 L 1 fun t => φ a (T t)) ∧ listDef_44 (3 * b) L ∧ aux_sym_6304 L 5 B := by
  obtain ⟨L, a1, a2, a3, aux_sym_6438⟩ := (h_step_3116 _ (aux_sym_1764 g) (3 * b) 0 0 0).2.2.2.2 ν fun a t => φ a (T t)
  have aux_sym_5420 : ∀ a, ContDiff ℝ ω fun t => φ a (T t) := fun a => of_complex_analytic_lem_13 (fun t => h.aux_sym_5420 a _ (aux_sym_10769 t).1) aux_sym_3156
  have aux_sym_8407 : 16 * b ≤ B := by nlinarith
  have q := fun a => show ∃ q : ℕ → aux_sym_10302 (AuxStruct232 g), (∀ k, aux_sym_5576 (aux_sym_1764 g) B (q k)) ∧
      (∀ t, ∑ k ∈ range (B + 1), q k t * φ a (T t) ^ k = 0) ∧
      ∃ t, ∑ k ∈ range B, (k + 1) * q (k + 1) t * φ a (T t) ^ k ≠ 0 by
    obtain ⟨P, p0, p1, p2⟩ := h.alg a
    obtain ⟨R, r1, r2, ⟨k, aux_sym_1252⟩, aux_sym_8663⟩ := aux_decl_4 p0 p1 (show b ≤ B by omega)
    refine aux_decl_321 (fun c _ => of_complex_lem_898 c) _ (show b ≤ B by omega)
      (q := fun k t => MvPolynomial.eval (fun p => Complex.exp (2 * π * Complex.I * aux_sym_178 t p)) (R k))
      (fun k => aux_lem_31096 ((h_step_3116 _ (aux_sym_1764 g) 7 b 0 0).2.2.2.1 _ _ (R k) complex_exp_lem_6 (r1 k)) (by omega))
      (fun k l t => by rw [r2 k l, map_zero]) (fun t => ?_) ⟨k, not_forall.1 fun e => aux_sym_1252 (aux_sym_4294 e)⟩
    rw [aux_sym_8663, ← (aux_sym_10769 t).2]
    exact p2 _ (aux_sym_10769 t).1
  choose q aux_sym_1323 aux_sym_1492 aux_sym_4257 using q
  refine ⟨L, a2, a3, aux_sym_6438 (aux_lem_7206 (by omega)) fun a => ⟨fun _ => (aux_sym_5420 a).of_le le_top, fun j => ?_⟩,
    adj _ (aux_sym_1764 g) L 4 B ν _ q (by omega) (aux_sym_5653 _ _ B (by omega) ((aux_le_lem_453 g).trans (by nlinarith))
      (((AuxNs6402.A.aux_lem_12351.1 _ _ _ 0).2.2.2.2.2.2.1 (aux_mem_lem_912 g).1).2.1 _ (by omega))) (fun u hu => (aux_lem_7206 hg u hu).1)
      (h.card.trans (by omega)) (fun a _ => (aux_sym_5420 a).of_le le_top) aux_sym_1323 aux_sym_1492 (fun a => aux_ne_zero_lem_375 (ContDiff.sum fun k _ =>
        (contDiff_const.mul (aux_lem_5529 (aux_mem_lem_912 g).2 (aux_sym_1323 a _))).mul ((aux_sym_5420 a).pow k)) (aux_sym_4257 a)) a1⟩
  rw [show derivDef_5 j (fun t => φ a (T t)) = _ from funext fun t => complex_deriv_eq_lem_35 aux_sym_3156 aux_sym_9411 (h.aux_sym_5420 a _ (aux_sym_10769 t).1).differentiableAt j]
  exact sum_mem_of_finset_lem_13 _ fun k => aux_lem_31096 (aux_lem_32003 (aux_lem_26670 a2 ((aux_lem_12079 h_step_3116 (aux_lem_26025 k) (aux_lem_7206 hg)).2 j))
    (of_complex_lem_242 h_step_3116 (fun t => (aux_sym_10769 t).1) a3 (h.aux_sym_9845 a k))) (by omega)

def aux_sym_425 (g : ℕ) : AuxNs2322 g ⊕ (Fin g × Fin g) ⊕ Fin g → aux_sym_6047 (AuxStruct232 g) :=
  Sum.elim aux_sym_4166 (Sum.elim (fun p => aux_sym_344 p.1 p.2) fun k => aux_sym_2758 (k + 1))

theorem aux_le_lem_8825 (l : AuxNs2322 g ⊕ (Fin g × Fin g) ⊕ Fin g) : aux_sym_425 g l ∈ W (aux_sym_1764 g) ^ (g + 1) ∧ ∀ t, |aux_sym_425 g l t| ≤ 4 ^ g := by
  have c : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  rcases l with p | p | k
  · exact ⟨AuxNs6402.A.up (by omega) (aux_le_lem_9546 (aux_mem_lem_2180 (.inl p))), fun t => (aux_lt_lem_901 _).le.trans c⟩
  · exact ⟨AuxNs6402.A.up (by omega) (aux_le_lem_9546 (aux_sym_9694 p.1 p.2)), fun t => ((aux_sym_3790 t).le _ _).trans c⟩
  · exact ⟨AuxNs6402.A.up (by omega) (aux_le_lem_9546 (aux_mem_lem_640 (k + 1))), fun t => (abs_of_pos (aux_lt_lem_476 _ t)).trans_le
      ((aux_le_lem_9076 (Nat.zero_le _) k.2 t).trans_eq (mul_one _))⟩

theorem aux_sym_7381 (lin : aux_sym_556) (h_step_3116 : mvpolyComplexNormDef_13) (h : MvpolyDetComplexStruct M b φ ψ δ G s) (hg : g + 14 ≤ b) (hn : aux_sym_6 g ≤ b) (hB : 16 * (b * b) ≤ B)
    (hB' : b ^ 8 ≤ B) (aux_sym_3156 : ContDiff ℝ ω T) (aux_sym_10769 : ∀ t, T t ∈ aux_sym_6687 g ∧ T t + ψ (T t) = aux_sym_178 t)
    (aux_sym_9411 : ∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => aux_sym_178 t k) t ξ • δ k (T t))
    (aux_sym_6854 : ∀ t ξ, aux_sym_9502 (T t) (fderiv ℝ T t ξ) ≤ (aux_sym_6 g : ℝ) ^ 7 * ∑ l, |fderiv ℝ (aux_sym_425 g l) t ξ|)
    (l1 : ∀ u ∈ aux_sym_1764 g, u ∈ L) (aux_sym_1247 : ∀ a, aux_sym_5576 L 1 fun t => φ a (T t)) (aux_sym_2187 : listDef_44 (3 * b) L) (aux_sym_3490 : aux_sym_6304 L 5 B) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (∀ a a', aux_sym_5576 L' 4 fun t => G (T t) a a') ∧ listDef_44 (4 * b) L' ∧ aux_sym_6304 L' 9 B := by
  have aux_sym_8407 : 16 * b ≤ B := by nlinarith
  have aux_sym_5718 : (b : ℝ) ≤ B := Nat.cast_le.2 (by omega)
  obtain ⟨C, hC⟩ : ∃ C : complexDef_360 g → AuxNs196 g ℂ, C = fun v => G v * fromBlocks 1 (-sym (v + ψ v)) 0 1 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : (AuxStruct232 g → ℝ) → AuxNs196 g ℂ, P = fun t => fromBlocks 1 (sym (aux_sym_178 t)) 0 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : (AuxStruct232 g → ℝ) → AuxNs196 g ℂ, N = fun t => fromBlocks 1 (-sym (aux_sym_178 t)) 0 1 := ⟨_, rfl⟩
  have aux_sym_2926 : ∀ i j, aux_sym_2464 (fun _ => b) fun v => C v i j := hC ▸ h.aux_sym_2926
  have e0 : G = fun v => C v * fromBlocks 1 (sym (v + ψ v)) 0 1 := funext fun v => by
    rw [hC, Matrix.mul_assoc, matrix_complex_eq_lem_21, Matrix.mul_one]
  have e1 : ∀ t, G (T t) = C (T t) * P t := fun t => by simp only [hP, ← (aux_sym_10769 t).2]; exact congrFun e0 _
  have e2 : ∀ t, C (T t) = G (T t) * N t := fun t => by simp only [hN, ← (aux_sym_10769 t).2, hC]
  have aux_sym_4191 : ∀ i j, aux_sym_5576 (aux_sym_1764 g) 3 fun t => P t i j := hP ▸ complex_lem_265 (of_complex_lem_695 3) (of_complex_lem_711 aux_lem_26025)
  have aux_sym_3053 : ∀ i j, aux_sym_5576 (aux_sym_1764 g) 3 fun t => N t i j := hN ▸ complex_lem_265 (of_complex_lem_695 3) fun i j => aux_lem_16493 (of_complex_lem_711 aux_lem_26025 i j)
  have AuxStruct77 : ∀ t i j, DifferentiableAt ℂ (fun v => G v i j) (T t) := fun t i j => by
    rw [e0]
    simp only [Matrix.mul_apply]
    exact .fun_sum fun k _ => (aux_sym_2926 i k _ (aux_sym_10769 t).1).1.differentiableAt.fun_mul
      (complex_lem_265 (P := fun f => DifferentiableAt ℂ f (T t)) differentiableAt_const
        (of_complex_lem_711 (P := fun f => DifferentiableAt ℂ f (T t)) fun p => (differentiableAt_apply p _).fun_add (h.small p _ (aux_sym_10769 t).1).1.differentiableAt) k j)
  have aux_sym_5420 : ∀ i j, auxDef_11768 fun t => C (T t) i j := fun i j _ => (of_complex_analytic_lem_13 (fun t => (aux_sym_2926 i j _ (aux_sym_10769 t).1).1) aux_sym_3156).of_le le_top
  choose Ω aux_sym_9003 aux_sym_6212 using h.lin
  obtain ⟨O, hO⟩ : ∃ O : AuxStruct232 g → (AuxStruct232 g → ℝ) → AuxNs196 g ℂ, O = fun j t => P t *
    ((∑ k, derivDef_5 j (fun t => aux_sym_178 t k) t • Ω k (T t)) * N t + of fun a a' => derivDef_5 j (fun t => N t a a') t) := ⟨_, rfl⟩
  have aux_sym_3723 : ∀ j a a', aux_sym_5576 L (3 * b) fun t => O j t a a' := fun j a a' => by
    rw [hO]
    refine aux_lem_31096 (of_matrix_complex_lem_38 (fun a a' => aux_lem_26670 l1 (aux_sym_4191 a a')) (D' := 3 + b + b + 3) (fun a a' => ?_) a a') (by omega)
    simp only [Matrix.add_apply, of_apply]
    refine aux_lem_8843 (of_matrix_complex_lem_38 (fun a a' => ?_) (fun a a' => aux_lem_26670 l1 (aux_sym_3053 a a')) a a')
      (aux_lem_31096 (aux_lem_26670 l1 ((aux_lem_12079 h_step_3116 (aux_sym_3053 a a') (aux_lem_7206 hg)).2 j)) (by omega))
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact sum_mem_of_finset_lem_13 _ fun k => aux_lem_32003 (aux_lem_26670 l1 ((aux_lem_12079 h_step_3116 (aux_lem_26025 k) (aux_lem_7206 hg)).2 j))
      (of_complex_lem_242 h_step_3116 (fun t => (aux_sym_10769 t).1) aux_sym_1247 (aux_sym_9003 k a a'))
  have aux_sym_4312 : ∀ j t a a', derivDef_5 j (fun t => C (T t) a a') t = (C (T t) * O j t) a a' := fun j t a a' => by
    have k : (of fun a a' => fderiv ℝ (fun t => G (T t) a a') t (Pi.single j 1)) =
        G (T t) * ∑ k, derivDef_5 j (fun t => aux_sym_178 t k) t • Ω k (T t) := Matrix.ext fun a a' => by
      refine (complex_deriv_eq_lem_35 aux_sym_3156 aux_sym_9411 (AuxStruct77 t a a') j).trans ?_
      simp only [aux_sym_6212 _ _ (aux_sym_10769 t).1, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hO, ← Matrix.mul_assoc, ← e1, Matrix.mul_add, ← Matrix.mul_assoc, ← k]
    simp only [e2]
    exact deriv_of_matrix_complex_lem_2 (fun a a' => (complex_deriv_eq_lem_20 (AuxStruct77 t a a') (aux_sym_3156.differentiable (by simp) t) 0).1)
      (fun a a' => (aux_lem_5529 (aux_mem_lem_912 g).2 (aux_sym_3053 a a')).differentiable (by simp) t) a a'
  choose C' c1 c2 using fun t => aux_lem_970 (b := b) (Matrix.ext fun i j => aux_eq_lem_7464 (T t + ψ (T t)) j i) (h.sp _ (aux_sym_10769 t).1).1
    fun i j => (h.aux_sym_2926 i j _ (aux_sym_10769 t).1).2.1
  obtain ⟨L', a1, a2, a3, aux_sym_6438⟩ := (h_step_3116 _ L (4 * b) 0 0 0).2.2.2.2 _ fun (p : _ × _) t => C (T t) p.1 p.2
  have aux_sym_1771 := card_le_lem_153 g
  have aux_sym_3389 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (by omega)
  have h_step_40029 : (b : ℝ) ^ 8 ≤ B := by exact_mod_cast hB'
  refine ⟨L', a2, fun a a' => ?_, aux_sym_6438 (aux_lem_3265 aux_sym_2187 (by omega)) fun p => ⟨aux_sym_5420 _ _, fun j => ?_⟩,
    lin _ L L' 5 B _ _ (fun t => C (T t)) C' O (aux_sym_425 g) (by omega) (by omega) aux_sym_3490 (aux_lem_3265 aux_sym_2187 (by omega))
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
      (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; nlinarith) aux_sym_5420
      (fun j a a' => aux_lem_31096 (aux_sym_3723 j a a') (by omega)) aux_sym_4312
      (fun t => ⟨hC ▸ c1 t, fun a a' => ⟨(aux_sym_2926 a a' _ (aux_sym_10769 t).1).2.1.trans aux_sym_5718, (c2 t a a').trans ?_⟩⟩)
      (fun l => ⟨AuxNs6402.A.up (by omega) (aux_sym_60 l1 (aux_le_lem_8825 l).1), fun t => ((aux_le_lem_8825 l).2 t).trans ?_⟩) (fun t ξ a a' => ?_) a1⟩
  · simp only [e1]
    exact of_matrix_complex_lem_38 (fun a a' => a3 (a, a')) (fun a a' => aux_lem_26670 a2 (aux_lem_26670 l1 (aux_sym_4191 a a'))) a a'
  · rw [show derivDef_5 j (fun t => C (T t) p.1 p.2) = _ from funext fun t => aux_sym_4312 j t _ _]
    exact aux_lem_31096 (of_matrix_complex_lem_38 (fun a a' => a3 (a, a')) (fun a a' => aux_lem_26670 a2 (aux_sym_3723 j a a')) _ _) (by omega)
  · have k : 4 * g ^ 2 * b ≤ B := le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (show 4 ≤ b by omega)
      (Nat.pow_le_pow_left (show g ≤ b by omega) 2))) (((show _ = b ^ 4 by ring).trans_le
        (Nat.pow_le_pow_right (by omega) (by norm_num))).trans hB')
    exact_mod_cast k
  · nlinarith [(aux_le_lem_477 g).2.2.1, (Nat.cast_le (α := ℝ)).2 hn, mul_nonneg (g.cast_nonneg (α := ℝ)) (pow_pos (four_pos (α := ℝ)) g).le,
      pow_pos (four_pos (α := ℝ)) g]
  · rw [(complex_deriv_eq_lem_20 (aux_sym_2926 a a' _ (aux_sym_10769 t).1).1.differentiableAt (aux_sym_3156.differentiable (by simp) t) ξ).2]
    refine ((aux_sym_2926 a a' _ (aux_sym_10769 t).1).2.2 _).trans ((mul_le_mul_of_nonneg_left (aux_sym_6854 t ξ) b.cast_nonneg).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.2 hn) 7) b.cast_nonneg).trans_eq (pow_succ' _ 7).symm).trans h_step_40029) (sum_nonneg fun _ _ => abs_nonneg _)

theorem aux_le_lem_2729 (h : aux_sym_8248 3 (g + 8) ≤ b) : g + 14 ≤ b ∧ aux_sym_6 g ≤ b ∧ 16 * (b * b) ≤ E 1 b ∧ b ^ 8 ≤ E 1 b := by
  have h1 : g + 4 < 2 ^ (g + 4) := Nat.lt_two_pow_self
  have h2 : aux_sym_6 g ≤ b := le_trans (Nat.pow_le_pow_right two_pos ((Nat.pow_le_pow_left h1.le 2).trans
    ((pow_mul 2 _ 2).ge.trans (Nat.pow_le_pow_right two_pos
      (show (g + 4) * 2 ≤ 2 ^ (g + 4 + 4) by rw [pow_add 2 (g + 4)]; omega))))) h
  have h3 : aux_sym_6058 b := le_trans (Nat.pow_le_pow_right two_pos (show 16 ≤ (g + 4) ^ 2 by nlinarith)) h2
  have h4 : (g + 4) ^ 2 < aux_sym_6 g := Nat.lt_two_pow_self
  have a : Le 0 b b := Le.aux_decl_256 le_rfl
  exact ⟨by nlinarith, h2, aux_sym_10407 h3 (Le.mul Le.aux_sym_373 (a.mul a)).mono, aux_sym_10407 h3 (a.pow Le.aux_sym_373).mono⟩

end AuxNs931
open AuxNs931

theorem aux_lem_24559 (aux_sym_5653 : listDef_32) (adj : auxDef_3765) (lin : aux_sym_556) (cls : auxDef_6581) (h_step_3116 : mvpolyComplexNormDef_13) : aux_sym_8464 := by
  rintro g M b hb ⟨ν, _, φ, ψ, δ, G, s, h⟩
  obtain ⟨n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩ := aux_le_lem_2729 hb
  generalize E 1 b = B at aux_sym_1186 aux_sym_9071 ⊢
  have aux_sym_8407 : 16 * b ≤ B := by nlinarith
  obtain ⟨T, aux_sym_3156, aux_sym_10769, aux_sym_9608, aux_sym_9411, aux_sym_6854⟩ := aux_decl_367 h.small h.dual
  obtain ⟨L₁, a1, a2, a3, aux_sym_6438⟩ := aux_sym_6716 aux_sym_5653 adj h_step_3116 h n1 aux_sym_1186 aux_sym_3156 aux_sym_10769 aux_sym_9411
  obtain ⟨L₂, c1, c2, aux_sym_10146, aux_sym_10046⟩ := aux_sym_7381 lin h_step_3116 h n1 aux_sym_6544 aux_sym_1186 aux_sym_9071 aux_sym_3156 aux_sym_10769 aux_sym_9411 (fun t ξ =>
    have k := fun l => Finset.single_le_sum (f := fun l => |fderiv ℝ (aux_sym_425 g l) t ξ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    aux_sym_6854 t ξ _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun p => k (.inl p)) (fun i j => k (.inr (.inl (i, j))))
      fun i => k (.inr (.inr i))) a1 a2 a3 aux_sym_6438
  have g2 : ∀ i j, aux_sym_5576 L₂ 4 fun t => (G (T t)).toBlocks₂₂ i j := fun i j => c2 _ _
  have sp := fun t => (h.sp _ (aux_sym_10769 t).1).2
  obtain ⟨L₃, d1, d2, d3, aux_sym_5663⟩ := aux_mem_lem_2400 adj h_step_3116 (by omega) (show 4 * b ≤ B by omega)
    (aux_lem_31096 (det_card_lem g2) (by rw [Fintype.card_fin]; omega)) (fun t => (sp t).2) aux_sym_10146 aux_sym_10046
  obtain ⟨K, hK⟩ := cls _ L₃ 14 B (by omega) (by omega) (aux_lem_3265 d3 (by omega)) fun κ _ _ n e S H P u1 aux_sym_8753 aux_sym_10939 u4 h_step_45198 =>
    (aux_sym_5663 κ n e S H P u1 aux_sym_8753 aux_sym_10939 u4 h_step_45198).trans ((AuxNs6402.A.aux_lem_12351.2.2 _ 14 S S).2.1 (by omega) le_rfl)
  have aux_sym_1771 := card_le_lem_153 g
  refine ⟨AuxStruct232 g, inferInstance, inferInstance, L₃, K, fun t => aux_sym_9078.aux_sym_5475.sym (T t), fun t => if s (T t) = 0 then 1 else s (T t),
    by rw [Fintype.card_sum]; nlinarith, hK, continuous_matrix (of_complex_lem_711 (P := Continuous) fun p =>
      (continuous_apply p).comp aux_sym_3156.continuous), fun t t' e => ?_, fun t => ⟨⟨?_, of_matrix_lem_299 ?_ fun m hm => ?_⟩, ?_⟩, aux_sym_9608,
    fun i j => ?_, fun c => ?_⟩
  · have e1 : T t = T t' := funext fun p => (aux_lem_19690 _ p.2).symm.trans ((congrFun₂ e _ _).trans (aux_lem_19690 _ p.2))
    have e2 : aux_sym_178 t = aux_sym_178 t' := by rw [← (aux_sym_10769 t).2, ← (aux_sym_10769 t').2, e1]
    exact aux_eq_lem_13197 (fun p => by rw [← aux_eq_lem_2150, ← aux_eq_lem_2150, e2]) fun i j l =>
      (aux_eq_lem_1973 t ⟨(i, j), l⟩).symm.trans (e2 ▸ aux_eq_lem_1973 t' ⟨(i, j), l⟩)
  · exact Matrix.ext fun i j => aux_eq_lem_7464 _ j i
  · exact Matrix.ext fun i j => congrArg Complex.im (aux_eq_lem_7464 _ j i)
  · have aux_sym_3759 : (0 : ℝ) < aux_sym_6 g := by linarith [(aux_le_lem_477 g).2.2.2]
    exact (mul_pos_iff_of_pos_left aux_sym_3759).1 ((Finset.sum_nonneg fun i _ => mul_nonneg
      ((mul_pos_iff_of_pos_left aux_sym_3759).1    (one_pos.trans ((aux_sym_10769 t).1.1 i))).le (sq_nonneg _)).trans_lt ((aux_sym_10769 t).1.2.2.1 m hm))
  · beta_reduce
    split_ifs with e
    exacts [one_ne_zero, e]
  · have e : ∀ t, aux_sym_9078.aux_sym_5475.sym (T t) i j = ((G (T t)).toBlocks₂₂.det)⁻¹ *
        ((G (T t)).toBlocks₁₂ * (G (T t)).toBlocks₂₂.adjugate) i j := fun t => by
      rw [(sp t).1, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
        inv_mul_cancel_left₀ (sp t).2]
    simp only [e]
    exact aux_lem_31096 (aux_lem_32003 d2 (aux_lem_26670 d1 (of_matrix_complex_lem_38 (fun i j => c2 (.inl i) (.inr j)) (matrix_card_lem_2 g2) i j)))
      (by rw [Fintype.card_fin]; omega)
  · obtain ⟨a, k⟩ := h.aux_sym_9136 c
    simp only [if_neg (k _ (aux_sym_10769 _).1).1, ← (k _ (aux_sym_10769 _).1).2]
    exact aux_lem_31096 (aux_lem_26670 d1 (aux_lem_26670 c1 (a2 a))) (by omega)

end aux_sym_3620
