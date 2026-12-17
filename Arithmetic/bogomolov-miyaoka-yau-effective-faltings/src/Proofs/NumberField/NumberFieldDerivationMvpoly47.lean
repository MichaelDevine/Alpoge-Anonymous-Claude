module
public import Proofs.NumberField.NumberFieldPlaceMvpoly14

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.aux_sym_8946
open aux_sym_4157 NumberField Height MvPolynomial Module
open Fintype (card)

section h_step_23099

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem coeff_sum_eq_of_mvpoly_lem_34 {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (hs : P.support ⊆ s) :
    ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset hs fun a _ ha => by simp [notMem_support_iff.mp ha]

private theorem coeff_sum_le_of_mvpoly_lem_29 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_34 (P - Q) (support_sub σ P Q),
    coeff_sum_eq_of_mvpoly_lem_34 P Finset.subset_union_left, coeff_sum_eq_of_mvpoly_lem_34 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa [coeff_sub] using Int.natAbs_sub_le _ _

private theorem coeff_sum_mem_of_mvpoly_lem_13 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    ∑ a ∈ (P * X i).support, ((P * X i).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  rw [support_mul_X, Finset.sum_map]
  simp [coeff_mul_X]

private theorem aux_sym_10023 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) : aux_sym_388 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using hP.2

private theorem of_mvpoly_lem_369 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (hQ : aux_sym_388 g Q) (i : σ) : aux_sym_388 (g + 1) (Q * X i - P) := by
  refine ⟨(totalDegree_sub _ _).trans
    (max_le ((totalDegree_mul _ _).trans ?_) (hP.1.trans (by omega))),
    (coeff_sum_le_of_mvpoly_lem_29 _ _).trans ?_⟩
  · rw [totalDegree_X]
    exact Nat.add_le_add_right hQ.1 1
  · rw [coeff_sum_mem_of_mvpoly_lem_13, pow_succ]
    have := hP.2
    have := hQ.2
    omega

end h_step_23099

section Quotients

variable {σ ν κ F : Type} [Field F]

private def aux_sym_268 : σ ⊕ ν → σ ⊕ (ν ⊕ κ) := Sum.map id Sum.inl

private theorem aux_injective_lem_351 : Function.Injective (aux_sym_268 : σ ⊕ ν → σ ⊕ (ν ⊕ κ)) :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩

private def aux_sym_383 {α : Type} (x : σ ⊕ ν → α) (u : κ → α) : σ ⊕ (ν ⊕ κ) → α :=
  Sum.elim (x ∘ Sum.inl) (Sum.elim (x ∘ Sum.inr) u)

private theorem aux_eq_lem_14241 {α : Type} (x : σ ⊕ ν → α) (u : κ → α) :
    aux_sym_383 x u ∘ aux_sym_268 = x :=
  funext fun l => by cases l <;> rfl

private theorem aeval_eq_of_mvpoly_lem_239 (x : σ ⊕ ν → F) (u : κ → F) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (aux_sym_383 x u) (rename aux_sym_268 P) = aeval x P := by
  rw [aeval_rename, aux_eq_lem_14241]

private theorem mvpoly_aeval_eq_lem_103 (x : σ ⊕ ν → F) (u : κ → F) (l : σ ⊕ ν)
    (P : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (aux_sym_383 x u) (pderiv (aux_sym_268 l) (rename aux_sym_268 P)) = aeval x (pderiv l P) := by
  rw [pderiv_rename aux_injective_lem_351, aeval_eq_of_mvpoly_lem_239]

private theorem mvpoly_eq_zero_lem_12 (k : κ) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (.inr k)) (rename (aux_sym_268 : σ ⊕ ν → σ ⊕ (ν ⊕ κ)) P) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨l, -, hl⟩ := Finset.mem_image.1 (vars_rename _ P h)
  cases l <;> simp [aux_sym_268] at hl

private theorem mvpoly_aeval_lem_61 [Fintype σ] [Fintype ν] [Fintype κ] (x : σ ⊕ ν → F) (u : κ → F)
    (v : σ ⊕ ν → F) (v' : κ → F) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    ∑ l, aux_sym_383 v v' l * aeval (aux_sym_383 x u) (pderiv l (rename aux_sym_268 P)) =
      ∑ l, v l * aeval x (pderiv l P) := by
  simp only [Fintype.sum_sum_type, mvpoly_eq_zero_lem_12, map_zero, mul_zero, Finset.sum_const_zero,
    add_zero]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun t _ => congrArg (v (.inl t) * ·) (mvpoly_aeval_eq_lem_103 x u (.inl t) P))
    (Finset.sum_congr rfl fun j _ => congrArg (v (.inr j) * ·) (mvpoly_aeval_eq_lem_103 x u (.inr j) P))

private def aux_sym_1071 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ) :
    ν ⊕ κ → MvPolynomial (σ ⊕ (ν ⊕ κ)) ℤ :=
  Sum.elim (fun i => rename aux_sym_268 (ρ i))
    fun k => rename aux_sym_268 (q k) * X (.inr (.inr k)) - rename aux_sym_268 (p k)

private theorem of_mvpoly_aeval_lem_24 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    [Fintype κ] [DecidableEq κ] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {p q : κ → MvPolynomial (σ ⊕ ν) ℤ}
    {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {u : κ → F} {v' : σ → κ → F} (hT : AuxNs332 ρ x v)
    (hu : ∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k))
    (hv' : ∀ s k, aeval x (q k) * v' s k =
      ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) :
    AuxNs332 (aux_sym_1071 ρ p q) (aux_sym_383 x u) fun s => aux_sym_383 (v s) (v' s) := by
  refine ⟨?_, ?_, fun s t => hT.2.2.1 s t, ?_⟩
  · rintro (i | k)
    · exact (aeval_eq_of_mvpoly_lem_239 x u _).trans (hT.1 i)
    · simp only [aux_sym_1071, Sum.elim_inr, map_sub, map_mul, aeval_eq_of_mvpoly_lem_239, aeval_X]
      exact sub_eq_zero.2 (hu k).2
  · set M : Matrix (ν ⊕ κ) (ν ⊕ κ) F :=
      Matrix.of fun i j => aeval (aux_sym_383 x u) (pderiv (.inr j) (aux_sym_1071 ρ p q i))
    have h_step_11541 : M.toBlocks₁₁ = Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) := by
      ext i j
      exact mvpoly_aeval_eq_lem_103 x u (.inr j) (ρ i)
    have h12 : M.toBlocks₁₂ = 0 := by
      ext i k
      simp [M, Matrix.toBlocks₁₂, aux_sym_1071, mvpoly_eq_zero_lem_12]
    have h_step_11716 : M.toBlocks₂₂ = Matrix.diagonal fun k => aeval x (q k) := by
      ext k k'
      simp [M, Matrix.toBlocks₂₂, aux_sym_1071, mvpoly_eq_zero_lem_12, Derivation.leibniz, pderiv_X,
        Pi.single_apply, Matrix.diagonal_apply, eq_comm]
      split_ifs <;> simp [aeval_eq_of_mvpoly_lem_239]
    rw [← Matrix.fromBlocks_toBlocks M, h_step_11541, h12, h_step_11716, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_diagonal]
    exact mul_ne_zero hT.2.1 (Finset.prod_ne_zero_iff.2 fun k _ => (hu k).1)
  · rintro s (i | k)
    · exact (mvpoly_aeval_lem_61 x u (v s) (v' s) (ρ i)).trans (hT.2.2.2 s i)
    · have key : ∀ l, aeval (aux_sym_383 x u) (pderiv l (aux_sym_1071 ρ p q (.inr k))) =
          aeval (aux_sym_383 x u) (pderiv l (rename aux_sym_268 (q k))) * u k +
            (if l = .inr (.inr k) then aeval x (q k) else 0) -
            aeval (aux_sym_383 x u) (pderiv l (rename aux_sym_268 (p k))) := by
        intro l
        simp only [aux_sym_1071, Sum.elim_inr, map_sub, Derivation.leibniz, pderiv_X,
          Pi.single_apply, smul_eq_mul, map_add, map_mul, apply_ite (aeval (aux_sym_383 x u)), map_zero,
          mul_ite, mul_one, mul_zero, aeval_eq_of_mvpoly_lem_239, aeval_X,
          eq_comm (a := (Sum.inr (Sum.inr k) : σ ⊕ (ν ⊕ κ)))]
        split_ifs <;> simp only [aux_sym_383, Sum.elim_inr, add_zero] <;> ring
      have h := hv' s k
      simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul] at h
      simp only [key, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← mul_assoc, ← Finset.sum_mul,
        mvpoly_aeval_lem_61]
      simp only [aux_sym_383, Sum.elim_inr]
      linear_combination h

end Quotients

section AuxNs6858

private def auxDef_8639 (G : ℕ → ℕ) (g : ℕ) : ℕ := (g + 1) * (1 + g * G g) + 2

private theorem aux_le_lem_7109 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g d : ℕ) :
    auxDef_8639 G g + d ≤ G (G (g + d)) := by
  set a := G (g + d)
  have hb : g + d + 2 ≤ a := (Nat.le_self_pow (by omega) _).trans (hG.2 _)
  have hg : (g + 1) * (1 + g * G g) ≤ (a + 1) * (1 + a * a) :=
    Nat.mul_le_mul (by omega)
      (Nat.add_le_add_left (Nat.mul_le_mul (by omega) (hG.1 (by omega : g ≤ g + d))) 1)
  calc auxDef_8639 G g + d ≤ (a + 2) ^ 3 := by
        unfold auxDef_8639
        nlinarith
    _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G a := hG.2 a

private theorem aux_le_lem_449 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : 2 * b ≤ G b := by
  have : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun c => (Nat.le_mul_of_pos_left c two_pos).trans
    (aux_le_lem_449 hG c)) h b

private theorem aux_le_lem_2673 {S U A d L C C' : ℝ} {g n : ℕ} (hS : 0 ≤ S) (hA : 0 ≤ A)
    (hd : 0 ≤ d) (hL : 1 ≤ L) (hU : U ≤ g * A * (d + S)) (hn : (g + 1) * (1 + g * A) ≤ n + 1)
    (hC : C + d ≤ C') : 1 / (n + 1) * (S + U) + C * L ≤ 1 / (g + 1) * S + C' * L := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  have h1 : 1 / (n + 1) * (S + U) ≤ 1 / (g + 1) * S + d := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hN]
    have e : 1 / (g + 1) * S * ((g + 1) * (1 + g * A)) = S * (1 + g * A) := by
      field_simp
    have m : 1 / (g + 1) * S * ((g + 1) * (1 + g * A)) ≤ 1 / (g + 1) * S * (n + 1) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hn hd, mul_nonneg (mul_nonneg (Nat.cast_nonneg g) hA) hd]
  nlinarith [mul_le_mul_of_nonneg_right hC (by linarith : (0 : ℝ) ≤ L)]

end AuxNs6858

theorem aux_lem_27007 : auxDef_10179 := by
  intro G G' hGG' h_step_26224 hF g σ ν κ _ _ _ _ _ ρ p q hcard hρ hpq F _ _ x v u v' hT hu hv'
  classical
  have hG := hGG'.1
  set n := auxDef_8639 G g
  have hgn : g + 1 ≤ n := by
    have := Nat.le_mul_of_pos_right (g + 1) (by positivity : 0 < 1 + g * G g)
    simp only [n, auxDef_8639]
    omega
  have h_step_24792 : card (σ ⊕ (ν ⊕ κ)) ≤ n := by
    simp only [Fintype.card_sum] at hcard ⊢
    omega
  have h_step_39170 : ∀ i, aux_sym_388 n (aux_sym_1071 ρ p q i) := by
    rintro (i | k)
    · exact aux_sym_6714 (by omega) (aux_sym_10023 aux_injective_lem_351 (hρ i))
    · exact aux_sym_6714 hgn (of_mvpoly_lem_369 (aux_sym_10023 aux_injective_lem_351 (hpq k).1)
        (aux_sym_10023 aux_injective_lem_351 (hpq k).2) _)
  rcases hF n σ (ν ⊕ κ) (aux_sym_1071 ρ p q) h_step_24792 h_step_39170 F (aux_sym_383 x u) _
    (of_mvpoly_aeval_lem_24 hT hu hv') with ⟨H, hH, hb, hz⟩ | hI
  · refine .inl ⟨H, hH, aux_sym_6714 ?_ hb, hz⟩
    calc G n ≤ G^[3] g := hG.1 (aux_le_lem_7109 hG g 0)
      _ ≤ G^[99] g := aux_le_lem_5421 hG (by norm_num) g
      _ ≤ G' g := hGG'.2 g
  refine .inr fun a b ha hb => (hI (fun w s => .inr (.inr (a w s)))
    (fun w s => .inr (.inr (b w s))) ha hb).trans ?_
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum : ∑ l, logHeight₁ (aux_sym_383 x u l) =
      ∑ l, logHeight₁ (x l) + ∑ k, logHeight₁ (u k) := by
    simp only [Fintype.sum_sum_type, aux_sym_383, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    ring
  have hk : ∀ k, logHeight₁ (u k) ≤ G g * (finrank ℚ F + ∑ l, logHeight₁ (x l)) := by
    intro k
    have h := h_step_26224 g F (σ ⊕ ν) x (u k) ⟨p k, q k, (hpq k).1, (hpq k).2, (hu k).1, (hu k).2⟩
    simp only [ht, ← Finset.sum_div] at h
    rw [div_le_iff₀ hd] at h
    calc _ ≤ _ := h
      _ = _ := by field_simp
  have hU : ∑ k, logHeight₁ (u k) ≤
      g * (G g : ℝ) * (finrank ℚ F + ∑ l, logHeight₁ (x l)) := by
    refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_assoc]
    have : (card κ : ℝ) ≤ g := by
      simp only [Fintype.card_sum] at hcard
      exact_mod_cast (by omega : card κ ≤ g)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  set d := finrank ℚ F
  have hC : G (n + d) + d ≤ G' (g + d) := by
    have h3 : G (n + d) ≤ G^[3] (g + d) := hG.1 (aux_le_lem_7109 hG g d)
    have h0 : d ≤ G^[3] (g + d) := by
      have := aux_le_lem_5421 hG (Nat.zero_le 3) (g + d)
      rw [Function.iterate_zero_apply] at this
      omega
    calc G (n + d) + d ≤ 2 * G^[3] (g + d) := by omega
      _ ≤ G^[4] (g + d) := (aux_le_lem_449 hG _).trans   (Function.iterate_succ_apply' G 3 _).ge
      _ ≤ G^[99] (g + d) := aux_le_lem_5421 hG            (by norm_num) _
      _ ≤ G' (g + d) := hGG'.2 _
  have hL : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| :=
    le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  rw [hsum]
  exact aux_le_lem_2673 (by positivity) (by positivity) hd.le hL hU
    (by exact_mod_cast (by simp only [n, auxDef_8639]; omega)) (by exact_mod_cast hC)

end aux_sym_5167.V.aux_sym_7037.aux_sym_8946
