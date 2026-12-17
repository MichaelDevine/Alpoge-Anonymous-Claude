import Proofs.NumberField.NumberFieldPlaceValuationLe
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3482.B.AuxNs3591
open MvPolynomial IntermediateField Module aux_sym_10583 AuxNs aux_sym_10004 AuxNs6818.aux_sym_6058 aux_sym_5167.V.aux_sym_7037 Height NumberField Sum aux_sym_5167 aux_sym_5167.V aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open Fintype (card)
noncomputable section

variable {σ α β ι K F : Type} [Field K] [Field F]
abbrev aux_sym_3199 (σ : Type) := MvPolynomial σ ℤ × MvPolynomial σ ℤ
def aux_sym_9275 (x : σ → K) (p : aux_sym_3199 σ) : K := aeval x p.1 * (aeval x p.2)⁻¹
def aux_decl_142 (x : σ → K) (l : σ) (p : aux_sym_3199 σ) : K := aeval x (pderiv l p.1) * (aeval x p.1)⁻¹ - aeval x (pderiv l p.2) * (aeval x p.2)⁻¹
def lam (x : σ ⊕ ι → K) (I : σ → aux_sym_3199 (σ ⊕ ι)) : Matrix σ σ K := .of fun s t => aux_decl_142 x (inl s) (I t)
def aux_sym_2504 (l : σ) (p : aux_sym_3199 σ) : Prop := pderiv l p.1 = 0 ∧ pderiv l p.2 = 0
theorem aux_sym_2504.aux_decl_142 {l : σ} {p} (h : aux_sym_2504 l p) (x : σ → K) : aux_decl_142 x l p = 0 := by simp [AuxNs3591.aux_decl_142, h.1, h.2]
theorem aux_sym_90 (e : α → σ) (P : MvPolynomial α ℤ) {l} (h : ∀ o, e o ≠ l) : pderiv l (rename e P) = 0 := by
  classical exact pderiv_eq_zero_of_notMem_vars fun m => let ⟨o, _, k⟩ := mem_vars_rename _ _ m; h o k
theorem aux_sym_363 (O : ValuationSubring K) (x : σ → K) (l : σ) (h0 : x l ≠ 0) (h1 : 1 + x l ≠ 0) : ∃ p : aux_sym_3199 σ, (aux_sym_388 2 p.1 ∧ aux_sym_388 2 p.2) ∧
    (aeval x p.1 ≠ 0 ∧ aeval x p.2 ≠ 0) ∧ (∀ l', l ≠ l' → aux_sym_2504 l' p) ∧ O.valuation (aux_sym_9275 x p) = 1 ∧ 1 ≤ O.valuation (aux_decl_142 x l p) * aux_sym_9734 O ![1, x l] ^ 2 := by
  obtain ⟨k, a, b⟩ := aux_le_lem_9655 O h0 (m := aux_sym_9734 O ![1, x l]) ((map_one O.valuation).ge.trans
    (Finset.le_sup (f := fun o => O.valuation (![1, x l] o)) (Finset.mem_univ 0))) (Finset.le_sup (f := fun o => O.valuation (![1, x l] o)) (Finset.mem_univ 1))
  have c := aux_lem_8377 (aux_sym_768 l) one_le_two
  have d := aux_lem_4153 aux_sym_8407 (aux_sym_768 l)
  have e : 1 + (x l)⁻¹ = (1 + x l) * (x l)⁻¹ := by field_simp; ring
  fin_cases k
  · exact ⟨(X l, 1), ⟨c, aux_sym_8407⟩, by simpa using h0, fun _ n => ⟨pderiv_X_of_ne n, by simp⟩, by simpa [aux_sym_9275] using a, by simpa [aux_decl_142] using b⟩
  · exact ⟨(1 + X l, 1), ⟨d, aux_sym_8407⟩, by simpa using h1, fun _ n => ⟨by simp [pderiv_X_of_ne n], by simp⟩, by simpa [aux_sym_9275] using a, by simpa [aux_decl_142] using b⟩
  refine ⟨(1 + X l, X l), ⟨d, c⟩, by simpa using ⟨h1, h0⟩, fun _ n => ⟨by simp [pderiv_X_of_ne n], pderiv_X_of_ne n⟩,
    (congrArg _ (by simp [aux_sym_9275, e])).trans a, b.trans_eq (congrArg (O.valuation · * _) ?_)⟩
  simp only [aux_decl_142, map_add, map_one, aeval_X, Derivation.map_one_eq_zero, pderiv_X_self, zero_add]
  show -(x l)⁻¹ ^ 2 / (1 + (x l)⁻¹) = _
  rw [e]; field_simp; ring
theorem aux_sym_7139 {R : Type} [CommRing R] [Algebra R K] [Fintype σ] [DecidableEq σ] (D : Derivation R K K) {x : σ → K} {l : σ}
    (h : ∀ l', D (x l') = if l = l' then 1 else 0) {p : aux_sym_3199 σ} (a : aeval x p.1 ≠ 0) (b : aeval x p.2 ≠ 0) : D (aux_sym_9275 x p) / aux_sym_9275 x p = aux_decl_142 x l p := by
  have c : ∀ P : MvPolynomial σ ℤ, D (aeval x P) = aeval x (pderiv l P) := fun P => by simp [aux_sym_10866.aux_decl_49, h]
  rw [aux_sym_9275, aux_decl_142, D.leibniz, D.leibniz_inv, c, c, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp; ring
variable [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι]
theorem aux_sym_9805 (A : Matrix (α ⊕ β) (α ⊕ β) K) (P : Matrix α α K) (Q : Matrix β β K) (h : ∀ q t, A (inr q) (inl t) = 0)
    (h₁ : ∀ s t, A (inl s) (inl t) = P s t) (h₂ : ∀ s t, A (inr s) (inr t) = Q s t) : A.det = P.det * Q.det := by
  rw [← Matrix.fromBlocks_toBlocks A, show A.toBlocks₂₁ = 0 from Matrix.ext h, Matrix.det_fromBlocks_zero₂₁,
    show A.toBlocks₁₁ = P from Matrix.ext h₁, show A.toBlocks₂₂ = Q from Matrix.ext h₂]
variable [NumberField F]
theorem aux_sym_7575 (B : ℕ) : auxDef_26 B F ≤ (B * B.factorial * 3 : ℕ) * (finrank ℚ F + numberFieldLogDef_14 F) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have f1 : (1 : ℝ) ≤ B.factorial := Nat.one_le_cast.2 B.factorial_pos
  have aux_sym_7933 : 0 ≤ numberFieldLogDef_14 F := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have h1 := Real.pow_div_factorial_le_exp _ (add_nonneg zero_le_one (Real.log_nonneg d1)) B
  rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by linarith)] at h1
  have h2 : numberFieldFinrankLogDef_102 F ≤ numberFieldLogDef_14 F := div_le_self aux_sym_7933 d1
  have h3 := mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.trans (by norm_num : (_ : ℝ) < 3)).le (mul_nonneg (zero_le_one.trans d1) (zero_le_one.trans f1))
  rw [auxDef_26, Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  push_cast; nlinarith
theorem spec {E : ℕ → ℕ} (aux_sym_9137 : AuxNs395.AuxNs5905 E) {G : ℕ} (x : (α ⊕ β) ⊕ ι → F) {κ B : Type} [Fintype κ] (p : κ → aux_sym_3199 ((α ⊕ β) ⊕ ι))
    (c : card ((α ⊕ β) ⊕ ι) + card κ ≤ G) (r : ∀ i, ∃ ρ : MvPolynomial (Option α) ℤ, aux_sym_388 G ρ ∧
      aeval (fun o : Option α => o.elim (x (inr i)) fun t => x (inl (inl t))) ρ = 0 ∧
      aeval (fun o : Option α => o.elim (x (inr i)) fun t => x (inl (inl t))) (pderiv none ρ) ≠ 0)
    (b : ∀ k, aux_sym_388 G (p k).1 ∧ aux_sym_388 G (p k).2) (z : ∀ k, aeval x (p k).1 ≠ 0 ∧ aeval x (p k).2 ≠ 0) (ne : ¬ aux_sym_6190 (E G) (x ∘ inl))
    (I : B → α ⊕ β → κ) (st : ∀ γ t l, inl (inl t) ≠ l → aux_sym_2504 l (p (I γ (inl t)))) (nz : ∀ γ, (lam x (p ∘ I γ)).det ≠ 0) (a a') :
    aux_sym_5526 (fun v => Real.log (aux_sym_2804 v)) (fun γ => (lam x (p ∘ I γ)).det) (fun γ s => aux_sym_9275 x (p (I γ s))) a a' ≤
      (1 / (G + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * auxDef_26 (E G) F := by
  choose Q q0 aux_sym_1323 aux_sym_1492 using r
  let e : ι → Option α → (α ⊕ β) ⊕ ι := fun i o => o.elim (inr i) (inl ∘ inl)
  have aux_sym_1889 : ∀ i, Function.Injective (e i) := by
    rintro i (_ | a) (_ | b) h
    exacts [rfl, absurd h inr_ne_inl, absurd h inl_ne_inr, congrArg some (inl_injective (inl_injective h))]
  have aux_sym_2758 : ∀ i, x ∘ e i = fun o => o.elim (x (inr i)) fun t => x (inl (inl t)) := fun k => _root_.funext fun o => by cases o <;> rfl
  obtain ⟨ρ, aux_sym_6612, r1, r2, aux_sym_1252, aux_sym_8663⟩ : ∃ ρ : ι → MvPolynomial ((α ⊕ β) ⊕ ι) ℤ, (∀ i, aux_sym_388 G (ρ i)) ∧ (∀ i, aeval x (ρ i) = 0) ∧
      (∀ i, aeval x (pderiv (inr i) (ρ i)) ≠ 0) ∧ (∀ i j, j ≠ i → pderiv (inr j) (ρ i) = 0) ∧ ∀ i q, pderiv (inl (inr q)) (ρ i) = 0 :=
    ⟨fun i => rename (e i) (Q i), fun i => aux_lem_31030 (q0 i) _, fun i => by rw [aeval_rename, aux_sym_2758, aux_sym_1323], fun i => by
      rw [show pderiv (inr i) (rename (e i) (Q i)) = _ from pderiv_rename (aux_sym_1889 i) none _, aeval_rename, aux_sym_2758]
      exact aux_sym_1492 i, fun i j h => aux_sym_90 _ _ (by rintro (_ | o) <;> simp [e, h.symm]), fun i q => aux_sym_90 _ _ (by rintro (_ | o) <;> simp [e])⟩
  let v : α ⊕ β → (α ⊕ β) ⊕ ι → F := fun s => Sum.elim (fun t => if s = t then 1 else 0) fun i =>
    -aeval x (pderiv (inl s) (ρ i)) / aeval x (pderiv (inr i) (ρ i))
  let v' : α ⊕ β → κ → F := fun s k => (aeval x (p k).2)⁻¹ * ∑ l, v s l * (aeval x (pderiv l (p k).1) - aeval x (pderiv l (p k).2) * aux_sym_9275 x (p k))
  have en : ∀ s k, (∀ j, v s (inr j) = 0 ∨ aux_sym_2504 (inr j) (p k)) → v' s k / aux_sym_9275 x (p k) = aux_decl_142 x (inl s) (p k) := fun s k h => by
    have := (z k).1; have := (z k).2
    simp only [v']
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := .univ (α := ι)) fun j _ => (h j).elim (fun e => by rw [e, zero_mul]) fun e => by simp [e.1, e.2]]
    simp only [v, elim_inl, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, aux_sym_9275, aux_decl_142]
    field_simp; ring
  have e1 := fun γ s t => en s (I γ (inl t)) fun j => .inr (st γ t _ inl_ne_inr)
  have aux_sym_5952 : ∀ γ, matrixDetDef_2 (fun k => aux_sym_9275 x (p k)) v' (I γ) = (lam x (p ∘ I γ)).det := fun γ => by
    have := fun q t => (st γ t (inl (inr q)) (by simp)).aux_decl_142 x
    rw [aux_sym_9805 (lam x (p ∘ I γ)) (.of fun s t => aux_decl_142 x (inl (inl s)) (p (I γ (inl t)))) (.of fun s t => aux_decl_142 x (inl (inr s)) (p (I γ (inr t)))) this
      (fun _ _ => rfl) fun _ _ => rfl]
    exact aux_sym_9805 _ _ _ (fun q t => (e1 γ (inr q) t).trans (this q t)) (fun s t => e1 γ (inl s) t) fun q q' =>
      en (inr q) (I γ (inr q')) fun j => .inl (by simp [v, aux_sym_8663])
  rw [← _root_.funext aux_sym_5952]
  exact (aux_sym_9137 G _ ι κ ρ _ _ c (fun i => aux_lem_8377 (aux_sym_6612 i) (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)) b F x v _ v' ⟨r1, by
      rw [show (Matrix.of fun i j => aeval x (pderiv (inr j) (ρ i))) = .diagonal fun i => aeval x (pderiv (inr i) (ρ i)) from
        Matrix.ext fun i j => by by_cases h : i = j <;> simp [h, aux_sym_1252 i j, Ne.symm], Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => r2 i, fun _ _ => rfl, fun s i => by
      rw [Fintype.sum_sum_type, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ h => by rw [aux_sym_1252 i j h, map_zero, mul_zero]]
      simp [v, div_mul_cancel₀ _ (r2 i)]⟩ (fun k => ⟨(z k).2, (mul_comm _ _).trans (inv_mul_cancel_right₀ (z k).2 _)⟩)
    fun s k => mul_inv_cancel_left₀ (z k).2 _).resolve_left ne (fun w => I (a w)) (fun w => I (a' w)) (fun _ => aux_sym_5952 _ ▸ nz _) fun _ => aux_sym_5952 _ ▸ nz _

theorem aux_sym_8738 (g : ℕ) : ∃ E : ℕ → ℕ, E (T 12 g) ≤ T 30 g ∧ AuxNs395.AuxNs5905 E := by
  refine ⟨_, ?_, aux_decl_310⟩
  refine aux_decl_769 14 12 ?_
  generalize T 12 g = R
  have a : Le 6 R (((R + 1) ^ 3 + 1) ^ 5) := ((((Le.aux_decl_256 (j := 0) le_rfl).add Le.aux_sym_373).pow Le.aux_sym_373).add Le.aux_sym_373).pow Le.aux_sym_373
  have b : Le 6 R (10 ^ 15) := Le.pow (j := 4) Le.aux_sym_373 Le.aux_sym_373
  have c := b.mul a
  generalize 10 ^ 15 * ((R + 1) ^ 3 + 1) ^ 5 = Z at c ⊢
  exact (Le.pow Le.aux_sym_373 (Le.pow Le.aux_sym_373 (Le.pow Le.aux_sym_373 c))).add Le.aux_sym_373
attribute [local irreducible] T in
set_option maxHeartbeats 800000 in
theorem pow (aux_sym_947 : mvpolyOptionAevalDef_9) (cd : mvpolyCardDef_10) (aux_sym_5862 : numberFieldCardSumDef) (ms : auxDef_9009) : auxDef_12860 := by
  intro F ι _ _ _ n ν k g r c S y M κ H aux_sym_9338 aux_sym_5923 aux_sym_6568 H0 h_step_15264 ne hH D U hD hU g₀ a f h h' aux_sym_6713 q0 ta aux_sym_6746 loc
  classical
  obtain ⟨-, t2, aux_sym_9222, aux_sym_8421⟩ := aux_sym_5862 M.L F _ (Sum.elim M.ξ M.η) M.z
  let e : (S ⊕ Fin n × Fin ν) ⊕ ι → ι ⊕ Fin n × Fin ν := Sum.elim (Sum.map (↑) id) inl
  have cs : card ((S ⊕ Fin n × Fin ν) ⊕ ι) ≤ g := by have := M.aux_sym_425.2.1; simp only [Fintype.card_sum] at this ⊢; omega
  have cS : card (S ⊕ Fin n × Fin ν) ≤ g := le_trans (by rw [Fintype.card_sum (β := ι)]; omega) cs
  have g2 : g + 2 + g ≤ T 1 g := le_trans (by nlinarith) (aux_sym_10582 g)
  have aux_sym_421 : g + 2 + (g + 2) ≤ T 7 g := aux_decl_769 1 1 ((Le.aux_decl_256 (by omega)).add (Le.aux_decl_256 (by omega)))
  have mem : ∀ {x}, AuxNs6360 (T 7 g) (Sum.elim M.ξ M.η) x → x ∈ M.z.A := fun h => M.aux_sym_10488 _ (aux_lem_11531 h (aux_le_lem_5015 (by omega) le_rfl))
  have aux_sym_3055 : ∀ l, AuxNs6360 1 (Sum.elim M.ξ M.η) (Sum.elim M.ξ M.η l) := fun l => by simpa using aeval_lem_40 (aux_sym_768 l) id
  have aux_sym_2220 : ∀ l, aux_sym_5458 M.z (Sum.elim M.ξ M.η l) (Sum.elim c y l) := fun l => by
    have := aux_sym_251 (mem (aux_lem_11531 (aux_sym_3055 l) (by omega)))
    rcases l with i | q
    exacts [this.imp fun _ h => ⟨h.1, h.2.trans (M.val.1 i)⟩, this.imp fun _ h => ⟨h.1, h.2.trans (M.val.2 q)⟩]
  obtain ⟨X, hX⟩ : ∃ X, X = Sum.elim M.ξ M.η ∘ e := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim c y ∘ e := ⟨_, rfl⟩
  have aux_sym_7779 := aux_sym_5458.ev (ξ := X) (t := x) (z := M.z) fun l => by rw [hX, hx]; exact aux_sym_2220 (e l)
  have aux_sym_8729 : ∀ t, X (inl (inl t)) = M.ξ t := fun _ => congrFun hX _
  have aux_sym_4611 : ∀ {G P}, aux_sym_388 G P → AuxNs6360 G (Sum.elim M.ξ M.η) (aeval X P) := fun b => by rw [hX]; exact aeval_lem_40 b e
  obtain ⟨_, aux_sym_8218⟩ := aux_sym_7222 (S := {p : aux_sym_3199 ((S ⊕ Fin n × Fin ν) ⊕ ι) | (aux_sym_388 (g + 2) p.1 ∧ aux_sym_388 (g + 2) p.2) ∧ aeval X p.1 ≠ 0 ∧ aeval X p.2 ≠ 0})
    ((Set.encard_le_encard fun p h => h.1).trans (aux_sym_1882 cd))
  generalize hQ : {p : aux_sym_3199 ((S ⊕ Fin n × Fin ν) ⊕ ι) | (aux_sym_388 (g + 2) p.1 ∧ aux_sym_388 (g + 2) p.2) ∧ aeval X p.1 ≠ 0 ∧ aeval X p.2 ≠ 0} = Q at *
  have mQ := fun p : Q => hQ.ge p.2
  have aux_sym_1850 := fun {P} (b : aux_sym_388 (g + 2) P) n => (aux_sym_7779 P).aux_decl_130 n (mem (aux_sym_4614 (aux_lem_11531 (aux_sym_4611 b) (by omega))))
  let B := {I : S ⊕ Fin n × Fin ν → Q // (∀ t l, inl (inl t) ≠ l → aux_sym_2504 l (I (inl t)).1) ∧ (lam X ((↑) ∘ I)).det ≠ 0}
  have aux_sym_9685 : ∀ I : B, AuxNs6360 (T 7 g) (Sum.elim M.ξ M.η) (lam X ((↑) ∘ I.1)).det := fun I => aux_lem_11531 (det_lem_58 (g := 13 * (g + 1)) fun s t => by
      obtain ⟨⟨p, q⟩, -⟩ := mQ (I.1 t)
      rw [lam, Matrix.of_apply, aux_decl_142, sub_eq_add_neg]
      exact aux_lem_11531 (aux_lem_29324 (aux_sym_3692 (aux_sym_4611 (aux_lem_2960 p _)) (aux_sym_4614 (aux_sym_4611 p))) (aux_lem_32247 (aux_sym_3692 (aux_sym_4611 (aux_lem_2960 q _)) (aux_sym_4614 (aux_sym_4611 q))))) (by omega))
    (aux_decl_769 5 0 ((Le.aux_decl_256 (aux_sym_8093 0 cS)).aux_lem_357.mul ((((Le.aux_decl_256 (aux_sym_8093 0 cS)).mul (Le.mul Le.aux_sym_373 ((Le.aux_decl_256 (j := 0) (aux_le_lem_4708 0 g)).add Le.aux_sym_373))).add Le.aux_sym_373))))
  have sj : ∀ I : B, aux_sym_5458 M.z (lam X ((↑) ∘ I.1)).det (lam x ((↑) ∘ I.1)).det := fun I => aux_sym_5458.det fun s t =>
    ((aux_sym_7779 _).mul (aux_sym_1850 (mQ _).1.1 (mQ _).2.1).2).aux_sym_60 ((aux_sym_7779 _).mul (aux_sym_1850 (mQ _).1.2 (mQ _).2.2).2)
  have aux_sym_5336 : T 8 (g + 2 + card ((S ⊕ Fin n × Fin ν) ⊕ ι)) ≤ T 10 g := aux_decl_268 (le_trans (by omega) g2)
  obtain ⟨E, hE, aux_sym_9137⟩ := aux_sym_8738 g
  have fs := spec aux_sym_9137 (G := T 12 g) x ((↑) : Q → _) (aux_decl_769 2 10 ((Le.aux_decl_256 (aux_sym_8093 10 cs)).add (((Le.aux_decl_256 aux_sym_5336).mul (Le.aux_decl_256 aux_sym_5336)).aux_sym_224 aux_sym_8218)))
    (fun i => (aux_sym_947 F S (fun t => c t) (c i) k (fun ⟨P, p0, p1, p2⟩ => ne ⟨rename inl P, (map_ne_zero_iff _ (rename_injective _ inl_injective)).2 p0,
      aux_lem_8377 (aux_lem_31030 p1 _) (aux_sym_8093 30 aux_sym_9338), by rwa [aeval_rename]⟩) ((M.alg i).imp fun P p => ⟨p.1, p.2.1, aux_sym_5458.aux_sym_256 (z := M.z) (by
        rw [← p.2.2]; refine aux_sym_5458.ev ?_ P; rintro (_ | t); exacts [aux_sym_2220 (inl i), aux_sym_2220 (inl t)])⟩)).imp fun _ h => ⟨aux_lem_8377 h.1 (aux_decl_769 3 0
          ((Le.pow Le.aux_sym_373 (Le.aux_decl_256 (aux_sym_8093 0 aux_sym_9338))).mul (Le.aux_decl_256 (aux_sym_8093 0 aux_sym_9338)))), by rw [hx]; exact h.2⟩)
    (fun p => ⟨aux_lem_8377 (mQ p).1.1 (aux_decl_548 (le_trans (by omega) g2)), aux_lem_8377 (mQ p).1.2 (aux_decl_548 (le_trans (by omega) g2))⟩)
    (fun p => ⟨(aux_sym_1850 (mQ p).1.1 (mQ p).2.1).1, (aux_sym_1850 (mQ p).1.2 (mQ p).2.2).1⟩) (fun ⟨P, p0, p1, p2⟩ => ne ⟨P, p0, aux_lem_8377 p1 hE, by
      rw [← p2, hx]; exact congrArg (aeval · P) (_root_.funext (by rintro (_ | _) <;> rfl))⟩) (B := B) (↑) (fun I => I.2.1) fun I => ((sj I).aux_decl_130 I.2.2 (mem (aux_sym_4614 (aux_sym_9685 I)))).1
  choose h₁ f1 f2 using aux_sym_6746
  obtain ⟨ι₁, _, a', a1, a2, a3, aux_sym_6438⟩ := aux_sym_9222 _ _ _ n ta
  obtain ⟨ι₂, _, b', aux_sym_8407, -, aux_sym_5404, aux_sym_9087⟩ := t2 _ _ _ _ _ _ (aux_sym_8421 _ _ _ _ f2) (aux_sym_9222 _ _ _ (2 * r) (aux_sym_8421 S 1 (fun t O => aux_sym_9734 O ![1, M.ξ t]) (fun t => aux_sym_2211 ![1, c t]) fun t => by
    have v : (fun i => M.z.val (![1, M.ξ t] i)) = ![1, c t] := _root_.funext (Fin.forall_fin_two.2 ⟨aux_sym_5458.val ⟨1, rfl, map_one _⟩, M.val.1 t⟩)
    exact ⟨_, inferInstance, ![1, M.ξ t], Fin.forall_fin_two.2 ⟨⟨aux_sym_1323, one_mem _⟩, aux_sym_3055 (inl t), mem (aux_lem_11531 (aux_sym_3055 (inl t)) (by omega))⟩,
      v.trans_ne fun z => one_ne_zero (congrFun z 0), fun _ => rfl, congrArg aux_sym_2211 v⟩))
  have h_step_16895 : card S ≤ card ι := (Fintype.card_coe S).trans_le S.card_le_univ
  have aux_sym_9923 : card (Fin n) * g + 2 * r * (card S * 1) ≤ T 7 g := aux_decl_769 3 0 (((Le.aux_decl_256 (aux_sym_8093 0 ((Fintype.card_fin n).trans_le aux_sym_6568))).mul (Le.aux_decl_256 (aux_le_lem_4708 0 g))).add
    ((Le.mul Le.aux_sym_373 (Le.aux_decl_256 (j := 0) (aux_sym_8093 0 aux_sym_5923))).mul (Le.aux_decl_256 (aux_sym_8093 0 (by rw [Fintype.card_sum] at cS; omega)))))
  have h_step_30105 : n * g ≤ T 7 g := le_trans (by rw [Fintype.card_fin]; omega) aux_sym_9923
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have m := ms M.L F _ _ ι₁ ι₂ B _ (T 7 g) r _ _ M.z a' b' (g₀ ^ n) (fun I => (lam X ((↑) ∘ I.1)).det) (fun I s => aux_sym_9275 X (I.1 s))
    (finrank ℚ F * (H + auxDef_26 (E (T 12 g)) F))
    ⟨M.aux_sym_425.1, aux_sym_8093 7 (M.aux_sym_425.2.1.trans aux_sym_9338), fun l => (M.aux_sym_425.2.2 l).imp fun _ h => ⟨h.1, aux_lem_8377 h.2.1 (aux_sym_8093 7 aux_sym_9338), h.2.2⟩⟩ (aux_sym_8093 7 aux_sym_5923)
    (fun _ h => M.aux_sym_10488 _ (aux_lem_11531 h (aux_decl_268 le_rfl))) (fun z => a2 (_root_.funext fun i => (congrArg M.z.val (congrFun z i)).trans (aux_sym_251 M.z.A.zero_mem).aux_sym_256)) (pow_ne_zero _ aux_sym_6713) (by
      rintro _ (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      exacts [aux_lem_11531 (aux_lem_15354 q0 n) h_step_30105, aux_lem_11531 (a1 i).1 h_step_30105, aux_lem_11531 (aux_sym_8407 i).1 aux_sym_9923])
    (fun I => ⟨I.2.2, aux_sym_9685 I, fun s => ⟨mul_ne_zero (mQ _).2.1 (inv_ne_zero (mQ _).2.2), aux_lem_11531 (aux_sym_3692 (aux_sym_4611 (mQ _).1.1) (aux_sym_4614 (aux_sym_4611 (mQ _).1.2))) aux_sym_421⟩⟩)
    (fun O o => ?_) fun α β => ?_
  · have aux_sym_7933 : 0 ≤ numberFieldLogDef_14 F := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    have l1 : ((r * (E (T 12 g) * (E (T 12 g)).factorial * 3) + T 50 (T 7 g) : ℕ) : ℝ) ≤ (T 70 g : ℕ) := Nat.cast_le.2 (aux_decl_769 6 58
      (((Le.aux_decl_256 (aux_sym_8093 58 aux_sym_5923)).mul ((((Le.aux_decl_256 (aux_decl_548 hE)).mul (Le.aux_decl_256 (j := 0) (aux_decl_548 hE)).aux_lem_357).mul Le.aux_sym_373))).add (Le.aux_decl_256 (aux_decl_268 le_rfl))))
    have aux_sym_1247 := mul_le_mul_of_nonneg_left (aux_sym_7575 (F := F) (E (T 12 g))) (Nat.cast_nonneg r)
    have aux_sym_2187 := Finset.sum_le_card_nsmul .univ _ _ fun i _ => f1 i
    have aux_sym_3490 := (Finset.sum_le_card_nsmul .univ (fun t : S => aux_sym_2211 ![1, c t]) _ fun t _ => hH (inl t)).trans
      (nsmul_le_nsmul_left H0 (h_step_16895.trans (Nat.le_self_pow two_ne_zero _)))
    have aux_sym_10256 := mul_le_mul_of_nonneg_left aux_sym_3490 (Nat.cast_nonneg r)
    have aux_sym_6523 := mul_le_mul_of_nonneg_right l1 (add_nonneg (zero_le_one.trans d1) aux_sym_7933)
    have aux_sym_2344 := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (T 50 (T 7 g))) (le_add_of_le_of_nonneg d1 aux_sym_7933)
    rw [(div_eq_iff (by linarith)).1 aux_sym_6438, (div_eq_iff (by linarith)).1 aux_sym_9087, mul_left_comm, mul_comm, mul_comm _ (finrank ℚ F : ℝ), ← mul_add,
      ← mul_add] at m
    replace m := le_of_mul_le_mul_left m (by linarith)
    simp only [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_mul r, Nat.cast_mul 2, Nat.cast_ofNat] at aux_sym_2187 aux_sym_10256 aux_sym_6523 m
    linarith
  · choose u u1 aux_sym_8753 aux_sym_10939 using loc O o
    choose p q p1 p2 aux_sym_838 aux_sym_2364 using fun i b => (hU i (u i) (u1 i)).2 b
    choose w c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 using fun t : S => aux_sym_363 O X (inl (inl t)) ((aux_sym_8729 t).trans_ne (M.aux_sym_425.1.ne_zero (inl t))) fun z =>
      M.aux_sym_425.1.transcendental (inl t) (show IsAlgebraic ℚ (M.ξ t) by rw [← aux_sym_8729, eq_neg_of_add_eq_zero_right z]; exact isAlgebraic_one.neg)
    let ε : Fin n → ι ⊕ Fin ν → (S ⊕ Fin n × Fin ν) ⊕ ι := fun i => Sum.elim inr fun b => inl (inr (i, b))
    have h_step_52731 : ∀ i P, aeval X (rename (ε i) P : MvPolynomial _ ℤ) = aeval (Sum.elim M.ξ fun b => M.η (i, b)) P := fun i P => by
      rw [aeval_rename, hX]; exact congrArg (aeval · P) (_root_.funext (by rintro (_ | _) <;> rfl))
    have aux_sym_7726 := fun i b => (aux_sym_2364 i b).symm.trans_ne (mul_ne_zero (aux_sym_838 i b) (O.valuation.ne_zero_iff.1 ((aux_sym_8753 i b).trans_ne one_ne_zero)))
    have aux_sym_8279 := fun i b => (mul_inv_eq_iff_eq_mul₀ (aux_sym_838 i b)).2 ((aux_sym_2364 i b).symm.trans (mul_comm _ _))
    let I : S ⊕ Fin n × Fin ν → Q := Sum.elim (fun t => ⟨w t, hQ.le ⟨⟨aux_lem_8377 (c1 t).1 le_add_self, aux_lem_8377 (c1 t).2 le_add_self⟩, c2 t⟩⟩) fun s =>
      ⟨(rename (ε s.1) (p s.1 s.2), rename (ε s.1) (q s.1 s.2)), hQ.le ⟨⟨aux_lem_8377 (aux_lem_31030 (p1 _ _) _) le_self_add, aux_lem_8377 (aux_lem_31030 (p2 _ _) _) le_self_add⟩,
        (h_step_52731 _ _).trans_ne (aux_sym_7726 _ _), (h_step_52731 _ _).trans_ne (aux_sym_838 _ _)⟩⟩
    have dt : (lam X ((↑) ∘ I)).det = (∏ t, aux_decl_142 X (inl (inl t)) (w t)) * ∏ i, (auxDef_7729 (D i) (u i)).1 := by
      have e0 : ∀ i, (auxDef_7729 (D i) (u i)).1 = (Matrix.of fun b b' => (D i b (u i b') / u i b').1).det := fun i =>
        (adjoin κ (Set.range fun b => M.η (i, b))).val.toRingHom.map_det (Matrix.of fun b b' => D i b (u i b') / u i b')
      rw [← Matrix.det_diagonal (n := S), Finset.prod_congr rfl fun i _ => e0 i,
        ← Matrix.det_blockDiagonal, ← Matrix.det_submatrix_equiv_self (Equiv.prodComm (Fin n) (Fin ν))]
      refine aux_sym_9805 _ _ _ (fun q t => (aux_sym_10146 t (inl (inr q)) (by simp)).aux_decl_142 X) (fun s t => ?_) fun ⟨i, b⟩ ⟨i', b'⟩ => ?_
      · obtain rfl | z := eq_or_ne s t
        · rw [Matrix.diagonal_apply_eq]; rfl
        rw [Matrix.diagonal_apply_ne _ z]
        exact (aux_sym_10146 t (inl (inl s)) fun k => z (inl_injective (inl_injective k)).symm).aux_decl_142 X
      rw [Matrix.submatrix_apply, Equiv.prodComm_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.swap_prod_mk]
      change aux_decl_142 X (inl (inr (i, b))) (rename (ε i') (p i' b'), rename (ε i') (q i' b')) = _
      obtain rfl | z := eq_or_ne i i'
      · let W : ι ⊕ Fin ν → adjoin κ (Set.range fun b => M.η (i, b)) := Sum.elim (fun l => algebraMap κ _ ⟨_, h_step_15264 l⟩) fun b => ⟨_, subset_adjoin _ _ ⟨b, rfl⟩⟩
        have h_step_35953 : ∀ P : MvPolynomial _ ℤ, (aeval W P).1 = aeval (Sum.elim M.ξ fun b => M.η (i, b)) P := fun P =>
          (aux_sym_10866.aeval_eq_of_ring_hom_lem (adjoin κ _).val.toRingHom W P).trans (congrArg (aeval · P) (_root_.funext (by rintro (_ | _) <;> rfl)))
        have := congrArg Subtype.val (aux_sym_7139 (D i b) (x := W) (l := inr b) (by
          rintro (l | l); exacts [(D i b).map_algebraMap _, (hD i b l).trans (by simp)]) (p := (p i b', q i b'))
          (fun z => aux_sym_7726 i b' ((h_step_35953 _).symm.trans (congrArg Subtype.val z))) fun z => aux_sym_838 i b' ((h_step_35953 _).symm.trans (congrArg Subtype.val z)))
        rw [show aux_sym_9275 W _ = u i b' from Subtype.ext ((congrArg₂ (· * ·⁻¹) (h_step_35953 _) (h_step_35953 _)).trans (aux_sym_8279 i b'))] at this
        rw [Matrix.blockDiagonal_apply_eq, Matrix.of_apply, this]
        have j : Function.Injective (ε i) := by
          rintro (_ | _) (_ | _) h
          exacts [congrArg inl (inr_injective h), absurd h inr_ne_inl, absurd h inl_ne_inr,
            congrArg inr (congrArg Prod.snd (inr_injective (inl_injective h)))]
        change aux_decl_142 X (ε i (inr b)) _ = _
        simp only [aux_decl_142, pderiv_rename j, h_step_52731, ← h_step_35953]; rfl
      have o : ∀ s, ε i' s ≠ inl (inr (i, b)) := by
        rintro (_ | _) k
        exacts [inr_ne_inl k, z (congrArg Prod.fst (inr_injective (inl_injective k))).symm]
      rw [Matrix.blockDiagonal_apply_ne _ _ _ z, aux_decl_142, aux_sym_90 (ε i') (p i' b') o, aux_sym_90 (ε i') (q i' b') o, map_zero, zero_mul, zero_mul, sub_zero]
    refine ⟨⟨I, aux_sym_10146, dt.trans_ne (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun t _ z => by simpa [z] using aux_sym_4544 t)
      (Finset.prod_ne_zero_iff.2 fun i _ z => (hU i _ (u1 i)).1 (Subtype.ext z)))⟩, ?_, ?_⟩
    · rintro (t | s)
      · exact aux_sym_10046 t
      change O.valuation (aeval X (rename (ε s.1) (p s.1 s.2)) * (aeval X (rename (ε s.1) (q s.1 s.2)))⁻¹) = 1
      rw [h_step_52731, h_step_52731, aux_sym_8279, aux_sym_8753]
    have h1 := Finset.prod_le_prod' fun i (_ : i ∈ Finset.univ) => aux_sym_10939 i
    have h2 := one_le_pow_of_one_le' (Finset.one_le_prod' fun l (_ : l ∈ Finset.univ) => aux_sym_4544 l) r
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_pow] at h1
    rw [Finset.prod_mul_distrib, Finset.prod_pow, mul_pow, ← pow_mul] at h2
    change _ ≤ O.valuation (lam X ((↑) ∘ I)).det ^ r * _
    rw [dt, a3, aux_sym_5404, map_pow, map_mul, map_prod, map_prod, ← mul_pow (O.valuation g₀), mul_pow (∏ t, _), mul_comm (_ ^ r) (_ ^ r), mul_mul_mul_comm]
    exact h1.trans (le_mul_of_one_le_right' (by simpa only [aux_sym_8729] using h2))
  rw [_root_.funext fun I => (sj I).val, show (fun (I : B) s => M.z.val (aux_sym_9275 X (I.1 s))) = fun I s => aux_sym_9275 x (I.1 s) from
    _root_.funext fun I => _root_.funext fun s => ((aux_sym_7779 _).mul (aux_sym_1850 (mQ _).1.2 (mQ _).2.2).2).val, mul_add]
  refine (fs α β).trans (add_le_add ?_ le_rfl)
  have h1 := Finset.sum_le_card_nsmul .univ (fun l => logHeight₁ (x l)) (finrank ℚ F * H) fun l _ => by
    refine le_trans (le_of_eq ?_) ((logHeight_comp_le ![1, 0] _).trans ((div_le_iff₀' (by linarith)).1 (hH (e l))))
    rw [logHeight₁_eq_logHeight, hx]
    exact congrArg _ (_root_.funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  rw [one_div_mul_eq_div, div_le_iff₀' (by positivity), ← Nat.cast_succ, ← nsmul_eq_mul]
  exact h1.trans (nsmul_le_nsmul_left (by positivity) ((aux_sym_8093 12 cs).trans (Nat.le_succ _)))

end
end AuxNs3482.B.AuxNs3591
