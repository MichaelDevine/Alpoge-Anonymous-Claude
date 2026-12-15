import Proofs.WittSubspace.CoreArithmeticNs2084CoeffAbsEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs1172.B.CoreArithmeticNs2084
open MvPolynomial IntermediateField Module ArtinGaloisNs3042 PolynomialRingsNs ArtinGaloisNs2890 PolynomialRingsNs2312.ContainsSpecialLinear Arithmetic2.V.EffectiveForm Height NumberField Sum Arithmetic2 Arithmetic2.V Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Fintype (card)
noncomputable section

variable {σ α β ι K F : Type} [Field K] [Field F]
abbrev BinaryPolynomial (σ : Type) := MvPolynomial σ ℤ × MvPolynomial σ ℤ
def matrix_linear_eq_lem_11738 (x : σ → K) (p : BinaryPolynomial σ) : K := aeval x p.1 * (aeval x p.2)⁻¹
def IsSumLtPred (x : σ → K) (l : σ) (p : BinaryPolynomial σ) : K := aeval x (pderiv l p.1) * (aeval x p.1)⁻¹ - aeval x (pderiv l p.2) * (aeval x p.2)⁻¹
def lam (x : σ ⊕ ι → K) (I : σ → BinaryPolynomial (σ ⊕ ι)) : Matrix σ σ K := .of fun s t => IsSumLtPred x (inl s) (I t)
def MatrixLinearNs718 (l : σ) (p : BinaryPolynomial σ) : Prop := pderiv l p.1 = 0 ∧ pderiv l p.2 = 0
theorem MatrixLinearNs718.IsSumLtPred {l : σ} {p} (h : MatrixLinearNs718 l p) (x : σ → K) : IsSumLtPred x l p = 0 := by simp [CoreArithmeticNs2084.IsSumLtPred, h.1, h.2]
theorem IsTensorLiouvilleLtPred (e : α → σ) (P : MvPolynomial α ℤ) {l} (h : ∀ o, e o ≠ l) : pderiv l (rename e P) = 0 := by
  classical exact pderiv_eq_zero_of_notMem_vars fun m => let ⟨o, _, k⟩ := mem_vars_rename _ _ m; h o k
theorem ArtinGaloisStruct12 (O : ValuationSubring K) (x : σ → K) (l : σ) (h0 : x l ≠ 0) (h1 : 1 + x l ≠ 0) : ∃ p : BinaryPolynomial σ, (Bounded2 2 p.1 ∧ Bounded2 2 p.2) ∧
    (aeval x p.1 ≠ 0 ∧ aeval x p.2 ≠ 0) ∧ (∀ l', l ≠ l' → MatrixLinearNs718 l' p) ∧ O.valuation (matrix_linear_eq_lem_11738 x p) = 1 ∧ 1 ≤ O.valuation (IsSumLtPred x l p) * valDef_34 O ![1, x l] ^ 2 := by
  obtain ⟨k, a, b⟩ := val_le_lem_280 O h0 (m := valDef_34 O ![1, x l]) ((map_one O.valuation).ge.trans
    (Finset.le_sup (f := fun o => O.valuation (![1, x l] o)) (Finset.mem_univ 0))) (Finset.le_sup (f := fun o => O.valuation (![1, x l] o)) (Finset.mem_univ 1))
  have c := mvpoly_poly_eq_lem_672 (mvpoly_poly_eq_lem_126 l) one_le_two
  have d := witt_subspace_eq_lem_398 mvpoly_poly_eq_lem_1986 (mvpoly_poly_eq_lem_126 l)
  have e : 1 + (x l)⁻¹ = (1 + x l) * (x l)⁻¹ := by field_simp; ring
  fin_cases k
  · exact ⟨(X l, 1), ⟨c, mvpoly_poly_eq_lem_1986⟩, by simpa using h0, fun _ n => ⟨pderiv_X_of_ne n, by simp⟩, by simpa [matrix_linear_eq_lem_11738] using a, by simpa [IsSumLtPred] using b⟩
  · exact ⟨(1 + X l, 1), ⟨d, mvpoly_poly_eq_lem_1986⟩, by simpa using h1, fun _ n => ⟨by simp [pderiv_X_of_ne n], by simp⟩, by simpa [matrix_linear_eq_lem_11738] using a, by simpa [IsSumLtPred] using b⟩
  refine ⟨(1 + X l, X l), ⟨d, c⟩, by simpa using ⟨h1, h0⟩, fun _ n => ⟨by simp [pderiv_X_of_ne n], pderiv_X_of_ne n⟩,
    (congrArg _ (by simp [matrix_linear_eq_lem_11738, e])).trans a, b.trans_eq (congrArg (O.valuation · * _) ?_)⟩
  simp only [IsSumLtPred, map_add, map_one, aeval_X, Derivation.map_one_eq_zero, pderiv_X_self, zero_add]
  show -(x l)⁻¹ ^ 2 / (1 + (x l)⁻¹) = _
  rw [e]; field_simp; ring
theorem primeDef_174 {R : Type} [CommRing R] [Algebra R K] [Fintype σ] [DecidableEq σ] (D : Derivation R K K) {x : σ → K} {l : σ}
    (h : ∀ l', D (x l') = if l = l' then 1 else 0) {p : BinaryPolynomial σ} (a : aeval x p.1 ≠ 0) (b : aeval x p.2 ≠ 0) : D (matrix_linear_eq_lem_11738 x p) / matrix_linear_eq_lem_11738 x p = IsSumLtPred x l p := by
  have c : ∀ P : MvPolynomial σ ℤ, D (aeval x P) = aeval x (pderiv l P) := fun P => by simp [ArtinGaloisNs3144.log_card_sum_le_lem, h]
  rw [matrix_linear_eq_lem_11738, IsSumLtPred, D.leibniz, D.leibniz_inv, c, c, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp; ring
variable [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι]
theorem det_eq_lem_342 (A : Matrix (α ⊕ β) (α ⊕ β) K) (P : Matrix α α K) (Q : Matrix β β K) (h : ∀ q t, A (inr q) (inl t) = 0)
    (h₁ : ∀ s t, A (inl s) (inl t) = P s t) (h₂ : ∀ s t, A (inr s) (inr t) = Q s t) : A.det = P.det * Q.det := by
  rw [← Matrix.fromBlocks_toBlocks A, show A.toBlocks₂₁ = 0 from Matrix.ext h, Matrix.det_fromBlocks_zero₂₁,
    show A.toBlocks₁₁ = P from Matrix.ext h₁, show A.toBlocks₂₂ = Q from Matrix.ext h₂]
variable [NumberField F]
theorem monoAbsDef (B : ℕ) : artinGaloisDef_10 B F ≤ (B * B.factorial * 3 : ℕ) * (finrank ℚ F + discrLogAbsDef_2 F) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have f1 : (1 : ℝ) ≤ B.factorial := Nat.one_le_cast.2 B.factorial_pos
  have convexMeasureDef_642 : 0 ≤ discrLogAbsDef_2 F := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have h1 := Real.pow_div_factorial_le_exp _ (add_nonneg zero_le_one (Real.log_nonneg d1)) B
  rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by linarith)] at h1
  have h2 : discrFinrankLogDef_4 F ≤ discrLogAbsDef_2 F := div_le_self convexMeasureDef_642 d1
  have h3 := mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.trans (by norm_num : (_ : ℝ) < 3)).le (mul_nonneg (zero_le_one.trans d1) (zero_le_one.trans f1))
  rw [artinGaloisDef_10, Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  push_cast; nlinarith
theorem spec {E : ℕ → ℕ} (matrixMatrixDef_250 : PointBounds.MatrixLinearQuotientsNs E) {G : ℕ} (x : (α ⊕ β) ⊕ ι → F) {κ B : Type} [Fintype κ] (p : κ → BinaryPolynomial ((α ⊕ β) ⊕ ι))
    (c : card ((α ⊕ β) ⊕ ι) + card κ ≤ G) (r : ∀ i, ∃ ρ : MvPolynomial (Option α) ℤ, Bounded2 G ρ ∧
      aeval (fun o : Option α => o.elim (x (inr i)) fun t => x (inl (inl t))) ρ = 0 ∧
      aeval (fun o : Option α => o.elim (x (inr i)) fun t => x (inl (inl t))) (pderiv none ρ) ≠ 0)
    (b : ∀ k, Bounded2 G (p k).1 ∧ Bounded2 G (p k).2) (z : ∀ k, aeval x (p k).1 ≠ 0 ∧ aeval x (p k).2 ≠ 0) (ne : ¬ Exceptional (E G) (x ∘ inl))
    (I : B → α ⊕ β → κ) (st : ∀ γ t l, inl (inl t) ≠ l → MatrixLinearNs718 l (p (I γ (inl t)))) (nz : ∀ γ, (lam x (p ∘ I γ)).det ≠ 0) (a a') :
    artin_galois_lt_of_sum_lem (fun v => Real.log (norm_integral_eq_of_measurable_lem v)) (fun γ => (lam x (p ∘ I γ)).det) (fun γ s => matrix_linear_eq_lem_11738 x (p (I γ s))) a a' ≤
      (1 / (G + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * artinGaloisDef_10 (E G) F := by
  choose Q q0 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using r
  let e : ι → Option α → (α ⊕ β) ⊕ ι := fun i o => o.elim (inr i) (inl ∘ inl)
  have matrix_linear_eq_lem_2184 : ∀ i, Function.Injective (e i) := by
    rintro i (_ | a) (_ | b) h
    exacts [rfl, absurd h inr_ne_inl, absurd h inl_ne_inr, congrArg some (inl_injective (inl_injective h))]
  have complexAnalyticDef_42 : ∀ i, x ∘ e i = fun o => o.elim (x (inr i)) fun t => x (inl (inl t)) := fun k => _root_.funext fun o => by cases o <;> rfl
  obtain ⟨ρ, abelianHeightsDef_526, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ : ∃ ρ : ι → MvPolynomial ((α ⊕ β) ⊕ ι) ℤ, (∀ i, Bounded2 G (ρ i)) ∧ (∀ i, aeval x (ρ i) = 0) ∧
      (∀ i, aeval x (pderiv (inr i) (ρ i)) ≠ 0) ∧ (∀ i j, j ≠ i → pderiv (inr j) (ρ i) = 0) ∧ ∀ i q, pderiv (inl (inr q)) (ρ i) = 0 :=
    ⟨fun i => rename (e i) (Q i), fun i => witt_subspace_le_lem_1258 (q0 i) _, fun i => by rw [aeval_rename, complexAnalyticDef_42, witt_subspace_eq_lem_336], fun i => by
      rw [show pderiv (inr i) (rename (e i) (Q i)) = _ from pderiv_rename (matrix_linear_eq_lem_2184 i) none _, aeval_rename, complexAnalyticDef_42]
      exact core_arithmetic_exists_lem_182 i, fun i j h => IsTensorLiouvilleLtPred _ _ (by rintro (_ | o) <;> simp [e, h.symm]), fun i q => IsTensorLiouvilleLtPred _ _ (by rintro (_ | o) <;> simp [e])⟩
  let v : α ⊕ β → (α ⊕ β) ⊕ ι → F := fun s => Sum.elim (fun t => if s = t then 1 else 0) fun i =>
    -aeval x (pderiv (inl s) (ρ i)) / aeval x (pderiv (inr i) (ρ i))
  let v' : α ⊕ β → κ → F := fun s k => (aeval x (p k).2)⁻¹ * ∑ l, v s l * (aeval x (pderiv l (p k).1) - aeval x (pderiv l (p k).2) * matrix_linear_eq_lem_11738 x (p k))
  have en : ∀ s k, (∀ j, v s (inr j) = 0 ∨ MatrixLinearNs718 (inr j) (p k)) → v' s k / matrix_linear_eq_lem_11738 x (p k) = IsSumLtPred x (inl s) (p k) := fun s k h => by
    have := (z k).1; have := (z k).2
    simp only [v']
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := .univ (α := ι)) fun j _ => (h j).elim (fun e => by rw [e, zero_mul]) fun e => by simp [e.1, e.2]]
    simp only [v, elim_inl, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, matrix_linear_eq_lem_11738, IsSumLtPred]
    field_simp; ring
  have e1 := fun γ s t => en s (I γ (inl t)) fun j => .inr (st γ t _ inl_ne_inr)
  have matrix_eq_zero_lem_168 : ∀ γ, matrixDetDef_4 (fun k => matrix_linear_eq_lem_11738 x (p k)) v' (I γ) = (lam x (p ∘ I γ)).det := fun γ => by
    have := fun q t => (st γ t (inl (inr q)) (by simp)).IsSumLtPred x
    rw [det_eq_lem_342 (lam x (p ∘ I γ)) (.of fun s t => IsSumLtPred x (inl (inl s)) (p (I γ (inl t)))) (.of fun s t => IsSumLtPred x (inl (inr s)) (p (I γ (inr t)))) this
      (fun _ _ => rfl) fun _ _ => rfl]
    exact det_eq_lem_342 _ _ _ (fun q t => (e1 γ (inr q) t).trans (this q t)) (fun s t => e1 γ (inl s) t) fun q q' =>
      en (inr q) (I γ (inr q')) fun j => .inl (by simp [v, matrix_linear_le_lem_1950])
  rw [← _root_.funext matrix_eq_zero_lem_168]
  exact (matrixMatrixDef_250 G _ ι κ ρ _ _ c (fun i => mvpoly_poly_eq_lem_672 (abelianHeightsDef_526 i) (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)) b F x v _ v' ⟨r1, by
      rw [show (Matrix.of fun i j => aeval x (pderiv (inr j) (ρ i))) = .diagonal fun i => aeval x (pderiv (inr i) (ρ i)) from
        Matrix.ext fun i j => by by_cases h : i = j <;> simp [h, matrix_linear_le_lem_238 i j, Ne.symm], Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => r2 i, fun _ _ => rfl, fun s i => by
      rw [Fintype.sum_sum_type, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ h => by rw [matrix_linear_le_lem_238 i j h, map_zero, mul_zero]]
      simp [v, div_mul_cancel₀ _ (r2 i)]⟩ (fun k => ⟨(z k).2, (mul_comm _ _).trans (inv_mul_cancel_right₀ (z k).2 _)⟩)
    fun s k => mul_inv_cancel_left₀ (z k).2 _).resolve_left ne (fun w => I (a w)) (fun w => I (a' w)) (fun _ => matrix_eq_zero_lem_168 _ ▸ nz _) fun _ => matrix_eq_zero_lem_168 _ ▸ nz _

theorem artin_galois_le_lem_2990 (g : ℕ) : ∃ E : ℕ → ℕ, E (T 12 g) ≤ T 30 g ∧ PointBounds.MatrixLinearQuotientsNs E := by
  refine ⟨_, ?_, coreArithmeticDef_68⟩
  refine tensorLiouvilleDef_134 14 12 ?_
  generalize T 12 g = R
  have a : Le 6 R (((R + 1) ^ 3 + 1) ^ 5) := ((((Le.coreArithmeticDef_56 (j := 0) le_rfl).add Le.abelian_heights_le_lem_14).pow Le.abelian_heights_le_lem_14).add Le.abelian_heights_le_lem_14).pow Le.abelian_heights_le_lem_14
  have b : Le 6 R (10 ^ 15) := Le.pow (j := 4) Le.abelian_heights_le_lem_14 Le.abelian_heights_le_lem_14
  have c := b.mul a
  generalize 10 ^ 15 * ((R + 1) ^ 3 + 1) ^ 5 = Z at c ⊢
  exact (Le.pow Le.abelian_heights_le_lem_14 (Le.pow Le.abelian_heights_le_lem_14 (Le.pow Le.abelian_heights_le_lem_14 c))).add Le.abelian_heights_le_lem_14
attribute [local irreducible] T in
set_option maxHeartbeats 800000 in
theorem pow (convex_measure_eq_lem_564 : MvpolyPolyDerivStruct24) (cd : MvpolyPolyNcardStruct2) (submoduleDef_184 : ArtinGaloisStruct154) (ms : IsArtinGaloisNeZeroPred30) : ArtinGaloisStruct596 := by
  intro F ι _ _ _ n ν k g r c S y M κ H convex_measure_eq_lem_6468 polynomial_rings_eq_lem_3886 matrix_linear_eq_lem_8260 H0 h_step_hyp_17300 ne hH D U hD hU g₀ a f h h' matrixLinearDef_936 q0 ta matrix_linear_eq_zero_of_norm_lem_2 loc
  classical
  obtain ⟨-, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := submoduleDef_184 M.L F _ (Sum.elim M.ξ M.η) M.z
  let e : (S ⊕ Fin n × Fin ν) ⊕ ι → ι ⊕ Fin n × Fin ν := Sum.elim (Sum.map (↑) id) inl
  have cs : card ((S ⊕ Fin n × Fin ν) ⊕ ι) ≤ g := by have := M.lin_indep_exists_lem.2.1; simp only [Fintype.card_sum] at this ⊢; omega
  have cS : card (S ⊕ Fin n × Fin ν) ≤ g := le_trans (by rw [Fintype.card_sum (β := ι)]; omega) cs
  have g2 : g + 2 + g ≤ T 1 g := le_trans (by nlinarith) (card_abs_le_lem_130 g)
  have matrix_linear_eq_lem_266 : g + 2 + (g + 2) ≤ T 7 g := tensorLiouvilleDef_134 1 1 ((Le.coreArithmeticDef_56 (by omega)).add (Le.coreArithmeticDef_56 (by omega)))
  have mem : ∀ {x}, QuotOfSize (T 7 g) (Sum.elim M.ξ M.η) x → x ∈ M.z.A := fun h => M.polynomial_rings_mem_lem_620 _ (witt_subspace_eq_lem_1194 h (core_arithmetic_le_lem_3260 (by omega) le_rfl))
  have abelianHeightsDef_260 : ∀ l, QuotOfSize 1 (Sum.elim M.ξ M.η) (Sum.elim M.ξ M.η l) := fun l => by simpa using witt_subspace_eq_lem_1884 (mvpoly_poly_eq_lem_126 l) id
  have matrix_linear_eq_lem_2540 : ∀ l, IsMultiplicativeSpectrumPoint M.z (Sum.elim M.ξ M.η l) (Sum.elim c y l) := fun l => by
    have := coreArithmeticDef_62 (mem (witt_subspace_eq_lem_1194 (abelianHeightsDef_260 l) (by omega)))
    rcases l with i | q
    exacts [this.imp fun _ h => ⟨h.1, h.2.trans (M.val.1 i)⟩, this.imp fun _ h => ⟨h.1, h.2.trans (M.val.2 q)⟩]
  obtain ⟨X, hX⟩ : ∃ X, X = Sum.elim M.ξ M.η ∘ e := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim c y ∘ e := ⟨_, rfl⟩
  have core_arithmetic_eq_lem_17984 := IsMultiplicativeSpectrumPoint.ev (ξ := X) (t := x) (z := M.z) fun l => by rw [hX, hx]; exact matrix_linear_eq_lem_2540 (e l)
  have PolynomialRingsNs1846 : ∀ t, X (inl (inl t)) = M.ξ t := fun _ => congrFun hX _
  have mvpoly_poly_tot_deg_eq_lem_10 : ∀ {G P}, Bounded2 G P → QuotOfSize G (Sum.elim M.ξ M.η) (aeval X P) := fun b => by rw [hX]; exact witt_subspace_eq_lem_1884 b e
  obtain ⟨_, matrix_linear_prop_of_prime_lem_26⟩ := witt_subspace_le_of_ncard_lem_2 (S := {p : BinaryPolynomial ((S ⊕ Fin n × Fin ν) ⊕ ι) | (Bounded2 (g + 2) p.1 ∧ Bounded2 (g + 2) p.2) ∧ aeval X p.1 ≠ 0 ∧ aeval X p.2 ≠ 0})
    ((Set.encard_le_encard fun p h => h.1).trans (absDef_100 cd))
  generalize hQ : {p : BinaryPolynomial ((S ⊕ Fin n × Fin ν) ⊕ ι) | (Bounded2 (g + 2) p.1 ∧ Bounded2 (g + 2) p.2) ∧ aeval X p.1 ≠ 0 ∧ aeval X p.2 ≠ 0} = Q at *
  have mQ := fun p : Q => hQ.ge p.2
  have core_arithmetic_iff_lem_206 := fun {P} (b : Bounded2 (g + 2) P) n => (core_arithmetic_eq_lem_17984 P).core_arithmetic_eq_lem_90 n (mem (abs_eq_lem_636 (witt_subspace_eq_lem_1194 (mvpoly_poly_tot_deg_eq_lem_10 b) (by omega))))
  let B := {I : S ⊕ Fin n × Fin ν → Q // (∀ t l, inl (inl t) ≠ l → MatrixLinearNs718 l (I (inl t)).1) ∧ (lam X ((↑) ∘ I)).det ≠ 0}
  have matrix_linear_exists_lem_1350 : ∀ I : B, QuotOfSize (T 7 g) (Sum.elim M.ξ M.η) (lam X ((↑) ∘ I.1)).det := fun I => witt_subspace_eq_lem_1194 (det_prop_of_matrix_lem_56 (g := 13 * (g + 1)) fun s t => by
      obtain ⟨⟨p, q⟩, -⟩ := mQ (I.1 t)
      rw [lam, Matrix.of_apply, IsSumLtPred, sub_eq_add_neg]
      exact witt_subspace_eq_lem_1194 (card_prod_mem_lem_50 (witt_subspace_eq_lem_1118 (mvpoly_poly_tot_deg_eq_lem_10 (deriv_eq_lem_76 p _)) (abs_eq_lem_636 (mvpoly_poly_tot_deg_eq_lem_10 p))) (witt_subspace_eq_lem_3452 (witt_subspace_eq_lem_1118 (mvpoly_poly_tot_deg_eq_lem_10 (deriv_eq_lem_76 q _)) (abs_eq_lem_636 (mvpoly_poly_tot_deg_eq_lem_10 q))))) (by omega))
    (tensorLiouvilleDef_134 5 0 ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 cS)).core_arithmetic_eq_lem_178.mul ((((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 cS)).mul (Le.mul Le.abelian_heights_le_lem_14 ((Le.coreArithmeticDef_56 (j := 0) (core_arithmetic_le_lem_3080 0 g)).add Le.abelian_heights_le_lem_14))).add Le.abelian_heights_le_lem_14))))
  have sj : ∀ I : B, IsMultiplicativeSpectrumPoint M.z (lam X ((↑) ∘ I.1)).det (lam x ((↑) ∘ I.1)).det := fun I => IsMultiplicativeSpectrumPoint.det fun s t =>
    ((core_arithmetic_eq_lem_17984 _).mul (core_arithmetic_iff_lem_206 (mQ _).1.1 (mQ _).2.1).2).core_arithmetic_prop_lem_12 ((core_arithmetic_eq_lem_17984 _).mul (core_arithmetic_iff_lem_206 (mQ _).1.2 (mQ _).2.2).2)
  have linear_recurrence_eq_lem_486 : T 8 (g + 2 + card ((S ⊕ Fin n × Fin ν) ⊕ ι)) ≤ T 10 g := coeff_abs_eq_zero_lem (le_trans (by omega) g2)
  obtain ⟨E, hE, matrixMatrixDef_250⟩ := artin_galois_le_lem_2990 g
  have fs := spec matrixMatrixDef_250 (G := T 12 g) x ((↑) : Q → _) (tensorLiouvilleDef_134 2 10 ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 10 cs)).add (((Le.coreArithmeticDef_56 linear_recurrence_eq_lem_486).mul (Le.coreArithmeticDef_56 linear_recurrence_eq_lem_486)).core_arithmetic_le_lem_78 matrix_linear_prop_of_prime_lem_26)))
    (fun i => (convex_measure_eq_lem_564 F S (fun t => c t) (c i) k (fun ⟨P, p0, p1, p2⟩ => ne ⟨rename inl P, (map_ne_zero_iff _ (rename_injective _ inl_injective)).2 p0,
      mvpoly_poly_eq_lem_672 (witt_subspace_le_lem_1258 p1 _) (core_arithmetic_le_lem_5026 30 convex_measure_eq_lem_6468), by rwa [aeval_rename]⟩) ((M.alg i).imp fun P p => ⟨p.1, p.2.1, IsMultiplicativeSpectrumPoint.mvpoly_poly_eq_lem_20 (z := M.z) (by
        rw [← p.2.2]; refine IsMultiplicativeSpectrumPoint.ev ?_ P; rintro (_ | t); exacts [matrix_linear_eq_lem_2540 (inl i), matrix_linear_eq_lem_2540 (inl t)])⟩)).imp fun _ h => ⟨mvpoly_poly_eq_lem_672 h.1 (tensorLiouvilleDef_134 3 0
          ((Le.pow Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 convex_measure_eq_lem_6468))).mul (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 convex_measure_eq_lem_6468)))), by rw [hx]; exact h.2⟩)
    (fun p => ⟨mvpoly_poly_eq_lem_672 (mQ p).1.1 (core_arithmetic_le_lem_1264 (le_trans (by omega) g2)), mvpoly_poly_eq_lem_672 (mQ p).1.2 (core_arithmetic_le_lem_1264 (le_trans (by omega) g2))⟩)
    (fun p => ⟨(core_arithmetic_iff_lem_206 (mQ p).1.1 (mQ p).2.1).1, (core_arithmetic_iff_lem_206 (mQ p).1.2 (mQ p).2.2).1⟩) (fun ⟨P, p0, p1, p2⟩ => ne ⟨P, p0, mvpoly_poly_eq_lem_672 p1 hE, by
      rw [← p2, hx]; exact congrArg (aeval · P) (_root_.funext (by rintro (_ | _) <;> rfl))⟩) (B := B) (↑) (fun I => I.2.1) fun I => ((sj I).core_arithmetic_eq_lem_90 I.2.2 (mem (abs_eq_lem_636 (matrix_linear_exists_lem_1350 I)))).1
  choose h₁ f1 f2 using matrix_linear_eq_zero_of_norm_lem_2
  obtain ⟨ι₁, _, a', a1, a2, a3, polynomial_rings_le_lem_1128⟩ := matrix_linear_le_lem_2088 _ _ _ n ta
  obtain ⟨ι₂, _, b', mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := t2 _ _ _ _ _ _ (matrix_linear_lt_lem_352 _ _ _ _ f2) (matrix_linear_le_lem_2088 _ _ _ (2 * r) (matrix_linear_lt_lem_352 S 1 (fun t O => valDef_34 O ![1, M.ξ t]) (fun t => logHeightFinrankDef_2 ![1, c t]) fun t => by
    have v : (fun i => M.z.val (![1, M.ξ t] i)) = ![1, c t] := _root_.funext (Fin.forall_fin_two.2 ⟨IsMultiplicativeSpectrumPoint.val ⟨1, rfl, map_one _⟩, M.val.1 t⟩)
    exact ⟨_, inferInstance, ![1, M.ξ t], Fin.forall_fin_two.2 ⟨⟨witt_subspace_eq_lem_336, one_mem _⟩, abelianHeightsDef_260 (inl t), mem (witt_subspace_eq_lem_1194 (abelianHeightsDef_260 (inl t)) (by omega))⟩,
      v.trans_ne fun z => one_ne_zero (congrFun z 0), fun _ => rfl, congrArg logHeightFinrankDef_2 v⟩))
  have h_step_hyp_19102 : card S ≤ card ι := (Fintype.card_coe S).trans_le S.card_le_univ
  have val_fld_6070 : card (Fin n) * g + 2 * r * (card S * 1) ≤ T 7 g := tensorLiouvilleDef_134 3 0 (((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 ((Fintype.card_fin n).trans_le matrix_linear_eq_lem_8260))).mul (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 g))).add
    ((Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 (j := 0) (core_arithmetic_le_lem_5026 0 polynomial_rings_eq_lem_3886))).mul (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 (by rw [Fintype.card_sum] at cS; omega)))))
  have h_ne_zero_hyp_1104 : n * g ≤ T 7 g := le_trans (by rw [Fintype.card_fin]; omega) val_fld_6070
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have m := ms M.L F _ _ ι₁ ι₂ B _ (T 7 g) r _ _ M.z a' b' (g₀ ^ n) (fun I => (lam X ((↑) ∘ I.1)).det) (fun I s => matrix_linear_eq_lem_11738 X (I.1 s))
    (finrank ℚ F * (H + artinGaloisDef_10 (E (T 12 g)) F))
    ⟨M.lin_indep_exists_lem.1, core_arithmetic_le_lem_5026 7 (M.lin_indep_exists_lem.2.1.trans convex_measure_eq_lem_6468), fun l => (M.lin_indep_exists_lem.2.2 l).imp fun _ h => ⟨h.1, mvpoly_poly_eq_lem_672 h.2.1 (core_arithmetic_le_lem_5026 7 convex_measure_eq_lem_6468), h.2.2⟩⟩ (core_arithmetic_le_lem_5026 7 polynomial_rings_eq_lem_3886)
    (fun _ h => M.polynomial_rings_mem_lem_620 _ (witt_subspace_eq_lem_1194 h (coeff_abs_eq_zero_lem le_rfl))) (fun z => a2 (_root_.funext fun i => (congrArg M.z.val (congrFun z i)).trans (coreArithmeticDef_62 M.z.A.zero_mem).mvpoly_poly_eq_lem_20)) (pow_ne_zero _ matrixLinearDef_936) (by
      rintro _ (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      exacts [witt_subspace_eq_lem_1194 (card_sum_mem_lem_40 q0 n) h_ne_zero_hyp_1104, witt_subspace_eq_lem_1194 (a1 i).1 h_ne_zero_hyp_1104, witt_subspace_eq_lem_1194 (mvpoly_poly_eq_lem_1986 i).1 val_fld_6070])
    (fun I => ⟨I.2.2, matrix_linear_exists_lem_1350 I, fun s => ⟨mul_ne_zero (mQ _).2.1 (inv_ne_zero (mQ _).2.2), witt_subspace_eq_lem_1194 (witt_subspace_eq_lem_1118 (mvpoly_poly_tot_deg_eq_lem_10 (mQ _).1.1) (abs_eq_lem_636 (mvpoly_poly_tot_deg_eq_lem_10 (mQ _).1.2))) matrix_linear_eq_lem_266⟩⟩)
    (fun O o => ?_) fun α β => ?_
  · have convexMeasureDef_642 : 0 ≤ discrLogAbsDef_2 F := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    have l1 : ((r * (E (T 12 g) * (E (T 12 g)).factorial * 3) + T 50 (T 7 g) : ℕ) : ℝ) ≤ (T 70 g : ℕ) := Nat.cast_le.2 (tensorLiouvilleDef_134 6 58
      (((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 58 polynomial_rings_eq_lem_3886)).mul ((((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_1264 hE)).mul (Le.coreArithmeticDef_56 (j := 0) (core_arithmetic_le_lem_1264 hE)).core_arithmetic_eq_lem_178).mul Le.abelian_heights_le_lem_14))).add (Le.coreArithmeticDef_56 (coeff_abs_eq_zero_lem le_rfl))))
    have sqrtNormIntegralDef := mul_le_mul_of_nonneg_left (monoAbsDef (F := F) (E (T 12 g))) (Nat.cast_nonneg r)
    have core_arithmetic_le_lem_1308 := Finset.sum_le_card_nsmul .univ _ _ fun i _ => f1 i
    have core_arithmetic_le_lem_2090 := (Finset.sum_le_card_nsmul .univ (fun t : S => logHeightFinrankDef_2 ![1, c t]) _ fun t _ => hH (inl t)).trans
      (nsmul_le_nsmul_left H0 (h_step_hyp_19102.trans (Nat.le_self_pow two_ne_zero _)))
    have core_arithmetic_le_lem_6338 := mul_le_mul_of_nonneg_left core_arithmetic_le_lem_2090 (Nat.cast_nonneg r)
    have core_arithmetic_le_lem_4034 := mul_le_mul_of_nonneg_right l1 (add_nonneg (zero_le_one.trans d1) convexMeasureDef_642)
    have core_arithmetic_le_lem_1406 := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (T 50 (T 7 g))) (le_add_of_le_of_nonneg d1 convexMeasureDef_642)
    rw [(div_eq_iff (by linarith)).1 polynomial_rings_le_lem_1128, (div_eq_iff (by linarith)).1 polynomial_rings_exists_lem_690, mul_left_comm, mul_comm, mul_comm _ (finrank ℚ F : ℝ), ← mul_add,
      ← mul_add] at m
    replace m := le_of_mul_le_mul_left m (by linarith)
    simp only [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_mul r, Nat.cast_mul 2, Nat.cast_ofNat] at core_arithmetic_le_lem_1308 core_arithmetic_le_lem_6338 core_arithmetic_le_lem_4034 m
    linarith
  · choose u u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 using loc O o
    choose p q p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512 using fun i b => (hU i (u i) (u1 i)).2 b
    choose w c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 using fun t : S => ArtinGaloisStruct12 O X (inl (inl t)) ((PolynomialRingsNs1846 t).trans_ne (M.lin_indep_exists_lem.1.ne_zero (inl t))) fun z =>
      M.lin_indep_exists_lem.1.transcendental (inl t) (show IsAlgebraic ℚ (M.ξ t) by rw [← PolynomialRingsNs1846, eq_neg_of_add_eq_zero_right z]; exact isAlgebraic_one.neg)
    let ε : Fin n → ι ⊕ Fin ν → (S ⊕ Fin n × Fin ν) ⊕ ι := fun i => Sum.elim inr fun b => inl (inr (i, b))
    have h_eq_hyp_9224 : ∀ i P, aeval X (rename (ε i) P : MvPolynomial _ ℤ) = aeval (Sum.elim M.ξ fun b => M.η (i, b)) P := fun i P => by
      rw [aeval_rename, hX]; exact congrArg (aeval · P) (_root_.funext (by rintro (_ | _) <;> rfl))
    have core_arithmetic_iff_lem_736 := fun i b => (matrix_linear_le_lem_512 i b).symm.trans_ne (mul_ne_zero (core_arithmetic_ne_zero_lem_70 i b) (O.valuation.ne_zero_iff.1 ((core_arithmetic_eq_lem_20322 i b).trans_ne one_ne_zero)))
    have matrix_linear_eq_lem_10522 := fun i b => (mul_inv_eq_iff_eq_mul₀ (core_arithmetic_ne_zero_lem_70 i b)).2 ((matrix_linear_le_lem_512 i b).symm.trans (mul_comm _ _))
    let I : S ⊕ Fin n × Fin ν → Q := Sum.elim (fun t => ⟨w t, hQ.le ⟨⟨mvpoly_poly_eq_lem_672 (c1 t).1 le_add_self, mvpoly_poly_eq_lem_672 (c1 t).2 le_add_self⟩, c2 t⟩⟩) fun s =>
      ⟨(rename (ε s.1) (p s.1 s.2), rename (ε s.1) (q s.1 s.2)), hQ.le ⟨⟨mvpoly_poly_eq_lem_672 (witt_subspace_le_lem_1258 (p1 _ _) _) le_self_add, mvpoly_poly_eq_lem_672 (witt_subspace_le_lem_1258 (p2 _ _) _) le_self_add⟩,
        (h_eq_hyp_9224 _ _).trans_ne (core_arithmetic_iff_lem_736 _ _), (h_eq_hyp_9224 _ _).trans_ne (core_arithmetic_ne_zero_lem_70 _ _)⟩⟩
    have dt : (lam X ((↑) ∘ I)).det = (∏ t, IsSumLtPred X (inl (inl t)) (w t)) * ∏ i, (IsInfPlaceFinPlaceExistsPred4 (D i) (u i)).1 := by
      have e0 : ∀ i, (IsInfPlaceFinPlaceExistsPred4 (D i) (u i)).1 = (Matrix.of fun b b' => (D i b (u i b') / u i b').1).det := fun i =>
        (adjoin κ (Set.range fun b => M.η (i, b))).val.toRingHom.map_det (Matrix.of fun b b' => D i b (u i b') / u i b')
      rw [← Matrix.det_diagonal (n := S), Finset.prod_congr rfl fun i _ => e0 i,
        ← Matrix.det_blockDiagonal, ← Matrix.det_submatrix_equiv_self (Equiv.prodComm (Fin n) (Fin ν))]
      refine det_eq_lem_342 _ _ _ (fun q t => (matrix_linear_eq_lem_12938 t (inl (inr q)) (by simp)).IsSumLtPred X) (fun s t => ?_) fun ⟨i, b⟩ ⟨i', b'⟩ => ?_
      · obtain rfl | z := eq_or_ne s t
        · rw [Matrix.diagonal_apply_eq]; rfl
        rw [Matrix.diagonal_apply_ne _ z]
        exact (matrix_linear_eq_lem_12938 t (inl (inl s)) fun k => z (inl_injective (inl_injective k)).symm).IsSumLtPred X
      rw [Matrix.submatrix_apply, Equiv.prodComm_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.swap_prod_mk]
      change IsSumLtPred X (inl (inr (i, b))) (rename (ε i') (p i' b'), rename (ε i') (q i' b')) = _
      obtain rfl | z := eq_or_ne i i'
      · let W : ι ⊕ Fin ν → adjoin κ (Set.range fun b => M.η (i, b)) := Sum.elim (fun l => algebraMap κ _ ⟨_, h_step_hyp_17300 l⟩) fun b => ⟨_, subset_adjoin _ _ ⟨b, rfl⟩⟩
        have h_step_hyp_40694 : ∀ P : MvPolynomial _ ℤ, (aeval W P).1 = aeval (Sum.elim M.ξ fun b => M.η (i, b)) P := fun P =>
          (ArtinGaloisNs3144.witt_subspace_eq_of_mvpoly_poly_lem_66 (adjoin κ _).val.toRingHom W P).trans (congrArg (aeval · P) (_root_.funext (by rintro (_ | _) <;> rfl)))
        have := congrArg Subtype.val (primeDef_174 (D i b) (x := W) (l := inr b) (by
          rintro (l | l); exacts [(D i b).map_algebraMap _, (hD i b l).trans (by simp)]) (p := (p i b', q i b'))
          (fun z => core_arithmetic_iff_lem_736 i b' ((h_step_hyp_40694 _).symm.trans (congrArg Subtype.val z))) fun z => core_arithmetic_ne_zero_lem_70 i b' ((h_step_hyp_40694 _).symm.trans (congrArg Subtype.val z)))
        rw [show matrix_linear_eq_lem_11738 W _ = u i b' from Subtype.ext ((congrArg₂ (· * ·⁻¹) (h_step_hyp_40694 _) (h_step_hyp_40694 _)).trans (matrix_linear_eq_lem_10522 i b'))] at this
        rw [Matrix.blockDiagonal_apply_eq, Matrix.of_apply, this]
        have j : Function.Injective (ε i) := by
          rintro (_ | _) (_ | _) h
          exacts [congrArg inl (inr_injective h), absurd h inr_ne_inl, absurd h inl_ne_inr,
            congrArg inr (congrArg Prod.snd (inr_injective (inl_injective h)))]
        change IsSumLtPred X (ε i (inr b)) _ = _
        simp only [IsSumLtPred, pderiv_rename j, h_eq_hyp_9224, ← h_step_hyp_40694]; rfl
      have o : ∀ s, ε i' s ≠ inl (inr (i, b)) := by
        rintro (_ | _) k
        exacts [inr_ne_inl k, z (congrArg Prod.fst (inr_injective (inl_injective k))).symm]
      rw [Matrix.blockDiagonal_apply_ne _ _ _ z, IsSumLtPred, IsTensorLiouvilleLtPred (ε i') (p i' b') o, IsTensorLiouvilleLtPred (ε i') (q i' b') o, map_zero, zero_mul, zero_mul, sub_zero]
    refine ⟨⟨I, matrix_linear_eq_lem_12938, dt.trans_ne (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun t _ z => by simpa [z] using combinatoricsGraphDef_290 t)
      (Finset.prod_ne_zero_iff.2 fun i _ z => (hU i _ (u1 i)).1 (Subtype.ext z)))⟩, ?_, ?_⟩
    · rintro (t | s)
      · exact combinatoricsGraphDef_634 t
      change O.valuation (aeval X (rename (ε s.1) (p s.1 s.2)) * (aeval X (rename (ε s.1) (q s.1 s.2)))⁻¹) = 1
      rw [h_eq_hyp_9224, h_eq_hyp_9224, matrix_linear_eq_lem_10522, core_arithmetic_eq_lem_20322]
    have h1 := Finset.prod_le_prod' fun i (_ : i ∈ Finset.univ) => wittMvpolyPolyDef_84 i
    have h2 := one_le_pow_of_one_le' (Finset.one_le_prod' fun l (_ : l ∈ Finset.univ) => combinatoricsGraphDef_290 l) r
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_pow] at h1
    rw [Finset.prod_mul_distrib, Finset.prod_pow, mul_pow, ← pow_mul] at h2
    change _ ≤ O.valuation (lam X ((↑) ∘ I)).det ^ r * _
    rw [dt, a3, polynomial_rings_eq_lem_3516, map_pow, map_mul, map_prod, map_prod, ← mul_pow (O.valuation g₀), mul_pow (∏ t, _), mul_comm (_ ^ r) (_ ^ r), mul_mul_mul_comm]
    exact h1.trans (le_mul_of_one_le_right' (by simpa only [PolynomialRingsNs1846] using h2))
  rw [_root_.funext fun I => (sj I).val, show (fun (I : B) s => M.z.val (matrix_linear_eq_lem_11738 X (I.1 s))) = fun I s => matrix_linear_eq_lem_11738 x (I.1 s) from
    _root_.funext fun I => _root_.funext fun s => ((core_arithmetic_eq_lem_17984 _).mul (core_arithmetic_iff_lem_206 (mQ _).1.2 (mQ _).2.2).2).val, mul_add]
  refine (fs α β).trans (add_le_add ?_ le_rfl)
  have h1 := Finset.sum_le_card_nsmul .univ (fun l => logHeight₁ (x l)) (finrank ℚ F * H) fun l _ => by
    refine le_trans (le_of_eq ?_) ((logHeight_comp_le ![1, 0] _).trans ((div_le_iff₀' (by linarith)).1 (hH (e l))))
    rw [logHeight₁_eq_logHeight, hx]
    exact congrArg _ (_root_.funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  rw [one_div_mul_eq_div, div_le_iff₀' (by positivity), ← Nat.cast_succ, ← nsmul_eq_mul]
  exact h1.trans (nsmul_le_nsmul_left (by positivity) ((core_arithmetic_le_lem_5026 12 cs).trans (Nat.le_succ _)))

end
end PolynomialRingsNs1172.B.CoreArithmeticNs2084
