import Proofs.PolynomialRings.MatrixLinearNs206CardSuppLe
import Proofs.AbelianHeights.KCoeffDvd14

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.MatrixLinearNs206
open MatrixLinearNs2372.CurveReduction MvPolynomial Height
open CoreArithmeticNs1418 (ContainsSpecialLinear absDef_436 Le)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 ht)
open OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796 (absSumDef_22 log_height_le_lem_46 artin_galois_le_lem_400 finrank_lt_lem_86)
variable {ι σ γ ν F : Type} [Fintype ι] [Fintype σ] [Field F] {X Y Z : ℕ} {z : ι → F} {I : σ → ι}
  {P : ι → MvPolynomial (Option σ) ℤ}

omit [Fintype ι] [Fintype σ] in
theorem CoreArithmeticNs812.mono (h : CoreArithmeticNs812 X Z z I P) (l : X ≤ Y) : CoreArithmeticNs812 Y Z z I P := ⟨h.ind, fun j => (h.sz j).mono l, h.root, h.sep, h.free⟩
omit [Fintype ι] in
theorem CoreArithmeticNs812.map {K : Type} [Field K] (h : CoreArithmeticNs812 X Z z I P) (φ : F →+* K) : CoreArithmeticNs812 X Z (φ ∘ z) I P :=
  ⟨fun f s e => h.ind f s ((map_eq_zero φ).1 ((matrix_linear_eq_of_mvpoly_poly_lem_400 (v := 0) φ f).1.trans e)), h.sz,
    fun j => (matrix_linear_eq_of_mvpoly_poly_lem_400 (v := 0) φ _).1.symm.trans ((map_eq_zero φ).2 (h.root j)),
    fun j e => h.sep j ((map_eq_zero φ).1 ((matrix_linear_eq_of_mvpoly_poly_lem_400 (v := 0) φ _).1.trans e)), h.free⟩
theorem mvpoly_poly_deriv_ne_zero_lem_24 (δ : Derivation ℤ F F) (f : MvPolynomial ι ℤ) : δ (aeval z f) = val_iff_lem_160 z (fun l => δ (z l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [mvpoly_poly_eq_zero_lem_136]; simp
  | add p q hp hq => rw [map_add, map_add, matrix_eq_lem_1552, hp, hq]
  | mul_X p i hp => rw [map_mul, Derivation.leibniz, witt_subspace_ne_zero_lem_262, hp, aeval_X, deriv_eq_lem_666]; rfl
theorem sum_eq_of_deriv_lem_2 (sep : ∀ j, aeval (z ∘ polynomial_rings_exists_lem_684 I j) (pderiv none (P j)) ≠ 0) {v : ι → F}
    (h : ∀ j, val_iff_lem_160 z v (rename (polynomial_rings_exists_lem_684 I j) (P j)) = 0) (j : ι) : v j = ∑ s, v (I s) * sumDef z I P s j := by
  simp only [sumDef, ← mul_div_assoc, ← Finset.sum_div, mul_neg, Finset.sum_neg_distrib]
  exact eq_div_of_mul_eq (sep j) (eq_neg_of_add_eq_zero_left ((deriv_sum_eq_of_mvpoly_poly_lem_40 v I j _).symm.trans (h j)))
omit [Fintype ι] [Fintype σ] in
theorem abelian_heights_eq_of_mvpoly_poly_lem_14 [DecidableEq σ] (h : ∀ s, P (I s) = MvPolynomial.X none - MvPolynomial.X (some s)) (s t : σ) :
    sumDef z I P s (I t) = if s = t then 1 else 0 := by
  by_cases e : s = t <;> simp [sumDef, h, e, Pi.single_apply, eq_comm]

theorem abelian_heights_exists_lem_14 : PolynomialRingsNs1888 := by
  intro ι σ F _ _ _ _ Y Z z I P h hY m IsConvexMeasureExistsPred82
  classical
  obtain ⟨K, _, _, ⟨φ⟩⟩ : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K), Nonempty (F →+* K) :=
    ⟨AlgebraicClosure F, _, inferInstance, ⟨algebraMap _ _⟩⟩
  have : CharZero K := charZero_of_injective_ringHom φ.injective
  obtain ⟨L, _, _, _, ζ, hT, a, b⟩ := MvpolyPolyCardStruct48 (h.map φ) hY m IsConvexMeasureExistsPred82
  have e : ∀ f : MvPolynomial ι ℤ, aeval (φ ∘ z) f = 0 ↔ aeval z f = 0 := fun f => by
    rw [← (matrix_linear_eq_of_mvpoly_poly_lem_400 (v := 0) φ f).1, map_eq_zero]
  simp only [e] at a b
  have sep : ∀ j, aeval (ζ ∘ polynomial_rings_exists_lem_684 I j) (pderiv none (P j)) ≠ 0 := fun j e => h.sep j (by
    rw [← aeval_rename] at e ⊢; exact a _ e)
  have key : ∀ v : ι → L, (∀ j, v j = ∑ s, v (I s) * sumDef ζ I P s j) → ∀ f, aeval ζ f = 0 → val_iff_lem_160 ζ v f = 0 := fun v core_arithmetic_eq_lem_15176 f e => by
    obtain ⟨δ, hδ⟩ := CombinatoricsGraphNs720.combinatorics_graph_eq_lem_444 _ L _ hT (v ∘ I)
    have : v = fun l => δ (ζ l) := funext fun j => by
      have := sum_eq_of_deriv_lem_2 sep (v := fun l => δ (ζ l)) (fun i => by
        rw [← mvpoly_poly_deriv_ne_zero_lem_24, b _ (artin_galois_prop_of_mvpoly_poly_lem_46 (h.sz i) _) (by rw [aeval_rename, h.root]), map_zero]) j
      simp only [Function.comp_apply] at hδ
      simp only [hδ] at this
      rw [core_arithmetic_eq_lem_15176 j, this]
    rw [this, ← mvpoly_poly_deriv_ne_zero_lem_24, e, map_zero]
  refine ⟨{f | aeval ζ f = 0}, a, b, fun 𝒟 h_step_hyp_27998 f e => (mvpoly_poly_deriv_eq_lem_196 _ _).trans
    (key _ (sum_eq_of_deriv_lem_2 sep fun j => (mvpoly_poly_deriv_eq_lem_196 _ _).symm.trans (h_step_hyp_27998 j)) f e), fun s f e => ?_⟩
  have ev : ∀ (K : Type) [Field K] (y : ι → K), (∀ j, aeval (y ∘ polynomial_rings_exists_lem_684 I j) (pderiv none (P j)) ≠ 0) →
      aeval y (val_iff_lem_160 MvPolynomial.X (fun l => -rename (polynomial_rings_exists_lem_684 I l) (pderiv (some s) (P l)) *
        ∏ i ∈ Finset.univ.erase l, rename (polynomial_rings_exists_lem_684 I i) (pderiv none (P i))) f) =
      (∏ j, aeval (y ∘ polynomial_rings_exists_lem_684 I j) (pderiv none (P j))) * val_iff_lem_160 y (sumDef y I P s) f := fun K _ y hy => by
    rw [mvpoly_poly_deriv_eq_lem_196, val_iff_lem_160, val_iff_lem_160, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := hy l
    simp only [map_mul, map_neg, map_prod, aeval_rename, sumDef, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    field_simp
  exact ⟨_, (ev L ζ sep).trans (mul_eq_zero_of_right _ (key _ (fun j => by simp [abelian_heights_eq_of_mvpoly_poly_lem_14 h.free]) f e)), ev⟩

variable [CharZero F]

theorem CoreArithmeticNs812.abelian_heights_mem_of_card_lem_2 (h : CoreArithmeticNs812 Y Z z I P) (hY : ContainsSpecialLinear Y) (m : Fintype.card ι ≤ Y) (IsConvexMeasureExistsPred82 : absDef_436 20 Y ≤ Z) (s : σ) :
    sumDef z I P s ∈ submoduleDef_32 Y z := fun f sf e => by
  obtain ⟨q, a, b, -, c⟩ := abelian_heights_exists_lem_14 _ _ _ _ _ _ _ _ h hY m IsConvexMeasureExistsPred82
  obtain ⟨f', h1, h2⟩ := c s f (b f sf e)
  exact (mul_eq_zero.1 ((h2 F z h.sep).symm.trans (a f' h1))).resolve_left (Finset.prod_ne_zero_iff.2 fun j _ => h.sep j)

theorem AbelianHeightsNs16.artin_galois_iff_of_mvpoly_poly_lem_72 [Fintype γ] (h : AbelianHeightsNs16 X Y z) (c : γ → ι) : ∃ (ρ n : ℕ) (J : Fin ρ → ι) (I : Fin n → γ) (P : _) (Q : _),
    CoreArithmeticNs812 (absDef_436 4 X) (absDef_436 40 Y) z (Sum.elim J (c ∘ I)) P ∧ CoreArithmeticNs812 (absDef_436 4 X) (absDef_436 40 Y) (z ∘ c) I Q ∧
      ∀ a, ∃ v ∈ submoduleDef_32 Y z, v ∘ Sum.elim J (c ∘ I) = a := by
  have l : X ≤ Y := (CoreArithmeticNs1418.core_arithmetic_le_lem_5336 4 X).trans h.le
  obtain ⟨ρ, n, J, I, P, Q, a, b⟩ := MatrixLinearNs206.artin_galois_iff_of_mvpoly_poly_lem_72 h.artin_galois_exists_of_submodule_lem (le_trans (by norm_num) h.matrix_linear_mem_of_mvpoly_poly_lem_134) (l.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_5336 40 Y)) c
  have e : X + X * X ≤ absDef_436 4 X := (show Le 4 X (X + X * X) by with_reducible_and_instances repeat' first | exact .coreArithmeticDef_56 le_rfl | exact .coreArithmeticDef_56 ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .lit (by omega)) h.matrix_linear_mem_of_mvpoly_poly_lem_134
  refine ⟨ρ, n, J, I, P, Q, a.mono e, b.mono e, fun w => ⟨∑ s, w s • sumDef z _ P s, Submodule.sum_mem _ fun s _ =>
    Submodule.smul_mem _ _ ((a.mono (e.trans h.le)).abelian_heights_mem_of_card_lem_2 (h.matrix_linear_mem_of_mvpoly_poly_lem_134.mono l) (h.card.trans l)
      (CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (by norm_num) Y) s), funext fun t => ?_⟩⟩
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, abelian_heights_eq_of_mvpoly_poly_lem_14 a.free]
  simp

theorem AbelianHeightsNs16.lift [Fintype γ] (h : AbelianHeightsNs16 X Y z) (e : γ → ι) {w : γ → F} (hw : w ∈ submoduleDef_32 (absDef_436 4 X) (z ∘ e)) :
    ∃ v ∈ submoduleDef_32 Y z, v ∘ e = w := by
  obtain ⟨ρ, n, J, I, P, Q, -, b, c⟩ := h.artin_galois_iff_of_mvpoly_poly_lem_72 e
  obtain ⟨v, h1, h2⟩ := c (Sum.elim 0 (w ∘ I))
  exact ⟨v, h1, sub_eq_zero.1 (b.matrix_linear_eq_of_mvpoly_poly_lem_8 (sub_mem (matrix_linear_le_lem_1280 (matrix_linear_le_lem_2098 h.le h1) e) hw)
    (funext fun s => sub_eq_zero.2 (congrFun h2 (.inr s))))⟩

theorem AbelianHeightsNs16.abelian_heights_exists_lem_168 {Φ : Type} [Fintype γ] [Fintype ν] [Fintype Φ] {κ : γ → F} {x w : ν → F} {y : Φ → F}
    (h : AbelianHeightsNs16 X Y (Sum.elim κ (Sum.elim x y))) (hw : w ∈ artinGaloisDef_1596 (absDef_436 4 X) κ x) : ∃ φ, Sum.elim w φ ∈ artinGaloisDef_1596 Y κ (Sum.elim x y) := by
  obtain ⟨v, h1, h2⟩ := h.lift (Sum.map id .inl) (w := Sum.elim 0 w) (by rw [Sum.elim_comp_map]; exact hw)
  refine ⟨v ∘ .inr ∘ .inr, matrix_linear_iff_lem_1184.2 ?_⟩
  convert h1 using 1
  exact funext (Sum.rec (fun i => (congrFun h2 (.inl i)).symm) (Sum.rec (fun i => (congrFun h2 (.inr i)).symm) fun _ => rfl))

section
variable {k : AlgClosureLoc10} [NumberField k]
theorem finrank_le_lem_6 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
theorem matrix_linear_exists_lem_1318 (x : ι → k) : 0 ≤ ht x := (finrank_lt_lem_86 x).symm ▸ Finset.sum_nonneg fun i _ => log_height_le_lem_46 _
theorem abelian_heights_le_of_inj_lem (x : ι → k) {e : σ → ι} (h : Function.Injective e) : ht (x ∘ e) ≤ ht x := by
  rw [finrank_lt_lem_86, finrank_lt_lem_86]
  exact (Finset.sum_map Finset.univ ⟨e, h⟩ fun i => absSumDef_22 (x i)).ge.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => log_height_le_lem_46 _)
theorem card_sum_le_lem_150 (x : ι → k) (y : σ → k) : ht (Sum.elim x y) = ht x + ht y := by
  simp only [finrank_lt_lem_86, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
theorem log_card_abs_le_lem_2 {α : Type} (s : Finset α) (x : α → k) : absSumDef_22 (∑ a ∈ s, x a) ≤ s.card + ∑ a ∈ s, absSumDef_22 (x a) := by
  have := logHeight₁_sum_le s x
  rw [NumberField.totalWeight_eq_finrank] at this
  simp only [absSumDef_22, ← Finset.sum_div]
  rw [div_le_iff₀ finrank_le_lem_6, add_mul, div_mul_cancel₀ _ finrank_le_lem_6.ne', mul_comm]
  exact this.trans (add_le_add_left (mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _)) finrank_le_lem_6.le) _)
theorem matrix_linear_eq_lem_4358 (x y : k) : absSumDef_22 (x * y) ≤ absSumDef_22 x + absSumDef_22 y :=
  (div_le_div_of_nonneg_right (logHeight₁_mul_le x y) finrank_le_lem_6.le).trans_eq (add_div _ _ _)
theorem artin_galois_le_of_abs_lem (n : ℤ) : absSumDef_22 (n : k) ≤ |(n : ℝ)| := by
  have : ∀ n : ℕ, absSumDef_22 (n : k) ≤ n := fun n => by simpa [absSumDef_22] using log_card_abs_le_lem_2 (Finset.range n) fun _ => (1 : k)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simpa [absSumDef_22, logHeight₁_neg] using this n
theorem card_le_of_mvpoly_poly_lem_32 (t : σ → k) {f : MvPolynomial σ ℤ} (h : CoreArithmeticNs3798 X f) :
    absSumDef_22 (aeval t f) ≤ ((X + 1) ^ Fintype.card σ * (2 ^ X + 1 + X) : ℕ) * (ht t + 1) := by
  obtain ⟨h1, h2⟩ := ArtinGaloisNs678.submoduleAbsDef_2 _ _ _ _ h
  have t0 := matrix_linear_exists_lem_1318 t
  rw [f.as_sum, map_sum]
  refine (log_card_abs_le_lem_2 _ _).trans ((add_le_add_right (Finset.sum_le_card_nsmul _ _ (2 ^ X + X * ht t) fun μ hμ => ?_) _).trans ?_)
  · rw [mvpoly_poly_prod_eq_lem_10, eq_intCast]
    refine (matrix_linear_eq_lem_4358 _ _).trans (add_le_add ((artin_galois_le_of_abs_lem _).trans (h2 μ)) ((OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796.poly_log_height_abs_ne_zero_lem _).trans ?_))
    rw [finrank_lt_lem_86, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [absSumDef_22, logHeight₁_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((monomial_le_degreeOf i hμ).trans
      (degreeOf_le_totalDegree f i)).trans h1)) (log_height_le_lem_46 _)
  · rw [nsmul_eq_mul, ← mul_one_add, Nat.cast_mul, mul_assoc]
    refine mul_le_mul (Nat.cast_le.2 (card_supp_le_of_tot_deg_lem_6 h1)) ?_ (by positivity) (Nat.cast_nonneg _)
    have : (0 : ℝ) ≤ 2 ^ X * ht t + X := by positivity
    push_cast; nlinarith

theorem CoreArithmeticNs812.ht {z : ι → k} (h : CoreArithmeticNs812 X Z z I P) (hX : ContainsSpecialLinear X) (m : Fintype.card ι ≤ X) (m' : Fintype.card σ ≤ X) :
    ht z ≤ absDef_436 12 X * (OptimalSubvarieties.MatrixLinearNs1842.ht (z ∘ I) + 1) := by
  have t0 := matrix_linear_exists_lem_1318 (z ∘ I)
  obtain ⟨K, hK⟩ : ∃ K, K = (X + 1) ^ Fintype.card σ * (2 ^ X + 1 + X) := ⟨_, rfl⟩
  have b : Fintype.card ι * (X + X * (2 * K)) ≤ absDef_436 12 X := (show Le 12 X _ by rw [hK]; with_reducible_and_instances repeat' first | exact .coreArithmeticDef_56 le_rfl | exact .coreArithmeticDef_56 ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .core_arithmetic_eq_lem_126 (by omega)) hX
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by linarith))
  rw [finrank_lt_lem_86, Nat.cast_mul, mul_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_
  have c : ∀ i, absSumDef_22 (((U (P j)).map (mvpolyPolyDef_146 (z ∘ I))).coeff i) ≤ K * (OptimalSubvarieties.MatrixLinearNs1842.ht (z ∘ I) + 1) := fun i => by
    rw [Polynomial.coeff_map, hK]; exact card_le_of_mvpoly_poly_lem_32 _ (mvpoly_poly_coeff_le_lem_142 (h.sz j) i)
  have r := (Polynomial.eval_map _ _).trans ((mvpoly_poly_deriv_lt_lem_26 (z ∘ polynomial_rings_exists_lem_684 I j) _).symm.trans (h.root j))
  have s := h.sep j
  rw [mvpoly_poly_deriv_lt_lem_26, mvpoly_poly_deriv_lt_lem_10, ← Polynomial.eval_map, ← Polynomial.derivative_map] at s
  have d := (Polynomial.natDegree_map_le (f := mvpolyPolyDef_146 (z ∘ I))).trans (deriv_deg_exists_of_mvpoly_poly_lem (h.sz j))
  change ((U (P j)).map (mvpolyPolyDef_146 (z ∘ I))).eval (z j) = 0 at r
  change (Polynomial.derivative ((U (P j)).map (mvpolyPolyDef_146 (z ∘ I)))).eval (z j) ≠ 0 at s
  generalize (U (P j)).map (mvpolyPolyDef_146 (z ∘ I)) = q at c r s d
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (n := q.natDegree) fun e => s (by
    rw [Polynomial.derivative_of_natDegree_zero e, Polynomial.eval_zero])
  rw [Nat.succ_eq_add_one] at hn
  have convexMeasureDef_642 : q.coeff (n + 1) ≠ 0 := hn ▸ Polynomial.leadingCoeff_ne_zero.2 (by rintro rfl; simp at hn)
  rw [Polynomial.eval_eq_sum_range, hn, Finset.sum_range_succ] at r
  have := div_le_div_of_nonneg_right (OptimalSubvarieties.MatrixLinearNs1842.K.log_height_finrank_le_of_sum_lem_4 (x := z j) (n := n) (c := fun i => (q.coeff (n + 1))⁻¹ * q.coeff i) (by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_left r, mul_neg, inv_mul_cancel_left₀ convexMeasureDef_642, neg_add_cancel])) (finrank_le_lem_6 (k := k)).le
  rw [add_div, mul_div_cancel_right₀ _ finrank_le_lem_6.ne', Finset.sum_div] at this
  have e := Finset.sum_le_card_nsmul (Finset.range (n + 1)) _ _ fun i _ => (matrix_linear_eq_lem_4358 (q.coeff (n + 1))⁻¹ (q.coeff i)).trans
    (add_le_add ((congrArg (· / _) (logHeight₁_inv _)).trans_le (c (n + 1))) (c i))
  rw [Finset.card_range, nsmul_eq_mul] at e
  have n1 : ((n + 1 : ℕ) : ℝ) ≤ X := Nat.cast_le.2 (hn ▸ d)
  have a1 := mul_le_mul_of_nonneg_right n1 (show 0 ≤ K * (OptimalSubvarieties.MatrixLinearNs1842.ht (z ∘ I) + 1) by positivity)
  have a2 := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) n) (Real.log_two_lt_d9.le.trans (by norm_num : _ ≤ (1 : ℝ)))
  have a3 : 0 ≤ X * OptimalSubvarieties.MatrixLinearNs1842.ht (z ∘ I) := by positivity
  refine (this.trans (add_le_add_right e _)).trans ?_
  push_cast at n1 a1 ⊢
  linarith

theorem AbelianHeightsNs16.ht [Fintype γ] {z : ι → k} (h : AbelianHeightsNs16 X Y z) (c : γ → ι) (h0 : ∀ v ∈ submoduleDef_32 Y z, v ∘ c = 0 → v = 0) :
    ht z ≤ absDef_436 16 X * (OptimalSubvarieties.MatrixLinearNs1842.ht (z ∘ c) + 1) := by
  obtain ⟨ρ, n, J, I, P, Q, a, b, e⟩ := h.artin_galois_iff_of_mvpoly_poly_lem_72 c
  have one : 1 ≤ absDef_436 40 Y := le_trans (by norm_num) (((h.matrix_linear_mem_of_mvpoly_poly_lem_134.absDef_436 4).mono h.le).absDef_436 40)
  have m := h.card.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_5336 4 X)
  have := a.ht (h.matrix_linear_mem_of_mvpoly_poly_lem_134.absDef_436 4) m ((Fintype.card_le_of_injective _ (inj_eq_lem_24 a.ind one)).trans m)
  obtain ⟨v, h1, h2⟩ := e (Sum.elim 1 0)
  rw [h0 v h1 (b.matrix_linear_eq_of_mvpoly_poly_lem_8 (matrix_linear_le_lem_1280 (matrix_linear_le_lem_2098 h.le h1) c) (funext fun s => congrFun h2 (.inr s)))] at h2
  have em : IsEmpty (Fin ρ) := ⟨fun i => zero_ne_one (congrFun h2 (.inl i))⟩
  rw [CoreArithmeticNs1418.abs_le_lem_1250, Sum.comp_elim, card_sum_le_lem_150, finrank_lt_lem_86 (z ∘ J), Finset.sum_of_isEmpty, zero_add] at this
  exact this.trans (mul_le_mul_of_nonneg_left (add_le_add_left (abelian_heights_le_of_inj_lem (z ∘ c) (inj_eq_lem_24 b.ind one)) 1) (Nat.cast_nonneg _))
end

end ArtinGaloisNs298.MatrixLinearNs206
