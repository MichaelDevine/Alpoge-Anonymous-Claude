import Proofs.PolynomialRings.CoreArithmeticNs2522MatrixProd4
import Proofs.AbelianHeights.CoreArithmeticNs2522LogHeightFinrankPart3

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K MvPolynomial Height Module Matrix

variable {g k N M m q q' d H : ℕ} {ι : Type} {Ω : Matrix (Fin g) (Fin g) ℂ} {ψ ψ' : ι → V (Fin g) → ℂ} {E : V (Fin g) → ℂ}
  {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem AbelianHeightsNs520.polynomial_rings_prop_of_mvpoly_poly_lem_26 (h : ∀ l, AbelianHeightsNs520 M Ω q (ψ l)) {Q : MvPolynomial ι ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    AbelianHeightsNs520 M Ω (n * q) fun a => MvPolynomial.eval (ψ · a) Q := by
  refine AbelianHeightsNs520.eval (w := fun _ => q) (x := fun a l => ψ l a) h fun d hd => ?_
  rw [← hQ hd]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul]

theorem AbelianHeightsNs520.mvpoly_poly_eq_zero_lem_22 (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (h : ∀ l, AbelianHeightsNs520 M Ω q (ψ l)) (hE : AbelianHeightsNs520 M Ω q' E) (E₀ : E ≠ 0)
    {Q : MvPolynomial ι ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) (zero : ∀ a, E a ≠ 0 → MvPolynomial.eval (ψ · a) Q = 0) (a) :
    MvPolynomial.eval (ψ · a) Q = 0 := by
  by_contra ha
  refine (polynomial_rings_prop_of_mvpoly_poly_lem_26 h hQ).artin_galois_prop_lem_1672.core_arithmetic_ne_zero_lem_12 h_step_hyp_61992 hE.artin_galois_prop_lem_1672 (Function.ne_iff.2 ⟨a, ha⟩) E₀ (funext fun b => ?_)
  exact mul_eq_zero.2 (or_iff_not_imp_right.2 (zero b))

theorem AbelianHeightsNs520.abelian_heights_eq_lem_124 (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (h : ∀ l, AbelianHeightsNs520 M Ω q (ψ l)) (hE : AbelianHeightsNs520 M Ω q' E) (E₀ : E ≠ 0)
    {S : Set (V (Fin g))} (hS : ∀ a, E a ≠ 0 → a ∈ S) : MatrixLinearNs122.MvpolyPolyDerivStruct18 fun (a : S) l => ψ l a := by
  intro τ _ H hH
  have := Fintype.ofFinite τ
  choose n hn using fun t => (hH t).1
  have sec (t) := polynomial_rings_prop_of_mvpoly_poly_lem_26 h (hn t)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 ((sum_prod_mem_of_mvpoly_poly_lem Finset.univ fun t _ => sec t).artin_galois_prop_lem_1672.core_arithmetic_ne_zero_lem_12 h_step_hyp_61992 hE.artin_galois_prop_lem_1672
    (abs_prod_ne_zero_lem h_step_hyp_61992 Finset.univ (fun t _ => sec t) fun t _ => (hH t).2.elim fun a ha => Function.ne_iff.2 ⟨a, ha⟩) E₀)
  rw [Pi.mul_apply, Finset.prod_apply] at ha
  exact ⟨⟨a, hS a (right_ne_zero_of_mul ha)⟩,
    fun t => Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul ha) t (Finset.mem_univ t)⟩

theorem AbelianHeightsNs520.mvpoly_poly_ne_zero_lem_38 (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (h : ∀ l, AbelianHeightsNs520 M Ω q (ψ l)) (M₀ : M ≠ 0) (hM : Even M) (q₀ : q ≠ 0)
    (f : Option (Option (Fin g)) → ι) : ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous (wittSubspaceDef_174 g (M * q)) ∧
      ∀ a, MvPolynomial.eval ((ψ · a) ∘ f) Q = 0 := by
  obtain ⟨P, hP, hi⟩ := MatrixLinearNs122.mvpoly_poly_lin_indep_prop_lem (κ := Option (Fin g)) (((g + 1) * (M * q) ^ 2) ^ g)
  rw [Fintype.card_option, Fintype.card_fin] at hP
  refine MatrixLinearNs122.mvpoly_poly_ne_zero_lem_94 _ hP hi fun hi => ?_
  have e := card_le_of_matrix_lem_2 h_step_hyp_61992 hM M₀ (by positivity) (fun u => polynomial_rings_prop_of_mvpoly_poly_lem_26 (ψ := ψ ∘ f) (fun l => h (f l)) (hP u)) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin] at e
  refine e.not_gt (lt_of_le_of_lt ?_ (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero))
  rw [pow_succ' (_ ^ g), mul_comm (_ ^ g), ← mul_pow]
  refine Nat.pow_le_pow_left ?_ g
  generalize ((g + 1) * (M * q) ^ 2) ^ g = t
  calc (g + 1) * t * q * M ^ 2 ≤ (g + 1) * t * q ^ 2 * M ^ 2 := by
        gcongr
        exact Nat.le_self_pow two_ne_zero q
    _ = _ := by ring

theorem AbelianHeightsNs520.complex_analytic_eq_of_mvpoly_poly_lem (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (M₀ : M ≠ 0) (h : ∀ l, AbelianHeightsNs520 M Ω q (ψ l))
    (h' : ∀ l, AbelianHeightsNs520 M Ω q (ψ' l)) (ne : ∀ a, ∃ l, ψ l a ≠ 0)
    (cross : ∀ a, IsRat a → ∀ l l', ψ' l a * ψ l' a = ψ' l' a * ψ l a) : ∃ t : ℂ, ψ' = t • ψ := by
  replace cross (a l l') : ψ' l a * ψ l' a = ψ' l' a * ψ l a :=
    congrFun (Continuous.ext_on abs_eq_lem_938 ((h' l).artin_galois_prop_lem_1672.cont_eq_lem_16.mul (h l').artin_galois_prop_lem_1672.cont_eq_lem_16)
      ((h' l').artin_galois_prop_lem_1672.cont_eq_lem_16.mul (h l).artin_galois_prop_lem_1672.cont_eq_lem_16) fun a ha => cross a ha l l') a
  choose c hc using ne
  obtain ⟨t, ht⟩ : ∃ t : V (Fin g) → ℂ, ∀ a l, ψ' l a = t a * ψ l a :=
    ⟨fun a => ψ' (c a) a / ψ (c a) a, fun a l => by rw [div_mul_eq_mul_div, ← cross, mul_div_cancel_right₀ _ (hc a)]⟩
  obtain ⟨P, hP⟩ := h_step_hyp_61992.polynomial_rings_prop_lem_1754
  have diff : Differentiable ℂ (t ∘ P.symm) := fun z => by
    obtain ⟨f, hf, e⟩ := (h (c (P.symm z))).artin_galois_prop_lem_1672
    obtain ⟨f', hf', e'⟩ := (h' (c (P.symm z))).artin_galois_prop_lem_1672
    have back (w) : convex_measure_exists_lem_240 Ω (P.symm w) = w := hP ▸ P.apply_symm_apply w
    have f₀ : f z ≠ 0 := back z ▸ right_ne_zero_of_mul (e _ ▸ hc (P.symm z))
    refine ((hf' z).mul ((hf z).inv f₀)).congr_of_eventuallyEq ?_
    filter_upwards [hf.continuous.continuousAt.eventually_ne f₀] with w hw
    have := ht (P.symm w) (c (P.symm z))
    rw [e, e', back, mul_left_comm] at this
    exact (eq_mul_inv_iff_mul_eq₀ hw).2 (mul_left_cancel₀ (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _) this).symm
  have cont : Continuous t := by simpa [Function.comp_def] using diff.continuous.comp P.continuous
  have period (a l) : t (a + (M : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l) = t a := by
    refine mul_right_cancel₀ (hc a) ?_
    rw [← ht, ← congrFun ((h' _).period l) a, mvpoly_poly_eq_lem_4, ht, ← congrFun ((h _).period l) a, mvpoly_poly_eq_lem_4, mul_left_comm]
  have bound := ((isCompact_closedBall (0 : V (Fin g)) M).image cont).isBounded.subset
    (s := Set.range (t ∘ P.symm)) (by
      rintro _ ⟨z, rfl⟩
      have M₁ : (0 : ℝ) < M := Nat.cast_pos.2 M₀.bot_lt
      have key (x : ℝ) : ‖x + M * ((-⌊x / M⌋ : ℤ) : ℝ)‖ ≤ M := by
        have h₁ := (le_div_iff₀ M₁).1 (Int.floor_le (x / M))
        have h₂ := (div_lt_iff₀ M₁).1 (Int.lt_floor_add_one (x / M))
        rw [Int.cast_neg]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      refine ⟨_, mem_closedBall_zero_iff.2 (norm_prod_le_iff.2 ⟨?_, ?_⟩), period (P.symm z)
        (fun i => -⌊(P.symm z).1 i / M⌋, fun i => -⌊(P.symm z).2 i / M⌋)⟩ <;>
        exact (pi_norm_le_iff_of_nonneg M₁.le).2 fun i => key _)
  refine ⟨t 0, funext fun l => funext fun a => (ht a l).trans ?_⟩
  rw [show t a = t 0 by simpa using diff.apply_eq_apply_of_bounded bound (P a) (P 0)]
  rfl

theorem ArtinGaloisNs2794.log_height_exists_of_finrank_lem_2 (o : ArtinGaloisNs2794 g N L) (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N) (hd : finrank ℚ L ≤ d)
    (H : ℕ) : ∃ j < polynomialRingsDef_270 g N d H, H < logHeight (o.y j) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (H + d) := ⟨_, rfl⟩
  obtain ⟨Z, card, mem⟩ := sum_iff_lem_92 (IsWittSubspaceLePred60 ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1))
  by_contra! low
  simp only [polynomialRingsDef_270, ← hB] at low
  obtain ⟨f, free⟩ := witt_subspace_exists_lem_184 o.absDef_314 N₀ hN
  let u : Option (Fin g) := some ⟨0, g₀.bot_lt⟩
  have hom := (isHomogeneous_X ℂ none).mul (IsHomogeneous.prod Z _ _ fun t _ =>
    (isHomogeneous_X ℂ u).sub ((isHomogeneous_X ℂ none).C_mul t))
  refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun t _ e => ?_) (free _ _ hom fun a => ?_)
  · simpa [u] using congrArg (eval (Pi.single u 1)) e
  rw [← eval_rename]
  refine o.artin_galois_eq_zero_of_mvpoly_poly_lem_94 hN N₀ hom.rename_isHomogeneous
    (Nat.add_le_add_left ((Finset.card_eq_sum_ones Z).ge.trans card) 1) (fun j hj => ?_) a
  obtain ⟨κ, -, e⟩ := o.core_arithmetic_prop_of_matrix_lem_110 j
  obtain ⟨l, hl, l₀, root⟩ := witt_subspace_exists_of_finrank_lem_2 (H := B) o.i
    (hB ▸ (le_add_left hd).trans (Nat.lt_pow_self (by decide)).le) ((matrix_le_lem_192 (o.y j) (f u) (f none)).trans
      (hB ▸ log_height_finrank_ne_zero_lem_10 ((low j hj).trans (Nat.cast_le.2 le_self_add))))
  rw [eval_rename, map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
  refine fun ne => Finset.prod_eq_zero (mem _ l hl l₀ root) ?_
  simp only [e, map_sub, map_mul, eval_X, eval_C, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_div₀] at ne ⊢
  rw [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul ne), sub_self]

omit [NumberField K] [NumberField L] in
private theorem AbelianHeightsNs496.artin_galois_eq_zero_of_mvpoly_poly_lem_94 (X : AbelianHeightsNs496 K L g k N m) {P : ι → MvPolynomial (Fin m) ℂ}
    (hP : ∀ v, (P v).IsHomogeneous d) {Q : MvPolynomial ι ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n)
    (z : ∀ j : ℕ, eval (fun v => eval (X.form · (j • X.a)) (P v)) Q = 0) (x) :
    eval (fun v => eval (X.form · x) (P v)) Q = 0 := by
  have e (y : Fin m → ℂ) : eval y (aeval P Q) = eval (fun v => eval y (P v)) Q := comp_aeval_apply P (aeval y) Q
  simpa only [e] using X.dense _ _ (hQ.aeval P hP) (by simpa only [e] using z) x

theorem AbelianHeightsNs496.mvpoly_poly_finrank_exists_lem_4 (X : AbelianHeightsNs496 K L g k N m) (N₀ : N ≠ 0) (hN : Even N) :
    ∃ (o : ArtinGaloisNs2794 g N L) (D : PolynomialRingsNs1394 K L X.Ω (2 * k) N), o.Ω = X.Ω ∧ o.i = X.i ∧
      (∀ j, o.y j = X.matrix *ᵥ (algebraMap K L ∘ X.z j)) ∧
      (∀ η, IsLogHeightEventuallyPred X.z η → o.AbelianHeightsNs536 (finrank K L * η)) ∧
      (∀ (j : ℕ) (s : L ≃ₐ[K] L), PolynomialRingsRepresentsNs X.i (s ∘ o.y j) fun b => D.form s b (j • X.a)) ∧
      ∀ (κ : Type) (δ : κ → L) (Q : MvPolynomial _ ℂ) n, Q.IsHomogeneous n →
        (∀ j : ℕ, eval (D.trace X.i δ · (j • X.a)) Q = 0) → ∀ x, eval (D.trace X.i δ · x) Q = 0 := by
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let P (s : L ≃ₐ[K] L) (b : MatrixLinearNs1568 (Fin g) N) : MvPolynomial (Fin m) ℂ :=
    ∑ l, C (X.factor * X.i (s (X.matrix b l))) * MvPolynomial.X l
  have hP (s b) : (P s b).IsHomogeneous 1 := .sum _ _ _ fun l _ => isHomogeneous_C_mul_X _ _
  have one (b x) : eval (X.form · x) (P 1 b) = core_arithmetic_nonempty_lem N X.Ω ((N : ℝ) • x) b := by
    simp [P, X.mvpoly_poly_eq_lem_1410, Finset.mul_sum, mul_assoc]
  have h_ne_zero_hyp_244 : X.factor ≠ 0 := fun z => abs_ne_zero_lem_314 X.absDef_314 hN N₀ ((N : ℝ) • 0) (funext fun b => by
    rw [X.mvpoly_poly_eq_lem_1410, z, zero_mul, Pi.zero_apply])
  have rep (j : ℕ) (s : L ≃ₐ[K] L) : PolynomialRingsRepresentsNs X.i (s ∘ (X.matrix *ᵥ (algebraMap K L ∘ X.z j)))
      fun b => eval (X.form · (j • X.a)) (P s b) := by
    obtain ⟨κ, inf_place_fld_8, e⟩ := X.core_arithmetic_prop_of_matrix_lem_110 j
    refine ⟨_, mul_ne_zero h_ne_zero_hyp_244 inf_place_fld_8, funext fun b => ?_⟩
    simp only [e, P, map_sum, map_mul, eval_C, eval_X, Pi.smul_apply, Function.comp_apply, smul_eq_mul, mulVec,
      dotProduct, AlgEquiv.commutes, Finset.mul_sum, RingHom.comp_apply]
    exact Finset.sum_congr rfl fun l _ => by ring
  refine ⟨⟨X.Ω, (N : ℝ) • X.a, X.i, fun j => X.matrix *ᵥ (algebraMap K L ∘ X.z j), X.absDef_314, fun j => ?_,
    fun Q n hQ z x => ?_⟩, ⟨fun s b x => eval (X.form · x) (P s b), fun s b => ?_, one⟩, rfl, rfl, fun j => rfl,
    fun η hη ε ε₀ => ?_, rep, fun κ δ Q n hQ => ?_⟩
  · have := rep j 1
    simp only [one, smul_comm (N : ℝ) j] at this
    exact this
  · have := X.artin_galois_eq_zero_of_mvpoly_poly_lem_94 (hP 1) hQ (by simpa only [one, smul_comm (N : ℝ)] using z) ((N : ℝ)⁻¹ • x)
    simpa only [one, smul_inv_smul₀ N₁] using this
  · simpa only [one_mul] using AbelianHeightsNs520.polynomial_rings_prop_of_mvpoly_poly_lem_26 X.isSection (hP s b)
  · have D₀ : (0 : ℝ) < finrank K L := Nat.cast_pos.2 finrank_pos
    have d₀ : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
    have sq := ((Filter.tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop
      (half_pos ε₀)
    filter_upwards [hη (ε / 2 / finrank K L) (by positivity), sq.eventually_ge_atTop
      (totalWeight L * Real.log (Nat.card (Fin m)) + logHeight fun p : _ × _ => X.matrix p.1 p.2)] with j h₁ h₂
    have e := LinearRecurrenceNs142.AbelianHeightsNs252.log_height_finrank_eq_lem_24 (algebraMap K L) (X.z j)
    rw [← finrank_mul_finrank ℚ K L, Nat.cast_mul, mul_comm, ← div_div, div_left_inj' d₀.ne', div_eq_iff D₀.ne'] at e
    refine (logHeight_linearMap_apply_le (fun p : _ × _ => X.matrix p.1 p.2) _).trans ?_
    refine (add_le_add h₂ (e.trans_le (mul_le_mul_of_nonneg_right h₁ D₀.le))).trans_eq ?_
    simp only [Function.comp_apply]
    field_simp
    ring
  · let R (v : κ × ((L ≃ₐ[K] L) → MatrixLinearNs1568 (Fin g) N)) := ∑ u : L ≃ₐ[K] L, C (X.i (u (δ v.1))) * ∏ s, P (u * s) (v.2 s)
    have := X.artin_galois_eq_zero_of_mvpoly_poly_lem_94 (P := R) (d := ∑ _s : L ≃ₐ[K] L, 1)
      (fun v => .sum _ _ _ fun u _ => (IsHomogeneous.prod _ _ _ fun s _ => hP _ _).C_mul _) hQ
    simp only [R, map_sum, map_mul, map_prod, eval_C] at this
    exact this

end CoreArithmeticNs2522
