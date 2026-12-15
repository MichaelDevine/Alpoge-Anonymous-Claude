import Proofs.MatrixLinear.MatrixLinearNs2200MatrixEq776
import Proofs.PolynomialRings.PolynomialRingsEqPart7

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs2200
open Matrix NumberField Finset
open Module (finrank)
open L (MatrixLinearNs2814 matrixDef_210 matrix_eq_zero_lem_248 matrix_eq_lem_400 matrix_linear_eq_lem_11984)
open E (AlgClosureLoc10)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)

theorem artin_galois_eq_lem_290 {E F : AlgClosureLoc10} {σ τ : ℂ ≃+* ℂ} (a : CoreArithmeticNs3388 E σ τ) (b : CoreArithmeticNs3388 F σ τ) : CoreArithmeticNs3388 (E ⊔ F) σ τ := fun _ m =>
  sup_le (c := (RingHom.eqLocusField σ.toRingHom τ.toRingHom).toIntermediateField fun q => by
    show σ (algebraMap ℚ ℂ q) = τ (algebraMap ℚ ℂ q); simp) a b m
theorem polynomial_rings_eq_lem_90 (F : AlgClosureLoc10) [FiniteDimensional ℚ F] (φ : F →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ y : F, σ y = φ y :=
  (MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ
theorem card_le_of_mvpoly_poly_lem_20 (E F : AlgClosureLoc10) [NumberField E] [NumberField ↥(E ⊔ F)] {c : ℕ} (hE : finrank ℚ E ≤ c) (hF : 20 * c ^ 6 ≤ finrank ℚ F)
    (s : Finset (ℂ ≃+* ℂ)) (hs : s.card ≤ c) (f : ℂ → ℝ) (linear_recurrence_eq_lem_96 : ∀ z, 0 ≤ f z) (ξ : ↥(E ⊔ F)) {A ρ : ℝ} (A1 : 1 ≤ A) (IsCoreArithmeticExistsPred468 : 0 ≤ ρ)
    (h_step_hyp_48196 : ρ ^ c ^ 3 ≤ A⁻¹) (h : ∀ σ : ℂ ≃+* ℂ, f (σ ξ) ≤ A ^ 8 ∧ ((¬ ∃ τ ∈ s, CoreArithmeticNs3388 F σ τ) → f (σ ξ) ≤ 1 ∧
      (CoreArithmeticNs3388 E σ (.refl ℂ) → f (σ ξ) ≤ ρ))) : ∏ φ : ↥(E ⊔ F) →+* ℂ, f (φ ξ) ≤ A⁻¹ := by
  classical
  choose e he using polynomial_rings_eq_lem_90 (E ⊔ F)
  choose u hu using polynomial_rings_eq_lem_90 E
  let res := fun φ : ↥(E ⊔ F) →+* ℂ => φ.comp (IntermediateField.inclusion (le_sup_left : E ≤ E ⊔ F)).toRingHom
  have re : ∀ φ z (m : z ∈ E), e φ z = res φ ⟨z, m⟩ := fun φ z m => he φ ⟨z, le_sup_left (a := E) m⟩
  obtain ⟨schemes_curves_prop_lem_1272, hb⟩ : ∃ t : Finset _, ∀ φ, φ ∈ t ↔ ∃ τ ∈ s, CoreArithmeticNs3388 F (e φ) τ := ⟨univ.filter _, fun _ => mem_filter_univ _⟩
  obtain ⟨fix, hx⟩ : ∃ t : Finset _, ∀ φ, φ ∈ t ↔ CoreArithmeticNs3388 E (e φ) (.refl ℂ) := ⟨univ.filter _, fun _ => mem_filter_univ _⟩
  have IsSumEqPred54 : (univ : Finset (E →+* ℂ)).card ≤ c := (Embeddings.card E ℂ).trans_le hE
  have c1 : 1 ≤ c := Module.finrank_pos.trans_le hE
  have h1 : schemes_curves_prop_lem_1272.card ≤ c * c := by
    refine (card_le_card (t := s.biUnion fun τ => univ.filter fun φ => CoreArithmeticNs3388 F (e φ) τ) fun φ m => by simpa using (hb φ).1 m).trans
      ((card_biUnion_le_card_mul _ _ c fun τ _ => (card_le_card_of_injOn res (fun _ _ => mem_univ _) fun φ a ψ b w =>
        RingHom.ext fun z => ?_).trans IsSumEqPred54).trans (by gcongr))
    rw [← he, ← he]
    exact artin_galois_eq_lem_290 (fun z m => by rw [re φ z m, re ψ z m, w])
      (fun z m => ((mem_filter.1 a).2 z m).trans ((mem_filter.1 b).2 z m).symm) z z.2
  have h2 : 20 * c ^ 6 ≤ c * fix.card := by
    refine hF.trans ((IntermediateField.finrank_le_of_le_right (le_sup_right : F ≤ E ⊔ F)).trans ((Embeddings.card _ ℂ).ge.trans
      ((card_le_card_of_injOn (t := univ ×ˢ fix) (fun φ => (res φ, (u (res φ)).symm.toRingHom.comp φ)) (fun φ _ => ?_)
        fun φ _ ψ _ w => ?_).trans (by rw [card_product]; gcongr))))
    · exact mem_product.2 ⟨mem_univ _, (hx _).2 fun z m => (re _ z m).trans
        ((u (res φ)).symm_apply_eq.2 (hu (res φ) ⟨z, m⟩).symm)⟩
    · obtain ⟨a, b⟩ := Prod.mk.inj w
      rw [a] at b
      exact RingHom.ext fun z => (u (res ψ)).symm.injective (RingHom.congr_fun b z)
  have h3 : c ^ 3 * (8 * schemes_curves_prop_lem_1272.card + 1) ≤ (fix \ schemes_curves_prop_lem_1272).card := by
    have := le_card_sdiff schemes_curves_prop_lem_1272 fix
    have : 20 * c ^ 5 ≤ fix.card := Nat.le_of_mul_le_mul_left (le_of_eq_of_le (by ring) h2) c1
    have : c ^ 3 * (8 * schemes_curves_prop_lem_1272.card + 1) ≤ 8 * c ^ 5 + c ^ 3 := le_of_le_of_eq (b := c ^ 3 * (8 * (c * c) + 1)) (by gcongr) (by ring)
    have : c ^ 3 ≤ c ^ 5 := pow_le_pow_right₀ c1 (by norm_num)
    have : c * c ≤ c ^ 5 := (pow_two c).ge.trans (pow_le_pow_right₀ c1 (by norm_num))
    omega
  have h_step_hyp_18308 : ρ ≤ 1 := (pow_le_one_iff_of_nonneg IsCoreArithmeticExistsPred468 (by positivity)).1 (h_step_hyp_48196.trans (inv_le_one_of_one_le₀ A1))
  calc _ ≤ ∏ φ, (if φ ∈ schemes_curves_prop_lem_1272 then A ^ 8 else 1) * (if φ ∈ fix \ schemes_curves_prop_lem_1272 then ρ else 1) := prod_le_prod₀ (fun _ _ => linear_recurrence_eq_lem_96 _) fun φ _ => by
        obtain ⟨a, b⟩ := h (e φ)
        rw [he] at a b
        rw [← hb, ← hx] at b
        by_cases w : φ ∈ schemes_curves_prop_lem_1272
        · simpa [w] using a
        · by_cases w' : φ ∈ fix
          exacts [by simpa [w, w'] using (b w).2 w', by simpa [w, w'] using (b w).1]
    _ = (A ^ 8) ^ schemes_curves_prop_lem_1272.card * ρ ^ (fix \ schemes_curves_prop_lem_1272).card := by simp only [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const]
    _ ≤ (A ^ 8) ^ schemes_curves_prop_lem_1272.card * A⁻¹ ^ (8 * schemes_curves_prop_lem_1272.card + 1) := mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one IsCoreArithmeticExistsPred468 h_step_hyp_18308 h3).trans
        ((pow_mul _ _ _).trans_le (pow_le_pow_left₀ (by positivity) h_step_hyp_48196 _))) (by positivity)
    _ = A⁻¹ := by rw [pow_succ A⁻¹, ← pow_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, one_mul]

section
variable {n m : ℕ} {L : MatrixMatrixSumStruct n} {L₁ : MatrixMatrixSumStruct m} {ι κ μ : Type} {F : AlgClosureLoc10}
theorem matrix_eq_lem_1428 (x : IsPolynomialRingsEqPred490 n ℝ) : matrixDef_210 L (mvpoly_poly_eq_lem_10 x) = (matrixDef_210 L x).map (↑) := by
  show _ = Complex.ofRealHom.mapMatrix _
  rw [matrixDef_210, matrixDef_210, two_smul, two_smul, matrix_eq_lem_400]
  simp only [map_add, map_one, map_pow]; rfl
theorem det_eq_lem_342 {J : Matrix (Fin m) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin m) ℂ} {ε π : CoreArithmeticNs1920 n ℂ} (p : MatrixLinearNs904 L L₁ J J' ε) (h_le_hyp_2194 : Jᴴ = Jᵀ)
    (h_step_hyp_23416 : J'ᴴ = J'ᵀ) {x : IsPolynomialRingsEqPred490 n ℂ} {x₁ : IsPolynomialRingsEqPred490 m ℂ} (e : J' *ᵥ x₁ = ε *ᵥ x) (i : π * ε * π = π * ε ∨ π * ε * π = ε * π)
    (k : πᴴ * matrix_linear_mem_lem_2370 L ℂ = matrix_linear_mem_lem_2370 L ℂ * π) (t : matrixDef_210 L x * π = π ∨ matrixDef_210 L x * π = -π) (a : CoreArithmeticNs1920 m ℂ) (h : a = J * π * J') :
    a * a = a ∧ aᴴ * matrix_linear_mem_lem_2370 L₁ ℂ = matrix_linear_mem_lem_2370 L₁ ℂ * a ∧ (matrixDef_210 L₁ x₁ * a = a ∨ matrixDef_210 L₁ x₁ * a = -a) := by
  subst h
  have u : ad L₁ ℂ x₁ * J = J * ad L ℂ x := by rw [← p.matrix_linear_eq_lem_748, e, cont_eq_lem_42 p.e, ← Matrix.mul_assoc, p.b]
  have w : matrixDef_210 L₁ x₁ * (J * π * J') = J * (matrixDef_210 L x * π) * J' := by
    simp only [matrixDef_210, pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← u]
    simp only [Matrix.mul_assoc, ← u]
  have k' := congrArg transpose p.matrix_linear_mem_lem_2370
  simp only [transpose_mul, transpose_transpose, matrix_eq_zero_lem_248] at k'
  refine ⟨?_, ?_, t.imp (fun t => by rw [w, t]) fun t => by rw [w, t, Matrix.mul_neg, Matrix.neg_mul]⟩
  · rw [show J * π * J' * (J * π * J') = J * (π * (J' * J) * π) * J' by simp only [Matrix.mul_assoc], p.a]
    obtain i | i := i <;> rw [i]
    exacts [by simp only [Matrix.mul_assoc, p.c], by simp only [← Matrix.mul_assoc, p.b]]
  · rw [conjTranspose_mul, conjTranspose_mul, h_le_hyp_2194, h_step_hyp_23416, Matrix.mul_assoc, Matrix.mul_assoc, p.matrix_linear_mem_lem_2370, ← Matrix.mul_assoc _ _ J', k]
    simp only [← Matrix.mul_assoc, k']
theorem matrix_eq_lem_1686 [Fintype κ] {A : Matrix ι κ ℂ} {B : Matrix κ μ ℂ} (a : IsMatrixMemPred6 F A) (b : IsMatrixMemPred6 F B) : IsMatrixMemPred6 F (A * B) :=
  fun i j => sum_mem fun k _ => mul_mem (a i k) (b k j)
theorem sum_eq_of_matrix_lem_156 (A : Matrix ι κ ℚ) : IsMatrixMemPred6 F (polynomial_rings_eq_of_matrix_lem_166 A) := fun _ _ => SubfieldClass.ratCast_mem F _
theorem matrix_sum_eq_lem_178 [Fintype ι] {π : ι → CoreArithmeticNs1920 n ℂ} (a : ∀ i, IsMatrixMemPred6 F (π i)) : IsMatrixMemPred6 F (1 - ∑ i, π i) := fun i j =>
  sub_mem (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (by rw [Matrix.sum_apply]; exact sum_mem fun k _ => a k i j)
theorem matrix_mem_lem_12 (t : SchemesCurvesNs116 F) {A : Matrix ι κ ℂ} (a : IsMatrixMemPred6 F A) (σ : ℂ ≃+* ℂ) : (A.map σ)ᴴ = (A.map σ)ᵀ :=
  Matrix.ext fun i j => (t.2 _ (t.2 _ (a j i) σ).1 σ).2
theorem artin_galois_iff_lem_40 {U : MatrixLinearNs1520 n} {x : IsPolynomialRingsEqPred490 n ℝ} (a : x ∈ matrixLinearDef_666 U) : mvpoly_poly_eq_lem_10 x ∈ core_arithmetic_le_lem U :=
  L.convex_measure_iff_lem_52.2 fun φ => L.matrix_linear_iff_lem_1258.1 a (φ ∘ₗ Complex.ofRealHom.toAddMonoidHom.toRatLinearMap)
end

section
variable {D D' : PolynomialRingsNs280} {i : ArtinGaloisNs846 D D'} {c q c₁ C C' q₁ : ℕ} {s : CoreArithmeticNs1540 i c q} {τ : CoreArithmeticNs1994 s} (κ : MatrixLinearNs2634 τ c₁ C C' q₁)
def IsMvpolyPolyMvpolyLePred2 (j : Fin s.R'.m) (g : MatrixLinearNs1452 κ.D₁.n) : ℂ :=
  (s.R'.π j * κ.b.J' * polynomial_rings_eq_of_matrix_lem_166 g.1 * κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J' * polynomial_rings_eq_of_matrix_lem_166 g⁻¹.1 * κ.b.J).trace
theorem artin_galois_eq_lem_10208 (σ : ℂ ≃+* ℂ) : κ.b.J'.map σ *ᵥ mvpoly_poly_eq_lem_10 κ.x' = s.ε.map σ *ᵥ mvpoly_poly_eq_lem_10 i.x' := by
  have : κ.b.J' * matrixMatrixDef_208 ℂ κ.b.ι = s.ε := by
    have := congrArg (κ.b.J' * ·) κ.b.combinatoricsGraphDef_306.2.2.2.1
    simpa only [← Matrix.mul_assoc, κ.b.combinatoricsGraphDef_306.1, κ.b.combinatoricsGraphDef_306.2.2.1] using this
  rw [← congrArg (·.map σ) this, complex_analytic_eq_of_matrix_lem_20, ← mulVec_mulVec, MatrixLinearNs2634.x', W.coreArithmeticDef_224, L.matrix_linear_eq_of_matrix_lem_1158]
  congr 2
  exact Matrix.ext fun a b => by simp [matrixMatrixDef_208]
theorem artin_galois_le_lem_16 (abs_ne_zero_of_mvpoly_poly_lem_22 : IsMvpolyPolyHasDerivEventuallyPred2) (g : MatrixLinearNs1452 κ.D₁.n) (hg : MatrixLinearNs2814 κ.D₁.L g.1) (σ : ℂ ≃+* ℂ) (j : Fin s.R'.m) : ‖σ (IsMvpolyPolyMvpolyLePred2 κ j g)‖ ≤ mvpoly_poly_lin_indep_le_lem κ.D₁ κ.x' g ∧
    (σ (IsMvpolyPolyMvpolyLePred2 κ j g) = 0 → κ.b.J.map σ * (s.R'.π j).map σ * κ.b.J'.map σ * polynomial_rings_eq_of_matrix_lem_166 g.1 *
      (κ.b.J.map σ * (1 - ∑ j, s.R'.π j) * κ.b.J'.map σ) = 0) := by
  have IsMvpolyPolyCoeffNeZeroPred := s.IsMvpolyPolyCoeffNeZeroPred.2.1
  have jp := (sum_eq_lem_696 κ.b s.det_le_lem_16.1.fa.2.2.1).map σ
  obtain ⟨k, e⟩ := (IsMvpolyPolyCoeffNeZeroPred.pr j).2.2.2.2.2 σ
  have hx := artin_galois_iff_lem_40 IsMvpolyPolyCoeffNeZeroPred.pt.1.2.2
  have IsCoreArithmeticLePred110 : ∀ k, (s.R'.π k)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ = matrix_linear_mem_lem_2370 D.L ℂ * s.R'.π k := fun k => by
    rw [← matrix_linear_eq_lem_332, ← (IsMvpolyPolyCoeffNeZeroPred.pr k).2.2.2.2.1]; rfl
  have T := fun π => det_eq_lem_342 (π := π) jp (matrix_mem_lem_12 s.fl.1 κ.b.rat.1 σ) (matrix_mem_lem_12 s.fl.1 κ.b.rat.2.1 σ) (artin_galois_eq_lem_10208 κ σ)
  have := abs_ne_zero_of_mvpoly_poly_lem_22 κ.D₁ g (κ.b.J.map σ * s.R'.π k * κ.b.J'.map σ) (κ.b.J.map σ * (1 - ∑ j, s.R'.π j) * κ.b.J'.map σ) _ κ.x'
    (κ.b.complexAnalyticDef_134.2.2.1.2.2.2.1 _ IsMvpolyPolyCoeffNeZeroPred.pt.1.1) hg (matrix_eq_lem_1428 _) fun a m => (List.mem_pair.1 m).elim
    (T _ (.inl (matrix_mem_lem_110 s.R' k jp.e)) (IsCoreArithmeticLePred110 k) ?_ a) (T _ (.inr (matrix_eq_lem_776 fun y => ?_)) ?_ (.inl (matrix_eq_lem_776 fun y => ?_)) a)
  · rw [IsMvpolyPolyMvpolyLePred2, trace_mul_comm, matrix_linear_eq_of_matrix_lem_6]
    simpa only [complex_analytic_eq_of_matrix_lem_20, matrix_eq_lem_348, sum_eq_lem_2490 σ IsMvpolyPolyCoeffNeZeroPred, e, Matrix.mul_assoc] using this
  · obtain ⟨β, w⟩ : ∃ β : ℂ, matrixDef_210 D.L (mvpoly_poly_eq_lem_10 i.x') * s.R'.π k = β • s.R'.π k := ⟨1 + 2 * (s.R'.α k (mvpoly_poly_eq_lem_10 i.x') * s.R'.α k (mvpoly_poly_eq_lem_10 i.x')), by
      rw [matrixDef_210, pow_two, add_mul, one_mul, smul_mul_assoc, mul_assoc, sum_eq_lem_418 s.R' k hx, mul_smul_comm, sum_eq_lem_418 s.R' k hx, add_smul,
        one_smul, mul_smul, mul_smul]⟩
    have := congrArg (HMul.hMul (matrixDef_210 D.L (mvpoly_poly_eq_lem_10 i.x'))) w
    rw [← mul_assoc, L.matrix_linear_eq_lem_4560 (L.matrix_linear_eq_lem_2648 (connectedComponentIn_subset _ _ IsMvpolyPolyCoeffNeZeroPred.pt.1.1)), one_mul, mul_smul_comm, w] at this
    have : ((β - 1) * (β + 1)) • s.R'.π k = 0 := by
      rw [show (β - 1) * (β + 1) = β * β - 1 by ring, sub_smul, mul_smul, ← this, one_smul, sub_self]
    rw [w]
    obtain z | z := smul_eq_zero.1 this
    · exact (mul_eq_zero.1 z).imp (fun z => by rw [sub_eq_zero.1 z, one_smul]) fun z => by
        rw [eq_neg_of_add_eq_zero_left z, neg_smul, one_smul]
    · exact .inl (by rw [z, smul_zero])
  · simp only [← mulVec_mulVec]
    exact sum_eq_zero_lem_58 s.R' (matrix_linear_mem_lem_1748 s.R' jp.e (sum_mem_lem_1964 s.R' y))
  · rw [conjTranspose_sub, conjTranspose_one, conjTranspose_sum, sub_mul, mul_sub, sum_mul, mul_sum, one_mul, mul_one]
    simp only [IsCoreArithmeticLePred110]
  · rw [← mulVec_mulVec, matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec _ (ad _ _ _),
      (s.R'.norm_le_of_matrix_abs_lem_2 _ hx).1 _ (sum_mem_lem_1964 s.R' y), mulVec_zero, smul_zero, add_zero]
theorem norm_mem_lem_4 (τ : CoreArithmeticNs1994 s) (l : CoreArithmeticInjNs2) : ‖(τ.N : ℚ_[l])‖ = if l ∈ τ.𝓛 then ((l.1 : ℝ) ^ τ.a l)⁻¹ else 1 := by
  rw [CoreArithmeticNs1994.N, Nat.cast_prod, norm_prod, ← prod_ite_eq' τ.𝓛 l fun l' => ((l.1 : ℝ) ^ τ.a l')⁻¹]
  refine prod_congr rfl fun l' _ => ?_
  rw [norm_integral_eq_of_measurable_lem l (pow_pos l'.2.pos _), l'.2.factorization_pow, Finsupp.single_apply]
  by_cases e : l' = l
  · rw [if_pos e, if_pos (show l'.1 = l.1 from e ▸ rfl)]
  · rw [if_neg e, if_neg fun z => e (Subtype.ext z), pow_zero, inv_one]
theorem MatrixLinearNs2798 (core_arithmetic_eq_lem_20068 : IsContExistsPred12) (τ : CoreArithmeticNs1994 s) {A : CoreArithmeticNs1920 D.n ℂ} (hA : IsMatrixMemPred6 i.F A) (h : ∀ j, s.R'.z j ∈ lo D.L (-τ.hw) (-1) →
    s.R'.π j * A * (1 - ∑ j, s.R'.π j) = 0) (j : Fin s.R'.m) (hj : ad D.L ℂ (s.R'.z j) * i.e ≠ 0) :
    s.R'.π j * A * (1 - ∑ j, s.R'.π j) = 0 := by
  have IsMvpolyPolyCoeffNeZeroPred := s.IsMvpolyPolyCoeffNeZeroPred.2.1
  obtain ⟨w₁, w₂, w₃, w₄⟩ := τ.submoduleDef_184.w
  have val_lt_lem_128 : ∀ σ, CoreArithmeticNs3388 i.F σ (.refl ℂ) → ∀ j k, (s.R'.π k).map σ = s.R'.π j → s.R'.π k * A * (1 - ∑ j, s.R'.π j) = 0 →
      s.R'.π j * A * (1 - ∑ j, s.R'.π j) = 0 := fun σ a j k e z => by
    rw [← e, ← matrix_lt_lem_150 σ hA a, ← sum_eq_lem_2490 σ IsMvpolyPolyCoeffNeZeroPred, ← complex_analytic_eq_of_matrix_lem_20, ← complex_analytic_eq_of_matrix_lem_20, z]; exact Matrix.map_zero _ (map_zero σ)
  obtain ⟨σ, hσ, w⟩ : ∃ σ, CoreArithmeticNs3388 i.F σ (.refl ℂ) ∧ s.R'.α j (σ ∘ τ.hw) ≠ 0 := by
    by_contra! w
    exact hj (((core_arithmetic_eq_lem_20068 _ _ D.L D'.L ℂ _ s.R' _ _ _ (L.det_ne_zero_lem_14 D.mem) (L.det_ne_zero_lem_14 D'.mem) s.det_le_lem_16.2.2.1 s.det_le_lem_16.2.2.2.2.1).2.2.2 j).2.1
      fun a m => Submodule.span_le (p := LinearMap.ker (s.R'.α j)).2 (by rintro _ ⟨σ, p, rfl⟩; exact w σ p)
        (s.hy.2.2.2.2.2.2.2.1 _ w₁ w₂ w₃ (fun z m => let ⟨k, e⟩ := spec w₄ m; ⟨k, by simpa using e⟩) a m))
  obtain ⟨k, e⟩ := (IsMvpolyPolyCoeffNeZeroPred.pr j).2.2.2.2.2 σ.symm
  replace e : (s.R'.π k).map σ = s.R'.π j := e ▸ Matrix.ext fun a b => σ.apply_symm_apply _
  refine val_lt_lem_128 σ hσ j k e ?_
  obtain ⟨m, hm⟩ := polynomial_rings_le_of_abs_lem_8 s.R' k w₁ w₄
  obtain l | rfl | l := lt_trichotomy m 0
  · refine val_lt_lem_128 starRingAut (fun z m => (s.fl.1.2 z m (.refl ℂ)).2) k (s.R'.matrix_linear_eq_lem_8260 k) ((IsMvpolyPolyCoeffNeZeroPred.pr _).2.2.2.2.1.trans (by rw [matrix_linear_eq_zero_lem_1518]))
      (h _ (submodule_le_lem_150 (j := m) (by omega) (coeff_iff_lem_68.2 ?_)))
    rw [matrix_linear_eq_lem_11984, neg_mulVec, ((s.R'.norm_le_of_matrix_abs_lem_2 _ w₁).2 _).1, ((s.R'.norm_le_of_matrix_abs_lem_2 _ w₁).2 _).2, hm, neg_smul, neg_neg]
  · have := congrArg (·.map σ) (sum_eq_lem_418 s.R' k w₁)
    simp only [complex_analytic_eq_of_matrix_lem_20, matrix_sum_eq_lem_132, e, sum_eq_lem_418 s.R' j (artin_galois_iff_lem_156 σ w₁), hm, Int.cast_zero, zero_smul, Matrix.map_zero _ (map_zero σ)] at this
    exact absurd ((s.R'.matrix_linear_iff_of_submodule_lem_24 j).2.1.symm.trans (by rw [(smul_eq_zero.1 this).resolve_left w, zero_mulVec])) (s.R'.matrix_linear_iff_of_submodule_lem_24 j).1
  · refine h _ (submodule_le_lem_150 (j := -m) (by omega) (coeff_iff_lem_68.2 ?_))
    rw [matrix_linear_eq_lem_11984, neg_mulVec, ((s.R'.norm_le_of_matrix_abs_lem_2 _ w₁).2 _).1, hm, Int.cast_neg, neg_smul]
end

theorem polynomialRingsDef_692 (artin_galois_eq_lem_918 : IsFinrankLogPrimeExistsPred) (matrix_linear_eq_lem_5310 : IsMatrixLinearMemPred72) (abs_ne_zero_of_mvpoly_poly_lem_22 : IsMvpolyPolyHasDerivEventuallyPred2) (artin_galois_eq_lem_2298 : IsFinrankPrimeNormExistsPred2) (core_arithmetic_eq_lem_20068 : IsContExistsPred12) : matrix_linear_exists_lem_1118 := fun c c₁ => by
  obtain ⟨C₀, h₀⟩ := matrix_linear_eq_lem_5310 c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨k, hk⟩ := h₀ C C' hC
  clear h₀
  refine ⟨(k + 11) * (c * c₁), fun D D' i q s τ q₁ κ hf q₂ H a a' ta h_step_hyp_12992 hH hN j hj y hy => ?_⟩
  replace hk := hk D D' i q s τ q₁ κ q₂ a a' ta h_step_hyp_12992
  have IsMvpolyPolyCoeffNeZeroPred := s.IsMvpolyPolyCoeffNeZeroPred.2.1
  have jp := sum_eq_lem_696 κ.b s.det_le_lem_16.1.fa.2.2.1
  have := congrArg (· *ᵥ y) (MatrixLinearNs2798 core_arithmetic_eq_lem_20068 τ (matrix_eq_lem_1686 (matrix_eq_lem_1686 κ.b.rat.2.1 (sum_eq_of_matrix_lem_156 (a * a'⁻¹).1)) κ.b.rat.1) (fun j hj => ?_) j hj)
  · simpa only [← mulVec_mulVec, sum_eq_zero_lem_58 s.R' hy, zero_mulVec] using this
  have ar := fun σ => artin_galois_le_lem_16 κ abs_ne_zero_of_mvpoly_poly_lem_22 (a * a'⁻¹) (mul_mem ta.1 (inv_mem h_step_hyp_12992.1)).1.1.1 σ j
  by_contra ne
  have x0 : IsMvpolyPolyMvpolyLePred2 κ j (a * a'⁻¹) ≠ 0 := fun z => ne (matrix_eq_lem_776 fun y => by
    have e : κ.b.J * s.R'.π j * κ.b.J' * polynomial_rings_eq_of_matrix_lem_166 (a * a'⁻¹).1 * (κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J') = 0 := (ar (.refl ℂ)).2 z
    have := congrArg (fun X => (s.R'.π j * κ.b.J' * X * κ.b.J) *ᵥ (1 - ∑ j, s.R'.π j) *ᵥ y) e
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ κ.b.J' κ.b.J, jp.a, matrix_mem_lem_110 s.R' j jp.e, Matrix.mul_assoc _ s.ε κ.b.J', jp.c,
      Matrix.mul_zero, Matrix.zero_mul, zero_mulVec] at this ⊢
    rwa [← mulVec_mulVec, ← mulVec_mulVec, sum_eq_zero_lem_58 s.R' (matrix_linear_mem_lem_1748 s.R' jp.e (sum_mem_lem_1964 s.R' y)), mulVec_mulVec, Matrix.mul_assoc, jp.b,
      mulVec_mulVec] at this)
  have q0 := κ.b.complexAnalyticDef_134.2.1
  have p0 := ta.2.1
  have := s.IsMvpolyPolyCoeffNeZeroPred.1.pt.2.2.1
  have := IsMvpolyPolyCoeffNeZeroPred.pt.2.2.1
  have := s.fl.1.1
  have : NumberField ↥(s.L ⊔ s.L') := {}
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have h_step_hyp_23696 : ∀ j, IsMatrixMemPred6 (s.L ⊔ s.L' ⊔ i.F) (s.R'.π j) := fun j p r =>
    le_sup_left (a := s.L ⊔ s.L') (le_sup_right (a := s.L) ((IsMvpolyPolyCoeffNeZeroPred.pr j).2.2.1 p r))
  have h_step_hyp_22870 : IsMatrixMemPred6 (s.L ⊔ s.L' ⊔ i.F) κ.b.J := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.1 p r)
  have h_step_hyp_48402 : IsMatrixMemPred6 (s.L ⊔ s.L' ⊔ i.F) κ.b.J' := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 p r)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ↥(s.L ⊔ s.L' ⊔ i.F), ξ.1 = IsMvpolyPolyMvpolyLePred2 κ j (a * a'⁻¹) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := ⟨⟨_, sum_mem fun p _ =>
    matrix_eq_lem_1686 (matrix_eq_lem_1686 (matrix_eq_lem_1686 (matrix_eq_lem_1686 (matrix_eq_lem_1686 (matrix_eq_lem_1686 (matrix_eq_lem_1686 (h_step_hyp_23696 j) h_step_hyp_48402) (sum_eq_of_matrix_lem_156 _)) h_step_hyp_22870) (matrix_sum_eq_lem_178 h_step_hyp_23696)) h_step_hyp_48402) (sum_eq_of_matrix_lem_156 _)) h_step_hyp_22870 p p⟩ *
      q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4), by push_cast; rfl⟩
  have h_step_hyp_6698 : ∀ σ : ℂ ≃+* ℂ, σ ξ = σ (IsMvpolyPolyMvpolyLePred2 κ j (a * a'⁻¹)) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := fun σ => by simp [hξ]
  have MatrixLinearNs1718 : 1 ≤ q₁ + q₂ + H := by omega
  have := artin_galois_eq_lem_2298 _ ξ τ.N ((q₁ + q₂ + H : ℕ) ^ (k + 11)) (fun z => by
      have := congrArg Subtype.val z
      rw [hξ] at this
      simp [x0, q0.ne', p0.ne'] at this)
    (Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt hN)) (fun φ => ?_) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, ?_⟩
  · rw [← pow_mul] at this
    norm_cast at this
    exact hN.not_ge (this.trans (Nat.pow_le_pow_right MatrixLinearNs1718 (Nat.mul_le_mul_left _
      ((IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul s.IsMvpolyPolyCoeffNeZeroPred.2.2 κ.num.2.2.1)))))
  · obtain ⟨σ, e⟩ := polynomial_rings_eq_lem_90 _ φ
    have := (ar σ).1.trans hH
    simp only [← e, h_step_hyp_6698, norm_mul, norm_pow, Complex.norm_natCast]
    calc _ ≤ ((q₁ + q₂ + H : ℕ) : ℝ) * (q₁ + q₂ + H : ℕ) ^ k * ((q₁ + q₂ + H : ℕ) ^ 6 * (q₁ + q₂ + H : ℕ) ^ 4) := by
          gcongr
          exacts [this.trans (Nat.cast_le.2 (by omega)), by omega, by omega, by omega]
      _ = _ := by ring
  obtain ⟨l, rfl⟩ : ∃ l' : CoreArithmeticInjNs2, l'.1 = l := ⟨⟨l, Fact.out⟩, rfl⟩
  show ∏ φ : _ →+* ℂ, (τ.v l).ν (φ ξ) ≤ _
  have n1 : ∀ N : ℕ, (τ.v l).ν N ≤ 1 := fun N => (artin_galois_eq_lem_918 2).2.1 _ _ (isIntegral_natCast N)
  rw [Rat.cast_natCast, norm_mem_lem_4]
  split_ifs with hl
  · obtain ⟨S, hS, cS⟩ := s.fl.2.2.2.2.2.1 l (τ.v l)
    obtain ⟨-, -, -, abelianHeightsDef_526, -, rc, -⟩ := τ.pl l hl
    have A1 : (1 : ℝ) ≤ l.1 ^ τ.a l := one_le_pow₀ (sum_le_lem_8 l)
    have c1 : 0 < c := Module.finrank_pos.trans_le s.IsMvpolyPolyCoeffNeZeroPred.2.2
    refine card_le_of_mvpoly_poly_lem_20 _ _ s.IsMvpolyPolyCoeffNeZeroPred.2.2 hf S hS _ (τ.v l).ν.nonneg ξ A1 (ρ := max (τ.r l) (l.1 ^ τ.a l)⁻¹) (by positivity) ?_ fun σ => ?_
    · obtain e | e := max_choice (τ.r l) (l.1 ^ τ.a l)⁻¹ <;> rw [e]
      exacts [by rwa [← one_div, le_div_iff₀ (by positivity)],
        pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ A1) (by positivity)]
    have u : (τ.v l).ν (σ ξ) ≤ (τ.v l).ν (σ (IsMvpolyPolyMvpolyLePred2 κ j (a * a'⁻¹)) * q₁ ^ k) := by
      rw [h_step_hyp_6698, map_mul]; exact mul_le_of_le_one_right ((τ.v l).ν.nonneg _) (by exact_mod_cast n1 (q₁ ^ 6 * q₂ ^ 4))
    obtain ⟨u₁, tensorLiouvilleDef_56⟩ := hk j hj l hl σ
    exact ⟨u.trans (u₁.trans_eq (pow_mul' _ _ _)), fun nb => (tensorLiouvilleDef_56 fun ⟨ρ, p, e⟩ => nb ((cS ρ p).imp fun _ w =>
      ⟨w.1, fun z m => (e z m).trans (w.2 z m)⟩)).imp u.trans fun w e => u.trans (w e)⟩
  · refine prod_le_one₀ (fun _ _ => (τ.v l).ν.nonneg _) fun φ _ => ?_
    obtain ⟨σ, e⟩ := polynomial_rings_eq_lem_90 _ φ
    have mvpolyPolyIdealDef_138 : ∀ N : ℕ, 0 < N → 0 < (τ.v l).ν N := fun N p => (τ.v l).ν.pos (Nat.cast_ne_zero.2 p.ne')
    have u₁ := mvpolyPolyIdealDef_138 _ q0
    have tensorLiouvilleDef_56 := mvpolyPolyIdealDef_138 _ p0
    have h_step_hyp_56644 := fun j => matrix_linear_le_of_matrix_lem_40 σ artin_galois_eq_lem_918 (τ.v l).toVal (IsMvpolyPolyCoeffNeZeroPred.pr j).2.1 κ.num.1 q0
    have complexAnalyticDef_86 := matrix_linear_le_of_matrix_lem_40 σ artin_galois_eq_lem_918 (τ.v l).toVal κ.b.rat.2.2.1 dvd_rfl q0
    have h_step_hyp_49806 := matrix_linear_le_of_matrix_lem_40 σ artin_galois_eq_lem_918 (τ.v l).toVal κ.b.rat.2.2.2.1 dvd_rfl q0
    have matrix_linear_eq_lem_4104 := matrix_sum_le_lem_2 ((one_le_inv₀ u₁).2 (n1 _)) h_step_hyp_56644
    have G : ∀ a a', κ.SchemesCurvesNs116 q₂ a → κ.SchemesCurvesNs116 q₂ a' → MatrixLinearNs2280 (τ.v l).toVal (((τ.v l).ν q₂)⁻¹ * ((τ.v l).ν q₂)⁻¹) (polynomial_rings_eq_of_matrix_lem_166 (a * a'⁻¹).1) :=
      fun a a' p p' => by
        rw [← matrix_eq_lem_396 (τ.v l), map_mul, map_inv, matrix_norm_eq_lem_2]
        exact matrix_linear_eq_of_matrix_lem_1138 _ (((p.2.2 l).1 hl).1.mul ((p'.2.2 l).1 hl).2 (by positivity) (by positivity))
    have := norm_le_lem_310 ((((((((h_step_hyp_56644 j).mul h_step_hyp_49806 (by positivity) (by positivity)).mul (G a a' ta h_step_hyp_12992) (by positivity) (by positivity)).mul complexAnalyticDef_86
      (by positivity) (by positivity)).mul matrix_linear_eq_lem_4104 (by positivity) (by positivity)).mul h_step_hyp_49806 (by positivity) (by positivity)).mul
      (G a' a h_step_hyp_12992 ta) (by positivity) (by positivity)).mul complexAnalyticDef_86 (by positivity) (by positivity)) (by positivity)
    rw [← e, h_step_hyp_6698, mul_right_comm, map_mul, map_mul, IsMvpolyPolyMvpolyLePred2, matrix_linear_eq_of_matrix_lem_6, show (a * a'⁻¹)⁻¹ = a' * a⁻¹ by group]
    simp only [complex_analytic_eq_of_matrix_lem_20, matrix_eq_lem_348, matrixSumMatrixDef_20, matrix_sum_mem_lem_10, matrixLinearDef_806, map_mul, map_pow]
    refine mul_le_one₀ ((mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by field_simp)) (by positivity)
      (pow_le_one₀ u₁.le (n1 _))
end PureShimura.CoreArithmeticNs2568.MatrixLinearNs2200
