module
public import Proofs.ArtinGalois.VArtinGaloisIff

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace ArtinGaloisNs1868.V.MatrixLinearNs398

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [CoreArithmeticNs2252 K F] {t : F}
set_option linter.unusedSectionVars false

structure ConvexMeasureNs1422 (K : Type) {F : Type} [Field K] [Field F] [Algebra K F] (t : F) : Prop where
  tr : Transcendental K t

def IsMatrixLinearEqPred30 (f : F) (D : CoreArithmeticNs1746 K F) : Prop := ∀ v : CoreArithmeticNs226 K F, v.1 f = WithZero.exp (-D v)

def MatrixLinearNs504 (t : F) (H : CoreArithmeticNs1746 K F) : Prop := ∀ v : CoreArithmeticNs226 K F, WithZero.exp (H v) = max 1 (v.1 t)

theorem ConvexMeasureNs1422.fin (h : ConvexMeasureNs1422 K t) : FiniteDimensional K⟮t⟯ F := separable_exists_lem_6 h.tr

theorem ConvexMeasureNs1422.matrix_linear_eq_lem_7058 (_ : ConvexMeasureNs1422 K t) {u : F} (hu : Transcendental K u) : ConvexMeasureNs1422 K u := ⟨hu⟩

theorem ConvexMeasureNs1422.core_arithmetic_eq_lem_90 (h : ConvexMeasureNs1422 K t) : ConvexMeasureNs1422 K t⁻¹ := ⟨fun c => h.tr (IsAlgebraic.inv_iff.1 c)⟩

theorem ConvexMeasureNs1422.prime_spectrum_ideal_prop_lem (h : ConvexMeasureNs1422 K t) (a : K) : ∃ P : CoreArithmeticNs226 K F, P.1 (t - algebraMap K F a) < 1 :=
  V.prime_spectrum_ideal_prop_lem h.tr a

theorem ConvexMeasureNs1422.lead (_ : ConvexMeasureNs1422 K t) (D : CoreArithmeticNs1746 K F) (P : CoreArithmeticNs226 K F) : ∃ l : matrixDef_200 D →ₗ[K] K,
    (∀ f : matrixDef_200 D, l f = P.ev (f * P.u ^ (D P))) ∧
      ∀ f : matrixDef_200 D, l f = 0 ↔ (f : F) ∈ matrixDef_200 (D - IsConvexMeasureExistsPred2 P) := V.lead D P

theorem ConvexMeasureNs1422.schemes_curves_le_lem_178 (_ : ConvexMeasureNs1422 K t) (P : CoreArithmeticNs226 K F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (f - algebraMap K F (P.ev f)) < 1 := P.schemes_curves_le_lem_178 hf

open WithZero Polynomial

theorem witt_subspace_le_lem_98 {X : Type} {D : X →₀ ℤ} (h : 0 ≤ D) : 0 ≤ D.degree :=
  Finset.sum_nonneg fun x _ => h x

theorem propIndicator {X : Type} {p : (X →₀ ℤ) → Prop} (h₀ : p 0)
    (h₁ : ∀ E x, 0 ≤ E → p E → p (E + Finsupp.single x 1)) {D : X →₀ ℤ} (hD : 0 ≤ D) : p D := by
  classical
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (witt_subspace_le_lem_98 hD)
  induction N generalizing D with
  | zero =>
    rwa [show D = 0 from Finsupp.ext fun x => by_contra fun e =>
      e ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => hD x).1 hN x (Finsupp.mem_support_iff.2 e))]
  | succ N ih =>
    obtain ⟨x, hx⟩ : ∃ x, D x ≠ 0 := by
      by_contra! e
      rw [show D = 0 from Finsupp.ext e, map_zero] at hN
      omega
    have k : 0 ≤ D - Finsupp.single x 1 := fun y => by
      have : 0 ≤ D y := hD y
      by_cases e : y = x
      · subst e
        simp
        omega
      · simpa [e] using this
    rw [← sub_add_cancel D (Finsupp.single x 1)]
    exact h₁ _ _ k (ih k (by rw [map_sub, hN, Finsupp.degree_single]; omega))

theorem nat_deg_val_le_lem_2 (P : CoreArithmeticNs226 K F) (a : K) : P.1 (algebraMap K F a) ≤ 1 := by
  by_cases h : a = 0
  · simp [h]
  · exact (P.2.2 a h).le

theorem matrix_linear_exists_lem_416 (K : Type) {F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (f : F) :
    (∃ a, f = algebraMap K F a) ∨ Transcendental K f := by
  refine (em (IsAlgebraic K f)).imp (fun h => ?_) id
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one K f
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible h.isIntegral))
  exact ⟨a, ha.symm⟩

theorem mvpoly_poly_le_lem_140 (P : CoreArithmeticNs226 K F) {x : F} (h : P.1 x ≤ 1) (q : K[X]) : P.1 (aeval x q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine P.1.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (nat_deg_val_le_lem_2 P _) (pow_le_one' h _)

theorem sum_exists_lem_6 (S : Finset (CoreArithmeticNs226 K F)) {P Q : CoreArithmeticNs226 K F} (hQ : P ≠ Q) :
    ∃ b, P.1 b = 1 ∧ Q.1 b < 1 ∧ ∀ R ∈ S, R.1 b ≤ 1 := by
  classical
  obtain ⟨a, a1, a2⟩ : ∃ a, P.1 a ≤ 1 ∧ 1 < Q.1 a := by
    by_contra! e
    exact hQ (CoreArithmeticNs226.artin_galois_iff_lem_710 e)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((insert P S).image fun R => R.ev a)
  have linear_recurrence_eq_lem_486 : ∀ R : CoreArithmeticNs226 K F, 1 < R.1 a → 1 < R.1 (a - algebraMap K F c) := fun R e => by
    rwa [R.1.map_sub_eq_of_lt_left ((nat_deg_val_le_lem_2 R c).trans_lt e)]
  have linear_recurrence_eq_lem_500 : ∀ R ∈ insert P S, R.1 a ≤ 1 → R.1 (a - algebraMap K F c) = 1 := fun R hR e =>
    le_antisymm (R.1.map_sub_le e (nat_deg_val_le_lem_2 R c)) (not_lt.1 fun e' =>
      hc (Finset.mem_image.2 ⟨R, hR, R.mvpoly_poly_eq_lem_994 e'⟩))
  refine ⟨(a - algebraMap K F c)⁻¹, by rw [map_inv₀, linear_recurrence_eq_lem_500 P (by simp) a1, inv_one],
    by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (linear_recurrence_eq_lem_486 Q a2), fun R hR => ?_⟩
  rw [map_inv₀]
  refine inv_le_one_of_one_le₀ ?_
  rcases le_or_gt (R.1 a) 1 with e | e
  · exact (linear_recurrence_eq_lem_500 R (by simp [hR]) e).ge
  · exact (linear_recurrence_eq_lem_486 R e).le

theorem val_lt_of_irred_lem {x : ℤᵐ⁰} : x < 1 ↔ x ≤ exp (-1) := by
  by_cases h : x = 0
  · simp [h]
  · rw [← exp_log h, ← exp_zero, exp_lt_exp, exp_le_exp]
    omega

theorem approx (S : Finset (CoreArithmeticNs226 K F)) (P : CoreArithmeticNs226 K F) (n : CoreArithmeticNs226 K F → ℤ) :
    ∃ z, P.1 z = exp (n P) ∧ ∀ Q ∈ S, Q.1 z ≤ exp (n Q) := by
  classical
  have u0 : P.u ^ (-n P) ≠ 0 := zpow_ne_zero _ fun e => by simpa [e] using P.artin_galois_ne_zero_lem_570.1.symm
  have k : ∀ Q : CoreArithmeticNs226 K F, ∃ b, P.1 b = 1 ∧ Q.1 (P.u ^ (-n P) * b) ≤ exp (n Q) ∧ ∀ R ∈ S, R.1 b ≤ 1 := by
    intro Q
    by_cases e : P = Q
    · refine ⟨1, map_one _, ?_, fun R _ => (map_one _).le⟩
      rw [← e, mul_one, map_zpow₀, P.artin_galois_ne_zero_lem_570.1, ← exp_zsmul]
      simp
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := sum_exists_lem_6 S e
    refine ⟨b ^ (log (Q.1 (P.u ^ (-n P))) - n Q).toNat, by rw [map_pow, mvpoly_poly_eq_lem_1986, one_pow], ?_,
      fun R hR => by rw [map_pow]; exact pow_le_one' (polynomial_rings_eq_lem_3516 R hR) _⟩
    rw [map_mul, map_pow, ← exp_log ((map_ne_zero Q.1).2 u0), log_exp]
    refine (mul_le_mul_right (pow_le_pow_left' (val_lt_of_irred_lem.1 polynomial_rings_eq_lem_4406) _) _).trans ?_
    rw [← exp_nsmul, ← exp_add, exp_le_exp]
    simp only [smul_neg, nsmul_eq_mul, mul_one]
    omega
  choose b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 using k
  refine ⟨P.u ^ (-n P) * ∏ Q ∈ S, b Q, ?_, fun Q hQ => ?_⟩
  · rw [map_mul, map_prod, Finset.prod_eq_one fun Q _ => mvpoly_poly_eq_lem_1986 Q, map_zpow₀, P.artin_galois_ne_zero_lem_570.1, ← exp_zsmul]
    simp
  · rw [← Finset.mul_prod_erase _ _ hQ, ← mul_assoc, map_mul, map_prod]
    exact (mul_le_of_le_one_right' (Finset.prod_le_one' fun R _ => polynomial_rings_eq_lem_3516 R Q hQ)).trans (polynomial_rings_eq_lem_4406 Q)

theorem mvpolyPolyAbsDef (S : Finset (CoreArithmeticNs226 K F)) {E : CoreArithmeticNs1746 K F} (hE : 0 ≤ E) : E.support ⊆ S →
    ∃ (N : ℕ) (z : Fin N → F), E.degree = N ∧ (∀ i, ∀ Q ∈ S, Q.1 (z i) ≤ 1) ∧
      ∀ c : Fin N → K, (∀ Q ∈ S, Q.1 (∑ i, c i • z i) ≤ exp (-E Q)) → c = 0 := by
  refine propIndicator (p := fun E : CoreArithmeticNs1746 K F => E.support ⊆ S →
    ∃ (N : ℕ) (z : Fin N → F), E.degree = N ∧ (∀ i, ∀ Q ∈ S, Q.1 (z i) ≤ 1) ∧
      ∀ c : Fin N → K, (∀ Q ∈ S, Q.1 (∑ i, c i • z i) ≤ exp (-E Q)) → c = 0)
    (fun _ => ⟨0, 0, rfl, fun i => i.elim0, fun c _ => Subsingleton.elim _ _⟩)
    (fun E P hE ih hS => ?_) hE
  have le : ∀ Q, E Q ≤ (E + IsConvexMeasureExistsPred2 P) Q := fun Q => by
    simpa using (Finsupp.single_nonneg (a := 1) (i := P)).2 zero_le_one Q
  have PolynomialRingsNs1206 : ∀ Q, 0 ≤ E Q := hE
  have hP : P ∈ S := hS (Finsupp.mem_support_iff.2 (by have := PolynomialRingsNs1206 P; simp; omega))
  obtain ⟨N, z, e, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := ih fun Q hQ => hS (Finsupp.mem_support_iff.2 
    (((PolynomialRingsNs1206 Q).lt_of_ne' (Finsupp.mem_support_iff.1 hQ)).trans_le (le Q)).ne')
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := approx S P fun Q => -E Q
  refine ⟨N + 1, Fin.cons w z, by simp [e], fun i Q hQ => ?_, fun c hc => ?_⟩
  · refine Fin.cases ((complexAnalyticDef_38 Q hQ).trans ?_) (fun i => matrix_linear_mem_lem_1776 i Q hQ) i
    rw [← exp_zero, exp_le_exp]
    simpa using PolynomialRingsNs1206 Q
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hc
  have k := matrix_linear_ne_zero_lem_38 (fun i => c i.succ) fun Q hQ => by
    rw [← add_sub_cancel_left (c 0 • w) (∑ i : Fin N, c i.succ • z i)]
    refine Q.1.map_sub_le ((hc Q hQ).trans (exp_le_exp.2 (neg_le_neg (le Q)))) ?_
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (nat_deg_val_le_lem_2 Q _)).trans (complexAnalyticDef_38 Q hQ)
  have k' : ∀ i : Fin N, c i.succ = 0 := congrFun k
  funext i
  refine Fin.cases (by_contra fun c0 => ?_) k' i
  have := hc P hP
  simp only [k', zero_smul, Finset.sum_const_zero, add_zero] at this
  rw [Algebra.smul_def, map_mul, P.2.2 _ c0, one_mul, abelianHeightsDef_260, exp_le_exp] at this
  simp at this

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem witt_subspace_eq_zero_lem {x : F} (h : ConvexMeasureNs1422 K x) {E : CoreArithmeticNs1746 K F} (hE : 0 ≤ E)
    (hx : ∀ P ∈ E.support, P.1 x ≤ exp (-E P)) : E.degree ≤ finrank K⟮x⟯ F := by
  obtain ⟨N, z, e, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := mvpolyPolyAbsDef E.support hE le_rfl
  have x0 : x ≠ 0 := fun e => h.tr (e ▸ isAlgebraic_zero)
  have k : ∀ (n : ℕ) (q : Fin N → K[X]), (∀ i, (q i).natDegree ≤ n) →
      ∑ i, aeval x (q i) * z i = 0 → (∀ i, (q i).coeff 0 = 0) ∧
        ∑ i, aeval x (q i).divX * z i = 0 := fun n q _ hq => by
    have e1 : ∑ i, (q i).coeff 0 • z i + x * ∑ i, aeval x (q i).divX * z i = 0 := by
      rw [← hq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [← divX_mul_X_add (q i)]
      simp only [map_add, map_mul, aeval_X, aeval_C, Algebra.smul_def]
      ring
    have e2 := congrFun (matrix_linear_ne_zero_lem_38 (fun i => (q i).coeff 0) fun Q hQ => by
      rw [eq_neg_of_add_eq_zero_left e1, Valuation.map_neg, map_mul]
      refine (mul_le_of_le_one_right' (Q.1.map_sum_le fun i _ => ?_)).trans (hx Q hQ)
      rw [map_mul]
      refine mul_le_one' (mvpoly_poly_le_lem_140 Q ((hx Q hQ).trans ?_) _) (matrix_linear_mem_lem_1776 i Q hQ)
      rw [← exp_zero, exp_le_exp]
      simpa using hE Q)
    simp only [Pi.zero_apply] at e2
    simp only [e2, zero_smul, Finset.sum_const_zero, zero_add] at e1
    exact ⟨e2, (mul_eq_zero.1 e1).resolve_left x0⟩
  have k' : ∀ (n : ℕ) (q : Fin N → K[X]), (∀ i, (q i).natDegree ≤ n) →
      ∑ i, aeval x (q i) * z i = 0 → ∀ i, q i = 0 := fun n => by
    induction n with
    | zero => exact fun q h1 h2 i => by rw [eq_C_of_natDegree_le_zero (h1 i), (k 0 q h1 h2).1, C_0]
    | succ n ih =>
      intro q h1 h2 i
      obtain ⟨a, b⟩ := k _ q h1 h2
      rw [← divX_mul_X_add (q i), a, ih (fun i => (q i).divX) (fun i => by
        have := h1 i
        rw [natDegree_divX_eq_natDegree_tsub_one]
        omega) b i]
      simp
  have := h.fin
  have li : LinearIndependent (Algebra.adjoin K {x}) z := Fintype.linearIndependent_iff.2
    fun g hg i => by
      choose q hq using fun i => Algebra.adjoin_mem_exists_aeval K x (g i).2
      obtain ⟨n, hn⟩ := Finite.exists_le fun i => (q i).natDegree
      exact Subtype.ext (by rw [← hq, k' n q hn (by simp only [hq]; exact hg) i, map_zero]; rfl)
  rw [e, Nat.cast_le]
  simpa using ((LinearIndependent.iff_fractionRing (Algebra.adjoin K {x}) K⟮x⟯).1
    li).fintype_card_le_finrank

theorem deriv_abs_eq_zero_lem {x : F} (h : ConvexMeasureNs1422 K x) : {P : CoreArithmeticNs226 K F | P.1 x < 1}.Finite := by
  classical
  by_contra i
  obtain ⟨S, hS, c⟩ := Set.Infinite.exists_subset_card_eq i (finrank K⟮x⟯ F + 1)
  have e : ∀ P, (∑ Q ∈ S, IsConvexMeasureExistsPred2 Q) P = if P ∈ S then 1 else 0 := fun P => by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  have := witt_subspace_eq_zero_lem h (E := ∑ Q ∈ S, IsConvexMeasureExistsPred2 Q) (fun P => by rw [e]; split_ifs <;> simp) fun P hP => by
    rw [Finsupp.mem_support_iff, e] at hP
    rw [e]
    split_ifs at hP ⊢ with k
    · exact val_lt_of_irred_lem.1 (hS k)
    · exact (hP rfl).elim
  simp [c] at this

theorem mono_eq_lem_130 {f : F} {D : CoreArithmeticNs1746 K F} (h : IsMatrixLinearEqPred30 f D) : MatrixLinearNs504 f ((-D) ⊔ 0) := fun v => by
  rw [h v, ← exp_zero, Finsupp.sup_apply, max_comm]
  exact (Monotone.map_max fun _ _ => exp_le_exp.2)

theorem matrix_linear_ne_zero_lem_8 {f : F} {D : CoreArithmeticNs1746 K F} (h : IsMatrixLinearEqPred30 f D) : IsMatrixLinearEqPred30 f⁻¹ (-D) := fun v => by
  rw [map_inv₀, h v]
  simp

theorem polynomial_rings_exists_lem_832 (h : ConvexMeasureNs1422 K t) {f : F} {D : CoreArithmeticNs1746 K F} (hD : IsMatrixLinearEqPred30 f D) : f ≠ 0 := by
  rintro rfl
  obtain ⟨P, -⟩ := h.prime_spectrum_ideal_prop_lem 0
  simpa using (hD P).symm

theorem matrix_linear_eventually_lem_2 {x y : F} (h₁ : x ∈ K⟮y⟯) (h₂ : y ∈ K⟮x⟯) : finrank K⟮x⟯ F = finrank K⟮y⟯ F :=
  congrArg (fun K : IntermediateField K F => finrank K F)
    (le_antisymm (adjoin_simple_le_iff.2 h₁) (adjoin_simple_le_iff.2 h₂))

theorem abs_eq_lem_1464 (h : ConvexMeasureNs1422 K t) (P : CoreArithmeticNs226 K F) : matrixDef_200 (-IsConvexMeasureExistsPred2 P) = ⊥ := by
  refine eq_bot_iff.2 fun f hf => ?_
  rw [artin_galois_iff_lem_392] at hf
  rcases matrix_linear_exists_lem_416 K f with ⟨a, rfl⟩ | k
  · by_contra e
    have := hf P
    rw [P.2.2 a fun k => e (by simp [k]), ← exp_zero, exp_le_exp] at this
    simp at this
  · obtain ⟨Q, hQ⟩ := (h.matrix_linear_eq_lem_7058 k).core_arithmetic_eq_lem_90.prime_spectrum_ideal_prop_lem 0
    rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (zero_lt_iff.2
      ((map_ne_zero Q.1).2 fun e : f = 0 => k (e ▸ isAlgebraic_zero)))] at hQ
    refine (hQ.not_ge ((hf Q).trans ?_)).elim
    rw [← exp_zero, exp_le_exp]
    simpa using (Finsupp.single_nonneg (a := 1) (i := P)).2 zero_le_one Q

theorem matrix_linear_eq_lem_192 (h : ConvexMeasureNs1422 K t) (D : CoreArithmeticNs1746 K F) (P : CoreArithmeticNs226 K F) [FiniteDimensional K (matrixDef_200 (D - IsConvexMeasureExistsPred2 P))] :
    FiniteDimensional K (matrixDef_200 D) ∧ tensorLiouvilleDef_12 D ≤ tensorLiouvilleDef_12 (D - IsConvexMeasureExistsPred2 P) + 1 := by
  obtain ⟨l, -, hl⟩ := h.lead D P
  let e : LinearMap.ker l →ₗ[K] matrixDef_200 (D - IsConvexMeasureExistsPred2 P) :=
    ((matrixDef_200 D).subtype ∘ₗ (LinearMap.ker l).subtype).codRestrict _ fun f => (hl _).1 f.2
  have matrix_linear_eq_lem_2184 : Function.Injective e := fun f g k =>
    Subtype.ext (Subtype.ext (congrArg (fun x : matrixDef_200 (D - IsConvexMeasureExistsPred2 P) => (x : F)) k))
  have := Module.Finite.of_injective e matrix_linear_eq_lem_2184
  have := Module.Finite.equiv l.quotKerEquivRange.symm
  have : FiniteDimensional K (matrixDef_200 D) := Module.Finite.of_submodule_quotient (LinearMap.ker l)
  refine ⟨this, ?_⟩
  have h1 := l.finrank_range_add_finrank_ker
  have h2 := LinearMap.finrank_le_finrank_of_injective matrix_linear_eq_lem_2184
  have h3 := (LinearMap.range l).finrank_le
  rw [finrank_self] at h3
  unfold tensorLiouvilleDef_12
  omega

theorem IsAbsExistsPred4 (h : ConvexMeasureNs1422 K t) {E : CoreArithmeticNs1746 K F} (hE : 0 ≤ E) : ∀ D : CoreArithmeticNs1746 K F, FiniteDimensional K (matrixDef_200 (D - E)) →
    FiniteDimensional K (matrixDef_200 D) ∧ (tensorLiouvilleDef_12 D : ℤ) ≤ tensorLiouvilleDef_12 (D - E) + E.degree := by
  refine propIndicator (p := fun E : CoreArithmeticNs1746 K F => ∀ D : CoreArithmeticNs1746 K F, FiniteDimensional K (matrixDef_200 (D - E)) →
    FiniteDimensional K (matrixDef_200 D) ∧ (tensorLiouvilleDef_12 D : ℤ) ≤ tensorLiouvilleDef_12 (D - E) + E.degree)
    (fun D k => ⟨by rwa [sub_zero] at k, by simp⟩) (fun E P _ ih D k => ?_) hE
  rw [← sub_sub] at k ⊢
  obtain ⟨a, b⟩ := matrix_linear_eq_lem_192 h (D - E) P
  obtain ⟨c, d⟩ := ih D a
  refine ⟨c, ?_⟩
  rw [map_add, Finsupp.degree_single]
  simp only [IsConvexMeasureExistsPred2] at b
  omega

theorem mvpoly_poly_val_le_lem (h : Transcendental K t) {n : ℕ} {b : Fin n → F} (hb : LinearIndependent K⟮t⟯ b)
    (r : ℕ) : LinearIndependent K fun q : Fin r × Fin n => t ^ q.1.1 * b q.2 := by
  have l1 : LinearIndependent K fun k : ℕ => AdjoinSimple.gen K t ^ k :=
    .of_comp K⟮t⟯.val.toLinearMap (by
      have := (basisMonomials K).linearIndependent.map' (aeval t).toLinearMap
        (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 h))
      rw [show ⇑(aeval t).toLinearMap ∘ ⇑(basisMonomials K) = fun k => t ^ k from
        funext fun k => by simp [aeval_monomial]] at this
      exact this)
  exact linearIndependent_smul (l1.comp _ (Fin.val_injective (n := r))) hb

theorem card_le_of_matrix_lem_2 {ι : Type} [Fintype ι] {s : ι → F} (h : LinearIndependent K s) {D : CoreArithmeticNs1746 K F}
    [FiniteDimensional K (matrixDef_200 D)] (m : ∀ i, s i ∈ matrixDef_200 D) : Fintype.card ι ≤ tensorLiouvilleDef_12 D :=
  (LinearIndependent.of_comp (v := fun q => (⟨_, m q⟩ : matrixDef_200 D)) (matrixDef_200 D).subtype
    h).fintype_card_le_finrank

theorem ConvexMeasureNs1422.polynomial_rings_exists_of_ideal_prime_lem_8 (h : ConvexMeasureNs1422 K t) {f : F} (hf : f ≠ 0) : ∃ D : CoreArithmeticNs1746 K F, IsMatrixLinearEqPred30 f D := by
  have k : (Function.support fun v : CoreArithmeticNs226 K F => -log (v.1 f)).Finite := by
    rcases matrix_linear_exists_lem_416 K f with ⟨a, rfl⟩ | k
    · refine Set.finite_empty.subset fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176 ?_
      simp [v.2.2 a fun e => hf (by simp [e])]
    · refine ((deriv_abs_eq_zero_lem (h.matrix_linear_eq_lem_7058 k)).union (deriv_abs_eq_zero_lem (h.matrix_linear_eq_lem_7058 k).core_arithmetic_eq_lem_90)).subset fun v core_arithmetic_eq_lem_15176 => ?_
      have : v.1 f ≠ 1 := fun e => core_arithmetic_eq_lem_15176 (by simp [e])
      refine this.lt_or_gt.imp id fun e => ?_
      show v.1 f⁻¹ < 1
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ e
  refine ⟨Finsupp.ofSupportFinite _ k, fun v => ?_⟩
  rw [Finsupp.ofSupportFinite_coe, neg_neg, exp_log ((map_ne_zero v.1).2 hf)]

theorem MatrixLinearNs504.tensor_liouville_le_lem_6 {H : CoreArithmeticNs1746 K F} (hH : MatrixLinearNs504 t H) : 0 ≤ H := fun v =>
  exp_le_exp.1 ((le_max_left _ _).trans (hH v).ge)

theorem ConvexMeasureNs1422.matrix_linear_eq_lem_48 (h : ConvexMeasureNs1422 K t) (D : CoreArithmeticNs1746 K F) : FiniteDimensional K (matrixDef_200 D) := by
  obtain ⟨P, -⟩ := h.prime_spectrum_ideal_prop_lem 0
  refine (IsAbsExistsPred4 h (E := (D + IsConvexMeasureExistsPred2 P) ⊔ 0) le_sup_right D ?_).1
  have : matrixDef_200 (D - (D + IsConvexMeasureExistsPred2 P) ⊔ 0) ≤ ⊥ := abs_eq_lem_1464 h P ▸ artin_galois_le_lem_3462 (by
    rw [sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le]
    exact le_sup_left)
  rw [le_bot_iff.1 this]
  infer_instance

theorem ConvexMeasureNs1422.deg_le_lem_40 (h : ConvexMeasureNs1422 K t) (D : CoreArithmeticNs1746 K F) {E : CoreArithmeticNs1746 K F} (hE : 0 ≤ E) :
    (tensorLiouvilleDef_12 D : ℤ) ≤ tensorLiouvilleDef_12 (D - E) + E.degree := (IsAbsExistsPred4 h hE D (h.matrix_linear_eq_lem_48 _)).2

theorem ConvexMeasureNs1422.matrix_linear_le_lem_1152 (h : ConvexMeasureNs1422 K t) (D : CoreArithmeticNs1746 K F) (P : CoreArithmeticNs226 K F) :
    tensorLiouvilleDef_12 (D - IsConvexMeasureExistsPred2 P) ≤ tensorLiouvilleDef_12 D ∧ tensorLiouvilleDef_12 D ≤ tensorLiouvilleDef_12 (D - IsConvexMeasureExistsPred2 P) + 1 := by
  have := h.matrix_linear_eq_lem_48 D
  have := h.matrix_linear_eq_lem_48 (D - IsConvexMeasureExistsPred2 P)
  exact ⟨Submodule.finrank_mono (artin_galois_le_lem_3462 (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one))),
    (matrix_linear_eq_lem_192 h D P).2⟩

theorem ConvexMeasureNs1422.finrank_deg_eq_lem_2 (h : ConvexMeasureNs1422 K t) {H : CoreArithmeticNs1746 K F} (hH : MatrixLinearNs504 t H) :
    H.degree = finrank K⟮t⟯ F := by
  classical
  have := h.fin
  refine le_antisymm ?_ ?_
  · rw [← matrix_linear_eventually_lem_2 (inv_mem (mem_adjoin_simple_self K t))
      (by simpa using inv_mem (mem_adjoin_simple_self K t⁻¹))]
    refine witt_subspace_eq_zero_lem h.core_arithmetic_eq_lem_90 hH.tensor_liouville_le_lem_6 fun P hP => ?_
    rcases max_choice 1 (P.1 t) with e | e
    · exact (Finsupp.mem_support_iff.1 hP (exp_eq_one.1 ((hH P).trans e))).elim
    · rw [map_inv₀, exp_neg, hH P, e]
  let b := finBasis K⟮t⟯ F
  choose D hD using fun i => h.polynomial_rings_exists_of_ideal_prime_lem_8 (b.ne_zero i)
  obtain ⟨C, C0, hC⟩ : ∃ C : CoreArithmeticNs1746 K F, 0 ≤ C ∧ ∀ i, b i ∈ matrixDef_200 C :=
    ⟨∑ i, -D i ⊔ 0, Finset.sum_nonneg fun _ _ => le_sup_right, fun i => artin_galois_le_lem_3462
      (le_sup_left.trans (Finset.single_le_sum (f := fun i => -D i ⊔ 0)
        (fun _ _ => le_sup_right) (Finset.mem_univ i))) (artin_galois_iff_lem_392.2 fun v => (hD i v).le)⟩
  obtain ⟨P, -⟩ := h.prime_spectrum_ideal_prop_lem 0
  have key : ∀ r : ℕ, ((r + 1) * finrank K⟮t⟯ F : ℤ) ≤ r * H.degree + C.degree + 1 := fun r => by
    have := h.matrix_linear_eq_lem_48 (r • H + C)
    have core_arithmetic_le_lem_1308 := card_le_of_matrix_lem_2 (mvpoly_poly_val_le_lem h.tr b.linearIndependent (r + 1)) (D := r • H + C) fun q =>
      artin_galois_mem_lem_690 (artin_galois_iff_lem_392.2 fun v => by
        rw [map_pow, Finsupp.smul_apply, exp_nsmul, hH v]
        exact (pow_le_pow_left' (le_max_right _ _) _).trans
          (pow_le_pow_right' (le_max_left _ _) (Nat.lt_succ_iff.1 q.1.2))) (hC _)
    have core_arithmetic_le_lem_2090 := h.deg_le_lem_40 (r • H + C) (E := r • H + C + IsConvexMeasureExistsPred2 P)
      (add_nonneg (add_nonneg (nsmul_nonneg hH.tensor_liouville_le_lem_6 r) C0) (Finsupp.single_nonneg.2 zero_le_one))
    rw [sub_add_cancel_left, tensorLiouvilleDef_12.eq_1 (-_), abs_eq_lem_1464 h P] at core_arithmetic_le_lem_2090
    simp only [Fintype.card_prod, Fintype.card_fin] at core_arithmetic_le_lem_1308
    simp only [finrank_bot, map_add, map_nsmul, Finsupp.degree_single, nsmul_eq_mul] at core_arithmetic_le_lem_2090
    zify at core_arithmetic_le_lem_1308
    omega
  by_contra! e
  have linear_recurrence_eq_lem_486 := key (C.degree + 1).toNat
  have linear_recurrence_eq_lem_500 := witt_subspace_le_lem_98 C0
  have linear_recurrence_eq_lem_320 := witt_subspace_le_lem_98 hH.tensor_liouville_le_lem_6
  rw [Int.toNat_of_nonneg (by omega)] at linear_recurrence_eq_lem_486
  have linear_recurrence_eq_lem_844 := mul_le_mul_of_nonneg_left (Int.add_one_le_iff.2 e) (by omega : 0 ≤ C.degree + 1 + 1)
  linarith

theorem ConvexMeasureNs1422.deg_abs_eq_zero_lem_2 (h : ConvexMeasureNs1422 K t) {f : F} {D : CoreArithmeticNs1746 K F} (hD : IsMatrixLinearEqPred30 f D) : D.degree = 0 := by
  rcases matrix_linear_exists_lem_416 K f with ⟨a, rfl⟩ | k
  · rw [show D = 0 from Finsupp.ext fun v => by
      simpa [v.2.2 a fun e => polynomial_rings_exists_lem_832 h hD (by simp [e])] using (hD v).symm, map_zero]
  have h1 := (h.matrix_linear_eq_lem_7058 k).finrank_deg_eq_lem_2 (mono_eq_lem_130 hD)
  have h2 := (h.matrix_linear_eq_lem_7058 k).core_arithmetic_eq_lem_90.finrank_deg_eq_lem_2 (mono_eq_lem_130 (matrix_linear_ne_zero_lem_8 hD))
  rw [matrix_linear_eventually_lem_2 (inv_mem (mem_adjoin_simple_self K f))
    (by simpa using inv_mem (mem_adjoin_simple_self K f⁻¹)), ← h1] at h2
  rw [show D = - -D ⊔ 0 - -D ⊔ 0 from Finsupp.ext fun v => by simp, map_sub, h2, sub_self]

theorem ConvexMeasureNs1422.matrix_linear_eq_of_deg_lem_10 (h : ConvexMeasureNs1422 K t) {D : CoreArithmeticNs1746 K F} (hD : D.degree < 0) : matrixDef_200 D = ⊥ := by
  refine eq_bot_iff.2 fun f hf => by_contra fun e => ?_
  obtain ⟨E, hE⟩ := h.polynomial_rings_exists_of_ideal_prime_lem_8 (f := f) e
  have := witt_subspace_le_lem_98 (D := D + E) fun v => by
    have := artin_galois_iff_lem_392.1 hf v
    rw [hE v, exp_le_exp] at this
    simp
    omega
  rw [map_add, h.deg_abs_eq_zero_lem_2 hE] at this
  omega

theorem ConvexMeasureNs1422.deg_le_lem_12 (h : ConvexMeasureNs1422 K t) {D : CoreArithmeticNs1746 K F} (hD : -1 ≤ D.degree) : (tensorLiouvilleDef_12 D : ℤ) ≤ D.degree + 1 := by
  obtain ⟨P, -⟩ := h.prime_spectrum_ideal_prop_lem 0
  have := h.deg_le_lem_40 D (E := Finsupp.single P (D.degree + 1))
    (Finsupp.single_nonneg.2 (by omega))
  rw [tensorLiouvilleDef_12.eq_1 (D - _), h.matrix_linear_eq_of_deg_lem_10 (by simp)] at this
  simpa using this

theorem matrix_linear_eq_lem_7508 {f : F} (hf : f ≠ 0) {D : CoreArithmeticNs1746 K F} (hD : IsMatrixLinearEqPred30 f D) (E : CoreArithmeticNs1746 K F) :
    matrixDef_200 (E - D) = (matrixDef_200 E).map (LinearMap.mulLeft K f) := by
  ext g
  refine ⟨fun h => ⟨f⁻¹ * g, ?_, mul_inv_cancel_left₀ hf g⟩, ?_⟩
  · simpa using artin_galois_mem_lem_690 (artin_galois_iff_lem_392.2 fun v => (matrix_linear_ne_zero_lem_8 hD v).le : f⁻¹ ∈ matrixDef_200 (- -D)) h
  · rintro ⟨g, h, rfl⟩
    rw [sub_eq_neg_add]
    exact artin_galois_mem_lem_690 (artin_galois_iff_lem_392.2 fun v => (hD v).le) h

theorem sum_eq_of_deg_lem {X : Type} {D : X →₀ ℤ} (hD : 0 ≤ D) {N : ℕ} (hN : D.degree = N) :
    ∃ y : Fin N → X, D = ∑ j, Finsupp.single (y j) 1 := by
  obtain ⟨M, y, rfl⟩ : ∃ (M : ℕ) (y : Fin M → X), D = ∑ j, Finsupp.single (y j) 1 :=
    propIndicator (p := fun D : X →₀ ℤ => ∃ (M : ℕ) (y : Fin M → X), D = ∑ j, Finsupp.single (y j) 1)
      ⟨0, Fin.elim0, rfl⟩ (fun E P _ ⟨M, y, e⟩ =>
        ⟨M + 1, Fin.cons P y, by simp [Fin.sum_univ_succ, e, add_comm]⟩) hD
  obtain rfl : M = N := by simpa using hN
  exact ⟨y, rfl⟩

theorem abs_mem_lem_152 (h : ConvexMeasureNs1422 K t) (a : K) : ConvexMeasureNs1422 K (t - algebraMap K F a) :=
  h.matrix_linear_eq_lem_7058 fun e => h.tr (by simpa using e.add (isAlgebraic_algebraMap a))

theorem ConvexMeasureNs1422.abs_eq_lem_320 (h : ConvexMeasureNs1422 K t) {S : Set K} (hS : S.Finite) :
    {P : CoreArithmeticNs226 K F | P.ev t ∈ S}.Finite := by
  refine ((deriv_abs_eq_zero_lem h.core_arithmetic_eq_lem_90).union (hS.biUnion fun a _ => deriv_abs_eq_zero_lem (abs_mem_lem_152 h a))).subset
    fun P hP => ?_
  rcases lt_or_ge 1 (P.1 t) with e | e
  · refine Or.inl (?_ : P.1 t⁻¹ < 1)
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ e
  · exact Or.inr (Set.mem_biUnion hP (h.schemes_curves_le_lem_178 P e))

end ArtinGaloisNs1868.V.MatrixLinearNs398

end
