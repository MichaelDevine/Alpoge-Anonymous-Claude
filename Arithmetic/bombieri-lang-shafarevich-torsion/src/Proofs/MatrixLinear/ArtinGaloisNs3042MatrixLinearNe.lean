import Proofs.MatrixLinear.ArtinGaloisNs3042AbelianHeightsNs314
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial IntermediateField PolynomialRingsNs
noncomputable section

namespace MatrixLinearNs2
section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]
theorem matrix_linear_ne_zero_lem_626 (D : Derivation k Ω Ω) (x y : Ω) (hy : y ≠ 0) : D (x / y) = D x / y - x / y * (D y / y) := by
  rw [D.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem matrix_linear_eq_lem_9812 (D : Derivation k Ω Ω) (g y : Ω) (hy : y ≠ 0) (m : ℤ) :
    D g / y ^ (m - 1) = y * D (g / y ^ m) + m * D y * (g / y ^ m) := by
  have h' := zpow_ne_zero m hy
  rw [matrix_linear_ne_zero_lem_626 _ _ _ h', Derivation.leibniz_zpow, zpow_sub_one₀ hy, zsmul_eq_mul, smul_eq_mul]
  generalize y ^ m = p at h' ⊢
  field_simp
  ring
theorem artin_galois_iff_lem_806 (y : ι → Ω) (z : Ω) : IsIntegral (Algebra.adjoin k (Set.range y)) z ↔
    ∃ p : Polynomial (MvPolynomial ι k), p.Monic ∧ p.eval₂ (aeval y : MvPolynomial ι k →ₐ[k] Ω).toRingHom z = 0 := by
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial ι k →+* Algebra.adjoin k (Set.range y),
      (algebraMap _ Ω).comp f = (aeval y : MvPolynomial ι k →ₐ[k] Ω).toRingHom :=
    ⟨(aeval y : MvPolynomial ι k →ₐ[k] Ω).toRingHom.codRestrict (Algebra.adjoin k (Set.range y)) fun P => by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨P, rfl⟩, RingHom.ext fun _ => rfl⟩
  have hs : Function.Surjective f := fun x => by
    obtain ⟨P, hP⟩ : ∃ P : MvPolynomial ι k, aeval y P = (x : Ω) := by
      have := x.2
      rw [← SetLike.mem_coe, Algebra.adjoin_range_eq_range_aeval (R := k) y |> congrArg SetLike.coe] at this
      exact this
    exact ⟨P, Subtype.ext ((RingHom.congr_fun hf P).trans hP)⟩
  rw [← hf]
  refine ⟨fun ⟨q, hq, h0⟩ => ?_, fun ⟨p, hp, h0⟩ => ⟨p.map f, hp.map f, by rwa [Polynomial.eval₂_map]⟩⟩
  obtain ⟨p, rfl, -, hp⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.mem_lifts q).2 (Polynomial.map_surjective f hs q)) hq
  exact ⟨p, hp, by rwa [Polynomial.eval₂_map] at h0⟩
theorem matrix_linear_mem_lem_874 {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω} (hy : ∀ i, y i ∈ O) {g : Ω}
    (h : IsIntegral (Algebra.adjoin k (Set.range y)) g) : g ∈ O := by
  have hR : ∀ r ∈ Algebra.adjoin k (Set.range y), r ∈ O := fun r hr => by
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hy i
    | algebraMap c => exact hO c
    | add x z _ _ h1 h2 => exact add_mem h1 h2
    | mul x z _ _ h1 h2 => exact mul_mem h1 h2
  have h' : IsIntegral O ((RingHom.id Ω) g) :=
    h.map_of_comp_eq ((algebraMap (Algebra.adjoin k (Set.range y)) Ω).codRestrict O fun r => hR r r.2) (RingHom.id Ω)
      (RingHom.ext fun _ => rfl)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 h'
  exact (show (z : Ω) = g from hz) ▸ z.2
theorem mvpoly_poly_exists_lem_128 (w : ι → Ω) {g : Ω} (h : g ∈ adjoin k (linear_recurrence_le_lem w)) : ∃ (m : ℕ) (P Q : MvPolynomial ι k),
    P.IsHomogeneous m ∧ Q.IsHomogeneous m ∧ aeval w Q ≠ 0 ∧ g = aeval w P / aeval w Q := by
  have key : ∀ (m : ℕ) (P Q : MvPolynomial ι k), P.IsHomogeneous m → Q.IsHomogeneous m →
      ∃ (m' : ℕ) (P' Q' : MvPolynomial ι k), P'.IsHomogeneous m' ∧ Q'.IsHomogeneous m' ∧ aeval w Q' ≠ 0 ∧
        aeval w P / aeval w Q = aeval w P' / aeval w Q' := fun m P Q hP hQ => by
    by_cases h0 : aeval w Q = 0
    · exact ⟨0, 0, 1, isHomogeneous_zero _ _ _, isHomogeneous_one _ _, by simp, by simp [h0]⟩
    · exact ⟨m, P, Q, hP, hQ, h0, rfl⟩
  induction h using adjoin_induction with
  | mem x hx =>
    obtain ⟨i, j, rfl⟩ := hx
    simpa only [aeval_X] using key 1 (X i) (X j) (isHomogeneous_X _ _) (isHomogeneous_X _ _)
  | algebraMap c => exact ⟨0, C c, 1, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, P, Q, hP, hQ, h0, rfl⟩ := hx
    obtain ⟨m', P', Q', hP', hQ', h_deriv_hyp_28, rfl⟩ := hy
    refine ⟨m + m', P * Q' + Q * P', Q * Q', (hP.mul hQ').add (hQ.mul hP'), hQ.mul hQ', by simp [h0, h_deriv_hyp_28], ?_⟩
    rw [div_add_div _ _ h0 h_deriv_hyp_28, map_add, map_mul, map_mul, map_mul]
  | inv x _ hx =>
    obtain ⟨m, P, Q, hP, hQ, h0, rfl⟩ := hx
    rw [inv_div]
    exact key m Q P hQ hP
  | mul x y _ _ hx hy =>
    obtain ⟨m, P, Q, hP, hQ, h0, rfl⟩ := hx
    obtain ⟨m', P', Q', hP', hQ', h_deriv_hyp_28, rfl⟩ := hy
    refine ⟨m + m', P * P', Q * Q', hP.mul hP', hQ.mul hQ', by simp [h0, h_deriv_hyp_28], ?_⟩
    rw [div_mul_div_comm, map_mul, map_mul]
end
end MatrixLinearNs2

section
variable {k Ω : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] {n t : ℕ}
structure Cone (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (t : ℕ) where
  s : Fin (t + 1) → Ω
  D : Fin (t + 1) → Derivation k Ω Ω
  dual : ∀ a b, D a (s b) = if a = b then 1 else 0
  E : IntermediateField k Ω
  witt_subspace_le_of_padic_norm_prime_lem : linear_recurrence_le_lem s ⊆ E
  alg : ∀ a ∈ E, IsAlgebraic (adjoin k (linear_recurrence_le_lem s)) a

namespace Cone
variable (c : Cone k Ω t)
def complex_analytic_eq_lem_4 (a : Fin (t + 1)) (b : Fin t) : Derivation k Ω Ω := c.s a • c.D (a.succAbove b)
theorem artin_galois_ne_zero_lem_200 (a) : c.s a ≠ 0 := fun e => by simpa [e] using c.dual a a
theorem matrix_linear_mem_lem_2574 (a) (b : Fin t) (x : Ω) : c.complex_analytic_eq_lem_4 a b x = c.s a * c.D (a.succAbove b) x := rfl
theorem matrix_linear_mem_lem_1694 (a b) : c.s a / c.s b ∈ c.E := c.witt_subspace_le_of_padic_norm_prime_lem ⟨a, b, rfl⟩
theorem sum_exists_lem_248 (a b) : c.D a (c.s b) ∈ c.E := by
  rw [c.dual]
  split_ifs
  exacts [one_mem _, zero_mem _]
theorem mvpoly_poly_eq_lem_1878 : ∃ norm_sum_le_lem_4 : Derivation k Ω Ω, (∀ x, norm_sum_le_lem_4 x = ∑ b, c.s b * c.D b x) ∧ ∀ a, norm_sum_le_lem_4 (c.s a) = c.s a := by
  have : ∀ (x : Ω) (T : Finset (Fin (t + 1))), (∑ b ∈ T, c.s b • c.D b) x = ∑ b ∈ T, c.s b * c.D b x := fun x T => by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T h ih =>
      rw [Finset.sum_insert h, Finset.sum_insert h, Derivation.add_apply, ih]
      rfl
  exact ⟨_, fun x => this x _, fun a => by rw [this]; simp [c.dual]⟩
theorem matrix_linear_mem_lem_376 {g : Ω} {m : ℤ} {a} (h : g / c.s a ^ m ∈ c.E) (b) : g / c.s b ^ m ∈ c.E := by
  have := mul_mem h (zpow_mem (c.matrix_linear_mem_lem_1694 a b) m)
  rwa [div_zpow, div_mul_div_cancel₀ (zpow_ne_zero m (c.artin_galois_ne_zero_lem_200 a))] at this
theorem matrix_linear_eq_lem_7892 (g : Ω) (m : ℤ) (l : List (Fin (t + 1))) (a b) :
    deriv_sum_eq_of_coeff_lem c.D (b :: l) g / c.s a ^ (m - (b :: l).length) = c.s a * c.D b (deriv_sum_eq_of_coeff_lem c.D l g / c.s a ^ (m - l.length)) +
      ((m - l.length : ℤ) : Ω) * c.D b (c.s a) * (deriv_sum_eq_of_coeff_lem c.D l g / c.s a ^ (m - l.length)) := by
  rw [List.length_cons, Nat.cast_succ, ← sub_sub]
  exact MatrixLinearNs2.matrix_linear_eq_lem_9812 _ _ _ (c.artin_galois_ne_zero_lem_200 a) _
theorem matrix_linear_eq_lem_12810 (a) (b b' : Fin t) : c.complex_analytic_eq_lem_4 a b (c.s (a.succAbove b') / c.s a) = if b = b' then 1 else 0 := by
  have := c.artin_galois_ne_zero_lem_200 a
  rw [matrix_linear_mem_lem_2574, MatrixLinearNs2.matrix_linear_ne_zero_lem_626 _ _ _ this, c.dual, c.dual, if_neg (Fin.succAbove_ne a b)]
  by_cases h : b = b' <;> simp [h, this, Fin.succAbove_right_inj]
theorem schemes_curves_eq_lem_248 {x : Ω} (hx : x ∈ c.E) : (∀ a b, c.s a * c.D b x ∈ c.E) ∧ ∑ b, c.s b * c.D b x = 0 := by
  have h1 : ∀ z, z ∈ (1 : Submodule c.E Ω) ↔ z ∈ c.E := fun z =>
    Submodule.mem_one.trans ⟨fun ⟨y, e⟩ => e ▸ y.2, fun h => ⟨⟨z, h⟩, rfl⟩⟩
  obtain ⟨norm_sum_le_lem_4, e1, e2⟩ := c.mvpoly_poly_eq_lem_1878
  refine ⟨fun a b => (h1 _).1 (artin_galois_mem_lem_154 (c.s a • c.D b) (linear_recurrence_le_lem c.s) c.E c.witt_subspace_le_of_padic_norm_prime_lem 1 ?_ hx (c.alg x hx)), ?_⟩
  · rintro _ ⟨i, j, rfl⟩
    rw [h1, MatrixLinearNs2.matrix_linear_ne_zero_lem_626 _ _ _ (c.artin_galois_ne_zero_lem_200 j), Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_right_comm, mul_div_right_comm]
    exact sub_mem (mul_mem (c.matrix_linear_mem_lem_1694 _ _) (c.sum_exists_lem_248 _ _))
      (mul_mem (c.matrix_linear_mem_lem_1694 _ _) (mul_mem (c.matrix_linear_mem_lem_1694 _ _) (c.sum_exists_lem_248 _ _)))
  · rw [← e1]
    refine (Submodule.mem_bot c.E).1 (artin_galois_mem_lem_154 norm_sum_le_lem_4 (linear_recurrence_le_lem c.s) c.E c.witt_subspace_le_of_padic_norm_prime_lem ⊥ ?_ hx (c.alg x hx))
    rintro _ ⟨i, j, rfl⟩
    rw [MatrixLinearNs2.matrix_linear_ne_zero_lem_626 _ _ _ (c.artin_galois_ne_zero_lem_200 j), e2, e2, div_self (c.artin_galois_ne_zero_lem_200 j), mul_one, sub_self]
    exact zero_mem _
theorem abs_mem_lem_228 {g : Ω} {m : ℤ} (h : g / c.s 0 ^ m ∈ c.E) (l) (a) : deriv_sum_eq_of_coeff_lem c.D l g / c.s a ^ (m - l.length) ∈ c.E := by
  induction l with
  | nil =>
    rw [List.length_nil, Nat.cast_zero, sub_zero]
    exact c.matrix_linear_mem_lem_376 h a
  | cons b l ih =>
    rw [matrix_linear_eq_lem_7892]
    exact add_mem ((c.schemes_curves_eq_lem_248 ih).1 a b) (mul_mem (mul_mem (intCast_mem _ _) (c.sum_exists_lem_248 _ _)) ih)
theorem matrix_linear_eq_lem_2222 {u : Fin t → Ω} (hu : ∀ i, u i ∈ c.E) (a) :
    IsInfPlaceFinPlaceExistsPred4 (c.complex_analytic_eq_lem_4 a) u = (-1) ^ (a : ℕ) * (IsInfPlaceFinPlaceExistsPred4 (c.complex_analytic_eq_lem_4 0) u * (c.s a / c.s 0) ^ (t + 1)) := by
  obtain ⟨A, PolynomialRingsNs498, A1⟩ : ∃ A : Matrix (Fin (t + 1)) (Fin (t + 1)) Ω,
      (∀ b, A b 0 = (if b = 0 then c.s a else 0) - if b = a then c.s 0 else 0) ∧ ∀ b i, A b i.succ = c.D b (u i) / u i :=
    ⟨Matrix.of fun b => Fin.cons ((if b = 0 then c.s a else 0) - if b = a then c.s 0 else 0) fun i => c.D b (u i) / u i,
      fun _ => rfl, fun _ _ => rfl⟩
  have h1 : ∀ b, IsInfPlaceFinPlaceExistsPred4 (c.complex_analytic_eq_lem_4 b) u = c.s b ^ t * (A.submatrix b.succAbove Fin.succ).det := fun b => by
    have : (Matrix.of fun a i => c.complex_analytic_eq_lem_4 b a (u i) / u i) = c.s b • A.submatrix b.succAbove Fin.succ := by
      ext a i
      simp [A1, matrix_linear_mem_lem_2574, mul_div_assoc]
    rw [IsInfPlaceFinPlaceExistsPred4, this, Matrix.det_smul, Fintype.card_fin]
  have h2 : A.det = 0 := by
    refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨c.s, fun e => c.artin_galois_ne_zero_lem_200 0 (congrFun e 0), funext fun j => ?_⟩
    show ∑ b, c.s b * A b j = 0
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [PolynomialRingsNs498, mul_sub, Finset.sum_sub_distrib, mul_comm]
    · simp only [A1, ← mul_div_assoc]
      rw [← Finset.sum_div, (c.schemes_curves_eq_lem_248 (hu i)).2, zero_div]
  rw [Matrix.det_succ_column_zero] at h2
  simp only [PolynomialRingsNs498, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Fin.val_zero, pow_zero, one_mul, sub_eq_zero] at h2
  have h0 := c.artin_galois_ne_zero_lem_200 0
  have h3 : ∀ Δ : Ω, c.s 0 ^ t * Δ * (c.s a / c.s 0) ^ (t + 1) = c.s a ^ t * (c.s a * Δ) / c.s 0 := fun Δ => by
    rw [div_pow, pow_succ, pow_succ]
    field_simp
  rw [h1, h1, h3, h2]
  rcases neg_one_pow_eq_or Ω (a : ℕ) with e | e <;> rw [e] <;> field_simp
theorem artin_galois_mem_lem_808 {g : Ω} {m : ℤ} (h : g / c.s 0 ^ m ∈ c.E) (hg : IsIntegral (Algebra.adjoin k (Set.range c.s)) g) (a) :
    IsIntegral (Algebra.adjoin k (Set.range fun b => c.s b / c.s a)) (g / c.s a ^ m) := by
  obtain ⟨norm_sum_le_lem_4, e1, e2⟩ := c.mvpoly_poly_eq_lem_1878
  have ht : Transcendental c.E (c.s a) := fun h' => c.artin_galois_ne_zero_lem_200 a <| (e2 a).symm.trans <| (Submodule.mem_bot _).1 <|
    artin_galois_mem_lem_154 norm_sum_le_lem_4 (c.E : Set Ω) ⊤ (Set.subset_univ _) ⊥ (fun x hx => by rw [e1, (c.schemes_curves_eq_lem_248 hx).2]; exact zero_mem _) mem_top
      (by rwa [adjoin_self])
  have h1 : IsIntegral (Algebra.adjoin k (Set.range c.s)) (g / c.s a ^ m * c.s a ^ m.toNat) := by
    have e : g / c.s a ^ m * c.s a ^ m.toNat = g * c.s a ^ (-m).toNat := by
      rw [← zpow_natCast, ← zpow_natCast, div_mul_eq_mul_div, mul_div_assoc, ← zpow_sub₀ (c.artin_galois_ne_zero_lem_200 a)]
      congr 2
      omega
    rw [e]
    exact hg.mul (IsIntegral.pow (isIntegral_algebraMap (R := Algebra.adjoin k (Set.range c.s))
      (x := ⟨c.s a, Algebra.subset_adjoin ⟨a, rfl⟩⟩)) _)
  obtain ⟨p, hp, h0⟩ := (MatrixLinearNs2.artin_galois_iff_lem_806 _ _).1 h1
  refine (MatrixLinearNs2.artin_galois_iff_lem_806 _ _).2 ⟨p, hp, ?_⟩
  obtain ⟨q, hq⟩ : ∃ q : Polynomial c.E, ∀ w : Ω, Polynomial.aeval w q = p.eval₂
      (aeval fun b => c.s b / c.s a * w : MvPolynomial (Fin (t + 1)) k →ₐ[k] Ω).toRingHom (g / c.s a ^ m * w ^ m.toNat) := by
    refine ⟨p.eval₂ (aeval fun b => Polynomial.C (⟨_, c.matrix_linear_mem_lem_1694 b a⟩ : c.E) * Polynomial.X :
      MvPolynomial (Fin (t + 1)) k →ₐ[k] Polynomial c.E).toRingHom
        (Polynomial.C (⟨_, c.matrix_linear_mem_lem_376 h a⟩ : c.E) * Polynomial.X ^ m.toNat), fun w => ?_⟩
    have e : ((Polynomial.aeval w : Polynomial c.E →ₐ[c.E] Ω).restrictScalars k).comp
        (aeval fun b => Polynomial.C (⟨_, c.matrix_linear_mem_lem_1694 b a⟩ : c.E) * Polynomial.X) = aeval fun b => c.s b / c.s a * w :=
      MvPolynomial.algHom_ext fun b => by simp
    refine (Polynomial.hom_eval₂ p _ (Polynomial.aeval w : Polynomial c.E →ₐ[c.E] Ω).toRingHom _).trans ?_
    rw [← e]
    congr 1
    simp
  have h2 : q = 0 := transcendental_iff.1 ht q (by
    rw [hq]
    simpa only [div_mul_cancel₀ _ (c.artin_galois_ne_zero_lem_200 a)] using h0)
  have h3 := hq 1
  rw [h2, map_zero] at h3
  simpa only [mul_one, one_pow] using h3.symm
theorem val_le_lem_156 (O : ValuationSubring Ω) (a) (ha : ∀ b, c.s b / c.s a ∈ O) {g : Ω} {m : ℤ} (h : g / c.s 0 ^ m ∈ c.E)
    (ρ κ : O.ValueGroup) (hρ : 1 ≤ ρ) (N : ℕ)
    (hb : ∀ l : List (Fin t), l.length ≤ N → O.valuation (deriv_sum_eq_of_coeff_lem (c.complex_analytic_eq_lem_4 a) l (g / c.s a ^ m)) ≤ ρ ^ l.length * κ)
    (l : List (Fin (t + 1))) (hl : l.length ≤ N) :
    O.valuation (deriv_sum_eq_of_coeff_lem c.D l g / c.s a ^ (m - l.length)) ≤ ρ ^ l.length * κ := by
  have key : ∀ (l : List (Fin (t + 1))) (n : ℕ), l.length + n ≤ N →
      MatrixLinearNs2.AbelianHeightsNs314 (c.complex_analytic_eq_lem_4 a) O ρ n (ρ ^ l.length * κ) (deriv_sum_eq_of_coeff_lem c.D l g / c.s a ^ (m - l.length)) := fun l => by
    induction l with
    | nil =>
      intro n hn
      rw [List.length_nil] at hn ⊢
      rw [pow_zero, one_mul, Nat.cast_zero, sub_zero]
      exact MatrixLinearNs2.val_abs_le_lem_4.2 fun l hl => hb l (by omega)
    | cons b l ih =>
      intro n hn
      have h1 := ih (n + 1) (by rw [List.length_cons] at hn; omega)
      have h2 := (c.schemes_curves_eq_lem_248 (c.abs_mem_lem_228 h l a)).2
      rw [matrix_linear_eq_lem_7892, List.length_cons, pow_succ', mul_assoc]
      generalize deriv_sum_eq_of_coeff_lem c.D l g / c.s a ^ (m - l.length) = z at h1 h2 ⊢
      refine MatrixLinearNs2.AbelianHeightsNs314.add ?_ (((MatrixLinearNs2.AbelianHeightsNs314.const ?_ fun b' => ?_).mul h1.abs_eq_lem_28).mono (mul_le_mul' hρ le_rfl))
      · rcases Fin.eq_self_or_eq_succAbove a b with e | ⟨b', e⟩ <;> rw [e]
        · rw [Fin.sum_univ_succAbove _ a] at h2
          rw [eq_neg_of_add_eq_zero_left h2]
          refine (MatrixLinearNs2.AbelianHeightsNs314.core_arithmetic_prop_lem_8 _ _ fun b' _ => ?_).mvpoly_poly_eq_lem_14
          have := (MatrixLinearNs2.AbelianHeightsNs314.artinGaloisDef_50 (D := c.complex_analytic_eq_lem_4 a) (m := n) hρ (ha (a.succAbove b')) fun b'' => by
            rw [matrix_linear_eq_lem_12810]
            split_ifs
            exacts [Or.inl rfl, Or.inr rfl]).mul (h1.2 b')
          rwa [one_mul, matrix_linear_mem_lem_2574, ← mul_assoc (_ / _), div_mul_cancel₀ _ (c.artin_galois_ne_zero_lem_200 a)] at this
        · exact h1.2 b'
      · rw [c.dual]
        split_ifs
        exacts [mul_mem (intCast_mem _ _) (one_mem _), mul_mem (intCast_mem _ _) (zero_mem _)]
      · rw [c.dual]
        split_ifs
        · rw [mul_one, Derivation.map_intCast]
        · rw [mul_zero, map_zero]
  exact (key l 0 hl).le
def matrix_linear_le_lem_4 (u : Fin t → Ω) (a : Fin (t + 1)) : Ω := IsInfPlaceFinPlaceExistsPred4 (c.complex_analytic_eq_lem_4 0) u * (c.s a / c.s 0) ^ (t + 1)
theorem sum_mem_of_ideal_lem_10 {Λ : Type} [Finite Λ] (g : Λ → Ω) (m : Λ → ℤ) (h : ∀ i, g i / c.s 0 ^ m i ∈ c.E) (N : ℕ) :
    ∃ U : Finset (Fin t → Ω), (∀ u ∈ U, IsInfPlaceFinPlaceExistsPred4 (c.complex_analytic_eq_lem_4 0) u ≠ 0 ∧ ∀ i, u i ∈ c.E) ∧ ∀ O : ValuationSubring Ω, Over k O →
      ∀ a, (∀ b, c.s b / c.s a ∈ O) →
      (∃ u ∈ U, (∀ i, O.valuation (u i) = 1) ∧ 1 ≤ O.valuation (c.matrix_linear_le_lem_4 u a) ∧ ∀ i (l : List (Fin (t + 1))), l.length ≤ N →
        IsIntegral (Algebra.adjoin k (Set.range c.s)) (g i) →
          O.valuation (deriv_sum_eq_of_coeff_lem c.D l (g i) / c.s a ^ (m i - l.length)) ≤ O.valuation (c.matrix_linear_le_lem_4 u a ^ (2 * l.length))) ∧
      ∀ i, g i ≠ 0 → ∃ u ∈ U, ∀ l : List (Fin (t + 1)), l.length ≤ N →
        O.valuation (deriv_sum_eq_of_coeff_lem c.D l (g i) / c.s a ^ (m i - l.length)) ≤
          O.valuation (c.matrix_linear_le_lem_4 u a ^ (2 * l.length) * (g i / c.s a ^ m i)) := by
  classical
  choose U hU hU' using fun a => matrix_linear_le_of_val_lem_4 (c.complex_analytic_eq_lem_4 a) (fun b => c.s (a.succAbove b) / c.s a) (c.matrix_linear_eq_lem_12810 a) c.E.toSubfield
    (fun b x hx => (c.schemes_curves_eq_lem_248 hx).1 a _) (fun b => c.matrix_linear_mem_lem_1694 _ _) (insert 1 (Set.range fun i => g i / c.s a ^ m i))
    ((Set.finite_range _).insert _)
    (Set.insert_subset c.E.one_mem (Set.range_subset_iff.2 fun i => c.matrix_linear_mem_lem_376 (h i) a)) N
  have core_arithmetic_prop_lem_2620 : ∀ a, ∀ u ∈ U a, u ∈ Finset.univ.biUnion U := fun a u hu => Finset.mem_biUnion.2 ⟨a, Finset.mem_univ a, hu⟩
  refine ⟨Finset.univ.biUnion U, fun u hu => ?_, fun O hO a ha => ?_⟩
  · obtain ⟨a, -, hu⟩ := Finset.mem_biUnion.1 hu
    refine ⟨fun e => (hU a u hu).1 ?_, (hU a u hu).2⟩
    rw [c.matrix_linear_eq_lem_2222 (hU a u hu).2 a, e, zero_mul, mul_zero]
  have log_height_finrank_log_le_lem_8 : ∀ u ∈ U a, O.valuation (c.matrix_linear_le_lem_4 u a) = O.valuation (IsInfPlaceFinPlaceExistsPred4 (c.complex_analytic_eq_lem_4 a) u) := fun u hu => by
    rw [c.matrix_linear_eq_lem_2222 (hU a u hu).2 a, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
    rfl
  refine ⟨?_, fun i h0 => ?_⟩
  · obtain ⟨u, hu, h1, h2, h3⟩ := hU' a O (fun b => ha _) 1 (Or.inl rfl) one_ne_zero
    refine ⟨u, core_arithmetic_prop_lem_2620 a u hu, fun i => (h1 i).elim id fun e => by rw [e, map_one], log_height_finrank_log_le_lem_8 u hu ▸ h2, fun i l hl hi => ?_⟩
    have := c.val_le_lem_156 O a ha (h i) (O.valuation (IsInfPlaceFinPlaceExistsPred4 (c.complex_analytic_eq_lem_4 a) u) ^ 2) 1 (one_le_pow_of_one_le' h2 2) N (fun l hl => by
      rw [mul_one, ← pow_mul]
      exact (h3 l hl).1 _ (Or.inr ⟨i, rfl⟩) (MatrixLinearNs2.matrix_linear_mem_lem_874 hO ha (c.artin_galois_mem_lem_808 (h i) hi a))) l hl
    rwa [map_pow, log_height_finrank_log_le_lem_8 u hu, pow_mul, ← mul_one (_ ^ l.length)]
  · obtain ⟨u, hu, -, h2, h3⟩ := hU' a O (fun b => ha _) _ (Or.inr ⟨i, rfl⟩)
      (div_ne_zero h0 (zpow_ne_zero _ (c.artin_galois_ne_zero_lem_200 a)))
    refine ⟨u, core_arithmetic_prop_lem_2620 a u hu, fun l hl => ?_⟩
    rw [map_mul, map_pow, log_height_finrank_log_le_lem_8 u hu, pow_mul]
    exact c.val_le_lem_156 O a ha (h i) _ _ (one_le_pow_of_one_le' h2 2) N (fun l hl => by
      rw [← pow_mul]
      exact (h3 l hl).2) l hl
end Cone

end

end
end ArtinGaloisNs3042
