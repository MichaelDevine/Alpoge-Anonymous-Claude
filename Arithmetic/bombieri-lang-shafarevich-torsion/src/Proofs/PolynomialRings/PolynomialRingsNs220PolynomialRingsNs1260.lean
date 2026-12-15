import Proofs.PolynomialRings.CurveReductionCoeffNatDegPart2
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220
open MvPolynomial

def PolynomialRingsNs1260 (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c
namespace PolynomialRingsNs1260
variable {f f' : ℕ → ℕ}
theorem const (a : ℕ) : PolynomialRingsNs1260 fun _ => a :=
  ⟨a, fun _ hX => (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hX a)⟩
theorem polynomial_rings_eq_lem_6 : PolynomialRingsNs1260 fun X => X := ⟨1, fun X _ => by simp⟩
theorem mul (h : PolynomialRingsNs1260 f) (h' : PolynomialRingsNs1260 f') : PolynomialRingsNs1260 fun X => f X * f' X := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  exact ⟨c + c', fun X hX => by rw [pow_add]; exact Nat.mul_le_mul (h X hX) (h' X hX)⟩
theorem add (h : PolynomialRingsNs1260 f) (h' : PolynomialRingsNs1260 f') : PolynomialRingsNs1260 fun X => f X + f' X := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨c + c' + 1, fun X hX => ?_⟩
  have a : f X ≤ X ^ (c + c') := (h X hX).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have b : f' X ≤ X ^ (c + c') := (h' X hX).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have := Nat.mul_le_mul_left (X ^ (c + c')) hX
  rw [pow_succ]
  show f X + f' X ≤ _
  omega
end PolynomialRingsNs1260

abbrev PolynomialRingsNs8 {τ : Type} (f : MvPolynomial τ ℤ) (Y : ℕ) : Prop := MatrixLinearNs1270 f Y (2 ^ Y)
abbrev CombinatoricsGraphNs186 {σ L : Type} [Field L] (T : σ → L) (a : L) (Y : ℕ) : Prop := CoreArithmeticNs1650 T a Y (2 ^ Y)
theorem polynomial_rings_le_lem_14 {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ one_le_two h
theorem polynomial_rings_le_lem_1470 (a : ℕ) : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ one_le_two
theorem mvpoly_poly_le_lem_158 {n a : ℕ} (h : n ≤ 2 ^ a) : (n : ℝ) ≤ 2 ^ a := by exact_mod_cast h

section
variable {τ : Type} {f f' : MvPolynomial τ ℤ} {Y Y' : ℕ}
theorem polynomial_rings_eq_lem_1320 (h : PolynomialRingsNs8 f Y) (hY : Y ≤ Y') : PolynomialRingsNs8 f Y' := h.mono hY (polynomial_rings_le_lem_14 hY)
theorem polynomial_rings_eq_lem_1784 (h : PolynomialRingsNs8 f Y) (h' : PolynomialRingsNs8 f' Y') : PolynomialRingsNs8 (f * f') (Y + Y') := (h.mul h').mono le_rfl (pow_add _ _ _).ge
theorem mvpoly_poly_le_lem_288 (h : PolynomialRingsNs8 f Y) (h' : PolynomialRingsNs8 f' Y) : PolynomialRingsNs8 (f - f') (Y + 1) :=
  (h.core_arithmetic_prop_lem_12 h').mono (Nat.le_succ Y) (by rw [pow_succ]; linarith)
theorem mvpoly_poly_eq_lem_1600 {n : ℕ} (h : n ≤ 2 ^ Y) : PolynomialRingsNs8 (C (n : ℤ) : MvPolynomial τ ℤ) Y :=
  (MatrixLinearNs1270.C (n : ℤ)).mono (Nat.zero_le Y) (by simpa using mvpoly_poly_le_lem_158 h)
theorem mvpoly_poly_eq_lem_2430 (i : τ) : PolynomialRingsNs8 (X i : MvPolynomial τ ℤ) 1 := (MatrixLinearNs1270.X i).mono le_rfl (by norm_num)
theorem mvpoly_poly_eq_lem_1596 (h : PolynomialRingsNs8 f Y) (n : ℕ) : PolynomialRingsNs8 (f ^ n) (n * Y) := (h.pow n).mono le_rfl (by rw [← pow_mul, mul_comm])
theorem polynomial_rings_prop_of_mvpoly_poly_lem_794 {τ' : Type} {x : τ → MvPolynomial τ' ℤ} (h : PolynomialRingsNs8 f Y) (hx : ∀ i, PolynomialRingsNs8 (x i) Y') :
    PolynomialRingsNs8 (aeval x f) (Y + Y' * Y) :=
  (h.comp (polynomial_rings_le_lem_1470 Y') hx).mono (Nat.le_add_left _ _) (by rw [← pow_mul, ← pow_add])
theorem polynomial_rings_le_of_mvpoly_poly_lem_194 {n : ℤ} (h : PolynomialRingsNs8 (C n : MvPolynomial τ ℤ) Y) : n.natAbs ≤ 2 ^ Y := by
  have := h 0 1 le_rfl (by simp)
  simp only [eq_intCast, map_intCast, Complex.norm_intCast, one_pow, mul_one] at this
  rw [← Int.cast_abs, Int.abs_eq_natAbs] at this
  exact_mod_cast this
theorem mvpoly_poly_prop_lem_42 {a b : ℕ} (ha : a ≤ 2 ^ Y) (hb : b ≤ 2 ^ Y) (i j : τ) :
    PolynomialRingsNs8 (C (a : ℤ) * X i - C (b : ℤ) * X j : MvPolynomial τ ℤ) (Y + 1 + 1) :=
  mvpoly_poly_le_lem_288 (polynomial_rings_eq_lem_1784 (mvpoly_poly_eq_lem_1600 ha) (mvpoly_poly_eq_lem_2430 i)) (polynomial_rings_eq_lem_1784 (mvpoly_poly_eq_lem_1600 hb) (mvpoly_poly_eq_lem_2430 j))
theorem polynomial_rings_le_lem_1684 {F : Type} [Field F] {t : τ → F} (h : Indep t Y') (hY : Y ≤ Y') : Indep t Y :=
  fun f hf => h f (polynomial_rings_eq_lem_1320 hf hY)
end

section
variable {σ L : Type} [Field L] {T : σ → L} {a b : L} {Y Y' : ℕ}
theorem polynomial_rings_eq_lem_5032 (h : CombinatoricsGraphNs186 T a Y) (hY : Y ≤ Y') : CombinatoricsGraphNs186 T a Y' := h.mono hY (polynomial_rings_le_lem_14 hY)
theorem polynomial_rings_eq_lem_5390 (h : CombinatoricsGraphNs186 T a Y) (h' : CombinatoricsGraphNs186 T b Y') : CombinatoricsGraphNs186 T (a * b) (Y + Y') := (h.mul h').mono le_rfl (pow_add _ _ _).ge
theorem polynomial_rings_le_lem_158 (h : CombinatoricsGraphNs186 T a Y) (h' : CombinatoricsGraphNs186 T b Y) : CombinatoricsGraphNs186 T (a + b) (Y + 1) :=
  (h.add h').mono (Nat.le_succ Y) (by rw [pow_succ]; linarith)
theorem polynomial_rings_eq_lem_3148 {n : ℕ} (h : n ≤ 2 ^ Y) : CombinatoricsGraphNs186 T (n : L) Y := (CoreArithmeticNs1650.natCast n).mono (Nat.zero_le Y) (mvpoly_poly_le_lem_158 h)
theorem polynomial_rings_eq_lem_2418 (h : CombinatoricsGraphNs186 T a Y) (n : ℕ) : CombinatoricsGraphNs186 T (a ^ n) (n * Y) := (h.pow n).mono le_rfl (by rw [← pow_mul, mul_comm])
theorem mvpoly_poly_coeff_mem_lem_16 : CombinatoricsGraphNs186 T 0 Y := by simpa using polynomial_rings_eq_lem_3148 (T := T) (Nat.zero_le (2 ^ Y))
theorem coeff_mem_of_mvpoly_poly_lem_84 {τ S : Type} [SetLike S L] [SubringClass S L] (A : S) {w : τ → L} (hw : ∀ i, w i ∈ A)
    (q : Polynomial (MvPolynomial τ ℤ)) (k : ℕ) : (q.map (mvpolyPolyDef_146 w)).coeff k ∈ A := by
  rw [Polynomial.coeff_map]; exact artin_galois_mem_of_mvpoly_poly_lem_90 A hw _
theorem mvpoly_poly_eq_lem_1560 {τ : Type} (w : τ → L) (c : τ → ℕ) (t : L) (f : MvPolynomial τ ℤ) :
    ((aeval (fun i => Polynomial.C (X i) + Polynomial.C (C (c i : ℤ)) * Polynomial.X) f :
      Polynomial (MvPolynomial τ ℤ)).map (mvpolyPolyDef_146 w)).eval t = aeval (fun i => w i + c i * t) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, map_mul]; simp
variable [CharZero L]
theorem polynomial_rings_mem_lem_74 {n : ℕ} (n0 : 0 < n) (h : (n : L) * a ∈ mvpolyPolyDef_588 T) : a ∈ mvpolyPolyDef_588 T := by
  have := mul_mem (mvpoly_poly_mem_lem_24 T (n : ℚ)⁻¹) h
  rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 n0.ne')] at this

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1058 (h1 : PolynomialRingsNs244) {τ : Type} [Fintype τ] {f : MvPolynomial τ ℤ} {w : τ → L} {ν : ℕ} (hf : PolynomialRingsNs8 f Y)
    (h_lt_hyp_206 : 0 < ν) (hν : ν ≤ 2 ^ Y) (hw : ∀ i, CombinatoricsGraphNs186 T (ν * w i) Y) : CombinatoricsGraphNs186 T (ν ^ Y * aeval w f) (2 * Y * Y + Y) := by
  have matrixLinearDef_1020 : ∀ i, w i ∈ mvpolyPolyDef_588 T := fun i => polynomial_rings_mem_lem_74 h_lt_hyp_206 (hw i).artin_galois_le_lem_2152
  refine ⟨?_, fun φ ρ hρ hT => ?_⟩
  · rw [f.as_sum, map_sum, Finset.mul_sum]
    refine sum_mem fun μ hμ => ?_
    have hd : ∑ i, μ i ≤ Y := by
      have := (le_totalDegree hμ).trans (h1 τ f _ _ hf).1
      rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hd
    have e : (ν : L) ^ Y * aeval w (monomial μ (f.coeff μ)) =
        ((f.coeff μ : ℤ) : L) * ν ^ r * ∏ i, (ν * w i) ^ μ i := by
      rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, hr]
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_add, algebraMap_int_eq, eq_intCast]
      ring
    rw [e]
    exact mul_mem (mul_mem (intCast_mem _ _) (pow_mem (natCast_mem _ _) _)) (prod_mem fun i _ => pow_mem (hw i).1 _)
  · have b : ∀ i, ‖val φ (w i)‖ ≤ 2 ^ Y * ρ ^ Y := fun i => by
      have := (hw i).2 φ ρ hρ hT
      rw [artin_galois_mem_lem_24 φ (natCast_mem _ _) (matrixLinearDef_1020 i), sum_mem_lem, norm_mul, Complex.norm_natCast] at this
      exact (le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 h_lt_hyp_206)).trans this
    have c := hf _ _ (one_le_mul_of_one_le_of_one_le (polynomial_rings_le_lem_1470 Y) (one_le_pow₀ hρ)) b
    rw [artin_galois_mem_lem_24 φ (pow_mem (natCast_mem _ _) _) (artin_galois_mem_of_mvpoly_poly_lem_90 _ matrixLinearDef_1020 f), artin_galois_eq_zero_lem_8 φ (natCast_mem _ _), sum_mem_lem,
      mvpoly_poly_mem_lem_304 φ matrixLinearDef_1020, norm_mul, norm_pow, Complex.norm_natCast]
    have d := mvpoly_poly_le_lem_158 hν
    calc _ ≤ ((2 : ℝ) ^ Y) ^ Y * (2 ^ Y * (2 ^ Y * ρ ^ Y) ^ Y) := by gcongr
      _ = 2 ^ (2 * Y * Y + Y) * ρ ^ (Y * Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ (by nlinarith)) (by positivity)

def IsMvpolyPolyCoeffNeZeroPred (Y : ℕ) : ℕ := 2 * Y * Y + Y + 1 + Y * (Y * Y + Y) + Y

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1076 (h1 : PolynomialRingsNs244) (h4 : ArtinGaloisNs2688) [Fintype σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) {τ : Type} [Fintype τ]
    {q : Polynomial (MvPolynomial τ ℤ)} {N : ℤ} {d ν : ℕ} {w : τ → L} {s t : L} (hd : q.natDegree = d) (detDef_12 : d ≤ Y)
    (lc : q.coeff d = C N) (MatrixLinearNs996 : N ≠ 0) (hq : ∀ k, PolynomialRingsNs8 (q.coeff k) Y) (h_lt_hyp_206 : 0 < ν) (hν : ν ≤ 2 ^ Y)
    (hw : ∀ i, CombinatoricsGraphNs186 T (ν * w i) Y) (hs : CombinatoricsGraphNs186 T s Y) (s0 : (Polynomial.C s).coeff d = 0)
    (e : (q.map (mvpolyPolyDef_146 w)).eval t = s) : CombinatoricsGraphNs186 T ((ν ^ Y * N.natAbs : ℕ) * t) (IsMvpolyPolyCoeffNeZeroPred Y) := by
  have hN : CombinatoricsGraphNs186 T (N : L) Y := (CoreArithmeticNs1650.combinatorics_graph_eq_lem_22 N).mono (Nat.zero_le Y) (by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast polynomial_rings_le_of_mvpoly_poly_lem_194 (lc ▸ hq d))
  have hp := polynomial_rings_eq_lem_2418 (polynomial_rings_eq_lem_3148 (T := T) hν) Y
  obtain ⟨p, hp'⟩ : ∃ p, p = Polynomial.C ((ν : L) ^ Y) * (q.map (mvpolyPolyDef_146 w) - Polynomial.C s) := ⟨_, rfl⟩
  have co : ∀ k, p.coeff k = ν ^ Y * aeval w (q.coeff k) + -(ν ^ Y * (Polynomial.C s).coeff k) := fun k => by
    rw [hp', Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_map, artin_galois_iff_of_mvpoly_poly_lem_54]; ring
  have cd : p.coeff d = ν ^ Y * N := by rw [co, s0, lc]; simp
  have c0 : p.coeff d ≠ 0 := by
    rw [cd]; exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 h_lt_hyp_206.ne')) (Int.cast_ne_zero.2 MatrixLinearNs996)
  have nd : p.natDegree = d := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (by
    rw [hp']
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_sub_C]
    exact hd ▸ Polynomial.natDegree_map_le) c0
  have ld : p.leadingCoeff = ν ^ Y * N := by rw [Polynomial.leadingCoeff, nd, cd]
  have hc : ∀ k, CombinatoricsGraphNs186 T (p.coeff k) (2 * Y * Y + Y + 1) := fun k => by
    rw [co]
    refine polynomial_rings_le_lem_158 (polynomial_rings_prop_of_mvpoly_poly_lem_1058 h1 (hq k) h_lt_hyp_206 hν hw) (polynomial_rings_eq_lem_5032 (polynomial_rings_eq_lem_5390 hp (?_ : CombinatoricsGraphNs186 T _ Y)).mvpoly_poly_eq_lem_14 (by nlinarith))
    rw [Polynomial.coeff_C]
    split_ifs
    exacts [hs, mvpoly_poly_coeff_mem_lem_16]
  have artin_galois_ne_zero_of_mvpoly_poly_lem_36 : p.eval₂ (RingHom.id L) t = 0 := by
    rw [Polynomial.eval₂_id, hp', Polynomial.eval_mul, Polynomial.eval_sub, e, Polynomial.eval_C (a := s), sub_self,
      mul_zero]
  have key := (h4 σ L T hT (ν ^ Y * N * t) (2 * Y * Y + Y + 1 + Y * (Y * Y + Y)) _ (polynomial_rings_le_lem_1470 _)).2.1
    p.integralNormalization (Polynomial.monic_integralNormalization (by rintro rfl; exact c0 rfl))
    (ld ▸ Polynomial.integralNormalization_eval₂_eq_zero (RingHom.id L) artin_galois_ne_zero_of_mvpoly_poly_lem_36 fun _ h => h) fun k hk => by
      rw [Polynomial.natDegree_integralNormalization] at hk ⊢
      rw [Polynomial.integralNormalization_coeff_ne_natDegree hk.ne, ld]
      exact (polynomial_rings_eq_lem_5032 (polynomial_rings_eq_lem_5390 (hc k) (polynomial_rings_eq_lem_2418 (polynomial_rings_eq_lem_5390 hp hN) _)) (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (by omega)) _)).mono (Nat.le_mul_of_pos_left _ (by omega)) le_rfl
  have artin_galois_eq_lem_4406 : CombinatoricsGraphNs186 T (ν ^ Y * N * t) (IsMvpolyPolyCoeffNeZeroPred Y) := key.mono (Nat.le_add_right _ _) (by
    rw [Polynomial.natDegree_integralNormalization, nd, IsMvpolyPolyCoeffNeZeroPred, pow_add _ _ Y, mul_comm]
    exact mul_le_mul_of_nonneg_left (mvpoly_poly_le_lem_158 (detDef_12.trans Nat.lt_two_pow_self.le)) (by positivity))
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg N
  · simpa using artin_galois_eq_lem_4406
  · simpa using artin_galois_eq_lem_4406.mvpoly_poly_eq_lem_14
end

def PolynomialRingsNs2058 {L : Type} [Field L] (K E : Set L) (n : ℕ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (b : ι → L),
  Fintype.card ι ≤ n ∧ ∀ x ∈ E, ∃ c : ι → L, (∀ i, c i ∈ K) ∧ x = ∑ i, c i * b i
section
variable {L : Type} [Field L]
theorem PolynomialRingsNs2058.mono {K K' E E' : Set L} {n n' : ℕ} (h : PolynomialRingsNs2058 K E n) (hK : K ⊆ K') (hE : E' ⊆ E) (hn : n ≤ n') :
    PolynomialRingsNs2058 K' E' n' := by
  obtain ⟨ι, _, b, h1, h2⟩ := h
  exact ⟨ι, _, b, h1.trans hn, fun x hx => (h2 x (hE hx)).imp fun c hc => ⟨fun i => hK (hc.1 i), hc.2⟩⟩
theorem PolynomialRingsNs2058.trans {K E E' : Set L} {n n' : ℕ} (h : PolynomialRingsNs2058 K E n) (h' : PolynomialRingsNs2058 E E' n') : PolynomialRingsNs2058 K E' (n' * n) := by
  obtain ⟨ι, _, b, h1, h2⟩ := h
  obtain ⟨ι', _, b', h_eq_hyp_8490, h2'⟩ := h'
  refine ⟨ι' × ι, inferInstance, fun p => b p.2 * b' p.1, by rw [Fintype.card_prod]; exact Nat.mul_le_mul h_eq_hyp_8490 h1,
    fun x hx => ?_⟩
  obtain ⟨c, hc, rfl⟩ := h2' x hx
  choose d hd e using fun j => h2 (c j) (hc j)
  refine ⟨fun p => d p.1 p.2, fun p => hd _ _, ?_⟩
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => by rw [e j, Finset.sum_mul]; simp only [mul_assoc]
variable {K : Type} [Field K] [Algebra K L]
theorem finrank_prop_lem_6 (E : IntermediateField K L) [FiniteDimensional K E] :
    PolynomialRingsNs2058 (Set.range (algebraMap K L)) (E : Set L) (Module.finrank K E) := by
  refine ⟨Fin (Module.finrank K E), inferInstance, fun i => Module.finBasis K E i, by simp, fun x hx =>
    ⟨fun i => algebraMap K L ((Module.finBasis K E).repr ⟨x, hx⟩ i), fun i => ⟨_, rfl⟩, ?_⟩⟩
  have := congrArg E.val ((Module.finBasis K E).sum_repr ⟨x, hx⟩)
  rw [map_sum] at this
  simp only [map_smul] at this
  simp only [Algebra.smul_def] at this
  exact this.symm
theorem finrank_le_lem_280 (E : IntermediateField K L) {n : ℕ} (h : PolynomialRingsNs2058 (Set.range (algebraMap K L)) (E : Set L) n) :
    FiniteDimensional K E ∧ Module.finrank K E ≤ n := by
  obtain ⟨ι, _, b, h1, h2⟩ := h
  have le : Subalgebra.toSubmodule E.toSubalgebra ≤ Submodule.span K (Set.range b) := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := h2 x hx
    refine sum_mem fun i _ => ?_
    obtain ⟨a, ha⟩ := hc i
    rw [← ha, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have := FiniteDimensional.span_of_finite K (Set.finite_range b)
  exact ⟨Submodule.finiteDimensional_of_le le, (Submodule.finrank_mono le).trans ((finrank_range_le_card b).trans h1)⟩
theorem nat_deg_prop_of_poly_coeff_lem_2 {p : Polynomial L} (p0 : p ≠ 0) (hc : ∀ k, p.coeff k ∈ Set.range (algebraMap K L)) {t : L}
    (ht : p.eval t = 0) :
    PolynomialRingsNs2058 (Set.range (algebraMap K L)) (IntermediateField.adjoin K {t} : Set L) p.natDegree := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts p).1 ((Polynomial.lifts_iff_coeff_lifts p).2 hc)
  have q0 : q ≠ 0 := by rintro rfl; simp at p0
  rw [Polynomial.eval_map_algebraMap] at ht
  have hi : IsIntegral K t := IsAlgebraic.isIntegral ⟨q, q0, ht⟩
  have := IntermediateField.adjoin.finiteDimensional hi
  refine (finrank_prop_lem_6 _).mono subset_rfl subset_rfl ?_
  rw [IntermediateField.adjoin.finrank hi, Polynomial.natDegree_map]
  exact Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K t q0 ht)
theorem polynomial_rings_mem_lem_152 (E : IntermediateField K L) : Set.range (algebraMap E L) = (E : Set L) := Subtype.range_coe
theorem polynomial_rings_subset_lem_14 {E : Subfield L} {s : Set L} (hK : ∀ a, algebraMap K L a ∈ E) (hs : s ⊆ E) :
    (IntermediateField.adjoin K s : Set L) ⊆ E :=
  IntermediateField.adjoin_le_iff (T := E.toIntermediateField hK).2 hs
theorem polynomial_rings_finite_lem_2 [Algebra.IsAlgebraic K L] {ι : Type} [Finite ι] (x : ι → L) :
    FiniteDimensional K (IntermediateField.adjoin K (Set.range x)) :=
  IntermediateField.finiteDimensional_adjoin fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
end
end MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220
