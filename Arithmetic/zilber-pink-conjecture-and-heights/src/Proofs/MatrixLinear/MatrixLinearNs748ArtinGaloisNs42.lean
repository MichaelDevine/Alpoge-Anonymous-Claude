import Proofs.ArtinGalois.MatrixLinearNs748ExpNormEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs748
open Matrix Complex NumberField OptimalSubvarieties.MatrixLinearNs1842
open MatrixLinearNs790 (artinGaloisDef_26 matrixNormSumDef artinGaloisDef_98 matrix_linear_exists_lem SchemesCurvesNs116 CoreArithmeticNs1748 MatrixLinearNs2040 Std IsSumMatrixExistsPred det_eq_lem_278 IsRat matrixMatrixDef_106 submoduleMatrixMatrixDef_2 InjTypeclass ConvexMeasurePermNs zmodZmodDef)

@[fun_prop] def ArtinGaloisNs42 (f : ℕ → ℕ) : Prop := ∃ c, ∀ x, f x ≤ (x + 2) ^ c
@[fun_prop] theorem matrix_linear_eq_lem_9548 : ArtinGaloisNs42 fun x => x := ⟨1, fun x => by simp⟩
@[fun_prop] theorem norm_lt_lem_76 (a : ℕ) : ArtinGaloisNs42 fun _ => a := ⟨a, fun _ => (Nat.lt_pow_self (by omega)).le⟩
@[fun_prop] theorem matrix_linear_eq_lem_1178 {f g : ℕ → ℕ} (a : ArtinGaloisNs42 f) (b : ArtinGaloisNs42 g) : ArtinGaloisNs42 fun x => f x * g x :=
  ⟨_, fun x => (Nat.mul_le_mul (a.choose_spec x) (b.choose_spec x)).trans_eq (pow_add _ _ _).symm⟩
@[fun_prop] theorem matrix_linear_eq_lem_9034 {f g : ℕ → ℕ} (a : ArtinGaloisNs42 f) (b : ArtinGaloisNs42 g) : ArtinGaloisNs42 fun x => f x + g x := by
  obtain ⟨m, a⟩ := a
  obtain ⟨n, b⟩ := b
  refine ⟨m + n + 1, fun x => ?_⟩
  have := (a x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right m n))
  have := (b x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left n m))
  rw [pow_succ]
  nlinarith
@[fun_prop] theorem polynomial_rings_mem_lem_548 {f : ℕ → ℕ} (a : ArtinGaloisNs42 f) (n : ℕ) : ArtinGaloisNs42 fun x => f x ^ n :=
  ⟨_, fun x => (Nat.pow_le_pow_left (a.choose_spec x) n).trans_eq (pow_mul _ _ _).symm⟩
@[fun_prop] theorem matrix_linear_exists_lem_738 {f g : ℕ → ℕ} (a : ArtinGaloisNs42 f) (b : ArtinGaloisNs42 g) : ArtinGaloisNs42 fun x => f (g x) :=
  (polynomial_rings_mem_lem_548 (matrix_linear_eq_lem_9034 b (norm_lt_lem_76 2)) a.choose).imp fun _ h x => (a.choose_spec _).trans (h x)
theorem ArtinGaloisNs42.log_le_lem {f : ℕ → ℕ} (h : ArtinGaloisNs42 f) : ∃ c, ∀ X : ℝ, 0 ≤ X → (f ⌈X⌉₊ : ℝ) ≤ (X + 2) ^ c := by
  obtain ⟨c, h⟩ := h
  refine ⟨2 * c, fun X MatrixLinearNs766 => (show _ ≤ ((⌈X⌉₊ : ℝ) + 2) ^ c by exact_mod_cast h _).trans ?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.ceil_lt_add_one MatrixLinearNs766]) c

theorem MatrixLinearNs100.mono {r : ℕ} {κ R : Type} [Ring R] {v : Matrix κ (Fin r) R} {Y Y' : ℝ} (h : MatrixLinearNs100 v Y) (le : Y ≤ Y') :
    MatrixLinearNs100 v Y' := by
  refine fun n hn => (h n hn).imp fun _ h => ⟨h.1, Submodule.span_mono (fun _ hb => ?_) h.2⟩
  exact ⟨fun j => (hb.1 j).trans le, hb.2.imp fun _ h => h.imp fun _ h => ⟨h.1, h.2.1.trans le, h.2.2⟩⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}

theorem card_abs_exists_lem_4 (p : ι → ℝ) {Q : ℕ} (h : 0 < Q) : ∃ (q : ℕ) (l : ι → ℤ), 0 < q ∧ q ≤ Q ^ Fintype.card ι ∧
    ∀ i, |((q : ℝ) • p + artinGaloisDef_98 l) i| * Q ≤ 1 := by
  have CoreArithmeticNs3418 : (0 : ℝ) < Q := by exact_mod_cast h
  obtain ⟨a, b, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun (j : Fin (Q ^ Fintype.card ι + 1)) i =>
    (⟨⌊Int.fract (j * p i) * Q⌋₊, (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) CoreArithmeticNs3418.le)).2
      (mul_lt_of_lt_one_left CoreArithmeticNs3418 (Int.fract_lt_one _))⟩ : Fin Q)) (by simp)
  wlog lt : a < b generalizing a b
  · exact this b a ne.symm e.symm (by omega)
  refine ⟨b - a, fun i => ⌊a * p i⌋ - ⌊b * p i⌋, by omega, by omega, fun i => ?_⟩
  have e : ⌊Int.fract (a * p i) * Q⌋₊ = ⌊Int.fract (b * p i) * Q⌋₊ := congrArg Fin.val (congrFun e i)
  have h1 := fun x : ℝ => Nat.floor_le (mul_nonneg (Int.fract_nonneg x) CoreArithmeticNs3418.le)
  have h2 := fun x : ℝ => Nat.lt_floor_add_one (Int.fract x * Q)
  rw [← abs_of_pos CoreArithmeticNs3418, ← abs_mul, show (((b - a : ℕ) : ℝ) • p + artinGaloisDef_98 fun i => ⌊a * p i⌋ - ⌊b * p i⌋) i =
    Int.fract (b * p i) - Int.fract (a * p i) by
      simp only [artinGaloisDef_98, Int.fract, Nat.cast_sub (show (a : ℕ) ≤ b from lt.le), Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub]
      ring, abs_le]
  constructor <;> linarith [h1 (a * p i), h2 (b * p i), e ▸ h2 (a * p i), e ▸ h1 (a * p i), h1 (b * p i)]

theorem matrix_linear_le_lem_666 {A : Type} [AddCommGroup A] [Module ℚ A] {B : A →ₗ[ℚ] A →ₗ[ℚ] ℝ} (s : ∀ x y, B x y = B y x)
    (p : ∀ x, 0 ≤ B x x) (x y : A) : B x y ^ 2 ≤ B x x * B y y := by
  have := discrim_le_zero (a := B x x) (b := 2 * B x y) (c := B y y) fun t =>
    Rat.denseRange_cast.induction_on t (isClosed_le continuous_const (by fun_prop)) fun q => by
      have := p (q • x + y)
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Rat.smul_def, s y x] at this
      linarith
  rw [discrim] at this
  linarith

omit [DecidableEq ι] in
theorem card_abs_le_lem_8 {f g : ι → ℝ} {a b : ℝ} (hf : ∀ i, |f i| ≤ a) (hg : ∀ i, |g i| ≤ b) :
    |f ⬝ᵥ g| ≤ Fintype.card ι * (a * b) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun l _ => (abs_mul _ _).trans_le
    (mul_le_mul (hf l) (hg l) (abs_nonneg _) ((abs_nonneg _).trans (hf l)))).trans_eq (by simp))

theorem norm_sum_le_lem_18 (hE : Std E) {X b : ℝ} (matrix_eq_zero_lem_168 : ∀ i j, |J i j| ≤ X) {w : ι → ℝ} (hw : ∀ i, |w i| ≤ b) :
    matrixNormSumDef E J w ≤ Fintype.card ι ^ 3 * X * b ^ 2 :=
  (le_abs_self _).trans ((card_abs_le_lem_8 (fun i => card_abs_le_lem_8 (matrix_eq_zero_lem_168 i) hw) fun i => card_abs_le_lem_8 (a := 1)
    (fun j => by rw [map_apply]; exact_mod_cast hE.2 i j) hw).trans_eq (by ring))

theorem log_le_lem_878 {a η : ℕ} : (a : ℝ) * (η + Real.log (((a * (η + 4) + 2) ^ 2 : ℕ) + 1)) < ((a * (η + 4) + 2) ^ 2 : ℕ) := by
  push_cast
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have e0 : (0 : ℝ) ≤ a * η := by positivity
  generalize hS : (a : ℝ) * (η + 4) + 2 = S
  have CoreArithmeticNs2740 : 2 ≤ S := by linarith
  have : Real.log (S ^ 2 + 1) ≤ 2 * S := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    nlinarith [Real.quadratic_le_exp_of_nonneg (x := 2 * S) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left this a0, mul_nonneg e0 (sub_nonneg.2 CoreArithmeticNs2740), mul_nonneg a0 (sub_nonneg.2 CoreArithmeticNs2740)]

theorem matrix_linear_iff_lem_120 (h0 : CardStruct) (h1 : AbelianHeightsNs24) (n1 : WittSubspaceWeightNs10) (polynomial_rings_not_lem_24 : ArtinGaloisNs32) (nz : MatrixStruct54) (matrix_linear_le_lem_512 : CoreArithmeticNs1156) (core_arithmetic_exists_lem_182 : IsValProdExistsPred) (matrix_linear_ne_zero_lem_334 : CoreArithmeticNs3668) (rel : MvpolyPolyStruct108) : matrixMatrixDef_282 := by
  intro ι _ _ M r val_fld_1812 M0
  obtain ⟨c₁, n1⟩ := n1 ι M val_fld_1812 M0
  obtain ⟨A, hA⟩ := exists_nat_ge c₁
  obtain ⟨c₂, core_arithmetic_exists_lem_182⟩ := core_arithmetic_exists_lem_182 ι
  obtain ⟨c₃, rel⟩ := rel r
  obtain ⟨η, hη⟩ : ∃ η : ℕ → ℕ, η = fun x => 1 + 2 * (A * (x + 1)) + x := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℕ, R = fun x => (c₂ * x * (η x + 4) + 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨N', hN⟩ : ∃ N' : ℕ → ℕ, N' = fun x => M * (2 * (4 * R x + 3)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℕ, Q = fun x => (60 * R x * (Fintype.card ι ^ 3 * x) + 1) * N' x := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ, Y = fun x => R x * N' x * Q x ^ Fintype.card ι + η x := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := ArtinGaloisNs42.log_le_lem (f := fun x => (Y x + 1) ^ c₃ + Y x) (by subst hY hQ hN hR hη; fun_prop)
  refine ⟨c, fun E J θ g k _ X v T ArtinGaloisNs2720 convexMeasureDef_662 hE dX matrix_eq_zero_lem_168 PolynomialRingsNs498 hX core_arithmetic_eq_lem_15176 lo G => MatrixLinearNs100.mono ?_ (hc X ((Nat.cast_nonneg _).trans dX))⟩
  have coreArithmeticDef_942 := Nat.le_ceil X
  replace hη := congrFun hη ⌈X⌉₊
  replace hR := congrFun hR ⌈X⌉₊
  replace hN := congrFun hN ⌈X⌉₊
  replace hQ := congrFun hQ ⌈X⌉₊
  replace hY := congrFun hY ⌈X⌉₊
  beta_reduce at *
  clear hc
  generalize η ⌈X⌉₊ = η at *
  generalize R ⌈X⌉₊ = R at *
  generalize N' ⌈X⌉₊ = N' at *
  generalize Q ⌈X⌉₊ = Q at *
  generalize Y ⌈X⌉₊ = Y at *
  generalize ⌈X⌉₊ = x at *
  have MatrixLinearNs1918 : 0 < R := hR ▸ by positivity
  have MatrixLinearNs996 : 0 < N' := hN ▸ by positivity
  have CoreArithmeticNs3418 : 0 < Q := hQ ▸ by positivity
  have p0 : ∀ {P}, WittSubspaceNs1056 (core_arithmetic_eq_lem_154 E θ M P) → 0 ≤ absDef_560 (core_arithmetic_eq_lem_154 E θ M P) := fun ⟨t, h⟩ =>
    ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  obtain ⟨𝒜, a1, a2, a3⟩ := n1 E J θ g T ArtinGaloisNs2720 convexMeasureDef_662 PolynomialRingsNs498
  have hC : c₁ * (absDef_560 (core_arithmetic_eq_lem_154 E θ M 0) + 1) ≤ A * (x + 1) :=
    mul_le_mul hA (by linarith) (by linarith [p0 PolynomialRingsNs498]) (Nat.cast_nonneg _)
  have C0 : (0 : ℝ) ≤ A * (x + 1) := by positivity
  have x0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  replace hη : (η : ℝ) = 1 + 2 * (A * (x + 1)) + x := by exact_mod_cast hη
  obtain ⟨B, IsMatrixSumEqPred2, hB⟩ := polynomial_rings_not_lem_24 𝒜 (fun P => absDef_560 (core_arithmetic_eq_lem_154 E θ M P)) _ (fun P => p0 ((a1 _).1 P.2)) fun P P' =>
    ((a3 _ P.2).2 _ P'.2).trans hC
  have polynomial_rings_ne_zero_of_matrix_abs_lem : ∀ (l : ι → ℤ) y, B ⟨artinGaloisDef_98 l, a2 l⟩ y = 0 := fun l y => by
    suffices B ⟨artinGaloisDef_98 l, a2 l⟩ ⟨artinGaloisDef_98 l, a2 l⟩ = 0 by simpa [this] using matrix_linear_le_lem_666 IsMatrixSumEqPred2 (fun x => (hB x).1) ⟨artinGaloisDef_98 l, a2 l⟩ y
    refine ((hB _).1.eq_or_lt.resolve_right fun h => ?_).symm
    obtain ⟨t, ht⟩ := exists_nat_gt (η / B ⟨artinGaloisDef_98 l, a2 l⟩ ⟨artinGaloisDef_98 l, a2 l⟩)
    have e : (⟨artinGaloisDef_98 (t • l), a2 _⟩ : 𝒜) = t • ⟨artinGaloisDef_98 l, a2 l⟩ := Subtype.ext (funext fun i => by simp [artinGaloisDef_98])
    have mvpoly_poly_eq_lem_1986 := (abs_le.1 (hB ⟨artinGaloisDef_98 (t • l), a2 _⟩).2).2
    have polynomial_rings_eq_lem_4406 := ((h1.1 _ _ (core_arithmetic_eq_lem_154 E θ M (artinGaloisDef_98 (t • l))) _ 0 (artin_galois_le_of_sum_lem_10 fun a => by
      obtain ⟨z, c, matrix_linear_mem_lem_1776, e⟩ := artin_galois_exists_lem_640 T M0 (M • t • l + fun i => ((a i : ℕ) : ℤ))
      refine ⟨MatrixLinearNs790.complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem M fun i => (a i : ℕ)) (matrix_linear_exists_lem 1 (t • l)) / 2) * z, 2 * (M * 1), c, by positivity, by
        rw [mul_pow, MatrixLinearNs790.D.combinatorics_graph_eq_of_matrix_lem_136 E M0 one_pos, mul_one, matrix_linear_mem_lem_1776, one_mul], ?_⟩
      rw [mul_assoc, ← e 0, artin_galois_lt_lem_932, artin_galois_eq_lem_4228 M0, matrix_linear_ne_zero_lem_858]
      simp [core_arithmetic_eq_lem_154, SchemesCurvesNs116, artinGaloisDef_26, exp_norm_eq_lem_52])).2 PolynomialRingsNs498 (artin_galois_ne_zero_lem_50 ((a1 _).1 (a2 _))).1).2
    rw [div_lt_iff₀ h] at ht
    nth_rw 1 2 [e] at mvpoly_poly_eq_lem_1986
    simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_zero, add_zero] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    nlinarith [mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ t * t by exact_mod_cast Nat.le_mul_self t) h.le]
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin r → ℤ) →ₗ[ℤ] 𝒜, ∀ n, (φ n : ι → ℝ) = v *ᵥ artinGaloisDef_98 n :=
    ⟨Fintype.linearCombination ℤ fun j => ⟨vᵀ j, (a1 _).2 (core_arithmetic_eq_lem_15176 j).1⟩, fun n => funext fun i => by
      simp [Fintype.linearCombination_apply, mulVec, dotProduct, artinGaloisDef_98, mul_comm]⟩
  have tor : ∀ n (e : ℕ) a, 0 < e → e • (v *ᵥ artinGaloisDef_98 n) = artinGaloisDef_98 a → √(B (φ n) (φ n)) = 0 := fun n e a e0 h => by
    have := polynomial_rings_ne_zero_of_matrix_abs_lem a (φ n)
    rw [show (⟨artinGaloisDef_98 a, a2 a⟩ : 𝒜) = e • φ n from Subtype.ext (h.symm.trans (by rw [← hφ]; rfl)), map_nsmul, LinearMap.smul_apply,
      smul_eq_zero] at this
    rw [this.resolve_left e0.ne', Real.sqrt_zero]
  have abelian_heights_eq_lem_3072 : ∀ n, √(B (φ n) (φ n)) * Y < 1 → ∃ (e : ℕ) (a : ι → ℤ), 0 < e ∧ e ≤ Y ∧ e • (v *ᵥ artinGaloisDef_98 n) = artinGaloisDef_98 a := by
    intro n hn
    obtain ⟨q, l, q0, h_le_hyp_13644, hq⟩ := card_abs_exists_lem_4 (v *ᵥ artinGaloisDef_98 n) CoreArithmeticNs3418
    refine ⟨q, -l, q0, h_le_hyp_13644.trans (hY ▸ (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right _ _)), ?_⟩
    obtain ⟨c1, c2, matrix_linear_eq_lem_12938⟩ := matrix_linear_ne_zero_lem_334 ι E J θ T
    obtain ⟨W, hW⟩ := matrix_linear_eq_lem_12938 ((N' : ℝ) • ((q : ℝ) • v *ᵥ artinGaloisDef_98 n + artinGaloisDef_98 l))
    by_contra ne
    obtain ⟨y, hy⟩ := c2 (nz ι E J θ g T ArtinGaloisNs2720) W (4 * R + 3) hW.1.1 (by
      rintro rfl
      refine ne ?_
      rw [← Nat.cast_smul_eq_nsmul ℝ, eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 hW.1.2.2).resolve_left (by positivity))]
      exact funext fun i => (Int.cast_neg _).symm)
    have IsValProdExistsPred := core_arithmetic_exists_lem_182 E J θ k η N' R ((N' : ℝ) • ((q : ℝ) • v *ᵥ artinGaloisDef_98 n + artinGaloisDef_98 l)) (fun i => M • y i) T MatrixLinearNs996 (by linarith) ?_
      (fun σ hσ N MatrixLinearNs996 => ?_) (fun N MatrixLinearNs996 cont_eq_lem_108 t ht => ?_) (fun P z => ?_) ?_
    · obtain ⟨ξ, h_step_hyp_62758, h⟩ := matrix_linear_le_lem_512 ι E J _ _ (nsmulAddMonoidHom N').range N' _ W MatrixLinearNs996 (fun a => ⟨a, rfl⟩)
        (fun i => (MatrixLinearNs790.matrix_linear_le_lem_136 ι E J).2.1 _ _ T.artin_galois_prop_lem_1672) hW fun m => (IsValProdExistsPred m).imp fun ξ h => ⟨h.1, by
          rintro j hj _ ⟨a, rfl⟩
          exact h.2 j (hj.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast MatrixLinearNs1918))) a⟩
      exact h_step_hyp_62758 (hy ξ (by simpa only [hN, matrix_linear_ne_lem_118 M0] using h))
    · have b := norm_sum_le_lem_18 hE (fun i j => (matrix_eq_zero_lem_168 i j).trans coreArithmeticDef_942) (b := 1 / (60 * R * (Fintype.card ι ^ 3 * x) + 1))
        (w := (N' : ℝ) • ((q : ℝ) • v *ᵥ artinGaloisDef_98 n + artinGaloisDef_98 l)) fun i => by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, le_div_iff₀ (by positivity)]
          refine le_of_eq_of_le ?_ (hq i)
          rw [hQ]
          push_cast
          ring
      refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
      rw [← mul_assoc, div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
      nlinarith [show (0 : ℝ) ≤ 60 * R * (Fintype.card ι ^ 3 * x) by positivity]
    · obtain ⟨u, c, h⟩ := G σ hσ N MatrixLinearNs996 n
      refine ⟨u, (q : ℤ) • c + (u *ᵥ l - l), ?_⟩
      simpa [show artinGaloisDef_98 (0 : ι → ℤ) = 0 from funext fun _ => Int.cast_zero, -nsmul_eq_mul, -zsmul_eq_mul, -smul_add] using
        c1 N σ u _ _ MatrixLinearNs996 (c1 N σ u _ c MatrixLinearNs996 h q l) N' 0
    · have e : (t : ℝ) • (N' : ℝ) • ((q : ℝ) • v *ᵥ artinGaloisDef_98 n + artinGaloisDef_98 l) = (t • N' • (q • φ n + ⟨artinGaloisDef_98 l, a2 l⟩) : 𝒜) := by
        simp [← hφ, Rat.cast_smul_eq_qsmul, Nat.cast_smul_eq_nsmul, -nsmul_eq_mul]
      rw [e]
      refine ((a3 _ (Subtype.prop _)).1 N MatrixLinearNs996 ((hN ▸ dvd_mul_right _ _).trans cont_eq_lem_108)).imp_right fun h => h.trans ?_
      have mvpoly_poly_eq_lem_1986 := (abs_le.1 (hB (t • N' • (q • φ n + ⟨artinGaloisDef_98 l, a2 l⟩))).2).1
      generalize absDef_560 (core_arithmetic_eq_lem_154 E θ M (Subtype.val _)) = z at mvpoly_poly_eq_lem_1986 ⊢
      simp only [map_smul, map_nsmul, map_add, LinearMap.smul_apply, LinearMap.add_apply, polynomial_rings_ne_zero_of_matrix_abs_lem, IsMatrixSumEqPred2 _ ⟨artinGaloisDef_98 l, _⟩,
        nsmul_eq_mul, Rat.smul_def, add_zero, mul_zero] at mvpoly_poly_eq_lem_1986
      have polynomial_rings_eq_lem_4406 : |(t : ℝ)| * N' * q ≤ Y := by
        exact_mod_cast (show |t| * N' * q ≤ R * N' * (Q ^ Fintype.card ι : ℕ) by gcongr).trans (by exact_mod_cast hY ▸ Nat.le_add_right _ _)
      have polynomial_rings_eq_lem_3516 := pow_le_one₀ (n := 2) (by positivity) ((mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_4406 (Real.sqrt_nonneg _)).trans hn.le)
      rw [mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (hB _).1] at polynomial_rings_eq_lem_3516
      nlinarith
    · obtain ⟨a, ha⟩ := lo P z
      refine ⟨(2 * (4 * R + 3)) • fun i => ((a i : ℕ) : ℤ), ha.trans ?_⟩
      rw [hN, mul_comm M, matrix_linear_ne_lem_118 (by positivity)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (norm_nonneg _)
    · have := log_le_lem_878 (a := c₂ * x) (η := η)
      rw [← hR, Nat.cast_mul] at this
      refine lt_of_le_of_lt ?_ this
      have := Real.log_nonneg (show (1 : ℝ) ≤ R + 1 by simp)
      gcongr
      exact_mod_cast dX.trans coreArithmeticDef_942
  clear n1 core_arithmetic_exists_lem_182 a3 hR hN hQ lo G p0 polynomial_rings_ne_zero_of_matrix_abs_lem
  have zmodDef_270 : (η : ℝ) ≤ Y := by exact_mod_cast hY ▸ Nat.le_add_left _ _
  rintro n ⟨e, a, e0, he⟩
  refine (rel (fun n => √(B (φ n) (φ n))) Y (by linarith) (fun a b => ?_) (fun t a => ?_) (fun j => ?_)
    (fun n h => (abelian_heights_eq_lem_3072 n h).elim fun e ⟨a, h⟩ => tor n e a h.1 h.2.2) n (tor n e a e0 he)).imp fun q h =>
      ⟨h.1, Submodule.span_mono (fun b hb => ?_) h.2⟩
  · rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (hB _).1, Real.sq_sqrt (hB _).1, mul_assoc,
      ← Real.sqrt_mul (hB _).1]
    simp only [map_add, LinearMap.add_apply, IsMatrixSumEqPred2 (φ b) (φ a)]
    linarith [Real.le_sqrt_of_sq_le (matrix_linear_le_lem_666 IsMatrixSumEqPred2 (fun x => (hB x).1) (φ a) (φ b))]
  · simp only [map_zsmul, LinearMap.smul_apply]
    rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self_eq_abs]
  · have mvpoly_poly_eq_lem_1986 := (abs_le.1 (hB (φ (Pi.single j 1))).2).2
    rw [hφ, show v *ᵥ artinGaloisDef_98 (Pi.single j 1) = vᵀ j from funext fun i => by
      simp [mulVec, dotProduct, artinGaloisDef_98, Pi.single_apply]] at mvpoly_poly_eq_lem_1986
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [(core_arithmetic_eq_lem_15176 j).2]
  · obtain ⟨e, a, e0, h⟩ := abelian_heights_eq_lem_3072 b (by rw [hb.1, zero_mul]; exact one_pos)
    exact ⟨fun j => (hb.2 j).trans (by push_cast; linarith), e, a, e0,
      by exact_mod_cast h.1.trans (Nat.le_add_left _ _), h.2⟩

end OptimalSubvarieties.MatrixLinearNs748
