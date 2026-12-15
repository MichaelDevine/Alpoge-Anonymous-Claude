import Proofs.CoreArithmetic.CoreArithmeticNs3844CoreArithmeticEq
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.CoreArithmeticNs3844
open Matrix Complex Filter Topology MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticNs4000 MatrixLinearNs2372.ComplexAnalyticNs108 MatrixLinearNs2372.CoreArithmeticNs3844
variable {g r : ℕ}

def matrixLinearDef_1552 (g : ℕ) : (Fin g → ℂ) →ₗ[ℂ] (artinGaloisDef_1040 g → ℂ) where
  toFun z := Sum.elim z 0
  map_add' a b := by ext (i | i) <;> simp
  map_smul' a b := by ext (i | i) <;> simp
theorem core_arithmetic_eq_zero_lem_804 (z : Fin g → ℂ) : matrixLinearDef_1552 g z ∘ .inl = z := rfl
theorem core_arithmetic_eq_zero_lem_722 (z : Fin g → ℂ) : matrixLinearDef_1552 g z ∘ .inr = 0 := rfl
def CoreArithmeticNs1748 (τ : ArtinGaloisNs1088 g) (x : artinGaloisDef_1040 g → ℂ) (z : Fin g → ℂ) : ℂ := artinGaloisDef_1422 τ (x + matrixLinearDef_1552 g z) * ex (-(x ∘ .inr ⬝ᵥ z) / 2)

theorem sum_eq_lem_1952 (τ : ArtinGaloisNs1088 g) (x : artinGaloisDef_1040 g → ℂ) (z : Fin g → ℂ) : CoreArithmeticNs1748 τ x z = ∑' n, ex ((submoduleDef_248 n - x ∘ .inr) ⬝ᵥ τ *ᵥ (submoduleDef_248 n - x ∘ .inr) / 2 +
    (submoduleDef_248 n - x ∘ .inr) ⬝ᵥ (x ∘ .inl + z) + x ∘ .inr ⬝ᵥ x ∘ .inl / 2) := by
  rw [CoreArithmeticNs1748, artinGaloisDef_1422, ← tsum_mul_right]
  congr 1; ext n
  have e1 : (x + matrixLinearDef_1552 g z) ∘ .inl = x ∘ .inl + z := rfl
  have e2 : (x + matrixLinearDef_1552 g z) ∘ .inr = x ∘ .inr := funext fun i => add_zero _
  rw [term, e1, e2, ← artin_galois_eq_lem_10166, dotProduct_add (x ∘ .inr)]
  congr 1; ring
theorem core_arithmetic_eq_lem_9878 (τ : ArtinGaloisNs1088 g) (x : artinGaloisDef_1040 g → ℂ) : CoreArithmeticNs1748 τ x 0 = artinGaloisDef_1422 τ x := by simp [CoreArithmeticNs1748, torus_fourier_ne_zero_lem]
theorem complex_analytic_eq_lem_968 (τ : ArtinGaloisNs1088 g) (x : artinGaloisDef_1040 g → ℂ) (z : Fin g → ℂ) : CoreArithmeticNs1748 τ (-x) (-z) = CoreArithmeticNs1748 τ x z := by
  rw [CoreArithmeticNs1748, CoreArithmeticNs1748, map_neg, ← neg_add, core_arithmetic_eq_lem_12048, show (-x) ∘ Sum.inr = -(x ∘ .inr) from rfl, neg_dotProduct_neg]
theorem core_arithmetic_eq_lem_2754 (τ : ArtinGaloisNs1088 g) (x : artinGaloisDef_1040 g → ℂ) (z : Fin g → ℂ) (n : ArtinGaloisFramesNs g) :
    CoreArithmeticNs1748 τ (x + submoduleDef_248 n) z = ex (sumDef_8 n / 2 + artinGaloisDef_26 (J (Fin g) ℤ) (submoduleDef_248 n) x / 2) * CoreArithmeticNs1748 τ x z := by
  rw [CoreArithmeticNs1748, CoreArithmeticNs1748, add_right_comm, matrix_linear_eq_lem_2644, show CoreArithmeticNs4000.polynomial_rings_prop_of_mvpoly_poly_lem_412 n = ex (sumDef_8 n / 2) by rw [CoreArithmeticNs4000.polynomial_rings_prop_of_mvpoly_poly_lem_412, matrix_linear_eq_lem_13424]; rfl, mul_right_comm,
    mul_comm (artinGaloisDef_1422 _ _), ← mul_assoc, complex_analytic_eq_lem_866, matrix_linear_eq_lem_11714 _ (matrixLinearDef_1552 g z), core_arithmetic_eq_zero_lem_804, core_arithmetic_eq_zero_lem_722, show (x + submoduleDef_248 n) ∘ Sum.inr = x ∘ .inr + submoduleDef_248 n ∘ .inr from rfl]
  simp only [← artin_galois_eq_lem_10166, add_dotProduct, dotProduct_zero]
  congr 2; ring
theorem core_arithmetic_prop_of_sum_lem_100 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) {a b c d y : artinGaloisDef_1040 g → ℂ} {p q s t w : Fin g → ℂ} (e : a + b + c + d + y + y = 0)
    (e' : p + q + s + t + w + w = 0) : 2 ^ g * (CoreArithmeticNs1748 τ a p * CoreArithmeticNs1748 τ b q * CoreArithmeticNs1748 τ c s * CoreArithmeticNs1748 τ d t) =
      ∑ m : artinGaloisDef_1040 g → Fin 2, ex (artinGaloisDef_26 (J (Fin g) ℤ) y (submoduleDef_248 (coreArithmeticDef_20 m)) / 2) *
        (CoreArithmeticNs1748 τ (a + y + (2 : ℂ)⁻¹ • submoduleDef_248 (coreArithmeticDef_20 m)) (p + w) * CoreArithmeticNs1748 τ (b + y + (2 : ℂ)⁻¹ • submoduleDef_248 (coreArithmeticDef_20 m)) (q + w) *
          CoreArithmeticNs1748 τ (c + y + (2 : ℂ)⁻¹ • submoduleDef_248 (coreArithmeticDef_20 m)) (s + w) * CoreArithmeticNs1748 τ (d + y + (2 : ℂ)⁻¹ • submoduleDef_248 (coreArithmeticDef_20 m)) (t + w)) := by
  have R := core_arithmetic_prop_of_sum_lem_62 h (a := a + matrixLinearDef_1552 g p) (b := b + matrixLinearDef_1552 g q) (c := c + matrixLinearDef_1552 g s) (d := d + matrixLinearDef_1552 g t) (y := y + matrixLinearDef_1552 g w) (by
    have := congrArg (matrixLinearDef_1552 g) e'
    simp only [map_add, map_zero] at this
    linear_combination e + this)
  have e2 : a ∘ .inr + b ∘ .inr + c ∘ .inr + d ∘ .inr + y ∘ .inr + y ∘ .inr = 0 := congrArg (· ∘ Sum.inr) e
  simp only [CoreArithmeticNs1748]
  refine Eq.trans (by ring) ((congrArg (· * (ex (-(a ∘ .inr ⬝ᵥ p) / 2) * ex (-(b ∘ .inr ⬝ᵥ q) / 2) * ex (-(c ∘ .inr ⬝ᵥ s) / 2) *
    ex (-(d ∘ .inr ⬝ᵥ t) / 2))) R).trans ((Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun m _ => ?_)))
  generalize submoduleDef_248 (coreArithmeticDef_20 m) = μ
  have u : ∀ x z, x + y + (2 : ℂ)⁻¹ • μ + matrixLinearDef_1552 g (z + w) = x + matrixLinearDef_1552 g z + (y + matrixLinearDef_1552 g w) + (2 : ℂ)⁻¹ • μ := fun x z => by
    rw [map_add]; abel
  have core_arithmetic_le_lem_5742 : ∀ x : artinGaloisDef_1040 g → ℂ, (x + y + (2 : ℂ)⁻¹ • μ) ∘ .inr = x ∘ .inr + y ∘ .inr + (2 : ℂ)⁻¹ • μ ∘ .inr := fun _ => rfl
  have r1 := core_arithmetic_eq_lem_19882 e2 e'
  have matrix_linear_le_lem_1950 := congrArg (μ ∘ .inr ⬝ᵥ ·) e'
  rw [u, u, u, u, mul_mul_mul_comm (artinGaloisDef_1422 _ _), mul_mul_mul_comm (_ * artinGaloisDef_1422 _ _), mul_mul_mul_comm (_ * artinGaloisDef_1422 _ _), mul_right_comm,
    ← mul_assoc (ex (artinGaloisDef_26 _ y _ / 2)), mul_right_comm (ex (artinGaloisDef_26 _ y _ / 2))]
  simp only [← artin_galois_eq_lem_10166, core_arithmetic_le_lem_5742, complex_analytic_eq_lem_564, matrix_linear_eq_lem_11714 (matrixLinearDef_1552 g w), add_dotProduct _ (_ • _), smul_dotProduct, dotProduct_add (μ ∘ .inr), core_arithmetic_eq_zero_lem_804, core_arithmetic_eq_zero_lem_722,
    zero_dotProduct, dotProduct_zero, dotProduct_comm w, smul_eq_mul] at matrix_linear_le_lem_1950 ⊢
  congr 2
  linear_combination r1 / 2 + matrix_linear_le_lem_1950 / 4
theorem core_arithmetic_exists_lem_952 {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (x : artinGaloisDef_1040 g → ℂ) (z : Fin g → ℂ) : ∃ m, CoreArithmeticNs1748 τ (x + (2 : ℂ)⁻¹ • submoduleDef_248 m) z ≠ 0 := by
  by_contra! z0
  replace z0 : ∀ m, artinGaloisDef_1422 τ (x + matrixLinearDef_1552 g z + (2 : ℂ)⁻¹ • submoduleDef_248 m) = 0 := fun m =>
    add_right_comm x _ _ ▸ (mul_eq_zero.1 (z0 m)).resolve_right (torus_fourier_ne_zero_lem_4 _)
  generalize x + matrixLinearDef_1552 g z = x at z0
  obtain ⟨p, hp⟩ := Function.ne_iff.1 (matrix_linear_ne_zero_lem_256 hτ)
  replace hp : artinGaloisDef_1422 τ p ≠ 0 := hp
  have matrix_linear_eq_lem_6810 := fun p => ((matrix_linear_eq_lem_9872 hτ).2 p (-(x + x))).differentiableOn.analyticOnNhd isOpen_univ
  rcases (matrix_linear_eq_lem_6810 (x + x + p)).eq_zero_or_eq_zero_of_mul_eq_zero (matrix_linear_eq_lem_6810 p) (fun t _ => by
    have := core_arithmetic_prop_of_sum_lem_62 hτ (a := x + x + p + t • -(x + x)) (b := p + t • -(x + x)) (c := p) (d := -p)
      (y := -(x + (p + t • -(x + x)))) (by abel)
    rw [show x + x + p + t • -(x + x) + -(x + (p + t • -(x + x))) = x by abel] at this
    simpa only [z0, core_arithmetic_eq_lem_12048, zero_mul, mul_zero, Finset.sum_const_zero, mul_eq_zero, hp, or_false,
      pow_ne_zero g (two_ne_zero' ℂ), false_or] using this) isPreconnected_univ with w | w
  · exact hp (by simpa only [one_smul, add_neg_cancel_comm] using w 1 trivial)
  · exact hp (by simpa using w 0 trivial)
theorem core_arithmetic_eq_of_diff_lem_2 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (x : artinGaloisDef_1040 g → ℂ) (z v : Fin g → ℂ) :
    Differentiable ℂ fun s : ℂ => CoreArithmeticNs1748 τ x (z + s • v) := by
  simp only [CoreArithmeticNs1748, map_add, map_smul, ← add_assoc, dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact ((matrix_linear_eq_lem_9872 h).2 _ _).mul (by fun_prop)

theorem core_arithmetic_exists_lem_816 (a : ℂ) (n : ℕ) : ex a ^ n = ex (n * a) := by rw [← zpow_natCast, ← polynomial_rings_eq_lem_1718, Int.cast_natCast]
theorem matrix_linear_exists_of_poly_lem {M : ℕ} (h : 0 < M) (k : ℤ) : ∃ n : ℕ, ex (1 / (8 * M ^ 2)) ^ n = ex (k / (2 * M)) := by
  obtain ⟨n, s, e⟩ : ∃ (n : ℕ) (s : ℤ), n = k + 2 * M * s := ⟨(k % (2 * M)).toNat, -(k / (2 * M)), by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_def]; ring⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  refine ⟨4 * M * n, (core_arithmetic_exists_lem_816 _ _).trans (complex_analytic_exists_lem_2 s ?_)⟩
  have e := congrArg (Int.cast : ℤ → ℂ) e
  push_cast at e ⊢
  rw [e]; field_simp; ring
def linearRecurrenceDef_38 {M : ℕ} (c : MatrixLinearNs1568 g M) : ArtinGaloisFramesNs g := fun i => ((c i : ℕ) : ℤ)
def core_arithmetic_eq_lem_5630 (M : ℕ) (τ : ArtinGaloisNs1088 g) (a : ArtinGaloisFramesNs g) : (Fin g → ℂ) → ℂ := CoreArithmeticNs1748 τ ((M : ℂ)⁻¹ • submoduleDef_248 a)
theorem core_arithmetic_eq_lem_25502 (M : ℕ) (τ : ArtinGaloisNs1088 g) (a : ArtinGaloisFramesNs g) (z : Fin g → ℂ) : core_arithmetic_eq_lem_5630 M τ (-a) (-z) = core_arithmetic_eq_lem_5630 M τ a z := by
  rw [core_arithmetic_eq_lem_5630, core_arithmetic_eq_lem_5630, map_neg, smul_neg, complex_analytic_eq_lem_968]
theorem core_arithmetic_exists_lem_1064 {M : ℕ} (τ : ArtinGaloisNs1088 g) (c : MatrixLinearNs1568 g M) : core_arithmetic_eq_lem_5630 M τ (linearRecurrenceDef_38 c) 0 = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c :=
  (core_arithmetic_eq_lem_9878 _ _).trans ((core_arithmetic_eq_lem_11898 τ (linearRecurrenceDef_38 c) M).symm.trans (by simp [matrix_linear_eq_zero_of_mvpoly_poly_lem_124, linearRecurrenceDef_38]))
theorem zmodZmodDef {M : ℕ} (h : 0 < M) (a : ArtinGaloisFramesNs g) : ∃ (c : MatrixLinearNs1568 g M) (k : ℤ), (∀ i, (M : ℤ) ∣ a i - linearRecurrenceDef_38 c i) ∧
    ∀ τ z, core_arithmetic_eq_lem_5630 M τ a z = ex (k / (2 * M)) * core_arithmetic_eq_lem_5630 M τ (linearRecurrenceDef_38 c) z := by
  have m0 : (0 : ℤ) < M := Int.natCast_pos.2 h
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  obtain ⟨c, n, rfl⟩ : ∃ (c : MatrixLinearNs1568 g M) (n : ArtinGaloisFramesNs g), a = linearRecurrenceDef_38 c + (M : ℤ) • n :=
    ⟨fun i => ⟨(a i % M).toNat, (Int.toNat_lt (Int.emod_nonneg _ m0.ne')).2 (Int.emod_lt_of_pos _ m0)⟩, fun i => a i / M,
      funext fun i => (Int.emod_add_mul_ediv _ _).symm.trans
        (congrArg (· + _) (Int.toNat_of_nonneg (Int.emod_nonneg _ m0.ne')).symm)⟩
  refine ⟨c, M * sumDef_8 n + coreArithmeticDef_62 n (linearRecurrenceDef_38 c), fun i => ⟨n i, add_sub_cancel_left _ _⟩, fun τ z => ?_⟩
  rw [core_arithmetic_eq_lem_5630, core_arithmetic_eq_lem_5630, map_add, matrix_eq_lem_2930, smul_add, Int.cast_natCast, inv_smul_smul₀ this, core_arithmetic_eq_lem_2754, complex_analytic_eq_zero_lem_10, core_arithmetic_ne_zero_lem_88]
  congr 2; push_cast; field_simp
theorem det_eq_lem_278 {h : ℕ} (h0 : 0 < h) {κ : Type} (a m : κ → ℤ) :
    (((2 * h : ℕ) : ℂ))⁻¹ • submoduleDef_248 (a + (h : ℤ) • m) = (((2 * h : ℕ) : ℂ))⁻¹ • submoduleDef_248 a + (2 : ℂ)⁻¹ • submoduleDef_248 m := by
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  rw [map_add, matrix_eq_lem_2930, smul_add, smul_smul]; congr 2; push_cast; field_simp
theorem IsSubmoduleIffPred {M : ℕ} (h4 : 4 ∣ M) (h : 0 < M) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (a : ArtinGaloisFramesNs g) :
    ∃ p : MatrixLinearNs1568 g M, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ p ≠ 0 ∧ ∀ i, 2 ∣ a i + linearRecurrenceDef_38 p i := by
  obtain ⟨q, rfl⟩ : ∃ q, M = 2 * (2 * q) := h4.imp fun _ e => by omega
  obtain ⟨m, hm⟩ := core_arithmetic_exists_lem_952 hτ ((((2 * (2 * q) : ℕ) : ℂ))⁻¹ • submoduleDef_248 a) 0
  rw [← det_eq_lem_278 (by omega)] at hm
  obtain ⟨p, k, d, e⟩ := zmodZmodDef h (a + ((2 * q : ℕ) : ℤ) • m)
  refine ⟨p, core_arithmetic_exists_lem_1064 τ p ▸ right_ne_zero_of_mul ((e τ 0).symm.trans_ne hm), fun i => ?_⟩
  obtain ⟨t, ht⟩ := d i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht
  push_cast at ht
  exact ⟨2 * q * t - q * m i + linearRecurrenceDef_38 p i, by linear_combination ht⟩
theorem core_arithmetic_exists_lem_700 {M : ℕ} (h2 : 2 ∣ M) (h : 0 < M) {a b c d s : ArtinGaloisFramesNs g} (e : a + b + c + d = s + s) :
    ∃ (n : (artinGaloisDef_1040 g → Fin 2) → ℕ) (p : (artinGaloisDef_1040 g → Fin 2) → Fin 4 → MatrixLinearNs1568 g M), ∀ τ ∈ absDef_314 g, ∀ x y z u w, x + y + z + u + w + w = 0 →
      2 ^ g * (core_arithmetic_eq_lem_5630 M τ a x * core_arithmetic_eq_lem_5630 M τ b y * core_arithmetic_eq_lem_5630 M τ c z * core_arithmetic_eq_lem_5630 M τ d u) = ∑ η, ex (1 / (8 * M ^ 2)) ^ n η *
        (core_arithmetic_eq_lem_5630 M τ (linearRecurrenceDef_38 (p η 0)) (-(z + w)) * core_arithmetic_eq_lem_5630 M τ (linearRecurrenceDef_38 (p η 1)) (-(u + w)) * core_arithmetic_eq_lem_5630 M τ (linearRecurrenceDef_38 (p η 2)) (x + w) *
          core_arithmetic_eq_lem_5630 M τ (linearRecurrenceDef_38 (p η 3)) (-(y + w))) := by
  obtain ⟨q, rfl⟩ := h2
  choose C k _ H using zmodZmodDef (g := g) h
  choose N hN using matrix_linear_exists_of_poly_lem h
  let f : ArtinGaloisFramesNs g → (artinGaloisDef_1040 g → Fin 2) → ArtinGaloisFramesNs g := fun a η => a + -s + (q : ℤ) • coreArithmeticDef_20 η
  refine ⟨fun η => N (coreArithmeticDef_62 (-s) (coreArithmeticDef_20 η) + k (f a η) + k (-f b η) + k (-f c η) + k (-f d η)),
    fun η => ![C (-f c η), C (-f d η), C (f a η), C (-f b η)], fun τ hτ x y z u w e' => ?_⟩
  refine (core_arithmetic_prop_of_sum_lem_100 hτ (y := (((2 * q : ℕ) : ℂ))⁻¹ • submoduleDef_248 (-s)) (by
    simp only [← smul_add, ← map_add]; rw [e]; simp) e').trans (Finset.sum_congr rfl fun η _ => ?_)
  simp only [← smul_add, ← map_add, ← det_eq_lem_278 (show 0 < q by omega)]
  change _ * (core_arithmetic_eq_lem_5630 _ τ (f a η) _ * core_arithmetic_eq_lem_5630 _ τ (f b η) _ * core_arithmetic_eq_lem_5630 _ τ (f c η) _ * core_arithmetic_eq_lem_5630 _ τ (f d η) _) = _ * (core_arithmetic_eq_lem_5630 _ τ (linearRecurrenceDef_38 (C (-f c η))) _ *
    core_arithmetic_eq_lem_5630 _ τ (linearRecurrenceDef_38 (C (-f d η))) _ * core_arithmetic_eq_lem_5630 _ τ (linearRecurrenceDef_38 (C (f a η))) _ * core_arithmetic_eq_lem_5630 _ τ (linearRecurrenceDef_38 (C (-f b η))) _)
  rw [← core_arithmetic_eq_lem_25502 _ _ (f b η), ← core_arithmetic_eq_lem_25502 _ _ (f c η), ← core_arithmetic_eq_lem_25502 _ _ (f d η), H (f a η), H (-f b η), H (-f c η), H (-f d η), hN,
    complex_analytic_eq_lem_218, core_arithmetic_ne_zero_lem_88]
  simp only [Int.cast_add, add_div, artin_galois_eq_lem_10166]
  rw [inv_mul_eq_div, div_div, mul_comm _ (2 : ℂ)]
  ring

abbrev polynomial_rings_eq_lem_3520 {R : Type} (Y : artinGaloisDef_1040 (g + r) → R) : artinGaloisDef_1040 g → R := Y ∘ Sum.map (Fin.castAdd r) (Fin.castAdd r)
abbrev artinGaloisDef_44 {R : Type} (Y : artinGaloisDef_1040 (g + r) → R) : Fin r → R := (Y ∘ .inl) ∘ Fin.natAdd g
abbrev core_arithmetic_le_lem_90 {R : Type} (Y : artinGaloisDef_1040 (g + r) → R) : Fin r → R := (Y ∘ .inr) ∘ Fin.natAdd g
theorem core_arithmetic_eq_lem_15664 (u v : Fin (g + r) → ℂ) :
    u ⬝ᵥ v = u ∘ Fin.castAdd r ⬝ᵥ v ∘ Fin.castAdd r + u ∘ Fin.natAdd g ⬝ᵥ v ∘ Fin.natAdd g := Fin.sum_univ_add _
theorem core_arithmetic_eq_lem_22964 (X Y : artinGaloisDef_1040 (g + r) → ℂ) :
    artinGaloisDef_26 (J _ ℤ) X Y = artinGaloisDef_26 (J _ ℤ) (polynomial_rings_eq_lem_3520 X) (polynomial_rings_eq_lem_3520 Y) + (core_arithmetic_le_lem_90 X ⬝ᵥ artinGaloisDef_44 Y - artinGaloisDef_44 X ⬝ᵥ core_arithmetic_le_lem_90 Y) := by
  rw [matrix_linear_eq_lem_11714, matrix_linear_eq_lem_11714, core_arithmetic_eq_lem_15664, core_arithmetic_eq_lem_15664]
  change -(polynomial_rings_eq_lem_3520 X ∘ .inl ⬝ᵥ polynomial_rings_eq_lem_3520 Y ∘ .inr + _) + (polynomial_rings_eq_lem_3520 X ∘ .inr ⬝ᵥ polynomial_rings_eq_lem_3520 Y ∘ .inl + _) = _
  ring
def IsCoreArithmeticEqPred2394 (T : ArtinGaloisNs1088 (g + r)) (Y : artinGaloisDef_1040 (g + r) → ℂ) : ℂ :=
  CoreArithmeticNs1748 (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) (polynomial_rings_eq_lem_3520 Y) (-(T.submatrix (Fin.castAdd r) (Fin.natAdd g) *ᵥ core_arithmetic_le_lem_90 Y)) *
    ex (core_arithmetic_le_lem_90 Y ⬝ᵥ (T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ core_arithmetic_le_lem_90 Y - artinGaloisDef_44 Y) / 2)
theorem sum_eq_lem_2026 {T : ArtinGaloisNs1088 (g + r)} (h : T.IsSymm) (Y : artinGaloisDef_1040 (g + r) → ℂ) (U : (Fin g → ℤ) → Fin (g + r) → ℂ)
    (h1 : ∀ n, U n ∘ Fin.castAdd r = submoduleDef_248 n - polynomial_rings_eq_lem_3520 Y ∘ .inr) (h2 : ∀ n, U n ∘ Fin.natAdd g = -core_arithmetic_le_lem_90 Y) :
    IsCoreArithmeticEqPred2394 T Y = ∑' n, ex (U n ⬝ᵥ T *ᵥ U n / 2 + U n ⬝ᵥ Y ∘ .inl + Y ∘ .inr ⬝ᵥ Y ∘ .inl / 2) := by
  rw [IsCoreArithmeticEqPred2394, sum_eq_lem_1952, ← tsum_mul_right]
  congr 1; ext n
  have a : ∀ {k : ℕ} (f : Fin k → _), (T *ᵥ U n) ∘ f = T.submatrix f (Fin.castAdd r) *ᵥ U n ∘ Fin.castAdd r +
      T.submatrix f (Fin.natAdd g) *ᵥ U n ∘ Fin.natAdd g := fun f => funext fun i => core_arithmetic_eq_lem_15664 _ _
  have b : T.submatrix (Fin.natAdd g) (Fin.castAdd r) = (T.submatrix (Fin.castAdd r) (Fin.natAdd g))ᵀ := by
    rw [transpose_submatrix, h.eq]
  rw [← artin_galois_eq_lem_10166, core_arithmetic_eq_lem_15664 (U n), core_arithmetic_eq_lem_15664 (U n), core_arithmetic_eq_lem_15664 (Y ∘ .inr), a, a, b, h1, h2, mulVec_transpose]
  change ex _ = ex (_ + (_ ⬝ᵥ polynomial_rings_eq_lem_3520 Y ∘ .inl + _) + (polynomial_rings_eq_lem_3520 Y ∘ .inr ⬝ᵥ polynomial_rings_eq_lem_3520 Y ∘ .inl + _) / 2)
  generalize submoduleDef_248 n - polynomial_rings_eq_lem_3520 Y ∘ .inr = u
  simp only [dotProduct_add, dotProduct_sub, mulVec_neg, dotProduct_neg, neg_dotProduct, dotProduct_comm _ (u ᵥ* _),
    ← dotProduct_mulVec]
  congr 1; ring
theorem core_arithmetic_eq_zero_lem_1026 (T : ArtinGaloisNs1088 (g + r)) (Y : artinGaloisDef_1040 (g + r) → ℂ) : IsCoreArithmeticEqPred2394 T (-Y) = IsCoreArithmeticEqPred2394 T Y := by
  rw [IsCoreArithmeticEqPred2394, IsCoreArithmeticEqPred2394, show polynomial_rings_eq_lem_3520 (-Y) = -polynomial_rings_eq_lem_3520 Y from rfl, show core_arithmetic_le_lem_90 (-Y) = -core_arithmetic_le_lem_90 Y from rfl, show artinGaloisDef_44 (-Y) = -artinGaloisDef_44 Y from rfl, mulVec_neg,
    mulVec_neg, complex_analytic_eq_lem_968, ← neg_sub', neg_dotProduct_neg]
theorem core_arithmetic_eq_lem_1562 (T : ArtinGaloisNs1088 (g + r)) {Y : artinGaloisDef_1040 (g + r) → ℂ} (h : core_arithmetic_le_lem_90 Y = 0) :
    IsCoreArithmeticEqPred2394 T Y = artinGaloisDef_1422 (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) (polynomial_rings_eq_lem_3520 Y) := by
  simp [IsCoreArithmeticEqPred2394, h, core_arithmetic_eq_lem_9878, torus_fourier_ne_zero_lem]
theorem core_arithmetic_eq_lem_534 (T : ArtinGaloisNs1088 (g + r)) (Y : artinGaloisDef_1040 (g + r) → ℂ) {D : artinGaloisDef_1040 (g + r) → ℂ} {n : ArtinGaloisFramesNs g} (h1 : polynomial_rings_eq_lem_3520 D = submoduleDef_248 n) (h2 : core_arithmetic_le_lem_90 D = 0) :
    IsCoreArithmeticEqPred2394 T (Y + D) = ex (sumDef_8 n / 2 + artinGaloisDef_26 (J _ ℤ) D Y / 2) * IsCoreArithmeticEqPred2394 T Y := by
  rw [IsCoreArithmeticEqPred2394, IsCoreArithmeticEqPred2394, show polynomial_rings_eq_lem_3520 (Y + D) = polynomial_rings_eq_lem_3520 Y + polynomial_rings_eq_lem_3520 D from rfl, show core_arithmetic_le_lem_90 (Y + D) = core_arithmetic_le_lem_90 Y + core_arithmetic_le_lem_90 D from rfl,
    show artinGaloisDef_44 (Y + D) = artinGaloisDef_44 Y + artinGaloisDef_44 D from rfl, core_arithmetic_eq_lem_22964, h1, h2, add_zero, core_arithmetic_eq_lem_2754, mul_right_comm, mul_comm (CoreArithmeticNs1748 _ _ _), ← mul_assoc]
  simp only [← artin_galois_eq_lem_10166, dotProduct_add, dotProduct_sub, zero_dotProduct, dotProduct_comm (artinGaloisDef_44 D)]
  congr 2; ring
section
variable {T : ArtinGaloisNs1088 (g + r)} (h : T.submatrix (Fin.castAdd r) (Fin.castAdd r) ∈ absDef_314 g) {H : ArtinGaloisFramesNs g → artinGaloisDef_1040 (g + r) → ℂ}
  (h1 : ∀ m, polynomial_rings_eq_lem_3520 (H m) = submoduleDef_248 m) (h2 : ∀ m, core_arithmetic_le_lem_90 (H m) = 0) (h3 : ∀ m, artinGaloisDef_44 (H m) = 0)
include h1 h2 h3
theorem core_arithmetic_eq_lem_10322 (Y : artinGaloisDef_1040 (g + r) → ℂ) (m : ArtinGaloisFramesNs g) : IsCoreArithmeticEqPred2394 T (Y + (2 : ℂ)⁻¹ • H m) =
    CoreArithmeticNs1748 (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) (polynomial_rings_eq_lem_3520 Y + (2 : ℂ)⁻¹ • submoduleDef_248 m)
      (-(T.submatrix (Fin.castAdd r) (Fin.natAdd g) *ᵥ core_arithmetic_le_lem_90 Y)) *
    ex (core_arithmetic_le_lem_90 Y ⬝ᵥ (T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ core_arithmetic_le_lem_90 Y - artinGaloisDef_44 Y) / 2) := by
  rw [IsCoreArithmeticEqPred2394, show polynomial_rings_eq_lem_3520 (Y + (2 : ℂ)⁻¹ • H m) = polynomial_rings_eq_lem_3520 Y + (2 : ℂ)⁻¹ • polynomial_rings_eq_lem_3520 (H m) from rfl,
    show core_arithmetic_le_lem_90 (Y + (2 : ℂ)⁻¹ • H m) = core_arithmetic_le_lem_90 Y + (2 : ℂ)⁻¹ • core_arithmetic_le_lem_90 (H m) from rfl,
    show artinGaloisDef_44 (Y + (2 : ℂ)⁻¹ • H m) = artinGaloisDef_44 Y + (2 : ℂ)⁻¹ • artinGaloisDef_44 (H m) from rfl, h1, h2, h3, smul_zero, add_zero, add_zero]
include h
theorem sum_exists_lem_38 (Y : artinGaloisDef_1040 (g + r) → ℂ) : ∃ m, IsCoreArithmeticEqPred2394 T (Y + (2 : ℂ)⁻¹ • H m) ≠ 0 :=
  (core_arithmetic_exists_lem_952 h _ _).imp fun m a => (core_arithmetic_eq_lem_10322 h1 h2 h3 Y m).trans_ne (mul_ne_zero a (torus_fourier_ne_zero_lem_4 _))
theorem core_arithmetic_prop_of_sum_lem_54 {a b c d y : artinGaloisDef_1040 (g + r) → ℂ} (e : a + b + c + d + y + y = 0) :
    2 ^ g * (IsCoreArithmeticEqPred2394 T a * IsCoreArithmeticEqPred2394 T b * IsCoreArithmeticEqPred2394 T c * IsCoreArithmeticEqPred2394 T d) = ∑ m : artinGaloisDef_1040 g → Fin 2, ex (artinGaloisDef_26 (J _ ℤ) y (H (coreArithmeticDef_20 m)) / 2) *
      (IsCoreArithmeticEqPred2394 T (a + y + (2 : ℂ)⁻¹ • H (coreArithmeticDef_20 m)) * IsCoreArithmeticEqPred2394 T (b + y + (2 : ℂ)⁻¹ • H (coreArithmeticDef_20 m)) * IsCoreArithmeticEqPred2394 T (c + y + (2 : ℂ)⁻¹ • H (coreArithmeticDef_20 m)) *
        IsCoreArithmeticEqPred2394 T (d + y + (2 : ℂ)⁻¹ • H (coreArithmeticDef_20 m))) := by
  have e1 : polynomial_rings_eq_lem_3520 a + polynomial_rings_eq_lem_3520 b + polynomial_rings_eq_lem_3520 c + polynomial_rings_eq_lem_3520 d + polynomial_rings_eq_lem_3520 y + polynomial_rings_eq_lem_3520 y = 0 := congrArg polynomial_rings_eq_lem_3520 e
  have e2 : core_arithmetic_le_lem_90 a + core_arithmetic_le_lem_90 b + core_arithmetic_le_lem_90 c + core_arithmetic_le_lem_90 d + core_arithmetic_le_lem_90 y + core_arithmetic_le_lem_90 y = 0 := congrArg core_arithmetic_le_lem_90 e
  have matrix_linear_eq_lem_9940 : artinGaloisDef_44 a + artinGaloisDef_44 b + artinGaloisDef_44 c + artinGaloisDef_44 d + artinGaloisDef_44 y + artinGaloisDef_44 y = 0 := congrArg artinGaloisDef_44 e
  have x1 : ∀ x, polynomial_rings_eq_lem_3520 (x + y) = polynomial_rings_eq_lem_3520 x + polynomial_rings_eq_lem_3520 y := fun _ => rfl
  have core_arithmetic_le_lem_5742 : ∀ x, core_arithmetic_le_lem_90 (x + y) = core_arithmetic_le_lem_90 x + core_arithmetic_le_lem_90 y := fun _ => rfl
  have core_arithmetic_le_lem_5916 : ∀ x, artinGaloisDef_44 (x + y) = artinGaloisDef_44 x + artinGaloisDef_44 y := fun _ => rfl
  simp only [core_arithmetic_eq_lem_10322 h1 h2 h3, core_arithmetic_eq_lem_22964, h1, h2, h3, dotProduct_zero, sub_zero, add_zero, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, mulVec_add, neg_add,
    add_sub_add_comm]
  simp only [IsCoreArithmeticEqPred2394]
  generalize T.submatrix (Fin.castAdd r) (Fin.natAdd g) = Z, T.submatrix (Fin.natAdd g) (Fin.natAdd g) = W
  have z := congrArg (Z *ᵥ ·) e2
  have w := congrArg (W *ᵥ ·) e2
  simp only [mulVec_add, mulVec_zero] at z w
  have R := core_arithmetic_prop_of_sum_lem_100 h e1 (p := -(Z *ᵥ core_arithmetic_le_lem_90 a)) (q := -(Z *ᵥ core_arithmetic_le_lem_90 b)) (s := -(Z *ᵥ core_arithmetic_le_lem_90 c)) (t := -(Z *ᵥ core_arithmetic_le_lem_90 d)) (w := -(Z *ᵥ core_arithmetic_le_lem_90 y))
    (by linear_combination -z)
  have q := congrArg (fun t => ex (t / 2)) (core_arithmetic_eq_lem_19882 e2 (a' := W *ᵥ core_arithmetic_le_lem_90 a - artinGaloisDef_44 a) (b' := W *ᵥ core_arithmetic_le_lem_90 b - artinGaloisDef_44 b) (c' := W *ᵥ core_arithmetic_le_lem_90 c - artinGaloisDef_44 c)
    (d' := W *ᵥ core_arithmetic_le_lem_90 d - artinGaloisDef_44 d) (p' := W *ᵥ core_arithmetic_le_lem_90 y - artinGaloisDef_44 y) (by linear_combination w - matrix_linear_eq_lem_9940))
  simp only [add_div, artin_galois_eq_lem_10166] at q
  refine Eq.trans (by ring) ((congrArg₂ (· * ·) R q.symm).trans ((Finset.sum_mul _ _ _).trans
    (Finset.sum_congr rfl fun m _ => by ring)))
end

end OptimalSubvarieties.CoreArithmeticNs3844
