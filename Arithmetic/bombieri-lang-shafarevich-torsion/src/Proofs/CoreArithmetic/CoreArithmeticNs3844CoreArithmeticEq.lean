import Proofs.MatrixLinear.CoreArithmeticNs4000Term
import Proofs.CoreArithmetic.ComplexAnalyticNs108ArtinGaloisFrames
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs3844
open Matrix Complex MatrixLinearNs2372.CoreArithmeticNs4000 MatrixLinearNs2372.ComplexAnalyticNs108
variable {g : ℕ}

theorem core_arithmetic_eq_lem_19882 {a b c d p a' b' c' d' p' : Fin g → ℂ} (h : a + b + c + d + p + p = 0) (h' : a' + b' + c' + d' + p' + p' = 0) :
    (a + p) ⬝ᵥ (a' + p') + (b + p) ⬝ᵥ (b' + p') + (c + p) ⬝ᵥ (c' + p') + (d + p) ⬝ᵥ (d' + p') =
      a ⬝ᵥ a' + b ⬝ᵥ b' + c ⬝ᵥ c' + d ⬝ᵥ d' := by
  have e1 := congrArg (· ⬝ᵥ p') h
  have e2 := congrArg (p ⬝ᵥ ·) h'
  simp only [add_dotProduct, dotProduct_add, zero_dotProduct, dotProduct_zero] at e1 e2 ⊢
  linear_combination e1 + e2

theorem sum_eq_lem_842 : ex (1 / 2) = -1 := by
  rw [ex, ← exp_pi_mul_I]; congr 1; ring

theorem sum_eq_lem_1960 (s : Fin g → ℤ) (f : (Fin g → Fin 2) → ℂ) (α : Fin g → Fin 2) (h : ∀ j, s j % 2 = (α j : ℕ)) :
    ∑ m : artinGaloisDef_1040 g → Fin 2, f (m ∘ .inr) * ex (∑ j, ((m (.inl j) : ℕ) : ℂ) * ((s j - (m (.inr j) : ℕ)) / 2)) = 2 ^ g * f α := by
  have e : ∀ t : Fin g → ℂ, ∑ β : Fin g → Fin 2, ex (∑ j, ((β j : ℕ) : ℂ) * t j) = ∏ j, (1 + ex (t j)) := fun t => by
    have := Fintype.prod_sum fun (j : Fin g) (b : Fin 2) => ex (((b : ℕ) : ℂ) * t j)
    simpa [ex, Finset.mul_sum, exp_sum] using this.symm
  rw [← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type_right]
  change ∑ a : Fin g → Fin 2, ∑ β : Fin g → Fin 2, f a * ex (∑ j, ((β j : ℕ) : ℂ) * ((s j - (a j : ℕ)) / 2)) = _
  simp only [← Finset.mul_sum, e]
  rw [Finset.sum_eq_single α (fun a _ ne => ?_) (by simp), mul_comm, Finset.prod_congr (g := fun _ => (2 : ℂ)) rfl fun j _ => ?_]
  · simp
  · obtain ⟨r, hr⟩ : ∃ r, s j = 2 * r + (α j : ℕ) := ⟨s j / 2, by have := h j; omega⟩
    rw [complex_analytic_exists_lem_2 (b := 0) r (by rw [hr]; push_cast; ring), torus_fourier_ne_zero_lem]; norm_num
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
    obtain ⟨r, hr⟩ : ∃ r, s j = 2 * r + 1 + (a j : ℕ) := ⟨(s j - (a j : ℕ)) / 2, by have := h j; omega⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    rw [complex_analytic_exists_lem_2 (b := 1 / 2) r (by rw [hr]; push_cast; ring), sum_eq_lem_842]; norm_num

abbrev CoreArithmeticNs2932 (g : ℕ) := (((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ)) × (Fin g → ℤ)
theorem has_sum_eq_lem_46 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (a b c d : artinGaloisDef_1040 g → ℂ) :
    HasSum (fun n : CoreArithmeticNs2932 g => term τ a n.1.1.1 * term τ b n.1.1.2 * term τ c n.1.2 * term τ d n.2)
      (artinGaloisDef_1422 τ a * artinGaloisDef_1422 τ b * artinGaloisDef_1422 τ c * artinGaloisDef_1422 τ d) :=
  have s := diff_norm_eq_lem_6 h
  have t := fun y => (s y).of_norm.hasSum
  have s2 := (s a).mul_norm (s b)
  have witt_subspace_eq_lem_2272 := s2.mul_norm (s c)
  (((t a).mul (t b) s2.of_norm).mul (t c) witt_subspace_eq_lem_2272.of_norm).mul (t d) (witt_subspace_eq_lem_2272.mul_norm (s d)).of_norm

def E (τ : ArtinGaloisNs1088 g) (u b a : Fin g → ℂ) : ℂ := u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b + a ⬝ᵥ b / 2

theorem core_arithmetic_prop_of_sum_lem_62 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) {a b c d y : artinGaloisDef_1040 g → ℂ} (e : a + b + c + d + y + y = 0) :
    2 ^ g * (artinGaloisDef_1422 τ a * artinGaloisDef_1422 τ b * artinGaloisDef_1422 τ c * artinGaloisDef_1422 τ d) = ∑ m : artinGaloisDef_1040 g → Fin 2, ex (artinGaloisDef_26 (J (Fin g) ℤ) y (submoduleDef_248 (coreArithmeticDef_20 m)) / 2) *
      (artinGaloisDef_1422 τ (a + y + (2 : ℂ)⁻¹ • submoduleDef_248 (coreArithmeticDef_20 m)) * artinGaloisDef_1422 τ (b + y + (2 : ℂ)⁻¹ • submoduleDef_248 (coreArithmeticDef_20 m)) *
        artinGaloisDef_1422 τ (c + y + (2 : ℂ)⁻¹ • submoduleDef_248 (coreArithmeticDef_20 m)) * artinGaloisDef_1422 τ (d + y + (2 : ℂ)⁻¹ • submoduleDef_248 (coreArithmeticDef_20 m))) := by
  let q : CoreArithmeticNs2932 g → Fin g → ℤ := fun k j => (k.1.1.1 j + k.1.1.2 j + k.1.2 j + k.2 j) / 2
  have core_arithmetic_iff_lem_206 : Function.Involutive fun k : CoreArithmeticNs2932 g => ((((k.1.1.1 - q k, k.1.1.2 - q k), k.1.2 - q k), k.2 - q k) : CoreArithmeticNs2932 g) :=
    fun k => by ext j <;> simp only [q, Pi.sub_apply] <;> omega
  refine ((core_arithmetic_iff_lem_206.toPerm _).hasSum_iff.2 ((has_sum_eq_lem_46 h a b c d).mul_left (2 ^ g))).unique ?_
  refine HasSum.congr_fun (hasSum_sum fun m (_ : m ∈ Finset.univ) => (has_sum_eq_lem_46 h (a + y + (2 : ℂ)⁻¹ • submoduleDef_248 (coreArithmeticDef_20 m))
    (b + y + (2 : ℂ)⁻¹ • submoduleDef_248 (coreArithmeticDef_20 m)) (c + y + (2 : ℂ)⁻¹ • submoduleDef_248 (coreArithmeticDef_20 m)) (d + y + (2 : ℂ)⁻¹ • submoduleDef_248 (coreArithmeticDef_20 m))).mul_left
      (ex (artinGaloisDef_26 (J (Fin g) ℤ) y (submoduleDef_248 (coreArithmeticDef_20 m)) / 2))) ?_
  rintro ⟨⟨⟨k, l⟩, n⟩, o⟩
  have e1 : a ∘ .inl + b ∘ .inl + c ∘ .inl + d ∘ .inl + y ∘ .inl + y ∘ .inl = 0 := congrArg (· ∘ Sum.inl) e
  have e2 : a ∘ .inr + b ∘ .inr + c ∘ .inr + d ∘ .inr + y ∘ .inr + y ∘ .inr = 0 := congrArg (· ∘ Sum.inr) e
  let A : (Fin g → Fin 2) → Fin g → ℂ := fun α j => (2 : ℂ)⁻¹ * ((α j : ℕ) : ℤ)
  let F : (Fin g → ℤ) → (artinGaloisDef_1040 g → ℂ) → (Fin g → ℂ) → ℂ := fun k x A =>
    E τ (submoduleDef_248 k - (x ∘ .inr + y ∘ .inr + A)) (x ∘ .inl + y ∘ .inl) (x ∘ .inr + y ∘ .inr + A)
  let α : Fin g → Fin 2 := fun j => ⟨((k + l + n + o) j % 2).toNat, by omega⟩
  have hα : ∀ j, (k + l + n + o) j % 2 = (α j : ℕ) := fun j => by simp only [α]; omega
  refine Eq.trans (congrArg (2 ^ g * ·) ?_) ((sum_eq_lem_1960 (k + l + n + o) (fun α =>
    ex (F k a (A α) + F l b (A α) + F n c (A α) + F o d (A α) - A α ⬝ᵥ y ∘ .inl)) α hα).symm.trans
      (Finset.sum_congr rfl fun m _ => ?_))
  · change term τ a (k - q _) * term τ b (l - q _) * term τ c (n - q _) * term τ d (o - q _) = _
    generalize hq : q (((k, l), n), o) = r
    have u : ∀ (k : Fin g → ℤ) (x : Fin g → ℂ), submoduleDef_248 k - (x + y ∘ .inr + A α) = submoduleDef_248 (k - r) - x + (submoduleDef_248 r - y ∘ .inr - A α) :=
      fun k x => by rw [map_sub]; abel
    have matrix_linear_eq_lem_9940 : submoduleDef_248 (k - r) - a ∘ .inr + (submoduleDef_248 (l - r) - b ∘ .inr) + (submoduleDef_248 (n - r) - c ∘ .inr) + (submoduleDef_248 (o - r) - d ∘ .inr) +
        (submoduleDef_248 r - y ∘ .inr - A α) + (submoduleDef_248 r - y ∘ .inr - A α) = 0 := by
      funext j
      have x : ((k j + l j + n j + o j : ℤ) : ℂ) = ((2 * r j + (α j : ℕ) : ℤ) : ℂ) := by
        rw [← hα, ← hq]; congr 1; simp only [q, Pi.add_apply]; omega
      have core_arithmetic_le_lem_5742 := congrFun e2 j
      simp only [A, Pi.add_apply, Pi.sub_apply, complex_analytic_eq_lem_268, Pi.zero_apply] at core_arithmetic_le_lem_5742 ⊢
      push_cast at x ⊢
      linear_combination x - core_arithmetic_le_lem_5742
    have r1 := core_arithmetic_eq_lem_19882 matrix_linear_eq_lem_9940 (by simpa only [mulVec_add, mulVec_zero] using congrArg (τ *ᵥ ·) matrix_linear_eq_lem_9940)
    have r2 := core_arithmetic_eq_lem_19882 matrix_linear_eq_lem_9940 e1
    have matrix_linear_le_lem_238 := core_arithmetic_eq_lem_19882 e2 e1
    have matrix_linear_le_lem_1950 := congrArg (A α ⬝ᵥ ·) e1
    simp only [term, ← artin_galois_eq_lem_10166, F, E, u, mulVec_add, add_dotProduct _ (A α), dotProduct_add (A α), dotProduct_zero] at matrix_linear_le_lem_1950 ⊢
    congr 1
    linear_combination -r1 / 2 - r2 - matrix_linear_le_lem_238 / 2 - matrix_linear_le_lem_1950 / 2
  · have x1 : ∀ x : artinGaloisDef_1040 g → ℂ, (x + y + (2 : ℂ)⁻¹ • submoduleDef_248 (coreArithmeticDef_20 m)) ∘ .inl = x ∘ .inl + y ∘ .inl + A (m ∘ .inl) := fun _ => rfl
    have core_arithmetic_le_lem_5742 : ∀ x : artinGaloisDef_1040 g → ℂ, (x + y + (2 : ℂ)⁻¹ • submoduleDef_248 (coreArithmeticDef_20 m)) ∘ .inr = x ∘ .inr + y ∘ .inr + A (m ∘ .inr) := fun _ => rfl
    have core_arithmetic_le_lem_5916 : artinGaloisDef_26 (J (Fin g) ℤ) y (submoduleDef_248 (coreArithmeticDef_20 m)) / 2 = y ∘ .inr ⬝ᵥ A (m ∘ .inl) - A (m ∘ .inr) ⬝ᵥ y ∘ .inl := by
      simp only [matrix_linear_eq_lem_11714, dotProduct, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by simp only [A, Function.comp, complex_analytic_eq_lem_268, coreArithmeticDef_20]; ring
    have core_arithmetic_le_lem_306 : ∑ j, ((m (.inl j) : ℕ) : ℂ) * ((((k + l + n + o) j : ℤ) - (m (.inr j) : ℕ)) / 2) =
        (submoduleDef_248 k + submoduleDef_248 l + submoduleDef_248 n + submoduleDef_248 o - A (m ∘ .inr) - A (m ∘ .inr)) ⬝ᵥ A (m ∘ .inl) :=
      Finset.sum_congr rfl fun j _ => by
        simp only [A, Function.comp, complex_analytic_eq_lem_268, Pi.add_apply, Pi.sub_apply]; push_cast; ring
    have r := congrArg (· ⬝ᵥ A (m ∘ .inl)) e2
    simp only [term, ← artin_galois_eq_lem_10166, F, E, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306, dotProduct_add _ _ (A (m ∘ .inl)), add_dotProduct _ _ (A (m ∘ .inl)),
      sub_dotProduct _ _ (A (m ∘ .inl)), zero_dotProduct] at r ⊢
    congr 1
    linear_combination r / 2

theorem core_arithmetic_eq_lem_12048 (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℂ) : artinGaloisDef_1422 τ (-y) = artinGaloisDef_1422 τ y := by
  rw [artinGaloisDef_1422, artinGaloisDef_1422, ← (Equiv.neg _).tsum_eq]
  congr 1; ext n
  have e1 : (-y) ∘ .inl = -(y ∘ .inl) := rfl
  have e2 : (-y) ∘ .inr = -(y ∘ .inr) := rfl
  simp only [term, e1, e2, Equiv.neg_apply, map_neg, ← neg_sub', mulVec_neg, neg_dotProduct_neg]

theorem core_arithmetic_eq_lem_11898 (τ : ArtinGaloisNs1088 g) (a : ArtinGaloisFramesNs g) (N : ℚ) : (mvpolyPolyDef_720 τ fun i => (a i : ℚ) / N) = artinGaloisDef_1422 τ ((N : ℂ)⁻¹ • submoduleDef_248 a) := by
  rw [sum_eq_lem_1106]; congr 1; funext i; simp [complex_analytic_eq_lem_268, div_eq_inv_mul]
theorem core_arithmetic_ne_zero_lem_88 (a b : ArtinGaloisFramesNs g) : artinGaloisDef_26 (J (Fin g) ℤ) (submoduleDef_248 a) (submoduleDef_248 b) = coreArithmeticDef_62 a b := by rw [artinGaloisDef_26, matrix_eq_lem_1022, matrix_linear_eq_lem_13424, coreArithmeticDef_62]
theorem core_arithmetic_eq_lem_13900 (τ : ArtinGaloisNs1088 g) (a n : ArtinGaloisFramesNs g) {N : ℤ} (h : N ≠ 0) : (mvpolyPolyDef_720 τ fun i => ((a + N • n) i : ℚ) / N) =
    ex (sumDef_8 n / 2 + coreArithmeticDef_62 n a / (2 * N)) * mvpolyPolyDef_720 τ fun i => (a i : ℚ) / N := by
  have : (N : ℂ) ≠ 0 := Int.cast_ne_zero.2 h
  rw [core_arithmetic_eq_lem_11898, core_arithmetic_eq_lem_11898, map_add, matrix_eq_lem_2930, smul_add, Rat.cast_intCast, inv_smul_smul₀ this, matrix_linear_eq_lem_2644, CoreArithmeticNs4000.polynomial_rings_prop_of_mvpoly_poly_lem_412, matrix_linear_eq_lem_13424, complex_analytic_eq_zero_lem_10,
    core_arithmetic_ne_zero_lem_88, ← artin_galois_eq_lem_10166]
  congr 2
  congr 1
  field_simp

theorem core_arithmetic_ne_zero_lem_474 : IsCoreArithmeticLtPred76 := by
  intro g h h0 τ hτ
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have u : ∀ a, coreArithmeticDef_854 h τ a = artinGaloisDef_1422 τ ((2 * h : ℂ)⁻¹ • submoduleDef_248 a) := fun a => (core_arithmetic_eq_lem_11898 τ a _).trans (by push_cast; rfl)
  have v : ∀ a m : ArtinGaloisFramesNs g, (2 * h : ℂ)⁻¹ • submoduleDef_248 (a + (h : ℤ) • m) = (2 * h : ℂ)⁻¹ • submoduleDef_248 a + (2 : ℂ)⁻¹ • submoduleDef_248 m := fun a m => by
    rw [map_add, matrix_eq_lem_2930, smul_add, smul_smul]; congr 2; push_cast; field_simp
  refine ⟨⟨by simp [coreArithmeticDef_2886, torus_fourier_ne_zero_lem], fun a b => by simp only [coreArithmeticDef_2886, ← artin_galois_eq_lem_10166]; congr 1; push_cast; ring, ?_,
    fun a => by rw [u, u, map_neg, smul_neg, core_arithmetic_eq_lem_12048], fun a n => ?_, fun _ => 0, fun a b c d y e => ?_⟩, fun a => ?_⟩
  · rw [coreArithmeticDef_2886, ← sum_eq_lem_842]; congr 1; push_cast; field_simp; norm_num
  · have := core_arithmetic_eq_lem_13900 τ a n (N := 2 * h) (by positivity)
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at this
    rw [coreArithmeticDef_854, this, coreArithmeticDef_2886]
    congr 2; push_cast; field_simp; ring
  · simp only [u, v]
    simp only [map_add, smul_add]
    rw [core_arithmetic_prop_of_sum_lem_62 hτ (y := (2 * h : ℂ)⁻¹ • submoduleDef_248 y) (by
      simp only [← smul_add, ← map_add]; rw [add_assoc _ y, ← two_smul ℤ y, e, map_zero, smul_zero])]
    refine Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_
    rw [complex_analytic_eq_lem_218, core_arithmetic_ne_zero_lem_88, coreArithmeticDef_2886]; congr 1; push_cast; field_simp; ring
  · by_contra! z
    simp only [u, v] at z
    generalize (2 * h : ℂ)⁻¹ • submoduleDef_248 a = x at z
    obtain ⟨p, hp⟩ := Function.ne_iff.1 (matrix_linear_ne_zero_lem_256 hτ)
    replace hp : artinGaloisDef_1422 τ p ≠ 0 := hp
    have matrix_linear_eq_lem_6810 := fun p => ((matrix_linear_eq_lem_9872 hτ).2 p (-(x + x))).differentiableOn.analyticOnNhd isOpen_univ
    rcases (matrix_linear_eq_lem_6810 (x + x + p)).eq_zero_or_eq_zero_of_mul_eq_zero (matrix_linear_eq_lem_6810 p) (fun t _ => by
      have := core_arithmetic_prop_of_sum_lem_62 hτ (a := x + x + p + t • -(x + x)) (b := p + t • -(x + x)) (c := p) (d := -p)
        (y := -(x + (p + t • -(x + x)))) (by abel)
      rw [show x + x + p + t • -(x + x) + -(x + (p + t • -(x + x))) = x by abel] at this
      simpa only [z, core_arithmetic_eq_lem_12048, zero_mul, mul_zero, Finset.sum_const_zero, mul_eq_zero, hp, or_false,
        pow_ne_zero g (two_ne_zero' ℂ), false_or] using this) isPreconnected_univ with w | w
    · exact hp (by simpa only [one_smul, add_neg_cancel_comm] using w 1 trivial)
    · exact hp (by simpa using w 0 trivial)

end MatrixLinearNs2372.CoreArithmeticNs3844
