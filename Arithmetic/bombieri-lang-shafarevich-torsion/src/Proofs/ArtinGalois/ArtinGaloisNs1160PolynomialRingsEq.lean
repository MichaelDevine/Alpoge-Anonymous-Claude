import Proofs.PolynomialRings.UniformBoundsMatrixLinearNs556

set_option autoImplicit false
noncomputable section
namespace UniformBounds.ArtinGaloisNs1160
open Submodule Set
open Fintype (card)
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {y : σ → K} {D : σ → Derivation k K K} (matrix_linear_eq_lem_10120 : IsSubmoduleIffPred4) (polynomial_rings_eq_lem_7266 : ArtinGaloisNs1316 y D)
  {μ : ValuationSubring K → ℕ} {m m' : ℕ} {g g' : K}
include matrix_linear_eq_lem_10120 polynomial_rings_eq_lem_7266
theorem polynomial_rings_eq_of_matrix_lem_20 (a : MatrixLinearNs556 D μ m (fun _ => 1) g) (b : MatrixLinearNs556 D μ m' (fun _ => 1) g') : MatrixLinearNs556 D μ (m + m') (fun _ => 1) (g * g') := by
  simpa only [mul_one] using ((matrix_linear_eq_lem_10120 k K polynomial_rings_eq_lem_7266.fg σ y D polynomial_rings_eq_lem_7266 μ m _).2.2 g a).1 m' _ g' b
theorem artin_galois_mem_lem_644 {n n' : ℕ} (a : MatrixLinearNs556 D (fun _ => max n 1) m (fun _ => 1) g) (h : n ≤ n') : MatrixLinearNs556 D (fun _ => max n' 1) m (fun _ => 1) g :=
  ((matrix_linear_eq_lem_10120 k K polynomial_rings_eq_lem_7266.fg σ y D polynomial_rings_eq_lem_7266 _ m _).2.2 g a).2.1 _ _ fun _ => ⟨le_rfl, .inr ⟨by omega, by omega⟩⟩
theorem up (val_exists_lem_172 : IsCardValIffPred) (h : ∀ β ∈ insert 1 (range y), MatrixLinearNs556 D μ m (fun _ => 1) (g * β ^ (2 * card σ))) : MatrixLinearNs556 D μ (m + 1) (fun _ => 1) g := by
  have h1 : MatrixLinearNs556 D μ m (fun O => (ht y O ^ (2 * card σ))⁻¹) g := fun O o π u => by
    obtain ⟨β, b, matrix_linear_eq_lem_4104, e⟩ := val_exists_lem_122 (b := y) (O := O)
    have := (h β b O o π u).smul (g' := (β ^ (2 * card σ))⁻¹) (γ' := (ht y O ^ (2 * card σ))⁻¹) (by rw [map_inv₀, map_pow, e, mul_one])
    rwa [mul_comm g, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ matrix_linear_eq_lem_4104)] at this
  have h2 := ((matrix_linear_eq_lem_10120 k K polynomial_rings_eq_lem_7266.fg σ y D polynomial_rings_eq_lem_7266 μ m _).2.2 g h1).1 1 _ 1 ((matrix_linear_eq_lem_10120 k K polynomial_rings_eq_lem_7266.fg σ y D polynomial_rings_eq_lem_7266 μ 1 _).2.1 1 fun O o => (val_exists_lem_172 k K polynomial_rings_eq_lem_7266.fg σ y D polynomial_rings_eq_lem_7266 O o).1)
  rw [mul_one] at h2
  exact fun O o π u => (h2 O o π u).mono (inv_mul_cancel₀ (pow_ne_zero _ (val_le_lem_114 y O).ne')).le
theorem IsConvexMeasureLtPred44 (val_exists_lem_172 : IsCardValIffPred) (m0 : 0 < m) {n M c : ℕ} {s : Fin n → K} {x : Fin M → K} {θ : K} (hs : ∀ i, MatrixLinearNs556 D μ m (fun _ => 1) (s i) ∧ IsPolynomialRingsEqPred564 D m (s i)) (hx : ∀ i, θ * x i ∈ coreArithmeticDef_62 k s ^ c)
    (yx : insert 1 (range y) ⊆ range x) : (∀ a, ∀ g ∈ span k {θ ^ a} * coreArithmeticDef_62 k s * coreArithmeticDef_62 k x ^ a, MatrixLinearNs556 D μ (m * (c * a + 1)) (fun _ => 1) g ∧ IsPolynomialRingsEqPred564 D (m * (c * a + 1)) g) ∧
      ∀ l c' j w, 2 * card σ * j + c' ≤ l → w = c * m * l + j → 0 < w → ∀ g ∈ span k {θ ^ l} * coreArithmeticDef_62 k x ^ c', MatrixLinearNs556 D μ w (fun _ => 1) g ∧ IsPolynomialRingsEqPred564 D w g := by
  obtain ⟨U, hU⟩ : ∃ U : ℕ → Submodule k K, ∀ w g, g ∈ U w ↔ MatrixLinearNs556 D μ w (fun _ => 1) g ∧ MatrixLinearNs556 D (fun _ => max w 1) w (fun _ => 1) g := by
    choose A hA using fun μ w => (matrix_linear_eq_lem_10120 k K polynomial_rings_eq_lem_7266.fg σ y D polynomial_rings_eq_lem_7266 μ w fun _ => 1).1
    exact ⟨fun w => A μ w ⊓ A (fun _ => max w 1) w, fun w g => mem_inf.trans (and_congr (hA _ _ _) (hA _ _ _))⟩
  have kl : ∀ w > 0, ∀ g, g ∈ U w ↔ MatrixLinearNs556 D μ w (fun _ => 1) g ∧ IsPolynomialRingsEqPred564 D w g := fun w h g => by rw [hU, max_eq_left (show 1 ≤ w from h), IsPolynomialRingsEqPred564]
  have artin_galois_le_lem_818 : ∀ {A B : Submodule k K} {w w'}, A ≤ U w → B ≤ U w' → A * B ≤ U (w + w') := fun p q => mul_le.2 fun a ha b hb =>
    (hU _ _).2 ⟨polynomial_rings_eq_of_matrix_lem_20 matrix_linear_eq_lem_10120 polynomial_rings_eq_lem_7266 ((hU _ _).1 (p ha)).1 ((hU _ _).1 (q hb)).1,
      polynomial_rings_eq_of_matrix_lem_20 matrix_linear_eq_lem_10120 polynomial_rings_eq_lem_7266 (artin_galois_mem_lem_644 matrix_linear_eq_lem_10120 polynomial_rings_eq_lem_7266 ((hU _ _).1 (p ha)).2 (Nat.le_add_right _ _)) (artin_galois_mem_lem_644 matrix_linear_eq_lem_10120 polynomial_rings_eq_lem_7266 ((hU _ _).1 (q hb)).2 (Nat.le_add_left _ _))⟩
  have tensorPower : ∀ {A : Submodule k K} {w}, A ≤ U w → ∀ e, A ^ e ≤ U (e * w) := fun p e => by
    induction e with
    | zero =>
      have : ∀ μ, MatrixLinearNs556 D μ 0 (fun _ => 1) 1 := fun μ => (matrix_linear_eq_lem_10120 k K polynomial_rings_eq_lem_7266.fg σ y D polynomial_rings_eq_lem_7266 μ 0 _).2.1 1 fun O _ => core_arithmetic_eq_zero_lem_680.2 (map_one _).le
      rw [pow_zero, zero_mul]
      exact one_le.2 ((hU _ _).2 ⟨this _, this _⟩)
    | succ e ih => rw [pow_succ, Nat.succ_mul]; exact artin_galois_le_lem_818 ih p
  have s1 : coreArithmeticDef_62 k s ≤ U m := span_le.2 (range_subset_iff.2 fun i => (kl m m0 _).2 (hs i))
  have x0 : ∀ β ∈ range x, θ * β ∈ U (c * m) := forall_mem_range.2 fun i => tensorPower s1 c (hx i)
  have x1 : span k {θ} * coreArithmeticDef_62 k x ≤ U (c * m) := by
    rw [coreArithmeticDef_62, span_mul_span]
    exact span_le.2 (by rintro _ ⟨_, rfl, β, b, rfl⟩; exact x0 β b)
  have t1 : span k {θ} ≤ U (c * m) := (span_singleton_le_iff_mem _ _).2 (mul_one θ ▸ x0 1 (yx (.inl rfl)))
  have h_exists_hyp_290 : ∀ e, span k {θ ^ e} = span k {θ} ^ e := fun e => by rw [span_pow, singleton_pow]
  have t2 : span k {θ} ^ (2 * card σ) ≤ U (2 * card σ * (c * m) + 1) := by
    have : ∀ β ∈ insert 1 (range y), θ ^ (2 * card σ) * β ^ (2 * card σ) ∈ U (2 * card σ * (c * m)) := fun β b => by
      rw [← mul_pow]
      exact tensorPower le_rfl _ (pow_mem_pow _ (x0 β (yx b)) _)
    rw [← h_exists_hyp_290, span_singleton_le_iff_mem, hU]
    exact ⟨up matrix_linear_eq_lem_10120 polynomial_rings_eq_lem_7266 val_exists_lem_172 fun β b => ((hU _ _).1 (this β b)).1, up matrix_linear_eq_lem_10120 polynomial_rings_eq_lem_7266 val_exists_lem_172 fun β b => artin_galois_mem_lem_644 matrix_linear_eq_lem_10120 polynomial_rings_eq_lem_7266 ((hU _ _).1 (this β b)).2 (Nat.le_succ _)⟩
  refine ⟨fun a g h => (kl _ (Nat.mul_pos m0 (Nat.succ_pos _)) g).1 ?_, fun l c' j w hl e polynomial_rings_lt_lem_158 g h => (kl w polynomial_rings_lt_lem_158 g).1 ?_⟩
  · rw [h_exists_hyp_290, show span k {θ} ^ a * coreArithmeticDef_62 k s * coreArithmeticDef_62 k x ^ a = coreArithmeticDef_62 k s * (span k {θ} * coreArithmeticDef_62 k x) ^ a by ring] at h
    exact (show m + a * (c * m) = m * (c * a + 1) by ring) ▸ artin_galois_le_lem_818 s1 (tensorPower x1 a) h
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [h_exists_hyp_290, show span k {θ} ^ (2 * card σ * j + c' + r) * coreArithmeticDef_62 k x ^ c' = span k {θ} ^ r * (span k {θ} ^ (2 * card σ)) ^ j * (span k {θ} * coreArithmeticDef_62 k x) ^ c' by ring] at h
    exact (show r * (c * m) + j * (2 * card σ * (c * m) + 1) + c' * (c * m) = w by rw [e]; ring) ▸ artin_galois_le_lem_818 (artin_galois_le_lem_818 (tensorPower t1 r) (tensorPower t2 j)) (tensorPower x1 c') h
theorem artin_galois_prop_of_mvpoly_poly_lem_186 (h : CoreArithmeticNs1276 D μ) : ∃ m > 0, ∃ (n : ℕ) (s : Fin n → K), s ≠ 0 ∧ (∀ i, MatrixLinearNs556 D μ m (fun _ => 1) (s i) ∧ IsPolynomialRingsEqPred564 D m (s i)) ∧ IsSubmoduleAbsExistsPred18 k (range s) := by
  obtain ⟨S, hS⟩ := polynomial_rings_eq_lem_7266.fg
  obtain ⟨n, x, -, hx⟩ := (S.finite_toSet.insert 1).fin_param
  obtain ⟨m, m0, g, matrixLinearDef_936, h⟩ := h n x
  obtain ⟨o, ho⟩ : 1 ∈ range x := hx.ge (.inl rfl)
  refine ⟨m, m0, n, fun i => g * x i, fun e => matrixLinearDef_936 (by simpa [ho] using congrFun e o), fun i => h _ (.inr ⟨i, rfl⟩), top_unique (hS.ge.trans (IntermediateField.adjoin.mono _ _ _ fun a p => ?_))⟩
  obtain ⟨i, rfl⟩ : a ∈ range x := hx.ge (.inr p)
  exact ⟨_, ⟨i, rfl⟩, _, ⟨o, rfl⟩, by simp only [ho, mul_one, mul_div_cancel_left₀ _ matrixLinearDef_936]⟩
theorem submodule_iff_lem_86 (fin : IsMvpolyPolyMatrixEventuallyPred) {n : ℕ} {x : Fin n → K} (hx : ∀ O, MatrixLinearRingNs4 k O → (∀ i, x i ∈ O) → μ O = 1) (m : ℕ) : ∃ V : Submodule k K, V.FG ∧ ∀ g, g ∈ V ↔ MatrixLinearNs556 D μ m (fun _ => 1) g := by
  obtain ⟨V, hV⟩ := (matrix_linear_eq_lem_10120 k K polynomial_rings_eq_lem_7266.fg σ y D polynomial_rings_eq_lem_7266 μ m fun _ => 1).1
  obtain ⟨δ, d0, c, n, ν, h⟩ := fin k K polynomial_rings_eq_lem_7266.fg σ y D polynomial_rings_eq_lem_7266 _ x
  exact ⟨V, ((((fg_span ((finite_range y).insert 1)).pow (c * (m + m + 1))).mul (artin_galois_eq_lem_3712 ν)).map (LinearMap.mulLeft k (δ ^ (m + m + 1))⁻¹)).of_le fun g p =>
    ⟨_, h m m g (by simpa only [one_mul] using ((matrix_linear_eq_lem_10120 k K polynomial_rings_eq_lem_7266.fg σ y D polynomial_rings_eq_lem_7266 μ m _).2.2 g ((hV g).1 p)).2.2 _ x hx), inv_mul_cancel_left₀ (pow_ne_zero _ d0) g⟩, hV⟩
omit polynomial_rings_eq_lem_7266
variable {Ω R κ τ I : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] {ν : PolynomialRingsNs654 Ω R} {t : τ → Ω} {z : κ → R}
  [Algebra Ω K] [Fintype I] [DecidableEq I] {ι : I → R →ₐ[Ω] K} {c c' l l' : ℕ} {b : Fin l → Ω} {b' : Fin l' → Ω}
theorem artin_galois_eq_lem_10514 {S : Set K} (h : ∀ f ∈ S, IsPolynomialRingsEqPred186 k ν t z ι m c b f) (p : g ∈ span k S) : IsPolynomialRingsEqPred186 k ν t z ι m c b g := fun D a => by
  obtain ⟨U, hU⟩ := (matrix_linear_eq_lem_10120 k K a.fg _ _ D a (ν I K ι) m fun O => ht (algebraMap Ω K ∘ b) O ^ c).1
  exact (hU g).1 (span_le.2 (fun f q => (hU f).2 (h f q D a)) p)
omit matrix_linear_eq_lem_10120 [CharZero k] in
theorem artin_galois_eq_lem_2814 (h : IsPolynomialRingsEqPred186 k ν t z ι m c b g) (p : c ≤ c') (q : range b ⊆ range b') : IsPolynomialRingsEqPred186 k ν t z ι m c' b' g := fun D a O o π u =>
  (h D a O o π u).mono ((pow_le_pow_left' (artin_galois_le_lem_3564 (by rw [range_comp, range_comp]; exact image_mono q)) _).trans (pow_le_pow_right₀ (artin_galois_le_lem_100 _ _) p))
end UniformBounds.ArtinGaloisNs1160
