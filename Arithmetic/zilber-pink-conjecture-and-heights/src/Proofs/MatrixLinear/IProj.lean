import Proofs.ArtinGalois.MatrixLinearNs748ArtinGaloisNs2550
import Proofs.CombinatoricsGraph.MatrixLinearNs1854CombinatoricsGraphEq
import Proofs.LinearRecurrence.CoreArithmeticNs4000LinearRecurrenceEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs748.I
open Matrix Complex MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticNs4000
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {Ω : Matrix ι ι ℤ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ witt_fld : (ι → ℂ) → ℂ}

theorem proj (D : SchemesCurvesNs262 Ω χ J Θ) {f : (ι → ℂ) → ℂ} (hf : f ∈ submoduleMatrixDef Ω J) (h0 : f ≠ 0) {E : ℕ} (hE : 0 < E)
    (hp : ∀ m : ι → ℤ, L Ω (submoduleDef_248 (((2 * E : ℕ) : ℤ) • m)) f = f) :
    ∃ (c : ℂ) (n : (ι → Fin (2 * E)) → ℤ) (y : (ι → Fin (2 * E)) → ι → ℤ), c ≠ 0 ∧
      c • Θ = ∑ μ, ex (n μ / (2 * (2 * E : ℕ))) • L Ω (((2 * E : ℕ) : ℂ)⁻¹ • submoduleDef_248 (y μ)) f := by
  set e := 2 * E with he
  have : NeZero e := ⟨by omega⟩
  have he0 : (e : ℂ) ≠ 0 := NeZero.ne _
  set M : (ι → ℤ) → ((ι → ℂ) → ℂ) →ₗ[ℂ] ((ι → ℂ) → ℂ) := fun m => χ m • L Ω (submoduleDef_248 m) with hM
  have h_le_hyp_6800 : ∀ m m' h, M m (M m' h) = M (m + m') h := fun m m' h => by
    obtain ⟨n, hn⟩ := complex_analytic_eq_of_matrix_lem_16 Ω (matrix_mem_lem_242 m) (matrix_mem_lem_242 m')
    simp only [hM, LinearMap.smul_apply, map_smul, complex_analytic_eq_of_matrix_lem_22 D.form, smul_smul, map_add]
    congr 1
    have : ex (n / 2) * ex (n / 2) = 1 := by rw [← artin_galois_eq_lem_10166, add_halves, artin_galois_ne_zero_lem_124]
    have h2 := D.complex_analytic_eq_lem_464 m m'
    rw [hn] at h2 ⊢
    linear_combination ex (n / 2) * h2 + χ (m + m') * this
  let lift : (ι → ZMod e) → ι → ℤ := fun μ i => (μ i).val
  let IsPolynomialRingsExistsPred102 : (ι → ℤ) → ι → ZMod e := fun m i => m i
  have hlift : ∀ m μ, M m (M (lift μ) f) = M (lift (μ + IsPolynomialRingsExistsPred102 m)) f := fun m μ => by
    have : ∀ i, ∃ k : ℤ, (m + lift μ) i - lift (μ + IsPolynomialRingsExistsPred102 m) i = e * k := fun i => by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ e).1 ?_
      simp [lift, IsPolynomialRingsExistsPred102, add_comm]
    choose k hk using this
    have h1 : m + lift μ = lift (μ + IsPolynomialRingsExistsPred102 m) + (e : ℤ) • k := by
      ext i; have := hk i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
    have h2 : M ((e : ℤ) • k) f = f := by
      have : (e : ℤ) • k = (E : ℤ) • k + (E : ℤ) • k := by rw [← add_smul, he]; congr 1; push_cast; ring
      simp only [hM, LinearMap.smul_apply, hp]; rw [this, D.complex_analytic_eq_lem_908, one_smul]
    rw [h_le_hyp_6800, h1, ← h_le_hyp_6800, h2]
  let ψ : AddChar (ZMod e) ℂ := ZMod.stdAddChar
  let G : (ι → ZMod e) → (ι → ℂ) → ℂ := fun k => ∑ μ, ψ (k ⬝ᵥ μ) • M (lift μ) f
  have hG : ∃ k, G k ≠ 0 := by
    by_contra! hz
    have h1 : ∑ k, G k = 0 := by simp [hz]
    simp only [G] at h1
    rw [Finset.sum_comm, Finset.sum_eq_single 0] at h1
    · have : lift 0 = 0 := by ext; simp [lift]
      rw [← Finset.sum_smul] at h1
      simp [this, hM, D.complex_analytic_eq_lem_942, matrix_eq_lem_1284, h0, NeZero.ne e] at h1
    · intro μ _ hμ
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hμ
      let Ψ : AddChar (ι → ZMod e) ℂ := ⟨fun k => ψ (k ⬝ᵥ μ), by simp, fun a b => by simp [AddChar.map_add_eq_mul]⟩
      have : ∑ k, Ψ k = 0 := AddChar.sum_eq_zero_iff_ne_zero.2 fun h => hi (by
        have : Ψ (Pi.single i 1) = 1 := by rw [h]; rfl
        refine ZMod.injective_stdAddChar ?_
        simpa [Ψ, ψ] using this)
      rw [← Finset.sum_smul]; exact smul_eq_zero_of_left this _
    · simp
  obtain ⟨k, hk⟩ := hG
  have h_step_hyp_13306 : ∀ m, ψ (k ⬝ᵥ IsPolynomialRingsExistsPred102 m) • M m (G k) = G k := fun m => by
    simp only [G, map_sum, map_smul, hlift, Finset.smul_sum, smul_smul]
    refine Fintype.sum_equiv (Equiv.addRight (IsPolynomialRingsExistsPred102 m)) _ _ fun μ => ?_
    simp [AddChar.map_add_eq_mul, mul_comm]
  set x : ι → ℂ := polynomial_rings_eq_of_matrix_lem_166 (-Ω) *ᵥ ((e : ℂ)⁻¹ • submoduleDef_248 (lift k)) with hx
  have hψ : ∀ m, ψ (k ⬝ᵥ IsPolynomialRingsExistsPred102 m) = ex (artinGaloisDef_26 Ω (submoduleDef_248 m) x) := fun m => by
    have : k ⬝ᵥ IsPolynomialRingsExistsPred102 m = ((lift k ⬝ᵥ m : ℤ) : ZMod e) := by simp [dotProduct, lift, IsPolynomialRingsExistsPred102]
    rw [this, hx, D.form.det_sum_exists_lem, ZMod.stdAddChar_coe, ex]
    congr 1
    simp only [dotProduct, complex_analytic_eq_lem_268, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, mul_div_assoc,
      Finset.sum_div]
    congr 2; ext i; field_simp
  have hGH : G k ∈ submoduleMatrixDef Ω J := Submodule.sum_mem _ fun μ _ =>
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (complex_analytic_mem_of_matrix_lem_6 D.form hf _))
  obtain ⟨c, hc⟩ := D.uniq _ (complex_analytic_mem_of_matrix_lem_6 D.form hGH x) fun m => by
    conv_rhs => rw [← h_step_hyp_13306 m]
    simp only [hM, LinearMap.smul_apply, map_smul, complex_analytic_eq_of_matrix_lem_22 D.form, smul_smul, hψ]
    rw [add_comm x]; congr 1
    have : ex (artinGaloisDef_26 Ω (submoduleDef_248 m) x) * ex (artinGaloisDef_26 Ω x (submoduleDef_248 m) / 2) = ex (artinGaloisDef_26 Ω (submoduleDef_248 m) x / 2) := by
      rw [← artin_galois_eq_lem_10166]; congr 1; linear_combination (1 / 2) * D.form.matrix_linear_mem_lem_14 x (submoduleDef_248 m)
    linear_combination -this - ex (artinGaloisDef_26 Ω (submoduleDef_248 m) x) * ex (artinGaloisDef_26 Ω x (submoduleDef_248 m) / 2) * D.TensorLiouvilleStruct26 m
  have hc0 : c ≠ 0 := fun h => complex_analytic_ne_zero_of_matrix_lem_2 x hk (by rw [hc, h, zero_smul])
  have : ∀ μ, ∃ (n : ℤ) (y : ι → ℤ), L Ω x (ψ (k ⬝ᵥ μ) • M (lift μ) f) =
      ex (n / (2 * e)) • L Ω ((e : ℂ)⁻¹ • submoduleDef_248 y) f := fun μ => by
    obtain ⟨p, hp⟩ := complex_analytic_eq_of_matrix_lem_16 Ω (matrix_mem_lem_242 (lift μ)) (complex_analytic_mem_of_matrix_lem (-Ω) (matrix_mem_lem_242 (lift k)))
    obtain ⟨ε, hε⟩ : ∃ ε : ℤ, χ (lift μ) = ex (ε / 2) := (mul_self_eq_one_iff.1 (D.TensorLiouvilleStruct26 _)).elim
      (fun h => ⟨0, by rw [h, Int.cast_zero, zero_div, CoreArithmeticNs4000.torus_fourier_ne_zero_lem]⟩) fun h => ⟨1, by
        rw [h, ← exp_pi_mul_I, ex]; congr 1; push_cast; ring⟩
    have h1 := hψ (lift μ)
    have h2 := D.form.matrix_linear_mem_lem_14 x (submoduleDef_248 (lift μ))
    rw [show artinGaloisDef_26 Ω (submoduleDef_248 (lift μ)) x = (e : ℂ)⁻¹ * p by rw [hx, mulVec_smul, complex_analytic_eq_zero_lem_10, hp]] at h1 h2
    rw [show IsPolynomialRingsExistsPred102 (lift μ) = μ from funext fun i => by simp [IsPolynomialRingsExistsPred102, lift]] at h1
    refine ⟨p + ε * e, (-Ω) *ᵥ lift k + (e : ℤ) • lift μ, ?_⟩
    rw [map_add, matrix_eq_lem_2930, Int.cast_natCast, smul_add, inv_smul_smul₀ he0, ← matrix_eq_lem_1022, ← mulVec_smul, ← hx]
    simp only [hM, LinearMap.smul_apply, map_smul, complex_analytic_eq_of_matrix_lem_22 D.form, smul_smul, h1, hε, ← artin_galois_eq_lem_10166,
      eq_neg_of_add_eq_zero_left h2]
    congr 2
    push_cast
    field_simp
    ring
  choose n y hy using this
  let q : (ι → Fin e) ≃ (ι → ZMod e) := Equiv.piCongrRight fun _ => (ZMod.finEquiv e).toEquiv
  exact ⟨c, n ∘ q, y ∘ q, hc0, by
    rw [← hc, map_sum, Finset.sum_congr rfl fun μ _ => hy μ, ← q.sum_comp]; rfl⟩

theorem prime_spectrum_ideal_norm_ideal_le_lem_2 (D₁ : SchemesCurvesNs262 Ω χ J Θ) (D₂ : SchemesCurvesNs262 Ω χ' J' witt_fld) {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D)
    (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (matrix_eq_zero_lem_168 : artin_galois_iff_lem_86 A * J = J' * artin_galois_iff_lem_86 A) : ∃ s : ℂ, s ≠ 0 ∧ ∀ M : ℕ, 0 < M → ∀ c : ι → ℤ,
    ∃ (n : (ι → Fin (2 * D)) → ℤ) (x : (ι → Fin (2 * D)) → ι → ℤ), ∀ y,
      s * L Ω ((M : ℂ)⁻¹ • submoduleDef_248 c) witt_fld ((D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A *ᵥ y) = ∑ m, ex (n m / (2 * (2 * D ^ 2 * M) ^ 2 : ℕ)) *
        L Ω (((2 * D ^ 2 * M : ℕ) : ℂ)⁻¹ • submoduleDef_248 (x m)) Θ y := by
  have hF := D₁.form
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha := linear_recurrence_eq_of_matrix_lem_2 hD hA
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := matrix_norm_le_lem hF ha
  have h_eq_hyp_1068 : ((D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A) * CoreArithmeticNs4000.matrixMatrixDef_14 J = CoreArithmeticNs4000.matrixMatrixDef_14 J' * ((D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A) := by
    rw [smul_mul_assoc, mul_smul_comm, ← matrix_eq_lem_2388, ← map_mul, ← map_mul, matrix_eq_zero_lem_168]
  simp only [← smul_mulVec]
  rw [show -(polynomial_rings_eq_of_matrix_lem_166 Ω * ((D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A)ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω) = (D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 (-(Ω * Aᵀ * Ω)) by simp [matrix_eq_lem_1354]] at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850
  generalize (D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A = a, -(Ω * Aᵀ * Ω) = B at *
  have hz : ∀ m, ((D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 B) *ᵥ submoduleDef_248 m = (D : ℂ)⁻¹ • submoduleDef_248 (B *ᵥ m) := fun m => by rw [smul_mulVec, matrix_eq_lem_1022]
  generalize (D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 B = b at *
  have hb : bᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * b = polynomial_rings_eq_of_matrix_lem_166 Ω := by
    conv_lhs => rw [← ha, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, core_arithmetic_le_lem_2850]
    simp
  obtain ⟨s, n, x, s0, e⟩ := proj D₂ (complex_analytic_mem_of_matrix_lem_4 hb (by
    linear_combination (norm := noncomm_ring) core_arithmetic_le_lem_4728 * (CoreArithmeticNs4000.matrixMatrixDef_14 J * b) - b * h_eq_hyp_1068 * b - b * CoreArithmeticNs4000.matrixMatrixDef_14 J' * core_arithmetic_le_lem_2850) D₁.artin_galois_prop_lem_1672)
    (fun h => D₁.ne (funext fun y => by simpa [core_arithmetic_le_lem_4728] using congrFun h (a *ᵥ y))) hD fun m => funext fun y => by
      rw [complex_analytic_eq_of_matrix_lem_14 hb, hz, mulVec_smul, matrix_eq_lem_2930, smul_smul, show (D : ℂ)⁻¹ * ((2 * D : ℕ) : ℤ) = 2 by
        push_cast; field_simp, two_smul, ← map_add, D₁.law, D₁.complex_analytic_eq_lem_908, one_smul]
  refine ⟨s, s0, fun M hM c => ?_⟩
  have M0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  choose p hp using fun m => complex_analytic_eq_of_matrix_lem_16 Ω (matrix_mem_lem_242 c) (matrix_mem_lem_242 (x m))
  refine ⟨fun m => 2 * D ^ 3 * M * (n m * M + p m), fun m => B *ᵥ ((2 * D : ℤ) • c + (M : ℤ) • x m), fun y => ?_⟩
  have := congrFun (congrArg (L Ω ((M : ℂ)⁻¹ • submoduleDef_248 c)) e) (a *ᵥ y)
  simp only [map_smul, map_sum, complex_analytic_eq_of_matrix_lem_22 hF, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, complex_analytic_eq_of_matrix_lem_14 hb, mulVec_mulVec, core_arithmetic_le_lem_4728,
    one_mulVec, complex_analytic_eq_lem_218, complex_analytic_eq_zero_lem_10, hp, ← mul_assoc, ← artin_galois_eq_lem_10166, mulVec_add, mulVec_smul, hz] at this
  refine this.trans (Finset.sum_congr rfl fun m _ => ?_)
  congr 3
  · push_cast
    field_simp
  · simp only [mulVec_add, mulVec_smul, map_add, matrix_eq_lem_2930, smul_add, smul_smul]
    push_cast
    congr 3 <;> field_simp

theorem matrix_eq_lem_2790 {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × κ → R) (i j) :
    (IsMvpolyPolyCardExistsPred10 κ A *ᵥ x) (i, j) = (A *ᵥ fun i => x (i, j)) i := by
  simp [IsMvpolyPolyCardExistsPred10, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

theorem sum_eq_of_matrix_lem_228 (x y : ι × κ → ℂ) : artinGaloisDef_26 (IsMvpolyPolyCardExistsPred10 κ Ω) x y = ∑ j, artinGaloisDef_26 Ω (fun i => x (i, j)) fun i => y (i, j) := by
  rw [artinGaloisDef_26, show polynomial_rings_eq_of_matrix_lem_166 (IsMvpolyPolyCardExistsPred10 κ Ω) = IsMvpolyPolyCardExistsPred10 κ (polynomial_rings_eq_of_matrix_lem_166 Ω) from blockDiagonal_map _ _ (map_zero _), dotProduct,
    Fintype.sum_prod_type_right]
  simp only [matrix_eq_lem_2790]
  rfl

theorem sum_exists_lem_152 (c : ℂ) (x y : ι × κ → ℂ) :
    ex (c * artinGaloisDef_26 (IsMvpolyPolyCardExistsPred10 κ Ω) x y) = ∏ j, ex (c * artinGaloisDef_26 Ω (fun i => x (i, j)) fun i => y (i, j)) := by
  simp only [ex, sum_eq_of_matrix_lem_228, Finset.mul_sum, exp_sum]

theorem prod_eq_lem_156 (x y : ι × κ → ℂ) : L (IsMvpolyPolyCardExistsPred10 κ Ω) x (fun y => ∏ j, Θ fun i => y (i, j)) y =
    ∏ j, L Ω (fun i => x (i, j)) Θ fun i => y (i, j) := by
  simp only [CoreArithmeticNs4000.complex_analytic_eq_of_matrix_lem, div_eq_inv_mul, ← neg_mul_comm, sum_exists_lem_152, Finset.prod_mul_distrib]
  rfl

theorem pow (D : SchemesCurvesNs262 Ω χ J Θ) : SchemesCurvesNs262 (IsMvpolyPolyCardExistsPred10 κ Ω) (fun m => ∏ j, χ fun i => m (i, j)) (IsMvpolyPolyCardExistsPred10 κ J)
    fun y => ∏ j, Θ fun i => y (i, j) := by
  obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y₀ ≠ 0 := hy
  have sq : ∀ {R : Type} [CommRing R] {A : Matrix ι ι R}, A * A = -1 → IsMvpolyPolyCardExistsPred10 κ A * IsMvpolyPolyCardExistsPred10 κ A = -1 := fun h => by
    rw [IsMvpolyPolyCardExistsPred10, ← blockDiagonal_mul, h, ← blockDiagonal_one, ← blockDiagonal_neg]; rfl
  have norm_le_of_matrix_abs_lem_2 : ∀ v : ι × κ → ℂ, CoreArithmeticNs4000.matrixMatrixDef_14 (IsMvpolyPolyCardExistsPred10 κ J) *ᵥ v = I • v ↔ ∀ j, (CoreArithmeticNs4000.matrixMatrixDef_14 J *ᵥ fun i => v (i, j)) = I • fun i => v (i, j) :=
    fun v => by
      rw [show CoreArithmeticNs4000.matrixMatrixDef_14 (IsMvpolyPolyCardExistsPred10 κ J) = IsMvpolyPolyCardExistsPred10 κ (CoreArithmeticNs4000.matrixMatrixDef_14 J) from blockDiagonal_map _ _ (map_zero _), funext_iff, Prod.forall,
        forall_comm]
      simp only [matrix_eq_lem_2790, funext_iff, Pi.smul_apply]
  refine ⟨⟨by rw [IsMvpolyPolyCardExistsPred10, blockDiagonal_transpose, ← blockDiagonal_neg, D.form.mvpolyPolySumDef_28]; rfl, sq D.form.sq⟩, sq D.sq, ?_,
    fun m => by simp only [← Finset.prod_mul_distrib, D.TensorLiouvilleStruct26, Finset.prod_const_one], ⟨?_, fun v core_arithmetic_eq_lem_15176 y => ?_⟩,
    fun m => funext fun y => ?_, Function.ne_iff.2 ⟨fun p => y₀ p.1, Finset.prod_ne_zero_iff.2 fun _ _ => hy⟩,
    fun f hf hl => ?_⟩
  · rw [show artin_galois_iff_lem_86 (IsMvpolyPolyCardExistsPred10 κ Ω) = IsMvpolyPolyCardExistsPred10 κ (artin_galois_iff_lem_86 Ω) from blockDiagonal_map _ _ (map_zero _), IsMvpolyPolyCardExistsPred10, IsMvpolyPolyCardExistsPred10, blockDiagonal_transpose,
      ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_add, ← blockDiagonal_zero]
    exact congrArg _ (funext fun _ => D.sp)
  · have := fun j : κ => D.artin_galois_prop_lem_1672.1.comp (LinearMap.funLeft ℂ ℂ fun i => (i, j)) 0
    simp only [add_zero] at this
    exact ⟨continuous_finsetProd _ fun j _ => (this j).1, fun p q =>
      Differentiable.fun_finsetProd fun j _ => (this j).2 p q⟩
  · simp only [div_eq_inv_mul, ← neg_mul_comm, sum_exists_lem_152, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (D.artin_galois_prop_lem_1672.2 _ ((norm_le_of_matrix_abs_lem_2 v).1 core_arithmetic_eq_lem_15176 j) fun i => y (i, j)).trans (by
      rw [neg_div, div_eq_inv_mul, ← neg_mul])
  · rw [prod_eq_lem_156, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => congrFun (D.law fun i => m (i, j)) _
  have h1 : ∀ j (z : ι × κ → ℂ), ∃ c : ℂ, (fun y => f fun p => if p.2 = j then y p.1 else z p) = c • Θ := fun j z => by
    have o : ∀ v y : ι → ℂ, artinGaloisDef_26 (IsMvpolyPolyCardExistsPred10 κ Ω) (fun p => if p.2 = j then v p.1 else 0)
        (fun p => if p.2 = j then y p.1 else z p) = artinGaloisDef_26 Ω v y := fun v y => by
      rw [sum_eq_of_matrix_lem_228, Finset.sum_eq_single j (fun l _ h => by simp only [if_neg h]; exact complex_analytic_eq_zero_lem_70 _ _) (by simp)]
      simp
    have a : ∀ v y : ι → ℂ, (fun p : ι × κ => if p.2 = j then (y + v) p.1 else z p) =
        (fun p => if p.2 = j then y p.1 else z p) + fun p => if p.2 = j then v p.1 else 0 := fun v y =>
      funext fun p => by simp only [Pi.add_apply]; split_ifs <;> simp
    refine D.uniq _ ⟨?_, fun v core_arithmetic_eq_lem_15176 y => ?_⟩ fun m => complex_analytic_iff_lem_46.2 fun y => ?_
    · convert hf.1.comp (LinearMap.pi fun p : ι × κ => if p.2 = j then LinearMap.proj p.1 else 0)
        (fun p => if p.2 = j then 0 else z p) using 3
      ext p
      simp only [Pi.add_apply, LinearMap.pi_apply]
      split_ifs <;> simp
    · simp only [a, ← o]
      refine hf.2 _ ((norm_le_of_matrix_abs_lem_2 _).2 fun l => ?_) _
      by_cases h : l = j
      · simpa only [if_pos h] using core_arithmetic_eq_lem_15176
      · simp only [if_neg h]
        exact (mulVec_zero _).trans (smul_zero _).symm
    · have := complex_analytic_iff_lem_46.1 (hl fun p => if p.2 = j then m p.1 else 0) fun p => if p.2 = j then y p.1 else z p
      rw [show submoduleDef_248 (fun p : ι × κ => if p.2 = j then m p.1 else 0) = fun p => if p.2 = j then submoduleDef_248 m p.1 else 0 from
        funext fun p => by simp [complex_analytic_eq_lem_268], o, ← a, Finset.prod_eq_single j (fun l _ h => by
          simp only [if_neg h]; exact D.complex_analytic_eq_lem_942) (by simp)] at this
      simpa only [if_true] using this
  have h2 : ∀ (s : Finset κ) z, f z * Θ y₀ ^ s.card =
      (∏ j ∈ s, Θ fun i => z (i, j)) * f fun p => if p.2 ∈ s then y₀ p.1 else z p := fun s z => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      obtain ⟨c, hc⟩ := h1 j fun p => if p.2 ∈ s then y₀ p.1 else z p
      have e1 : (f fun p => if p.2 ∈ s then y₀ p.1 else z p) = c * Θ fun i => z (i, j) :=
        (congrArg f (funext fun p => by
          by_cases h : p.2 = j
          · subst h; simp [hj]
          · simp [h])).trans (congrFun hc _)
      have e2 : (f fun p => if p.2 ∈ insert j s then y₀ p.1 else z p) = c * Θ y₀ :=
        (congrArg f (funext fun p => by by_cases h : p.2 = j <;> simp [h])).trans (congrFun hc _)
      rw [Finset.card_insert_of_notMem hj, Finset.prod_insert hj, pow_succ, ← mul_assoc, ih, e1, e2]
      ring
  exact ⟨(f fun p => y₀ p.1) / Θ y₀ ^ Fintype.card κ, funext fun z => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hy), mul_comm _ (∏ _, _)]
    simpa using h2 Finset.univ z⟩

theorem card_exists_lem_116 {g : ℕ} (τ : ArtinGaloisNs1088 g) (N : ℕ) (a : artinGaloisDef_1040 g → ℤ) (y : artinGaloisDef_1040 g → ℝ) :
    MatrixLinearNs790.SchemesCurvesNs116 (-Matrix.J (Fin g) ℤ) (MatrixLinearNs790.matrix_linear_exists_lem N a) (MatrixLinearNs1854.IsArtinGaloisLePred46 τ) y =
      L (Matrix.J (Fin g) ℤ) ((N : ℂ)⁻¹ • submoduleDef_248 a) (artinGaloisDef_1422 τ) (sumDef y) := by
  rw [MatrixLinearNs790.SchemesCurvesNs116, CoreArithmeticNs4000.complex_analytic_eq_of_matrix_lem, MatrixLinearNs1854.combinatorics_graph_eq_lem_2566, show (N : ℂ)⁻¹ • submoduleDef_248 a = sumDef (MatrixLinearNs790.matrix_linear_exists_lem N a) from funext fun i => by
    simp [sumDef, MatrixLinearNs790.matrix_linear_exists_lem, complex_analytic_eq_lem_268, div_eq_inv_mul], show sumDef (y + MatrixLinearNs790.matrix_linear_exists_lem N a) = sumDef y + sumDef (MatrixLinearNs790.matrix_linear_exists_lem N a) from
      funext fun i => ofReal_add _ _, MatrixLinearNs790.complexAnalyticDef_42, ex]
  generalize Matrix.J (Fin g) ℤ = E
  congr 3
  simp [MatrixLinearNs790.artinGaloisDef_26, artinGaloisDef_26, dotProduct, mulVec, sumDef, matrix_eq_lem_2764, -Fintype.sum_sum_type]

theorem prime_abs_exists_lem_4 (A : Matrix ι ι ℤ) (D : ℕ) (y : ι → ℝ) :
    sumDef ((D : ℝ)⁻¹ • MatrixLinearNs790.submoduleMatrixMatrixDef_2 (MatrixLinearNs790.matrixMatrixDef_106 A) *ᵥ y) = (D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A *ᵥ sumDef y := funext fun i => by
  simp [sumDef, MatrixLinearNs790.submoduleMatrixMatrixDef_2, MatrixLinearNs790.matrixMatrixDef_106, mulVec, dotProduct, matrix_eq_lem_2764]

theorem matrix_linear_eventually_of_submodule_lem_4 (l1 : coefficientNorm) : IsMatrixMemPred2 := by
  have q : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ), MatrixLinearNs790.submoduleMatrixMatrixDef_2 (MatrixLinearNs790.matrixMatrixDef_106 A) = artin_galois_iff_lem_86 A := fun A =>
    Matrix.ext fun i j => Rat.cast_intCast _
  refine ⟨fun g A D hD hA τ hτ τ' hτ' matrix_eq_zero_lem_168 => ?_, fun g τ hτ κ _ _ A D ⟨hD, hA, matrix_eq_zero_lem_168⟩ => ?_⟩
  · obtain ⟨s, s0, H⟩ := prime_spectrum_ideal_norm_ideal_le_lem_2 (schemesCurvesDef_320 l1 hτ) (schemesCurvesDef_320 l1 hτ') hD hA (q A ▸ matrix_eq_zero_lem_168)
    obtain ⟨n, x, e⟩ := H 1 one_pos 0
    refine ⟨s, n, x, s0, fun y => ?_⟩
    have := e (sumDef y)
    rw [map_zero, smul_zero, matrix_eq_lem_1284, ← prime_abs_exists_lem_4, ← MatrixLinearNs1854.combinatorics_graph_eq_lem_2566, mul_one] at this
    refine this.trans (Finset.sum_congr rfl fun m _ => ?_)
    rw [card_exists_lem_116, OptimalSubvarieties.complexAnalyticDef_42, ex]
    congr 4
    push_cast
    ring
  · have n : ∀ {R : Type} [CommRing R] (X : AbelianHeightsNs14 g R), IsMvpolyPolyCardExistsPred10 κ (-X) = -IsMvpolyPolyCardExistsPred10 κ X := fun X => blockDiagonal_neg fun _ => X
    replace matrix_eq_zero_lem_168 : IsMvpolyPolyCardExistsPred10 κ (-artinGaloisDef_132 τ) * _ = _ * IsMvpolyPolyCardExistsPred10 κ (-artinGaloisDef_132 τ) := matrix_eq_zero_lem_168
    rw [n, mul_neg, neg_mul, smul_neg, neg_inj] at hA
    rw [n, mul_neg, neg_mul, neg_inj, q] at matrix_eq_zero_lem_168
    obtain ⟨s, s0, H⟩ := prime_spectrum_ideal_norm_ideal_le_lem_2 (pow (schemesCurvesDef_320 l1 hτ)) (pow (schemesCurvesDef_320 l1 hτ)) hD hA matrix_eq_zero_lem_168.symm
    refine ⟨s, s0, fun M hM c => ?_⟩
    obtain ⟨n, x, e⟩ := H M hM c
    refine ⟨fun m => ex (n m / (2 * (2 * D ^ 2 * M) ^ 2 : ℕ)), x, fun m => by
      rw [← zpow_natCast, ← polynomial_rings_eq_lem_1718, Int.cast_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by positivity)),
        artin_galois_ne_zero_lem_124], fun y => ?_⟩
    have := e (sumDef y)
    simp only [← prime_abs_exists_lem_4, prod_eq_lem_156] at this
    simp only [card_exists_lem_116]
    exact this

end OptimalSubvarieties.MatrixLinearNs748.I
