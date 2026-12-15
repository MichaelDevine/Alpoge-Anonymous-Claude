import Proofs.MatrixLinear.CoreArithmeticNs4000MatrixLinearNs774
import Proofs.MatrixLinear.CoreArithmeticNs4000Term
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs4000
open Matrix Complex MvPolynomial
variable {g : ℕ} {N : ℕ} {σ : ℂ ≃+* ℂ}

def matrixDef_724 (N : ℕ) (τ : ArtinGaloisNs1088 g) (G : Matrix (Fin g) (Fin g) ℤ) : ℂ := ex ((polynomial_rings_eq_of_matrix_lem_166 G * τ).trace / (2 * N ^ 2))
theorem polynomial_rings_eq_of_matrix_lem_4 (τ : ArtinGaloisNs1088 g) (G G' : Matrix (Fin g) (Fin g) ℤ) : matrixDef_724 N τ (G + G') = matrixDef_724 N τ G * matrixDef_724 N τ G' := by
  simp [matrixDef_724, add_mul, add_div, artin_galois_eq_lem_10166]
def PolynomialRingsNs134 (N : ℕ) (σ : ℂ ≃+* ℂ) (F F' : ArtinGaloisNs1088 g → ℂ) : Prop :=
  ∃ (Ξ : Type) (G : Ξ → Matrix (Fin g) (Fin g) ℤ) (b : Ξ → ℂ), (∀ ξ, 0 ≤ (G ξ).trace ∧ (G ξ).IsSymm) ∧
    (∀ C : ℤ, {ξ | (G ξ).trace ≤ C}.Finite) ∧ ∀ τ ∈ absDef_314 g,
      HasSum (fun ξ => b ξ * matrixDef_724 N τ (G ξ)) (F τ) ∧ HasSum (fun ξ => σ (b ξ) * matrixDef_724 N τ (G ξ)) (F' τ)
theorem polynomial_rings_eq_lem_6758 (c : ℂ) : PolynomialRingsNs134 (g := g) N σ (fun _ => c) (fun _ => σ c) :=
  ⟨Unit, fun _ => 0, fun _ => c, by simp, fun _ => Set.toFinite _, fun τ _ => by
    simpa [matrixDef_724, torus_fourier_ne_zero_lem] using And.intro (hasSum_fintype fun _ : Unit => c) (hasSum_fintype fun _ : Unit => σ c)⟩
theorem PolynomialRingsNs134.add {F F' H H' : ArtinGaloisNs1088 g → ℂ} (h : PolynomialRingsNs134 N σ F F') (h' : PolynomialRingsNs134 N σ H H') :
    PolynomialRingsNs134 N σ (fun τ => F τ + H τ) (fun τ => F' τ + H' τ) := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  obtain ⟨h_step_hyp_16826, G', b', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := h'
  refine ⟨Ξ ⊕ h_step_hyp_16826, Sum.elim G G', Sum.elim b b', by rintro (ξ | ξ) <;> simp [a1, mvpoly_poly_eq_lem_1986], fun C => ?_, fun τ hτ =>
    ⟨HasSum.sum (a3 τ hτ).1 (polynomial_rings_eq_lem_3516 τ hτ).1, HasSum.sum (a3 τ hτ).2 (polynomial_rings_eq_lem_3516 τ hτ).2⟩⟩
  refine (((a2 C).image .inl).union ((polynomial_rings_eq_lem_4406 C).image .inr)).subset ?_
  rintro (ξ | ξ) h
  exacts [Or.inl ⟨ξ, h, rfl⟩, Or.inr ⟨ξ, h, rfl⟩]
theorem has_sum_eq_lem_18 {Ξ : Type} {f f' : Ξ → ℂ} {a : ℂ} (h : HasSum f a) (e : ∀ ξ, f ξ = f' ξ) : HasSum f' a :=
  (_root_.funext e : f = f') ▸ h
theorem has_sum_eq_lem_32 {Ξ h_step_hyp_16826 : Type} {f : Ξ → ℂ} {f' : h_step_hyp_16826 → ℂ} {a a' : ℂ} (h : HasSum f a) (h' : HasSum f' a') :
    HasSum (fun p : Ξ × h_step_hyp_16826 => f p.1 * f' p.2) (a * a') :=
  h.mul h' (summable_mul_of_summable_norm h.summable.norm h'.summable.norm)
theorem PolynomialRingsNs134.mul {F F' H H' : ArtinGaloisNs1088 g → ℂ} (h : PolynomialRingsNs134 N σ F F') (h' : PolynomialRingsNs134 N σ H H') :
    PolynomialRingsNs134 N σ (fun τ => F τ * H τ) (fun τ => F' τ * H' τ) := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  obtain ⟨h_step_hyp_16826, G', b', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := h'
  refine ⟨Ξ × h_step_hyp_16826, fun p => G p.1 + G' p.2, fun p => b p.1 * b' p.2, fun p => ⟨?_, (a1 _).2.add (mvpoly_poly_eq_lem_1986 _).2⟩,
    fun C => ((a2 C).prod (polynomial_rings_eq_lem_4406 C)).subset fun p hp => ?_, fun τ hτ => ⟨?_, ?_⟩⟩
  · rw [trace_add]; exact add_nonneg (a1 _).1 (mvpoly_poly_eq_lem_1986 _).1
  · have h1 : (G p.1).trace + (G' p.2).trace ≤ C := by simpa using hp
    have h2 := (a1 p.1).1
    have h3 := (mvpoly_poly_eq_lem_1986 p.2).1
    exact ⟨show (G p.1).trace ≤ C by linarith, show (G' p.2).trace ≤ C by linarith⟩
  · simpa only [polynomial_rings_eq_of_matrix_lem_4, mul_mul_mul_comm (b _)] using has_sum_eq_lem_32 (a3 τ hτ).1 (polynomial_rings_eq_lem_3516 τ hτ).1
  · simpa only [polynomial_rings_eq_of_matrix_lem_4, map_mul, mul_mul_mul_comm (σ (b _))] using has_sum_eq_lem_32 (a3 τ hτ).2 (polynomial_rings_eq_lem_3516 τ hτ).2
theorem polynomial_rings_eq_of_mvpoly_poly_lem_468 {κ : Type} {f f' : ArtinGaloisNs1088 g → κ → ℂ} (h : ∀ c, PolynomialRingsNs134 N σ (fun τ => f τ c) fun τ => f' τ c)
    (P : MvPolynomial κ ℂ) : PolynomialRingsNs134 N σ (fun τ => eval (f τ) P) fun τ => eval (f' τ) (map (σ : ℂ →+* ℂ) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using polynomial_rings_eq_lem_6758 c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p c hp => simpa only [map_mul, map_X, eval_X] using hp.mul (h c)
theorem PolynomialRingsNs134.mvpoly_poly_eq_lem_20 (hN : 0 < N) {F F' : ArtinGaloisNs1088 g → ℂ} (h : PolynomialRingsNs134 N σ F F') (h0 : ∀ τ ∈ absDef_314 g, F τ = 0) {τ : ArtinGaloisNs1088 g}
    (hτ : τ ∈ absDef_314 g) : F' τ = 0 := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 := has_sum_eq_of_norm_sum_lem (a3 τ hτ).1.summable.norm (fun ξ (p : Fin g × Fin g) => G ξ p.1 p.2) fun t => by
    let S : ArtinGaloisNs1088 g := Matrix.of fun i j => (t (i, j) : ℂ)
    have hs : τ + (N : ℂ) ^ 2 • (S + Sᵀ) ∈ absDef_314 g := by
      refine ⟨hτ.1.add ((isSymm_add_transpose_self S).smul _), ?_⟩
      convert hτ.2 using 1
      ext i j; simp [S, sq]
    rw [← h0 _ hs, ← (a3 _ hs).1.tsum_eq]
    congr 1; ext ξ
    rw [mul_assoc, matrixDef_724, matrixDef_724, ← artin_galois_eq_lem_10166]
    congr 2
    have e1 : (polynomial_rings_eq_of_matrix_lem_166 (G ξ) * S).trace = (polynomial_rings_eq_of_matrix_lem_166 (G ξ) * Sᵀ).trace := by
      rw [← trace_transpose, transpose_mul, ← matrix_eq_lem_1354, (a1 ξ).2.eq, trace_mul_comm]
    have e2 : (polynomial_rings_eq_of_matrix_lem_166 (G ξ) * Sᵀ).trace = submoduleDef_248 (fun p : Fin g × Fin g => G ξ p.1 p.2) ⬝ᵥ sumDef t := by
      simp [trace, mul_apply, dotProduct, complex_analytic_eq_lem_268, sumDef, S, matrix_eq_lem_2764, Fintype.sum_prod_type]
    rw [mul_add, mul_smul_comm, mul_add, trace_add, trace_smul, trace_add, e1, e2, smul_eq_mul]
    field_simp; ring
  have h2 := ((Equiv.sigmaFiberEquiv G).hasSum_iff.2 (a3 τ hτ).2).sigma (g := fun _ => 0) fun G₀ => by
    have : Fintype {ξ // G ξ = G₀} := ((a2 G₀.trace).subset fun ξ (h : G ξ = G₀) => h ▸ le_refl (G ξ).trace).fintype
    have h3 : HasSum (fun ξ : {ξ // G ξ = G₀} => b ξ * matrixDef_724 N τ G₀) 0 := by
      refine (hasSum_subtype_iff_indicator (s := {ξ | G ξ = G₀}) (f := fun ξ => b ξ * matrixDef_724 N τ G₀)).2 ?_
      refine has_sum_eq_lem_18 (h1 fun p => G₀ p.1 p.2) fun ξ => ?_
      by_cases h : G ξ = G₀
      · simp [h]
      · rw [Set.indicator_of_notMem (s := {ξ | G ξ = G₀}) h, if_neg fun h' => h (by ext i j; exact (congrFun h' (i, j)).symm)]
    have h4 := (hasSum_fintype _).unique h3
    rw [← Finset.sum_mul, mul_eq_zero_iff_right (show matrixDef_724 N τ G₀ ≠ 0 from torus_fourier_ne_zero_lem_4 _)] at h4
    have h5 := hasSum_fintype fun ξ : {ξ // G ξ = G₀} => σ (b ξ) * matrixDef_724 N τ G₀
    rw [← Finset.sum_mul, ← map_sum, h4, map_zero, zero_mul] at h5
    refine has_sum_eq_lem_18 h5 fun ξ => ?_
    simp [ξ.2]
  exact h2.unique hasSum_zero

def matrix_linear_le_lem_12 (g : ℕ) (k : ℤ) : AbelianHeightsNs14 g ℤ := fromBlocks (k • 1) 0 0 1
theorem polynomial_rings_eq_lem_1720 (k : ℤ) (y : artinGaloisDef_1040 g → ℤ) : (matrix_linear_le_lem_12 g k *ᵥ y) ∘ .inl = k • (y ∘ .inl) := by
  simp [matrix_linear_le_lem_12, fromBlocks_mulVec, smul_mulVec, -zsmul_eq_mul]
theorem polynomial_rings_eq_lem_1470 (k : ℤ) (y : artinGaloisDef_1040 g → ℤ) : (matrix_linear_le_lem_12 g k *ᵥ y) ∘ .inr = y ∘ .inr := by simp [matrix_linear_le_lem_12, fromBlocks_mulVec]
theorem polynomial_rings_lt_lem_178 : matrix_linear_le_lem_12 g 1 = 1 := by simp [matrix_linear_le_lem_12]
theorem polynomial_rings_eq_lem_880 (hN : 0 < N) (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℤ) (k : ℤ) (n : Fin g → ℤ) :
    term τ ((N : ℂ)⁻¹ • submoduleDef_248 (matrix_linear_le_lem_12 g k *ᵥ y)) n =
      ex ((2 * ((N : ℤ) • n - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) : ℤ) * (k / (2 * N ^ 2 : ℕ))) *
        matrixDef_724 N τ (vecMulVec ((N : ℤ) • n - y ∘ .inr) ((N : ℤ) • n - y ∘ .inr)) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e1 : ((N : ℂ)⁻¹ • submoduleDef_248 (matrix_linear_le_lem_12 g k *ᵥ y)) ∘ .inl = (N : ℂ)⁻¹ • (k : ℂ) • submoduleDef_248 (y ∘ .inl) := by
    rw [← matrix_eq_lem_2930, ← polynomial_rings_eq_lem_1720]; rfl
  have e2 : ((N : ℂ)⁻¹ • submoduleDef_248 (matrix_linear_le_lem_12 g k *ᵥ y)) ∘ .inr = (N : ℂ)⁻¹ • submoduleDef_248 (y ∘ .inr) := by rw [← polynomial_rings_eq_lem_1470 k y]; rfl
  have matrix_linear_eq_lem_9940 : submoduleDef_248 n - (N : ℂ)⁻¹ • submoduleDef_248 (y ∘ .inr) = (N : ℂ)⁻¹ • submoduleDef_248 ((N : ℤ) • n - y ∘ .inr) := by
    rw [map_sub, matrix_eq_lem_2930, smul_sub, Int.cast_natCast, inv_smul_smul₀ hN']
  rw [term, e1, e2, matrix_linear_eq_lem_9940, matrixDef_724, ← artin_galois_eq_lem_10166]
  generalize (N : ℤ) • n - y ∘ .inr = w
  have matrix_linear_eq_lem_662 : (polynomial_rings_eq_of_matrix_lem_166 (vecMulVec w w) * τ).trace = submoduleDef_248 w ⬝ᵥ τ *ᵥ submoduleDef_248 w := by
    rw [trace_mul_comm]
    simp [trace, mul_apply, dotProduct, mulVec, complex_analytic_eq_lem_268, matrix_eq_lem_2764, vecMulVec_apply, Finset.mul_sum, mul_comm,
      mul_left_comm, mul_assoc]
  congr 1
  simp only [matrix_linear_eq_lem_662, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, matrix_linear_eq_lem_13424]
  generalize w ⬝ᵥ (y ∘ .inl) = p
  generalize (y ∘ Sum.inr) ⬝ᵥ (y ∘ .inl) = q
  push_cast; field_simp; ring
theorem polynomial_rings_eq_lem_3294 (hN : 0 < N) {k : ℤ} (hk : σ (ex (1 / (2 * N ^ 2 : ℕ))) = ex (k / (2 * N ^ 2 : ℕ))) (y : artinGaloisDef_1040 g → ℤ) :
    PolynomialRingsNs134 N σ (fun τ => artinGaloisDef_1422 τ ((N : ℂ)⁻¹ • submoduleDef_248 y)) fun τ => artinGaloisDef_1422 τ ((N : ℂ)⁻¹ • submoduleDef_248 (matrix_linear_le_lem_12 g k *ᵥ y)) := by
  have ht : ∀ w : Fin g → ℤ, (vecMulVec w w).trace = ∑ i, w i * w i := fun w => rfl
  refine ⟨Fin g → ℤ, fun n => vecMulVec ((N : ℤ) • n - y ∘ .inr) ((N : ℤ) • n - y ∘ .inr), fun n =>
    ex ((2 * ((N : ℤ) • n - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) : ℤ) * (1 / (2 * N ^ 2 : ℕ))),
    fun n => ⟨Finset.sum_nonneg fun i _ => mul_self_nonneg _, transpose_vecMulVec _ _⟩, fun C => ?_, fun τ hτ => ⟨?_, ?_⟩⟩
  · refine ((Set.finite_Icc (fun _ : Fin g => -C) fun _ => C).preimage (f := fun n : Fin g → ℤ => (N : ℤ) • n - y ∘ .inr)
      fun a _ b _ h => smul_right_injective _ (Int.natCast_ne_zero.2 hN.ne') (sub_left_injective h)).subset fun n hn => ?_
    rw [Set.mem_setOf_eq, ht] at hn
    rw [Set.mem_preimage]
    generalize (N : ℤ) • n - y ∘ .inr = w at hn ⊢
    have := fun i => (Finset.single_le_sum (fun i _ => mul_self_nonneg (w i)) (Finset.mem_univ i)).trans hn
    exact ⟨fun i => by nlinarith [this i, Int.le_self_sq (-w i)], fun i => by nlinarith [this i, Int.le_self_sq (w i)]⟩
  · have := (diff_norm_eq_lem_6 hτ ((N : ℂ)⁻¹ • submoduleDef_248 y)).of_norm.hasSum
    refine has_sum_eq_lem_18 this fun n => ?_
    have := polynomial_rings_eq_lem_880 hN τ y 1 n
    rwa [polynomial_rings_lt_lem_178, one_mulVec, Int.cast_one] at this
  · have := (diff_norm_eq_lem_6 hτ ((N : ℂ)⁻¹ • submoduleDef_248 (matrix_linear_le_lem_12 g k *ᵥ y))).of_norm.hasSum
    refine has_sum_eq_lem_18 this fun n => ?_
    rw [polynomial_rings_eq_lem_880 hN, zmod_lt_lem_6 hk]

end MatrixLinearNs2372.CoreArithmeticNs4000
