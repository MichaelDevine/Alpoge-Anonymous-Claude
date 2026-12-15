import Proofs.ComplexAnalytic.MixedShimuraNormMatrixDet

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.MatrixLinearNs2150
open Matrix Complex PureShimura CoreArithmeticNs3622
open MatrixLinearNs2372 (artinGaloisDef_1040 AbelianHeightsNs14 ArtinGaloisNs1088 PolynomialRingsNs660 matrixDef_792 matrixDef_106)
open OptimalSubvarieties (linearRecurrenceDef matrixLinearDef_962 MatrixLinearNs2262 MatrixLinearNs1734 IsMatrixLinearIffPred110 IsMatrixLinearIffPred122 IsMatrixLinearIffPred138 IsDetIffPred6 matrix_linear_eq_lem_9940 matrixMatrixDef_14)

section
variable {A B V P Q : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A] [AddCommGroup B] [Module ℂ B]
  [FiniteDimensional ℂ B] [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
theorem det_prod_exists_of_matrix_lem (f : A × B →ₗ[ℂ] A × B) (a : A →ₗ[ℂ] A) (h : ∀ x y, (f (x, y)).1 = a x) :
    LinearMap.det f = LinearMap.det a * LinearMap.det (LinearMap.snd ℂ A B ∘ₗ f ∘ₗ LinearMap.inr ℂ A B) := by
  let u := Module.finBasis ℂ A
  let w := Module.finBasis ℂ B
  rw [← LinearMap.det_toMatrix (u.prod w), ← LinearMap.det_toMatrix u, ← LinearMap.det_toMatrix w,
    ← det_fromBlocks_zero₁₂ _ (LinearMap.toMatrix u w (LinearMap.snd ℂ A B ∘ₗ f ∘ₗ LinearMap.inl ℂ A B))]
  congr 1
  ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply, Module.Basis.prod_apply, h]
theorem det_eq_of_surj_lem (hat : V →ₗ[ℂ] P) (N : V →ₗ[ℂ] A) (C : A →ₗ[ℂ] V) (o : Function.Surjective hat) (k : ∀ x, N x = 0 ↔ hat x = 0)
    (d : LinearMap.det (N ∘ₗ C) ≠ 0) : Nonempty (P ≃ₗ[ℂ] A) ∧ ∀ κ : P ≃ₗ[ℂ] A, ∃ c, ∀ Γ : V →ₗ[ℂ] V,
      LinearMap.det (N ∘ₗ Γ ∘ₗ C) = c * LinearMap.det (hat ∘ₗ Γ ∘ₗ C ∘ₗ κ.toLinearMap) := by
  have b : Function.Bijective (N ∘ₗ C) := (LinearMap.equivOfDetNeZero _ d).bijective
  have s : ∀ x, ∃ y, N (C y) = N x ∧ hat (C y) = hat x := fun x => (b.2 (N x)).imp fun y e =>
    ⟨e, sub_eq_zero.1 (by rw [← map_sub, ← k, map_sub]; exact sub_eq_zero.2 e)⟩
  let θ := LinearEquiv.ofBijective (hat ∘ₗ C) ⟨(injective_iff_map_eq_zero _).2 fun y e =>
    (injective_iff_map_eq_zero _).1 b.1 y ((k _).2 e), fun p => by
      obtain ⟨x, rfl⟩ := o p; exact (s x).imp fun _ h => h.2⟩
  refine ⟨⟨θ.symm⟩, fun κ => ⟨LinearMap.det (κ.symm.toLinearMap ∘ₗ N ∘ₗ C ∘ₗ θ.symm.toLinearMap), fun Γ => ?_⟩⟩
  rw [← LinearMap.det_conj _ κ.symm, ← LinearMap.det_comp]
  refine congrArg _ (LinearMap.ext fun p => ?_)
  obtain ⟨y, e1, e2⟩ := s (Γ (C (κ p)))
  change κ.symm (N (Γ (C (κ p)))) = κ.symm (N (C (θ.symm (hat (Γ (C (κ p)))))))
  rw [← e2, show hat (C y) = θ y from rfl, θ.symm_apply_apply, e1]
theorem computable_abs_exists_lem (f : V →ₗ[ℂ] P) (g : V →ₗ[ℂ] Q) (h : ∀ x, g x = 0 → f x = 0) : ∃ k : Q →ₗ[ℂ] P, ∀ x, f x = k (g x) := by
  obtain ⟨s, e⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  obtain ⟨p, e'⟩ := (LinearMap.range g).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨f ∘ₗ s ∘ₗ p, fun x => sub_eq_zero.1 ?_⟩
  have : p (g x) = g.rangeRestrict x := LinearMap.congr_fun e' (g.rangeRestrict x)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, this, ← map_sub]
  exact h _ (by rw [map_sub]; exact sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun e (g.rangeRestrict x))).symm)
end
section
variable {a b c κ : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
theorem artin_galois_eq_zero_lem_558 {K : Type} [Field K] {M : Matrix a b K} (h : M.rank = Fintype.card a) : ∃ R : Matrix b a K, M * R = 1 := by
  obtain ⟨s, e⟩ := (toLin' M).exists_rightInverse_of_surjective
    (Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fintype_fun_eq_card K).symm))
  exact ⟨LinearMap.toMatrix' s, by rw [← LinearMap.toMatrix'_toLin' M, ← LinearMap.toMatrix'_comp, e, LinearMap.toMatrix'_id]⟩
def computable_eq_lem_48 (q : ℕ) (M : Matrix a b ℂ) : (Fin q → b → ℂ) →ₗ[ℂ] Fin q → a → ℂ :=
  LinearMap.pi fun t => (toLin' M).comp (LinearMap.proj t)
theorem matrix_det_eq_lem_44 (q : ℕ) (M : Matrix a b ℂ) (x : Fin q → b → ℂ) (t : Fin q) : computable_eq_lem_48 q M x t = M *ᵥ x t := rfl
theorem matrix_det_eq_lem_154 (q : ℕ) (M : Matrix a a ℂ) : LinearMap.det (computable_eq_lem_48 q M) = M.det ^ q := by
  rw [computable_eq_lem_48, LinearMap.det_pi]; simp
theorem matrix_linear_eq_lem_13306 [Fintype c] [DecidableEq c] (q : ℕ) (M : Matrix a b ℂ) (N : Matrix b c ℂ) : computable_eq_lem_48 q (M * N) = computable_eq_lem_48 q M ∘ₗ computable_eq_lem_48 q N :=
  LinearMap.ext fun _ => funext fun _ => (mulVec_mulVec _ _ _).symm
end
section
variable {a b c κ : Type}
def PolynomialRingsRingNs (F : (κ → ℂ) → Matrix a b ℂ) : Prop := ∃ L : Matrix a b (MvPolynomial κ ℂ), ∀ x, L.map (MvPolynomial.eval x) = F x
variable {F F' : (κ → ℂ) → Matrix a b ℂ}
theorem PolynomialRingsRingNs.artinGaloisDef_934 (h : ∀ i j, ∃ p, ∀ x, MvPolynomial.eval x p = F x i j) : PolynomialRingsRingNs F := by
  choose p h using h; exact ⟨of p, fun x => Matrix.ext fun i j => h i j x⟩
theorem PolynomialRingsRingNs.mvpoly_poly_matrix_exists_lem_10 (h : PolynomialRingsRingNs F) (i : a) (j : b) : ∃ p, ∀ x, MvPolynomial.eval x p = F x i j :=
  h.elim fun L e => ⟨L i j, fun x => congrFun (congrFun (e x) i) j⟩
theorem PolynomialRingsRingNs.k (A : Matrix a b ℂ) : PolynomialRingsRingNs fun _ : κ → ℂ => A := .artinGaloisDef_934 fun i j => ⟨.C (A i j), fun _ => MvPolynomial.eval_C _⟩
theorem PolynomialRingsRingNs.add (h : PolynomialRingsRingNs F) (h' : PolynomialRingsRingNs F') : PolynomialRingsRingNs fun x => F x + F' x :=
  h.elim fun L e => h'.elim fun L' e' => ⟨L + L', fun x => by rw [Matrix.map_add _ (map_add _), e, e']⟩
theorem PolynomialRingsRingNs.mul [Fintype b] {F' : (κ → ℂ) → Matrix b c ℂ} (h : PolynomialRingsRingNs F) (h' : PolynomialRingsRingNs F') : PolynomialRingsRingNs fun x => F x * F' x :=
  h.elim fun L e => h'.elim fun L' e' => ⟨L * L', fun x => by rw [Matrix.map_mul, e, e']⟩
theorem PolynomialRingsRingNs.congr (h : PolynomialRingsRingNs F) (e : ∀ x, F x = F' x) : PolynomialRingsRingNs F' := funext e ▸ h
theorem PolynomialRingsRingNs.mvpoly_poly_eq_lem_4 (h : PolynomialRingsRingNs F) : PolynomialRingsRingNs fun x => (F x)ᵀ := .artinGaloisDef_934 fun i j => h.mvpoly_poly_matrix_exists_lem_10 j i
theorem PolynomialRingsRingNs.matrix_linear_prop_of_mvpoly_poly_lem_16 [Fintype κ] [DecidableEq κ] (Φ : (κ → ℂ) →ₗ[ℂ] Matrix a b ℂ) : PolynomialRingsRingNs Φ := .artinGaloisDef_934 fun i j =>
  ⟨∑ k, .X k * .C (Φ (Pi.single k 1) i j), fun x => by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp [Matrix.sum_apply]⟩
theorem matrix_linear_eq_of_mvpoly_poly_lem_274 {P : Type} [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P] [Fintype κ] [DecidableEq κ]
    (Φ : (κ → ℂ) →ₗ[ℂ] P →ₗ[ℂ] P) : ∃ s, ∀ x, MvPolynomial.eval x s = LinearMap.det (Φ x) := by
  let u := Module.finBasis ℂ P
  obtain ⟨L, e⟩ := PolynomialRingsRingNs.matrix_linear_prop_of_mvpoly_poly_lem_16 ((LinearMap.toMatrix u u).toLinearMap ∘ₗ Φ)
  exact ⟨L.det, fun x => by rw [RingHom.map_det, ← LinearMap.det_toMatrix u]; exact congrArg _ (e x)⟩
end
section
variable {G g r : ℕ} {T T' : ArtinGaloisNs1088 G} {X Z : AbelianHeightsNs14 G ℂ}
theorem matrix_eq_zero_lem_76 (h : T.IsSymm) : matrixDef_792 T = (matrixDef_106 T)ᵀ * J (Fin G) ℂ := by
  rw [matrixDef_792, matrixDef_106, transpose_fromRows, J, fromCols_mul_fromBlocks, h.eq]; simp
theorem matrix_eq_zero_lem_104 (h : T.IsSymm) (s : PolynomialRingsNs660 X) : matrixDef_792 T * X = -((X * matrixDef_106 T)ᵀ * J (Fin G) ℂ) := by
  rw [matrix_eq_zero_lem_76 h, Matrix.mul_assoc, eq_neg_of_add_eq_zero_right s, transpose_mul, Matrix.mul_neg, Matrix.mul_assoc]
theorem matrix_linear_eq_zero_lem_1406 (h : X * matrixDef_106 T = I • matrixDef_106 T) {z : artinGaloisDef_1040 G → ℂ} (a : X *ᵥ z = -I • z) (b : matrixDef_792 T *ᵥ z = 0) : z = 0 := by
  have e : z = matrixDef_106 T *ᵥ (z ∘ Sum.inr) := by
    rw [matrixDef_792, fromCols_mulVec, one_mulVec, neg_mulVec, add_neg_eq_zero] at b
    rw [matrixDef_106, fromRows_mulVec, ← b, one_mulVec, Sum.elim_comp_inl_inr]
  have : X *ᵥ z = I • z := by rw [e, mulVec_mulVec, h, smul_mulVec]
  refine (smul_eq_zero.1 (show (2 * I) • z = 0 from ?_)).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
  rw [two_mul, add_smul, ← this, add_eq_zero_iff_eq_neg]; nth_rw 1 [a]; rw [this, neg_smul]
theorem matrix_linear_eq_of_det_lem_26 {γ : AbelianHeightsNs14 G ℤ} (h : (MatrixLinearNs2372.den γ T).det ≠ 0) :
    γ.map (Int.cast : ℤ → ℂ) * matrixDef_106 T = matrixDef_106 (MatrixLinearNs2372.arithmeticAction γ T) * MatrixLinearNs2372.den γ T := by
  conv_lhs => rw [← fromBlocks_toBlocks (γ.map _), matrixDef_106, fromBlocks_mul_fromRows]
  rw [matrixDef_106, fromRows_mul, MatrixLinearNs2372.arithmeticAction, Matrix.mul_assoc, nonsing_inv_mul _ h.isUnit]
  simp [MatrixLinearNs2372.den]
theorem matrix_linear_mem_lem_2690 (γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint G) : γ.1.map (Int.cast : ℤ → ℂ) ∈ symplecticGroup (Fin G) ℂ := by
  have := congrArg (Int.castRingHom ℂ).mapMatrix (SymplecticGroup.mem_iff'.1 γ.2)
  rw [map_mul, map_mul] at this
  rw [SymplecticGroup.mem_iff', ← Matrix.map_J _ (Int.castRingHom ℂ)]; exact this
theorem det_eq_lem_232 (γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint G) (h : (MatrixLinearNs2372.den γ.1 T).det ≠ 0) (s : T.IsSymm) (s' : (MatrixLinearNs2372.arithmeticAction γ.1 T).IsSymm) :
    (matrixDef_792 (MatrixLinearNs2372.arithmeticAction γ.1 T) * γ.1.map (Int.cast : ℤ → ℂ) * fromRows (1 : ArtinGaloisNs1088 G) (0 : ArtinGaloisNs1088 G)).det * (MatrixLinearNs2372.den γ.1 T).det = 1 := by
  rw [mul_comm, ← det_transpose (MatrixLinearNs2372.den _ _), ← det_mul, matrix_eq_zero_lem_76 s', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← transpose_mul, ← matrix_linear_eq_of_det_lem_26 h, transpose_mul, Matrix.mul_assoc (matrixDef_106 T)ᵀ, Matrix.mul_assoc (matrixDef_106 T)ᵀ,
    SymplecticGroup.mem_iff'.1 (matrix_linear_mem_lem_2690 γ), ← matrix_eq_zero_lem_76 s, matrixDef_792, fromCols_mul_fromRows]
  simp
theorem mvpoly_poly_coeff_lt_lem_20 {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] (f : R →+* R') {A : AbelianHeightsNs14 G R} (h : PolynomialRingsNs660 A) :
    PolynomialRingsNs660 (A.map f) := by
  have := congrArg f.mapMatrix h
  rw [map_add, map_mul, map_mul, map_zero] at this
  rw [PolynomialRingsNs660, ← Matrix.map_J _ f]; exact this
theorem abs_prod_exists_lem_2 : PolynomialRingsNs660 (0 : AbelianHeightsNs14 G ℂ) := by simp [PolynomialRingsNs660]
variable (c : ℂ) (a : AbelianHeightsNs14 g ℂ) (v : MatrixLinearNs2262 g r ℂ) (S : MatrixLinearNs1734 r ℂ) (T : ArtinGaloisNs1088 (g + r))
theorem matrix_linear_eq_zero_lem_1672 (i : artinGaloisDef_1040 g) (j : Fin r) : linearRecurrenceDef c a v S (matrix_linear_eq_lem_9940 g r (.inl i)) (matrix_linear_eq_lem_9940 g r (.inr (.inr j))) = v i j := by simp [linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920]
theorem matrix_linear_eq_zero_lem_224 : linearRecurrenceDef 0 0 (0 : MatrixLinearNs2262 g r ℂ) 0 = 0 := by simp [linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920]
theorem matrix_linear_eq_lem_9470 (M : IsMatrixLinearIffPred110) (t : ℂ) : t • linearRecurrenceDef c a v S = linearRecurrenceDef (t * c) (t • a) (t • v) (t • S) := by
  simpa only [matrix_linear_eq_zero_lem_224, zero_add] using ((M g r).1 ℂ 0 c t 0 a 0 v 0 S).1
theorem matrix_linear_eq_lem_13358 (M : IsMatrixLinearIffPred110) (c' : ℂ) (a' : AbelianHeightsNs14 g ℂ) (v' : MatrixLinearNs2262 g r ℂ) (S' : MatrixLinearNs1734 r ℂ) :
    linearRecurrenceDef c a v S + linearRecurrenceDef c' a' v' S' = linearRecurrenceDef (c + c') (a + a') (v + v') (S + S') := by
  simpa only [one_smul, one_mul] using ((M g r).1 ℂ c c' 1 a a' v v' S S').1
theorem artin_galois_ne_zero_lem_546 (i : Fin g) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd g j := fun h => by
  have := congrArg Fin.val h; simp at this; omega
theorem matrix_linear_eq_lem_5152 (i : Fin g) (j : Fin r) :
    (matrixDef_792 T * linearRecurrenceDef 0 0 v S * matrixDef_106 T) (Fin.castAdd r i) (Fin.natAdd g j) = (matrixDef_792 (OptimalSubvarieties.tau_2 T) * v) i j := by
  simp [mul_apply, ← (matrix_linear_eq_lem_9940 g r).sum_comp, linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920]
  simp [matrix_linear_eq_lem_9940, matrixDef_792, matrixDef_106, one_apply, OptimalSubvarieties.tau_2, artin_galois_ne_zero_lem_546]
theorem matrix_linear_eq_lem_1122 (i j : Fin r) : (matrixDef_792 T * linearRecurrenceDef 0 0 (0 : MatrixLinearNs2262 g r ℂ) S * matrixDef_106 T) (Fin.natAdd g i) (Fin.natAdd g j) = S i j := by
  simp [mul_apply, ← (matrix_linear_eq_lem_9940 g r).sum_comp, linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920]
  simp [matrix_linear_eq_lem_9940, matrixDef_792, matrixDef_106, one_apply]
end
end MixedShimura.MatrixLinearNs2150
