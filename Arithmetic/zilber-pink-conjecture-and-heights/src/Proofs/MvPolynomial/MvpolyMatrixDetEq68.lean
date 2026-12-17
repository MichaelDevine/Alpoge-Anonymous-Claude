import Proofs.Convex.ConvexMatrixDetDefs2

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.AuxNs5249
open Matrix Complex aux_sym_6671 AuxNs6218
open aux_sym_9078 (aux_sym_6975 AuxNs196 aux_sym_3628 aux_sym_2941 aux_sym_9036 aux_sym_1179)
open aux_sym_2832 (aux_sym_241 aux_sym_6869 aux_sym_8656 AuxNs4330 auxDef_11792 auxDef_12460 auxDef_13014 auxDef_11251 aux_sym_7858 aux_sym_267)

section
variable {A B V P Q : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A] [AddCommGroup B] [Module ℂ B]
  [FiniteDimensional ℂ B] [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
theorem det_eq_lem_16 (f : A × B →ₗ[ℂ] A × B) (a : A →ₗ[ℂ] A) (h : ∀ x y, (f (x, y)).1 = a x) :
    LinearMap.det f = LinearMap.det a * LinearMap.det (LinearMap.snd ℂ A B ∘ₗ f ∘ₗ LinearMap.inr ℂ A B) := by
  let u := Module.finBasis ℂ A
  let w := Module.finBasis ℂ B
  rw [← LinearMap.det_toMatrix (u.prod w), ← LinearMap.det_toMatrix u, ← LinearMap.det_toMatrix w,
    ← det_fromBlocks_zero₁₂ _ (LinearMap.toMatrix u w (LinearMap.snd ℂ A B ∘ₗ f ∘ₗ LinearMap.inl ℂ A B))]
  congr 1
  ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply, Module.Basis.prod_apply, h]
theorem det_linear_map_eq_lem_3 (hat : V →ₗ[ℂ] P) (N : V →ₗ[ℂ] A) (C : A →ₗ[ℂ] V) (o : Function.Surjective hat) (k : ∀ x, N x = 0 ↔ hat x = 0)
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
theorem aux_sym_111 (f : V →ₗ[ℂ] P) (g : V →ₗ[ℂ] Q) (h : ∀ x, g x = 0 → f x = 0) : ∃ k : Q →ₗ[ℂ] P, ∀ x, f x = k (g x) := by
  obtain ⟨s, e⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  obtain ⟨p, e'⟩ := (LinearMap.range g).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨f ∘ₗ s ∘ₗ p, fun x => sub_eq_zero.1 ?_⟩
  have : p (g x) = g.rangeRestrict x := LinearMap.congr_fun e' (g.rangeRestrict x)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, this, ← map_sub]
  exact h _ (by rw [map_sub]; exact sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun e (g.rangeRestrict x))).symm)
end
section
variable {a b c κ : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
theorem aux_eq_lem_9693 {K : Type} [Field K] {M : Matrix a b K} (h : M.rank = Fintype.card a) : ∃ R : Matrix b a K, M * R = 1 := by
  obtain ⟨s, e⟩ := (toLin' M).exists_rightInverse_of_surjective
    (Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fintype_fun_eq_card K).symm))
  exact ⟨LinearMap.toMatrix' s, by rw [← LinearMap.toMatrix'_toLin' M, ← LinearMap.toMatrix'_comp, e, LinearMap.toMatrix'_id]⟩
def aux_decl_406 (q : ℕ) (M : Matrix a b ℂ) : (Fin q → b → ℂ) →ₗ[ℂ] Fin q → a → ℂ :=
  LinearMap.pi fun t => (toLin' M).comp (LinearMap.proj t)
theorem eq_of_matrix_complex_lem_34 (q : ℕ) (M : Matrix a b ℂ) (x : Fin q → b → ℂ) (t : Fin q) : aux_decl_406 q M x t = M *ᵥ x t := rfl
theorem det_eq_lem_33 (q : ℕ) (M : Matrix a a ℂ) : LinearMap.det (aux_decl_406 q M) = M.det ^ q := by
  rw [aux_decl_406, LinearMap.det_pi]; simp
theorem aux_lem_31598 [Fintype c] [DecidableEq c] (q : ℕ) (M : Matrix a b ℂ) (N : Matrix b c ℂ) : aux_decl_406 q (M * N) = aux_decl_406 q M ∘ₗ aux_decl_406 q N :=
  LinearMap.ext fun _ => funext fun _ => (mulVec_mulVec _ _ _).symm
end
section
variable {a b c κ : Type}
def aux_sym_5904 (F : (κ → ℂ) → Matrix a b ℂ) : Prop := ∃ L : Matrix a b (MvPolynomial κ ℂ), ∀ x, L.map (MvPolynomial.eval x) = F x
variable {F F' : (κ → ℂ) → Matrix a b ℂ}
theorem aux_sym_5904.aux_sym_6188 (h : ∀ i j, ∃ p, ∀ x, MvPolynomial.eval x p = F x i j) : aux_sym_5904 F := by
  choose p h using h; exact ⟨of p, fun x => Matrix.ext fun i j => h i j x⟩
theorem aux_sym_5904.mvpoly_eval_eq_lem_39 (h : aux_sym_5904 F) (i : a) (j : b) : ∃ p, ∀ x, MvPolynomial.eval x p = F x i j :=
  h.elim fun L e => ⟨L i j, fun x => congrFun (congrFun (e x) i) j⟩
theorem aux_sym_5904.k (A : Matrix a b ℂ) : aux_sym_5904 fun _ : κ → ℂ => A := .aux_sym_6188 fun i j => ⟨.C (A i j), fun _ => MvPolynomial.eval_C _⟩
theorem aux_sym_5904.add (h : aux_sym_5904 F) (h' : aux_sym_5904 F') : aux_sym_5904 fun x => F x + F' x :=
  h.elim fun L e => h'.elim fun L' e' => ⟨L + L', fun x => by rw [Matrix.map_add _ (map_add _), e, e']⟩
theorem aux_sym_5904.mul [Fintype b] {F' : (κ → ℂ) → Matrix b c ℂ} (h : aux_sym_5904 F) (h' : aux_sym_5904 F') : aux_sym_5904 fun x => F x * F' x :=
  h.elim fun L e => h'.elim fun L' e' => ⟨L * L', fun x => by rw [Matrix.map_mul, e, e']⟩
theorem aux_sym_5904.congr (h : aux_sym_5904 F) (e : ∀ x, F x = F' x) : aux_sym_5904 F' := funext e ▸ h
theorem aux_sym_5904.aux_sym_79 (h : aux_sym_5904 F) : aux_sym_5904 fun x => (F x)ᵀ := .aux_sym_6188 fun i j => h.mvpoly_eval_eq_lem_39 j i
theorem aux_sym_5904.aux_sym_378 [Fintype κ] [DecidableEq κ] (Φ : (κ → ℂ) →ₗ[ℂ] Matrix a b ℂ) : aux_sym_5904 Φ := .aux_sym_6188 fun i j =>
  ⟨∑ k, .X k * .C (Φ (Pi.single k 1) i j), fun x => by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp [Matrix.sum_apply]⟩
theorem aux_sym_5331 {P : Type} [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P] [Fintype κ] [DecidableEq κ]
    (Φ : (κ → ℂ) →ₗ[ℂ] P →ₗ[ℂ] P) : ∃ s, ∀ x, MvPolynomial.eval x s = LinearMap.det (Φ x) := by
  let u := Module.finBasis ℂ P
  obtain ⟨L, e⟩ := aux_sym_5904.aux_sym_378 ((LinearMap.toMatrix u u).toLinearMap ∘ₗ Φ)
  exact ⟨L.det, fun x => by rw [RingHom.map_det, ← LinearMap.det_toMatrix u]; exact congrArg _ (e x)⟩
end
section
variable {G g r : ℕ} {T T' : aux_sym_3628 G} {X Z : AuxNs196 G ℂ}
theorem complex_eq_lem_189 (h : T.IsSymm) : aux_sym_9036 T = (aux_sym_1179 T)ᵀ * J (Fin G) ℂ := by
  rw [aux_sym_9036, aux_sym_1179, transpose_fromRows, J, fromCols_mul_fromBlocks, h.eq]; simp
theorem complex_eq_lem_296 (h : T.IsSymm) (s : aux_sym_2941 X) : aux_sym_9036 T * X = -((X * aux_sym_1179 T)ᵀ * J (Fin G) ℂ) := by
  rw [complex_eq_lem_189 h, Matrix.mul_assoc, eq_neg_of_add_eq_zero_right s, transpose_mul, Matrix.mul_neg, Matrix.mul_assoc]
theorem aux_lem_27365 (h : X * aux_sym_1179 T = I • aux_sym_1179 T) {z : aux_sym_6975 G → ℂ} (a : X *ᵥ z = -I • z) (b : aux_sym_9036 T *ᵥ z = 0) : z = 0 := by
  have e : z = aux_sym_1179 T *ᵥ (z ∘ Sum.inr) := by
    rw [aux_sym_9036, fromCols_mulVec, one_mulVec, neg_mulVec, add_neg_eq_zero] at b
    rw [aux_sym_1179, fromRows_mulVec, ← b, one_mulVec, Sum.elim_comp_inl_inr]
  have : X *ᵥ z = I • z := by rw [e, mulVec_mulVec, h, smul_mulVec]
  refine (smul_eq_zero.1 (show (2 * I) • z = 0 from ?_)).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
  rw [two_mul, add_smul, ← this, add_eq_zero_iff_eq_neg]; nth_rw 1 [a]; rw [this, neg_smul]
theorem complex_eq_of_det_lem {γ : AuxNs196 G ℤ} (h : (aux_sym_9078.den γ T).det ≠ 0) :
    γ.map (Int.cast : ℤ → ℂ) * aux_sym_1179 T = aux_sym_1179 (aux_sym_9078.aux_sym_47 γ T) * aux_sym_9078.den γ T := by
  conv_lhs => rw [← fromBlocks_toBlocks (γ.map _), aux_sym_1179, fromBlocks_mul_fromRows]
  rw [aux_sym_1179, fromRows_mul, aux_sym_9078.aux_sym_47, Matrix.mul_assoc, nonsing_inv_mul _ h.isUnit]
  simp [aux_sym_9078.den]
theorem complex_mem_lem_79 (γ : aux_sym_9078.aux_sym_5458 G) : γ.1.map (Int.cast : ℤ → ℂ) ∈ symplecticGroup (Fin G) ℂ := by
  have := congrArg (Int.castRingHom ℂ).mapMatrix (SymplecticGroup.mem_iff'.1 γ.2)
  rw [map_mul, map_mul] at this
  rw [SymplecticGroup.mem_iff', ← Matrix.map_J _ (Int.castRingHom ℂ)]; exact this
theorem complex_eq_of_det_lem_2 (γ : aux_sym_9078.aux_sym_5458 G) (h : (aux_sym_9078.den γ.1 T).det ≠ 0) (s : T.IsSymm) (s' : (aux_sym_9078.aux_sym_47 γ.1 T).IsSymm) :
    (aux_sym_9036 (aux_sym_9078.aux_sym_47 γ.1 T) * γ.1.map (Int.cast : ℤ → ℂ) * fromRows (1 : aux_sym_3628 G) (0 : aux_sym_3628 G)).det * (aux_sym_9078.den γ.1 T).det = 1 := by
  rw [mul_comm, ← det_transpose (aux_sym_9078.den _ _), ← det_mul, complex_eq_lem_189 s', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← transpose_mul, ← complex_eq_of_det_lem h, transpose_mul, Matrix.mul_assoc (aux_sym_1179 T)ᵀ, Matrix.mul_assoc (aux_sym_1179 T)ᵀ,
    SymplecticGroup.mem_iff'.1 (complex_mem_lem_79 γ), ← complex_eq_lem_189 s, aux_sym_9036, fromCols_mul_fromRows]
  simp
theorem aux_lem_22712 {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] (f : R →+* R') {A : AuxNs196 G R} (h : aux_sym_2941 A) :
    aux_sym_2941 (A.map f) := by
  have := congrArg f.mapMatrix h
  rw [map_add, map_mul, map_mul, map_zero] at this
  rw [aux_sym_2941, ← Matrix.map_J _ f]; exact this
theorem aux_sym_8210 : aux_sym_2941 (0 : AuxNs196 G ℂ) := by simp [aux_sym_2941]
variable (c : ℂ) (a : AuxNs196 g ℂ) (v : aux_sym_8656 g r ℂ) (S : AuxNs4330 r ℂ) (T : aux_sym_3628 (g + r))
theorem aux_eq_lem_16263 (i : aux_sym_6975 g) (j : Fin r) : aux_sym_241 c a v S (aux_sym_7858 g r (.inl i)) (aux_sym_7858 g r (.inr (.inr j))) = v i j := by simp [aux_sym_241, aux_sym_2832.aux_sym_7739]
theorem complex_eq_zero_lem_6 : aux_sym_241 0 0 (0 : aux_sym_8656 g r ℂ) 0 = 0 := by simp [aux_sym_241, aux_sym_2832.aux_sym_7739]
theorem aux_eq_lem_11169 (M : auxDef_11792) (t : ℂ) : t • aux_sym_241 c a v S = aux_sym_241 (t * c) (t • a) (t • v) (t • S) := by
  simpa only [complex_eq_zero_lem_6, zero_add] using ((M g r).1 ℂ 0 c t 0 a 0 v 0 S).1
theorem eq_of_complex_lem_1066 (M : auxDef_11792) (c' : ℂ) (a' : AuxNs196 g ℂ) (v' : aux_sym_8656 g r ℂ) (S' : AuxNs4330 r ℂ) :
    aux_sym_241 c a v S + aux_sym_241 c' a' v' S' = aux_sym_241 (c + c') (a + a') (v + v') (S + S') := by
  simpa only [one_smul, one_mul] using ((M g r).1 ℂ c c' 1 a a' v v' S S').1
theorem aux_sym_6887 (i : Fin g) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd g j := fun h => by
  have := congrArg Fin.val h; simp at this; omega
theorem aux_eq_lem_6114 (i : Fin g) (j : Fin r) :
    (aux_sym_9036 T * aux_sym_241 0 0 v S * aux_sym_1179 T) (Fin.castAdd r i) (Fin.natAdd g j) = (aux_sym_9036 (aux_sym_2832.aux_sym_358 T) * v) i j := by
  simp [mul_apply, ← (aux_sym_7858 g r).sum_comp, aux_sym_241, aux_sym_2832.aux_sym_7739]
  simp [aux_sym_7858, aux_sym_9036, aux_sym_1179, one_apply, aux_sym_2832.aux_sym_358, aux_sym_6887]
theorem complex_eq_lem_71 (i j : Fin r) : (aux_sym_9036 T * aux_sym_241 0 0 (0 : aux_sym_8656 g r ℂ) S * aux_sym_1179 T) (Fin.natAdd g i) (Fin.natAdd g j) = S i j := by
  simp [mul_apply, ← (aux_sym_7858 g r).sum_comp, aux_sym_241, aux_sym_2832.aux_sym_7739]
  simp [aux_sym_7858, aux_sym_9036, aux_sym_1179, one_apply]
end
end AuxNs1671.AuxNs5249
