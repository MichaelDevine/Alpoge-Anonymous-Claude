import Proofs.PolynomialRings.MatrixLinearNs192MatrixLinear486
import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearEqPart6
import Proofs.WittSubspace.PolynomialRingsNs58SumEq1664

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs192
open MatrixLinearNs2372 Matrix MvPolynomial ArtinGaloisNs298
open CoreArithmeticNs1418 (ContainsSpecialLinear E PolynomialRingsNs2300 PolynomialRingsNs232 Le matrix_linear_eq_lem_192 matrix_linear_prop_of_surj_lem_4 core_arithmetic_le_lem_4468 core_arithmetic_le_lem_5820 abs_le_lem_1444)
open MatrixLinearNs2372.CurveReduction (MatrixLinearNs1270)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def sum_eq_lem_12 (K : Subfield ℂ) (S : Set ℂ) : Subfield ℂ := (algebraicClosure (IntermediateField.adjoin K S) ℂ).toSubfield
section
variable {K : Subfield ℂ} {S : Set ℂ}
instance : IsAlgClosed (sum_eq_lem_12 K S) := (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed
theorem polynomial_rings_iff_lem_268 {t : ℂ} : t ∈ sum_eq_lem_12 K S ↔ IsAlgebraic (Algebra.adjoin K S) t :=
  mem_algebraicClosure_iff.trans IntermediateField.isAlgebraic_adjoin_iff
theorem artin_galois_le_lem_1796 : K ≤ sum_eq_lem_12 K S := fun t h => polynomial_rings_iff_lem_268.2
  (isAlgebraic_algebraMap (⟨t, (Algebra.adjoin K S).algebraMap_mem ⟨t, h⟩⟩ : Algebra.adjoin K S))
theorem artin_galois_le_lem_1874 {t : ℂ} (h : t ∈ S) : t ∈ sum_eq_lem_12 K S :=
  polynomial_rings_iff_lem_268.2 (isAlgebraic_algebraMap (⟨t, Algebra.subset_adjoin h⟩ : Algebra.adjoin K S))
theorem val_le_lem_234 {E : Subfield ℂ} (h : K ≤ E) (hS : S ⊆ E) : (IntermediateField.adjoin K S).toSubfield ≤ E :=
  Subfield.closure_le.2 (Set.union_subset (by rintro _ ⟨y, rfl⟩; exact h y.2) hS)
theorem polynomial_rings_le_lem_486 {E : Subfield ℂ} [IsAlgClosed E] (h : K ≤ E) (hS : S ⊆ E) : sum_eq_lem_12 K S ≤ E := fun _ ht =>
  artin_galois_mem_lem_1392 (artin_galois_le_lem_2018 (val_le_lem_234 h hS) (mem_algebraicClosure_iff.1 ht))
theorem card_le_of_matrix_lem_2 {ι ι' : Type} [Fintype ι] [Fintype ι'] {a : ι → ℂ} {b : ι' → ℂ} (ha : AlgebraicIndependent K a)
    (h : ∀ i, a i ∈ sum_eq_lem_12 K (Set.range b)) : Fintype.card ι ≤ Fintype.card ι' := by
  have core_arithmetic_le_lem_4728 : (AlgebraicIndependent.matroid K ℂ).Indep (Set.range a) := ha.to_subtype_range
  have s : Set.range a ⊆ (AlgebraicIndependent.matroid K ℂ).closure (Set.range b) := by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq]; exact polynomial_rings_iff_lem_268.1 (h i)
  have e := (core_arithmetic_le_lem_4728.encard_le_eRk_of_subset s).trans ((Matroid.eRk_closure_eq _ _).le.trans (Matroid.eRk_le_encard _ _))
  rw [← Set.image_univ, ← Set.image_univ, ha.injective.encard_image] at e
  have := e.trans (Set.encard_image_le _ _)
  simpa [Set.encard_univ] using this
theorem artin_galois_eq_lem_8974 [Countable K] (h : S.Countable) : Countable (sum_eq_lem_12 K S) := by
  have : Countable (IntermediateField.adjoin K S) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max _).trans (max_le (Cardinal.mk_le_aleph0_iff.2
      ((Set.countable_range _).union h).to_subtype) le_rfl)
  exact ((Algebraic.countable (IntermediateField.adjoin K S) ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype
end

section
variable {σ τ : Type}
def SmoothHypersurfaces (R : ℕ) (f : (σ → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial σ ℤ, MatrixLinearNs1270 P R (2 ^ R) ∧ ∀ x, f x = aeval x P
def ArtinGaloisNs1654 (d : ℕ) (f : (σ → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial σ ℤ, MatrixLinearNs1270 P d 1 ∧ ∀ x, f x = aeval x P
variable {d d' R : ℕ} {f f' : (σ → ℂ) → ℂ}
theorem ArtinGaloisNs1654.mvpoly_poly_eq_lem : ArtinGaloisNs1654 0 fun _ : σ → ℂ => 1 := ⟨1, fun t ρ _ _ => by simp, fun _ => by simp⟩
theorem ArtinGaloisNs1654.polynomialRingsDef_42 (i : σ) : ArtinGaloisNs1654 1 fun x => x i := ⟨X i, fun t ρ _ h => by simpa using h i, fun _ => by simp⟩
theorem ArtinGaloisNs1654.mono (h : ArtinGaloisNs1654 d f) (l : d ≤ d') : ArtinGaloisNs1654 d' f :=
  let ⟨P, a, b⟩ := h
  ⟨P, fun t ρ x y => (a t ρ x y).trans (by gcongr), b⟩
theorem ArtinGaloisNs1654.mul (h : ArtinGaloisNs1654 d f) (h' : ArtinGaloisNs1654 d' f') : ArtinGaloisNs1654 (d + d') fun x => f x * f' x := by
  obtain ⟨P, a, b⟩ := h
  obtain ⟨Q, c, e⟩ := h'
  refine ⟨P * Q, fun t ρ x y => ?_, fun x => by rw [map_mul, ← b, ← e]⟩
  rw [map_mul, norm_mul, pow_add, one_mul]
  exact mul_le_mul (by simpa using a t ρ x y) (by simpa using c t ρ x y) (norm_nonneg _) (by positivity)
theorem ArtinGaloisNs1654.sum_prod_mem_of_mvpoly_poly_lem {ι : Type} (s : Finset ι) {f : ι → (σ → ℂ) → ℂ} (h : ∀ i, ArtinGaloisNs1654 d (f i)) :
    ArtinGaloisNs1654 (s.card * d) fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ArtinGaloisNs1654.mvpoly_poly_eq_lem
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    exact ((h a).mul ih).mono (by ring_nf; rfl)
theorem ArtinGaloisNs1654.pow (h : ArtinGaloisNs1654 1 f) (n : ℕ) : ArtinGaloisNs1654 n fun x => f x ^ n := by simpa using ArtinGaloisNs1654.sum_prod_mem_of_mvpoly_poly_lem (Finset.range n) fun _ => h
theorem SmoothHypersurfaces.core_arithmetic_prop_lem_8 {ι : Type} (s : Finset ι) {f : ι → (σ → ℂ) → ℂ} (h : ∀ i, ArtinGaloisNs1654 R (f i)) (c : s.card ≤ R) :
    SmoothHypersurfaces R fun x => ∑ i ∈ s, f i x := by
  choose P a b using h
  refine ⟨∑ i ∈ s, P i, fun t ρ x y => ?_, fun x => by simp only [map_sum, b]⟩
  rw [map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => a i t ρ x y).trans ?_)
  rw [nsmul_eq_mul, one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast c.trans Nat.lt_two_pow_self.le) (by positivity)
theorem SmoothHypersurfaces.core_arithmetic_prop_lem_12 (h : ArtinGaloisNs1654 R f) (h' : ArtinGaloisNs1654 R f') (c : 1 ≤ R) : SmoothHypersurfaces R fun x => f x - f' x := by
  obtain ⟨P, a, b⟩ := h
  obtain ⟨Q, a', e⟩ := h'
  refine ⟨P - Q, fun t ρ x y => ?_, fun x => by rw [map_sub, ← b, ← e]⟩
  rw [map_sub]
  refine (norm_sub_le _ _).trans ((add_le_add (a t ρ x y) (a' t ρ x y)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_right₀ one_le_two c)) (by positivity)
theorem SmoothHypersurfaces.comp {D : ℕ} {F : MvPolynomial τ ℤ} (h : MatrixLinearNs1270 F D (2 ^ D)) {e : (σ → ℂ) → τ → ℂ} (he : ∀ k, ArtinGaloisNs1654 d fun x => e x k)
    (l : d * D ≤ R) (l' : D ≤ R) : SmoothHypersurfaces R fun x => aeval (e x) F := by
  choose Q a b using he
  have k : ∀ x, aeval x (aeval Q F) = aeval (e x) F := fun x => by
    rw [← AlgHom.comp_apply, comp_aeval]; exact congrArg (aeval · F) (funext fun k => (b k x).symm)
  refine ⟨aeval Q F, fun t ρ x y => ?_, fun x => (k x).symm⟩
  rw [k]
  refine (h _ (ρ ^ d) (one_le_pow₀ x) fun i => by rw [show e t i = _ from b i t]; simpa using a i t ρ x y).trans ?_
  rw [← pow_mul]
  exact mul_le_mul (pow_le_pow_right₀ one_le_two l') (pow_le_pow_right₀ x l) (by positivity) (by positivity)
theorem SmoothHypersurfaces.core_arithmetic_eq_lem_22754 (h : SmoothHypersurfaces R f) (e : σ → τ) : SmoothHypersurfaces R fun x => f fun i => x (e i) := by
  obtain ⟨P, a, b⟩ := h
  simp only [b]
  exact SmoothHypersurfaces.comp a (fun k => ArtinGaloisNs1654.polynomialRingsDef_42 (e k)) (by omega) le_rfl
theorem artin_galois_eq_lem_3240 {K : Subfield ℂ} (h : MatrixLinearNs1980 K f) (e : σ → τ) : MatrixLinearNs1980 K fun x => f fun i => x (e i) := by
  obtain ⟨P, a, b⟩ := h
  simp only [b]
  exact MatrixLinearNs1980.ev a fun k => MatrixLinearNs1980.polynomialRingsDef_42 (e k)
theorem sum_prod_le_of_norm_lem (x : σ → ℂ) (P : MvPolynomial σ ℤ) : eval x (MvPolynomial.map (Int.castRingHom ℂ) P) = aeval x P := by
  rw [eval_map, aeval_def]; rfl

def ArtinGaloisNs40 (D : ℕ) (f : (σ → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ D ∧ ∀ x, f x = eval x P
theorem tot_deg_le_of_mvpoly_poly_lem_290 {A : Type} [CommRing A] [Algebra A ℂ] (P : MvPolynomial τ A) {e : τ → MvPolynomial σ ℂ}
    (h : ∀ k, (e k).totalDegree ≤ 1) : (aeval e P).totalDegree ≤ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun m hm => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left _ (h i)).trans (mul_one _).le)).trans (le_totalDegree hm))
theorem artin_galois_eq_of_mvpoly_poly_lem_404 {A : Type} [CommRing A] [Algebra A ℂ] {P : MvPolynomial τ A} (h : P.totalDegree ≤ d) (e : τ → ℂ ⊕ σ) :
    ArtinGaloisNs40 d fun x => aeval (fun k => Sum.elim id x (e k)) P := by
  refine ⟨aeval (fun k => Sum.elim C X (e k)) P, (tot_deg_le_of_mvpoly_poly_lem_290 P fun k => by cases e k <;> simp).trans h, fun x => ?_⟩
  rw [map_aeval]
  refine (aeval_eq_eval₂Hom _ _).trans ?_
  congr 2
  · exact RingHom.ext fun a => by rw [RingHom.comp_apply, MvPolynomial.algebraMap_apply, eval_C]
  · ext k; cases e k <;> simp
theorem ArtinGaloisNs40.core_arithmetic_prop_lem_12 (h : ArtinGaloisNs40 d f) (e : σ → ℂ ⊕ τ) : ArtinGaloisNs40 d fun x => f fun k => Sum.elim id x (e k) := by
  obtain ⟨P, a, b⟩ := h
  simp only [b]
  exact artin_galois_eq_of_mvpoly_poly_lem_404 a e
theorem mvpoly_poly_tot_deg_mem_lem {ι : Type} (s : Finset ι) {f : ι → (σ → ℂ) → ℂ} (h : ∀ i ∈ s, ArtinGaloisNs40 d (f i) ∧ ∃ y, f i y ≠ 0) :
    ArtinGaloisNs40 (s.card * d) (fun x => ∏ i ∈ s, f i x) ∧ ∃ y, ∏ i ∈ s, f i y ≠ 0 := by
  choose! P a b using fun i hi => (h i hi).1
  have e : ∀ x, ∏ i ∈ s, f i x = eval x (∏ i ∈ s, P i) := fun x => by
    rw [map_prod]; exact Finset.prod_congr rfl fun i hi => b i hi x
  refine ⟨⟨_, (totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ a), e⟩, by_contra fun hn => ?_⟩
  obtain ⟨i, hi, z⟩ := Finset.prod_eq_zero_iff.1 (MvPolynomial.funext (q := 0) fun x =>
    (e x).symm.trans (not_not.1 fun y => hn ⟨x, y⟩))
  obtain ⟨y, hy⟩ := (h i hi).2
  exact hy (by rw [b i hi, z, map_zero])
theorem ArtinGaloisNs40.hom (h : ArtinGaloisNs40 d f) (c₀ : σ) : ∃ Q : MvPolynomial σ ℂ, Q.IsHomogeneous (d + 1) ∧
    ∀ x, eval x Q = 0 ↔ (x c₀ ≠ 0 → f (fun c => x c / x c₀) = 0) := by
  obtain ⟨P, a, b⟩ := h
  refine ⟨∑ k ∈ Finset.range (P.totalDegree + 1), X c₀ ^ (d + 1 - k) * homogeneousComponent k P,
    IsHomogeneous.sum _ _ _ fun k hk => ?_, fun x => ?_⟩
  · have := Finset.mem_range.1 hk
    convert (isHomogeneous_X_pow c₀ (d + 1 - k)).mul (homogeneousComponent_isHomogeneous k P) using 1
    omega
  simp only [map_sum, map_mul, map_pow, eval_X]
  by_cases z : x c₀ = 0
  · refine iff_of_true (Finset.sum_eq_zero fun k hk => ?_) fun n => absurd z n
    have := Finset.mem_range.1 hk
    rw [z, zero_pow (by omega), zero_mul]
  have : ∑ k ∈ Finset.range (P.totalDegree + 1), x c₀ ^ (d + 1 - k) * eval x (homogeneousComponent k P) =
      x c₀ ^ (d + 1) * f fun c => x c / x c₀ := by
    rw [b]
    conv_rhs => rw [← sum_homogeneousComponent P, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.1 hk
    have e : x = x c₀ • fun c => x c / x c₀ := funext fun c => (mul_div_cancel₀ _ z).symm
    rw [congrArg (eval · (homogeneousComponent k P)) e]
    simp only [artin_galois_eq_zero_of_mvpoly_poly_lem_26 (homogeneousComponent_isHomogeneous k P)]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  simp [this, z]
theorem mvpoly_poly_card_le_lem_40 (σ : Type) [Fintype σ] (Z : ℕ) : ∃ s : Finset (MvPolynomial σ ℤ),
    s.card ≤ (2 ^ Z + 2 ^ Z + 1) ^ (Z + 1) ^ Fintype.card σ ∧ ∀ f, MatrixLinearNs2108 Z f → f ∈ s := by
  classical
  refine ⟨Finset.univ.image fun a : (σ → Fin (Z + 1)) → Fin (2 ^ Z + 2 ^ Z + 1) =>
    ∑ m, monomial (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) ((a m : ℕ) - 2 ^ Z : ℤ),
    Finset.card_image_le.trans (by simp), fun f h => Finset.mem_image.2 ⟨fun m => ⟨(f.coeff
      (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) + 2 ^ Z).toNat, ?_⟩, Finset.mem_univ _, ?_⟩⟩
  · have := abs_le.1 (h.2 (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)))
    zify
    rw [Int.toNat_of_nonneg (by linarith)]
    linarith
  have inj : Function.Injective fun m : σ → Fin (Z + 1) => Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ) :=
    fun m m' e => funext fun i => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective e) i)
  have nn : ∀ m, ((f.coeff m + 2 ^ Z).toNat : ℤ) - 2 ^ Z = f.coeff m := fun m => by
    rw [Int.toNat_of_nonneg (by linarith [abs_le.1 (h.2 m)])]; ring
  simp only [nn]
  rw [← Finset.sum_image (f := fun m => monomial m (f.coeff m)) fun _ _ _ _ e => inj e]
  refine (Finset.sum_subset (fun d hd => Finset.mem_image.2 ⟨fun i => ⟨d i, Nat.lt_succ_of_le
    (((monomial_le_degreeOf i hd).trans (degreeOf_le_totalDegree f i)).trans h.1)⟩, Finset.mem_univ _,
    Finsupp.ext fun _ => rfl⟩) fun d _ hd => by rw [notMem_support_iff.1 hd, map_zero]).symm.trans f.as_sum.symm
end

theorem artin_galois_eq_lem_374 (tac_step_4 : CoreArithmeticNs2920) (matrixLinearDef_936 : F.MvpolyPolyIdealStruct104) {α₀ α β : Type} [Fintype α₀] [Fintype α] [Fintype β] {R : ℕ} (h_le_hyp_9428 : CoreArithmeticNs1418.ContainsSpecialLinear R)
    (c1 : Fintype.card (α₀ ⊕ α) ≤ R) (c2 : Fintype.card β ≤ R) (K : Subfield ℂ) [Countable K] (a₀ : α₀ → ℂ) (a : α → ℂ)
    (b : β → ℂ) : (∃ f : MvPolynomial (α₀ ⊕ α) ℤ, MatrixLinearNs1270 f (E 2 R) (2 ^ E 2 R) ∧ aeval (Sum.elim a₀ a) f = 0 ∧
      ∃ y, aeval (Sum.elim a₀ y) f ≠ 0) ∨ ∃ a' b', AlgebraicIndependent K a' ∧
      (∀ f, SmoothHypersurfaces R f → f (Sum.elim (Sum.elim a₀ a) b) = 0 → f (Sum.elim (Sum.elim a₀ a') b') = 0) ∧
      ∀ f, MatrixLinearNs1980 K f → f (Sum.elim (Sum.elim a₀ a') b') = 0 → f (Sum.elim (Sum.elim a₀ a) b) = 0 := by
  refine or_iff_not_imp_left.2 fun hn => ?_
  let φ : MvPolynomial (α₀ ⊕ α) ℂ →ₐ[ℂ] MvPolynomial α ℂ := aeval (Sum.elim (fun i => C (a₀ i)) X)
  have e : ∀ y P, eval y (φ P) = eval (Sum.elim a₀ y) P := fun y P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; cases i <;> simp [φ]
  have m : ∀ P, P ∈ RingHom.ker φ ↔ ∀ y, eval (Sum.elim a₀ y) P = 0 := fun P =>
    ⟨fun h y => by rw [← e, RingHom.mem_ker.1 h, map_zero], fun h => MvPolynomial.funext fun y => by rw [e, h, map_zero]⟩
  obtain ⟨q, ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩, core_arithmetic_exists_lem_1208⟩ := tac_step_4 _ β R h_le_hyp_9428 c1 c2 (Sum.elim a₀ a) b (RingHom.ker φ) ⟨RingHom.ker_isPrime φ,
    fun P h => (m P).1 h a, fun f x y => (m _).2 fun z => by
      rw [sum_prod_le_of_norm_lem]; exact by_contra fun w => hn ⟨f, x, y, z, w⟩⟩
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := matrixLinearDef_936 _ q K witt_subspace_eq_lem_336 (Set.countable_coe_iff.1 inferInstance)
  have core_arithmetic_le_lem_5916 : ∀ P ∈ q, eval x P = 0 := x1
  have ex : Sum.elim (Sum.elim a₀ fun i => x (.inl (.inr i))) (fun i => x (.inr i)) = x := by
    ext ((i | i) | i)
    · have := core_arithmetic_le_lem_5916 _ ((core_arithmetic_exists_lem_1208 (X (.inl i) - C (a₀ i))).2 ((m _).2 fun y => by simp))
      simp only [map_sub, rename_X, rename_C, eval_X, eval_C] at this
      exact (sub_eq_zero.1 this).symm
    all_goals rfl
  refine ⟨fun i => x (.inl (.inr i)), fun i => x (.inr i), algebraicIndependent_iff.2 fun P h => ?_, ?_, ?_⟩
  · have o : Over K (rename (Sum.inl : _ → (α₀ ⊕ α) ⊕ β) (rename Sum.inr (MvPolynomial.map K.subtype P))) :=
      schemes_curves_iff_lem.2 ⟨rename Sum.inl (rename Sum.inr P), by rw [map_rename, map_rename]⟩
    have := (m _).1 ((core_arithmetic_exists_lem_1208 _).1 (core_arithmetic_le_lem_5742 _ o (by rw [eval_rename, eval_rename, eval_map]; exact h)))
    refine map_injective K.subtype K.subtype.injective (MvPolynomial.funext fun y => ?_)
    have := this y
    rw [eval_rename] at this
    rw [map_zero, map_zero]
    exact this
  · rintro f ⟨P, p1, p2⟩ h
    rw [ex, p2, ← sum_prod_le_of_norm_lem]
    exact core_arithmetic_le_lem_5916 _ (matrix_linear_ne_zero_lem_334 P p1 (p2 _ ▸ h))
  · rintro f ⟨P, p1, p2⟩ h
    rw [ex, p2] at h
    rw [p2]
    exact core_arithmetic_exists_lem_182 _ (core_arithmetic_le_lem_5742 P p1 h)
end OptimalSubvarieties.MatrixLinearNs192
