import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.MatrixLinearNs206
open MatrixLinearNs2372.CurveReduction MvPolynomial
open CoreArithmeticNs1418 (ContainsSpecialLinear absDef_436 Le)
variable {ι σ τ γ ν F A : Type} [Field F] [CommRing A]

abbrev CoreArithmeticNs3798 (Y : ℕ) (f : MvPolynomial ι ℤ) : Prop := MatrixLinearNs1270 f Y (2 ^ Y)
def val_iff_lem_160 [Fintype ι] (z v : ι → A) (f : MvPolynomial ι ℤ) : A := ∑ l, v l * aeval z (pderiv l f)
def submoduleDef_32 [Fintype ι] (Y : ℕ) (z : ι → F) : Submodule F (ι → F) where
  carrier := {v | ∀ f, CoreArithmeticNs3798 Y f → aeval z f = 0 → val_iff_lem_160 z v f = 0}
  add_mem' a b f h e := by
    have := congrArg₂ (· + ·) (a f h e) (b f h e)
    simpa only [val_iff_lem_160, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_zero] using this
  zero_mem' f _ _ := by simp [val_iff_lem_160]
  smul_mem' c v a f h e := by
    have := congrArg (c * ·) (a f h e)
    simpa only [val_iff_lem_160, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, mul_zero] using this
def artinGaloisDef_1596 [Fintype γ] [Fintype ν] (Y : ℕ) (κ : γ → F) (x : ν → F) : Submodule F (ν → F) := (submoduleDef_32 Y (Sum.elim κ x)).comap
  (⟨⟨Sum.elim 0, fun _ _ => funext (Sum.rec (fun _ => (add_zero _).symm) fun _ => rfl)⟩,
    fun c _ => funext (Sum.rec (fun _ => (mul_zero c).symm) fun _ => rfl)⟩ : (ν → F) →ₗ[F] γ ⊕ ν → F)
theorem matrix_linear_iff_lem_1184 [Fintype γ] [Fintype ν] {Y : ℕ} {κ : γ → F} {x v : ν → F} :
    v ∈ artinGaloisDef_1596 Y κ x ↔ Sum.elim (0 : γ → F) v ∈ submoduleDef_32 Y (Sum.elim κ x) := Iff.rfl
def Stab (X Z : ℕ) (z : ι → F) : Prop := ∀ (σ : Type) (I : σ → ι), Indep (z ∘ I) X → Indep (z ∘ I) Z
structure AbelianHeightsNs16 [Fintype ι] (X Y : ℕ) (z : ι → F) : Prop where
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ContainsSpecialLinear X
  card : Fintype.card ι ≤ X
  le : absDef_436 4 X ≤ Y
  artin_galois_exists_of_submodule_lem : Stab X (absDef_436 40 Y) z

theorem CoreArithmeticNs3798.mono {Y Y' : ℕ} {f : MvPolynomial ι ℤ} (h : CoreArithmeticNs3798 Y f) (l : Y ≤ Y') : CoreArithmeticNs3798 Y' f :=
  MatrixLinearNs1270.mono h l (pow_le_pow_right₀ one_le_two l)
theorem artin_galois_prop_of_mvpoly_poly_lem_46 {D : ℕ} {B : ℝ} {f : MvPolynomial σ ℤ} (h : MatrixLinearNs1270 f D B) (e : σ → τ) : MatrixLinearNs1270 (rename e f) D B :=
  fun t ρ h1 h2 => by rw [aeval_rename]; exact h _ ρ h1 fun i => h2 _
theorem val_iff_lem_398 (i j : ι) : CoreArithmeticNs3798 1 (X i - X j) := ((MatrixLinearNs1270.X i).core_arithmetic_prop_lem_12 (MatrixLinearNs1270.X j)).mono le_rfl (by norm_num)

section
variable [Fintype ι] {z v : ι → A} {Y Y' : ℕ}
theorem mvpoly_poly_eq_zero_lem_136 (a : ℤ) : val_iff_lem_160 z v (C a) = 0 := by simp only [val_iff_lem_160, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
theorem deriv_eq_lem_666 (i : ι) : val_iff_lem_160 z v (X i) = v i := by
  classical
  rw [val_iff_lem_160, Finset.sum_eq_single i (fun l _ h => by rw [pderiv_X_of_ne h.symm]; simp) (by simp), pderiv_X_self]; simp
theorem matrix_eq_lem_1552 (f g : MvPolynomial ι ℤ) : val_iff_lem_160 z v (f + g) = val_iff_lem_160 z v f + val_iff_lem_160 z v g := by
  simp only [val_iff_lem_160, map_add, mul_add, Finset.sum_add_distrib]
theorem abelian_heights_eq_lem_1484 (f g : MvPolynomial ι ℤ) : val_iff_lem_160 z v (f - g) = val_iff_lem_160 z v f - val_iff_lem_160 z v g := by
  simp only [val_iff_lem_160, map_sub, mul_sub, Finset.sum_sub_distrib]
theorem witt_subspace_ne_zero_lem_262 (f g : MvPolynomial ι ℤ) : val_iff_lem_160 z v (f * g) = aeval z f * val_iff_lem_160 z v g + aeval z g * val_iff_lem_160 z v f := by
  simp only [val_iff_lem_160, Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    mul_left_comm]
theorem sum_mem_lem_592 {α : Type} (s : Finset α) (f : α → MvPolynomial ι ℤ) : val_iff_lem_160 z v (∑ a ∈ s, f a) = ∑ a ∈ s, val_iff_lem_160 z v (f a) := by
  simp only [val_iff_lem_160, map_sum, Finset.mul_sum]; exact Finset.sum_comm
theorem matrix_linear_eq_of_mvpoly_poly_lem_342 [Fintype τ] (G : τ → MvPolynomial ι ℤ) (f : MvPolynomial τ ℤ) :
    val_iff_lem_160 z v (aeval G f) = val_iff_lem_160 (fun j => aeval z (G j)) (fun j => val_iff_lem_160 z v (G j)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C, mvpoly_poly_eq_zero_lem_136]; exact mvpoly_poly_eq_zero_lem_136 a
  | add p q hp hq => rw [map_add, matrix_eq_lem_1552, matrix_eq_lem_1552, hp, hq]
  | mul_X p i hp => rw [map_mul, witt_subspace_ne_zero_lem_262, witt_subspace_ne_zero_lem_262, hp, aeval_X, aeval_X, deriv_eq_lem_666, comp_aeval_apply]
theorem mvpoly_poly_eq_lem_1300 [Fintype τ] (e : τ → ι) (f : MvPolynomial τ ℤ) : val_iff_lem_160 z v (rename e f) = val_iff_lem_160 (z ∘ e) (v ∘ e) f := by
  rw [rename_eq_aeval, matrix_linear_eq_of_mvpoly_poly_lem_342]
  simp only [Function.comp_def, aeval_X, deriv_eq_lem_666]
theorem matrix_linear_eq_of_mvpoly_poly_lem_400 {B : Type} [CommRing B] (φ : A →+* B) (f : MvPolynomial ι ℤ) : φ (aeval z f) = aeval (φ ∘ z) f ∧
    φ (val_iff_lem_160 z v f) = val_iff_lem_160 (φ ∘ z) (φ ∘ v) f := by
  have : ∀ f : MvPolynomial ι ℤ, φ (aeval z f) = aeval (φ ∘ z) f := comp_aeval_apply z φ.toIntAlgHom
  exact ⟨this f, by simp only [val_iff_lem_160, map_sum, map_mul, this, Function.comp_apply]⟩
theorem mvpoly_poly_deriv_eq_lem_196 (𝒟 : ι → MvPolynomial ι ℤ) (f : MvPolynomial ι ℤ) : aeval z (val_iff_lem_160 X 𝒟 f) = val_iff_lem_160 z (fun l => aeval z (𝒟 l)) f :=
  (matrix_linear_eq_of_mvpoly_poly_lem_400 (aeval z : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom f).2.trans (congrArg (val_iff_lem_160 · _ f) (funext (aeval_X z)))
theorem deriv_sum_le_of_mvpoly_poly_lem (𝒟 : ι → MvPolynomial ι ℤ) (f : MvPolynomial ι ℤ) : val_iff_lem_160 X 𝒟 f = ∑ l, 𝒟 l * pderiv l f :=
  Finset.sum_congr rfl fun l _ => congrArg _ (by
    convert aeval_X_left_apply (pderiv l f) <;> exact Subsingleton.elim _ _)
variable {z v : ι → F}
theorem matrix_linear_le_lem_2098 (l : Y ≤ Y') : submoduleDef_32 Y' z ≤ submoduleDef_32 Y z := fun _ h f s => h f (s.mono l)
theorem matrix_linear_le_lem_1280 [Fintype τ] (h : v ∈ submoduleDef_32 Y z) (e : τ → ι) : v ∘ e ∈ submoduleDef_32 Y (z ∘ e) := fun f s h0 => by
  rw [← mvpoly_poly_eq_lem_1300]; exact h _ (artin_galois_prop_of_mvpoly_poly_lem_46 s e) (by rwa [aeval_rename])
end
theorem matrix_linear_mem_lem_230 {γ' ν' : Type} [Fintype γ] [Fintype ν] [Fintype γ'] [Fintype ν'] {Y Y' : ℕ} {κ : γ → F} {κ' : γ' → F}
    {x v : ν' → F} (h : v ∈ artinGaloisDef_1596 Y' κ' x) (l : Y ≤ Y') (hκ : Set.range κ ⊆ Set.range κ') (e : ν → ν') :
    v ∘ e ∈ artinGaloisDef_1596 Y κ (x ∘ e) := by
  choose b hb using fun i => hκ ⟨i, rfl⟩
  have := matrix_linear_le_lem_1280 (matrix_linear_le_lem_2098 l (matrix_linear_iff_lem_1184.1 h)) (Sum.map b e)
  rw [Sum.elim_comp_map, Sum.elim_comp_map, show κ' ∘ b = κ from funext hb] at this
  exact this

theorem inj_eq_lem_34 {t : σ → F} {X Z : ℕ} (h : Indep t Z) (l : X ≤ Z) : Indep t X := fun f s => h f (CoreArithmeticNs3798.mono s l)
theorem matrix_linear_eq_of_inj_lem_56 {t : σ → F} {X : ℕ} (h : Indep t X) {e : τ → σ} (he : Function.Injective e) : Indep (t ∘ e) X :=
  fun f s h0 => rename_injective e he ((h _ (artin_galois_prop_of_mvpoly_poly_lem_46 s e) (by rwa [aeval_rename])).trans (map_zero _).symm)
theorem tensor_liouville_eq_lem_104 {t t' : σ → F} {X : ℕ} (h : Indep t X) (e : ∀ i, t' i = t i) : Indep t' X := funext e ▸ h
theorem inj_eq_lem_24 {z : ι → F} {I : σ → ι} {X : ℕ} (h : Indep (z ∘ I) X) (l : 1 ≤ X) : Function.Injective I :=
  fun i j e => X_injective (sub_eq_zero.1 (h _ ((val_iff_lem_398 i j).mono l) (by simp [e])))
theorem Stab.comp {z : ι → F} {X Z : ℕ} (h : Stab X Z z) (e : τ → ι) : Stab X Z (z ∘ e) := fun σ I => h σ (e ∘ I)
theorem AbelianHeightsNs16.comp [Fintype ι] [Fintype τ] {z : ι → F} {X Y : ℕ} (h : AbelianHeightsNs16 X Y z) (e : τ → ι) (l : Fintype.card τ ≤ X) :
    AbelianHeightsNs16 X Y (z ∘ e) := ⟨h.matrix_linear_mem_of_mvpoly_poly_lem_134, l, h.le, h.artin_galois_exists_of_submodule_lem.comp e⟩
theorem AbelianHeightsNs16.mono [Fintype ι] {z : ι → F} {X Y Y' : ℕ} (h : AbelianHeightsNs16 X Y z) (l : absDef_436 4 X ≤ Y') (l' : Y' ≤ Y) : AbelianHeightsNs16 X Y' z :=
  ⟨h.matrix_linear_mem_of_mvpoly_poly_lem_134, h.card, l, fun σ I a => inj_eq_lem_34 (h.artin_galois_exists_of_submodule_lem σ I a) (CoreArithmeticNs1418.abs_le_lem_1406 40 l')⟩

theorem matrix_linear_eq_lem_11074 {z : ι → F} {X Z : ℕ} (l : 1 ≤ X)
    (h : ∀ s : Set ι, Indep (z ∘ (Subtype.val : s → ι)) X → Indep (z ∘ (Subtype.val : s → ι)) Z) : Stab X Z z := by
  intro σ I hI
  have inj := inj_eq_lem_24 hI l
  have e : z ∘ (Subtype.val : Set.range I → ι) = (z ∘ I) ∘ (Equiv.ofInjective I inj).symm :=
    funext fun x => congrArg z (Equiv.apply_ofInjective_symm inj x).symm
  have := h (Set.range I) (by rw [e]; exact matrix_linear_eq_of_inj_lem_56 hI (Equiv.injective _))
  exact tensor_liouville_eq_lem_104 (matrix_linear_eq_of_inj_lem_56 this (Equiv.ofInjective I inj).injective) fun _ => rfl

theorem artin_galois_exists_of_submodule_lem [Fintype ι] (z : ι → F) (a : ℕ) {P : ℕ} (hP : 1 ≤ P) :
    ∃ X, P ≤ X ∧ X ≤ absDef_436 (a * 2 ^ Fintype.card ι) P ∧ Stab X (absDef_436 a X) z := by
  classical
  by_contra hn
  obtain ⟨A, mem⟩ : ∃ A : ℕ → Finset (Set ι), ∀ n s, s ∈ A n ↔ Indep (z ∘ (Subtype.val : s → ι)) (absDef_436 (a * n) P) :=
    ⟨fun n => Finset.univ.filter fun s => Indep (z ∘ (Subtype.val : s → ι)) (absDef_436 (a * n) P), fun n s => by
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]⟩
  have key : ∀ n ≤ 2 ^ Fintype.card ι + 1, (A n).card + n ≤ 2 ^ Fintype.card ι := fun n => by
    induction n with
    | zero => exact fun _ => (Finset.card_le_univ _).trans_eq Fintype.card_set
    | succ n ih =>
      intro h
      have e : absDef_436 (a * (n + 1)) P = absDef_436 a (absDef_436 (a * n) P) := by rw [CoreArithmeticNs1418.abs_le_lem_1250, mul_add, mul_one, add_comm]
      have : (A (n + 1)).card < (A n).card := by
        refine Finset.card_lt_card ⟨fun s hs => (mem _ _).2 (inj_eq_lem_34 ((mem _ _).1 hs) ((CoreArithmeticNs1418.core_arithmetic_le_lem_5336 _ _).trans e.ge)),
          fun sub => hn ⟨_, CoreArithmeticNs1418.core_arithmetic_le_lem_5336 (a * n) P, CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (Nat.mul_le_mul_left a (by omega)) P, ?_⟩⟩
        rw [← e]
        exact matrix_linear_eq_lem_11074 (hP.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_5336 _ _)) fun s hs => (mem _ _).1 (sub ((mem _ _).2 hs))
      have := ih (by omega)
      omega
  have := key _ le_rfl
  omega

theorem matrix_linear_le_lem_32 [Fintype ι] (z : ι → F) (a : ℕ) {P : ℕ} (hP : ContainsSpecialLinear P) (l : Fintype.card ι ≤ P) :
    ∃ X, P ≤ X ∧ X ≤ absDef_436 ((44 + a) * 2 ^ Fintype.card ι) P ∧ AbelianHeightsNs16 X (absDef_436 (4 + a) X) z := by
  obtain ⟨X, h1, h2, h3⟩ := artin_galois_exists_of_submodule_lem z (44 + a) (le_trans (by norm_num) hP)
  exact ⟨X, h1, h2, hP.mono h1, l.trans h1, CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (Nat.le_add_right 4 a) X, by
    rwa [CoreArithmeticNs1418.abs_le_lem_1250, ← add_assoc]⟩

def polynomial_rings_exists_lem_684 (I : σ → ι) (j : ι) : Option σ → ι := fun o => o.elim j I
structure CoreArithmeticNs812 (X Z : ℕ) (z : ι → F) (I : σ → ι) (P : ι → MvPolynomial (Option σ) ℤ) : Prop where
  ind : Indep (z ∘ I) Z
  sz : ∀ j, CoreArithmeticNs3798 X (P j)
  root : ∀ j, aeval (z ∘ polynomial_rings_exists_lem_684 I j) (P j) = 0
  sep : ∀ j, aeval (z ∘ polynomial_rings_exists_lem_684 I j) (pderiv none (P j)) ≠ 0
  free : ∀ s, P (I s) = MvPolynomial.X none - MvPolynomial.X (some s)

abbrev U (f : MvPolynomial (Option σ) ℤ) : Polynomial (MvPolynomial σ ℤ) := optionEquivLeft ℤ σ f
theorem mvpoly_poly_deriv_lt_lem_26 (x : Option σ → F) (f : MvPolynomial (Option σ) ℤ) : aeval x f = (U f).eval₂ (mvpolyPolyDef_146 (x ∘ some)) (x none) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [U, optionEquivLeft_C, Polynomial.eval₂_C, artin_galois_iff_of_mvpoly_poly_lem_54, aeval_C, aeval_C]
  | add p q hp hq => rw [U, map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [U, map_mul, map_mul, Polynomial.eval₂_mul, hp]
    cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
theorem mvpoly_poly_deriv_lt_lem_10 (f : MvPolynomial (Option σ) ℤ) : U (pderiv none f) = Polynomial.derivative (U f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [U, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [U, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Polynomial.derivative_mul] at hp ⊢
    rw [hp]
    cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some, mul_comm, add_comm]
theorem mvpoly_poly_coeff_le_lem_142 {f : MvPolynomial (Option σ) ℤ} {D : ℕ} {B : ℝ} (h : MatrixLinearNs1270 f D B) (k : ℕ) : MatrixLinearNs1270 ((U f).coeff k) D B :=
  fun t ρ h1 h2 => by
    rw [← artin_galois_iff_of_mvpoly_poly_lem_54, ← Polynomial.coeff_map]
    refine coeff_norm_le_of_poly_lem_2 _ (fun V hV => ?_) k
    rw [Polynomial.eval_map]
    exact (congrArg norm (mvpoly_poly_deriv_lt_lem_26 (fun o => o.elim V t) f)).symm.trans_le (h _ ρ h1 (Option.rec (hV.trans_le h1) h2))
theorem deriv_deg_exists_of_mvpoly_poly_lem [Fintype σ] {f : MvPolynomial (Option σ) ℤ} {D : ℕ} {B : ℝ} (h : MatrixLinearNs1270 f D B) : (U f).natDegree ≤ D :=
  ((natDegree_optionEquivLeft _ _).trans_le (degreeOf_le_totalDegree f none)).trans (ArtinGaloisNs678.submoduleAbsDef_2 _ f D B h).1

theorem coeff_tot_deg_le_of_abs_lem [Fintype σ] [CharZero F] {x : Option σ → F} {X : ℕ} (h : Indep (x ∘ some) X) (hn : ¬ Indep x X) :
    ∃ P, CoreArithmeticNs3798 (X + X * X) P ∧ aeval x P = 0 ∧ aeval x (pderiv none P) ≠ 0 := by
  classical
  simp only [Indep, not_forall] at hn
  obtain ⟨f, s, h0, linear_recurrence_eq_lem_96⟩ := hn
  have e : ∀ k, U ((pderiv none)^[k] f) = Polynomial.derivative^[k] (U f) ∧ MatrixLinearNs1270 ((pderiv none)^[k] f) X (2 ^ (X + k * X)) :=
    fun k => by
      induction k with
      | zero => exact ⟨rfl, by simpa using s⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mvpoly_poly_deriv_lt_lem_10, ih.1]
        exact ⟨rfl, ((ArtinGaloisNs678.core_arithmetic_ne_zero_lem_70 _ _ _ _ none).1 ih.2).mono le_rfl (le_of_eq (by ring))⟩
  have top : aeval x ((pderiv none)^[(U f).natDegree] f) ≠ 0 := by
    rw [mvpoly_poly_deriv_lt_lem_26, (e _).1, Polynomial.eq_C_of_natDegree_le_zero ((Polynomial.natDegree_iterate_derivative _ _).trans_eq
      (Nat.sub_self _)), Polynomial.eval₂_C, Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      nsmul_eq_mul, map_mul, map_natCast]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) fun a =>
      Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (optionEquivLeft ℤ σ).injective).2 linear_recurrence_eq_lem_96) (h _ (mvpoly_poly_coeff_le_lem_142 s _) a)
  have ex : ∃ k, aeval x ((pderiv none)^[k] f) ≠ 0 := ⟨_, top⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find ex) fun a => Nat.find_spec ex (by rw [a]; exact h0)
  have l := (Nat.find_min' ex top).trans (deriv_deg_exists_of_mvpoly_poly_lem s)
  refine ⟨_, (e k).2.mono (Nat.le_add_right _ _) (pow_le_pow_right₀ one_le_two (Nat.add_le_add_left
    (Nat.mul_le_mul_right X (by omega)) X)), not_not.1 (Nat.find_min ex (by omega)), ?_⟩
  have := Nat.find_spec ex
  rwa [hk, Function.iterate_succ_apply'] at this

variable [CharZero F] [Fintype ι] {z : ι → F} {X Z : ℕ}

omit [Fintype ι] in
theorem matrix_linear_exists_lem_412 [Fintype σ] (h : Stab X Z z) (l : 1 ≤ X) {I : σ → ι} (hI : Indep (z ∘ I) X)
    (hm : ∀ j, ¬ Indep (z ∘ polynomial_rings_exists_lem_684 I j) X) : ∃ P, CoreArithmeticNs812 (X + X * X) Z z I P := by
  have : ∀ j, ∃ P, (CoreArithmeticNs3798 (X + X * X) P ∧ aeval (z ∘ polynomial_rings_exists_lem_684 I j) P = 0 ∧ aeval (z ∘ polynomial_rings_exists_lem_684 I j) (pderiv none P) ≠ 0) ∧
      ∀ s, I s = j → P = MvPolynomial.X none - MvPolynomial.X (some s) := fun j => by
    classical
    by_cases a : ∃ s, I s = j
    · obtain ⟨s, rfl⟩ := a
      exact ⟨_, ⟨(val_iff_lem_398 none (some s)).mono (by omega), by simp [polynomial_rings_exists_lem_684], by simp⟩, fun s' e => by rw [inj_eq_lem_24 hI l e]⟩
    · exact (coeff_tot_deg_le_of_abs_lem (x := z ∘ polynomial_rings_exists_lem_684 I j) hI (hm j)).imp fun P b => ⟨b, fun s e => absurd ⟨s, e⟩ a⟩
  choose P a b using this
  exact ⟨P, h σ I hI, fun j => (a j).1, fun j => (a j).2.1, fun j => (a j).2.2, fun s => b _ s rfl⟩

omit [CharZero F] in
theorem ext (l : 1 ≤ X) {I : σ → ι} (hI : Indep (z ∘ I) X) : ∃ (n : ℕ) (J : Fin n → ι),
    Indep (z ∘ Sum.elim J I) X ∧ ∀ j, ¬ Indep (z ∘ polynomial_rings_exists_lem_684 (Sum.elim J I) j) X := by
  have IsMvpolyPolyCardExistsPred10 : BddAbove {n | ∃ J : Fin n → ι, Indep (z ∘ Sum.elim J I) X} := ⟨Fintype.card ι, fun n ⟨J, h⟩ => by
    simpa using Fintype.card_le_of_injective _ ((inj_eq_lem_24 h l).comp Sum.inl_injective)⟩
  have ne : 0 ∈ {n | ∃ J : Fin n → ι, Indep (z ∘ Sum.elim J I) X} := ⟨Fin.elim0, by
    convert matrix_linear_eq_of_inj_lem_56 hI (Equiv.emptySum (Fin 0) σ).injective using 1
    exact funext (Sum.rec (fun i => i.elim0) fun _ => rfl)⟩
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := Nat.sSup_mem ⟨0, ne⟩ IsMvpolyPolyCardExistsPred10
  refine ⟨_, J, matrix_eq_zero_lem_168, fun j h => Nat.not_succ_le_self _ (le_csSup IsMvpolyPolyCardExistsPred10 ⟨Fin.cons j J, ?_⟩)⟩
  convert matrix_linear_eq_of_inj_lem_56 h (e := Sum.elim (Fin.cases none (some ∘ .inl)) (some ∘ .inr))
    (Function.LeftInverse.injective (g := fun o => o.elim (.inl 0) (Sum.map Fin.succ id))
      (Sum.rec (Fin.cases rfl fun _ => rfl) fun _ => rfl)) using 1
  exact funext (Sum.rec (Fin.cases rfl fun _ => rfl) fun _ => rfl)

theorem artin_galois_iff_of_mvpoly_poly_lem_72 [Fintype γ] (h : Stab X Z z) (l : 1 ≤ X) (l' : X ≤ Z) (c : γ → ι) : ∃ (ρ n : ℕ) (J : Fin ρ → ι)
    (I : Fin n → γ) (P : _) (Q : _), CoreArithmeticNs812 (X + X * X) Z z (Sum.elim J (c ∘ I)) P ∧ CoreArithmeticNs812 (X + X * X) Z (z ∘ c) I Q := by
  obtain ⟨n, I, a, b⟩ := ext (z := z ∘ c) (I := Empty.elim) l fun f _ e => by
    rw [eq_C_of_isEmpty f] at e ⊢
    simpa using e
  obtain ⟨Q, hQ⟩ := matrix_linear_exists_lem_412 (h.comp c) l (I := I) (tensor_liouville_eq_lem_104 (matrix_linear_eq_of_inj_lem_56 a Sum.inl_injective) fun _ => rfl) fun j e => b j
    (tensor_liouville_eq_lem_104 (matrix_linear_eq_of_inj_lem_56 e (Option.map_injective (Equiv.sumEmpty (Fin n) Empty).injective))
      (Option.rec rfl (Sum.rec (fun _ => rfl) fun i => i.elim)))
  obtain ⟨ρ, J, a, b⟩ := ext (z := z) (I := c ∘ I) l (tensor_liouville_eq_lem_104 (inj_eq_lem_34 hQ.ind l') fun _ => rfl)
  obtain ⟨P, hP⟩ := matrix_linear_exists_lem_412 h l a b
  exact ⟨ρ, n, J, I, P, Q, hP, hQ⟩

omit [CharZero F] in
theorem deriv_sum_eq_of_mvpoly_poly_lem_40 [Fintype σ] (v : ι → F) (I : σ → ι) (j : ι) (f : MvPolynomial (Option σ) ℤ) :
    val_iff_lem_160 z v (rename (polynomial_rings_exists_lem_684 I j) f) = v j * aeval (z ∘ polynomial_rings_exists_lem_684 I j) (pderiv none f) +
      ∑ s, v (I s) * aeval (z ∘ polynomial_rings_exists_lem_684 I j) (pderiv (some s) f) := by
  rw [mvpoly_poly_eq_lem_1300, val_iff_lem_160, Fintype.sum_option]; rfl

omit [CharZero F] in
theorem CoreArithmeticNs812.matrix_linear_eq_of_mvpoly_poly_lem_8 [Fintype σ] {I : σ → ι} {P} (h : CoreArithmeticNs812 X Z z I P) {v : ι → F} (core_arithmetic_eq_lem_15176 : v ∈ submoduleDef_32 X z) (h0 : v ∘ I = 0) : v = 0 :=
  funext fun j => by
    have := core_arithmetic_eq_lem_15176 _ (artin_galois_prop_of_mvpoly_poly_lem_46 (h.sz j) (polynomial_rings_exists_lem_684 I j)) (by rw [aeval_rename, h.root])
    rw [deriv_sum_eq_of_mvpoly_poly_lem_40, Finset.sum_eq_zero fun s _ => mul_eq_zero_of_left (show v (I s) = 0 from congrFun h0 s) _, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right (h.sep j)

end ArtinGaloisNs298.MatrixLinearNs206
