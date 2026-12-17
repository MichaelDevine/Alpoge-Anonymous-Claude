import Proofs.Finset.ExpFinsetCardEq2
import Proofs.General.AuxLemmas242

set_option autoImplicit false
noncomputable section
namespace AuxNs893.AuxNs643
open aux_sym_9078.aux_sym_3096 MvPolynomial
open aux_sym_3620 (aux_sym_6058 aux_sym_8248 Le)
variable {ι σ τ γ ν F A : Type} [Field F] [CommRing A]

abbrev aux_sym_10453 (Y : ℕ) (f : MvPolynomial ι ℤ) : Prop := aux_sym_4958 f Y (2 ^ Y)
def aux_sym_3308 [Fintype ι] (z v : ι → A) (f : MvPolynomial ι ℤ) : A := ∑ l, v l * aeval z (pderiv l f)
def submoduleFinsetAevalDef [Fintype ι] (Y : ℕ) (z : ι → F) : Submodule F (ι → F) where
  carrier := {v | ∀ f, aux_sym_10453 Y f → aeval z f = 0 → aux_sym_3308 z v f = 0}
  add_mem' a b f h e := by
    have := congrArg₂ (· + ·) (a f h e) (b f h e)
    simpa only [aux_sym_3308, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_zero] using this
  zero_mem' f _ _ := by simp [aux_sym_3308]
  smul_mem' c v a f h e := by
    have := congrArg (c * ·) (a f h e)
    simpa only [aux_sym_3308, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, mul_zero] using this
def aux_sym_10817 [Fintype γ] [Fintype ν] (Y : ℕ) (κ : γ → F) (x : ν → F) : Submodule F (ν → F) := (submoduleFinsetAevalDef Y (Sum.elim κ x)).comap
  (⟨⟨Sum.elim 0, fun _ _ => funext (Sum.rec (fun _ => (add_zero _).symm) fun _ => rfl)⟩,
    fun c _ => funext (Sum.rec (fun _ => (mul_zero c).symm) fun _ => rfl)⟩ : (ν → F) →ₗ[F] γ ⊕ ν → F)
theorem aux_iff_lem_1940 [Fintype γ] [Fintype ν] {Y : ℕ} {κ : γ → F} {x v : ν → F} :
    v ∈ aux_sym_10817 Y κ x ↔ Sum.elim (0 : γ → F) v ∈ submoduleFinsetAevalDef Y (Sum.elim κ x) := Iff.rfl
def Stab (X Z : ℕ) (z : ι → F) : Prop := ∀ (σ : Type) (I : σ → ι), Indep (z ∘ I) X → Indep (z ∘ I) Z
structure AuxStruct23 [Fintype ι] (X Y : ℕ) (z : ι → F) : Prop where
  aux_sym_7269 : aux_sym_6058 X
  card : Fintype.card ι ≤ X
  le : aux_sym_8248 4 X ≤ Y
  aux_sym_472 : Stab X (aux_sym_8248 40 Y) z

theorem aux_sym_10453.mono {Y Y' : ℕ} {f : MvPolynomial ι ℤ} (h : aux_sym_10453 Y f) (l : Y ≤ Y') : aux_sym_10453 Y' f :=
  aux_sym_4958.mono h l (pow_le_pow_right₀ one_le_two l)
theorem of_mvpoly_lem_49 {D : ℕ} {B : ℝ} {f : MvPolynomial σ ℤ} (h : aux_sym_4958 f D B) (e : σ → τ) : aux_sym_4958 (rename e f) D B :=
  fun t ρ h1 h2 => by rw [aeval_rename]; exact h _ ρ h1 fun i => h2 _
theorem aux_lem_27073 (i j : ι) : aux_sym_10453 1 (X i - X j) := ((aux_sym_4958.X i).aux_sym_60 (aux_sym_4958.X j)).mono le_rfl (by norm_num)

section
variable [Fintype ι] {z v : ι → A} {Y Y' : ℕ}
theorem aux_lem_13682 (a : ℤ) : aux_sym_3308 z v (C a) = 0 := by simp only [aux_sym_3308, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
theorem aux_lem_24532 (i : ι) : aux_sym_3308 z v (X i) = v i := by
  classical
  rw [aux_sym_3308, Finset.sum_eq_single i (fun l _ h => by rw [pderiv_X_of_ne h.symm]; simp) (by simp), pderiv_X_self]; simp
theorem aux_lem_16951 (f g : MvPolynomial ι ℤ) : aux_sym_3308 z v (f + g) = aux_sym_3308 z v f + aux_sym_3308 z v g := by
  simp only [aux_sym_3308, map_add, mul_add, Finset.sum_add_distrib]
theorem aux_lem_14961 (f g : MvPolynomial ι ℤ) : aux_sym_3308 z v (f - g) = aux_sym_3308 z v f - aux_sym_3308 z v g := by
  simp only [aux_sym_3308, map_sub, mul_sub, Finset.sum_sub_distrib]
theorem aux_lem_28156 (f g : MvPolynomial ι ℤ) : aux_sym_3308 z v (f * g) = aeval z f * aux_sym_3308 z v g + aeval z g * aux_sym_3308 z v f := by
  simp only [aux_sym_3308, Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    mul_left_comm]
theorem sum_eq_of_finset_lem_44 {α : Type} (s : Finset α) (f : α → MvPolynomial ι ℤ) : aux_sym_3308 z v (∑ a ∈ s, f a) = ∑ a ∈ s, aux_sym_3308 z v (f a) := by
  simp only [aux_sym_3308, map_sum, Finset.mul_sum]; exact Finset.sum_comm
theorem aeval_eq_of_mvpoly_lem_133 [Fintype τ] (G : τ → MvPolynomial ι ℤ) (f : MvPolynomial τ ℤ) :
    aux_sym_3308 z v (aeval G f) = aux_sym_3308 (fun j => aeval z (G j)) (fun j => aux_sym_3308 z v (G j)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aux_lem_13682]; exact aux_lem_13682 a
  | add p q hp hq => rw [map_add, aux_lem_16951, aux_lem_16951, hp, hq]
  | mul_X p i hp => rw [map_mul, aux_lem_28156, aux_lem_28156, hp, aeval_X, aeval_X, aux_lem_24532, comp_aeval_apply]
theorem eq_of_mvpoly_lem_145 [Fintype τ] (e : τ → ι) (f : MvPolynomial τ ℤ) : aux_sym_3308 z v (rename e f) = aux_sym_3308 (z ∘ e) (v ∘ e) f := by
  rw [rename_eq_aeval, aeval_eq_of_mvpoly_lem_133]
  simp only [Function.comp_def, aeval_X, aux_lem_24532]
theorem aeval_eq_of_mvpoly_ring_hom_lem_30 {B : Type} [CommRing B] (φ : A →+* B) (f : MvPolynomial ι ℤ) : φ (aeval z f) = aeval (φ ∘ z) f ∧
    φ (aux_sym_3308 z v f) = aux_sym_3308 (φ ∘ z) (φ ∘ v) f := by
  have : ∀ f : MvPolynomial ι ℤ, φ (aeval z f) = aeval (φ ∘ z) f := comp_aeval_apply z φ.toIntAlgHom
  exact ⟨this f, by simp only [aux_sym_3308, map_sum, map_mul, this, Function.comp_apply]⟩
theorem aeval_eq_of_mvpoly_lem_152 (𝒟 : ι → MvPolynomial ι ℤ) (f : MvPolynomial ι ℤ) : aeval z (aux_sym_3308 X 𝒟 f) = aux_sym_3308 z (fun l => aeval z (𝒟 l)) f :=
  (aeval_eq_of_mvpoly_ring_hom_lem_30 (aeval z : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom f).2.trans (congrArg (aux_sym_3308 · _ f) (funext (aeval_X z)))
theorem mvpoly_sum_eq_lem_14 (𝒟 : ι → MvPolynomial ι ℤ) (f : MvPolynomial ι ℤ) : aux_sym_3308 X 𝒟 f = ∑ l, 𝒟 l * pderiv l f :=
  Finset.sum_congr rfl fun l _ => congrArg _ (by
    convert aeval_X_left_apply (pderiv l f) <;> exact Subsingleton.elim _ _)
variable {z v : ι → F}
theorem aux_le_lem_8982 (l : Y ≤ Y') : submoduleFinsetAevalDef Y' z ≤ submoduleFinsetAevalDef Y z := fun _ h f s => h f (s.mono l)
theorem aux_mem_lem_1408 [Fintype τ] (h : v ∈ submoduleFinsetAevalDef Y z) (e : τ → ι) : v ∘ e ∈ submoduleFinsetAevalDef Y (z ∘ e) := fun f s h0 => by
  rw [← eq_of_mvpoly_lem_145]; exact h _ (of_mvpoly_lem_49 s e) (by rwa [aeval_rename])
end
theorem aux_mem_lem_242 {γ' ν' : Type} [Fintype γ] [Fintype ν] [Fintype γ'] [Fintype ν'] {Y Y' : ℕ} {κ : γ → F} {κ' : γ' → F}
    {x v : ν' → F} (h : v ∈ aux_sym_10817 Y' κ' x) (l : Y ≤ Y') (hκ : Set.range κ ⊆ Set.range κ') (e : ν → ν') :
    v ∘ e ∈ aux_sym_10817 Y κ (x ∘ e) := by
  choose b hb using fun i => hκ ⟨i, rfl⟩
  have := aux_mem_lem_1408 (aux_le_lem_8982 l (aux_iff_lem_1940.1 h)) (Sum.map b e)
  rw [Sum.elim_comp_map, Sum.elim_comp_map, show κ' ∘ b = κ from funext hb] at this
  exact this

theorem aux_lem_1501 {t : σ → F} {X Z : ℕ} (h : Indep t Z) (l : X ≤ Z) : Indep t X := fun f s => h f (aux_sym_10453.mono s l)
theorem aux_lem_30603 {t : σ → F} {X : ℕ} (h : Indep t X) {e : τ → σ} (he : Function.Injective e) : Indep (t ∘ e) X :=
  fun f s h0 => rename_injective e he ((h _ (of_mvpoly_lem_49 s e) (by rwa [aeval_rename])).trans (map_zero _).symm)
theorem aux_sym_1225 {t t' : σ → F} {X : ℕ} (h : Indep t X) (e : ∀ i, t' i = t i) : Indep t' X := funext e ▸ h
theorem aux_injective_lem_20 {z : ι → F} {I : σ → ι} {X : ℕ} (h : Indep (z ∘ I) X) (l : 1 ≤ X) : Function.Injective I :=
  fun i j e => X_injective (sub_eq_zero.1 (h _ ((aux_lem_27073 i j).mono l) (by simp [e])))
theorem Stab.comp {z : ι → F} {X Z : ℕ} (h : Stab X Z z) (e : τ → ι) : Stab X Z (z ∘ e) := fun σ I => h σ (e ∘ I)
theorem AuxStruct23.comp [Fintype ι] [Fintype τ] {z : ι → F} {X Y : ℕ} (h : AuxStruct23 X Y z) (e : τ → ι) (l : Fintype.card τ ≤ X) :
    AuxStruct23 X Y (z ∘ e) := ⟨h.aux_sym_7269, l, h.le, h.aux_sym_472.comp e⟩
theorem AuxStruct23.mono [Fintype ι] {z : ι → F} {X Y Y' : ℕ} (h : AuxStruct23 X Y z) (l : aux_sym_8248 4 X ≤ Y') (l' : Y' ≤ Y) : AuxStruct23 X Y' z :=
  ⟨h.aux_sym_7269, h.card, l, fun σ I a => aux_lem_1501 (h.aux_sym_472 σ I a) (aux_sym_3620.aux_lem_19385 40 l')⟩

theorem aux_lem_26195 {z : ι → F} {X Z : ℕ} (l : 1 ≤ X)
    (h : ∀ s : Set ι, Indep (z ∘ (Subtype.val : s → ι)) X → Indep (z ∘ (Subtype.val : s → ι)) Z) : Stab X Z z := by
  intro σ I hI
  have inj := aux_injective_lem_20 hI l
  have e : z ∘ (Subtype.val : Set.range I → ι) = (z ∘ I) ∘ (Equiv.ofInjective I inj).symm :=
    funext fun x => congrArg z (Equiv.apply_ofInjective_symm inj x).symm
  have := h (Set.range I) (by rw [e]; exact aux_lem_30603 hI (Equiv.injective _))
  exact aux_sym_1225 (aux_lem_30603 this (Equiv.ofInjective I inj).injective) fun _ => rfl

theorem aux_sym_472 [Fintype ι] (z : ι → F) (a : ℕ) {P : ℕ} (hP : 1 ≤ P) :
    ∃ X, P ≤ X ∧ X ≤ aux_sym_8248 (a * 2 ^ Fintype.card ι) P ∧ Stab X (aux_sym_8248 a X) z := by
  classical
  by_contra hn
  obtain ⟨A, mem⟩ : ∃ A : ℕ → Finset (Set ι), ∀ n s, s ∈ A n ↔ Indep (z ∘ (Subtype.val : s → ι)) (aux_sym_8248 (a * n) P) :=
    ⟨fun n => Finset.univ.filter fun s => Indep (z ∘ (Subtype.val : s → ι)) (aux_sym_8248 (a * n) P), fun n s => by
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]⟩
  have key : ∀ n ≤ 2 ^ Fintype.card ι + 1, (A n).card + n ≤ 2 ^ Fintype.card ι := fun n => by
    induction n with
    | zero => exact fun _ => (Finset.card_le_univ _).trans_eq Fintype.card_set
    | succ n ih =>
      intro h
      have e : aux_sym_8248 (a * (n + 1)) P = aux_sym_8248 a (aux_sym_8248 (a * n) P) := by rw [aux_sym_3620.aux_eq_lem_8616, mul_add, mul_one, add_comm]
      have : (A (n + 1)).card < (A n).card := by
        refine Finset.card_lt_card ⟨fun s hs => (mem _ _).2 (aux_lem_1501 ((mem _ _).1 hs) ((aux_sym_3620.aux_le_lem_8309 _ _).trans e.ge)),
          fun sub => hn ⟨_, aux_sym_3620.aux_le_lem_8309 (a * n) P, aux_sym_3620.aux_le_lem_2757 (Nat.mul_le_mul_left a (by omega)) P, ?_⟩⟩
        rw [← e]
        exact aux_lem_26195 (hP.trans (aux_sym_3620.aux_le_lem_8309 _ _)) fun s hs => (mem _ _).1 (sub ((mem _ _).2 hs))
      have := ih (by omega)
      omega
  have := key _ le_rfl
  omega

theorem aux_sym_212 [Fintype ι] (z : ι → F) (a : ℕ) {P : ℕ} (hP : aux_sym_6058 P) (l : Fintype.card ι ≤ P) :
    ∃ X, P ≤ X ∧ X ≤ aux_sym_8248 ((44 + a) * 2 ^ Fintype.card ι) P ∧ AuxStruct23 X (aux_sym_8248 (4 + a) X) z := by
  obtain ⟨X, h1, h2, h3⟩ := aux_sym_472 z (44 + a) (le_trans (by norm_num) hP)
  exact ⟨X, h1, h2, hP.mono h1, l.trans h1, aux_sym_3620.aux_le_lem_2757 (Nat.le_add_right 4 a) X, by
    rwa [aux_sym_3620.aux_eq_lem_8616, ← add_assoc]⟩

def aux_sym_8995 (I : σ → ι) (j : ι) : Option σ → ι := fun o => o.elim j I
structure AuxStruct76 (X Z : ℕ) (z : ι → F) (I : σ → ι) (P : ι → MvPolynomial (Option σ) ℤ) : Prop where
  ind : Indep (z ∘ I) Z
  sz : ∀ j, aux_sym_10453 X (P j)
  root : ∀ j, aeval (z ∘ aux_sym_8995 I j) (P j) = 0
  sep : ∀ j, aeval (z ∘ aux_sym_8995 I j) (pderiv none (P j)) ≠ 0
  free : ∀ s, P (I s) = MvPolynomial.X none - MvPolynomial.X (some s)

abbrev U (f : MvPolynomial (Option σ) ℤ) : Polynomial (MvPolynomial σ ℤ) := optionEquivLeft ℤ σ f
theorem aeval_eval_eq_of_mvpoly_lem_57 (x : Option σ → F) (f : MvPolynomial (Option σ) ℤ) : aeval x f = (U f).eval₂ (aux_sym_1037 (x ∘ some)) (x none) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [U, optionEquivLeft_C, Polynomial.eval₂_C, aeval_eq_of_mvpoly_lem_140, aeval_C, aeval_C]
  | add p q hp hq => rw [U, map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [U, map_mul, map_mul, Polynomial.eval₂_mul, hp]
    cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
theorem mvpoly_poly_eq_of_option_lem_3 (f : MvPolynomial (Option σ) ℤ) : U (pderiv none f) = Polynomial.derivative (U f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [U, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [U, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Polynomial.derivative_mul] at hp ⊢
    rw [hp]
    cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some, mul_comm, add_comm]
theorem coeff_of_mvpoly_option_lem_4 {f : MvPolynomial (Option σ) ℤ} {D : ℕ} {B : ℝ} (h : aux_sym_4958 f D B) (k : ℕ) : aux_sym_4958 ((U f).coeff k) D B :=
  fun t ρ h1 h2 => by
    rw [← aeval_eq_of_mvpoly_lem_140, ← Polynomial.coeff_map]
    refine norm_coeff_le_of_poly_lem_4 _ (fun V hV => ?_) k
    rw [Polynomial.eval_map]
    exact (congrArg norm (aeval_eval_eq_of_mvpoly_lem_57 (fun o => o.elim V t) f)).symm.trans_le (h _ ρ h1 (Option.rec (hV.trans_le h1) h2))
theorem aux_sym_6619 [Fintype σ] {f : MvPolynomial (Option σ) ℤ} {D : ℕ} {B : ℝ} (h : aux_sym_4958 f D B) : (U f).natDegree ≤ D :=
  ((natDegree_optionEquivLeft _ _).trans_le (degreeOf_le_totalDegree f none)).trans (aux_sym_2249.aux_decl_233 _ f D B h).1

theorem aux_decl_124 [Fintype σ] [CharZero F] {x : Option σ → F} {X : ℕ} (h : Indep (x ∘ some) X) (hn : ¬ Indep x X) :
    ∃ P, aux_sym_10453 (X + X * X) P ∧ aeval x P = 0 ∧ aeval x (pderiv none P) ≠ 0 := by
  classical
  simp only [Indep, not_forall] at hn
  obtain ⟨f, s, h0, aux_sym_1305⟩ := hn
  have e : ∀ k, U ((pderiv none)^[k] f) = Polynomial.derivative^[k] (U f) ∧ aux_sym_4958 ((pderiv none)^[k] f) X (2 ^ (X + k * X)) :=
    fun k => by
      induction k with
      | zero => exact ⟨rfl, by simpa using s⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mvpoly_poly_eq_of_option_lem_3, ih.1]
        exact ⟨rfl, ((aux_sym_2249.aux_sym_838 _ _ _ _ none).1 ih.2).mono le_rfl (le_of_eq (by ring))⟩
  have top : aeval x ((pderiv none)^[(U f).natDegree] f) ≠ 0 := by
    rw [aeval_eval_eq_of_mvpoly_lem_57, (e _).1, Polynomial.eq_C_of_natDegree_le_zero ((Polynomial.natDegree_iterate_derivative _ _).trans_eq
      (Nat.sub_self _)), Polynomial.eval₂_C, Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      nsmul_eq_mul, map_mul, map_natCast]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) fun a =>
      Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (optionEquivLeft ℤ σ).injective).2 aux_sym_1305) (h _ (coeff_of_mvpoly_option_lem_4 s _) a)
  have ex : ∃ k, aeval x ((pderiv none)^[k] f) ≠ 0 := ⟨_, top⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find ex) fun a => Nat.find_spec ex (by rw [a]; exact h0)
  have l := (Nat.find_min' ex top).trans (aux_sym_6619 s)
  refine ⟨_, (e k).2.mono (Nat.le_add_right _ _) (pow_le_pow_right₀ one_le_two (Nat.add_le_add_left
    (Nat.mul_le_mul_right X (by omega)) X)), not_not.1 (Nat.find_min ex (by omega)), ?_⟩
  have := Nat.find_spec ex
  rwa [hk, Function.iterate_succ_apply'] at this

variable [CharZero F] [Fintype ι] {z : ι → F} {X Z : ℕ}

omit [Fintype ι] in
theorem aux_exists_lem_159 [Fintype σ] (h : Stab X Z z) (l : 1 ≤ X) {I : σ → ι} (hI : Indep (z ∘ I) X)
    (hm : ∀ j, ¬ Indep (z ∘ aux_sym_8995 I j) X) : ∃ P, AuxStruct76 (X + X * X) Z z I P := by
  have : ∀ j, ∃ P, (aux_sym_10453 (X + X * X) P ∧ aeval (z ∘ aux_sym_8995 I j) P = 0 ∧ aeval (z ∘ aux_sym_8995 I j) (pderiv none P) ≠ 0) ∧
      ∀ s, I s = j → P = MvPolynomial.X none - MvPolynomial.X (some s) := fun j => by
    classical
    by_cases a : ∃ s, I s = j
    · obtain ⟨s, rfl⟩ := a
      exact ⟨_, ⟨(aux_lem_27073 none (some s)).mono (by omega), by simp [aux_sym_8995], by simp⟩, fun s' e => by rw [aux_injective_lem_20 hI l e]⟩
    · exact (aux_decl_124 (x := z ∘ aux_sym_8995 I j) hI (hm j)).imp fun P b => ⟨b, fun s e => absurd ⟨s, e⟩ a⟩
  choose P a b using this
  exact ⟨P, h σ I hI, fun j => (a j).1, fun j => (a j).2.1, fun j => (a j).2.2, fun s => b _ s rfl⟩

omit [CharZero F] in
theorem ext (l : 1 ≤ X) {I : σ → ι} (hI : Indep (z ∘ I) X) : ∃ (n : ℕ) (J : Fin n → ι),
    Indep (z ∘ Sum.elim J I) X ∧ ∀ j, ¬ Indep (z ∘ aux_sym_8995 (Sum.elim J I) j) X := by
  have aux_sym_2926 : BddAbove {n | ∃ J : Fin n → ι, Indep (z ∘ Sum.elim J I) X} := ⟨Fintype.card ι, fun n ⟨J, h⟩ => by
    simpa using Fintype.card_le_of_injective _ ((aux_injective_lem_20 h l).comp Sum.inl_injective)⟩
  have ne : 0 ∈ {n | ∃ J : Fin n → ι, Indep (z ∘ Sum.elim J I) X} := ⟨Fin.elim0, by
    convert aux_lem_30603 hI (Equiv.emptySum (Fin 0) σ).injective using 1
    exact funext (Sum.rec (fun i => i.elim0) fun _ => rfl)⟩
  obtain ⟨J, aux_sym_5952⟩ := Nat.sSup_mem ⟨0, ne⟩ aux_sym_2926
  refine ⟨_, J, aux_sym_5952, fun j h => Nat.not_succ_le_self _ (le_csSup aux_sym_2926 ⟨Fin.cons j J, ?_⟩)⟩
  convert aux_lem_30603 h (e := Sum.elim (Fin.cases none (some ∘ .inl)) (some ∘ .inr))
    (Function.LeftInverse.injective (g := fun o => o.elim (.inl 0) (Sum.map Fin.succ id))
      (Sum.rec (Fin.cases rfl fun _ => rfl) fun _ => rfl)) using 1
  exact funext (Sum.rec (Fin.cases rfl fun _ => rfl) fun _ => rfl)

theorem aux_sym_10633 [Fintype γ] (h : Stab X Z z) (l : 1 ≤ X) (l' : X ≤ Z) (c : γ → ι) : ∃ (ρ n : ℕ) (J : Fin ρ → ι)
    (I : Fin n → γ) (P : _) (Q : _), AuxStruct76 (X + X * X) Z z (Sum.elim J (c ∘ I)) P ∧ AuxStruct76 (X + X * X) Z (z ∘ c) I Q := by
  obtain ⟨n, I, a, b⟩ := ext (z := z ∘ c) (I := Empty.elim) l fun f _ e => by
    rw [eq_C_of_isEmpty f] at e ⊢
    simpa using e
  obtain ⟨Q, hQ⟩ := aux_exists_lem_159 (h.comp c) l (I := I) (aux_sym_1225 (aux_lem_30603 a Sum.inl_injective) fun _ => rfl) fun j e => b j
    (aux_sym_1225 (aux_lem_30603 e (Option.map_injective (Equiv.sumEmpty (Fin n) Empty).injective))
      (Option.rec rfl (Sum.rec (fun _ => rfl) fun i => i.elim)))
  obtain ⟨ρ, J, a, b⟩ := ext (z := z) (I := c ∘ I) l (aux_sym_1225 (aux_lem_1501 hQ.ind l') fun _ => rfl)
  obtain ⟨P, hP⟩ := aux_exists_lem_159 h l a b
  exact ⟨ρ, n, J, I, P, Q, hP, hQ⟩

omit [CharZero F] in
theorem mvpoly_aeval_eq_of_option_lem_3 [Fintype σ] (v : ι → F) (I : σ → ι) (j : ι) (f : MvPolynomial (Option σ) ℤ) :
    aux_sym_3308 z v (rename (aux_sym_8995 I j) f) = v j * aeval (z ∘ aux_sym_8995 I j) (pderiv none f) +
      ∑ s, v (I s) * aeval (z ∘ aux_sym_8995 I j) (pderiv (some s) f) := by
  rw [eq_of_mvpoly_lem_145, aux_sym_3308, Fintype.sum_option]; rfl

omit [CharZero F] in
theorem AuxStruct76.aux_lem_361 [Fintype σ] {I : σ → ι} {P} (h : AuxStruct76 X Z z I P) {v : ι → F} (aux_sym_6589 : v ∈ submoduleFinsetAevalDef X z) (h0 : v ∘ I = 0) : v = 0 :=
  funext fun j => by
    have := aux_sym_6589 _ (of_mvpoly_lem_49 (h.sz j) (aux_sym_8995 I j)) (by rw [aeval_rename, h.root])
    rw [mvpoly_aeval_eq_of_option_lem_3, Finset.sum_eq_zero fun s _ => mul_eq_zero_of_left (show v (I s) = 0 from congrFun h0 s) _, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right (h.sep j)

end AuxNs893.AuxNs643
