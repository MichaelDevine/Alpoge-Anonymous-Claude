import Proofs.ArtinGalois.MatrixLinearNs2212Mono

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace UniformPoints2.ArtinGaloisNs2566.Y
open MvPolynomial Set MatrixLinearNs2212
open ArtinGaloisNs3042 (polyIdealPrimeDef)
open PolynomialRingsNs (ArtinGaloisStruct462)
open Fintype (card)
open scoped Classical

section poly
variable {K L ν δ : Type} [Field K] [Field L] {M : Finset (ν →₀ ℕ)}

def mvpoly_poly_coeff_ne_zero_lem {A : Type} [CommRing A] (e : M → A) : MvPolynomial ν A := ∑ m : M, monomial m.1 (e m)

theorem supp_coeff_eq_of_mvpoly_poly_lem_6 {A : MvPolynomial ν K} (h : A.support ⊆ M) : mvpoly_poly_coeff_ne_zero_lem (fun m : M => A.coeff m.1) = A := by
  rw [mvpoly_poly_coeff_ne_zero_lem, Finset.sum_coe_sort M (fun m => monomial m (A.coeff m))]
  conv_rhs => rw [A.as_sum]
  exact (Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.1 hm, map_zero]).symm

theorem polynomial_rings_eq_lem_3984 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (e : M → A) : map f (mvpoly_poly_coeff_ne_zero_lem e) = mvpoly_poly_coeff_ne_zero_lem (f ∘ e) := by
  simp [mvpoly_poly_coeff_ne_zero_lem, map_monomial]

theorem deg_le_lem_16 [Algebra K L] (ξ : ν → L) (e : M → K) : aeval ξ (mvpoly_poly_coeff_ne_zero_lem e) = eval ξ (mvpoly_poly_coeff_ne_zero_lem (algebraMap K L ∘ e)) := by
  rw [← polynomial_rings_eq_lem_3984, eval_map, aeval_def]

theorem deg_le_lem_50 {A : Type} [CommRing A] (e : M → A) {i : ν} {D : ℕ} (h : ∀ m ∈ M, m i ≤ D) : (mvpoly_poly_coeff_ne_zero_lem e).degreeOf i ≤ D :=
  degreeOf_le_iff.2 fun m hm => by
    obtain ⟨q, -, hq⟩ := Finset.mem_biUnion.1 (support_sum hm)
    rw [Finset.mem_singleton.1 (support_monomial_subset hq)]
    exact h _ q.2

theorem mvpoly_poly_eq_lem_1576 [Algebra K L] (e : M → L) : map (aeval e : MvPolynomial M K →ₐ[K] L).toRingHom (mvpoly_poly_coeff_ne_zero_lem X) = mvpoly_poly_coeff_ne_zero_lem e :=
  (polynomial_rings_eq_lem_3984 _ _).trans (congrArg mvpoly_poly_coeff_ne_zero_lem (_root_.funext fun m => aeval_X e m))

theorem ideal_mem_lem_218 {E : Type} [Field E] [Algebra K E] [Algebra K L] (φ : E →ₐ[K] L) (ζ : ν → E) : polyIdealPrimeDef K (φ ∘ ζ) = polyIdealPrimeDef K ζ :=
  Ideal.ext fun P => by
    rw [polyIdealPrimeDef, polyIdealPrimeDef, RingHom.mem_ker, RingHom.mem_ker, show aeval (φ ∘ ζ) P = φ (aeval ζ P) from (comp_aeval_apply ζ φ P).symm,
      map_eq_zero]

theorem card_le_of_matrix_lem_2 [Fintype ν] {B : ℕ} (h : ∀ m ∈ M, m.degree ≤ B) : card M ≤ (B + 1) ^ card ν := by
  have := Fintype.card_le_of_injective (fun (m : M) (i : ν) =>
    (⟨m.1 i, Nat.lt_succ_of_le ((Finsupp.le_degree i m.1).trans (h _ m.2))⟩ : Fin (B + 1))) fun m m' e =>
      Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun e i))
  simpa using this

theorem box {Q : Type} [Fintype Q] {B : ℕ} (f : Q → MvPolynomial ν K) (h : ∀ q, (f q).totalDegree ≤ B) :
    ∃ (M : Finset (ν →₀ ℕ)) (e : Q → M → K), (∀ m ∈ M, m.degree ≤ B ∧ ∃ q, m ∈ (f q).support) ∧ ∀ q, mvpoly_poly_coeff_ne_zero_lem (e q) = f q :=
  ⟨Finset.univ.biUnion fun q => (f q).support, fun q m => (f q).coeff m.1, fun m hm => by
    obtain ⟨q, -, hq⟩ := Finset.mem_biUnion.1 hm
    exact ⟨(le_totalDegree hq).trans (h q), q, hq⟩,
    fun q => supp_coeff_eq_of_mvpoly_poly_lem_6 (Finset.subset_biUnion_of_mem (fun q => (f q).support) (Finset.mem_univ q))⟩

theorem mvpoly_poly_card_le_lem_2 (a : δ → MvPolynomial ν K) (b : MvPolynomial ν K) (P : MvPolynomial δ K) : ∃ (n : ℕ) (Q : MvPolynomial ν K),
    ∀ (L : Type) [Field L] [Algebra K L] (ξ : ν → L), aeval ξ b ≠ 0 →
      aeval ξ Q = aeval ξ b ^ n * aeval (fun o => aeval ξ (a o) / aeval ξ b) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, fun L _ _ ξ _ => by simp⟩
  | add P P' h h' =>
    obtain ⟨n, Q, h⟩ := h
    obtain ⟨n', Q', h'⟩ := h'
    refine ⟨n + n', Q * b ^ n' + Q' * b ^ n, fun L _ _ ξ h0 => ?_⟩
    simp only [map_add, map_mul, map_pow, h L ξ h0, h' L ξ h0]
    ring
  | mul_X P o h =>
    obtain ⟨n, Q, h⟩ := h
    refine ⟨n + 1, Q * a o, fun L _ _ ξ h0 => ?_⟩
    simp only [map_mul, h L ξ h0, aeval_X]
    rw [pow_succ]
    field_simp

theorem linear_recurrence_le_lem [Algebra K L] {X : Set (ν → K)} {ξ : ν → L} (hξ : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0)
    (a : δ → MvPolynomial ν K) {b : MvPolynomial ν K} (matrix_linear_eq_lem_4104 : aeval ξ b ≠ 0) (P : MvPolynomial δ K) :
    aeval (fun o => aeval ξ (a o) / aeval ξ b) P = 0 ↔
      ∀ x ∈ X, eval x b ≠ 0 → eval (fun o => eval x (a o) / eval x b) P = 0 := by
  obtain ⟨n, Q, h⟩ := mvpoly_poly_card_le_lem_2 a b P
  have h1 := hξ (b * Q)
  rw [map_mul, h L ξ matrix_linear_eq_lem_4104, mul_eq_zero_iff_left matrix_linear_eq_lem_4104, mul_eq_zero_iff_left (pow_ne_zero n matrix_linear_eq_lem_4104)] at h1
  refine h1.trans (forall₂_congr fun x _ => ?_)
  have h2 := h K x
  simp only [aeval_eq_eval] at h2
  rw [map_mul, mul_eq_zero, or_iff_not_imp_left]
  exact forall_congr' fun h0 => by rw [h2 h0, mul_eq_zero_iff_left (pow_ne_zero n h0)]

theorem mvpolyPolySumDef (p : Ideal (MvPolynomial ν K)) [p.IsPrime] : ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (ζ : ν → E),
    polyIdealPrimeDef K ζ = p ∧ (Countable K → Countable ν → Countable E) ∧ ∀ (F : Type) [Field F] [Algebra K F] (x : ν → F), polyIdealPrimeDef K x = p →
      ∃ φ : E →+* F, ∀ P : MvPolynomial ν K, φ (aeval ζ P) = aeval x P := by
  have e : ∀ P : MvPolynomial ν K, aeval (fun i => algebraMap (MvPolynomial ν K ⧸ p) (FractionRing (MvPolynomial ν K ⧸ p))
      (Ideal.Quotient.mk p (X i))) P = algebraMap (MvPolynomial ν K ⧸ p) _ (Ideal.Quotient.mk p P) := fun P =>
    DFunLike.congr_fun (algHom_ext (f := aeval _) (g := (IsScalarTower.toAlgHom K (MvPolynomial ν K ⧸ p)
      (FractionRing (MvPolynomial ν K ⧸ p))).comp (Ideal.Quotient.mkₐ K p)) fun i => aeval_X _ i) P
  refine ⟨FractionRing (MvPolynomial ν K ⧸ p), inferInstance, inferInstance,
    fun i => algebraMap (MvPolynomial ν K ⧸ p) _ (Ideal.Quotient.mk p (X i)), Ideal.ext fun P => ?_, fun _ _ => ?_,
    fun F _ _ x hx => ?_⟩
  rotate_left
  · have : Countable (MvPolynomial ν K) := Cardinal.mk_le_aleph0_iff.1
      (cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
    have : Countable (MvPolynomial ν K ⧸ p) := Ideal.Quotient.mk_surjective.countable
    exact Cardinal.mk_le_aleph0_iff.1
      ((IsLocalization.cardinalMk_le (nonZeroDivisors (MvPolynomial ν K ⧸ p))).trans Cardinal.mk_le_aleph0)
  · have h1 : ∀ a ∈ p, (aeval x : MvPolynomial ν K →ₐ[K] F).toRingHom a = 0 := fun a ha => hx.ge ha
    exact ⟨IsFractionRing.lift (RingHom.lift_injective_of_ker_le_ideal p h1 hx.le), fun P =>
      (congrArg _ (e P)).trans (IsFractionRing.lift_algebraMap _ _)⟩
  · rw [polyIdealPrimeDef, RingHom.mem_ker, e, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

variable {τ : Type} [Algebra ArtinGaloisStruct462 K]

def ev (z : τ → K) (P : MvPolynomial (τ ⊕ δ) ArtinGaloisStruct462) : MvPolynomial δ K := aeval (Sum.elim (C ∘ z) X) P

theorem polynomial_rings_eq_of_mvpoly_poly_lem_612 [Algebra K L] [Algebra ArtinGaloisStruct462 L] [IsScalarTower ArtinGaloisStruct462 K L] (z : τ → K) (w : δ → L) (P : MvPolynomial (τ ⊕ δ) ArtinGaloisStruct462) :
    aeval w (ev z P) = aeval (Sum.elim (algebraMap K L ∘ z) w) P :=
  DFunLike.congr_fun (algHom_ext (f := ((aeval w : MvPolynomial δ K →ₐ[K] L).restrictScalars ArtinGaloisStruct462).comp (aeval (Sum.elim (C ∘ z) X)))
    (g := aeval _) fun i => by cases i <;> simp) P

theorem mvpoly_poly_tot_deg_le_lem_200 (z : τ → K) (u : δ → K) (P : MvPolynomial (τ ⊕ δ) ArtinGaloisStruct462) : eval u (ev z P) = aeval (Sum.elim z u) P :=
  polynomial_rings_eq_of_mvpoly_poly_lem_612 z u P

theorem artin_galois_eventually_lem_26 (z : τ → K) (P : MvPolynomial (τ ⊕ δ) ArtinGaloisStruct462) : (ev z P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [ev, P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => le_trans ?_ (le_totalDegree hm)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_)
  cases i <;> simp

def subsetEqualIndicator (i : M → τ) (j : ν → τ) : MvPolynomial τ ArtinGaloisStruct462 := ∑ m : M, monomial (Finsupp.single (i m) 1 + m.1.mapDomain j) 1

theorem polynomial_rings_eq_lem_3060 (z : τ → K) (i : M → τ) (j : ν → τ) : aeval z (subsetEqualIndicator i j) = eval (z ∘ j) (mvpoly_poly_coeff_ne_zero_lem (z ∘ i)) := by
  rw [subsetEqualIndicator, mvpoly_poly_coeff_ne_zero_lem, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [monomial_single_add, ← rename_monomial, map_mul, aeval_rename, aeval_monomial, eval_monomial]
  simp
end poly

section pass
variable (matrix_linear_eq_of_mvpoly_poly_lem_274 : IsMvpolyPolyDerivIffPred2) {K L σ ι ν : Type} [Field K] [Field L] [Algebra ArtinGaloisStruct462 K] [Algebra ArtinGaloisStruct462 L] [Fintype σ] {g : ℕ}
  {M : Finset (ν →₀ ℕ)} {z : σ → L} {z' : σ → K}
include matrix_linear_eq_of_mvpoly_poly_lem_274

theorem deg_eq_lem_76 (c : card σ + card M + 2 ≤ g) (d : ∀ m ∈ M, m.degree < g) (i : M → σ) (j : ν → σ) : PolynomialRingsNs8 (U 1 g) (subsetEqualIndicator i j) :=
  ((matrix_linear_eq_of_mvpoly_poly_lem_274 ArtinGaloisStruct462 σ M g (by omega)).2.1 _ fun m => mvpoly_poly_le_of_deg_lem (by omega) (deg_le_lem_48 (by omega)) (by
    have h1 : (m.1.mapDomain j).degree = m.1.degree :=
      Finsupp.sum_mapDomain_index (h := fun _ e => e) (fun _ => rfl) fun _ _ _ => rfl
    have := d _ m.2
    rw [map_add, Finsupp.degree_single, h1]
    omega)).1

theorem IsCoreArithmeticEqPred2 (c : card σ + 2 ≤ g) {P Q : MvPolynomial σ ArtinGaloisStruct462} (p : PolynomialRingsNs8 g P) (q : PolynomialRingsNs8 g Q) :
    PolynomialRingsNs8 (U 1 g) (P + Q) ∧ PolynomialRingsNs8 (U 1 g) (P * Q) := by
  simpa using (matrix_linear_eq_of_mvpoly_poly_lem_274 ArtinGaloisStruct462 σ (Fin 2) g (by simpa using c)).2.1 ![P, Q] (Fin.forall_fin_two.2 ⟨p, q⟩)

variable (h : CoreArithmeticNs3798 (U 3 g) z z')
include h

theorem coreArithmeticDef_1746 [Fintype ι] [Fintype ν] (c : card ι + card ν + card σ ≤ g) (i : ι → σ) (j : ν → σ) {A : MvPolynomial (ι ⊕ ν) ArtinGaloisStruct462}
    (a : PolynomialRingsNs8 g A) : aeval (Sum.elim (z ∘ i) (z ∘ j)) A = 0 ↔ aeval (Sum.elim (z' ∘ i) (z' ∘ j)) A = 0 := by
  have := h _ ((((matrix_linear_eq_of_mvpoly_poly_lem_274 ArtinGaloisStruct462 (ι ⊕ ν) σ g (by simpa using c)).1 A a).2.2.2.2.1 (Sum.elim i j)).mono core_arithmetic_le_lem_1444)
  rwa [aeval_rename, aeval_rename, Sum.comp_elim, Sum.comp_elim] at this

variable (c : card σ + card M + 2 ≤ g) (d : ∀ m ∈ M, m.degree < g)
include c d

theorem polynomial_rings_iff_lem_474 (i : M → σ) (j : ν → σ) : eval (z ∘ j) (mvpoly_poly_coeff_ne_zero_lem (z ∘ i)) = 0 ↔ eval (z' ∘ j) (mvpoly_poly_coeff_ne_zero_lem (z' ∘ i)) = 0 := by
  have := h _ ((deg_eq_lem_76 matrix_linear_eq_of_mvpoly_poly_lem_274 c d i j).mono core_arithmetic_le_lem_1444)
  rwa [polynomial_rings_eq_lem_3060, polynomial_rings_eq_lem_3060] at this

theorem submoduleDef_244 (i i' : M → σ) (j : ν → σ) (l : σ) (e : eval (z ∘ j) (mvpoly_poly_coeff_ne_zero_lem (z ∘ i)) * z l = eval (z ∘ j) (mvpoly_poly_coeff_ne_zero_lem (z ∘ i'))) :
    eval (z' ∘ j) (mvpoly_poly_coeff_ne_zero_lem (z' ∘ i)) * z' l = eval (z' ∘ j) (mvpoly_poly_coeff_ne_zero_lem (z' ∘ i')) := by
  have g1 := core_arithmetic_le_lem_1462 1 g
  have g2 := core_arithmetic_le_lem_1462 1 (U 1 g)
  have p1 := (IsCoreArithmeticEqPred2 matrix_linear_eq_of_mvpoly_poly_lem_274 (by omega) (deg_eq_lem_76 matrix_linear_eq_of_mvpoly_poly_lem_274 c d i j) (mvpoly_poly_eq_lem_2430 (by omega) l)).2
  have p2 := (IsCoreArithmeticEqPred2 matrix_linear_eq_of_mvpoly_poly_lem_274 (by omega) (deg_eq_lem_76 matrix_linear_eq_of_mvpoly_poly_lem_274 c d i' j) (mvpoly_poly_le_lem_318 (by omega) (artin_galois_le_lem_1626 (q := -1) (by simp; omega)))).2
  have := h _ ((IsCoreArithmeticEqPred2 matrix_linear_eq_of_mvpoly_poly_lem_274 (by omega) p1 p2).1.mono (MatrixLinearNs192 (MatrixLinearNs192 le_rfl le_rfl)))
  simp only [map_add, map_mul, polynomial_rings_eq_lem_3060, aeval_X, map_intCast, Int.cast_neg, Int.cast_one, map_neg, map_one, mul_neg, mul_one,
    add_neg_eq_zero] at this
  exact this.1 e
end pass

section main
variable (matrix_linear_eq_of_mvpoly_poly_lem_274 : IsMvpolyPolyDerivIffPred2) (matrixMatrixDef_114 : MatrixLinearNs502) {K L L' τ ι ν δ : Type} [Field K] [Field L] [Field L'] [Algebra ArtinGaloisStruct462 K] [IsAlgClosed K]
  [Algebra K L] [Algebra K L'] [Fintype τ] [Fintype ι] [Fintype ν] [Fintype δ] {g n : ℕ} {z z' : τ → K}
include matrixMatrixDef_114

theorem artin_galois_mem_of_mvpoly_poly_lem_22 (c : card τ + card δ ≤ g) (h : CoreArithmeticNs3798 (U 9 g) z z') {P : MvPolynomial (τ ⊕ δ) ArtinGaloisStruct462} (p : PolynomialRingsNs8 g P) (e : ev z' P = 0) :
    ev z P = 0 := MvPolynomial.funext fun v => by
  obtain ⟨v', core_arithmetic_eq_lem_15176⟩ := (matrixMatrixDef_114 K τ δ g c inferInstance).1 K z z' v h
  rw [map_zero, mvpoly_poly_tot_deg_le_lem_200, core_arithmetic_eq_lem_15176 P p, ← mvpoly_poly_tot_deg_le_lem_200, e, map_zero]

include matrix_linear_eq_of_mvpoly_poly_lem_274
variable {T : Set (MvPolynomial (ι ⊕ ν) ArtinGaloisStruct462)} {X X' : Set (ν → K)} {ξ : ν → L} {val_fld_48 : ν → L'}

theorem complex_analytic_eq_zero_of_mvpoly_poly_lem_12 (h_step_hyp_17284 : IsIdealSubmodulePrimeExistsPred) [Uncountable K] {s : ℕ} {κ η : ι → K} (c : card ι + card ν ≤ s) (hT : ∀ A ∈ T, PolynomialRingsNs8 s A)
    (hg : 9 * (U 9 s * ((U 9 s + 1) ^ s + s) + (U 9 s + 1) ^ s + U 9 s) + 9 ≤ g) (h : CoreArithmeticNs3798 (U 9 (U 9 (U 3 g))) κ η)
    (hX : ∀ x, x ∈ X ↔ ∀ A ∈ T, aeval (Sum.elim κ x) A = 0) (hξ : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) :
    (vanishingIdeal K {x | ∀ A ∈ T, aeval (Sum.elim η x) A = 0} : Ideal (MvPolynomial ν K)).IsPrime := by
  obtain ⟨c1, c2⟩ := (h_step_hyp_17284 K ν ι s (by omega) inferInstance).1 {p | ∀ A ∈ T, aeval p A = 0} η inferInstance
    fun p p' e m A a => (e A (hT A a)).1 (m A a)
  simp only [mem_setOf_eq] at c1 c2
  generalize hI : (vanishingIdeal K {x | ∀ A ∈ T, aeval (Sum.elim η x) A = 0} : Ideal (MvPolynomial ν K)) = I at c1 c2
  have ideal_iff_lem_78 : ∀ P, P ∈ I ↔ ∀ x, (∀ A ∈ T, aeval (Sum.elim η x) A = 0) → eval x P = 0 := fun P => by
    simp only [← hI, mem_vanishingIdeal_iff, aeval_eq_eval, mem_setOf_eq]
  by_contra polynomial_rings_exists_of_coeff_lem_6
  have ex : ∀ q : I.minimalPrimes, ∃ f ∈ q.1, totalDegree f ≤ U 9 s ∧
      ∃ x, (∀ A ∈ T, aeval (Sum.elim η x) A = 0) ∧ eval x f ≠ 0 := fun q => by
    by_contra! n
    have l : q.1 ≤ I := (c2 q.1 (mem_insert_of_mem _ q.2)).1.le.trans (Ideal.span_le.2 fun f a => (ideal_iff_lem_78 f).2 (n f a.1 a.2))
    exact polynomial_rings_exists_of_coeff_lem_6 (le_antisymm l q.2.1.2 ▸ q.2.1.1)
  choose f f1 f2 x x1 core_arithmetic_le_lem_5742 using ex
  have : Fintype I.minimalPrimes := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ I).fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at c1
  obtain ⟨M, e, d, he⟩ := box f f2
  have matrixDef_390 : card M ≤ (U 9 s + 1) ^ s := (card_le_of_matrix_lem_2 fun m hm => (d m hm).1).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have IsZmodLePred10 : card (I.minimalPrimes × (M ⊕ ν)) ≤ U 9 s * ((U 9 s + 1) ^ s + s) := by
    rw [Fintype.card_prod, Fintype.card_sum]
    exact Nat.mul_le_mul c1 (by omega)
  have matrixLinearDef_936 := core_arithmetic_le_lem_1462 9 s
  have g1 := core_arithmetic_le_lem_1462 3 g
  have g2 := core_arithmetic_le_lem_1462 9 (U 3 g)
  have d' : ∀ m ∈ M, m.degree < g := fun m hm => by have := (d m hm).1; omega
  obtain ⟨y, hy⟩ := (matrixMatrixDef_114 K ι _ _ (by omega) inferInstance).1 K η κ
    (fun q : I.minimalPrimes × (M ⊕ ν) => Sum.elim (e q.1) (x q.1) q.2) h.symm
  have hy' := hy.norm_sum_le_lem g2
  have n0 : ∀ q, aeval ξ (mvpoly_poly_coeff_ne_zero_lem fun m => y (q, .inl m)) ≠ 0 := fun q z0 => core_arithmetic_le_lem_5742 q (by
    rw [← he]
    refine (polynomial_rings_iff_lem_474 matrix_linear_eq_of_mvpoly_poly_lem_274 hy' (by rw [Fintype.card_sum]; omega) d' (fun m => .inr (q, .inl m)) fun l => .inr (q, .inr l)).2 ?_
    exact (hξ _).1 z0 _ ((hX _).2 fun A a => (coreArithmeticDef_1746 matrix_linear_eq_of_mvpoly_poly_lem_274 hy' (by rw [Fintype.card_sum]; omega) .inl (fun l => .inr (q, .inr l))
      ((hT A a).mono (by omega))).1 (x1 q A a)))
  obtain ⟨v, v1, v2⟩ : ∃ v ∈ X, eval v (∏ q, mvpoly_poly_coeff_ne_zero_lem fun m => y (q, .inl m)) ≠ 0 := by
    by_contra! n
    have := (hξ _).2 n
    rw [map_prod] at this
    exact Finset.prod_ne_zero_iff.2 (fun q _ => n0 q) this
  obtain ⟨v', core_arithmetic_eq_lem_15176⟩ := (matrixMatrixDef_114 K _ ν _ (by rw [Fintype.card_sum]; omega) inferInstance).1 K _ _ v hy.symm
  have r : ∏ q, f q ∈ I.radical := by
    rw [← Ideal.sInf_minimalPrimes]
    exact Ideal.mem_sInf.2 fun {q} m => Ideal.prod_mem q (Finset.mem_univ (⟨q, m⟩ : I.minimalPrimes)) (f1 ⟨q, m⟩)
  obtain ⟨k, r⟩ := r
  have r1 := (ideal_iff_lem_78 _).1 r v' fun A a => (coreArithmeticDef_1746 matrix_linear_eq_of_mvpoly_poly_lem_274 core_arithmetic_eq_lem_15176 (by rw [Fintype.card_sum, Fintype.card_sum]; omega) (.inl ∘ .inl) .inr
    ((hT A a).mono (by omega))).1 ((hX v).1 v1 A a)
  rw [map_pow, map_prod] at r1
  obtain ⟨q, -, hq⟩ := Finset.prod_eq_zero_iff.1 (pow_eq_zero_iff'.1 r1).1
  rw [← he] at hq
  rw [map_prod] at v2
  exact Finset.prod_ne_zero_iff.1 v2 q (Finset.mem_univ q) ((polynomial_rings_iff_lem_474 matrix_linear_eq_of_mvpoly_poly_lem_274 core_arithmetic_eq_lem_15176 (by rw [Fintype.card_sum, Fintype.card_sum]; omega) d'
    (fun m => .inl (.inr (q, .inl m))) .inr).2 hq)

theorem mvpoly_poly_eq_lem_4 {M : Finset (ν →₀ ℕ)} {M' : Finset (Option δ →₀ ℕ)} (e : ι → τ) (i : Option (Option δ) → M → τ) (i' : M' → τ)
    (hT : ∀ A ∈ T, PolynomialRingsNs8 g A) (d : ∀ m ∈ M, m.degree < g) (d' : ∀ m ∈ M', m.degree < g)
    (c : 3 * (card τ + card ι + card ν + card δ + card M + card M') + 9 ≤ g) (h : CoreArithmeticNs3798 (U 9 (U 9 (U 3 g))) z z')
    (hX : ∀ x, x ∈ X ↔ ∀ A ∈ T, aeval (Sum.elim (z ∘ e) x) A = 0) (hξ : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0)
    (hX' : ∀ x, x ∈ X' ↔ ∀ A ∈ T, aeval (Sum.elim (z' ∘ e) x) A = 0) (h_step_hyp_30254 : ∀ P, aeval val_fld_48 P = 0 ↔ ∀ x ∈ X', eval x P = 0)
    (matrix_linear_eq_lem_4104 : aeval ξ (mvpoly_poly_coeff_ne_zero_lem (z ∘ i none)) ≠ 0)
    (ind : AlgebraicIndependent K fun o => aeval ξ (mvpoly_poly_coeff_ne_zero_lem (z ∘ i (some (some o)))) / aeval ξ (mvpoly_poly_coeff_ne_zero_lem (z ∘ i none)))
    (hR : aeval (fun o => aeval ξ (mvpoly_poly_coeff_ne_zero_lem (z ∘ i (some o))) / aeval ξ (mvpoly_poly_coeff_ne_zero_lem (z ∘ i none))) (mvpoly_poly_coeff_ne_zero_lem (z ∘ i')) = 0) :
    (AlgebraicIndependent K fun o => aeval val_fld_48 (mvpoly_poly_coeff_ne_zero_lem (z' ∘ i (some (some o)))) / aeval val_fld_48 (mvpoly_poly_coeff_ne_zero_lem (z' ∘ i none))) ∧
      aeval (fun o => aeval val_fld_48 (mvpoly_poly_coeff_ne_zero_lem (z' ∘ i (some o))) / aeval val_fld_48 (mvpoly_poly_coeff_ne_zero_lem (z' ∘ i none))) (mvpoly_poly_coeff_ne_zero_lem (z' ∘ i')) = 0 := by
  have g1 := core_arithmetic_le_lem_1462 3 g
  have g2 := core_arithmetic_le_lem_1462 9 (U 3 g)
  have h' := h.norm_sum_le_lem (core_arithmetic_le_lem_1462 9 _)
  have mvpoly_poly_eq_lem_1986 : aeval val_fld_48 (mvpoly_poly_coeff_ne_zero_lem (z' ∘ i none)) ≠ 0 := fun n => matrix_linear_eq_lem_4104 ((hξ _).2 fun y hy => by
    obtain ⟨x, hx⟩ := (matrixMatrixDef_114 K τ ν _ (by omega) inferInstance).1 K z z' y h'
    exact (polynomial_rings_iff_lem_474 matrix_linear_eq_of_mvpoly_poly_lem_274 hx (by rw [Fintype.card_sum]; omega) d (.inl ∘ i none) .inr).2 ((h_step_hyp_30254 _).1 n x ((hX' x).2 fun A a =>
      (coreArithmeticDef_1746 matrix_linear_eq_of_mvpoly_poly_lem_274 hx (by rw [Fintype.card_sum]; omega) (.inl ∘ e) .inr (hT A a)).1 ((hX y).1 hy A a))))
  refine ⟨algebraicIndependent_iff.2 fun P' p0 => by_contra fun n => ?_, (linear_recurrence_le_lem h_step_hyp_30254 _ mvpoly_poly_eq_lem_1986 _).2 fun x x1 core_arithmetic_le_lem_5742 => ?_⟩
  · let _ : Algebra ArtinGaloisStruct462 L := ((algebraMap K L).comp (algebraMap ArtinGaloisStruct462 K)).toAlgebra
    have : IsScalarTower ArtinGaloisStruct462 K L := .of_algebraMap_eq fun _ => rfl
    have artin_galois_mem_lem_526 : {P : MvPolynomial (τ ⊕ δ) ArtinGaloisStruct462 | PolynomialRingsNs8 (U 9 (U 3 g)) P ∧ ev z' P ≠ 0}.Finite := (finite_of_encard_le_coe
      (matrix_linear_eq_of_mvpoly_poly_lem_274 ArtinGaloisStruct462 (τ ⊕ δ) Empty (U 9 (U 3 g)) (by simp; omega)).2.2.2.1).subset fun P p => p.1
    obtain ⟨u, hu⟩ : ∃ u, eval u (P' * ∏ P ∈ artin_galois_mem_lem_526.toFinset, ev z' P) ≠ 0 := by
      by_contra! m
      exact mul_ne_zero n (Finset.prod_ne_zero_iff.2 fun P p => (artin_galois_mem_lem_526.mem_toFinset.1 p).2)
        (MvPolynomial.funext fun u => by rw [m u, map_zero])
    rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hu
    obtain ⟨x, hx⟩ := (matrixMatrixDef_114 K (τ ⊕ δ) ν (U 3 g) (by rw [Fintype.card_sum]; omega) inferInstance).1 L
      (Sum.elim (algebraMap K L ∘ z) fun o => aeval ξ (mvpoly_poly_coeff_ne_zero_lem (z ∘ i (some (some o)))) / aeval ξ (mvpoly_poly_coeff_ne_zero_lem (z ∘ i none)))
      (Sum.elim z' u) ξ fun P p => by
        rw [← polynomial_rings_eq_of_mvpoly_poly_lem_612, ← mvpoly_poly_tot_deg_le_lem_200]
        refine ⟨fun a => ?_, fun a => ?_⟩
        · rw [artin_galois_mem_of_mvpoly_poly_lem_22 matrixMatrixDef_114 (by omega) h.symm p (algebraicIndependent_iff.1 ind _ a), map_zero]
        · rw [artin_galois_mem_of_mvpoly_poly_lem_22 matrixMatrixDef_114 (by omega) h p (by_contra fun b => hu.2 P (artin_galois_mem_lem_526.mem_toFinset.2 ⟨p, b⟩) a), map_zero]
    have c1 : card ((τ ⊕ δ) ⊕ ν) + card M + 2 ≤ g := by rw [Fintype.card_sum, Fintype.card_sum]; omega
    have x1 : x ∈ X' := (hX' x).2 fun A a => (coreArithmeticDef_1746 matrix_linear_eq_of_mvpoly_poly_lem_274 hx (by rw [Fintype.card_sum, Fintype.card_sum]; omega)
      (.inl ∘ .inl ∘ e) .inr (hT A a)).1 ((polynomial_rings_eq_of_mvpoly_poly_lem_612 (z ∘ e) ξ A).symm.trans ((hξ _).2 fun y hy =>
        (mvpoly_poly_tot_deg_le_lem_200 _ y A).trans ((hX y).1 hy A a)))
    have core_arithmetic_le_lem_5742 : eval x (mvpoly_poly_coeff_ne_zero_lem (z' ∘ i none)) ≠ 0 := fun a =>
      matrix_linear_eq_lem_4104 ((deg_le_lem_16 ξ _).trans ((polynomial_rings_iff_lem_474 matrix_linear_eq_of_mvpoly_poly_lem_274 hx c1 d (.inl ∘ .inl ∘ i none) .inr).2 a))
    have core_arithmetic_le_lem_5916 := (linear_recurrence_le_lem h_step_hyp_30254 (fun o => mvpoly_poly_coeff_ne_zero_lem (z' ∘ i (some (some o)))) mvpoly_poly_eq_lem_1986 P').1 p0 x x1 core_arithmetic_le_lem_5742
    refine hu.1 (Eq.trans (congrArg (fun v => eval v P') (_root_.funext fun o => ?_)) core_arithmetic_le_lem_5916)
    refine eq_div_of_mul_eq core_arithmetic_le_lem_5742 ((mul_comm _ _).trans
      (submoduleDef_244 matrix_linear_eq_of_mvpoly_poly_lem_274 hx c1 d (.inl ∘ .inl ∘ i none) (.inl ∘ .inl ∘ i (some (some o))) .inr (.inl (.inr o)) ?_))
    exact (congrArg (· * _) (deg_le_lem_16 ξ _).symm).trans ((mul_div_cancel₀ _ matrix_linear_eq_lem_4104).trans (deg_le_lem_16 ξ _))
  · obtain ⟨y, hy⟩ := (matrixMatrixDef_114 K τ (ν ⊕ Option δ) _ (by simp; omega) inferInstance).1 K z' z
      (Sum.elim x fun o => eval x (mvpoly_poly_coeff_ne_zero_lem (z' ∘ i (some o))) / eval x (mvpoly_poly_coeff_ne_zero_lem (z' ∘ i none))) h'.symm
    have c0 : card (τ ⊕ ν ⊕ Option δ) = card τ + (card ν + (card δ + 1)) := by simp
    have core_arithmetic_le_lem_1694 : y ∘ .inl ∈ X := (hX _).2 fun A a => (coreArithmeticDef_1746 matrix_linear_eq_of_mvpoly_poly_lem_274 hy (by omega) (.inl ∘ e) (.inr ∘ .inl) (hT A a)).1 ((hX' x).1 x1 A a)
    have y2 : eval (y ∘ .inl) (mvpoly_poly_coeff_ne_zero_lem (z ∘ i none)) ≠ 0 := fun a =>
      core_arithmetic_le_lem_5742 ((polynomial_rings_iff_lem_474 matrix_linear_eq_of_mvpoly_poly_lem_274 hy (by omega) d (.inl ∘ i none) (.inr ∘ .inl)).2 a)
    have h_val_hyp_172 := (linear_recurrence_le_lem hξ (fun o => mvpoly_poly_coeff_ne_zero_lem (z ∘ i (some o))) matrix_linear_eq_lem_4104 _).1 hR _ core_arithmetic_le_lem_1694 y2
    refine (polynomial_rings_iff_lem_474 matrix_linear_eq_of_mvpoly_poly_lem_274 hy (by omega) d' (.inl ∘ i') (.inr ∘ .inr)).2
      (Eq.trans (congrArg (fun v => eval v (mvpoly_poly_coeff_ne_zero_lem (z ∘ i'))) (_root_.funext fun o => ?_)) h_val_hyp_172)
    exact eq_div_of_mul_eq y2 ((mul_comm _ _).trans (submoduleDef_244 matrix_linear_eq_of_mvpoly_poly_lem_274 hy (by omega) d (.inl ∘ i none) (.inl ∘ i (some o)) (.inr ∘ .inl)
      (.inr (.inr o)) (mul_div_cancel₀ _ core_arithmetic_le_lem_5742)))
end main

theorem matrix_linear_mem_lem_1994 (cmp : IsMatrixLinearEqPred1446) (h_step_hyp_45510 : IsMvpolyPolyIdealExistsPred58) {K ι π : Type} [Field K] [Algebra ArtinGaloisStruct462 K] [Fintype ι] [Fintype π] [Countable ArtinGaloisStruct462]
    (emb : ∀ (k E : Type) [Field k] [Countable k] [Field E] [Algebra k E] [Algebra k K] [Countable E], Nonempty (E →ₐ[k] K))
    {G : ℕ} {κ η : ι → K} (c : π → K) (hG : 2 * card ι + card π + 2 ≤ G) (hη : CoreArithmeticNs930 G η) (h : CoreArithmeticNs4008 (U 35 (U 20 G)) (polyIdealPrimeDef ArtinGaloisStruct462 η) κ) :
    ∃ c', CoreArithmeticNs3798 G (Sum.elim κ c) (Sum.elim η c') ∧ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim η c') ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim κ c) := by
  obtain ⟨p, pp, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := cmp K (ι ⊕ π) Empty G (by simp; omega) {z | CoreArithmeticNs3798 G (Sum.elim κ c) z} (Sum.elim κ c)
    (fun z z' a b => CoreArithmeticNs3798.trans b a) fun _ _ => Iff.rfl
  obtain ⟨E, _, _, ζ, rfl, matrix_linear_le_lem_368, -⟩ := mvpolyPolySumDef p
  have := matrix_linear_le_lem_368 inferInstance inferInstance
  have key : ∀ φ : E →ₐ[ArtinGaloisStruct462] K, polyIdealPrimeDef ArtinGaloisStruct462 (φ ∘ ζ) = polyIdealPrimeDef ArtinGaloisStruct462 ζ := fun φ => ideal_mem_lem_218 φ ζ
  have g1 := core_arithmetic_le_lem_1462 20 G
  have e : polyIdealPrimeDef ArtinGaloisStruct462 (ζ ∘ Sum.inl) = polyIdealPrimeDef ArtinGaloisStruct462 η := by
    refine le_antisymm (((h_step_hyp_45510 E (ι ⊕ π) ι (U 20 G) (by simp; omega)).1 ζ (ζ ∘ Sum.inl) ⟨by simp; omega, p1⟩
      fun l => artin_galois_eq_lem_7196 ζ (by omega) _).2.le fun P a b => h.2 P b ?_) (hη.2.le fun P a b => ?_)
    · exact (aeval_rename Sum.inl (Sum.elim κ c) P).symm.trans (p2 ((aeval_rename Sum.inl ζ P).trans a))
    · obtain ⟨φ⟩ := emb ArtinGaloisStruct462 E
      have s := core_arithmetic_ne_zero_lem_70 _ (key φ ▸ CoreArithmeticNs4008.self (φ ∘ ζ)) _ (b.core_arithmetic_eq_lem_22754 (by omega) Sum.inl_injective)
      exact (aeval_rename Sum.inl ζ P).symm.trans ((key φ).le (s.1 ((aeval_rename Sum.inl (Sum.elim κ c) P).trans (h.1 a))))
  have : (polyIdealPrimeDef ArtinGaloisStruct462 η).IsPrime := RingHom.ker_isPrime _
  obtain ⟨k, _, _, θ, -, coreArithmeticDef_926, mvpoly_poly_le_of_submodule_lem⟩ := mvpolyPolySumDef (polyIdealPrimeDef ArtinGaloisStruct462 η)
  have := coreArithmeticDef_926 inferInstance inferInstance
  obtain ⟨φ₁, h₁⟩ := mvpoly_poly_le_of_submodule_lem E _ e
  obtain ⟨φ₂, h₂⟩ := mvpoly_poly_le_of_submodule_lem K η rfl
  let _ := φ₁.toAlgebra
  let _ := φ₂.toAlgebra
  obtain ⟨ψ⟩ := emb k E
  have hψ : ∀ P : MvPolynomial ι ArtinGaloisStruct462, ψ (aeval (ζ ∘ Sum.inl) P) = aeval η P := fun P => by
    rw [← h₁, ← h₂]
    exact ψ.commutes _
  let φ : E →ₐ[ArtinGaloisStruct462] K := ⟨ψ.toRingHom, fun a => by simpa using hψ (C a)⟩
  have e2 : Sum.elim η (φ ∘ ζ ∘ Sum.inr) = φ ∘ ζ := _root_.funext fun o => by
    cases o with
    | inl i => exact ((aeval_X η i).symm.trans (hψ (X i)).symm).trans (congrArg ψ (aeval_X _ i))
    | inr i => rfl
  refine ⟨φ ∘ ζ ∘ Sum.inr, ?_⟩
  rw [e2, key]
  exact ⟨core_arithmetic_ne_zero_lem_70 _ (key φ ▸ CoreArithmeticNs4008.self (φ ∘ ζ)), p2⟩

end UniformPoints2.ArtinGaloisNs2566.Y
