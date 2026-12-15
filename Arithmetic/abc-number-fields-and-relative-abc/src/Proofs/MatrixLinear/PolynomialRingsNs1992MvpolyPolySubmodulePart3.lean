import Mathlib

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992

variable {φ O : Type} [CommRing O]

def mvpolyPolySubmoduleDef_2 (u : φ → ℕ) (g : ℕ) (Z : Submodule O (MvPolynomial φ (Polynomial O))) (y : ℕ) :
    Submodule O (MvPolynomial φ (Polynomial O)) :=
  ⨆ (β : φ →₀ ℕ) (e : ℕ) (_ : weight u β + e * g ≤ y), Submodule.span O {monomial β 1} * Z ^ e

variable (u : φ → ℕ) (g : ℕ) (Z : Submodule O (MvPolynomial φ (Polynomial O)))

private theorem submodule_le_lem_92 {β : φ →₀ ℕ} {e y : ℕ}
    (h : weight u β + e * g ≤ y) :
    Submodule.span O {monomial β 1} * Z ^ e ≤ mvpolyPolySubmoduleDef_2 u g Z y :=
  le_iSup₂_of_le (f := fun (β : φ →₀ ℕ) (e : ℕ) =>
    ⨆ (_ : weight u β + e * g ≤ y), Submodule.span O {monomial β 1} * Z ^ e) β e
        (le_iSup_of_le h le_rfl)

private theorem matrix_linear_le_of_mvpoly_poly_lem_10 {M : Submodule O (MvPolynomial φ (Polynomial O))} {y : ℕ}
    (h : ∀ (β : φ →₀ ℕ) (e : ℕ), weight u β + e * g ≤ y →
        Submodule.span O {monomial β 1} * Z ^ e ≤ M) :
    mvpolyPolySubmoduleDef_2 u g Z y ≤ M :=
  iSup₂_le fun β e => iSup_le (h β e)

private theorem mvpoly_poly_mem_lem_244 {β : φ →₀ ℕ} {y : ℕ} (h : weight u β ≤ y) :
    (monomial β 1 : MvPolynomial φ (Polynomial O)) ∈ mvpolyPolySubmoduleDef_2 u g Z y :=
  submodule_le_lem_92 u g Z (e := 0) (by simpa using h)
    (by rw [pow_zero, mul_one]; exact Submodule.mem_span_singleton_self _)

private theorem mvpoly_poly_mem_lem_14 :
    (1 : MvPolynomial φ (Polynomial O)) ∈ mvpolyPolySubmoduleDef_2 u g Z 0 :=
  mvpoly_poly_mem_lem_244 u g Z (β := 0) (by simp)

theorem matrix_linear_le_lem_1972 {y y' : ℕ} (h : y ≤ y') : mvpolyPolySubmoduleDef_2 u g Z y ≤
    mvpolyPolySubmoduleDef_2 u g Z y' :=
  matrix_linear_le_of_mvpoly_poly_lem_10 u g Z fun _ _ hβ => submodule_le_lem_92 u g Z (hβ.trans h)

theorem matrix_linear_le_lem_1198 (y y' : ℕ) :
    mvpolyPolySubmoduleDef_2 u g Z y * mvpolyPolySubmoduleDef_2 u g Z y' ≤ mvpolyPolySubmoduleDef_2 u g Z (y + y') := by
  simp only [mvpolyPolySubmoduleDef_2, Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup₂_le fun β' e' => iSup_le fun h' => iSup₂_le fun β e => iSup_le fun h => ?_
  have hm : (monomial (β + β') 1 : MvPolynomial φ (Polynomial O)) =
      monomial β 1 * monomial β' 1 := by
    rw [monomial_mul_monomial, one_mul]
  calc Submodule.span O {monomial β 1} * Z ^ e * (Submodule.span O {monomial β' 1} * Z ^ e')
      = Submodule.span O {monomial (β + β') 1} * Z ^ (e + e') := by
        rw [hm, ← Set.singleton_mul_singleton, ← Submodule.span_mul_span, pow_add]; ring
    _ ≤ _ := submodule_le_lem_92 u g Z (by rw [map_add, add_mul]; omega)

theorem matrix_linear_le_lem_2334 : Z ≤ mvpolyPolySubmoduleDef_2 u g Z g := by
  have h := submodule_le_lem_92 u g Z (β := 0) (e := 1) (y := g) (by simp)
  rwa [← one_def, ← Submodule.one_eq_span, one_mul, pow_one] at h

theorem mvpoly_poly_mem_lem_142 {p : MvPolynomial φ O} {y : ℕ}
    (hp : ∀ β ∈ p.support, weight u β ≤ y) :
    MvPolynomial.map Polynomial.C p ∈ mvpolyPolySubmoduleDef_2 u g Z y := by
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun β hβ => ?_
  rw [map_monomial, show (monomial β (Polynomial.C (p.coeff β)) : MvPolynomial φ (Polynomial O)) =
      p.coeff β • monomial β 1 by rw [smul_monomial, Polynomial.smul_eq_C_mul, mul_one]]
  exact Submodule.smul_mem _ _ (mvpoly_poly_mem_lem_244 u g Z (hp β hβ))

private theorem matrix_linear_le_of_mvpoly_poly_lem_26 (I : Ideal (MvPolynomial φ (Polynomial O))) (y y' : ℕ) :
    (I.restrictScalars O ⊔ mvpolyPolySubmoduleDef_2 u g Z y) * mvpolyPolySubmoduleDef_2 u g Z y' ≤
      I.restrictScalars O ⊔ mvpolyPolySubmoduleDef_2 u g Z (y + y') := by
  rw [Submodule.sup_mul]
  exact sup_le_sup (Submodule.mul_le.2 fun _ hm _ _ => I.mul_mem_right _ hm)
      (matrix_linear_le_lem_1198 u g Z y y')

private theorem matrix_linear_le_of_mvpoly_poly_lem_54 {W : Submodule O (MvPolynomial φ (Polynomial O))}
    (hW : W ≤ mvpolyPolySubmoduleDef_2 u g Z g) (k : ℕ) : W ^ k ≤ mvpolyPolySubmoduleDef_2 u g Z (k * g) := by
  induction k with
  | zero => simpa [Submodule.one_le] using mvpoly_poly_mem_lem_14 u g Z
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact (mul_le_mul' ih hW).trans (matrix_linear_le_lem_1198 u g Z _ _)

private theorem sum_prod_mem_of_submodule_lem {ι A : Type*} [CommSemiring A] [Algebra O A] (M : Submodule O A)
    (t : Finset ι) (x : ι → A) (k : ι → ℕ) (hx : ∀ i ∈ t, x i ∈ M) :
    ∏ i ∈ t, x i ^ k i ∈ M ^ ∑ i ∈ t, k i := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Submodule.one_le.mp (le_refl (1 : Submodule O A))
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (hx i (Finset.mem_insert_self i t)) _)
      (ih fun j hj => hx j (Finset.mem_insert_of_mem hj))

private theorem mvpoly_poly_prod_eq_lem_32 [Fintype φ] (k : φ →₀ ℕ) :
    (monomial k 1 : MvPolynomial φ (Polynomial O)) = ∏ v, X v ^ k v := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]

private theorem sum_eq_lem_38 [Fintype φ] (β : φ →₀ ℕ) : weight u β = ∑ v, β v * u v := by
  rw [weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [smul_eq_mul]

private theorem submodule_le_of_mvpoly_poly_lem_2 [Fintype φ] (a : φ → ℕ) (s : ℕ)
    (I : Ideal (MvPolynomial φ (Polynomial O))) (hg : 0 < g) (ha : ∀ v, a v * u v = g)
    (hs : (Submodule.span O (Set.range fun v => (X v ^ a v : MvPolynomial φ (Polynomial O))) ⊔
        Z) ^ (s + 1) ≤
      I.restrictScalars O ⊔ mvpolyPolySubmoduleDef_2 u g Z ((s + 1) * g - 1))
    {β : φ →₀ ℕ} {e : ℕ} (hy : s * g + ∑ v, (a v - 1) * u v < weight u β + e * g) :
    Submodule.span O {monomial β 1} * Z ^ e ≤
      I.restrictScalars O ⊔ mvpolyPolySubmoduleDef_2 u g Z (weight u β + e * g - 1) := by
  classical
  set W := Submodule.span O (Set.range fun v => (X v ^ a v : MvPolynomial φ (Polynomial O))) ⊔
      Z with hW
  have h_card_lt_hyp_24 : ∀ v, 0 < a v := fun v => Nat.pos_of_ne_zero fun h => by
    have := ha v
    rw [h, zero_mul] at this
    omega
  set q : φ → ℕ := fun v => β v / a v with hq
  set β₀ : φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => β v % a v with hβ₀
  have h_step_hyp_21074 : ∀ v, β₀ v = β v % a v := fun v => rfl
  have hw : weight u β = weight u β₀ + (∑ v, q v) * g := by
    rw [sum_eq_lem_38, sum_eq_lem_38, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [h_step_hyp_21074, ← ha v]
    conv_lhs => rw [← Nat.mod_add_div (β v) (a v)]
    ring
  have hw₀ : weight u β₀ ≤ ∑ v, (a v - 1) * u v := by
    rw [sum_eq_lem_38]
    refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_right _ ?_
    rw [h_step_hyp_21074]
    have := Nat.mod_lt (β v) (h_card_lt_hyp_24 v)
    omega
  have hmono : (monomial β 1 : MvPolynomial φ (Polynomial O)) =
      monomial β₀ 1 * ∏ v, (X v ^ a v) ^ q v := by
    rw [mvpoly_poly_prod_eq_lem_32, mvpoly_poly_prod_eq_lem_32, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← pow_mul, ← pow_add, h_step_hyp_21074, Nat.mod_add_div]
  set c := ∑ v, q v + e with hc
  have hcs : s + 1 ≤ c := by
    have h1 : c * g = (∑ v, q v) * g + e * g := add_mul _ _ _
    have h2 : s * g < c * g := by rw [hw] at hy; omega
    exact Nat.lt_of_mul_lt_mul_right h2
  have h_le_hyp_2188 : W ≤ mvpolyPolySubmoduleDef_2 u g Z g := by
    refine sup_le ((Submodule.span_le).2 ?_) (matrix_linear_le_lem_2334 u g Z)
    rintro _ ⟨v, rfl⟩
    show X v ^ a v ∈ mvpolyPolySubmoduleDef_2 u g Z g
    rw [X_pow_eq_monomial]
    exact mvpoly_poly_mem_lem_244 u g Z (β := Finsupp.single v (a v))
        (by simp [weight_apply, ha v])
  have hP : (∏ v, (X v ^ a v) ^ q v : MvPolynomial φ (Polynomial O)) ∈ W ^ ∑ v, q v :=
    sum_prod_mem_of_submodule_lem W _ _ _ fun v _ => Submodule.mem_sup_left (Submodule.subset_span ⟨v, rfl⟩)
  have h_submodule_hyp_16 : Submodule.span O {(monomial β₀ 1 : MvPolynomial φ (Polynomial O))} ≤
      mvpolyPolySubmoduleDef_2 u g Z (weight u β₀) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (mvpoly_poly_mem_lem_244 u g Z le_rfl)
  have h_eq_hyp_3802 : weight u β₀ + ((s + 1) * g - 1 + (c - (s + 1)) * g) ≤ weight u β + e * g - 1 := by
    have h1 : (s + 1) * g + (c - (s + 1)) * g = (∑ v, q v) * g + e * g := by
      rw [← add_mul, Nat.add_sub_cancel' hcs, hc, add_mul]
    have h2 : g ≤ (s + 1) * g := Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
    rw [hw]
    omega
  calc Submodule.span O {monomial β 1} * Z ^ e
      ≤ Submodule.span O {monomial β₀ 1} * W ^ (∑ v, q v) * W ^ e := by
        rw [hmono, ← Set.singleton_mul_singleton, ← Submodule.span_mul_span]
        exact mul_le_mul' (mul_le_mul' le_rfl ((Submodule.span_singleton_le_iff_mem _ _).2 hP))
          (pow_le_pow_left' le_sup_right e)
    _ = Submodule.span O {monomial β₀ 1} * (W ^ (s + 1) * W ^ (c - (s + 1))) := by
        rw [mul_assoc, ← pow_add, ← pow_add, Nat.add_sub_cancel' hcs]
    _ ≤ mvpolyPolySubmoduleDef_2 u g Z (weight u β₀) * (I.restrictScalars O ⊔
          mvpolyPolySubmoduleDef_2 u g Z ((s + 1) * g - 1 + (c - (s + 1)) * g)) :=
        mul_le_mul' h_submodule_hyp_16 ((mul_le_mul' hs (matrix_linear_le_of_mvpoly_poly_lem_54 u g Z h_le_hyp_2188 _)).trans
          (matrix_linear_le_of_mvpoly_poly_lem_26 u g Z I _ _))
    _ ≤ I.restrictScalars O ⊔ mvpolyPolySubmoduleDef_2 u g Z (weight u β + e * g - 1) := by
        rw [mul_comm]
        exact (matrix_linear_le_of_mvpoly_poly_lem_26 u g Z I _ _).trans
          (sup_le_sup_left (matrix_linear_le_lem_1972 u g Z (by omega)) _)

private theorem sum_le_of_mvpoly_poly_lem_32 [Fintype φ] (a : φ → ℕ) (s : ℕ)
    (I : Ideal (MvPolynomial φ (Polynomial O))) (hg : 0 < g) (ha : ∀ v, a v * u v = g)
    (hs : (Submodule.span O (Set.range fun v => (X v ^ a v : MvPolynomial φ (Polynomial O))) ⊔
        Z) ^ (s + 1) ≤
      I.restrictScalars O ⊔ mvpolyPolySubmoduleDef_2 u g Z ((s + 1) * g - 1)) (y : ℕ) :
    mvpolyPolySubmoduleDef_2 u g Z y ≤
      I.restrictScalars O ⊔ mvpolyPolySubmoduleDef_2 u g Z (s * g + ∑ v, (a v - 1) * u v) := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    by_cases hy : y ≤ s * g + ∑ v, (a v - 1) * u v
    · exact (matrix_linear_le_lem_1972 u g Z hy).trans le_sup_right
    · have hy1 : mvpolyPolySubmoduleDef_2 u g Z y ≤ I.restrictScalars O ⊔ mvpolyPolySubmoduleDef_2 u g Z (y - 1) := by
        refine matrix_linear_le_of_mvpoly_poly_lem_10 u g Z fun β e h => ?_
        rcases h.lt_or_eq with h | h
        · exact (submodule_le_lem_92 u g Z (Nat.le_sub_one_of_lt h)).trans le_sup_right
        · have := submodule_le_of_mvpoly_poly_lem_2 u g Z a s I hg ha hs (β := β) (e := e) (by omega)
          rwa [h] at this
      exact hy1.trans (sup_le le_sup_left (ih (y - 1) (by omega)))

private theorem matrix_linear_exists_of_mvpoly_poly_lem_2
    (hz : ∃ y, (C Polynomial.X : MvPolynomial φ (Polynomial O)) ∈ mvpolyPolySubmoduleDef_2 u g Z y)
    (r : MvPolynomial φ (Polynomial O)) : ∃ y, r ∈ mvpolyPolySubmoduleDef_2 u g Z y := by
  have matrix_linear_le_lem_250 : ∀ {r r' : MvPolynomial φ (Polynomial O)}, (∃ y, r ∈ mvpolyPolySubmoduleDef_2 u g Z y) →
      (∃ y, r' ∈ mvpolyPolySubmoduleDef_2 u g Z y) → ∃ y, r + r' ∈ mvpolyPolySubmoduleDef_2 u g Z y :=
    fun ⟨y, hy⟩ ⟨y', hy'⟩ => ⟨y + y', add_mem
        (matrix_linear_le_lem_1972 u g Z (Nat.le_add_right y y') hy)
      (matrix_linear_le_lem_1972 u g Z (Nat.le_add_left y' y) hy')⟩
  have hmul : ∀ {r r' : MvPolynomial φ (Polynomial O)}, (∃ y, r ∈ mvpolyPolySubmoduleDef_2 u g Z y) →
      (∃ y, r' ∈ mvpolyPolySubmoduleDef_2 u g Z y) → ∃ y, r * r' ∈ mvpolyPolySubmoduleDef_2 u g Z y :=
    fun ⟨y, hy⟩ ⟨y', hy'⟩ => ⟨y + y', matrix_linear_le_lem_1198 u g Z y y' (Submodule.mul_mem_mul hy hy')⟩
  induction r using MvPolynomial.induction_on with
  | C f =>
    induction f using Polynomial.induction_on with
    | C c =>
      refine ⟨0, ?_⟩
      rw [show (C (Polynomial.C c) : MvPolynomial φ (Polynomial O)) = c • 1 by
        rw [Algebra.smul_def, mul_one, MvPolynomial.algebraMap_apply, Polynomial.algebraMap_apply,
          Algebra.algebraMap_self, RingHom.id_apply]]
      exact Submodule.smul_mem _ _ (mvpoly_poly_mem_lem_14 u g Z)
    | add f f' hf hf' => rw [C_add]; exact matrix_linear_le_lem_250 hf hf'
    | monomial n c ih =>
      rw [pow_succ, ← mul_assoc, C_mul]
      exact hmul ih hz
  | add r r' hr hr' => exact matrix_linear_le_lem_250 hr hr'
  | mul_X r v hr =>
    refine hmul hr ⟨u v, ?_⟩
    exact mvpoly_poly_mem_lem_244 u g Z (β := Finsupp.single v 1) (by simp [weight_apply])

private theorem mvpoly_poly_submodule_le_lem_4 [Fintype φ] (hu : ∀ v, 0 < u v) (hg : 0 < g) (y : ℕ) :
    mvpolyPolySubmoduleDef_2 u g Z y ≤
      (Submodule.span O (insert 1 (Set.range X)) ⊔ Z :
          Submodule O (MvPolynomial φ (Polynomial O))) ^ y := by
  classical
  set V := (Submodule.span O (insert 1 (Set.range X)) ⊔ Z :
      Submodule O (MvPolynomial φ (Polynomial O)))
  have h1 : (1 : Submodule O (MvPolynomial φ (Polynomial O))) ≤ V :=
    Submodule.one_le.mpr (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_insert _ _)))
  refine matrix_linear_le_of_mvpoly_poly_lem_10 u g Z fun β e h => ?_
  have hX : (monomial β 1 : MvPolynomial φ (Polynomial O)) ∈ V ^ ∑ v, β v := by
    rw [mvpoly_poly_prod_eq_lem_32]
    exact sum_prod_mem_of_submodule_lem V _ _ _ fun v _ =>
      Submodule.mem_sup_left (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨v, rfl⟩))
  have IsPolyCoeffNatDegLePred6 : ∑ v, β v + e ≤ y := by
    have h2 : ∑ v, β v ≤ weight u β := by
      rw [sum_eq_lem_38]
      exact Finset.sum_le_sum fun v _ => Nat.le_mul_of_pos_right _ (hu v)
    have h3 : e ≤ e * g := Nat.le_mul_of_pos_right _ hg
    omega
  calc Submodule.span O {monomial β 1} * Z ^ e ≤ V ^ (∑ v, β v) * V ^ e :=
        mul_le_mul' ((Submodule.span_singleton_le_iff_mem _ _).2 hX)
            (pow_le_pow_left' le_sup_right e)
    _ = V ^ (∑ v, β v + e) := (pow_add _ _ _).symm
    _ ≤ V ^ y := pow_le_pow_right' h1 IsPolyCoeffNatDegLePred6

theorem mvpoly_poly_prop_lem_30 [Fintype φ] (a : φ → ℕ) (s : ℕ)
    (I : Ideal (MvPolynomial φ (Polynomial O))) (hg : 0 < g) (ha : ∀ v, a v * u v = g) (IsConvexMeasureExistsPred82 : Z.FG)
    (hs : (Submodule.span O (Set.range fun v => (X v ^ a v : MvPolynomial φ (Polynomial O))) ⊔
        Z) ^ (s + 1) ≤
      I.restrictScalars O ⊔ mvpolyPolySubmoduleDef_2 u g Z ((s + 1) * g - 1))
    (hz : ∃ y, (C Polynomial.X : MvPolynomial φ (Polynomial O)) ∈ mvpolyPolySubmoduleDef_2 u g Z y) :
    ∃ p : Polynomial O, p.Monic ∧ (C p : MvPolynomial φ (Polynomial O)) ∈ I := by
  classical
  have hu : ∀ v, 0 < u v := fun v => Nat.pos_of_ne_zero fun h => by
    have := ha v
    rw [h, mul_zero] at this
    omega
  set N := s * g + ∑ v, (a v - 1) * u v
  set V := (Submodule.span O (insert 1 (Set.range X)) ⊔ Z :
      Submodule O (MvPolynomial φ (Polynomial O)))
  have hV : (V ^ N).FG := ((Submodule.fg_span ((Set.finite_range _).insert 1)).sup IsConvexMeasureExistsPred82).pow N
  have htop : (V ^ N).map (Ideal.Quotient.mkₐ O I).toLinearMap = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mkₐ_surjective O I x
    obtain ⟨y, hy⟩ := matrix_linear_exists_of_mvpoly_poly_lem_2 u g Z hz r
    obtain ⟨i, hi, f, hf, rfl⟩ := Submodule.mem_sup.1
        (sum_le_of_mvpoly_poly_lem_32 u g Z a s I hg ha hs y hy)
    refine ⟨f, mvpoly_poly_submodule_le_lem_4 u g Z hu hg N hf, ?_⟩
    have hi' : Ideal.Quotient.mk I i = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hi
    simp [Ideal.Quotient.mkₐ_eq_mk, hi']
  have : Module.Finite O (MvPolynomial φ (Polynomial O) ⧸ I) := ⟨htop ▸ hV.map _⟩
  obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := IsIntegral.of_finite O (Ideal.Quotient.mkₐ O I (C Polynomial.X))
  refine ⟨p, matrix_linear_eq_lem_7668, ?_⟩
  have h_mvpoly_poly_ne_zero_hyp_6 : Polynomial.aeval (C Polynomial.X : MvPolynomial φ (Polynomial O)) p = C p := by
    change Polynomial.aeval (algebraMap (Polynomial O)
        (MvPolynomial φ (Polynomial O)) Polynomial.X) p =
      algebraMap (Polynomial O) (MvPolynomial φ (Polynomial O)) p
    rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply]
  rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, h_mvpoly_poly_ne_zero_hyp_6, Ideal.Quotient.mkₐ_eq_mk] at hp
  exact Ideal.Quotient.eq_zero_iff_mem.1 hp

end Arithmetic2.PolynomialRingsNs1992
