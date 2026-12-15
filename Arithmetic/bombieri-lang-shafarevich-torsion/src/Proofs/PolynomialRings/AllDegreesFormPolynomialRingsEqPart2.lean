import Proofs.WittSubspace.AllDegreesFormDataMvpolyPolyIdeal

noncomputable section
namespace Arithmetic2.AllDegreesForm
open MvPolynomial

variable {R : Type} [CommRing R] {r : ℕ}

private def polynomial_rings_eq_lem_76 (R : Type) [CommRing R] (r k : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {p | ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0}
  add_mem' := by
    intro p q hp hq μ hμ
    simp [hp μ hμ, hq μ hμ]
  zero_mem' := by intro μ _; simp
  smul_mem' := by
    intro c p hp μ hμ
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
    rw [hp x.2 (by omega), mul_zero]

private lemma coeff_deg_eq_zero_of_mvpoly_poly_lem_4 {k : ℕ} {p : MvPolynomial (Fin r) R} :
    p ∈ polynomial_rings_eq_lem_76 R r k ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0 := Iff.rfl

private lemma matrix_linear_iff_of_mvpoly_poly_lem_24 {m : ℕ} {p q : MvPolynomial (Fin r) R} :
    MatrixLinearTaylorNs6 m p q ↔ p - q ∈ polynomial_rings_eq_lem_76 R r m := by
  simp only [MatrixLinearTaylorNs6, coeff_deg_eq_zero_of_mvpoly_poly_lem_4, coeff_sub, sub_eq_zero]

private lemma mvpoly_poly_le_lem_254 {k l : ℕ} (artin_galois_exists_lem_838 : k ≤ l) : polynomial_rings_eq_lem_76 R r l ≤ polynomial_rings_eq_lem_76 R r k :=
  fun _ hp μ hμ => hp μ (lt_of_lt_of_le hμ artin_galois_exists_lem_838)

private lemma mvpoly_poly_mem_lem_42 (p : MvPolynomial (Fin r) R) : p ∈ polynomial_rings_eq_lem_76 R r 0 :=
  fun _ hμ => absurd hμ (Nat.not_lt_zero _)

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_94 {k l : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : p ∈ polynomial_rings_eq_lem_76 R r k) (hq : q ∈ polynomial_rings_eq_lem_76 R r l) : p * q ∈ polynomial_rings_eq_lem_76 R r (k + l) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  rcases lt_or_ge x.1.degree k with h | h
  · rw [hp _ h, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private lemma mvpoly_poly_eq_zero_lem_192 (i : Fin r) : (X i : MvPolynomial (Fin r) R) ∈ polynomial_rings_eq_lem_76 R r 1 := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  exact coeff_zero_X i

private lemma artin_galois_eq_zero_of_mvpoly_poly_lem_104 {p : MvPolynomial (Fin r) R} (hp : p ∈ polynomial_rings_eq_lem_76 R r 1) :
    constantCoeff p = 0 :=
  hp 0 (by simp)

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_248 {k : ℕ} {p : MvPolynomial (Fin r) R} (hp : p ∈ polynomial_rings_eq_lem_76 R r k)
    (n : ℕ) : p ^ n ∈ polynomial_rings_eq_lem_76 R r (n * k) := by
  induction n with
  | zero => simpa using mvpoly_poly_mem_lem_42 (1 : MvPolynomial (Fin r) R)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact polynomial_rings_mem_of_mvpoly_poly_lem_94 ih hp

private lemma sum_prod_mem_of_mvpoly_poly_lem_34 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ polynomial_rings_eq_lem_76 R r 1) (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j ∈ polynomial_rings_eq_lem_76 R r (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_mem_lem_42 (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have h := polynomial_rings_mem_of_mvpoly_poly_lem_248 (hA j) (d j)
    rw [mul_one] at h
    exact polynomial_rings_mem_of_mvpoly_poly_lem_94 h ih

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_152 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ polynomial_rings_eq_lem_76 R r 1) {k : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : p ∈ polynomial_rings_eq_lem_76 R r k) : bind₁ A p ∈ polynomial_rings_eq_lem_76 R r k := by
  rw [as_sum p, map_sum]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial]
  refine Ideal.mul_mem_left _ _ (mvpoly_poly_le_lem_254 ?_ (sum_prod_mem_of_mvpoly_poly_lem_34 hA μ.support μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_166 {a x : MvPolynomial (Fin r) R}
    (ha : a ∈ polynomial_rings_eq_lem_76 R r 1) (hx : x ∈ polynomial_rings_eq_lem_76 R r 1) (hax : a - x ∈ polynomial_rings_eq_lem_76 R r 2)
    (n : ℕ) : a ^ n - x ^ n ∈ polynomial_rings_eq_lem_76 R r (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - x ^ (n + 1) = (a - x) * a ^ n + x * (a ^ n - x ^ n) := by ring
    rw [e]
    refine Ideal.add_mem _ (mvpoly_poly_le_lem_254 ?_ (polynomial_rings_mem_of_mvpoly_poly_lem_94 hax (polynomial_rings_mem_of_mvpoly_poly_lem_248 ha n)))
      (mvpoly_poly_le_lem_254 ?_ (polynomial_rings_mem_of_mvpoly_poly_lem_94 hx ih)) <;> omega

private lemma sum_prod_mem_of_mvpoly_poly_lem_26 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ polynomial_rings_eq_lem_76 R r 1) (h_log_hyp_334 : ∀ j, A j - X j ∈ polynomial_rings_eq_lem_76 R r 2)
    (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j - ∏ j ∈ s, X j ^ d j ∈ polynomial_rings_eq_lem_76 R r (∑ j ∈ s, d j + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e : A j ^ d j * ∏ i ∈ s, A i ^ d i - X j ^ d j * ∏ i ∈ s, X i ^ d i =
        (A j ^ d j - X j ^ d j) * ∏ i ∈ s, A i ^ d i +
          X j ^ d j * (∏ i ∈ s, A i ^ d i - ∏ i ∈ s, X i ^ d i) := by ring
    rw [e]
    have h1 := polynomial_rings_mem_of_mvpoly_poly_lem_166 (hA j) (mvpoly_poly_eq_zero_lem_192 j) (h_log_hyp_334 j) (d j)
    have h2 := polynomial_rings_mem_of_mvpoly_poly_lem_248 (mvpoly_poly_eq_zero_lem_192 (R := R) j) (d j)
    rw [mul_one] at h2
    refine Ideal.add_mem _ (mvpoly_poly_le_lem_254 ?_ (polynomial_rings_mem_of_mvpoly_poly_lem_94 h1 (sum_prod_mem_of_mvpoly_poly_lem_34 hA s d)))
      (mvpoly_poly_le_lem_254 ?_ (polynomial_rings_mem_of_mvpoly_poly_lem_94 h2 ih)) <;> omega

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_246 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ polynomial_rings_eq_lem_76 R r 1) (h_log_hyp_334 : ∀ j, A j - X j ∈ polynomial_rings_eq_lem_76 R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ polynomial_rings_eq_lem_76 R r k) :
    bind₁ A p - p ∈ polynomial_rings_eq_lem_76 R r (k + 1) := by
  rw [as_sum p, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial, monomial_eq, Finsupp.prod, ← mul_sub]
  refine Ideal.mul_mem_left _ _ (mvpoly_poly_le_lem_254 ?_ (sum_prod_mem_of_mvpoly_poly_lem_26 hA h_log_hyp_334 _ μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_70 {I : Ideal (MvPolynomial (Fin r) R)}
    {A B : Fin r → MvPolynomial (Fin r) R} (hAB : ∀ i, A i - B i ∈ I)
    (p : MvPolynomial (Fin r) R) : bind₁ A p - bind₁ B p ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact I.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, bind₁_X_right, bind₁_X_right,
      show bind₁ A p * A i - bind₁ B p * B i =
        (bind₁ A p - bind₁ B p) * A i + bind₁ B p * (A i - B i) by ring]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hAB i))

private def defect (A : Fin r → MvPolynomial (Fin r) R) : Module.End R (MvPolynomial (Fin r) R) :=
  1 - (bind₁ A).toLinearMap

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_442 (A : Fin r → MvPolynomial (Fin r) R) (p : MvPolynomial (Fin r) R) :
    defect A p = p - bind₁ A p := rfl

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_92 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ polynomial_rings_eq_lem_76 R r 1) (h_log_hyp_334 : ∀ j, A j - X j ∈ polynomial_rings_eq_lem_76 R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ polynomial_rings_eq_lem_76 R r k) (n : ℕ) :
    (defect A ^ n) p ∈ polynomial_rings_eq_lem_76 R r (k + n) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, polynomial_rings_eq_of_mvpoly_poly_lem_442, ← neg_sub, ← add_assoc]
    exact neg_mem (polynomial_rings_mem_of_mvpoly_poly_lem_246 hA h_log_hyp_334 ih)

private def wittSubspaceDef_926 (A : Fin r → MvPolynomial (Fin r) R) (m : ℕ) (i : Fin r) :
    MvPolynomial (Fin r) R :=
  (∑ n ∈ Finset.range m, defect A ^ n) (X i)

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_22 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ polynomial_rings_eq_lem_76 R r 1) (h_log_hyp_334 : ∀ j, A j - X j ∈ polynomial_rings_eq_lem_76 R r 2) (m : ℕ)
    (i : Fin r) : wittSubspaceDef_926 A m i ∈ polynomial_rings_eq_lem_76 R r 1 := by
  rw [wittSubspaceDef_926, LinearMap.sum_apply]
  exact Ideal.sum_mem _ fun n _ =>
    mvpoly_poly_le_lem_254 (by omega) (polynomial_rings_mem_of_mvpoly_poly_lem_92 hA h_log_hyp_334 (mvpoly_poly_eq_zero_lem_192 i) n)

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_46 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ polynomial_rings_eq_lem_76 R r 1) (h_log_hyp_334 : ∀ j, A j - X j ∈ polynomial_rings_eq_lem_76 R r 2) (m : ℕ)
    (i : Fin r) : bind₁ A (wittSubspaceDef_926 A m i) - X i ∈ polynomial_rings_eq_lem_76 R r m := by
  have key := mul_neg_geom_sum (defect A) m
  rw [show (1 : Module.End R (MvPolynomial (Fin r) R)) - defect A = (bind₁ A).toLinearMap from
    sub_sub_cancel _ _] at key
  have h := LinearMap.congr_fun key (X i)
  simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply, LinearMap.sub_apply,
    Module.End.one_apply] at h
  rw [wittSubspaceDef_926, h, sub_sub_cancel_left]
  simpa using neg_mem (polynomial_rings_mem_of_mvpoly_poly_lem_92 hA h_log_hyp_334 (mvpoly_poly_mem_lem_42 (X i)) m)

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_134 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ polynomial_rings_eq_lem_76 R r 1) (h_log_hyp_334 : ∀ j, A j - X j ∈ polynomial_rings_eq_lem_76 R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ A (bind₁ (wittSubspaceDef_926 A m) y) - y ∈ polynomial_rings_eq_lem_76 R r m := by
  have h := polynomial_rings_mem_of_mvpoly_poly_lem_70 (A := fun i => bind₁ A (wittSubspaceDef_926 A m i)) (B := X)
    (polynomial_rings_mem_of_mvpoly_poly_lem_46 hA h_log_hyp_334 m) y
  rwa [bind₁_X_left, AlgHom.id_apply, ← bind₁_bind₁] at h

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_74 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ polynomial_rings_eq_lem_76 R r 1) (h_log_hyp_334 : ∀ j, A j - X j ∈ polynomial_rings_eq_lem_76 R r 2) {m : ℕ}
    {x : MvPolynomial (Fin r) R} (hx : bind₁ A x ∈ polynomial_rings_eq_lem_76 R r m) : x ∈ polynomial_rings_eq_lem_76 R r m := by
  suffices ∀ k ≤ m, x ∈ polynomial_rings_eq_lem_76 R r k from this m le_rfl
  intro k
  induction k with
  | zero => exact fun _ => mvpoly_poly_mem_lem_42 x
  | succ k ih =>
    intro hk
    have e : x = bind₁ A x - (bind₁ A x - x) := by ring
    rw [e]
    exact Ideal.sub_mem _ (mvpoly_poly_le_lem_254 hk hx)
      (polynomial_rings_mem_of_mvpoly_poly_lem_246 hA h_log_hyp_334 (ih (by omega)))

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_218 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ polynomial_rings_eq_lem_76 R r 1) (h_log_hyp_334 : ∀ j, A j - X j ∈ polynomial_rings_eq_lem_76 R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ (wittSubspaceDef_926 A m) (bind₁ A y) - y ∈ polynomial_rings_eq_lem_76 R r m := by
  refine polynomial_rings_mem_of_mvpoly_poly_lem_74 hA h_log_hyp_334 ?_
  rw [map_sub]
  exact polynomial_rings_mem_of_mvpoly_poly_lem_134 hA h_log_hyp_334 m (bind₁ A y)

private def wittSubspaceDef_454 (i₁ : Fin r) (a : Fin r → R) (j : Fin r) : MvPolynomial (Fin r) R :=
  X j - C (a j) * X i₁

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_480 {i₁ : Fin r} {a : Fin r → R} (ha : a i₁ = 0)
    (η : MvPolynomial (Fin r) R) : bind₁ (wittSubspaceDef_454 i₁ a) (bind₁ (wittSubspaceDef_454 i₁ (-a)) η) = η := by
  rw [bind₁_bind₁]
  have e : (fun i => bind₁ (wittSubspaceDef_454 i₁ a) (wittSubspaceDef_454 i₁ (-a) i)) = X := by
    funext i
    simp only [wittSubspaceDef_454, map_sub, map_mul, bind₁_X_right, bind₁_C_right, Pi.neg_apply, ha,
      map_zero, zero_mul, sub_zero, map_neg]
    ring
  rw [e, bind₁_X_left, AlgHom.id_apply]

private lemma polynomial_rings_mem_lem_518 (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    wittSubspaceDef_454 i₁ a j ∈ polynomial_rings_eq_lem_76 R r 1 :=
  Ideal.sub_mem _ (mvpoly_poly_eq_zero_lem_192 j) (Ideal.mul_mem_left _ _ (mvpoly_poly_eq_zero_lem_192 i₁))

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_1184 (i₁ : Fin r) (a : Fin r → R) (h : Fin r → MvPolynomial (Fin r) R)
    (η : MvPolynomial (Fin r) R) :
    aeval (mvpolyPolyMvpolyDef_194 i₁ a h) η = bind₁ (wittSubspaceDef_454 i₁ a) (bind₁ (fun i => X i + h i) η) := by
  rw [aeval_eq_bind₁, bind₁_bind₁]
  rfl

theorem mvpoly_poly_eq_lem_498 : MvpolyPolyStruct324 := by
  intro R _ r m i₁ a h ha hh
  set F : Fin r → MvPolynomial (Fin r) R := fun i => X i + h i with hF
  have h2 : ∀ i, h i ∈ polynomial_rings_eq_lem_76 R r 2 := fun i => by simpa using matrix_linear_iff_of_mvpoly_poly_lem_24.1 (hh i)
  have h_mem_hyp_3392 : ∀ i, F i - X i ∈ polynomial_rings_eq_lem_76 R r 2 := fun i => by simpa [hF] using h2 i
  have val_fld_1424 : ∀ i, F i ∈ polynomial_rings_eq_lem_76 R r 1 := fun i =>
    Ideal.add_mem _ (mvpoly_poly_eq_zero_lem_192 i) (mvpoly_poly_le_lem_254 (by omega) (h2 i))
  have hΨ := polynomial_rings_mem_of_mvpoly_poly_lem_22 val_fld_1424 h_mem_hyp_3392 m
  refine ⟨fun i => bind₁ (wittSubspaceDef_926 F m) (wittSubspaceDef_454 i₁ (-a) i), ⟨fun i => ⟨?_, ?_⟩, fun η => ⟨?_, ?_⟩⟩⟩
  · exact artin_galois_eq_zero_of_mvpoly_poly_lem_104 (polynomial_rings_mem_of_mvpoly_poly_lem_152 hΨ (polynomial_rings_mem_lem_518 i₁ (-a) i))
  · exact artin_galois_eq_zero_of_mvpoly_poly_lem_104 (polynomial_rings_mem_of_mvpoly_poly_lem_152 (polynomial_rings_mem_lem_518 i₁ a) (val_fld_1424 i))
  · have e := polynomial_rings_eq_of_mvpoly_poly_lem_480 (i₁ := i₁) (a := -a) (by simp [ha]) (bind₁ F η)
    rw [neg_neg] at e
    rw [matrix_linear_iff_of_mvpoly_poly_lem_24, polynomial_rings_eq_of_mvpoly_poly_lem_1184, aeval_eq_bind₁, ← bind₁_bind₁, ← hF, e]
    exact polynomial_rings_mem_of_mvpoly_poly_lem_218 val_fld_1424 h_mem_hyp_3392 m η
  · have key := polynomial_rings_mem_of_mvpoly_poly_lem_152 (polynomial_rings_mem_lem_518 i₁ a)
      (polynomial_rings_mem_of_mvpoly_poly_lem_134 val_fld_1424 h_mem_hyp_3392 m (bind₁ (wittSubspaceDef_454 i₁ (-a)) η))
    rw [map_sub, polynomial_rings_eq_of_mvpoly_poly_lem_480 ha] at key
    rw [matrix_linear_iff_of_mvpoly_poly_lem_24, polynomial_rings_eq_of_mvpoly_poly_lem_1184, aeval_eq_bind₁, ← bind₁_bind₁, ← hF]
    exact key

end Arithmetic2.AllDegreesForm
