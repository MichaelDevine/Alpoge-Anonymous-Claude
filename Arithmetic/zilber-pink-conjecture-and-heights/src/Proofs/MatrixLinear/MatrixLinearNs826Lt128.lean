import Mathlib

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs826
open Matrix Complex Module

def val_lt_lem_128 {m n : Type} (A : Matrix m n ℂ) : Matrix m n ℂ := A.map (starRingEnd ℂ)

section
variable {l m n : Type}
theorem matrix_zmod_eq_lem_36 (A B : Matrix m n ℂ) : val_lt_lem_128 (A + B) = val_lt_lem_128 A + val_lt_lem_128 B := by ext; simp [val_lt_lem_128]
theorem artin_galois_iff_lem_398 (A B : Matrix m n ℂ) : val_lt_lem_128 (A - B) = val_lt_lem_128 A - val_lt_lem_128 B := by ext; simp [val_lt_lem_128]
theorem matrix_eq_zero_lem_246 : val_lt_lem_128 (0 : Matrix m n ℂ) = 0 := by ext; simp [val_lt_lem_128]
theorem artin_galois_mem_lem_802 (A : Matrix m n ℂ) : val_lt_lem_128 (val_lt_lem_128 A) = A := by ext; simp [val_lt_lem_128]
theorem matrix_eq_lem_1704 (t : ℂ) (A : Matrix m n ℂ) : val_lt_lem_128 (t • A) = (starRingEnd ℂ t) • val_lt_lem_128 A := by ext; simp [val_lt_lem_128]
theorem matrix_eq_lem_2024 (t : ℝ) (A : Matrix m n ℂ) : val_lt_lem_128 ((t * I) • A) = -(t * I) • val_lt_lem_128 A := by ext; simp [val_lt_lem_128]
theorem matrix_eq_lem_942 [Fintype m] (A : Matrix l m ℂ) (B : Matrix m n ℂ) : val_lt_lem_128 (A * B) = val_lt_lem_128 A * val_lt_lem_128 B := Matrix.map_mul

def IsPolynomialRingsExistsPred102 (K : Submodule ℂ (Matrix m n ℂ)) : Submodule ℂ (Matrix m n ℂ) where
  carrier := {A | val_lt_lem_128 A ∈ K}
  add_mem' a b := by rw [Set.mem_setOf_eq, matrix_zmod_eq_lem_36]; exact add_mem a b
  zero_mem' := by rw [Set.mem_setOf_eq, matrix_eq_zero_lem_246]; exact zero_mem K
  smul_mem' t A a := by rw [Set.mem_setOf_eq, matrix_eq_lem_1704]; exact K.smul_mem _ a

theorem finrank_eq_of_submodule_matrix_lem_2 (K : Submodule ℂ (Matrix m n ℂ)) : finrank ℂ (IsPolynomialRingsExistsPred102 K) = finrank ℂ K := by
  let e : IsPolynomialRingsExistsPred102 K ≃+ K :=
    { toFun := fun A => ⟨val_lt_lem_128 A.1, A.2⟩
      invFun := fun A => ⟨val_lt_lem_128 A.1, show val_lt_lem_128 (val_lt_lem_128 A.1) ∈ K by rw [artin_galois_mem_lem_802]; exact A.2⟩
      left_inv := fun A => Subtype.ext (artin_galois_mem_lem_802 _)
      right_inv := fun A => Subtype.ext (artin_galois_mem_lem_802 _)
      map_add' := fun A B => Subtype.ext (matrix_zmod_eq_lem_36 _ _) }
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (starRingEnd ℂ) e
    (starRingEnd_self_apply (R := ℂ) |> Function.Involutive.bijective) fun t A => Subtype.ext (matrix_eq_lem_1704 _ _))
end

def ad {n : Type} [Fintype n] [DecidableEq n] (J : Matrix n n ℂ) : End ℂ (Matrix n n ℂ) :=
  LinearMap.mulLeft ℂ J - LinearMap.mulRight ℂ J

theorem core_arithmetic_eq_lem_188 {n : Type} [Fintype n] [DecidableEq n] (J A : Matrix n n ℂ) : ad J A = J * A - A * J := rfl

theorem matrix_linear_eq_of_matrix_lem_820 {n : Type} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ} (h : J * J = -1) (A : Matrix n n ℂ) :
    ad J (ad J (ad J A)) = (-4 : ℂ) • ad J A := by
  have : (-4 : ℂ) • ad J A = -(ad J A + ad J A + ad J A + ad J A) := by module
  rw [this]
  simp only [core_arithmetic_eq_lem_188]
  linear_combination (norm := noncomm_ring) h * (J * A) - 3 * (h * (A * J)) + 3 * ((J * A) * h) - (A * J) * h

theorem witt_subspace_prop_lem_2 {V : Type} [AddCommGroup V] [Module ℂ V] {t : ℂ} {x : V} (ht : t ≠ 0) (h : t • x = 0) : x = 0 :=
  (smul_eq_zero.1 h).resolve_left ht

theorem finrank_eq_of_submodule_lem_34 {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (s t : Submodule ℂ V)
    (h : ∀ A ∈ s, A ∈ t → A = 0) : finrank ℂ ↥(s ⊔ t) = finrank ℂ s + finrank ℂ t := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, (Submodule.disjoint_def.2 h).eq_bot, finrank_bot, add_zero]

variable {n m r : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

structure CoreArithmeticNs104 (n m r : Type) [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] where
  el : (ℂ × Matrix m m ℂ × Matrix m r ℂ × Matrix r r ℂ) →ₗ[ℂ] Matrix n n ℂ
  matrixLinearDef_962 : Matrix m r ℂ →ₗ[ℂ] Matrix m r ℂ →ₗ[ℂ] Matrix r r ℂ
  sp : Submodule ℂ (Matrix m m ℂ)
  h : Submodule ℂ (Matrix n n ℂ)
  alt : ∀ p, matrixLinearDef_962 p p = 0
  inj : ∀ c a b S, el (c, a, b, S) = 0 → a = 0 ∧ b = 0 ∧ S = 0
  matrix_linear_le_of_matrix_lem_2 : ∀ c a b S c' a' b' S', a ∈ sp → a' ∈ sp → ad (el (c, a, b, S)) (el (c', a', b', S')) =
    el (0, ad a a', a * b' - a' * b + c' • b - c • b', matrixLinearDef_962 b b' + (2 * c') • S - (2 * c) • S')
  conj : ∀ c a b S, val_lt_lem_128 (el (c, a, b, S)) = el (starRingEnd ℂ c, val_lt_lem_128 a, val_lt_lem_128 b, val_lt_lem_128 S)
  prop_fld_1160 : ∀ a ∈ sp, ∀ a' ∈ sp, ad a a' ∈ sp
  par : ∀ A ∈ h, ∃ c a b S, a ∈ sp ∧ A = el (c, a, b, S)
  hb : ∀ A ∈ h, ∀ B ∈ h, ad A B ∈ h
  hc : ∀ A ∈ h, val_lt_lem_128 A ∈ h

namespace CoreArithmeticNs104
variable (X : CoreArithmeticNs104 n m r)

structure MatrixLinearNs2362 (J : Matrix n n ℂ) (j : Matrix m m ℂ) (x : Matrix m r ℂ) (y : Matrix r r ℂ) : Prop where
  eq : J = X.el (I, j, x, y)
  sq : J * J = -1
  tendsto_norm_eq_lem_4 : j * j = -1
  re : val_lt_lem_128 j = j
  sp : j ∈ X.sp
  ev : j * x = -I • x

def CoreArithmeticNs98 (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.h ⊓ LinearMap.ker (ad J * ad J - (2 * I) • ad J)
def CoreArithmeticNs124 (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.h ⊓ LinearMap.ker (ad J - (2 * I) • 1)
def WittSubspaceWeightNs10 : Submodule ℂ (Matrix n n ℂ) :=
  X.h ⊓ LinearMap.range (X.el ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _)
def ArtinGaloisNs32 : Submodule ℂ (Matrix n n ℂ) :=
  X.h ⊓ LinearMap.range (X.el ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _)
def CombinatoricsGraphNs6 (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.CoreArithmeticNs98 J ⊔ X.WittSubspaceWeightNs10 ⊔ IsPolynomialRingsExistsPred102 (X.CoreArithmeticNs124 J)
def MatrixLinearNs2 (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.CoreArithmeticNs98 J ⊓ X.WittSubspaceWeightNs10 ⊔ X.ArtinGaloisNs32 ⊔ IsPolynomialRingsExistsPred102 (X.CoreArithmeticNs98 J ⊓ X.WittSubspaceWeightNs10)

variable {X} {J : Matrix n n ℂ} {j : Matrix m m ℂ} {x : Matrix m r ℂ} {y : Matrix r r ℂ}

theorem matrix_iff_lem_98 {A : Matrix n n ℂ} : A ∈ X.CoreArithmeticNs98 J ↔ A ∈ X.h ∧ ad J (ad J A) - (2 * I) • ad J A = 0 := Iff.rfl
theorem matrix_iff_lem_86 {A : Matrix n n ℂ} : A ∈ X.CoreArithmeticNs124 J ↔ A ∈ X.h ∧ ad J A - (2 * I) • A = 0 := Iff.rfl
theorem matrix_iff_lem_150 {A : Matrix n n ℂ} : A ∈ X.WittSubspaceWeightNs10 ↔ A ∈ X.h ∧ ∃ b S, X.el (0, 0, b, S) = A :=
  and_congr_right fun _ => ⟨fun ⟨p, e⟩ => ⟨p.1, p.2, e⟩, fun ⟨b, S, e⟩ => ⟨(b, S), e⟩⟩
theorem matrix_iff_lem_36 {A : Matrix n n ℂ} : A ∈ X.ArtinGaloisNs32 ↔ A ∈ X.h ∧ ∃ S, X.el (0, 0, 0, S) = A := Iff.rfl

theorem inj' {c c' : ℂ} {a a' : Matrix m m ℂ} {b b' : Matrix m r ℂ} {S S' : Matrix r r ℂ}
    (e : X.el (c, a, b, S) = X.el (c', a', b', S')) : a = a' ∧ b = b' ∧ S = S' := by
  rw [← sub_eq_zero, ← map_sub] at e
  simpa only [sub_eq_zero] using X.inj _ _ _ _ e

theorem MatrixLinearNs2362.D (P : X.MatrixLinearNs2362 J j x y) (c : ℂ) {a : Matrix m m ℂ} (ha : a ∈ X.sp) (b : Matrix m r ℂ) (S : Matrix r r ℂ) :
    ∃ b' S', ad J (X.el (c, a, b, S)) = X.el (0, ad j a, b', S') := ⟨_, _, by rw [P.eq, X.matrix_linear_le_of_matrix_lem_2 _ _ _ _ _ _ _ _ P.sp ha]⟩

theorem MatrixLinearNs2362.MatrixLinearNs96 (P : X.MatrixLinearNs2362 J j x y) (b : Matrix m r ℂ) (S : Matrix r r ℂ) :
    ad J (X.el (0, 0, b, S)) = X.el (0, 0, j * b - I • b, X.matrixLinearDef_962 x b - (2 * I) • S) := by
  rw [P.eq, X.matrix_linear_le_of_matrix_lem_2 _ _ _ _ _ _ _ _ P.sp (zero_mem _)]
  simp

theorem MatrixLinearNs2362.combinatoricsGraphDef_306 (P : X.MatrixLinearNs2362 J j x y) (b : Matrix m r ℂ) : j * (j * b) = -b := by
  rw [← Matrix.mul_assoc, P.tendsto_norm_eq_lem_4, Matrix.neg_mul, Matrix.one_mul]

theorem MatrixLinearNs2362.cont_eq_lem_42 (P : X.MatrixLinearNs2362 J j x y) (a : Matrix m m ℂ) : val_lt_lem_128 (ad j a) = ad j (val_lt_lem_128 a) := by
  rw [core_arithmetic_eq_lem_188, artin_galois_iff_lem_398, matrix_eq_lem_942, matrix_eq_lem_942, P.re, core_arithmetic_eq_lem_188]

theorem MatrixLinearNs2362.tensorLiouvilleDef_20 (P : X.MatrixLinearNs2362 J j x y) {c : ℂ} {a : Matrix m m ℂ} (ha : a ∈ X.sp) {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : X.el (c, a, b, S) ∈ X.CoreArithmeticNs98 J) : ad j (ad j a) - (2 * I) • ad j a = 0 := by
  have := (matrix_iff_lem_98.1 h).2
  obtain ⟨mvpoly_poly_eq_lem_1986, S1, e1⟩ := P.D c ha b S
  obtain ⟨polynomial_rings_eq_lem_4406, CoreArithmeticNs2740, e2⟩ := P.D 0 (X.prop_fld_1160 _ P.sp _ ha) mvpoly_poly_eq_lem_1986 S1
  rw [e1, e2, ← map_smul, ← map_sub] at this
  exact (X.inj _ _ _ _ this).1

theorem MatrixLinearNs2362.submoduleAbsDef_2 (P : X.MatrixLinearNs2362 J j x y) {A : Matrix n n ℂ} (h : A ∈ IsPolynomialRingsExistsPred102 (X.CoreArithmeticNs124 J)) :
    A ∈ X.h ∧ ∃ a b S, A = X.el (0, a, b, S) ∧ ad j a = -(2 * I) • a ∧ (a = 0 → A = 0) := by
  obtain ⟨h1, h2⟩ := matrix_iff_lem_86.1 h
  refine ⟨artin_galois_mem_lem_802 A ▸ X.hc _ h1, ?_⟩
  obtain ⟨c, a, b, S, ha, e⟩ := X.par _ h1
  obtain ⟨mvpoly_poly_eq_lem_1986, S1, e1⟩ := P.D c ha b S
  have h3 := h2
  rw [e, e1, sub_eq_zero, ← map_smul] at h3
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := inj' h3
  have i0 : (2 * I : ℂ) ≠ 0 := by simp
  have e2 : val_lt_lem_128 A = X.el (0, a, b, S) := by
    refine sub_eq_zero.1 (witt_subspace_prop_lem_2 i0 ?_)
    rw [smul_sub, e, ← map_smul, ← h3, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, ← map_smul]
    simp
  refine ⟨val_lt_lem_128 a, val_lt_lem_128 b, val_lt_lem_128 S, by rw [← artin_galois_mem_lem_802 A, e2, X.conj, map_zero], ?_, fun a0 => ?_⟩
  · rw [← P.cont_eq_lem_42, linear_recurrence_eq_lem_486]
    simpa using matrix_eq_lem_2024 2 a
  · have a1 : a = 0 := by rw [← artin_galois_mem_lem_802 a, a0, matrix_eq_zero_lem_246]
    rw [e2, a1, P.MatrixLinearNs96, ← map_smul, ← map_sub] at h2
    obtain ⟨-, l1, sqrtNormIntegralDef⟩ := X.inj _ _ _ _ h2
    have h_eq_hyp_8362 : j * b = (3 * I) • b := by
      have : j * b - I • b - (2 * I) • b = 0 := l1
      linear_combination (norm := module) this
    have matrix_linear_eq_lem_4104 : b = 0 := by
      have := P.combinatoricsGraphDef_306 b
      rw [h_eq_hyp_8362, Matrix.mul_smul, h_eq_hyp_8362] at this
      exact witt_subspace_prop_lem_2 (t := 8) (by norm_num) (by linear_combination (norm := module) (9 * I_mul_I) • b - this)
    have h_eq_hyp_5744 : X.matrixLinearDef_962 x b - (2 * I) • S - (2 * I) • S = 0 := sqrtNormIntegralDef
    rw [matrix_linear_eq_lem_4104, map_zero] at h_eq_hyp_5744
    have S0 : S = 0 := witt_subspace_prop_lem_2 (t := 4 * I) (by simp) (by linear_combination (norm := module) -h_eq_hyp_5744)
    rw [← artin_galois_mem_lem_802 A, e2, a1, matrix_linear_eq_lem_4104, S0, show X.el (0, 0, 0, 0) = 0 from map_zero _, matrix_eq_zero_lem_246]

theorem MatrixLinearNs2362.matrix_eq_zero_lem_4 (P : X.MatrixLinearNs2362 J j x y) {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : ad J (ad J (X.el (0, 0, b, S))) - (2 * I) • ad J (X.el (0, 0, b, S)) = 0) :
    j * b = I • b ∧ X.matrixLinearDef_962 x b = (2 * I) • S := by
  rw [P.MatrixLinearNs96, P.MatrixLinearNs96, ← map_smul, ← map_sub] at h
  obtain ⟨-, l1, sqrtNormIntegralDef⟩ := X.inj _ _ _ _ h
  have h_eq_hyp_8362 : j * (j * b - I • b) - I • (j * b - I • b) - (2 * I) • (j * b - I • b) = 0 := l1
  have h_eq_hyp_5744 : X.matrixLinearDef_962 x (j * b - I • b) - (2 * I) • (X.matrixLinearDef_962 x b - (2 * I) • S) -
    (2 * I) • (X.matrixLinearDef_962 x b - (2 * I) • S) = 0 := sqrtNormIntegralDef
  rw [Matrix.mul_sub, Matrix.mul_smul, P.combinatoricsGraphDef_306] at h_eq_hyp_8362
  have k : j * b - I • b = 0 :=
    witt_subspace_prop_lem_2 (t := 4 * I) (by simp) (by linear_combination (norm := module) -h_eq_hyp_8362 - I_mul_I • b)
  rw [k, map_zero] at h_eq_hyp_5744
  exact ⟨sub_eq_zero.1 k, sub_eq_zero.1 (witt_subspace_prop_lem_2 (t := 4 * I) (by simp)
    (by linear_combination (norm := module) -h_eq_hyp_5744))⟩

theorem matrix_linear_eq_zero_of_det_lem {a : Matrix m m ℂ} (h1 : ad j (ad j a) - (2 * I) • ad j a = 0) (h2 : ad j a = -(2 * I) • a) : a = 0 := by
  rw [h2, map_smul, h2] at h1
  exact witt_subspace_prop_lem_2 (t := 8) (by norm_num) (by linear_combination (norm := module) (8 * I_mul_I) • a - h1)

theorem MatrixLinearNs2362.matrix_linear_exists_lem_22 (P : X.MatrixLinearNs2362 J j x y) {c : ℂ} {a : Matrix m m ℂ} {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : X.el (c, a, b, S) ∈ X.CoreArithmeticNs98 J ⊔ X.WittSubspaceWeightNs10) :
    ad j (ad j a) - (2 * I) • ad j a = 0 ∧ ∃ b' S', X.el (c, a, b', S') ∈ X.CoreArithmeticNs98 J := by
  obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 h
  obtain ⟨-, mvpoly_poly_eq_lem_1986, S1, rfl⟩ := matrix_iff_lem_150.1 hq
  have e1 : p = X.el (c, a, b - mvpoly_poly_eq_lem_1986, S - S1) := by
    rw [eq_sub_of_add_eq e, ← map_sub]
    simp
  obtain ⟨c2, a2, polynomial_rings_eq_lem_4406, CoreArithmeticNs2740, ha, e2⟩ := X.par p hp.1
  have := (inj' (e1.symm.trans e2)).1
  subst this
  exact ⟨P.tensorLiouvilleDef_20 ha (e2 ▸ hp), _, _, e1 ▸ hp⟩

theorem MatrixLinearNs2362.finrank_le_lem_120 (P : X.MatrixLinearNs2362 J j x y) : X.CombinatoricsGraphNs6 J ≤ X.h ∧ finrank ℂ (X.CombinatoricsGraphNs6 J) + finrank ℂ ↥(X.CoreArithmeticNs98 J ⊓ X.WittSubspaceWeightNs10) =
    finrank ℂ (X.CoreArithmeticNs98 J) + finrank ℂ X.WittSubspaceWeightNs10 + finrank ℂ (X.CoreArithmeticNs124 J) := by
  refine ⟨sup_le (sup_le inf_le_left inf_le_left) fun A h => (P.submoduleAbsDef_2 h).1, ?_⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (X.CoreArithmeticNs98 J) X.WittSubspaceWeightNs10
  have h2 := finrank_eq_of_submodule_lem_34 (X.CoreArithmeticNs98 J ⊔ X.WittSubspaceWeightNs10) (IsPolynomialRingsExistsPred102 (X.CoreArithmeticNs124 J)) (by
    intro A a b
    obtain ⟨-, a', b', S', rfl, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := P.submoduleAbsDef_2 b
    exact linear_recurrence_eq_lem_500 (matrix_linear_eq_zero_of_det_lem (P.matrix_linear_exists_lem_22 a).1 linear_recurrence_eq_lem_486))
  rw [finrank_eq_of_submodule_matrix_lem_2] at h2
  unfold CombinatoricsGraphNs6
  omega

theorem MatrixLinearNs2362.polynomial_rings_lt_of_ideal_prime_lem_2 (P : X.MatrixLinearNs2362 J j x y) : X.MatrixLinearNs2 J ≤ X.WittSubspaceWeightNs10 ∧ finrank ℂ (X.MatrixLinearNs2 J) =
    2 * finrank ℂ ↥(X.CoreArithmeticNs98 J ⊓ X.WittSubspaceWeightNs10) + finrank ℂ X.ArtinGaloisNs32 := by
  have z : ∀ S, X.el (0, 0, 0, S) ∈ X.CoreArithmeticNs98 J → X.el (0, 0, 0, S) = 0 := fun S h => by
    have := (P.matrix_eq_zero_lem_4 h.2).2
    rw [map_zero] at this
    rw [witt_subspace_prop_lem_2 (by simp) this.symm]
    exact map_zero _
  refine ⟨sup_le (sup_le inf_le_right fun A ⟨a, S, e⟩ => matrix_iff_lem_150.2 ⟨a, 0, S, e⟩) fun A h => ?_, ?_⟩
  · obtain ⟨a, b, S, e⟩ := matrix_iff_lem_150.1 h.2
    exact matrix_iff_lem_150.2 ⟨artin_galois_mem_lem_802 A ▸ X.hc _ a, val_lt_lem_128 b, val_lt_lem_128 S, by rw [← artin_galois_mem_lem_802 A, ← e, X.conj, map_zero, matrix_eq_zero_lem_246]⟩
  have h1 := finrank_eq_of_submodule_lem_34 (X.CoreArithmeticNs98 J ⊓ X.WittSubspaceWeightNs10) X.ArtinGaloisNs32 (by
    rintro _ a ⟨-, S, rfl⟩
    exact z S a.1)
  have h2 := finrank_eq_of_submodule_lem_34 (X.CoreArithmeticNs98 J ⊓ X.WittSubspaceWeightNs10 ⊔ X.ArtinGaloisNs32) (IsPolynomialRingsExistsPred102 (X.CoreArithmeticNs98 J ⊓ X.WittSubspaceWeightNs10)) (by
    intro A a b
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 a
    obtain ⟨-, mvpoly_poly_eq_lem_1986, S1, rfl⟩ := matrix_iff_lem_150.1 hp.2
    obtain ⟨-, CoreArithmeticNs2740, rfl⟩ := matrix_iff_lem_36.1 hq
    have b' : val_lt_lem_128 (X.el (0, 0, mvpoly_poly_eq_lem_1986, S1) + X.el (0, 0, 0, CoreArithmeticNs2740)) ∈ X.CoreArithmeticNs98 J := b.1
    have e : val_lt_lem_128 (X.el (0, 0, mvpoly_poly_eq_lem_1986, S1) + X.el (0, 0, 0, CoreArithmeticNs2740)) = X.el (0, 0, val_lt_lem_128 mvpoly_poly_eq_lem_1986, val_lt_lem_128 (S1 + CoreArithmeticNs2740)) := by
      rw [← map_add]
      simp only [Prod.mk_add_mk, add_zero, X.conj, map_zero, matrix_eq_zero_lem_246]
    rw [e] at b'
    have linear_recurrence_eq_lem_486 := congrArg val_lt_lem_128 (P.matrix_eq_zero_lem_4 hp.1.2).1
    rw [matrix_eq_lem_942, P.re, matrix_eq_lem_1704, conj_I, (P.matrix_eq_zero_lem_4 b'.2).1] at linear_recurrence_eq_lem_486
    have linear_recurrence_eq_lem_500 : val_lt_lem_128 mvpoly_poly_eq_lem_1986 = 0 := witt_subspace_prop_lem_2 (t := 2 * I) (by simp) (by linear_combination (norm := module) linear_recurrence_eq_lem_486)
    rw [linear_recurrence_eq_lem_500] at b' e
    rw [← artin_galois_mem_lem_802 (_ + _), e, z _ b', matrix_eq_zero_lem_246])
  rw [finrank_eq_of_submodule_matrix_lem_2] at h2
  unfold MatrixLinearNs2
  omega

theorem MatrixLinearNs2362.coreArithmeticDef_8 (P : X.MatrixLinearNs2362 J j x y) (matrix_eq_zero_lem_168 : J ∈ X.h) : X.h ≤ X.CombinatoricsGraphNs6 J ∧ X.WittSubspaceWeightNs10 ≤ X.MatrixLinearNs2 J := by
  have hm : ∀ (t : ℂ), ∀ A ∈ X.h, (8 : ℂ)⁻¹ • (ad J (ad J A) - t • ad J A) ∈ X.h := fun t A h =>
    X.h.smul_mem _ (sub_mem (X.hb _ matrix_eq_zero_lem_168 _ (X.hb _ matrix_eq_zero_lem_168 _ h)) (X.h.smul_mem _ (X.hb _ matrix_eq_zero_lem_168 _ h)))
  have linear_recurrence_eq_lem_476 : ∀ A ∈ X.h, A + (8 : ℂ)⁻¹ • (ad J (ad J A) - (2 * I) • ad J A) ∈ X.CoreArithmeticNs98 J := fun A h =>
    matrix_iff_lem_98.2 ⟨add_mem h (hm _ A h), by
      simp only [map_add, map_smul, map_sub, matrix_linear_eq_of_matrix_lem_820 P.sq]
      linear_combination (norm := module) ((2 : ℂ)⁻¹ * I_mul_I) • ad J (ad J A)⟩
  have linear_recurrence_eq_lem_486 : ∀ A ∈ X.h, (8 : ℂ)⁻¹ • (ad J (ad J A) - -(2 * I) • ad J A) ∈ X.CoreArithmeticNs124 J := fun A h =>
    matrix_iff_lem_86.2 ⟨hm _ A h, by
      simp only [map_smul, map_sub, matrix_linear_eq_of_matrix_lem_820 P.sq]
      linear_combination (norm := module) -(((2 : ℂ)⁻¹ * I_mul_I) • ad J A)⟩
  have sh : ∀ (t : ℂ) c a b S, a ∈ X.sp → ∃ b' S', (8 : ℂ)⁻¹ • (ad J (ad J (X.el (c, a, b, S))) -
      t • ad J (X.el (c, a, b, S))) = X.el (0, (8 : ℂ)⁻¹ • (ad j (ad j a) - t • ad j a), b', S') := by
    intro t c a b S ha
    obtain ⟨mvpoly_poly_eq_lem_1986, S1, e1⟩ := P.D c ha b S
    obtain ⟨polynomial_rings_eq_lem_4406, CoreArithmeticNs2740, e2⟩ := P.D 0 (X.prop_fld_1160 _ P.sp _ ha) mvpoly_poly_eq_lem_1986 S1
    refine ⟨(8 : ℂ)⁻¹ • (polynomial_rings_eq_lem_4406 - t • mvpoly_poly_eq_lem_1986), (8 : ℂ)⁻¹ • (CoreArithmeticNs2740 - t • S1), ?_⟩
    rw [e1, e2, ← map_smul, ← map_sub, ← map_smul]
    simp
  have linear_recurrence_exists_of_matrix_lem_4 : ∀ b S, ∃ S', (8 : ℂ)⁻¹ • (ad J (ad J (X.el (0, 0, b, S))) - (2 * I) • ad J (X.el (0, 0, b, S))) =
      X.el (0, 0, -(2⁻¹ * I) • (j * b - I • b), S') := by
    intro b S
    rw [P.MatrixLinearNs96, P.MatrixLinearNs96, ← map_smul, ← map_sub, ← map_smul]
    refine ⟨_, congrArg X.el (Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext ?_ rfl)))⟩
    show (8 : ℂ)⁻¹ • (j * (j * b - I • b) - I • (j * b - I • b) - (2 * I) • (j * b - I • b)) = _
    rw [Matrix.mul_sub, Matrix.mul_smul, P.combinatoricsGraphDef_306]
    linear_combination (norm := module) -(((8 : ℂ)⁻¹ * I_mul_I) • b)
  refine ⟨fun A h => ?_, fun A h => ?_⟩
  · obtain ⟨c, a, b, S, ha, e⟩ := X.par A h
    obtain ⟨c', a', b', S', ha', e'⟩ := X.par _ (X.hc A h)
    have matrix_linear_eq_lem_9940 : val_lt_lem_128 a' = a := by
      have := congrArg val_lt_lem_128 e'
      rw [artin_galois_mem_lem_802, e, X.conj] at this
      exact (inj' this).1.symm
    obtain ⟨mvpoly_poly_eq_lem_1986, S1, e1⟩ := sh (2 * I) c a b S ha
    obtain ⟨polynomial_rings_eq_lem_4406, CoreArithmeticNs2740, e2⟩ := sh (-(2 * I)) c' a' b' S' ha'
    rw [← e] at e1
    rw [← e'] at e2
    have m1 := linear_recurrence_eq_lem_476 A h
    have log_sum_prod_exists_lem := linear_recurrence_eq_lem_486 _ (X.hc A h)
    have abelian_heights_eq_lem_2914 := hm (2 * I) A h
    rw [e1] at m1 abelian_heights_eq_lem_2914
    rw [e2] at log_sum_prod_exists_lem
    have val_fld_1812 : val_lt_lem_128 _ ∈ IsPolynomialRingsExistsPred102 (X.CoreArithmeticNs124 J) := show val_lt_lem_128 (val_lt_lem_128 _) ∈ X.CoreArithmeticNs124 J by rw [artin_galois_mem_lem_802]; exact log_sum_prod_exists_lem
    have val_fld_5106 := sub_mem (X.hc _ log_sum_prod_exists_lem.1) abelian_heights_eq_lem_2914
    have val_fld_2816 := matrix_iff_lem_150.2 ⟨val_fld_5106, val_lt_lem_128 polynomial_rings_eq_lem_4406 - mvpoly_poly_eq_lem_1986, val_lt_lem_128 CoreArithmeticNs2740 - S1, by
      rw [X.conj, ← map_sub, matrix_eq_lem_1704, artin_galois_iff_lem_398, matrix_eq_lem_1704, P.cont_eq_lem_42, P.cont_eq_lem_42, matrix_linear_eq_lem_9940]
      simp [map_ofNat]⟩
    have := sub_mem (Submodule.mem_sup_left (T := IsPolynomialRingsExistsPred102 (X.CoreArithmeticNs124 J)) (Submodule.add_mem_sup m1 val_fld_2816))
      (Submodule.mem_sup_right val_fld_1812)
    unfold CombinatoricsGraphNs6
    convert this using 1
    abel
  · obtain ⟨a, b, S, rfl⟩ := matrix_iff_lem_150.1 h
    have IsCoreArithmeticLePred110 : ∀ b S, X.el (0, 0, b, S) ∈ X.h → ∃ S', X.el (0, 0, -(2⁻¹ * I) • (j * b - I • b), S') ∈ X.h ∧
        X.el (0, 0, b, S) + X.el (0, 0, -(2⁻¹ * I) • (j * b - I • b), S') ∈ X.CoreArithmeticNs98 J ⊓ X.WittSubspaceWeightNs10 := by
      intro b S a
      obtain ⟨S', e⟩ := linear_recurrence_exists_of_matrix_lem_4 b S
      have m1 := hm (2 * I) _ a
      have log_sum_prod_exists_lem := linear_recurrence_eq_lem_476 _ a
      rw [e] at m1 log_sum_prod_exists_lem
      exact ⟨S', m1, log_sum_prod_exists_lem, add_mem (matrix_iff_lem_150.2 ⟨a, _, _, rfl⟩) (matrix_iff_lem_150.2 ⟨m1, _, _, rfl⟩)⟩
    obtain ⟨S1, m1, log_sum_prod_exists_lem⟩ := IsCoreArithmeticLePred110 b S a
    have abelian_heights_eq_lem_2914 := X.hc _ m1
    have e0 := X.conj 0 0 (-(2⁻¹ * I) • (j * b - I • b)) S1
    rw [map_zero, matrix_eq_zero_lem_246] at e0
    obtain ⟨CoreArithmeticNs2740, val_fld_1812, val_fld_5106⟩ := IsCoreArithmeticLePred110 _ _ (e0 ▸ abelian_heights_eq_lem_2914)
    have e1 : j * val_lt_lem_128 (-(2⁻¹ * I) • (j * b - I • b)) - I • val_lt_lem_128 (-(2⁻¹ * I) • (j * b - I • b)) = 0 := by
      rw [matrix_eq_lem_1704, artin_galois_iff_lem_398, matrix_eq_lem_942, P.re, matrix_eq_lem_1704, conj_I, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, P.combinatoricsGraphDef_306]
      generalize starRingEnd ℂ _ = t
      linear_combination (norm := module) -((t * I_mul_I) • val_lt_lem_128 b)
    rw [e1, smul_zero] at val_fld_1812 val_fld_5106
    rw [← e0] at val_fld_5106
    have val_fld_2816 : val_lt_lem_128 _ ∈ IsPolynomialRingsExistsPred102 (X.CoreArithmeticNs98 J ⊓ X.WittSubspaceWeightNs10) := show val_lt_lem_128 (val_lt_lem_128 _) ∈ X.CoreArithmeticNs98 J ⊓ X.WittSubspaceWeightNs10 by rw [artin_galois_mem_lem_802]; exact val_fld_5106
    have val_fld_4138 : val_lt_lem_128 (X.el (0, 0, 0, CoreArithmeticNs2740)) ∈ X.ArtinGaloisNs32 :=
      matrix_iff_lem_36.2 ⟨X.hc _ val_fld_1812, val_lt_lem_128 CoreArithmeticNs2740, by rw [X.conj, map_zero, matrix_eq_zero_lem_246, matrix_eq_zero_lem_246]⟩
    have := sub_mem (Submodule.mem_sup_left (T := IsPolynomialRingsExistsPred102 (X.CoreArithmeticNs98 J ⊓ X.WittSubspaceWeightNs10)) (Submodule.add_mem_sup log_sum_prod_exists_lem val_fld_4138))
      (Submodule.mem_sup_right val_fld_2816)
    rw [matrix_zmod_eq_lem_36, artin_galois_mem_lem_802] at this
    unfold MatrixLinearNs2
    convert this using 1
    abel

theorem MatrixLinearNs2362.split (P : X.MatrixLinearNs2362 J j x y) (hf : X.h ≤ X.CombinatoricsGraphNs6 J) {c : ℂ} {a : Matrix m m ℂ} {b : Matrix m r ℂ}
    {S : Matrix r r ℂ} (h : X.el (c, a, b, S) ∈ X.h) : ∃ z mvpoly_poly_eq_lem_1986 S1 polynomial_rings_eq_lem_4406 CoreArithmeticNs2740, X.el (0, z, mvpoly_poly_eq_lem_1986, S1) ∈ X.h ∧
      ad j z = -(2 * I) • z ∧ ad j (ad j (a - z)) - (2 * I) • ad j (a - z) = 0 ∧
      X.el (c, a - z, polynomial_rings_eq_lem_4406, CoreArithmeticNs2740) ∈ X.CoreArithmeticNs98 J := by
  obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 (hf h)
  obtain ⟨linear_recurrence_eq_lem_476, z, mvpoly_poly_eq_lem_1986, S1, rfl, linear_recurrence_eq_lem_486, -⟩ := P.submoduleAbsDef_2 hq
  have e1 : p = X.el (c, a - z, b - mvpoly_poly_eq_lem_1986, S - S1) := by
    rw [eq_sub_of_add_eq e, ← map_sub]
    simp
  obtain ⟨linear_recurrence_eq_lem_500, polynomial_rings_eq_lem_4406, CoreArithmeticNs2740, linear_recurrence_eq_lem_320⟩ := P.matrix_linear_exists_lem_22 (e1 ▸ hp)
  exact ⟨z, mvpoly_poly_eq_lem_1986, S1, polynomial_rings_eq_lem_4406, CoreArithmeticNs2740, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩

theorem MatrixLinearNs2362.norm (P : X.MatrixLinearNs2362 J j x y) (hf : X.h ≤ X.CombinatoricsGraphNs6 J) {c : ℂ} {a : Matrix m m ℂ} {b : Matrix m r ℂ}
    {S : Matrix r r ℂ} (h : X.el (c, a, b, S) ∈ X.h) : ∃ b' S', X.el (0, ad j a, b', S') ∈ X.h := by
  obtain ⟨z, mvpoly_poly_eq_lem_1986, S1, polynomial_rings_eq_lem_4406, CoreArithmeticNs2740, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := P.split hf h
  obtain ⟨z', polynomial_rings_eq_lem_3516, MatrixLinearNs2454, -, -, convexMeasureDef_642, l1, sqrtNormIntegralDef, -⟩ := P.split hf (X.conj _ _ _ _ ▸ X.hc _ linear_recurrence_eq_lem_320.1)
  have h_step_hyp_50664 := X.hc _ convexMeasureDef_642
  have h_eq_hyp_8362 := congrArg val_lt_lem_128 l1
  have h_eq_hyp_5744 := congrArg val_lt_lem_128 sqrtNormIntegralDef
  rw [X.conj, map_zero] at h_step_hyp_50664
  simp only [artin_galois_iff_lem_398, matrix_eq_lem_1704, P.cont_eq_lem_42, artin_galois_mem_lem_802, matrix_eq_zero_lem_246, map_neg, map_mul, conj_I, map_ofNat] at h_eq_hyp_8362 h_eq_hyp_5744
  simp only [map_sub, h_eq_hyp_8362, linear_recurrence_eq_lem_486, map_smul] at linear_recurrence_eq_lem_500 h_eq_hyp_5744
  have e : ad j a = (2 * I) • (val_lt_lem_128 z' - z) := sub_eq_zero.1 (witt_subspace_prop_lem_2 (t := 4 * I) (by simp)
    (by linear_combination (norm := module) h_eq_hyp_5744 - linear_recurrence_eq_lem_500))
  refine ⟨(2 * I) • (val_lt_lem_128 polynomial_rings_eq_lem_3516 - mvpoly_poly_eq_lem_1986), (2 * I) • (val_lt_lem_128 MatrixLinearNs2454 - S1), ?_⟩
  convert X.h.smul_mem (2 * I) (sub_mem h_step_hyp_50664 linear_recurrence_eq_lem_476) using 1
  rw [e, ← map_sub, ← map_smul]
  simp

theorem MatrixLinearNs2362.convex_measure_mem_lem_12 (P : X.MatrixLinearNs2362 J j x y) (hf : X.h ≤ X.CombinatoricsGraphNs6 J) {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : X.el (I, j, b, S) ∈ X.h) : J ∈ X.h := by
  obtain ⟨z, -, -, polynomial_rings_eq_lem_4406, CoreArithmeticNs2740, -, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := P.split hf h
  have combinatoricsGraphDef_306 : ad j j = 0 := sub_self _
  have z0 : z = 0 := matrix_linear_eq_zero_of_det_lem (by
    simp only [map_sub, combinatoricsGraphDef_306, map_zero] at linear_recurrence_eq_lem_500
    linear_combination (norm := module) -linear_recurrence_eq_lem_500) linear_recurrence_eq_lem_486
  rw [z0, sub_zero] at linear_recurrence_eq_lem_320
  obtain ⟨f, rfl⟩ : ∃ f, polynomial_rings_eq_lem_4406 = x - f := ⟨x - polynomial_rings_eq_lem_4406, by abel⟩
  have e : X.el (0, 0, f, y - CoreArithmeticNs2740) = J - X.el (I, j, x - f, CoreArithmeticNs2740) := by
    rw [P.eq, ← map_sub]
    simp
  obtain ⟨f1, f2⟩ := P.matrix_eq_zero_lem_4 (b := f) (S := y - CoreArithmeticNs2740) (by
    have CombinatoricsGraphNs80 : ad J J = 0 := sub_self _
    rw [e]
    simp only [map_sub, CombinatoricsGraphNs80, map_zero]
    linear_combination (norm := module) -(matrix_iff_lem_98.1 linear_recurrence_eq_lem_320).2)
  have x1 := congrArg val_lt_lem_128 P.ev
  have linear_recurrence_eq_lem_228 := congrArg val_lt_lem_128 f1
  simp only [matrix_eq_lem_942, P.re, matrix_eq_lem_1704, map_neg, conj_I] at x1 linear_recurrence_eq_lem_228
  have u1 := X.hb _ linear_recurrence_eq_lem_320.1 _ (X.hb _ linear_recurrence_eq_lem_320.1 _ (X.hc _ linear_recurrence_eq_lem_320.1))
  rw [X.conj, P.re, X.matrix_linear_le_of_matrix_lem_2 _ _ _ _ _ _ _ _ P.sp P.sp, combinatoricsGraphDef_306, X.matrix_linear_le_of_matrix_lem_2 _ _ _ _ _ _ _ _ P.sp (zero_mem _)] at u1
  obtain ⟨MatrixLinearNs2454, core_arithmetic_eq_lem_20322⟩ : ∃ MatrixLinearNs2454, X.el (0, 0, (4 : ℂ) • val_lt_lem_128 f, MatrixLinearNs2454) ∈ X.h := ⟨_, by
    convert u1 using 5
    · simp
    · simp only [artin_galois_iff_lem_398, conj_I, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, x1, linear_recurrence_eq_lem_228, f1, P.ev, Matrix.zero_mul]
      linear_combination (norm := module) (4 * I_mul_I) • val_lt_lem_128 f⟩
  obtain ⟨PolynomialRingsNs136, wittMvpolyPolyDef_84⟩ : ∃ PolynomialRingsNs136, X.el (0, 0, f, PolynomialRingsNs136) ∈ X.h := ⟨(4 : ℂ)⁻¹ • val_lt_lem_128 MatrixLinearNs2454, by
    convert X.h.smul_mem (4 : ℂ)⁻¹ (X.hc _ core_arithmetic_eq_lem_20322) using 1
    rw [X.conj, ← map_smul]
    simp [matrix_eq_lem_1704, artin_galois_mem_lem_802, matrix_eq_zero_lem_246, smul_smul, map_ofNat]⟩
  have u4 := X.h.smul_mem (-(2⁻¹ * I)) (X.hb _ linear_recurrence_eq_lem_320.1 _ wittMvpolyPolyDef_84)
  rw [X.matrix_linear_le_of_matrix_lem_2 _ _ _ _ _ _ _ _ P.sp (zero_mem _), ← map_smul] at u4
  convert add_mem (add_mem linear_recurrence_eq_lem_320.1 wittMvpolyPolyDef_84) u4 using 1
  rw [P.eq, ← map_add, ← map_add]
  refine congrArg X.el (Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp [f1]) ?_)))
  show y = CoreArithmeticNs2740 + PolynomialRingsNs136 + -(2⁻¹ * I) • (X.matrixLinearDef_962 (x - f) f + (2 * (0 : ℂ)) • CoreArithmeticNs2740 - (2 * I) • PolynomialRingsNs136)
  rw [map_sub, LinearMap.sub_apply, X.alt, f2]
  linear_combination (norm := module) I_mul_I • (y - CoreArithmeticNs2740 - PolynomialRingsNs136)

theorem MatrixLinearNs2362.val_mem_lem (P : X.MatrixLinearNs2362 J j x y) {J' : Matrix n n ℂ} {j' : Matrix m m ℂ} {x' : Matrix m r ℂ} {y' : Matrix r r ℂ}
    (P' : X.MatrixLinearNs2362 J' j' x' y') (matrix_eq_zero_lem_168 : J' ∈ X.h) :
    finrank ℂ (X.CoreArithmeticNs98 J) + finrank ℂ (X.CoreArithmeticNs124 J) ≤ finrank ℂ (X.CoreArithmeticNs98 J') + finrank ℂ (X.CoreArithmeticNs124 J') ∧
    (finrank ℂ (X.CoreArithmeticNs98 J') + finrank ℂ (X.CoreArithmeticNs124 J') ≤ finrank ℂ (X.CoreArithmeticNs98 J) + finrank ℂ (X.CoreArithmeticNs124 J) → X.h ≤ X.CombinatoricsGraphNs6 J) := by
  have a1 := Submodule.finrank_mono P.finrank_le_lem_120.1
  have a2 := Submodule.finrank_mono P.polynomial_rings_lt_of_ideal_prime_lem_2.1
  have mvpoly_poly_eq_lem_1986 := Submodule.finrank_mono (P'.coreArithmeticDef_8 matrix_eq_zero_lem_168).1
  have polynomial_rings_eq_lem_4406 := Submodule.finrank_mono (P'.coreArithmeticDef_8 matrix_eq_zero_lem_168).2
  have c1 := P.finrank_le_lem_120.2
  have c2 := P.polynomial_rings_lt_of_ideal_prime_lem_2.2
  have d1 := P'.finrank_le_lem_120.2
  have d2 := P'.polynomial_rings_lt_of_ideal_prime_lem_2.2
  exact ⟨by omega, fun h => (Submodule.eq_of_le_of_finrank_le P.finrank_le_lem_120.1 (by omega)).ge⟩

end CoreArithmeticNs104
end OptimalSubvarieties.MatrixLinearNs826
