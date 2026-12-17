import Mathlib

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_2962
open Matrix Complex Module

def aux_sym_4629 {m n : Type} (A : Matrix m n ℂ) : Matrix m n ℂ := A.map (starRingEnd ℂ)

section
variable {l m n : Type}
theorem eq_of_matrix_lem_505 (A B : Matrix m n ℂ) : aux_sym_4629 (A + B) = aux_sym_4629 A + aux_sym_4629 B := by ext; simp [aux_sym_4629]
theorem aux_lem_15953 (A B : Matrix m n ℂ) : aux_sym_4629 (A - B) = aux_sym_4629 A - aux_sym_4629 B := by ext; simp [aux_sym_4629]
theorem aux_lem_27051 : aux_sym_4629 (0 : Matrix m n ℂ) = 0 := by ext; simp [aux_sym_4629]
theorem aux_eq_lem_9440 (A : Matrix m n ℂ) : aux_sym_4629 (aux_sym_4629 A) = A := by ext; simp [aux_sym_4629]
theorem complex_eq_of_matrix_lem_56 (t : ℂ) (A : Matrix m n ℂ) : aux_sym_4629 (t • A) = (starRingEnd ℂ t) • aux_sym_4629 A := by ext; simp [aux_sym_4629]
theorem eq_of_matrix_complex_lem_201 (t : ℝ) (A : Matrix m n ℂ) : aux_sym_4629 ((t * I) • A) = -(t * I) • aux_sym_4629 A := by ext; simp [aux_sym_4629]
theorem aux_lem_9933 [Fintype m] (A : Matrix l m ℂ) (B : Matrix m n ℂ) : aux_sym_4629 (A * B) = aux_sym_4629 A * aux_sym_4629 B := Matrix.map_mul

def aux_sym_2528 (K : Submodule ℂ (Matrix m n ℂ)) : Submodule ℂ (Matrix m n ℂ) where
  carrier := {A | aux_sym_4629 A ∈ K}
  add_mem' a b := by rw [Set.mem_setOf_eq, eq_of_matrix_lem_505]; exact add_mem a b
  zero_mem' := by rw [Set.mem_setOf_eq, aux_lem_27051]; exact zero_mem K
  smul_mem' t A a := by rw [Set.mem_setOf_eq, complex_eq_of_matrix_lem_56]; exact K.smul_mem _ a

theorem finrank_complex_eq_of_matrix_lem_3 (K : Submodule ℂ (Matrix m n ℂ)) : finrank ℂ (aux_sym_2528 K) = finrank ℂ K := by
  let e : aux_sym_2528 K ≃+ K :=
    { toFun := fun A => ⟨aux_sym_4629 A.1, A.2⟩
      invFun := fun A => ⟨aux_sym_4629 A.1, show aux_sym_4629 (aux_sym_4629 A.1) ∈ K by rw [aux_eq_lem_9440]; exact A.2⟩
      left_inv := fun A => Subtype.ext (aux_eq_lem_9440 _)
      right_inv := fun A => Subtype.ext (aux_eq_lem_9440 _)
      map_add' := fun A B => Subtype.ext (eq_of_matrix_lem_505 _ _) }
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (starRingEnd ℂ) e
    (starRingEnd_self_apply (R := ℂ) |> Function.Involutive.bijective) fun t A => Subtype.ext (complex_eq_of_matrix_lem_56 _ _))
end

def ad {n : Type} [Fintype n] [DecidableEq n] (J : Matrix n n ℂ) : End ℂ (Matrix n n ℂ) :=
  LinearMap.mulLeft ℂ J - LinearMap.mulRight ℂ J

theorem aux_eq_lem_170 {n : Type} [Fintype n] [DecidableEq n] (J A : Matrix n n ℂ) : ad J A = J * A - A * J := rfl

theorem complex_eq_of_matrix_lem_57 {n : Type} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ} (h : J * J = -1) (A : Matrix n n ℂ) :
    ad J (ad J (ad J A)) = (-4 : ℂ) • ad J A := by
  have : (-4 : ℂ) • ad J A = -(ad J A + ad J A + ad J A + ad J A) := by module
  rw [this]
  simp only [aux_eq_lem_170]
  linear_combination (norm := noncomm_ring) h * (J * A) - 3 * (h * (A * J)) + 3 * ((J * A) * h) - (A * J) * h

theorem aux_lem_114 {V : Type} [AddCommGroup V] [Module ℂ V] {t : ℂ} {x : V} (ht : t ≠ 0) (h : t • x = 0) : x = 0 :=
  (smul_eq_zero.1 h).resolve_left ht

theorem finrank_complex_eq_of_submodule_lem_2 {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (s t : Submodule ℂ V)
    (h : ∀ A ∈ s, A ∈ t → A = 0) : finrank ℂ ↥(s ⊔ t) = finrank ℂ s + finrank ℂ t := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, (Submodule.disjoint_def.2 h).eq_bot, finrank_bot, add_zero]

variable {n m r : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

structure aux_sym_190 (n m r : Type) [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] where
  el : (ℂ × Matrix m m ℂ × Matrix m r ℂ × Matrix r r ℂ) →ₗ[ℂ] Matrix n n ℂ
  aux_sym_6869 : Matrix m r ℂ →ₗ[ℂ] Matrix m r ℂ →ₗ[ℂ] Matrix r r ℂ
  sp : Submodule ℂ (Matrix m m ℂ)
  h : Submodule ℂ (Matrix n n ℂ)
  alt : ∀ p, aux_sym_6869 p p = 0
  inj : ∀ c a b S, el (c, a, b, S) = 0 → a = 0 ∧ b = 0 ∧ S = 0
  aux_sym_1028 : ∀ c a b S c' a' b' S', a ∈ sp → a' ∈ sp → ad (el (c, a, b, S)) (el (c', a', b', S')) =
    el (0, ad a a', a * b' - a' * b + c' • b - c • b', aux_sym_6869 b b' + (2 * c') • S - (2 * c) • S')
  conj : ∀ c a b S, aux_sym_4629 (el (c, a, b, S)) = el (starRingEnd ℂ c, aux_sym_4629 a, aux_sym_4629 b, aux_sym_4629 S)
  fld_1476 : ∀ a ∈ sp, ∀ a' ∈ sp, ad a a' ∈ sp
  par : ∀ A ∈ h, ∃ c a b S, a ∈ sp ∧ A = el (c, a, b, S)
  hb : ∀ A ∈ h, ∀ B ∈ h, ad A B ∈ h
  hc : ∀ A ∈ h, aux_sym_4629 A ∈ h

namespace aux_sym_190
variable (X : aux_sym_190 n m r)

structure AuxNs5672 (J : Matrix n n ℂ) (j : Matrix m m ℂ) (x : Matrix m r ℂ) (y : Matrix r r ℂ) : Prop where
  eq : J = X.el (I, j, x, y)
  sq : J * J = -1
  aux_sym_7449 : j * j = -1
  re : aux_sym_4629 j = j
  sp : j ∈ X.sp
  ev : j * x = -I • x

def AuxNs187 (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.h ⊓ LinearMap.ker (ad J * ad J - (2 * I) • ad J)
def AuxNs249 (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.h ⊓ LinearMap.ker (ad J - (2 * I) • 1)
def aux_sym_10678 : Submodule ℂ (Matrix n n ℂ) :=
  X.h ⊓ LinearMap.range (X.el ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _)
def AuxNs197 : Submodule ℂ (Matrix n n ℂ) :=
  X.h ⊓ LinearMap.range (X.el ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _)
def AuxNs76 (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.AuxNs187 J ⊔ X.aux_sym_10678 ⊔ aux_sym_2528 (X.AuxNs249 J)
def aux_sym_10 (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.AuxNs187 J ⊓ X.aux_sym_10678 ⊔ X.AuxNs197 ⊔ aux_sym_2528 (X.AuxNs187 J ⊓ X.aux_sym_10678)

variable {X} {J : Matrix n n ℂ} {j : Matrix m m ℂ} {x : Matrix m r ℂ} {y : Matrix r r ℂ}

theorem iff_of_matrix_complex_lem_10 {A : Matrix n n ℂ} : A ∈ X.AuxNs187 J ↔ A ∈ X.h ∧ ad J (ad J A) - (2 * I) • ad J A = 0 := Iff.rfl
theorem iff_of_matrix_complex_lem_9 {A : Matrix n n ℂ} : A ∈ X.AuxNs249 J ↔ A ∈ X.h ∧ ad J A - (2 * I) • A = 0 := Iff.rfl
theorem iff_of_matrix_complex_lem_15 {A : Matrix n n ℂ} : A ∈ X.aux_sym_10678 ↔ A ∈ X.h ∧ ∃ b S, X.el (0, 0, b, S) = A :=
  and_congr_right fun _ => ⟨fun ⟨p, e⟩ => ⟨p.1, p.2, e⟩, fun ⟨b, S, e⟩ => ⟨(b, S), e⟩⟩
theorem iff_of_matrix_complex_lem_4 {A : Matrix n n ℂ} : A ∈ X.AuxNs197 ↔ A ∈ X.h ∧ ∃ S, X.el (0, 0, 0, S) = A := Iff.rfl

theorem inj' {c c' : ℂ} {a a' : Matrix m m ℂ} {b b' : Matrix m r ℂ} {S S' : Matrix r r ℂ}
    (e : X.el (c, a, b, S) = X.el (c', a', b', S')) : a = a' ∧ b = b' ∧ S = S' := by
  rw [← sub_eq_zero, ← map_sub] at e
  simpa only [sub_eq_zero] using X.inj _ _ _ _ e

theorem AuxNs5672.D (P : X.AuxNs5672 J j x y) (c : ℂ) {a : Matrix m m ℂ} (ha : a ∈ X.sp) (b : Matrix m r ℂ) (S : Matrix r r ℂ) :
    ∃ b' S', ad J (X.el (c, a, b, S)) = X.el (0, ad j a, b', S') := ⟨_, _, by rw [P.eq, X.aux_sym_1028 _ _ _ _ _ _ _ _ P.sp ha]⟩

theorem AuxNs5672.AuxNs280 (P : X.AuxNs5672 J j x y) (b : Matrix m r ℂ) (S : Matrix r r ℂ) :
    ad J (X.el (0, 0, b, S)) = X.el (0, 0, j * b - I • b, X.aux_sym_6869 x b - (2 * I) • S) := by
  rw [P.eq, X.aux_sym_1028 _ _ _ _ _ _ _ _ P.sp (zero_mem _)]
  simp

theorem AuxNs5672.aux_sym_4775 (P : X.AuxNs5672 J j x y) (b : Matrix m r ℂ) : j * (j * b) = -b := by
  rw [← Matrix.mul_assoc, P.aux_sym_7449, Matrix.neg_mul, Matrix.one_mul]

theorem AuxNs5672.aux_eq_lem_1350 (P : X.AuxNs5672 J j x y) (a : Matrix m m ℂ) : aux_sym_4629 (ad j a) = ad j (aux_sym_4629 a) := by
  rw [aux_eq_lem_170, aux_lem_15953, aux_lem_9933, aux_lem_9933, P.re, aux_eq_lem_170]

theorem AuxNs5672.aux_decl_421 (P : X.AuxNs5672 J j x y) {c : ℂ} {a : Matrix m m ℂ} (ha : a ∈ X.sp) {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : X.el (c, a, b, S) ∈ X.AuxNs187 J) : ad j (ad j a) - (2 * I) • ad j a = 0 := by
  have := (iff_of_matrix_complex_lem_10.1 h).2
  obtain ⟨aux_sym_8407, S1, e1⟩ := P.D c ha b S
  obtain ⟨aux_sym_6691, aux_sym_7370, e2⟩ := P.D 0 (X.fld_1476 _ P.sp _ ha) aux_sym_8407 S1
  rw [e1, e2, ← map_smul, ← map_sub] at this
  exact (X.inj _ _ _ _ this).1

theorem AuxNs5672.aux_decl_233 (P : X.AuxNs5672 J j x y) {A : Matrix n n ℂ} (h : A ∈ aux_sym_2528 (X.AuxNs249 J)) :
    A ∈ X.h ∧ ∃ a b S, A = X.el (0, a, b, S) ∧ ad j a = -(2 * I) • a ∧ (a = 0 → A = 0) := by
  obtain ⟨h1, h2⟩ := iff_of_matrix_complex_lem_9.1 h
  refine ⟨aux_eq_lem_9440 A ▸ X.hc _ h1, ?_⟩
  obtain ⟨c, a, b, S, ha, e⟩ := X.par _ h1
  obtain ⟨aux_sym_8407, S1, e1⟩ := P.D c ha b S
  have h3 := h2
  rw [e, e1, sub_eq_zero, ← map_smul] at h3
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := inj' h3
  have i0 : (2 * I : ℂ) ≠ 0 := by simp
  have e2 : aux_sym_4629 A = X.el (0, a, b, S) := by
    refine sub_eq_zero.1 (aux_lem_114 i0 ?_)
    rw [smul_sub, e, ← map_smul, ← h3, aux_sym_5336, aux_sym_5555, aux_sym_3657, ← map_smul]
    simp
  refine ⟨aux_sym_4629 a, aux_sym_4629 b, aux_sym_4629 S, by rw [← aux_eq_lem_9440 A, e2, X.conj, map_zero], ?_, fun a0 => ?_⟩
  · rw [← P.aux_eq_lem_1350, aux_sym_5336]
    simpa using eq_of_matrix_complex_lem_201 2 a
  · have a1 : a = 0 := by rw [← aux_eq_lem_9440 a, a0, aux_lem_27051]
    rw [e2, a1, P.AuxNs280, ← map_smul, ← map_sub] at h2
    obtain ⟨-, l1, aux_sym_1247⟩ := X.inj _ _ _ _ h2
    have h_step_47956 : j * b = (3 * I) • b := by
      have : j * b - I • b - (2 * I) • b = 0 := l1
      linear_combination (norm := module) this
    have aux_sym_3389 : b = 0 := by
      have := P.aux_sym_4775 b
      rw [h_step_47956, Matrix.mul_smul, h_step_47956] at this
      exact aux_lem_114 (t := 8) (by norm_num) (by linear_combination (norm := module) (9 * I_mul_I) • b - this)
    have h_step_32988 : X.aux_sym_6869 x b - (2 * I) • S - (2 * I) • S = 0 := aux_sym_1247
    rw [aux_sym_3389, map_zero] at h_step_32988
    have S0 : S = 0 := aux_lem_114 (t := 4 * I) (by simp) (by linear_combination (norm := module) -h_step_32988)
    rw [← aux_eq_lem_9440 A, e2, a1, aux_sym_3389, S0, show X.el (0, 0, 0, 0) = 0 from map_zero _, aux_lem_27051]

theorem AuxNs5672.aux_decl_244 (P : X.AuxNs5672 J j x y) {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : ad J (ad J (X.el (0, 0, b, S))) - (2 * I) • ad J (X.el (0, 0, b, S)) = 0) :
    j * b = I • b ∧ X.aux_sym_6869 x b = (2 * I) • S := by
  rw [P.AuxNs280, P.AuxNs280, ← map_smul, ← map_sub] at h
  obtain ⟨-, l1, aux_sym_1247⟩ := X.inj _ _ _ _ h
  have h_step_47956 : j * (j * b - I • b) - I • (j * b - I • b) - (2 * I) • (j * b - I • b) = 0 := l1
  have h_step_32988 : X.aux_sym_6869 x (j * b - I • b) - (2 * I) • (X.aux_sym_6869 x b - (2 * I) • S) -
    (2 * I) • (X.aux_sym_6869 x b - (2 * I) • S) = 0 := aux_sym_1247
  rw [Matrix.mul_sub, Matrix.mul_smul, P.aux_sym_4775] at h_step_47956
  have k : j * b - I • b = 0 :=
    aux_lem_114 (t := 4 * I) (by simp) (by linear_combination (norm := module) -h_step_47956 - I_mul_I • b)
  rw [k, map_zero] at h_step_32988
  exact ⟨sub_eq_zero.1 k, sub_eq_zero.1 (aux_lem_114 (t := 4 * I) (by simp)
    (by linear_combination (norm := module) -h_step_32988))⟩

theorem aux_decl_178 {a : Matrix m m ℂ} (h1 : ad j (ad j a) - (2 * I) • ad j a = 0) (h2 : ad j a = -(2 * I) • a) : a = 0 := by
  rw [h2, map_smul, h2] at h1
  exact aux_lem_114 (t := 8) (by norm_num) (by linear_combination (norm := module) (8 * I_mul_I) • a - h1)

theorem AuxNs5672.aux_decl_456 (P : X.AuxNs5672 J j x y) {c : ℂ} {a : Matrix m m ℂ} {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : X.el (c, a, b, S) ∈ X.AuxNs187 J ⊔ X.aux_sym_10678) :
    ad j (ad j a) - (2 * I) • ad j a = 0 ∧ ∃ b' S', X.el (c, a, b', S') ∈ X.AuxNs187 J := by
  obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 h
  obtain ⟨-, aux_sym_8407, S1, rfl⟩ := iff_of_matrix_complex_lem_15.1 hq
  have e1 : p = X.el (c, a, b - aux_sym_8407, S - S1) := by
    rw [eq_sub_of_add_eq e, ← map_sub]
    simp
  obtain ⟨c2, a2, aux_sym_6691, aux_sym_7370, ha, e2⟩ := X.par p hp.1
  have := (inj' (e1.symm.trans e2)).1
  subst this
  exact ⟨P.aux_decl_421 ha (e2 ▸ hp), _, _, e1 ▸ hp⟩

theorem AuxNs5672.finrank_complex_le_lem_6 (P : X.AuxNs5672 J j x y) : X.AuxNs76 J ≤ X.h ∧ finrank ℂ (X.AuxNs76 J) + finrank ℂ ↥(X.AuxNs187 J ⊓ X.aux_sym_10678) =
    finrank ℂ (X.AuxNs187 J) + finrank ℂ X.aux_sym_10678 + finrank ℂ (X.AuxNs249 J) := by
  refine ⟨sup_le (sup_le inf_le_left inf_le_left) fun A h => (P.aux_decl_233 h).1, ?_⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (X.AuxNs187 J) X.aux_sym_10678
  have h2 := finrank_complex_eq_of_submodule_lem_2 (X.AuxNs187 J ⊔ X.aux_sym_10678) (aux_sym_2528 (X.AuxNs249 J)) (by
    intro A a b
    obtain ⟨-, a', b', S', rfl, aux_sym_5336, aux_sym_5555⟩ := P.aux_decl_233 b
    exact aux_sym_5555 (aux_decl_178 (P.aux_decl_456 a).1 aux_sym_5336))
  rw [finrank_complex_eq_of_matrix_lem_3] at h2
  unfold AuxNs76
  omega

theorem AuxNs5672.aux_lem_5060 (P : X.AuxNs5672 J j x y) : X.aux_sym_10 J ≤ X.aux_sym_10678 ∧ finrank ℂ (X.aux_sym_10 J) =
    2 * finrank ℂ ↥(X.AuxNs187 J ⊓ X.aux_sym_10678) + finrank ℂ X.AuxNs197 := by
  have z : ∀ S, X.el (0, 0, 0, S) ∈ X.AuxNs187 J → X.el (0, 0, 0, S) = 0 := fun S h => by
    have := (P.aux_decl_244 h.2).2
    rw [map_zero] at this
    rw [aux_lem_114 (by simp) this.symm]
    exact map_zero _
  refine ⟨sup_le (sup_le inf_le_right fun A ⟨a, S, e⟩ => iff_of_matrix_complex_lem_15.2 ⟨a, 0, S, e⟩) fun A h => ?_, ?_⟩
  · obtain ⟨a, b, S, e⟩ := iff_of_matrix_complex_lem_15.1 h.2
    exact iff_of_matrix_complex_lem_15.2 ⟨aux_eq_lem_9440 A ▸ X.hc _ a, aux_sym_4629 b, aux_sym_4629 S, by rw [← aux_eq_lem_9440 A, ← e, X.conj, map_zero, aux_lem_27051]⟩
  have h1 := finrank_complex_eq_of_submodule_lem_2 (X.AuxNs187 J ⊓ X.aux_sym_10678) X.AuxNs197 (by
    rintro _ a ⟨-, S, rfl⟩
    exact z S a.1)
  have h2 := finrank_complex_eq_of_submodule_lem_2 (X.AuxNs187 J ⊓ X.aux_sym_10678 ⊔ X.AuxNs197) (aux_sym_2528 (X.AuxNs187 J ⊓ X.aux_sym_10678)) (by
    intro A a b
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 a
    obtain ⟨-, aux_sym_8407, S1, rfl⟩ := iff_of_matrix_complex_lem_15.1 hp.2
    obtain ⟨-, aux_sym_7370, rfl⟩ := iff_of_matrix_complex_lem_4.1 hq
    have b' : aux_sym_4629 (X.el (0, 0, aux_sym_8407, S1) + X.el (0, 0, 0, aux_sym_7370)) ∈ X.AuxNs187 J := b.1
    have e : aux_sym_4629 (X.el (0, 0, aux_sym_8407, S1) + X.el (0, 0, 0, aux_sym_7370)) = X.el (0, 0, aux_sym_4629 aux_sym_8407, aux_sym_4629 (S1 + aux_sym_7370)) := by
      rw [← map_add]
      simp only [Prod.mk_add_mk, add_zero, X.conj, map_zero, aux_lem_27051]
    rw [e] at b'
    have aux_sym_5336 := congrArg aux_sym_4629 (P.aux_decl_244 hp.1.2).1
    rw [aux_lem_9933, P.re, complex_eq_of_matrix_lem_56, conj_I, (P.aux_decl_244 b'.2).1] at aux_sym_5336
    have aux_sym_5555 : aux_sym_4629 aux_sym_8407 = 0 := aux_lem_114 (t := 2 * I) (by simp) (by linear_combination (norm := module) aux_sym_5336)
    rw [aux_sym_5555] at b' e
    rw [← aux_eq_lem_9440 (_ + _), e, z _ b', aux_lem_27051])
  rw [finrank_complex_eq_of_matrix_lem_3] at h2
  unfold aux_sym_10
  omega

theorem AuxNs5672.aux_sym_21 (P : X.AuxNs5672 J j x y) (aux_sym_5952 : J ∈ X.h) : X.h ≤ X.AuxNs76 J ∧ X.aux_sym_10678 ≤ X.aux_sym_10 J := by
  have hm : ∀ (t : ℂ), ∀ A ∈ X.h, (8 : ℂ)⁻¹ • (ad J (ad J A) - t • ad J A) ∈ X.h := fun t A h =>
    X.h.smul_mem _ (sub_mem (X.hb _ aux_sym_5952 _ (X.hb _ aux_sym_5952 _ h)) (X.h.smul_mem _ (X.hb _ aux_sym_5952 _ h)))
  have aux_sym_5270 : ∀ A ∈ X.h, A + (8 : ℂ)⁻¹ • (ad J (ad J A) - (2 * I) • ad J A) ∈ X.AuxNs187 J := fun A h =>
    iff_of_matrix_complex_lem_10.2 ⟨add_mem h (hm _ A h), by
      simp only [map_add, map_smul, map_sub, complex_eq_of_matrix_lem_57 P.sq]
      linear_combination (norm := module) ((2 : ℂ)⁻¹ * I_mul_I) • ad J (ad J A)⟩
  have aux_sym_5336 : ∀ A ∈ X.h, (8 : ℂ)⁻¹ • (ad J (ad J A) - -(2 * I) • ad J A) ∈ X.AuxNs249 J := fun A h =>
    iff_of_matrix_complex_lem_9.2 ⟨hm _ A h, by
      simp only [map_smul, map_sub, complex_eq_of_matrix_lem_57 P.sq]
      linear_combination (norm := module) -(((2 : ℂ)⁻¹ * I_mul_I) • ad J A)⟩
  have sh : ∀ (t : ℂ) c a b S, a ∈ X.sp → ∃ b' S', (8 : ℂ)⁻¹ • (ad J (ad J (X.el (c, a, b, S))) -
      t • ad J (X.el (c, a, b, S))) = X.el (0, (8 : ℂ)⁻¹ • (ad j (ad j a) - t • ad j a), b', S') := by
    intro t c a b S ha
    obtain ⟨aux_sym_8407, S1, e1⟩ := P.D c ha b S
    obtain ⟨aux_sym_6691, aux_sym_7370, e2⟩ := P.D 0 (X.fld_1476 _ P.sp _ ha) aux_sym_8407 S1
    refine ⟨(8 : ℂ)⁻¹ • (aux_sym_6691 - t • aux_sym_8407), (8 : ℂ)⁻¹ • (aux_sym_7370 - t • S1), ?_⟩
    rw [e1, e2, ← map_smul, ← map_sub, ← map_smul]
    simp
  have aux_sym_7584 : ∀ b S, ∃ S', (8 : ℂ)⁻¹ • (ad J (ad J (X.el (0, 0, b, S))) - (2 * I) • ad J (X.el (0, 0, b, S))) =
      X.el (0, 0, -(2⁻¹ * I) • (j * b - I • b), S') := by
    intro b S
    rw [P.AuxNs280, P.AuxNs280, ← map_smul, ← map_sub, ← map_smul]
    refine ⟨_, congrArg X.el (Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext ?_ rfl)))⟩
    show (8 : ℂ)⁻¹ • (j * (j * b - I • b) - I • (j * b - I • b) - (2 * I) • (j * b - I • b)) = _
    rw [Matrix.mul_sub, Matrix.mul_smul, P.aux_sym_4775]
    linear_combination (norm := module) -(((8 : ℂ)⁻¹ * I_mul_I) • b)
  refine ⟨fun A h => ?_, fun A h => ?_⟩
  · obtain ⟨c, a, b, S, ha, e⟩ := X.par A h
    obtain ⟨c', a', b', S', ha', e'⟩ := X.par _ (X.hc A h)
    have aux_sym_7858 : aux_sym_4629 a' = a := by
      have := congrArg aux_sym_4629 e'
      rw [aux_eq_lem_9440, e, X.conj] at this
      exact (inj' this).1.symm
    obtain ⟨aux_sym_8407, S1, e1⟩ := sh (2 * I) c a b S ha
    obtain ⟨aux_sym_6691, aux_sym_7370, e2⟩ := sh (-(2 * I)) c' a' b' S' ha'
    rw [← e] at e1
    rw [← e'] at e2
    have m1 := aux_sym_5270 A h
    have aux_sym_1112 := aux_sym_5336 _ (X.hc A h)
    have aux_sym_9946 := hm (2 * I) A h
    rw [e1] at m1 aux_sym_9946
    rw [e2] at aux_sym_1112
    have aux_sym_3185 : aux_sym_4629 _ ∈ aux_sym_2528 (X.AuxNs249 J) := show aux_sym_4629 (aux_sym_4629 _) ∈ X.AuxNs249 J by rw [aux_eq_lem_9440]; exact aux_sym_1112
    have aux_sym_8362 := sub_mem (X.hc _ aux_sym_1112.1) aux_sym_9946
    have aux_sym_4723 := iff_of_matrix_complex_lem_15.2 ⟨aux_sym_8362, aux_sym_4629 aux_sym_6691 - aux_sym_8407, aux_sym_4629 aux_sym_7370 - S1, by
      rw [X.conj, ← map_sub, complex_eq_of_matrix_lem_56, aux_lem_15953, complex_eq_of_matrix_lem_56, P.aux_eq_lem_1350, P.aux_eq_lem_1350, aux_sym_7858]
      simp [map_ofNat]⟩
    have := sub_mem (Submodule.mem_sup_left (T := aux_sym_2528 (X.AuxNs249 J)) (Submodule.add_mem_sup m1 aux_sym_4723))
      (Submodule.mem_sup_right aux_sym_3185)
    unfold AuxNs76
    convert this using 1
    abel
  · obtain ⟨a, b, S, rfl⟩ := iff_of_matrix_complex_lem_15.1 h
    have aux_sym_2730 : ∀ b S, X.el (0, 0, b, S) ∈ X.h → ∃ S', X.el (0, 0, -(2⁻¹ * I) • (j * b - I • b), S') ∈ X.h ∧
        X.el (0, 0, b, S) + X.el (0, 0, -(2⁻¹ * I) • (j * b - I • b), S') ∈ X.AuxNs187 J ⊓ X.aux_sym_10678 := by
      intro b S a
      obtain ⟨S', e⟩ := aux_sym_7584 b S
      have m1 := hm (2 * I) _ a
      have aux_sym_1112 := aux_sym_5270 _ a
      rw [e] at m1 aux_sym_1112
      exact ⟨S', m1, aux_sym_1112, add_mem (iff_of_matrix_complex_lem_15.2 ⟨a, _, _, rfl⟩) (iff_of_matrix_complex_lem_15.2 ⟨m1, _, _, rfl⟩)⟩
    obtain ⟨S1, m1, aux_sym_1112⟩ := aux_sym_2730 b S a
    have aux_sym_9946 := X.hc _ m1
    have e0 := X.conj 0 0 (-(2⁻¹ * I) • (j * b - I • b)) S1
    rw [map_zero, aux_lem_27051] at e0
    obtain ⟨aux_sym_7370, aux_sym_3185, aux_sym_8362⟩ := aux_sym_2730 _ _ (e0 ▸ aux_sym_9946)
    have e1 : j * aux_sym_4629 (-(2⁻¹ * I) • (j * b - I • b)) - I • aux_sym_4629 (-(2⁻¹ * I) • (j * b - I • b)) = 0 := by
      rw [complex_eq_of_matrix_lem_56, aux_lem_15953, aux_lem_9933, P.re, complex_eq_of_matrix_lem_56, conj_I, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, P.aux_sym_4775]
      generalize starRingEnd ℂ _ = t
      linear_combination (norm := module) -((t * I_mul_I) • aux_sym_4629 b)
    rw [e1, smul_zero] at aux_sym_3185 aux_sym_8362
    rw [← e0] at aux_sym_8362
    have aux_sym_4723 : aux_sym_4629 _ ∈ aux_sym_2528 (X.AuxNs187 J ⊓ X.aux_sym_10678) := show aux_sym_4629 (aux_sym_4629 _) ∈ X.AuxNs187 J ⊓ X.aux_sym_10678 by rw [aux_eq_lem_9440]; exact aux_sym_8362
    have aux_sym_6905 : aux_sym_4629 (X.el (0, 0, 0, aux_sym_7370)) ∈ X.AuxNs197 :=
      iff_of_matrix_complex_lem_4.2 ⟨X.hc _ aux_sym_3185, aux_sym_4629 aux_sym_7370, by rw [X.conj, map_zero, aux_lem_27051, aux_lem_27051]⟩
    have := sub_mem (Submodule.mem_sup_left (T := aux_sym_2528 (X.AuxNs187 J ⊓ X.aux_sym_10678)) (Submodule.add_mem_sup aux_sym_1112 aux_sym_6905))
      (Submodule.mem_sup_right aux_sym_4723)
    rw [eq_of_matrix_lem_505, aux_eq_lem_9440] at this
    unfold aux_sym_10
    convert this using 1
    abel

theorem AuxNs5672.split (P : X.AuxNs5672 J j x y) (hf : X.h ≤ X.AuxNs76 J) {c : ℂ} {a : Matrix m m ℂ} {b : Matrix m r ℂ}
    {S : Matrix r r ℂ} (h : X.el (c, a, b, S) ∈ X.h) : ∃ z aux_sym_8407 S1 aux_sym_6691 aux_sym_7370, X.el (0, z, aux_sym_8407, S1) ∈ X.h ∧
      ad j z = -(2 * I) • z ∧ ad j (ad j (a - z)) - (2 * I) • ad j (a - z) = 0 ∧
      X.el (c, a - z, aux_sym_6691, aux_sym_7370) ∈ X.AuxNs187 J := by
  obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 (hf h)
  obtain ⟨aux_sym_5270, z, aux_sym_8407, S1, rfl, aux_sym_5336, -⟩ := P.aux_decl_233 hq
  have e1 : p = X.el (c, a - z, b - aux_sym_8407, S - S1) := by
    rw [eq_sub_of_add_eq e, ← map_sub]
    simp
  obtain ⟨aux_sym_5555, aux_sym_6691, aux_sym_7370, aux_sym_3657⟩ := P.aux_decl_456 (e1 ▸ hp)
  exact ⟨z, aux_sym_8407, S1, aux_sym_6691, aux_sym_7370, aux_sym_5270, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩

theorem AuxNs5672.norm (P : X.AuxNs5672 J j x y) (hf : X.h ≤ X.AuxNs76 J) {c : ℂ} {a : Matrix m m ℂ} {b : Matrix m r ℂ}
    {S : Matrix r r ℂ} (h : X.el (c, a, b, S) ∈ X.h) : ∃ b' S', X.el (0, ad j a, b', S') ∈ X.h := by
  obtain ⟨z, aux_sym_8407, S1, aux_sym_6691, aux_sym_7370, aux_sym_5270, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := P.split hf h
  obtain ⟨z', aux_sym_5404, aux_sym_9301, -, -, aux_sym_7933, l1, aux_sym_1247, -⟩ := P.split hf (X.conj _ _ _ _ ▸ X.hc _ aux_sym_3657.1)
  have h_step_44865 := X.hc _ aux_sym_7933
  have h_step_47956 := congrArg aux_sym_4629 l1
  have h_step_32988 := congrArg aux_sym_4629 aux_sym_1247
  rw [X.conj, map_zero] at h_step_44865
  simp only [aux_lem_15953, complex_eq_of_matrix_lem_56, P.aux_eq_lem_1350, aux_eq_lem_9440, aux_lem_27051, map_neg, map_mul, conj_I, map_ofNat] at h_step_47956 h_step_32988
  simp only [map_sub, h_step_47956, aux_sym_5336, map_smul] at aux_sym_5555 h_step_32988
  have e : ad j a = (2 * I) • (aux_sym_4629 z' - z) := sub_eq_zero.1 (aux_lem_114 (t := 4 * I) (by simp)
    (by linear_combination (norm := module) h_step_32988 - aux_sym_5555))
  refine ⟨(2 * I) • (aux_sym_4629 aux_sym_5404 - aux_sym_8407), (2 * I) • (aux_sym_4629 aux_sym_9301 - S1), ?_⟩
  convert X.h.smul_mem (2 * I) (sub_mem h_step_44865 aux_sym_5270) using 1
  rw [e, ← map_sub, ← map_smul]
  simp

theorem AuxNs5672.aux_sym_208 (P : X.AuxNs5672 J j x y) (hf : X.h ≤ X.AuxNs76 J) {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : X.el (I, j, b, S) ∈ X.h) : J ∈ X.h := by
  obtain ⟨z, -, -, aux_sym_6691, aux_sym_7370, -, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := P.split hf h
  have aux_sym_4775 : ad j j = 0 := sub_self _
  have z0 : z = 0 := aux_decl_178 (by
    simp only [map_sub, aux_sym_4775, map_zero] at aux_sym_5555
    linear_combination (norm := module) -aux_sym_5555) aux_sym_5336
  rw [z0, sub_zero] at aux_sym_3657
  obtain ⟨f, rfl⟩ : ∃ f, aux_sym_6691 = x - f := ⟨x - aux_sym_6691, by abel⟩
  have e : X.el (0, 0, f, y - aux_sym_7370) = J - X.el (I, j, x - f, aux_sym_7370) := by
    rw [P.eq, ← map_sub]
    simp
  obtain ⟨f1, f2⟩ := P.aux_decl_244 (b := f) (S := y - aux_sym_7370) (by
    have aux_sym_733 : ad J J = 0 := sub_self _
    rw [e]
    simp only [map_sub, aux_sym_733, map_zero]
    linear_combination (norm := module) -(iff_of_matrix_complex_lem_10.1 aux_sym_3657).2)
  have x1 := congrArg aux_sym_4629 P.ev
  have aux_sym_2616 := congrArg aux_sym_4629 f1
  simp only [aux_lem_9933, P.re, complex_eq_of_matrix_lem_56, map_neg, conj_I] at x1 aux_sym_2616
  have u1 := X.hb _ aux_sym_3657.1 _ (X.hb _ aux_sym_3657.1 _ (X.hc _ aux_sym_3657.1))
  rw [X.conj, P.re, X.aux_sym_1028 _ _ _ _ _ _ _ _ P.sp P.sp, aux_sym_4775, X.aux_sym_1028 _ _ _ _ _ _ _ _ P.sp (zero_mem _)] at u1
  obtain ⟨aux_sym_9301, aux_sym_8753⟩ : ∃ aux_sym_9301, X.el (0, 0, (4 : ℂ) • aux_sym_4629 f, aux_sym_9301) ∈ X.h := ⟨_, by
    convert u1 using 5
    · simp
    · simp only [aux_lem_15953, conj_I, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, x1, aux_sym_2616, f1, P.ev, Matrix.zero_mul]
      linear_combination (norm := module) (4 * I_mul_I) • aux_sym_4629 f⟩
  obtain ⟨aux_sym_448, aux_sym_10939⟩ : ∃ aux_sym_448, X.el (0, 0, f, aux_sym_448) ∈ X.h := ⟨(4 : ℂ)⁻¹ • aux_sym_4629 aux_sym_9301, by
    convert X.h.smul_mem (4 : ℂ)⁻¹ (X.hc _ aux_sym_8753) using 1
    rw [X.conj, ← map_smul]
    simp [complex_eq_of_matrix_lem_56, aux_eq_lem_9440, aux_lem_27051, smul_smul, map_ofNat]⟩
  have u4 := X.h.smul_mem (-(2⁻¹ * I)) (X.hb _ aux_sym_3657.1 _ aux_sym_10939)
  rw [X.aux_sym_1028 _ _ _ _ _ _ _ _ P.sp (zero_mem _), ← map_smul] at u4
  convert add_mem (add_mem aux_sym_3657.1 aux_sym_10939) u4 using 1
  rw [P.eq, ← map_add, ← map_add]
  refine congrArg X.el (Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp [f1]) ?_)))
  show y = aux_sym_7370 + aux_sym_448 + -(2⁻¹ * I) • (X.aux_sym_6869 (x - f) f + (2 * (0 : ℂ)) • aux_sym_7370 - (2 * I) • aux_sym_448)
  rw [map_sub, LinearMap.sub_apply, X.alt, f2]
  linear_combination (norm := module) I_mul_I • (y - aux_sym_7370 - aux_sym_448)

theorem AuxNs5672.aux_sym_158 (P : X.AuxNs5672 J j x y) {J' : Matrix n n ℂ} {j' : Matrix m m ℂ} {x' : Matrix m r ℂ} {y' : Matrix r r ℂ}
    (P' : X.AuxNs5672 J' j' x' y') (aux_sym_5952 : J' ∈ X.h) :
    finrank ℂ (X.AuxNs187 J) + finrank ℂ (X.AuxNs249 J) ≤ finrank ℂ (X.AuxNs187 J') + finrank ℂ (X.AuxNs249 J') ∧
    (finrank ℂ (X.AuxNs187 J') + finrank ℂ (X.AuxNs249 J') ≤ finrank ℂ (X.AuxNs187 J) + finrank ℂ (X.AuxNs249 J) → X.h ≤ X.AuxNs76 J) := by
  have a1 := Submodule.finrank_mono P.finrank_complex_le_lem_6.1
  have a2 := Submodule.finrank_mono P.aux_lem_5060.1
  have aux_sym_8407 := Submodule.finrank_mono (P'.aux_sym_21 aux_sym_5952).1
  have aux_sym_6691 := Submodule.finrank_mono (P'.aux_sym_21 aux_sym_5952).2
  have c1 := P.finrank_complex_le_lem_6.2
  have c2 := P.aux_lem_5060.2
  have d1 := P'.finrank_complex_le_lem_6.2
  have d2 := P'.aux_lem_5060.2
  exact ⟨by omega, fun h => (Submodule.eq_of_le_of_finrank_le P.finrank_complex_le_lem_6.1 (by omega)).ge⟩

end aux_sym_190
end aux_sym_2832.aux_sym_2962
