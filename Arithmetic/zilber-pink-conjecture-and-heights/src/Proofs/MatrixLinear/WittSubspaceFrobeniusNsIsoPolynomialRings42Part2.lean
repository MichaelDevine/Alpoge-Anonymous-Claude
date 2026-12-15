module
public import Proofs.MatrixLinear.WittSubspaceNs1048CommWittSubspaceFacPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceFrobeniusNs
open MvPolynomial

variable {p : ℕ} {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def polynomialRingsDef_42 (l : ι) (k : ℕ) (h : k < dep l) : ConvexMeasureNs106 dep := ⟨(l, k), h⟩

theorem witt_subspace_eq_zero_lem_90 : absDef_436 p (0 : CombinatoricsGraphNs4 dep) = 0 := funext fun l => by simp [absDef_436]

theorem witt_subspace_eq_lem_1726 (I J : CombinatoricsGraphNs4 dep) : absDef_436 p (I + J) = absDef_436 p I + absDef_436 p J := funext fun l => by simp [absDef_436]

theorem matrix_linear_eq_lem_1474 (n : ℕ) (I : CombinatoricsGraphNs4 dep) : absDef_436 p (n • I) = n • absDef_436 p I := funext fun l => by simp [absDef_436]

theorem witt_subspace_eq_lem_458 (v : ConvexMeasureNs106 dep) (s : ℕ) :
    absDef_436 p (Finsupp.single v s) = Pi.single v.1.1 (s * p ^ v.1.2) := by
  funext l; rcases eq_or_ne v.1.1 l with rfl | h
  · simp [absDef_436, Finsupp.weight_single]
  · simp [absDef_436, Finsupp.weight_single, Pi.single_apply, h, h.symm]

theorem matrix_linear_eq_lem_4486 (l : ι) (k : ℕ) (h : k < dep l) (s : ℕ) :
    absDef_436 p (Finsupp.single (polynomialRingsDef_42 l k h) s) = Pi.single l (s * p ^ k) :=
  witt_subspace_eq_lem_458 (polynomialRingsDef_42 l k h) s

theorem matrix_linear_exists_lem_1136 (hp : 0 < p) {I : CombinatoricsGraphNs4 dep} (hI : I ≠ 0) : ∃ l, 1 ≤ absDef_436 p I l := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Finsupp.support_nonempty_iff.2 hI
  have e := tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (le_refl (I v)))
  refine ⟨v.1.1, e ▸ ?_⟩; rw [witt_subspace_eq_lem_1726, witt_subspace_eq_lem_458, Pi.add_apply, Pi.single_eq_same]
  exact le_add_left (Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 core_arithmetic_eq_lem_15176)) (pow_pos hp _))

section iso
variable {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A]

variable (p dep) in
def MatrixLinearNs62 (Φ : (ι → ℕ) → σ) [SetLike.GradedMonoid Φ] : Subsemiring (CoreArithmeticNs16 A dep) where
  carrier := {P | ∀ I, P.coeff I ∈ Φ (absDef_436 p I)}
  zero_mem' := fun _ => zero_mem _
  add_mem' := fun hP hQ I => by rw [MvPolynomial.coeff_add]; exact add_mem (hP I) (hQ I)
  one_mem' := fun I => by
    rcases eq_or_ne I 0 with rfl | h
    · rw [coeff_zero_one, witt_subspace_eq_zero_lem_90]; exact SetLike.one_mem_graded Φ
    · rw [coeff_one, if_neg (Ne.symm h)]; exact zero_mem _
  mul_mem' := fun hP hQ I => by
    rw [coeff_mul]; refine sum_mem fun x hx => ?_
    have e : absDef_436 p x.1 + absDef_436 p x.2 = absDef_436 p I := by
      rw [← witt_subspace_eq_lem_1726, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    exact e ▸ SetLike.mul_mem_graded (hP x.1) (hQ x.2)

variable {Φ : (ι → ℕ) → σ} [SetLike.GradedMonoid Φ]

theorem coeff_mem_lem_148 {J : CombinatoricsGraphNs4 dep} {a : A} (ha : a ∈ Φ (absDef_436 p J)) :
    monomial J a ∈ MatrixLinearNs62 p dep Φ := fun I => by
  rcases eq_or_ne J I with rfl | h <;> simp [coeff_monomial, *]

end iso

def IsAbsExistsPred240 (w₀ : ι → ℕ) (ν : A) (w : ι → ℕ) : AddSubmonoid A :=
  AddSubmonoid.closure {x | ∃ s : ℕ, w = s • w₀ ∧ x = ν ^ s}

omit [DecidableEq ι] in
theorem matrix_linear_prop_lem_2024 (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (IsAbsExistsPred240 w₀ ν) where
  one_mem := AddSubmonoid.subset_closure ⟨0, (zero_smul ℕ w₀).symm, (pow_zero ν).symm⟩
  mul_mem := fun w w' x y hx hy => by
    have h := AddSubmonoid.mul_mem_mul hx hy
    rw [IsAbsExistsPred240, IsAbsExistsPred240, AddSubmonoid.closure_mul_closure] at h
    refine AddSubmonoid.closure_mono ?_ h
    rintro _ ⟨a, ⟨s, hs, rfl⟩, b, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨s + t, by rw [hs, ht, add_smul], (pow_add ν s t).symm⟩

instance (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (IsAbsExistsPred240 w₀ ν) := matrix_linear_prop_lem_2024 w₀ ν

omit [DecidableEq ι] in
theorem matrix_linear_eq_lem_7982 {w₀ w : ι → ℕ} (h₀ : w₀ ≠ 0) {ν x : A}
    (hx : x ∈ IsAbsExistsPred240 w₀ ν w) (h0 : x ≠ 0) :
    ∃ s z : ℕ, w = s • w₀ ∧ x = z * ν ^ s := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h₀
  suffices H : x = 0 ∨ ∃ s z : ℕ, w = s • w₀ ∧ x = z * ν ^ s from H.resolve_left h0
  clear h0; unfold IsAbsExistsPred240 at hx
  induction hx using AddSubmonoid.closure_induction with
  | mem _ h => obtain ⟨s, hs, rfl⟩ := h; exact .inr ⟨s, 1, hs, by simp⟩
  | zero => exact .inl rfl
  | add a b _ _ iha ihb =>
    rcases iha with rfl | ⟨s, z, hs, rfl⟩
    · simpa using ihb
    rcases ihb with rfl | ⟨t, u, ht, rfl⟩
    · exact .inr ⟨s, z, hs, by simp⟩
    obtain rfl : s = t := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hl)
      (by simpa only [Pi.smul_apply, smul_eq_mul] using congrFun (hs.symm.trans ht) l)
    exact .inr ⟨s, z + u, hs, by push_cast; ring⟩

omit [DecidableEq ι] in
theorem coeff_eq_lem_456 (v : ConvexMeasureNs106 dep) (P Q : CoreArithmeticNs16 A dep) :
    (P * Q).coeff (Finsupp.single v 1) = P.coeff (Finsupp.single v 1) * constantCoeff Q +
      constantCoeff P * Q.coeff (Finsupp.single v 1) := by
  have key : ∀ R : CoreArithmeticNs16 A dep, R.coeff (Finsupp.single v 1) = constantCoeff (pderiv v R) := fun R => by
    rw [constantCoeff_eq, coeff_pderiv]; simp
  rw [key, key, key, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  ring

omit [DecidableEq ι] in
theorem coeff_sum_prod_mem_lem_6 {β : Type} (v : ConvexMeasureNs106 dep) (s : Finset β) {f : β → CoreArithmeticNs16 A dep}
    (hf : ∀ b ∈ s, constantCoeff (f b) = 1) :
    (∏ b ∈ s, f b).coeff (Finsupp.single v 1) = ∑ b ∈ s, (f b).coeff (Finsupp.single v 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, coeff_one, if_neg]
    exact fun h => Finsupp.single_ne_zero.2 one_ne_zero h.symm
  | insert b s hb ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.prod_insert hb, Finset.sum_insert hb, coeff_eq_lem_456, ih hf.2, hf.1, map_prod,
      Finset.prod_eq_one hf.2, mul_one, one_mul]

variable [Fact p.Prime] [Fintype ι]

variable (p dep A) in
def card_sum_dvd_lem : Submonoid (CoreArithmeticNs16 A dep) where
  carrier := {T | WittSubspaceFacNs p T}
  one_mem' := ⟨map_one _, fun _ _ _ _ _ => by simp only [map_one, mul_one]⟩
  mul_mem' := fun hP hQ =>
    ⟨by rw [map_mul, hP.zero, hQ.zero, one_mul], fun S _ _ x y => by
      simp only [map_mul, hP.add, hQ.add]; ring⟩

omit [DecidableEq ι] [Fintype ι] in
theorem prime_coeff_iff_lem {T : CoreArithmeticNs16 A dep} : T ∈ card_sum_dvd_lem p dep A ↔ WittSubspaceFacNs p T := Iff.rfl

variable (K : Type) [CommRing K] [Algebra K A] {T : CoreArithmeticNs16 A dep}

omit [Fact p.Prime] [Fintype ι] in
theorem submodule_coeff_mem_lem (T : CoreArithmeticNs16 A dep) (I : CombinatoricsGraphNs4 dep) : T.coeff I ∈ IsSubmoduleCoeffAbsExistsPred2 p K T (absDef_436 p I) :=
  Submodule.subset_span ⟨I, rfl, rfl⟩

theorem matrix_linear_prop_lem_1808 (h : WittSubspaceFacNs p T) : SetLike.GradedMonoid (IsSubmoduleCoeffAbsExistsPred2 p K T) where
  one_mem := by
    simpa only [show T.coeff 0 = 1 from h.zero, witt_subspace_eq_zero_lem_90] using submodule_coeff_mem_lem (p := p) K T 0
  mul_mem := fun _ _ _ _ hx hy => h.matrix_linear_mem_lem_20 K hx hy

theorem coeff_eq_lem_974 (hp : (p : A) = 0) (h : WittSubspaceFacNs p T) (l : ι) (h0 : 0 < dep l) (k : ℕ)
    (hk : k < dep l) :
    T.coeff (Finsupp.single (polynomialRingsDef_42 l k hk) 1) = T.coeff (Finsupp.single (polynomialRingsDef_42 l 0 h0) 1) ^ p ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_one]
  | succ k ih =>
    calc _ = T.coeff (Finsupp.single (polynomialRingsDef_42 l k (by omega)) 1) ^ p := (h.coeff_eq_lem_20 hp l k 1 hk).symm
      _ = _ := by rw [ih, ← pow_mul, ← pow_succ]

theorem coeff_eq_zero_lem_76 (hp : (p : A) = 0) (h : WittSubspaceFacNs p T) (l : ι) (h0 : 0 < dep l) :
    T.coeff (Finsupp.single (polynomialRingsDef_42 l 0 h0) 1) ^ p ^ dep l = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = dep l := ⟨dep l - 1, by omega⟩
  have e : p ^ dep l = p ^ k * p := by rw [← hk, pow_succ]
  rw [e, pow_mul, ← coeff_eq_lem_974 hp h l h0 k (by omega)]
  exact h.coeff_eq_zero_lem_302 hp (polynomialRingsDef_42 l k (by omega)) hk one_ne_zero

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceFrobeniusNs
