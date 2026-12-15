module
public import Proofs.MatrixLinear.WittSubspaceNs1048CommWittSubspaceFac

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceFrobeniusNs
open MvPolynomial

variable {p : ℕ} {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def polynomialRingsDef_42 (l : ι) (k : ℕ) (h : k < dep l) : ConvexMeasureNs106 dep := ⟨(l, k), h⟩

theorem witt_subspace_eq_zero_lem_90 : absDef_436 p (0 : CombinatoricsGraphNs4 dep) = 0 := funext fun _ => map_zero _

theorem witt_subspace_eq_lem_1726 (I J : CombinatoricsGraphNs4 dep) : absDef_436 p (I + J) = absDef_436 p I + absDef_436 p J := funext fun _ => map_add _ _ _

theorem matrix_linear_eq_lem_1474 (n : ℕ) (I : CombinatoricsGraphNs4 dep) : absDef_436 p (n • I) = n • absDef_436 p I := funext fun _ => map_nsmul _ _ _

theorem witt_subspace_eq_lem_458 (v : ConvexMeasureNs106 dep) (s : ℕ) : absDef_436 p (Finsupp.single v s) = Pi.single v.1.1 (s * p ^ v.1.2) := by
  funext l
  rw [absDef_436, Finsupp.weight_single, Pi.single_apply]
  by_cases h : v.1.1 = l
  · simp [h]
  · simp [h, Ne.symm h]

theorem matrix_linear_eq_lem_4486 (l : ι) (k : ℕ) (h : k < dep l) (s : ℕ) :
    absDef_436 p (Finsupp.single (polynomialRingsDef_42 l k h) s) = Pi.single l (s * p ^ k) :=
  witt_subspace_eq_lem_458 _ _

theorem matrix_linear_exists_lem_1136 (hp : 0 < p) {I : CombinatoricsGraphNs4 dep} (hI : I ≠ 0) : ∃ l, 1 ≤ absDef_436 p I l := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Finsupp.ne_iff.1 hI
  have e : I - Finsupp.single v 1 + Finsupp.single v 1 = I :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 core_arithmetic_eq_lem_15176))
  refine ⟨v.1.1, ?_⟩
  rw [← e, witt_subspace_eq_lem_1726, witt_subspace_eq_lem_458, Pi.add_apply, Pi.single_eq_same, one_mul]
  exact le_add_left (Nat.pow_pos hp)

section iso
variable {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A]

variable (p dep) in
def MatrixLinearNs62 (Φ : (ι → ℕ) → σ) [SetLike.GradedMonoid Φ] : Subsemiring (CoreArithmeticNs16 A dep) where
  carrier := {P | ∀ I, P.coeff I ∈ Φ (absDef_436 p I)}
  zero_mem' := fun _ => zero_mem _
  add_mem' := fun hP hQ I => add_mem (hP I) (hQ I)
  one_mem' := fun I => by
    rw [coeff_one]
    split_ifs with h
    · rw [← h, witt_subspace_eq_zero_lem_90]; exact SetLike.one_mem_graded Φ
    · exact zero_mem _
  mul_mem' := fun hP hQ I => by
    rw [coeff_mul]
    refine sum_mem fun q hq => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, witt_subspace_eq_lem_1726]
    exact SetLike.mul_mem_graded (hP _) (hQ _)

variable {Φ : (ι → ℕ) → σ} [SetLike.GradedMonoid Φ]

theorem coeff_mem_lem_148 {J : CombinatoricsGraphNs4 dep} {a : A} (ha : a ∈ Φ (absDef_436 p J)) : monomial J a ∈ MatrixLinearNs62 p dep Φ := fun I => by
  rw [coeff_monomial]
  split_ifs with h
  · exact h ▸ ha
  · exact zero_mem _

end iso

def IsAbsExistsPred240 (w₀ : ι → ℕ) (ν : A) (w : ι → ℕ) : AddSubmonoid A :=
  AddSubmonoid.closure {x | ∃ s : ℕ, w = s • w₀ ∧ x = ν ^ s}

omit [DecidableEq ι] in
theorem matrix_linear_prop_lem_2024 (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (IsAbsExistsPred240 w₀ ν) where
  one_mem := AddSubmonoid.subset_closure ⟨0, by simp, by simp⟩
  mul_mem := fun w w' x y hx hy => by
    have := AddSubmonoid.mul_mem_mul hx hy
    rw [IsAbsExistsPred240, IsAbsExistsPred240, AddSubmonoid.closure_mul_closure] at this
    refine AddSubmonoid.closure_mono ?_ this
    rintro _ ⟨_, ⟨s, rfl, rfl⟩, _, ⟨t, rfl, rfl⟩, rfl⟩
    exact ⟨s + t, (add_smul _ _ _).symm, (pow_add _ _ _).symm⟩

instance (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (IsAbsExistsPred240 w₀ ν) := matrix_linear_prop_lem_2024 w₀ ν

omit [DecidableEq ι] in
theorem matrix_linear_eq_lem_7982 {w₀ w : ι → ℕ} (h₀ : w₀ ≠ 0) {ν x : A} (hx : x ∈ IsAbsExistsPred240 w₀ ν w) (h0 : x ≠ 0) :
    ∃ s z : ℕ, w = s • w₀ ∧ x = z * ν ^ s := by
  by_cases h : ∃ s : ℕ, w = s • w₀
  · obtain ⟨s, rfl⟩ := h
    have : IsAbsExistsPred240 w₀ ν (s • w₀) ≤ AddSubmonoid.closure {ν ^ s} := by
      refine AddSubmonoid.closure_mono ?_
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨l, hl⟩ := Function.ne_iff.1 h₀
      rw [Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hl) (congrFun ht l), Set.mem_singleton_iff]
    obtain ⟨z, rfl⟩ := AddSubmonoid.mem_closure_singleton.1 (this hx)
    exact ⟨s, z, rfl, nsmul_eq_mul _ _⟩
  · have : IsAbsExistsPred240 w₀ ν w ≤ ⊥ := AddSubmonoid.closure_le.2 fun _ ⟨s, hs, _⟩ => absurd ⟨s, hs⟩ h
    exact absurd (AddSubmonoid.mem_bot.1 (this hx)) h0

omit [DecidableEq ι] in
theorem coeff_eq_lem_456 (v : ConvexMeasureNs106 dep) (P Q : CoreArithmeticNs16 A dep) :
    (P * Q).coeff (Finsupp.single v 1) =
      P.coeff (Finsupp.single v 1) * constantCoeff Q + constantCoeff P * Q.coeff (Finsupp.single v 1) := by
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
  | empty => simp [coeff_one, (Finsupp.single_ne_zero.2 one_ne_zero).symm]
  | insert b s hb ih =>
    have hs : ∀ b ∈ s, constantCoeff (f b) = 1 := fun b h => hf b (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hb, Finset.sum_insert hb, coeff_eq_lem_456, ih hs, map_prod,
      Finset.prod_eq_one hs, hf b (Finset.mem_insert_self _ _), mul_one, one_mul]

variable [Fact p.Prime] [Fintype ι]

variable (p dep A) in
def card_sum_dvd_lem : Submonoid (CoreArithmeticNs16 A dep) where
  carrier := {T | WittSubspaceFacNs p T}
  one_mem' := ⟨map_one _, fun _ _ _ _ _ => by simp⟩
  mul_mem' := fun hP hQ =>
    ⟨by rw [map_mul, hP.zero, hQ.zero, mul_one], fun S _ _ x y => by
      rw [map_mul, map_mul, map_mul, hP.add, hQ.add]; ring⟩

omit [DecidableEq ι] [Fintype ι] in
theorem prime_coeff_iff_lem {T : CoreArithmeticNs16 A dep} : T ∈ card_sum_dvd_lem p dep A ↔ WittSubspaceFacNs p T := Iff.rfl

variable (K : Type) [CommRing K] [Algebra K A] {T : CoreArithmeticNs16 A dep}

omit [Fact p.Prime] [Fintype ι] in
theorem submodule_coeff_mem_lem (T : CoreArithmeticNs16 A dep) (I : CombinatoricsGraphNs4 dep) : T.coeff I ∈ IsSubmoduleCoeffAbsExistsPred2 p K T (absDef_436 p I) :=
  Submodule.subset_span ⟨I, rfl, rfl⟩

theorem matrix_linear_prop_lem_1808 (h : WittSubspaceFacNs p T) : SetLike.GradedMonoid (IsSubmoduleCoeffAbsExistsPred2 p K T) where
  one_mem := by
    have := submodule_coeff_mem_lem (p := p) K T 0
    rwa [witt_subspace_eq_zero_lem_90, ← constantCoeff_eq, h.zero] at this
  mul_mem := fun _ _ _ _ hx hy => h.matrix_linear_mem_lem_20 K hx hy

theorem coeff_eq_lem_974 (hp : (p : A) = 0) (h : WittSubspaceFacNs p T) (l : ι) (h0 : 0 < dep l) (k : ℕ) (hk : k < dep l) :
    T.coeff (Finsupp.single (polynomialRingsDef_42 l k hk) 1) = T.coeff (Finsupp.single (polynomialRingsDef_42 l 0 h0) 1) ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ← ih (by omega)]
    exact (h.coeff_eq_lem_20 hp l k 1 hk).symm

theorem coeff_eq_zero_lem_76 (hp : (p : A) = 0) (h : WittSubspaceFacNs p T) (l : ι) (h0 : 0 < dep l) :
    T.coeff (Finsupp.single (polynomialRingsDef_42 l 0 h0) 1) ^ p ^ dep l = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, dep l = k + 1 := ⟨dep l - 1, by omega⟩
  have := h.coeff_eq_zero_lem_302 hp (polynomialRingsDef_42 l k (by omega)) hk.symm one_ne_zero
  rw [coeff_eq_lem_974 hp h l h0, ← pow_mul, ← pow_succ, ← hk] at this
  exact this

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceFrobeniusNs
