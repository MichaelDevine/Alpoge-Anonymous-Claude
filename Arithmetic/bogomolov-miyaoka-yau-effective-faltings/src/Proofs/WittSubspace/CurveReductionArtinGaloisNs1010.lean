module
public import Proofs.WittSubspace.CurveReductionInfPlaceFinPart2
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3732

@[expose] public section

noncomputable section

open PlacedTensorLiouville

namespace Arithmetic2.CurveReduction

abbrev ArtinGaloisNs1010 (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : Type := A →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)

abbrev PrimePrimeStruct2 (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : Type := ArtinGaloisNs1010 p A → MatrixLinearNs370.AlgClosureLoc6 p

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

def ArtinGaloisNs1010.combinatoricsGraphDef_30 (x : ArtinGaloisNs1010 p A) : A →+* MatrixLinearNs370.AlgClosureLoc6 p := WittVector.constantCoeff.comp x

variable (p) in
def IsWittSubspaceLtPred : A →+* PrimePrimeStruct2 p A := RingHom.pi fun x => x.combinatoricsGraphDef_30

variable (p) in
def IsMvpolyPolyWeightedHomogEqPred2 (a : A) : PrimePrimeStruct2 p A := fun x => (x a).coeff 1

@[simp] theorem submodule_coeff_eq_lem (a : A) (x : ArtinGaloisNs1010 p A) : IsWittSubspaceLtPred p a x = (x a).coeff 0 := rfl

variable (p) in
def wittSubmoduleWittDef_2 (Z : Set A) (n : ℕ) : Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (PrimePrimeStruct2 p A) :=
  Submodule.span _ {r | ∃ s t : Multiset A, (∀ z ∈ s, z ∈ Z) ∧ (∀ z ∈ t, z ∈ Z) ∧ s.card + p * t.card ≤ n ∧
    r = (s.map (IsWittSubspaceLtPred p)).prod * (t.map (IsMvpolyPolyWeightedHomogEqPred2 p)).prod}

variable {Z Z' : Set A} {m n : ℕ}

theorem submodule_le_lem_70 (IsConvexMeasureExistsPred82 : Z ⊆ Z') (h : m ≤ n) : wittSubmoduleWittDef_2 p Z m ≤ wittSubmoduleWittDef_2 p Z' n := by
  refine Submodule.span_mono ?_
  rintro _ ⟨s, t, hs, ht, hc, rfl⟩
  exact ⟨s, t, fun z hz => IsConvexMeasureExistsPred82 (hs z hz), fun z hz => IsConvexMeasureExistsPred82 (ht z hz), hc.trans h, rfl⟩

theorem witt_subspace_mem_lem_490 : (1 : PrimePrimeStruct2 p A) ∈ wittSubmoduleWittDef_2 p Z 0 := by
  refine Submodule.subset_span ⟨0, 0, by simp, by simp, by simp, by simp⟩

theorem witt_subspace_mem_lem_228 {r s : PrimePrimeStruct2 p A} (hr : r ∈ wittSubmoduleWittDef_2 p Z m) (hs : s ∈ wittSubmoduleWittDef_2 p Z n) :
    r * s ∈ wittSubmoduleWittDef_2 p Z (m + n) := by
  have h := Submodule.mul_mem_mul hr hs
  unfold wittSubmoduleWittDef_2 at h ⊢
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨s₁, t₁, hs₁, ht₁, hc₁, rfl⟩, _, ⟨s₂, t₂, hs₂, ht₂, hc₂, rfl⟩, rfl⟩
  refine ⟨s₁ + s₂, t₁ + t₂, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases Multiset.mem_add.1 hz with hz | hz
    exacts [hs₁ z hz, hs₂ z hz]
  · intro z hz
    rcases Multiset.mem_add.1 hz with hz | hz
    exacts [ht₁ z hz, ht₂ z hz]
  · rw [Multiset.card_add, Multiset.card_add, mul_add]
    omega
  · simp only [Multiset.map_add, Multiset.prod_add]
    ring

theorem witt_subspace_eq_of_witt_abs_lem {r : PrimePrimeStruct2 p A} (hr : r ∈ wittSubmoduleWittDef_2 p Z m) (n : ℕ) : r ^ n ∈ wittSubmoduleWittDef_2 p Z (n * m) := by
  induction n with
  | zero => simpa using witt_subspace_mem_lem_490
  | succ n ih => simpa [pow_succ, add_mul] using witt_subspace_mem_lem_228 ih hr

theorem card_prod_mem_lem_12 {ι : Type} (s : Finset ι) {r : ι → PrimePrimeStruct2 p A} {m : ι → ℕ}
    (hr : ∀ i ∈ s, r i ∈ wittSubmoduleWittDef_2 p Z (m i)) : ∏ i ∈ s, r i ∈ wittSubmoduleWittDef_2 p Z (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_subspace_mem_lem_490
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact witt_subspace_mem_lem_228 (hr i (Finset.mem_insert_self i s))
      (ih fun j hj => hr j (Finset.mem_insert_of_mem hj))

theorem submodule_mem_lem_422 {z : A} (hz : z ∈ Z) : IsWittSubspaceLtPred p z ∈ wittSubmoduleWittDef_2 p Z 1 := by
  refine Submodule.subset_span ⟨{z}, 0, by simpa using hz, by simp, by simp, by simp⟩

theorem submodule_mem_lem_48 {z : A} (hz : z ∈ Z) : IsMvpolyPolyWeightedHomogEqPred2 p z ∈ wittSubmoduleWittDef_2 p Z p := by
  refine Submodule.subset_span ⟨0, {z}, by simp, by simpa using hz, by simp, by simp⟩

variable (p Z) in
def wittSubspaceDef_948 : CoreArithmeticNs3732 (PrimePrimeStruct2 p A) where
  F a b := if a < 0 then ⊥ else (wittSubmoduleWittDef_2 p Z (a.toNat + p * b)).toAddSubgroup
  mono := by
    intro a a' b b' ha hb
    by_cases h : a < 0
    · simp [h]
    · have h' : ¬ a' < 0 := by omega
      simp only [h, h', ↓reduceIte]
      refine Submodule.toAddSubgroup_mono (submodule_le_lem_70 subset_rfl ?_)
      have := Nat.mul_le_mul_left p hb
      omega
  eq_zero_of_neg := by
    intro a b t ha ht
    simpa [ha] using ht
  one_mem := by simpa using (witt_subspace_mem_lem_490 : (1 : PrimePrimeStruct2 p A) ∈ wittSubmoduleWittDef_2 p Z 0)
  mul_mem := by
    intro a a' b b' s t hs ht
    by_cases ha : a < 0
    · simp [ha] at hs
      simp [hs]
    by_cases ha' : a' < 0
    · simp [ha'] at ht
      simp [ht]
    have h : ¬ a + a' < 0 := by omega
    simp only [ha, ha', h, ↓reduceIte, Submodule.mem_toAddSubgroup] at hs ht ⊢
    refine submodule_le_lem_70 subset_rfl ?_ (witt_subspace_mem_lem_228 hs ht)
    rw [mul_add]
    omega

theorem submodule_iff_lem_26 {a b : ℕ} {r : PrimePrimeStruct2 p A} : r ∈ (wittSubspaceDef_948 p Z).F a b ↔ r ∈ wittSubmoduleWittDef_2 p Z (a + p * b) := by
  simp only [wittSubspaceDef_948, show ¬ (a : ℤ) < 0 by omega, ↓reduceIte, Int.toNat_natCast, Submodule.mem_toAddSubgroup]

def IsPrimeExistsPred70 {φ : Type} (Z : φ → Set A) (β : φ → A) : Prop :=
  ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : ArtinGaloisNs1010 p A, ∃ Φ : PrimePrimeStruct2 p A, Φ x₀ ≠ 0 ∧
    ∀ f, ∃ r ∈ wittSubmoduleWittDef_2 p (Z f) (k * p), Φ = IsWittSubspaceLtPred p (β f) ^ p * r

end Arithmetic2.CurveReduction
