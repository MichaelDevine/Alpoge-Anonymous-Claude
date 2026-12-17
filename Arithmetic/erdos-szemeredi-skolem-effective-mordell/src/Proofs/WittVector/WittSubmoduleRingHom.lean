module
public import Proofs.NumberField.NumberFieldPlaceMvpoly76
public import Proofs.Polynomial.PolyFinsetCoeffDefs

@[expose] public section

noncomputable section

open aux_sym_4249

namespace aux_sym_5167.aux_sym_3096

abbrev AuxNs2342 (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : Type := A →+* WittVector p (aux_sym_1256.aux_sym_7932 p)

abbrev primeDef_94 (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : Type := AuxNs2342 p A → aux_sym_1256.aux_sym_7932 p

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

def AuxNs2342.aux_sym_269 (x : AuxNs2342 p A) : A →+* aux_sym_1256.aux_sym_7932 p := WittVector.constantCoeff.comp x

variable (p) in
def aux_decl_236 : A →+* primeDef_94 p A := RingHom.pi fun x => x.aux_sym_269

variable (p) in
def auxDef_6998 (a : A) : primeDef_94 p A := fun x => (x a).coeff 1

@[simp] theorem coeff_eq_lem_84 (a : A) (x : AuxNs2342 p A) : aux_decl_236 p a x = (x a).coeff 0 := rfl

variable (p) in
def submoduleDef_114 (Z : Set A) (n : ℕ) : Submodule (aux_sym_1256.aux_sym_7932 p) (primeDef_94 p A) :=
  Submodule.span _ {r | ∃ s t : Multiset A, (∀ z ∈ s, z ∈ Z) ∧ (∀ z ∈ t, z ∈ Z) ∧ s.card + p * t.card ≤ n ∧
    r = (s.map (aux_decl_236 p)).prod * (t.map (auxDef_6998 p)).prod}

variable {Z Z' : Set A} {m n : ℕ}

theorem aux_lem_8859 (aux_sym_5944 : Z ⊆ Z') (h : m ≤ n) : submoduleDef_114 p Z m ≤ submoduleDef_114 p Z' n := by
  refine Submodule.span_mono ?_
  rintro _ ⟨s, t, hs, ht, hc, rfl⟩
  exact ⟨s, t, fun z hz => aux_sym_5944 (hs z hz), fun z hz => aux_sym_5944 (ht z hz), hc.trans h, rfl⟩

theorem aux_mem_lem_2056 : (1 : primeDef_94 p A) ∈ submoduleDef_114 p Z 0 := by
  refine Submodule.subset_span ⟨0, 0, by simp, by simp, by simp, by simp⟩

theorem aux_mem_lem_1003 {r s : primeDef_94 p A} (hr : r ∈ submoduleDef_114 p Z m) (hs : s ∈ submoduleDef_114 p Z n) :
    r * s ∈ submoduleDef_114 p Z (m + n) := by
  have h := Submodule.mul_mem_mul hr hs
  unfold submoduleDef_114 at h ⊢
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

theorem aux_lem_4412 {r : primeDef_94 p A} (hr : r ∈ submoduleDef_114 p Z m) (n : ℕ) : r ^ n ∈ submoduleDef_114 p Z (n * m) := by
  induction n with
  | zero => simpa using aux_mem_lem_2056
  | succ n ih => simpa [pow_succ, add_mul] using aux_mem_lem_1003 ih hr

theorem prod_mem_lem_14 {ι : Type} (s : Finset ι) {r : ι → primeDef_94 p A} {m : ι → ℕ}
    (hr : ∀ i ∈ s, r i ∈ submoduleDef_114 p Z (m i)) : ∏ i ∈ s, r i ∈ submoduleDef_114 p Z (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_mem_lem_2056
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact aux_mem_lem_1003 (hr i (Finset.mem_insert_self i s))
      (ih fun j hj => hr j (Finset.mem_insert_of_mem hj))

theorem aux_mem_lem_2674 {z : A} (hz : z ∈ Z) : aux_decl_236 p z ∈ submoduleDef_114 p Z 1 := by
  refine Submodule.subset_span ⟨{z}, 0, by simpa using hz, by simp, by simp, by simp⟩

theorem aux_mem_lem_266 {z : A} (hz : z ∈ Z) : auxDef_6998 p z ∈ submoduleDef_114 p Z p := by
  refine Submodule.subset_span ⟨0, {z}, by simp, by simpa using hz, by simp, by simp⟩

variable (p Z) in
def submoduleDef_138 : AuxNs6441 (primeDef_94 p A) where
  F a b := if a < 0 then ⊥ else (submoduleDef_114 p Z (a.toNat + p * b)).toAddSubgroup
  mono := by
    intro a a' b b' ha hb
    by_cases h : a < 0
    · simp [h]
    · have h' : ¬ a' < 0 := by omega
      simp only [h, h', ↓reduceIte]
      refine Submodule.toAddSubgroup_mono (aux_lem_8859 subset_rfl ?_)
      have := Nat.mul_le_mul_left p hb
      omega
  eq_zero_of_neg := by
    intro a b t ha ht
    simpa [ha] using ht
  one_mem := by simpa using (aux_mem_lem_2056 : (1 : primeDef_94 p A) ∈ submoduleDef_114 p Z 0)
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
    refine aux_lem_8859 subset_rfl ?_ (aux_mem_lem_1003 hs ht)
    rw [mul_add]
    omega

theorem aux_iff_lem_211 {a b : ℕ} {r : primeDef_94 p A} : r ∈ (submoduleDef_138 p Z).F a b ↔ r ∈ submoduleDef_114 p Z (a + p * b) := by
  simp only [submoduleDef_138, show ¬ (a : ℤ) < 0 by omega, ↓reduceIte, Int.toNat_natCast, Submodule.mem_toAddSubgroup]

def primeDef_55 {φ : Type} (Z : φ → Set A) (β : φ → A) : Prop :=
  ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : AuxNs2342 p A, ∃ Φ : primeDef_94 p A, Φ x₀ ≠ 0 ∧
    ∀ f, ∃ r ∈ submoduleDef_114 p (Z f) (k * p), Φ = aux_decl_236 p (β f) ^ p * r

end aux_sym_5167.aux_sym_3096
