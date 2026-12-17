import Mathlib
import Reductions.Derivation.DerivationKaehlerSubmoduleMem3
import Reductions.Submodule.SubmoduleIdealLocalRing

namespace AuxNs6572

open IsLocalRing

noncomputable def derivationSumDef_13 (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] (x : ι → R) (D : ι → Derivation k R R) : Derivation k R R :=
  ∑ i, x i • D i

private theorem sum_eq_of_derivation_lem_17 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} (s : Finset ι) (x : ι → R) (D : ι → Derivation k R R) (a : R) :
    (∑ i ∈ s, x i • D i) a = ∑ i ∈ s, x i * D i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply,
        Derivation.smul_apply, smul_eq_mul, ih]

theorem sum_eq_of_derivation_lem_27 (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] (x : ι → R) (D : ι → Derivation k R R) (a : R) :
    derivationSumDef_13 k x D a = ∑ i, x i * D i a := by
  show (∑ i, x i • D i) a = ∑ i, x i * D i a
  exact sum_eq_of_derivation_lem_17 k Finset.univ x D a

theorem ideal_mem_of_derivation_lem_7 (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] (x : ι → R) (D : ι → Derivation k R R) (a : R) :
    derivationSumDef_13 k x D a ∈ Ideal.span (Set.range x) := by
  rw [sum_eq_of_derivation_lem_27]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem eq_of_derivation_lem_382 (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) (j : ι) :
    derivationSumDef_13 k x D (x j) = x j := by
  rw [sum_eq_of_derivation_lem_27]
  simp [hD]

private theorem ideal_mem_of_derivation_lem_5 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) {f : R}
    (hf : f ∈ Ideal.span (Set.range x)) :
    derivationSumDef_13 k x D f - f ∈ Ideal.span (Set.range x) ^ 2 := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨j, rfl⟩ := hg
      rw [eq_of_derivation_lem_382 k x D hD j, sub_self]
      exact Submodule.zero_mem _
  | zero =>
      rw [map_zero, sub_zero]
      exact Submodule.zero_mem _
  | add a b _ _ iha ihb =>
      have key : derivationSumDef_13 k x D (a + b) - (a + b)
          = (derivationSumDef_13 k x D a - a) + (derivationSumDef_13 k x D b - b) := by
        rw [map_add]; ring
      rw [key]
      exact Submodule.add_mem _ iha ihb
  | smul c a ha iha =>
      have key : derivationSumDef_13 k x D (c • a) - c • a
          = c * (derivationSumDef_13 k x D a - a) + a * derivationSumDef_13 k x D c := by
        rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
      rw [key]
      refine Submodule.add_mem _ (Ideal.mul_mem_left _ _ iha) ?_
      have h2 := Ideal.mul_mem_mul ha (ideal_mem_of_derivation_lem_7 k x D c)
      rwa [← pow_two] at h2

private theorem ideal_mem_of_derivation_lem_3 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) (r : ℕ) :
    ∀ f : R, f ∈ Ideal.span (Set.range x) ^ r →
      derivationSumDef_13 k x D f - (r : R) * f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
  induction r with
  | zero =>
      intro f _
      have h := ideal_mem_of_derivation_lem_7 k x D f
      simpa using h
  | succ r ih =>
      intro f hf
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf ?_ ?_
      · intro a ha b hb
        have h_step_8288 := ideal_mem_of_derivation_lem_5 k x D hD hb
        have h_step_38690 := ih a ha
        have h1 : a * (derivationSumDef_13 k x D b - b) ∈ Ideal.span (Set.range x) ^ (r + 2) := by
          have h := Ideal.mul_mem_mul ha h_step_8288
          rwa [← pow_add] at h
        have h2 : (derivationSumDef_13 k x D a - (r : R) * a) * b
            ∈ Ideal.span (Set.range x) ^ (r + 2) := by
          have hb1 : b ∈ Ideal.span (Set.range x) ^ 1 := by rwa [pow_one]
          have h := Ideal.mul_mem_mul h_step_38690 hb1
          have e : r + 1 + 1 = r + 2 := by omega
          rw [← pow_add, e] at h
          exact h
        have key : derivationSumDef_13 k x D (a * b) - ((r + 1 : ℕ) : R) * (a * b)
            = a * (derivationSumDef_13 k x D b - b) + (derivationSumDef_13 k x D a - (r : R) * a) * b := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          push_cast
          ring
        have hres : derivationSumDef_13 k x D (a * b) - ((r + 1 : ℕ) : R) * (a * b)
            ∈ Ideal.span (Set.range x) ^ (r + 2) := by
          rw [key]
          exact Submodule.add_mem _ h1 h2
        exact hres
      · intro y z hy hz
        have key : derivationSumDef_13 k x D (y + z) - ((r + 1 : ℕ) : R) * (y + z)
            = (derivationSumDef_13 k x D y - ((r + 1 : ℕ) : R) * y)
              + (derivationSumDef_13 k x D z - ((r + 1 : ℕ) : R) * z) := by
          rw [map_add]; ring
        have hres : derivationSumDef_13 k x D (y + z) - ((r + 1 : ℕ) : R) * (y + z)
            ∈ Ideal.span (Set.range x) ^ (r + 1 + 1) := by
          rw [key]
          exact Submodule.add_mem _ hy hz
        exact hres

theorem ideal_mem_of_derivation_lem_2 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) (r : ℕ) {f : R}
    (hf : f ∈ Ideal.span (Set.range x) ^ r) :
    derivationSumDef_13 k x D f - (r : R) * f ∈ Ideal.span (Set.range x) ^ (r + 1) :=
  ideal_mem_of_derivation_lem_3 k x D hD r f hf

theorem ideal_mem_of_derivation_lem_6 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) {r : ℕ} (hr : IsUnit ((r : ℕ) : R))
    {f : R} (hf : f ∈ Ideal.span (Set.range x) ^ r)
    (aux_sym_7270 : ∀ i, D i f ∈ Ideal.span (Set.range x) ^ r) :
    f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
  have hgen : ∀ i, x i * D i f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
    intro i
    have hx1 : x i ∈ Ideal.span (Set.range x) ^ 1 := by
      rw [pow_one]
      exact Ideal.subset_span ⟨i, rfl⟩
    have h := Ideal.mul_mem_mul hx1 (aux_sym_7270 i)
    rw [← pow_add, Nat.add_comm 1 r] at h
    exact h
  have h1 : derivationSumDef_13 k x D f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
    rw [sum_eq_of_derivation_lem_27]
    exact Ideal.sum_mem _ fun i _ => hgen i
  have h2 := ideal_mem_of_derivation_lem_2 k x D hD r hf
  have h3 : (r : R) * f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
    have h := Submodule.sub_mem _ h1 h2
    simpa using h
  obtain ⟨u, hu⟩ := hr
  have key : (↑u⁻¹ : R) * ((r : R) * f) = f := by
    rw [← hu, ← mul_assoc, u.inv_mul, one_mul]
  rw [← key]
  exact Ideal.mul_mem_left _ _ h3

theorem ideal_le_of_derivation_lem (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) {r : ℕ} (hr : IsUnit ((r : ℕ) : R))
    {I : Ideal R} (h1 : I ≤ Ideal.span (Set.range x) ^ r)
    (h2 : ¬ I ≤ Ideal.span (Set.range x) ^ (r + 1)) :
    ¬ idealDef_67 k I ≤ Ideal.span (Set.range x) ^ r := by
  intro h
  apply h2
  intro f hf
  exact ideal_mem_of_derivation_lem_6 k x D hD hr (h1 hf)
    (fun i => h (mem_of_derivation_ideal_lem_9 k I (D i) hf))

theorem aux_lem_6696 (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : 1 ≤ n) :
    IsUnit ((n : ℕ) : R) := by
  have aux_sym_1930 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : ((n : ℕ) : R) = algebraMap ℚ R ((n : ℕ) : ℚ) := (map_natCast (algebraMap ℚ R) n).symm
  refine ⟨⟨((n : ℕ) : R), algebraMap ℚ R ((n : ℚ)⁻¹), ?_, ?_⟩, rfl⟩
  · rw [h, ← map_mul, mul_inv_cancel₀ aux_sym_1930, map_one]
  · rw [h, ← map_mul, inv_mul_cancel₀ aux_sym_1930, map_one]

private theorem aux_eq_lem_13084 (n : ℕ) (a : ℕ∞) (h1 : (n : ℕ∞) ≤ a)
    (h2 : ¬ ((n + 1 : ℕ) : ℕ∞) ≤ a) : a = (n : ℕ∞) := by
  rcases eq_top_or_lt_top a with rfl | hlt
  · exact absurd le_top h2
  · lift a to ℕ using hlt.ne
    have hn : n ≤ a := by exact_mod_cast h1
    have hn2 : ¬ (n + 1 ≤ a) := by
      intro hc
      exact h2 (by exact_mod_cast hc)
    have ha : a = n := by omega
    exact_mod_cast ha

theorem eq_of_derivation_ideal_lem_3 (k : Type*) [CommRing k] {R : Type*} [CommRing R] [IsLocalRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R))
    {I : Ideal R} {r : ℕ} (hr : 1 ≤ r) (hI : aux_sym_8641 I = (r : ℕ∞)) :
    aux_sym_8641 (idealDef_67 k I) = ((r - 1 : ℕ) : ℕ∞) := by
  have h_step_55579 : I ≤ IsLocalRing.maximalIdeal R ^ r := (local_ring_iff_of_ideal_lem_4 I r).mp hI.ge
  have h_step_19827 : ¬ I ≤ IsLocalRing.maximalIdeal R ^ (r + 1) := by
    intro hc
    have h := (local_ring_iff_of_ideal_lem_4 I (r + 1)).mpr hc
    rw [hI] at h
    have h' : r + 1 ≤ r := by exact_mod_cast h
    omega
  have h_step_34027 : IsUnit ((r : ℕ) : R) := hunit r hr
  have hnot : ¬ idealDef_67 k I ≤ Ideal.span (Set.range x) ^ r :=
    ideal_le_of_derivation_lem k x D hD h_step_34027 (by rw [hx]; exact h_step_55579) (by rw [hx]; exact h_step_19827)
  have hle : idealDef_67 k I ≤ IsLocalRing.maximalIdeal R ^ (r - 1) :=
    le_of_ideal_lem_78 k h_step_55579
  have h1 : ((r - 1 : ℕ) : ℕ∞) ≤ aux_sym_8641 (idealDef_67 k I) :=
    (local_ring_iff_of_ideal_lem_4 _ (r - 1)).mpr hle
  have h2 : ¬ (((r - 1) + 1 : ℕ) : ℕ∞) ≤ aux_sym_8641 (idealDef_67 k I) := by
    intro hc
    have h := (local_ring_iff_of_ideal_lem_4 _ ((r - 1) + 1)).mp hc
    apply hnot
    rw [hx]
    have h_step_12771 : (r - 1) + 1 = r := by omega
    rwa [h_step_12771] at h
  exact aux_eq_lem_13084 (r - 1) _ h1 h2

theorem eq_of_derivation_ideal_lem_9 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [IsLocalRing R] [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R)
    (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R))
    {I : Ideal R} {r : ℕ} (hI : aux_sym_8641 I = (r : ℕ∞)) {j : ℕ} (hj : j ≤ r) :
    aux_sym_8641 (idealDef_43 k j I) = ((r - j : ℕ) : ℕ∞) := by
  revert hj
  induction j with
  | zero =>
      intro _
      rw [eq_of_ideal_lem_76, Nat.sub_zero]
      exact hI
  | succ j ih =>
      intro hj
      have hj' : j ≤ r := by omega
      have h_step_22851 := ih hj'
      have h1 : 1 ≤ r - j := by omega
      have h := eq_of_derivation_ideal_lem_3 k x D hD hx hunit h1 h_step_22851
      rw [eq_of_ideal_lem_29]
      have heq : r - j - 1 = r - (j + 1) := by omega
      rwa [heq] at h

theorem eq_of_derivation_ideal_lem_5 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [IsLocalRing R] [Algebra k R] [Algebra ℚ R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    {I : Ideal R} {r : ℕ} (hr : 1 ≤ r) (hI : aux_sym_8641 I = (r : ℕ∞)) :
    aux_sym_8641 (idealDef_67 k I) = ((r - 1 : ℕ) : ℕ∞) :=
  eq_of_derivation_ideal_lem_3 k x D hD hx (fun _ hn => aux_lem_6696 R hn) hr hI

theorem eq_of_derivation_ideal_lem_6 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [IsLocalRing R] [Algebra k R] [Algebra ℚ R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    {I : Ideal R} {r : ℕ} (hI : aux_sym_8641 I = (r : ℕ∞)) {j : ℕ} (hj : j ≤ r) :
    aux_sym_8641 (idealDef_43 k j I) = ((r - j : ℕ) : ℕ∞) :=
  eq_of_derivation_ideal_lem_9 k x D hD hx (fun _ hn => aux_lem_6696 R hn) hI hj

end AuxNs6572
