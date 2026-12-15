import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart10
import Reductions.MatrixLinear.SchemesCurvesNs936IdealAbsIdeal

namespace SchemesCurvesNs936

open IsLocalRing

noncomputable def matrixLinearDef_1246 (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] (x : ι → R) (D : ι → Derivation k R R) : Derivation k R R :=
  ∑ i, x i • D i

private theorem sum_eq_lem_1534 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} (s : Finset ι) (x : ι → R) (D : ι → Derivation k R R) (a : R) :
    (∑ i ∈ s, x i • D i) a = ∑ i ∈ s, x i * D i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply,
        Derivation.smul_apply, smul_eq_mul, ih]

theorem sum_eq_lem_2206 (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] (x : ι → R) (D : ι → Derivation k R R) (a : R) :
    matrixLinearDef_1246 k x D a = ∑ i, x i * D i a := by
  show (∑ i, x i • D i) a = ∑ i, x i * D i a
  exact sum_eq_lem_1534 k Finset.univ x D a

theorem ideal_mem_lem_214 (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] (x : ι → R) (D : ι → Derivation k R R) (a : R) :
    matrixLinearDef_1246 k x D a ∈ Ideal.span (Set.range x) := by
  rw [sum_eq_lem_2206]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem matrix_linear_eq_lem_7274 (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) (j : ι) :
    matrixLinearDef_1246 k x D (x j) = x j := by
  rw [sum_eq_lem_2206]
  simp [hD]

private theorem ideal_mem_lem_188 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) {f : R}
    (hf : f ∈ Ideal.span (Set.range x)) :
    matrixLinearDef_1246 k x D f - f ∈ Ideal.span (Set.range x) ^ 2 := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨j, rfl⟩ := hg
      rw [matrix_linear_eq_lem_7274 k x D hD j, sub_self]
      exact Submodule.zero_mem _
  | zero =>
      rw [map_zero, sub_zero]
      exact Submodule.zero_mem _
  | add a b _ _ iha ihb =>
      have key : matrixLinearDef_1246 k x D (a + b) - (a + b)
          = (matrixLinearDef_1246 k x D a - a) + (matrixLinearDef_1246 k x D b - b) := by
        rw [map_add]; ring
      rw [key]
      exact Submodule.add_mem _ iha ihb
  | smul c a ha iha =>
      have key : matrixLinearDef_1246 k x D (c • a) - c • a
          = c * (matrixLinearDef_1246 k x D a - a) + a * matrixLinearDef_1246 k x D c := by
        rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
      rw [key]
      refine Submodule.add_mem _ (Ideal.mul_mem_left _ _ iha) ?_
      have h2 := Ideal.mul_mem_mul ha (ideal_mem_lem_214 k x D c)
      rwa [← pow_two] at h2

private theorem ideal_mem_lem_84 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) (r : ℕ) :
    ∀ f : R, f ∈ Ideal.span (Set.range x) ^ r →
      matrixLinearDef_1246 k x D f - (r : R) * f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
  induction r with
  | zero =>
      intro f _
      have h := ideal_mem_lem_214 k x D f
      simpa using h
  | succ r ih =>
      intro f hf
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf ?_ ?_
      · intro a ha b hb
        have h_mem_hyp_680 := ideal_mem_lem_188 k x D hD hb
        have h_mem_hyp_2988 := ih a ha
        have h1 : a * (matrixLinearDef_1246 k x D b - b) ∈ Ideal.span (Set.range x) ^ (r + 2) := by
          have h := Ideal.mul_mem_mul ha h_mem_hyp_680
          rwa [← pow_add] at h
        have h2 : (matrixLinearDef_1246 k x D a - (r : R) * a) * b
            ∈ Ideal.span (Set.range x) ^ (r + 2) := by
          have hb1 : b ∈ Ideal.span (Set.range x) ^ 1 := by rwa [pow_one]
          have h := Ideal.mul_mem_mul h_mem_hyp_2988 hb1
          have e : r + 1 + 1 = r + 2 := by omega
          rw [← pow_add, e] at h
          exact h
        have key : matrixLinearDef_1246 k x D (a * b) - ((r + 1 : ℕ) : R) * (a * b)
            = a * (matrixLinearDef_1246 k x D b - b) + (matrixLinearDef_1246 k x D a - (r : R) * a) * b := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          push_cast
          ring
        have hres : matrixLinearDef_1246 k x D (a * b) - ((r + 1 : ℕ) : R) * (a * b)
            ∈ Ideal.span (Set.range x) ^ (r + 2) := by
          rw [key]
          exact Submodule.add_mem _ h1 h2
        exact hres
      · intro y z hy hz
        have key : matrixLinearDef_1246 k x D (y + z) - ((r + 1 : ℕ) : R) * (y + z)
            = (matrixLinearDef_1246 k x D y - ((r + 1 : ℕ) : R) * y)
              + (matrixLinearDef_1246 k x D z - ((r + 1 : ℕ) : R) * z) := by
          rw [map_add]; ring
        have hres : matrixLinearDef_1246 k x D (y + z) - ((r + 1 : ℕ) : R) * (y + z)
            ∈ Ideal.span (Set.range x) ^ (r + 1 + 1) := by
          rw [key]
          exact Submodule.add_mem _ hy hz
        exact hres

theorem ideal_mem_lem_80 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) (r : ℕ) {f : R}
    (hf : f ∈ Ideal.span (Set.range x) ^ r) :
    matrixLinearDef_1246 k x D f - (r : R) * f ∈ Ideal.span (Set.range x) ^ (r + 1) :=
  ideal_mem_lem_84 k x D hD r f hf

theorem ideal_mem_lem_204 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) {r : ℕ} (hr : IsUnit ((r : ℕ) : R))
    {f : R} (hf : f ∈ Ideal.span (Set.range x) ^ r)
    (artin_galois_eq_lem_6832 : ∀ i, D i f ∈ Ideal.span (Set.range x) ^ r) :
    f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
  have hgen : ∀ i, x i * D i f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
    intro i
    have hx1 : x i ∈ Ideal.span (Set.range x) ^ 1 := by
      rw [pow_one]
      exact Ideal.subset_span ⟨i, rfl⟩
    have h := Ideal.mul_mem_mul hx1 (artin_galois_eq_lem_6832 i)
    rw [← pow_add, Nat.add_comm 1 r] at h
    exact h
  have h1 : matrixLinearDef_1246 k x D f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
    rw [sum_eq_lem_2206]
    exact Ideal.sum_mem _ fun i _ => hgen i
  have h2 := ideal_mem_lem_80 k x D hD r hf
  have h3 : (r : R) * f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
    have h := Submodule.sub_mem _ h1 h2
    simpa using h
  obtain ⟨u, hu⟩ := hr
  have key : (↑u⁻¹ : R) * ((r : R) * f) = f := by
    rw [← hu, ← mul_assoc, u.inv_mul, one_mul]
  rw [← key]
  exact Ideal.mul_mem_left _ _ h3

theorem ideal_le_lem_46 (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) {r : ℕ} (hr : IsUnit ((r : ℕ) : R))
    {I : Ideal R} (h1 : I ≤ Ideal.span (Set.range x) ^ r)
    (h2 : ¬ I ≤ Ideal.span (Set.range x) ^ (r + 1)) :
    ¬ idealIdealDef_28 k I ≤ Ideal.span (Set.range x) ^ r := by
  intro h
  apply h2
  intro f hf
  exact ideal_mem_lem_204 k x D hD hr (h1 hf)
    (fun i => h (schemes_curves_mem_of_ideal_lem_52 k I (D i) hf))

theorem matrix_linear_prop_lem_476 (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : 1 ≤ n) :
    IsUnit ((n : ℕ) : R) := by
  have core_arithmetic_le_lem_1142 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : ((n : ℕ) : R) = algebraMap ℚ R ((n : ℕ) : ℚ) := (map_natCast (algebraMap ℚ R) n).symm
  refine ⟨⟨((n : ℕ) : R), algebraMap ℚ R ((n : ℚ)⁻¹), ?_, ?_⟩, rfl⟩
  · rw [h, ← map_mul, mul_inv_cancel₀ core_arithmetic_le_lem_1142, map_one]
  · rw [h, ← map_mul, inv_mul_cancel₀ core_arithmetic_le_lem_1142, map_one]

private theorem matrix_linear_eq_lem_11142 (n : ℕ) (a : ℕ∞) (h1 : (n : ℕ∞) ≤ a)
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

theorem matrix_linear_eq_of_ideal_lem_12 (k : Type*) [CommRing k] {R : Type*} [CommRing R] [IsLocalRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R))
    {I : Ideal R} {r : ℕ} (hr : 1 ≤ r) (hI : IsIdealAbsIdealIffPred4 I = (r : ℕ∞)) :
    IsIdealAbsIdealIffPred4 (idealIdealDef_28 k I) = ((r - 1 : ℕ) : ℕ∞) := by
  have h_step_hyp_62788 : I ≤ IsLocalRing.maximalIdeal R ^ r := (ideal_iff_lem_92 I r).mp hI.ge
  have h_ideal_le_hyp_6 : ¬ I ≤ IsLocalRing.maximalIdeal R ^ (r + 1) := by
    intro hc
    have h := (ideal_iff_lem_92 I (r + 1)).mpr hc
    rw [hI] at h
    have h' : r + 1 ≤ r := by exact_mod_cast h
    omega
  have h_step_hyp_38542 : IsUnit ((r : ℕ) : R) := hunit r hr
  have hnot : ¬ idealIdealDef_28 k I ≤ Ideal.span (Set.range x) ^ r :=
    ideal_le_lem_46 k x D hD h_step_hyp_38542 (by rw [hx]; exact h_step_hyp_62788) (by rw [hx]; exact h_ideal_le_hyp_6)
  have hle : idealIdealDef_28 k I ≤ IsLocalRing.maximalIdeal R ^ (r - 1) :=
    schemes_curves_le_of_ideal_lem_116 k h_step_hyp_62788
  have h1 : ((r - 1 : ℕ) : ℕ∞) ≤ IsIdealAbsIdealIffPred4 (idealIdealDef_28 k I) :=
    (ideal_iff_lem_92 _ (r - 1)).mpr hle
  have h2 : ¬ (((r - 1) + 1 : ℕ) : ℕ∞) ≤ IsIdealAbsIdealIffPred4 (idealIdealDef_28 k I) := by
    intro hc
    have h := (ideal_iff_lem_92 _ ((r - 1) + 1)).mp hc
    apply hnot
    rw [hx]
    have h_eq_hyp_2206 : (r - 1) + 1 = r := by omega
    rwa [h_eq_hyp_2206] at h
  exact matrix_linear_eq_lem_11142 (r - 1) _ h1 h2

theorem matrix_linear_eq_of_ideal_lem_68 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [IsLocalRing R] [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R)
    (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R))
    {I : Ideal R} {r : ℕ} (hI : IsIdealAbsIdealIffPred4 I = (r : ℕ∞)) {j : ℕ} (hj : j ≤ r) :
    IsIdealAbsIdealIffPred4 (idealAbsDef_12 k j I) = ((r - j : ℕ) : ℕ∞) := by
  revert hj
  induction j with
  | zero =>
      intro _
      rw [schemes_curves_eq_of_ideal_lem_372, Nat.sub_zero]
      exact hI
  | succ j ih =>
      intro hj
      have hj' : j ≤ r := by omega
      have h_le_hyp_6356 := ih hj'
      have h1 : 1 ≤ r - j := by omega
      have h := matrix_linear_eq_of_ideal_lem_12 k x D hD hx hunit h1 h_le_hyp_6356
      rw [schemes_curves_eq_of_ideal_lem_148]
      have heq : r - j - 1 = r - (j + 1) := by omega
      rwa [heq] at h

theorem matrix_linear_eq_of_ideal_lem_36 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [IsLocalRing R] [Algebra k R] [Algebra ℚ R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    {I : Ideal R} {r : ℕ} (hr : 1 ≤ r) (hI : IsIdealAbsIdealIffPred4 I = (r : ℕ∞)) :
    IsIdealAbsIdealIffPred4 (idealIdealDef_28 k I) = ((r - 1 : ℕ) : ℕ∞) :=
  matrix_linear_eq_of_ideal_lem_12 k x D hD hx (fun _ hn => matrix_linear_prop_lem_476 R hn) hr hI

theorem matrix_linear_eq_of_ideal_lem_40 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [IsLocalRing R] [Algebra k R] [Algebra ℚ R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    {I : Ideal R} {r : ℕ} (hI : IsIdealAbsIdealIffPred4 I = (r : ℕ∞)) {j : ℕ} (hj : j ≤ r) :
    IsIdealAbsIdealIffPred4 (idealAbsDef_12 k j I) = ((r - j : ℕ) : ℕ∞) :=
  matrix_linear_eq_of_ideal_lem_68 k x D hD hx (fun _ hn => matrix_linear_prop_lem_476 R hn) hI hj

end SchemesCurvesNs936
