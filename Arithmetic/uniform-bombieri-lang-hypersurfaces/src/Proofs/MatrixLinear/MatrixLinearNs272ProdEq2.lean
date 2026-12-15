import Mathlib
import Proofs.AbelianHeights.MatrixLinearNs272AbelianHeightsEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs272

open MvPowerSeries AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.Z AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1864 AbelianHeightsNs446.MatrixLinearNs1640.PolynomialRingsNs408

noncomputable section

def prod_eq_lem_2 (a b : Fin 4 → ℕ) : MatrixLinearNs2040 := ∏ i, convexMeasureDef_152 i ^ a i * artinGaloisDef_864 i ^ b i

def IsSubmoduleEqZeroPred4 (J : Finset (Fin 4)) (K : ℕ) (a b : Fin 4 → ℕ) : Prop :=
  (∀ i, i ∉ J → a i = 0 ∧ b i = 0) ∧ ∀ i, 2 * a i + 3 * b i ≤ K

def towerBound (J : Finset (Fin 4)) (K : ℕ) : Submodule ℂ MatrixLinearNs2040 :=
  Submodule.span ℂ {q | ∃ a b, IsSubmoduleEqZeroPred4 J K a b ∧ q = prod_eq_lem_2 a b}

theorem matrix_linear_eq_lem_2398 (a b a' b' : Fin 4 → ℕ) : prod_eq_lem_2 (a + a') (b + b') = prod_eq_lem_2 a b * prod_eq_lem_2 a' b' := by
  rw [prod_eq_lem_2, prod_eq_lem_2, prod_eq_lem_2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, pow_add]
  ring

theorem matrix_linear_eq_lem_4824 : prod_eq_lem_2 0 0 = 1 := by
  simp [prod_eq_lem_2]

theorem matrix_linear_eq_lem_6184 (i : Fin 4) (a b : ℕ) :
    prod_eq_lem_2 (Pi.single i a) (Pi.single i b) = convexMeasureDef_152 i ^ a * artinGaloisDef_864 i ^ b := by
  rw [prod_eq_lem_2, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem matrix_linear_mem_lem_1684 {J : Finset (Fin 4)} {K : ℕ} {a b : Fin 4 → ℕ} (h : IsSubmoduleEqZeroPred4 J K a b) :
    prod_eq_lem_2 a b ∈ towerBound J K :=
  Submodule.subset_span ⟨a, b, h, rfl⟩

theorem submodule_mono_mem_lem_2 (J : Finset (Fin 4)) : Monotone (towerBound J) := by
  intro K K' hK
  refine Submodule.span_mono ?_
  rintro q ⟨a, b, ⟨h1, h2⟩, rfl⟩
  exact ⟨a, b, ⟨h1, fun i => (h2 i).trans hK⟩, rfl⟩

theorem matrix_linear_mem_lem_1446 (J : Finset (Fin 4)) (K K' : ℕ) (x y : MatrixLinearNs2040) (hx : x ∈ towerBound J K) (hy : y ∈ towerBound J K') :
    x * y ∈ towerBound J (K + K') := by
  have h := Submodule.mul_mem_mul hx hy
  rw [towerBound, towerBound, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro z ⟨x', ⟨a, b, ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩, rfl⟩, y', ⟨a', b', ⟨hb1, hb2⟩, rfl⟩, rfl⟩
  refine ⟨a + a', b + b', ⟨fun i hi => ?_, fun i => ?_⟩, (matrix_linear_eq_lem_2398 a b a' b').symm⟩
  · simp [(polynomial_rings_lt_lem_106 i hi).1, (polynomial_rings_lt_lem_106 i hi).2, (hb1 i hi).1, (hb1 i hi).2]
  · have := matrix_linear_eq_lem_2406 i
    have := hb2 i
    simp only [Pi.add_apply]
    omega

theorem mvpoly_poly_mem_lem_54 (J : Finset (Fin 4)) : (1 : MatrixLinearNs2040) ∈ towerBound J 0 := by
  rw [← matrix_linear_eq_lem_4824]
  exact matrix_linear_mem_lem_1684 ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => by simp⟩

theorem mvpoly_poly_mem_lem_134 (J : Finset (Fin 4)) (K : ℕ) (c : ℂ) : MvPolynomial.C c ∈ towerBound J K := by
  have : MvPolynomial.C c = c • (1 : MatrixLinearNs2040) := by
    rw [MvPolynomial.smul_eq_C_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (submodule_mono_mem_lem_2 J (Nat.zero_le K) (mvpoly_poly_mem_lem_54 J))

theorem matrix_linear_mem_lem_2560 (J : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ J) : convexMeasureDef_152 i ∈ towerBound J 2 := by
  have := matrix_linear_eq_lem_6184 i 1 0
  rw [pow_one, pow_zero, mul_one] at this
  rw [← this]
  refine matrix_linear_mem_lem_1684 ⟨fun j hj => ?_, fun j => ?_⟩
  · have : j ≠ i := fun h => hj (h ▸ hi)
    simp [this]
  · by_cases h : j = i
    · subst h; simp
    · simp [h]

theorem matrix_linear_mem_lem_1118 (J : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ J) : artinGaloisDef_864 i ∈ towerBound J 3 := by
  have := matrix_linear_eq_lem_6184 i 0 1
  rw [pow_one, pow_zero, one_mul] at this
  rw [← this]
  refine matrix_linear_mem_lem_1684 ⟨fun j hj => ?_, fun j => ?_⟩
  · have : j ≠ i := fun h => hj (h ▸ hi)
    simp [this]
  · by_cases h : j = i
    · subst h; simp
    · simp [h]

theorem card_prod_mem_of_abs_lem (J : Finset (Fin 4)) (K : ℕ) (x : MatrixLinearNs2040) (hx : x ∈ towerBound J K) :
    ∀ n : ℕ, x ^ n ∈ towerBound J (K * n)
  | 0 => by simpa using mvpoly_poly_mem_lem_54 J
  | n + 1 => by
    rw [pow_succ, show K * (n + 1) = K * n + K by ring]
    exact matrix_linear_mem_lem_1446 J _ _ _ _ (card_prod_mem_of_abs_lem J K x hx n) hx

theorem card_prod_mem_lem_48 {α : Type} [DecidableEq α] (J : Finset (Fin 4)) (K : ℕ) (s : Finset α)
    (f : α → MatrixLinearNs2040) (hf : ∀ j ∈ s, f j ∈ towerBound J K) : ∏ j ∈ s, f j ∈ towerBound J (K * s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_mem_lem_54 J
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx,
      show K * (s.card + 1) = K + K * s.card by ring]
    exact matrix_linear_mem_lem_1446 J _ _ _ _ (hf x (Finset.mem_insert_self x s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem matrix_linear_mem_lem_2456 (J : Finset (Fin 4)) (i : Fin 4) (h : Fin.castAdd 4 i ∈ IsAbsExistsPred380 J) : i ∈ J := by
  obtain ⟨i', hi', h1 | h1⟩ := h
  · have : i = i' := by
      have := congrArg Fin.val h1
      simp at this
      exact Fin.ext this
    exact this ▸ hi'
  · have := congrArg Fin.val h1
    simp at this
    omega

theorem matrix_linear_mem_lem_454 (J : Finset (Fin 4)) (i : Fin 4) (h : Fin.natAdd 4 i ∈ IsAbsExistsPred380 J) : i ∈ J := by
  obtain ⟨i', hi', h1 | h1⟩ := h
  · have := congrArg Fin.val h1
    simp at this
    omega
  · have : i = i' := by
      have := congrArg Fin.val h1
      simp at this
      exact Fin.ext this
    exact this ▸ hi'

theorem mvpoly_poly_eq_lem_2288 (v : Fin 8 →₀ ℕ) :
    MvPolynomial.monomial v (1 : ℂ) =
      prod_eq_lem_2 (fun i => v (Fin.castAdd 4 i)) (fun i => v (Fin.natAdd 4 i)) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  show ∏ i : Fin (4 + 4), MvPolynomial.X i ^ v i = _
  rw [Fin.prod_univ_add, prod_eq_lem_2, Finset.prod_mul_distrib]
  rfl

theorem matrix_linear_mem_of_mvpoly_poly_lem_122 (J : Finset (Fin 4)) (d : ℕ) (b : MatrixLinearNs2040)
    (hb : b ∈ MvPolynomial.supported ℂ (IsAbsExistsPred380 J)) (hd : b.totalDegree ≤ d) : b ∈ towerBound J (3 * d) := by
  rw [MvPolynomial.as_sum b]
  refine Submodule.sum_mem _ fun v core_arithmetic_eq_lem_15176 => ?_
  rw [show MvPolynomial.monomial v (b.coeff v) =
      b.coeff v • MvPolynomial.monomial v (1 : ℂ) by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
  refine Submodule.smul_mem _ _ ?_
  rw [mvpoly_poly_eq_lem_2288]
  have h_ne_zero_hyp_400 : ∀ k, v k ≠ 0 → k ∈ IsAbsExistsPred380 J := by
    intro k hk
    have : k ∈ b.vars := MvPolynomial.mem_vars k |>.mpr ⟨v, core_arithmetic_eq_lem_15176, by simpa using hk⟩
    exact MvPolynomial.mem_supported.mp hb (by simpa using this)
  have hsum : ∀ i, v (Fin.castAdd 4 i) + v (Fin.natAdd 4 i) ≤ d := by
    intro i
    have h1 := MvPolynomial.le_totalDegree core_arithmetic_eq_lem_15176
    rw [Finsupp.sum_fintype _ _ (by simp)] at h1
    have coeff_ne_zero_of_val_lem : Fin.castAdd 4 i ≠ Fin.natAdd 4 i := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have h2 : v (Fin.castAdd 4 i) + v (Fin.natAdd 4 i) ≤ ∑ k, v k := by
      rw [← Finset.sum_pair coeff_ne_zero_of_val_lem]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  refine matrix_linear_mem_lem_1684 ⟨fun i hi => ⟨?_, ?_⟩, fun i => ?_⟩
  · by_contra h
    exact hi (matrix_linear_mem_lem_2456 J i (h_ne_zero_hyp_400 _ h))
  · by_contra h
    exact hi (matrix_linear_mem_lem_454 J i (h_ne_zero_hyp_400 _ h))
  · have := hsum i
    simp only
    omega

end

end AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs272
