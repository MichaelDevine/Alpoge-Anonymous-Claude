import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace SchemesCurvesNs442

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

def core_arithmetic_eq_lem_236 (T : Subalgebra R K) (x : K) (hx : x ∈ T) : Subalgebra R K where
  carrier := {f | ∃ n : ℕ, x ^ n * f ∈ T}
  mul_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [show x ^ (n + m) * (a * b) = (x ^ n * a) * (x ^ m * b) by ring]
    exact T.mul_mem hn hm
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [show x ^ (n + m) * (a + b) = x ^ m * (x ^ n * a) + x ^ n * (x ^ m * b) by ring]
    exact T.add_mem (T.mul_mem (T.pow_mem hx m) hn) (T.mul_mem (T.pow_mem hx n) hm)
  algebraMap_mem' r := ⟨0, by simp [T.algebraMap_mem r]⟩

lemma artin_galois_le_of_nat_deg_lem {T : Subalgebra R K} {x : K} (hx : x ∈ T) {f : K} {n N : ℕ} (hn : n ≤ N)
    (h : x ^ n * f ∈ T) : x ^ N * f ∈ T := by
  rw [show x ^ N * f = x ^ (N - n) * (x ^ n * f) by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hn]]
  exact T.mul_mem (T.pow_mem hx _) h

lemma witt_subspace_mem_lem_512 (t : K) : t ∈ convex_measure_eq_lem_122 R t :=
  isIntegral_algebraMap (R := Algebra.adjoin R {t})
    (x := (⟨t, Algebra.subset_adjoin (Set.mem_singleton t)⟩ : Algebra.adjoin R {t}))

lemma matrix_linear_mem_lem_1880 (x : K) (hx0 : x ≠ 0) {b : K} (hb : b ∈ convex_measure_eq_lem_122 R x⁻¹) :
    ∃ N : ℕ, x ^ N * b ∈ convex_measure_eq_lem_122 R x := by
  set P := Algebra.adjoin R {x}
  set P' := Algebra.adjoin R {x⁻¹}
  have hxP : x ∈ P := Algebra.subset_adjoin (Set.mem_singleton x)
  have hP' : P' ≤ core_arithmetic_eq_lem_236 P x hxP := Algebra.adjoin_le (by
    rintro _ rfl
    exact ⟨1, by simp [hx0, P.one_mem]⟩)
  have hb' : IsIntegral P' b := hb
  obtain ⟨p, matrix_linear_eq_lem_7668, hpb⟩ := hb'
  have hc : ∀ i, ∃ N : ℕ, x ^ N * (p.coeff i : K) ∈ P := fun i => hP' (p.coeff i).2
  choose Nf h_step_hyp_60142 using hc
  set N := ∑ i ∈ Finset.range (p.natDegree + 1), Nf i
  have hN : ∀ i, x ^ N * (p.coeff i : K) ∈ P := by
    intro i
    by_cases hi : i ≤ p.natDegree
    · exact artin_galois_le_of_nat_deg_lem hxP (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))) (h_step_hyp_60142 i)
    · rw [p.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [P.zero_mem]
  refine ⟨N, ?_⟩
  set q : Polynomial K := (p.map (algebraMap P' K)).scaleRoots (x ^ N)
  have IsPolyCoeffNatDegLePred6 : (p.map (algebraMap P' K)).natDegree = p.natDegree := matrix_linear_eq_lem_7668.natDegree_map _
  have hq : q ∈ Polynomial.lifts (algebraMap P K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_map, IsPolyCoeffNatDegLePred6]
    suffices h : (p.coeff i : K) * (x ^ N) ^ (p.natDegree - i) ∈ P from ⟨⟨_, h⟩, rfl⟩
    rcases lt_trichotomy i p.natDegree with h | h | h
    · obtain ⟨k, hk⟩ : ∃ k, p.natDegree - i = k + 1 := ⟨p.natDegree - i - 1, by omega⟩
      rw [hk, show (p.coeff i : K) * (x ^ N) ^ (k + 1) = (x ^ N * p.coeff i) * (x ^ N) ^ k by
        ring]
      exact P.mul_mem (hN i) (P.pow_mem (P.pow_mem hxP N) k)
    · subst h
      simp [matrix_linear_eq_lem_7668.coeff_natDegree, P.one_mem]
    · rw [p.coeff_eq_zero_of_natDegree_lt h]
      simp [P.zero_mem]
  have hqm : q.Monic := (Polynomial.monic_scaleRoots_iff _).2 (matrix_linear_eq_lem_7668.map _)
  obtain ⟨q', h_eq_hyp_948, -, h_step_hyp_6460⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hq hqm
  have hint : IsIntegral P (x ^ N * b) := by
    refine ⟨q', h_step_hyp_6460, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, h_eq_hyp_948, Polynomial.scaleRoots_eval_mul,
      Polynomial.eval_map, hpb, mul_zero]
  exact hint

lemma submodule_matrix_iff_lem (x : K) (hx0 : x ≠ 0) (f : K) :
    f ∈ convex_measure_eq_lem_122 R x ⊔ convex_measure_eq_lem_122 R x⁻¹ ↔ ∃ n : ℕ, x ^ n * f ∈ convex_measure_eq_lem_122 R x := by
  constructor
  · intro hf
    have hle : convex_measure_eq_lem_122 R x ⊔ convex_measure_eq_lem_122 R x⁻¹ ≤ core_arithmetic_eq_lem_236 (convex_measure_eq_lem_122 R x) x (witt_subspace_mem_lem_512 x) :=
      sup_le (fun g hg => ⟨0, by simpa using hg⟩) (fun g hg => matrix_linear_mem_lem_1880 x hx0 hg)
    exact hle hf
  · rintro ⟨n, hn⟩
    have hf : f = x⁻¹ ^ n * (x ^ n * f) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hx0, one_pow, one_mul]
    rw [hf]
    exact Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ (le_sup_right (a := convex_measure_eq_lem_122 R x) (witt_subspace_mem_lem_512 x⁻¹)) n)
      (le_sup_left (b := convex_measure_eq_lem_122 R x⁻¹) hn)

lemma schemes_curves_prop_lem_124 (A C : Subalgebra R K) (h : A ≤ C) (x : K) (hx0 : x ≠ 0) (hx : x ∈ A)
    (hinv : x⁻¹ ∈ C) (hmem : ∀ f ∈ C, ∃ n : ℕ, x ^ n * f ∈ A) :
    AlgebraicGeometry.IsOpenImmersion (spec (Subalgebra.inclusion h).toRingHom) := by
  let _ : Algebra A C := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsLocalization.Away (⟨x, hx⟩ : A) C := by
    show IsLocalization (Submonoid.powers _) C
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, n, rfl⟩
      rw [map_pow]
      exact (IsUnit.of_mul_eq_one (⟨x⁻¹, hinv⟩ : C)
        (Subtype.ext (mul_inv_cancel₀ hx0))).pow n
    · intro z
      obtain ⟨n, hn⟩ := hmem z z.2
      refine ⟨(⟨x ^ n * z, hn⟩, ⟨⟨x, hx⟩ ^ n, n, rfl⟩), Subtype.ext ?_⟩
      simp [RingHom.algebraMap_toAlgebra, mul_comm]
    · intro a b hab
      exact ⟨1, by rw [Subalgebra.inclusion_injective h hab]⟩
  exact AlgebraicGeometry.IsOpenImmersion.of_isLocalization (⟨x, hx⟩ : A)

end SchemesCurvesNs442

theorem SchemesCurvesNs442 : MvpolyPolyIdealStruct := by
  intro R K _ _ _ φ hφ
  refine ⟨Arithmetic2.SmoothCurve.SchemesCurvesNs442.submodule_matrix_iff_lem (R := R) φ hφ, ?_, ?_⟩
  · exact Arithmetic2.SmoothCurve.SchemesCurvesNs442.schemes_curves_prop_lem_124 _ _ _ φ hφ
      (Arithmetic2.SmoothCurve.SchemesCurvesNs442.witt_subspace_mem_lem_512 (R := R) φ)
      (le_sup_right (a := convex_measure_eq_lem_122 R φ) (Arithmetic2.SmoothCurve.SchemesCurvesNs442.witt_subspace_mem_lem_512 (R := R) φ⁻¹))
      (fun f hf => (Arithmetic2.SmoothCurve.SchemesCurvesNs442.submodule_matrix_iff_lem (R := R) φ hφ f).1 hf)
  · refine Arithmetic2.SmoothCurve.SchemesCurvesNs442.schemes_curves_prop_lem_124 _ _ _ φ⁻¹ (inv_ne_zero hφ)
      (Arithmetic2.SmoothCurve.SchemesCurvesNs442.witt_subspace_mem_lem_512 (R := R) φ⁻¹) ?_ ?_
    · rw [inv_inv]
      exact le_sup_left (b := convex_measure_eq_lem_122 R φ⁻¹) (Arithmetic2.SmoothCurve.SchemesCurvesNs442.witt_subspace_mem_lem_512 (R := R) φ)
    · intro f hf
      have key := (Arithmetic2.SmoothCurve.SchemesCurvesNs442.submodule_matrix_iff_lem (R := R) φ⁻¹ (inv_ne_zero hφ) f).1
      rw [inv_inv, sup_comm] at key
      exact key hf

end Arithmetic2.SmoothCurve
