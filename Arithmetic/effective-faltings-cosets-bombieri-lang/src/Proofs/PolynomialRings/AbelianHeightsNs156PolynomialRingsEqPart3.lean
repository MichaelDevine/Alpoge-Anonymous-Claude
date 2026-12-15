module
public import Proofs.CoreArithmetic.AbelianHeightsNs156CoreArithmeticEq

@[expose] public section

namespace Corollaries.AbelianHeightsNs156

open Arithmetic2.V.EffectiveForm MatrixLinearNs1572 MvPolynomial

private theorem polynomial_rings_eq_lem_6342 (m : Fin 2 →₀ ℕ) :
    m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
  ext i
  fin_cases i <;> simp

private theorem polynomial_rings_le_of_mvpoly_poly_lem_160 {e : ℕ} {H : MvPolynomial (Fin 2) ℤ}
    (hH : Bounded2 e H) {m : Fin 2 →₀ ℕ} (hm : m ∈ H.support) (i : Fin 2) : m i ≤ e := by
  have h := (le_totalDegree hm).trans hH.1
  have hsum : m.sum (fun _ k => k) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  fin_cases i <;> simp <;> omega

private theorem coeff_le_of_mvpoly_poly_lem_60 {e : ℕ} {H : MvPolynomial (Fin 2) ℤ} (hH : Bounded2 e H)
    (m : Fin 2 →₀ ℕ) : (H.coeff m).natAbs ≤ 2 ^ e := by
  by_cases hm : m ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      hm).trans hH.2
  · simp [notMem_support_iff.mp hm]

private theorem mvpoly_poly_abs_finite_lem_2 (e : ℕ) :
    {H : MvPolynomial (Fin 2) ℤ | Bounded2 e H}.Finite := by
  let f : MvPolynomial (Fin 2) ℤ → Fin (e + 1) → Fin (e + 1) → ℤ :=
    fun H i j => H.coeff (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (j : ℕ))
  refine Set.Finite.of_finite_image (f := f) ?_ ?_
  · refine (Set.Finite.pi fun _ => Set.Finite.pi fun _ =>
      Set.finite_Icc (-2 ^ e : ℤ) (2 ^ e)).subset ?_
    rintro _ ⟨H, hH, rfl⟩ i - j -
    have h : |H.coeff (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (j : ℕ))| ≤ 2 ^ e := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast coeff_le_of_mvpoly_poly_lem_60 hH _
    exact abs_le.mp h
  · intro H₁ h₁ H₂ h₂ h
    ext m
    by_cases hm : m 0 ≤ e ∧ m 1 ≤ e
    · rw [polynomial_rings_eq_lem_6342 m]
      exact congrFun (congrFun h ⟨m 0, by omega⟩) ⟨m 1, by omega⟩
    · have witt_subspace_eq_zero_lem_174 (H : MvPolynomial (Fin 2) ℤ) (hH : Bounded2 e H) : H.coeff m = 0 := by
        by_contra hc
        have hm' := mem_support_iff.mpr hc
        exact hm ⟨polynomial_rings_le_of_mvpoly_poly_lem_160 hH hm' 0, polynomial_rings_le_of_mvpoly_poly_lem_160 hH hm' 1⟩
      rw [witt_subspace_eq_zero_lem_174 _ h₁, witt_subspace_eq_zero_lem_174 _ h₂]

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_42 (e : ℕ) (K : Type) [Field K] [CharZero K] :
    ∃ Q : MvPolynomial (Fin 2) K, Q ≠ 0 ∧ ∀ t : Fin 2 → K, Exceptional e t → eval t Q = 0 := by
  let s := (mvpoly_poly_abs_finite_lem_2 e).toFinset.filter (· ≠ 0)
  refine ⟨map (Int.castRingHom K) (∏ H ∈ s, H), fun hQ => ?_, ?_⟩
  · have mvpoly_poly_tot_deg_le_lem_206 : ∏ H ∈ s, H = 0 :=
      map_injective _ (RingHom.injective_int _) (hQ.trans (map_zero _).symm)
    exact Finset.prod_ne_zero_iff.mpr (fun H hH => (Finset.mem_filter.mp hH).2) mvpoly_poly_tot_deg_le_lem_206
  · rintro t ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_eq_hyp_7448⟩
    rw [eval_map, ← algebraMap_int_eq, ← aeval_def, map_prod]
    exact Finset.prod_eq_zero
      (Finset.mem_filter.mpr ⟨(mvpoly_poly_abs_finite_lem_2 e).mem_toFinset.mpr h_step_hyp_60686, h_ne_zero_hyp_280⟩) h_eq_hyp_7448

private def coreArithmeticDef_1186 (P : Fin 4 → ℚ × ℚ) : ℕ :=
  ∑ i, ((P i).1.num.natAbs + (P i).1.den + (P i).2.num.natAbs + (P i).2.den)

private theorem polynomial_rings_prop_lem_1030 (P : Fin 4 → ℚ × ℚ) (i : Fin 4) :
    AbelianHeightsFieldNs6 (coreArithmeticDef_1186 P) (P i).1 ∧ AbelianHeightsFieldNs6 (coreArithmeticDef_1186 P) (P i).2 := by
  have h := Finset.single_le_sum
    (f := fun i => (P i).1.num.natAbs + (P i).1.den + (P i).2.num.natAbs + (P i).2.den)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [AbelianHeightsFieldNs6, coreArithmeticDef_1186] at h ⊢
  omega

theorem polynomial_rings_eq_lem_3108 : IsCoreArithmeticEqPred1268 := by
  refine ⟨fun B => ⟨fun h P hP => ?_, fun h P hP hl => ?_⟩, fun b h => ?_⟩
  · obtain ⟨Q, hQ, hz⟩ := polynomial_rings_eq_zero_of_mvpoly_poly_lem_42 (B (coreArithmeticDef_1186 P)) ℚ
    exact ⟨Q, hQ, fun x y hxy => hz _ (h _ P hP (polynomial_rings_prop_lem_1030 P) x y hxy)⟩
  · obtain ⟨Q, hQ, hz⟩ := polynomial_rings_eq_zero_of_mvpoly_poly_lem_42 (B (coreArithmeticDef_1186 P)) ℝ
    exact ⟨Q, hQ, fun x y hxy => hz _ (h _ P hP hl (polynomial_rings_prop_lem_1030 P) x y hxy)⟩
  · obtain ⟨Q, hQ, hz⟩ := polynomial_rings_eq_zero_of_mvpoly_poly_lem_42 b ℝ
    exact ⟨Q, hQ, fun x y h₁ h₂ h₃ h₄ => hz _ (h x y h₁ h₂ h₃ h₄)⟩

end Corollaries.AbelianHeightsNs156
