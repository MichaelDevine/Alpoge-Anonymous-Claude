module
public import Proofs.NumberField.NumberFieldMod34

@[expose] public section

namespace AuxNs3019.AuxNs1893

open aux_sym_5167.V.aux_sym_7037 AuxNs3904 MvPolynomial

private theorem finsupp_eq_lem_153 (m : Fin 2 →₀ ℕ) :
    m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
  ext i
  fin_cases i <;> simp

private theorem le_of_mvpoly_lem_145 {e : ℕ} {H : MvPolynomial (Fin 2) ℤ}
    (hH : aux_sym_388 e H) {m : Fin 2 →₀ ℕ} (hm : m ∈ H.support) (i : Fin 2) : m i ≤ e := by
  have h := (le_totalDegree hm).trans hH.1
  have hsum : m.sum (fun _ k => k) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  fin_cases i <;> simp <;> omega

private theorem coeff_le_of_mvpoly_lem_32 {e : ℕ} {H : MvPolynomial (Fin 2) ℤ} (hH : aux_sym_388 e H)
    (m : Fin 2 →₀ ℕ) : (H.coeff m).natAbs ≤ 2 ^ e := by
  by_cases hm : m ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      hm).trans hH.2
  · simp [notMem_support_iff.mp hm]

private theorem mvpoly_lem_199 (e : ℕ) :
    {H : MvPolynomial (Fin 2) ℤ | aux_sym_388 e H}.Finite := by
  let f : MvPolynomial (Fin 2) ℤ → Fin (e + 1) → Fin (e + 1) → ℤ :=
    fun H i j => H.coeff (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (j : ℕ))
  refine Set.Finite.of_finite_image (f := f) ?_ ?_
  · refine (Set.Finite.pi fun _ => Set.Finite.pi fun _ =>
      Set.finite_Icc (-2 ^ e : ℤ) (2 ^ e)).subset ?_
    rintro _ ⟨H, hH, rfl⟩ i - j -
    have h : |H.coeff (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (j : ℕ))| ≤ 2 ^ e := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast coeff_le_of_mvpoly_lem_32 hH _
    exact abs_le.mp h
  · intro H₁ h₁ H₂ h₂ h
    ext m
    by_cases hm : m 0 ≤ e ∧ m 1 ≤ e
    · rw [finsupp_eq_lem_153 m]
      exact congrFun (congrFun h ⟨m 0, by omega⟩) ⟨m 1, by omega⟩
    · have aux_sym_6647 (H : MvPolynomial (Fin 2) ℤ) (hH : aux_sym_388 e H) : H.coeff m = 0 := by
        by_contra hc
        have hm' := mem_support_iff.mpr hc
        exact hm ⟨le_of_mvpoly_lem_145 hH hm' 0, le_of_mvpoly_lem_145 hH hm' 1⟩
      rw [aux_sym_6647 _ h₁, aux_sym_6647 _ h₂]

private theorem mvpoly_eval_ne_zero_lem_4 (e : ℕ) (K : Type) [Field K] [CharZero K] :
    ∃ Q : MvPolynomial (Fin 2) K, Q ≠ 0 ∧ ∀ t : Fin 2 → K, aux_sym_6190 e t → eval t Q = 0 := by
  let s := (mvpoly_lem_199 e).toFinset.filter (· ≠ 0)
  refine ⟨map (Int.castRingHom K) (∏ H ∈ s, H), fun hQ => ?_, ?_⟩
  · have aux_sym_8200 : ∏ H ∈ s, H = 0 :=
      map_injective _ (RingHom.injective_int _) (hQ.trans (map_zero _).symm)
    exact Finset.prod_ne_zero_iff.mpr (fun H hH => (Finset.mem_filter.mp hH).2) aux_sym_8200
  · rintro t ⟨H, h_step_8519, h_step_53716, h_step_42719⟩
    rw [eval_map, ← algebraMap_int_eq, ← aeval_def, map_prod]
    exact Finset.prod_eq_zero
      (Finset.mem_filter.mpr ⟨(mvpoly_lem_199 e).mem_toFinset.mpr h_step_53716, h_step_8519⟩) h_step_42719

private def auxDef_5704 (P : Fin 4 → ℚ × ℚ) : ℕ :=
  ∑ i, ((P i).1.num.natAbs + (P i).1.den + (P i).2.num.natAbs + (P i).2.den)

private theorem aux_lem_16606 (P : Fin 4 → ℚ × ℚ) (i : Fin 4) :
    AuxNs4904 (auxDef_5704 P) (P i).1 ∧ AuxNs4904 (auxDef_5704 P) (P i).2 := by
  have h := Finset.single_le_sum
    (f := fun i => (P i).1.num.natAbs + (P i).1.den + (P i).2.num.natAbs + (P i).2.den)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [AuxNs4904, auxDef_5704] at h ⊢
  omega

theorem aux_lem_14004 : auxDef_5998 := by
  refine ⟨fun B => ⟨fun h P hP => ?_, fun h P hP hl => ?_⟩, fun b h => ?_⟩
  · obtain ⟨Q, hQ, hz⟩ := mvpoly_eval_ne_zero_lem_4 (B (auxDef_5704 P)) ℚ
    exact ⟨Q, hQ, fun x y hxy => hz _ (h _ P hP (aux_lem_16606 P) x y hxy)⟩
  · obtain ⟨Q, hQ, hz⟩ := mvpoly_eval_ne_zero_lem_4 (B (auxDef_5704 P)) ℝ
    exact ⟨Q, hQ, fun x y hxy => hz _ (h _ P hP hl (aux_lem_16606 P) x y hxy)⟩
  · obtain ⟨Q, hQ, hz⟩ := mvpoly_eval_ne_zero_lem_4 b ℝ
    exact ⟨Q, hQ, fun x y h₁ h₂ h₃ h₄ => hz _ (h x y h₁ h₂ h₃ h₄)⟩

end AuxNs3019.AuxNs1893
