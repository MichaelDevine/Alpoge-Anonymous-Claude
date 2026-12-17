import Proofs.MvPolynomial.MvpolyMatrixDet136
import Proofs.MvPolynomial.MvpolyIdealLocalizationEq7
import Proofs.MvPolynomial.MvpolyPolyLocalization8

noncomputable section

namespace aux_sym_5167.AuxNs5782.AuxNs2592

open MvPolynomial V.aux_sym_956 AuxNs1926 AuxNs5598

theorem _root_.aux_sym_5167.AuxNs5782.aux_lem_10170 : AuxNs2592 := by
  intro hC E T hE
  classical
  let J : Ideal (MvPolynomial ℕ ℚ) := Ideal.span
    ((fun c : AuxNs44 => map (algebraMap ℤ ℚ) (AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) c)) '' {c | c ∈ E})
  let ρ : MvPolynomial (Fin T.length) ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ := rename fun l => 2 * T.get l
  let M : Submonoid (MvPolynomial ℕ ℚ) := (nonZeroDivisors (MvPolynomial (Fin T.length) ℚ)).map ρ
  by_cases hd : Disjoint (J : Set (MvPolynomial ℕ ℚ)) M
  · exfalso
    obtain ⟨P, hP, hJP, h_step_31127⟩ := Ideal.exists_le_prime_disjoint J M hd
    obtain ⟨z, hz⟩ := aux_lem_27436 P
    have h_step_14397 : aux_sym_4646 (fun i => z (2 * i)) (fun i => z (2 * i + 1)) = z := by
      funext i
      simp only [aux_sym_4646]
      split_ifs with h <;> congr 1 <;> omega
    refine hE (fun i => z (2 * i)) ⟨fun i => z (2 * i + 1), fun c hc => ?_⟩ ?_
    · rw [h_step_14397, aux_lem_611 hC, ← aeval_map_algebraMap (A := ℚ), hz]
      exact hJP (Ideal.subset_span ⟨c, hc, rfl⟩)
    · rw [AuxNs4317, algebraicIndependent_iff]
      intro g hg
      have hρ : ρ g ∈ P := (hz _).1 (by rw [aeval_rename]; exact hg)
      by_contra hg0
      exact Set.disjoint_left.1 h_step_31127 hρ
        (Submonoid.mem_map.2 ⟨g, mem_nonZeroDivisors_of_ne_zero hg0, rfl⟩)
  · rw [Set.not_disjoint_iff] at hd
    obtain ⟨a, aux_sym_5952, ha⟩ := hd
    obtain ⟨g, hg0, rfl⟩ := Submonoid.mem_map.1 ha
    obtain ⟨d, aux_sym_6653, g', hg'⟩ := aux_lem_15610 g
    obtain ⟨D, hD, -⟩ := (hC [] []).2.2.2.2.2.2 (rename Fin.val g')
    refine ⟨D, ?_, ?_⟩
    · have h_step_55675 : (aux_sym_357 (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ) ∘
          (Fin.val : Fin T.length → ℕ)) = X ∘ (Fin.val : Fin T.length → ℕ) := by
        funext l
        simp [aux_sym_357, l.2]
      rw [aux_lem_611 hC, hD, aeval_rename, h_step_55675, ← aeval_rename, aeval_X_left_apply]
      intro h
      have h₀ : g' = 0 := rename_injective _ Fin.val_injective (h.trans (map_zero _).symm)
      rw [h₀, map_zero] at hg'
      rcases mul_eq_zero.1 hg'.symm with h | h
      · exact aux_sym_6653 (by exact_mod_cast C_eq_zero.1 h)
      · exact nonZeroDivisors.ne_zero hg0 h
    · rintro x ⟨y, hy⟩
      have hJ₀ : J ≤ RingHom.ker (aeval (aux_sym_4646 x y) : MvPolynomial ℕ ℚ →ₐ[ℚ] ℂ).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨c, hc, rfl⟩
        simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          aeval_map_algebraMap]
        rw [← aux_lem_611 hC]
        exact hy c hc
      have h₁ : aeval (aux_sym_4646 x y) (ρ g) = 0 := hJ₀ aux_sym_5952
      have h_step_55675 : (aux_sym_4646 x y ∘ fun l : Fin T.length => 2 * T.get l) = fun l => x (T.get l) := by
        funext l
        simp [aux_sym_4646]
      rw [aeval_rename, h_step_55675] at h₁
      have h_step_48124 : (aux_sym_357 T x ∘ Fin.val : Fin T.length → ℂ) = fun l => x (T.get l) := by
        funext l
        simp [aux_sym_357]
      rw [aux_lem_611 hC, hD, aeval_rename, h_step_48124, ← aeval_map_algebraMap (A := ℚ), hg', map_mul, h₁,
        mul_zero]

end aux_sym_5167.AuxNs5782.AuxNs2592
