import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace WittSubspacePointsNs4

open IsLocalRing

theorem IsValIffPred12 (M : ArtinGaloisNs80) (Γ : CoreArithmeticNs1128 M) :
    Γ.ρ '' {f | f.1 ∈ (algebraMap M.F M.K).range} ⊆ (algebraMap M.PolynomialRingsStruct14 Γ.L).range := by
  rintro _ ⟨f, ⟨a, ha⟩, rfl⟩
  have hO : ∀ b : M.O, algebraMap M.F M.K (algebraMap M.O M.F b) = algebraMap M.O M.K b :=
    fun b => (IsScalarTower.algebraMap_apply M.O M.F M.K b).symm
  have h_step_hyp_26672 : ∀ (b : M.O) (f : Γ.V), f.1 = algebraMap M.O M.K b →
      Γ.ρ f = algebraMap M.PolynomialRingsStruct14 Γ.L (residue M.O b) := by
    intro b f hf
    rw [← Γ.const b]
    exact congrArg Γ.ρ (Subtype.ext hf)
  by_cases ha0 : a = 0
  · exact ⟨residue M.O 0, (h_step_hyp_26672 0 f (by rw [← ha, ha0, map_zero, map_zero])).symm⟩
  have hV : ValuationRing M.O := inferInstance
  rcases ValuationRing.isInteger_or_isInteger M.O a with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact ⟨residue M.O b, (h_step_hyp_26672 b f (by rw [← ha, ← hb, hO])).symm⟩
  · by_cases hu : IsUnit b
    · refine ⟨residue M.O ↑hu.unit⁻¹, (h_step_hyp_26672 _ f ?_).symm⟩
      rw [← ha, ← hO]
      congr 1
      rw [map_units_inv, IsUnit.unit_spec, hb, inv_inv]
    · exfalso
      have hm : residue M.O b = 0 := (residue_eq_zero_iff b).2 hu
      let f' : Γ.V := ⟨algebraMap M.O M.K b, Γ.base b⟩
      have h1 : f * f' = 1 := by
        apply Subtype.ext
        change f.1 * algebraMap M.O M.K b = 1
        rw [← ha, ← hO, hb, ← map_mul, mul_inv_cancel₀ ha0, map_one]
      have h2 := congrArg Γ.ρ h1
      rw [map_mul, map_one, h_step_hyp_26672 b f' rfl, hm, map_zero, mul_zero] at h2
      exact zero_ne_one h2

end WittSubspacePointsNs4

theorem artin_galois_eq_lem_2546 : IsCoreArithmeticEqPred2268 := by
  intro _ hFG h_step_hyp_12922 h_step_hyp_56208 hDL h_step_hyp_11368 h_ne_zero_hyp_1314 h_step_hyp_18488 h_step_hyp_51402 h_eq_hyp_9156 M Γ g hg
  have h_eq_hyp_110 := h_step_hyp_51402 M Γ
  obtain ⟨g', hg'⟩ : ∃ g', IsFinrankEventuallyPred M.PolynomialRingsStruct14 Γ.L g' :=
    ⟨_, ((hFG M.PolynomialRingsStruct14 Γ.L).1 _).2 ⟨h_eq_hyp_110, rfl⟩⟩
  have hle := h_eq_hyp_9156 M Γ g g' hg hg'
  have h_step_hyp_49292 : IsArtinGaloisExistsPred16 M.PolynomialRingsStruct14 Γ.L := h_eq_hyp_110.1
  have h_step_hyp_7880 : IsArtinGaloisExistsPred16 M.F M.K := M.function.1
  have hnr : ∀ {k L : Type} [Field k] [Field L] [Algebra k L] (x : L), Transcendental k x →
      x ∉ (algebraMap k L).range := fun x hx ⟨c, hc⟩ => hx (hc ▸ isAlgebraic_algebraMap c)
  obtain ⟨⟨ψ, hψ⟩, h_step_hyp_21130⟩ := hg
  obtain ⟨h_step_hyp_2088, h_step_hyp_7116, h_step_hyp_47690⟩ := h_step_hyp_21130 ψ hψ
  obtain ⟨Z⟩ := h_ne_zero_hyp_1314 M Γ ψ h_step_hyp_2088
  obtain ⟨hsum, h_step_hyp_59630⟩ := h_step_hyp_18488 M Γ ψ Z h_step_hyp_2088
  have := h_step_hyp_7116
  have hn : 0 < Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K := Module.finrank_pos
  set n := Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K with h_step_hyp_57984
  have hS : Z.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    rw [h, Finset.sum_empty] at hsum
    omega
  obtain ⟨e, y, he, polynomial_rings_le_lem_1006, h_step_hyp_37684, h_step_hyp_48096⟩ := h_step_hyp_12922 M.PolynomialRingsStruct14 Γ.L h_step_hyp_49292 h_eq_hyp_110 _ _ Z.divisor hS
  rw [hsum] at h_step_hyp_37684
  obtain ⟨WittSubspaceWeightNs10, hN1⟩ := Filter.eventually_atTop.1 h_step_hyp_47690
  obtain ⟨-, -, h_eventually_hyp_136⟩ := hg'.2 y (hnr y polynomial_rings_le_lem_1006)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1 h_eventually_hyp_136
  set d := Module.finrank (IntermediateField.adjoin M.PolynomialRingsStruct14 {y}) Γ.L with h_abs_hyp_130
  set m := WittSubspaceWeightNs10 + N2 + 1 with hm
  have hm0 : 0 < m := by omega
  have hA := hN1 (e * m) (by nlinarith)
  have hB := hN2 m (by omega)
  obtain ⟨h_finite_hyp_86, -, -⟩ := h_step_hyp_56208 M.F M.K h_step_hyp_7880 ψ (e * m) h_step_hyp_2088
  obtain ⟨h_step_hyp_33664, h_step_hyp_13238, -⟩ := h_step_hyp_56208 M.PolynomialRingsStruct14 Γ.L h_step_hyp_49292 y m polynomial_rings_le_lem_1006
  obtain ⟨E', h_step_hyp_63210, h_step_hyp_930⟩ := h_step_hyp_11368 M Γ _ h_finite_hyp_86
  have h_le_hyp_13928 : E' ≤ IsSubmoduleCoeffWittLtPred M.PolynomialRingsStruct14 y m := by
    intro x hx
    have hx' : x ∈ (E' : Set Γ.L) := hx
    rw [h_step_hyp_63210] at hx'
    obtain ⟨f, hf, rfl⟩ := hx'
    rw [h_step_hyp_48096]
    exact h_step_hyp_59630 (e * m) f hf
  have hAB := Submodule.finrank_mono h_le_hyp_13928
  have hd : m * d ≤ e * m * n := by
    calc m * d ≤ m * (e * n) := Nat.mul_le_mul_left _ h_step_hyp_37684
      _ = e * m * n := by ring
  have hgg : g = g' := by omega
  have h_diff_on_diff_hyp_6 : m * d = e * m * n := by omega
  refine ⟨hgg ▸ hg', ?_⟩
  have h_zmod_eq_hyp_14 : E' = IsSubmoduleCoeffWittLtPred M.PolynomialRingsStruct14 y m := Submodule.eq_of_le_of_finrank_eq h_le_hyp_13928 (by omega)
  have h_step_hyp_56996 : y ^ m ∈ IsSubmoduleCoeffWittLtPred M.PolynomialRingsStruct14 y m := by
    refine Submodule.subset_span ⟨?_, ?_⟩
    · have hmem : y ^ m ∈ Algebra.adjoin M.PolynomialRingsStruct14 {y} :=
        Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton y)) m
      exact isIntegral_algebraMap (R := Algebra.adjoin M.PolynomialRingsStruct14 {y}) (A := Γ.L)
        (x := ⟨y ^ m, hmem⟩)
    · rw [div_self (pow_ne_zero _ polynomial_rings_le_lem_1006.ne_zero)]
      exact isIntegral_one
  rw [← h_zmod_eq_hyp_14] at h_step_hyp_56996
  have h_mem_hyp_1346 : y ^ m ∈ (E' : Set Γ.L) := h_step_hyp_56996
  rw [h_step_hyp_63210] at h_mem_hyp_1346
  obtain ⟨φ, h_mem_hyp_3958, hφ⟩ := h_mem_hyp_1346
  have hφt : Transcendental M.PolynomialRingsStruct14 (Γ.ρ φ) := hφ ▸ polynomial_rings_le_lem_1006.pow hm0
  obtain ⟨h_step_hyp_18098, hfd⟩ := hDL M.F M.K M.PolynomialRingsStruct14 Γ.L Γ.V Γ.ρ φ Γ.combinatorics_graph_eq_lem_462 (WittSubspacePointsNs4.IsValIffPred12 M Γ) hφt
  obtain ⟨-, h_step_hyp_43434, -⟩ := h_step_hyp_21130 φ.1 (hnr _ h_step_hyp_18098)
  have h1 := (hfd h_step_hyp_43434).2
  have h2 := (h_step_hyp_56208 M.F M.K h_step_hyp_7880 ψ (e * m) h_step_hyp_2088).2.2 φ.1 h_mem_hyp_3958 h_step_hyp_18098
  have h3 := h_step_hyp_13238 hm0
  rw [← hφ] at h3
  rw [← h_step_hyp_57984] at h2
  exact ⟨φ, hφt, le_antisymm h1 (h2.trans (h3.trans h_diff_on_diff_hyp_6).ge)⟩

end Arithmetic2.SmoothCurve
