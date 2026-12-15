import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace ArtinGaloisNs1500

theorem artin_galois_le_of_val_lem_8 (hPl : WittSubspaceNs360) {k L : Type} [Field k] [PerfectField k] [Field L]
    [Algebra k L]
    (h1 : IsArtinGaloisExistsPred16 k L) (Q : ValuationSubring L) (hQ : Over k Q) (τ : L) (h0 : τ ≠ 0)
    (hlt : Q.valuation τ < 1) : 1 ≤ finrankDef_16 k Q τ := by
  obtain ⟨-, -, -, hW⟩ := hPl k L h1
  obtain ⟨-, hb⟩ := hW Q hQ
  obtain ⟨hτ, hfd⟩ := hb τ
  have h1b : (1 : L) ∈ core_arithmetic_mem_lem_4 k Q 1 := ((hb 1).1 1).2 le_rfl
  have := hfd h0
  unfold finrankDef_16
  refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨Submodule.Quotient.mk ⟨1, h1b⟩, ?_⟩
  rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap,
    Submodule.subtype_apply, hτ, map_one]
  exact not_le.2 hlt

end ArtinGaloisNs1500

theorem ArtinGaloisNs1500 : IsCoreArithmeticEqPred2796 := by
  intro hPl h_step_hyp_26470 _ h_measurable_hyp_90 h_zmod_eq_hyp_14 h_step_hyp_47186 M Γ ψ hψ
  classical
  have hA : ∀ Q : ValuationSubring Γ.L, ∃ A : Subalgebra M.O M.K,
      Over M.PolynomialRingsStruct14 Q → MatrixLinearStruct96 Γ Q A := by
    intro Q
    by_cases h : Over M.PolynomialRingsStruct14 Q
    · obtain ⟨A, hA⟩ := h_measurable_hyp_90 M Γ Q h
      exact ⟨A, fun _ => hA⟩
    · exact ⟨⊥, fun h' => (h h').elim⟩
  choose A hA using hA
  have ht : ∀ Q : ValuationSubring Γ.L, ∃ t : Γ.V, Over M.PolynomialRingsStruct14 Q →
      MvpolyPolyStruct58 ψ (A Q) t.1 ∧ Γ.V.valuation t.1 = 1 := by
    intro Q
    by_cases h : Over M.PolynomialRingsStruct14 Q
    · obtain ⟨⟨t, h_mem_hyp_104⟩, core_arithmetic_eq_lem_7230⟩ := h_zmod_eq_hyp_14 M Γ Q (A Q) ψ (hA Q h) hψ
      have h1 := (core_arithmetic_eq_lem_7230 t h_mem_hyp_104).1
      exact ⟨⟨t, (Γ.V.valuation_le_one_iff t).1 h1.le⟩, fun _ => ⟨h_mem_hyp_104, h1⟩⟩
    · exact ⟨1, fun h' => (h h').elim⟩
  choose t ht using ht
  have coeff_ne_zero_of_val_lem : ∀ Q, Over M.PolynomialRingsStruct14 Q → Γ.ρ (t Q) ≠ 0 := by
    intro Q hQ
    have hu : IsUnit (t Q) := (Γ.V.valuation_eq_one_iff (t Q)).2 (ht Q hQ).2
    exact (hu.map Γ.ρ).ne_zero
  have hmem : ∀ Q, Over M.PolynomialRingsStruct14 Q → Γ.ρ (t Q) ∈ Q := by
    intro Q hQ
    have h := (hA Q hQ).image
    have : Γ.ρ (t Q) ∈ Γ.ρ '' {f : Γ.V | f.1 ∈ A Q} := ⟨t Q, (ht Q hQ).1.1, rfl⟩
    rw [h] at this
    exact this
  have h1 := (h_step_hyp_26470 M Γ).2.1
  set T : Set (ValuationSubring Γ.L) :=
    {Q | Over M.PolynomialRingsStruct14 Q ∧ Q.valuation (Γ.ρ (t Q)) < 1} with h_step_hyp_60652
  have hbound : ∀ s : Finset (ValuationSubring Γ.L), (s : Set _) ⊆ T →
      s.card ≤ Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K := by
    intro s hs
    have hinj : Function.Injective fun i : s => A i.1 := by
      intro i j hij
      apply Subtype.ext
      apply SetLike.coe_injective
      rw [← (hA i.1 (hs i.2).1).image, ← (hA j.1 (hs j.2).1).image]
      simp only at hij
      rw [hij]
    have hD := h_step_hyp_47186 M s (fun _ => Γ) (fun i => i.1) (fun i => A i.1) ψ
      (fun i => hA i.1 (hs i.2).1) hinj hψ (fun i => t i.1) (fun i => (ht i.1 (hs i.2).1).1)
    refine le_trans ?_ hD
    calc s.card = ∑ _i : s, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        ArtinGaloisNs1500.artin_galois_le_of_val_lem_8              hPl h1 i.1 (hs i.2).1 _ (coeff_ne_zero_of_val_lem _ (hs i.2).1) (hs i.2).2
  have hfin : T.Finite := by
    by_contra hinf
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf
      (Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K + 1)
    have := hbound s hs
    omega
  refine ⟨⟨A, t, hfin.toFinset, fun Q hQ => ⟨hA Q hQ, (ht Q hQ).1⟩, ?_, ?_⟩⟩
  · intro Q hQ
    exact ((Set.Finite.mem_toFinset hfin).1 hQ).1
  · intro Q hQ
    refine ⟨coeff_ne_zero_of_val_lem Q hQ, hmem Q hQ, ?_⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨fun h => ⟨hQ, h⟩, fun h => h.2⟩

end Arithmetic2.SmoothCurve
