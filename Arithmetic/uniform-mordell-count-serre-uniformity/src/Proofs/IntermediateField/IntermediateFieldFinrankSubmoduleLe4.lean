import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs3385

theorem aux_le_lem_9873 (hPl : AuxNs2209) {k L : Type} [Field k] [PerfectField k] [Field L]
    [Algebra k L]
    (h1 : auxDef_145 k L) (Q : ValuationSubring L) (hQ : Over k Q) (τ : L) (h0 : τ ≠ 0)
    (hlt : Q.valuation τ < 1) : 1 ≤ aux_sym_5593 k Q τ := by
  obtain ⟨-, -, -, hW⟩ := hPl k L h1
  obtain ⟨-, hb⟩ := hW Q hQ
  obtain ⟨hτ, hfd⟩ := hb τ
  have h1b : (1 : L) ∈ aux_decl_65 k Q 1 := ((hb 1).1 1).2 le_rfl
  have := hfd h0
  unfold aux_sym_5593
  refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨Submodule.Quotient.mk ⟨1, h1b⟩, ?_⟩
  rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap,
    Submodule.subtype_apply, hτ, map_one]
  exact not_le.2 hlt

end AuxNs3385

theorem AuxNs3385 : auxDef_12922 := by
  intro hPl h_step_23409 _ h_step_40784 h_step_12015 h_step_41706 M Γ ψ hψ
  classical
  have hA : ∀ Q : ValuationSubring Γ.L, ∃ A : Subalgebra M.O M.K,
      Over M.auxDef_206 Q → aux_decl_578 Γ Q A := by
    intro Q
    by_cases h : Over M.auxDef_206 Q
    · obtain ⟨A, hA⟩ := h_step_40784 M Γ Q h
      exact ⟨A, fun _ => hA⟩
    · exact ⟨⊥, fun h' => (h h').elim⟩
  choose A hA using hA
  have ht : ∀ Q : ValuationSubring Γ.L, ∃ t : Γ.V, Over M.auxDef_206 Q →
      aux_decl_540 ψ (A Q) t.1 ∧ Γ.V.valuation t.1 = 1 := by
    intro Q
    by_cases h : Over M.auxDef_206 Q
    · obtain ⟨⟨t, h_step_1203⟩, aux_sym_3246⟩ := h_step_12015 M Γ Q (A Q) ψ (hA Q h) hψ
      have h1 := (aux_sym_3246 t h_step_1203).1
      exact ⟨⟨t, (Γ.V.valuation_le_one_iff t).1 h1.le⟩, fun _ => ⟨h_step_1203, h1⟩⟩
    · exact ⟨1, fun h' => (h h').elim⟩
  choose t ht using ht
  have aux_sym_8036 : ∀ Q, Over M.auxDef_206 Q → Γ.ρ (t Q) ≠ 0 := by
    intro Q hQ
    have hu : IsUnit (t Q) := (Γ.V.valuation_eq_one_iff (t Q)).2 (ht Q hQ).2
    exact (hu.map Γ.ρ).ne_zero
  have hmem : ∀ Q, Over M.auxDef_206 Q → Γ.ρ (t Q) ∈ Q := by
    intro Q hQ
    have h := (hA Q hQ).image
    have : Γ.ρ (t Q) ∈ Γ.ρ '' {f : Γ.V | f.1 ∈ A Q} := ⟨t Q, (ht Q hQ).1.1, rfl⟩
    rw [h] at this
    exact this
  have h1 := (h_step_23409 M Γ).2.1
  set T : Set (ValuationSubring Γ.L) :=
    {Q | Over M.auxDef_206 Q ∧ Q.valuation (Γ.ρ (t Q)) < 1} with h_step_53689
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
    have hD := h_step_41706 M s (fun _ => Γ) (fun i => i.1) (fun i => A i.1) ψ
      (fun i => hA i.1 (hs i.2).1) hinj hψ (fun i => t i.1) (fun i => (ht i.1 (hs i.2).1).1)
    refine le_trans ?_ hD
    calc s.card = ∑ _i : s, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        AuxNs3385.aux_le_lem_9873              hPl h1 i.1 (hs i.2).1 _ (aux_sym_8036 _ (hs i.2).1) (hs i.2).2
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
    refine ⟨aux_sym_8036 Q hQ, hmem Q hQ, ?_⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨fun h => ⟨hQ, h⟩, fun h => h.2⟩

end aux_sym_5167.AuxNs2369
