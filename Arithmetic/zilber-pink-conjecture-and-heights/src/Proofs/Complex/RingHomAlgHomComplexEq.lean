module
public import Proofs.NumberField.NumberFieldMvpolyMatrix32

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

private lemma complex_eq_lem_295 (aux_sym_9897 : normDef_21) (g M : ℕ) (hM : 0 < M) :
    (complexExpSumDef_5 M 1 : aux_sym_10374 g M → ℂ) = fun _ => 1 :=
  funext ((aux_sym_9897 g M hM 1).2.2)

theorem aux_lem_18924 : auxDef_4779 := by
  intro hcyc hbij aux_sym_9897 hrefl g M hM N₁ hC hN hB τ hτ L _ _ i y hy hζ _
  refine ⟨L, inferInstance, inferInstance, Algebra.id L, i, RingHom.ext fun _ => rfl, ?_, ?_⟩
  · rw [Module.finrank_self]
    norm_num
  intro F _ _ ρ hρ
  have e : (algebraMap L L ∘ y) = y := funext fun _ => rfl
  rw [e]
  obtain ⟨m₀, H⟩ := hN τ hτ L i y hy hζ F ρ hρ
  refine ⟨m₀, ?_, ?_⟩
  · obtain ⟨aux_sym_6518, h_step_30784⟩ := hy
    have aux_sym_3753 := complex_eq_lem_295 aux_sym_9897 g M hM
    have aux_sym_5181 : RingHom.ker ρ =
        mvpolyMatrixIdealDef_7 L i τ M (Equiv.refl _) (complexExpSumDef_5 M 1) := by
      rw [aux_sym_3753, hrefl]
      exact hρ
    have h_step_30039 : (fun c => complexExpSumDef_5 M 1 c * matrixComplexDef_138 M τ (Equiv.refl _ c)) =
        aux_sym_6518 • (i ∘ y) := by
      funext c
      rw [aux_sym_3753, one_mul, Equiv.refl_apply, h_step_30784]
    have h_step_51422 := H i 1 (Nat.coprime_one_left M) (fun _ h => h) (Equiv.refl _)
      (fun c => ((aux_sym_9897 g M hM 1).2.1 c).symm) τ aux_sym_6518 hτ aux_sym_5181 h_step_30039
    rw [aux_sym_3753] at h_step_51422
    exact hB τ hτ L i y aux_sym_6518 h_step_30784 hζ F ρ hρ m₀ h_step_51422
  · intro s
    obtain ⟨k, hk, aux_sym_1427⟩ := (hcyc M hM L i s hζ).2
    obtain ⟨σ, hσ⟩ := hbij g M hM k hk
    obtain ⟨τ', κ, hτ', aux_sym_5181, h_step_30039⟩ := hC τ hτ L i y hy hζ F ρ hρ s k hk aux_sym_1427 σ hσ
    exact ⟨τ', σ, complexExpSumDef_5 M k, κ, hτ', (aux_sym_9897 g M hM k).1, aux_sym_5181, h_step_30039,
      H s k hk aux_sym_1427 σ hσ τ' κ hτ' aux_sym_5181 h_step_30039⟩

end aux_sym_5167.aux_sym_6953
