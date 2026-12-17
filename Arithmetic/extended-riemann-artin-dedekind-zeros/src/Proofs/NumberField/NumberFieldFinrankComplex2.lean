module

public import Proofs.NumberField.NumberFieldLinearMapAlgHom
public import Proofs.NumberField.NumberFieldLinearMapComplexExists
public import Proofs.NumberField.NumberFieldFinrankLinearMap4
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq2
public import Proofs.NumberField.NumberFieldFinrankLinearMap2
public import Proofs.NumberField.NumberFieldFinrankLinearMapEqZero

@[expose] public section

namespace aux_sym_10207.AuxNs5906

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem finrank_complex_lem {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (τ : Representation ℂ G W) :
    complexProdDef_16 (G := G) (fun (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V) => Module.finrank ℂ (ρ.linHom τ).invariants) := by
  refine ⟨?_, ?_⟩
  · intro V V' _ _ _ _ _ _ ρ ρ' h
    obtain ⟨e⟩ := h
    exact finrank_complex_eq_lem_2 ρ ρ' τ e
  · intro V V' _ _ _ _ _ _ ρ σ
    exact finrank_complex_lem_3 ρ σ τ

open Classical in
theorem finrank_complex_eq_lem_3 {N : complexDef_277 G} (hN : complexProdDef_16 N) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (τ : Representation ℂ G W),
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), N V ρ = Module.finrank ℂ (ρ.linHom τ).invariants := by
  obtain ⟨k, E, _, _, _, σ, hirr, hcov⟩ := complex_exists_lem_17 (G := G)
  obtain ⟨a, h_step_6211⟩ : ∃ a : Fin k → ℕ, ∀ j, a j =
      if ∃ i < j, Nonempty ((σ i).Equiv (σ j)) then 0 else N (E j) (σ j) := ⟨_, fun _ => rfl⟩
  refine ⟨∀ j, Fin (a j) → E j, inferInstance, inferInstance, inferInstance,
    linearMapComplexDef_5 fun j => linearMapComplexDef_5 fun _ : Fin (a j) => σ j, ?_⟩
  intro V _ _ _ ρ
  refine eq_of_complex_lem_9 hN (finrank_complex_lem _) ?_ ρ
  intro U _ _ _ π hπ
  show N U π = Module.finrank ℂ (π.linHom (linearMapComplexDef_5 fun j => linearMapComplexDef_5 fun _ : Fin (a j) => σ j)).invariants
  simp only [finrank_complex_lem_4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨j₁, hj₁⟩ := hcov U π hπ
  set S : Finset (Fin k) := Finset.univ.filter fun j => Nonempty (π.Equiv (σ j)) with hS
  have h_step_50788 : S.Nonempty := ⟨j₁, by simp [S, hj₁]⟩
  obtain ⟨j₀, h_step_46779, h_step_48220⟩ : ∃ j₀ ∈ S, ∀ j ∈ S, j₀ ≤ j :=
    ⟨S.min' h_step_50788, S.min'_mem h_step_50788, fun j hj => S.min'_le j hj⟩
  have aux_sym_1391 : Nonempty (π.Equiv (σ j₀)) := by simpa [S] using h_step_46779
  have aux_sym_2099 : ∀ j, Nonempty (π.Equiv (σ j)) → j₀ ≤ j := fun j hj => h_step_48220 j (by simp [S, hj])
  obtain ⟨f₀⟩ := aux_sym_1391
  have ha₀ : a j₀ = N (E j₀) (σ j₀) := by
    rw [h_step_6211, if_neg]
    rintro ⟨i, hi, ⟨e⟩⟩
    exact absurd (aux_sym_2099 i ⟨f₀.trans e.symm⟩) (not_le.mpr hi)
  have ha : ∀ j, j ≠ j₀ → Nonempty (π.Equiv (σ j)) → a j = 0 := by
    intro j aux_sym_8036 hn
    obtain ⟨f⟩ := hn
    have hlt : j₀ < j := lt_of_le_of_ne (aux_sym_2099 j ⟨f⟩) (Ne.symm aux_sym_8036)
    rw [h_step_6211, if_pos ⟨j₀, hlt, ⟨f₀.symm.trans f⟩⟩]
  have key : ∀ j, a j * Module.finrank ℂ (π.linHom (σ j)).invariants =
      if j = j₀ then N (E j₀) (σ j₀) else 0 := by
    intro j
    rw [finrank_complex_eq_lem_16 π (σ j) hπ (hirr j)]
    by_cases h_step_34372 : j = j₀
    · subst h_step_34372
      rw [if_pos ⟨f₀⟩, if_pos rfl, ha₀, mul_one]
    · rw [if_neg h_step_34372]
      by_cases hn : Nonempty (π.Equiv (σ j))
      · rw [ha j h_step_34372 hn, zero_mul]
      · rw [if_neg hn, mul_zero]
  rw [Finset.sum_congr rfl fun j _ => key j]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact hN.1 U (E j₀) π (σ j₀) ⟨f₀⟩

end

end aux_sym_10207.AuxNs5906
