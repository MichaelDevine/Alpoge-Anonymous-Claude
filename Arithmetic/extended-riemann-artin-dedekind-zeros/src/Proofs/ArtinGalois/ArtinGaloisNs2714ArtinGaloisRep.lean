module

public import Proofs.ArtinGalois.ArtinGaloisNs2714DiffLt
public import Proofs.ArtinGalois.ArtinGaloisNs2714RepIrredExists
public import Proofs.ArtinGalois.ArtinGaloisNs2714Rep2
public import Proofs.ArtinGalois.ArtinGaloisNs2714ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs2714RepRep
public import Proofs.ArtinGalois.ArtinGaloisNs2714ArtinGaloisEqPart2

@[expose] public section

namespace ArtinDedekindLSeries.ArtinGaloisNs2714

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem artin_galois_prop_of_rep_lem_2 {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (τ : Representation ℂ G W) :
    IsRepEqPred (G := G) (fun (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V) => Module.finrank ℂ (ρ.linHom τ).invariants) := by
  refine ⟨?_, ?_⟩
  · intro V V' _ _ _ _ _ _ ρ ρ' h
    obtain ⟨e⟩ := h
    exact finrank_eq_of_rep_lem_2 ρ ρ' τ e
  · intro V V' _ _ _ _ _ _ ρ σ
    exact finrank_eq_of_rep_lem_6 ρ σ τ

open Classical in
theorem RepFinrankStruct {N : RepStruct G} (hN : IsRepEqPred N) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (τ : Representation ℂ G W),
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), N V ρ = Module.finrank ℂ (ρ.linHom τ).invariants := by
  obtain ⟨k, E, _, _, _, σ, hirr, hcov⟩ := rep_irred_exists_lem (G := G)
  obtain ⟨a, h_step_hyp_7092⟩ : ∃ a : Fin k → ℕ, ∀ j, a j =
      if ∃ i < j, Nonempty ((σ i).Equiv (σ j)) then 0 else N (E j) (σ j) := ⟨_, fun _ => rfl⟩
  refine ⟨∀ j, Fin (a j) → E j, inferInstance, inferInstance, inferInstance,
    IsRepRepPropPred fun j => IsRepRepPropPred fun _ : Fin (a j) => σ j, ?_⟩
  intro V _ _ _ ρ
  refine artin_galois_eq_of_rep_irred_lem hN (artin_galois_prop_of_rep_lem_2 _) ?_ ρ
  intro U _ _ _ π hπ
  show N U π = Module.finrank ℂ (π.linHom (IsRepRepPropPred fun j => IsRepRepPropPred fun _ : Fin (a j) => σ j)).invariants
  simp only [finrank_sum_eq_of_rep_lem, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨j₁, hj₁⟩ := hcov U π hπ
  set S : Finset (Fin k) := Finset.univ.filter fun j => Nonempty (π.Equiv (σ j)) with hS
  have h_nonempty_hyp_44 : S.Nonempty := ⟨j₁, by simp [S, hj₁]⟩
  obtain ⟨j₀, h_step_hyp_52842, h_eventually_hyp_196⟩ : ∃ j₀ ∈ S, ∀ j ∈ S, j₀ ≤ j :=
    ⟨S.min' h_nonempty_hyp_44, S.min'_mem h_nonempty_hyp_44, fun j hj => S.min'_le j hj⟩
  have prop_fld_236 : Nonempty (π.Equiv (σ j₀)) := by simpa [S] using h_step_hyp_52842
  have artin_galois_exists_of_submodule_matrix_lem : ∀ j, Nonempty (π.Equiv (σ j)) → j₀ ≤ j := fun j hj => h_eventually_hyp_196 j (by simp [S, hj])
  obtain ⟨f₀⟩ := prop_fld_236
  have ha₀ : a j₀ = N (E j₀) (σ j₀) := by
    rw [h_step_hyp_7092, if_neg]
    rintro ⟨i, hi, ⟨e⟩⟩
    exact absurd (artin_galois_exists_of_submodule_matrix_lem i ⟨f₀.trans e.symm⟩) (not_le.mpr hi)
  have ha : ∀ j, j ≠ j₀ → Nonempty (π.Equiv (σ j)) → a j = 0 := by
    intro j coeff_ne_zero_of_val_lem hn
    obtain ⟨f⟩ := hn
    have hlt : j₀ < j := lt_of_le_of_ne (artin_galois_exists_of_submodule_matrix_lem j ⟨f⟩) (Ne.symm coeff_ne_zero_of_val_lem)
    rw [h_step_hyp_7092, if_pos ⟨j₀, hlt, ⟨f₀.symm.trans f⟩⟩]
  have key : ∀ j, a j * Module.finrank ℂ (π.linHom (σ j)).invariants =
      if j = j₀ then N (E j₀) (σ j₀) else 0 := by
    intro j
    rw [finrank_eq_of_rep_irred_lem π (σ j) hπ (hirr j)]
    by_cases h_step_hyp_38906 : j = j₀
    · subst h_step_hyp_38906
      rw [if_pos ⟨f₀⟩, if_pos rfl, ha₀, mul_one]
    · rw [if_neg h_step_hyp_38906]
      by_cases hn : Nonempty (π.Equiv (σ j))
      · rw [ha j h_step_hyp_38906 hn, zero_mul]
      · rw [if_neg hn, mul_zero]
  rw [Finset.sum_congr rfl fun j _ => key j]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact hN.1 U (E j₀) π (σ j₀) ⟨f₀⟩

end

end ArtinDedekindLSeries.ArtinGaloisNs2714
