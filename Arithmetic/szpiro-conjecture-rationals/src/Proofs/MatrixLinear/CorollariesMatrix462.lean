module
public import Proofs.AbelianHeights.CorollariesMatrixDet74

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace MatrixLinearNs2370

variable (Φ : ℍ → ℂ) (Γ : Subgroup SL(2, ℤ)) (Λ : Submodule ℤ ℂ)

noncomputable def matrixDef_462
    (hconst : ∀ γ ∈ Γ, ∀ τ τ' : ℍ, Φ (γ • τ) - Φ τ = Φ (γ • τ') - Φ τ') :
    Additive Γ →+ ℂ ⧸ Λ :=
  AddMonoidHom.mk' (fun g => Λ.mkQ (Φ (((Additive.toMul g : Γ) : SL(2, ℤ)) • I) - Φ I))
    (fun g h => by
      have key := hconst _ (Additive.toMul g).2 (((Additive.toMul h : Γ) : SL(2, ℤ)) • I) I
      rw [← map_add]
      congr 1
      simp only [toMul_add, Subgroup.coe_mul, mul_smul]
      linear_combination key)

theorem matrix_linear_eq_lem_13874
    (hconst : ∀ γ ∈ Γ, ∀ τ τ' : ℍ, Φ (γ • τ) - Φ τ = Φ (γ • τ') - Φ τ') (g : Γ) :
    matrixDef_462 Φ Γ Λ hconst (Additive.ofMul g) = Λ.mkQ (Φ ((g : SL(2, ℤ)) • I) - Φ I) :=
  rfl

theorem matrix_linear_mem_lem_2492
    (hconst : ∀ γ ∈ Γ, ∀ τ τ' : ℍ, Φ (γ • τ) - Φ τ = Φ (γ • τ') - Φ τ') (B : ℝ)
    (h_card_hyp_132 : ∀ (t : ℕ) (δ : Fin t → SL(2, ℤ)), (∀ i, δ i ∈ Γ) →
      (∀ i j, Φ (δ i • I) - Φ (δ j • I) ∈ Λ → i = j) → (t : ℝ) ≤ B) :
    ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ B ∧ ∀ γ ∈ Γ, ∀ τ : ℍ, (t : ℂ) * (Φ (γ • τ) - Φ τ) ∈ Λ := by
  set χ := matrixDef_462 Φ Γ Λ hconst
  set H := χ.range
  have hfin : ∀ s : Finset (ℂ ⧸ Λ), (s : Set (ℂ ⧸ Λ)) ⊆ (H : Set (ℂ ⧸ Λ)) → (s.card : ℝ) ≤ B := by
    intro s hs
    have hpre : ∀ x : s, ∃ g : Γ, χ (Additive.ofMul g) = x := by
      intro x
      obtain ⟨g, hg⟩ := hs x.2
      exact ⟨Additive.toMul g, hg⟩
    choose g hg using hpre
    refine h_card_hyp_132 s.card (fun i => (g (s.equivFin.symm i) : SL(2, ℤ))) (fun i => (g _).2) ?_
    intro i j hij
    have h0 : Λ.mkQ (Φ ((g (s.equivFin.symm i) : SL(2, ℤ)) • I) -
        Φ ((g (s.equivFin.symm j) : SL(2, ℤ)) • I)) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hij
    have hsub : χ (Additive.ofMul (g (s.equivFin.symm i))) -
        χ (Additive.ofMul (g (s.equivFin.symm j))) = 0 := by
      rw [matrix_linear_eq_lem_13874, matrix_linear_eq_lem_13874, ← map_sub, ← h0]
      congr 1
      ring
    rw [hg, hg, sub_eq_zero] at hsub
    exact s.equivFin.symm.injective (Subtype.ext hsub)
  have h_step_hyp_26294 : (H : Set (ℂ ⧸ Λ)).Finite := by
    by_contra hinf
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈B⌉₊ + 1)
    have h1 := hfin s hs
    rw [hcard] at h1
    push_cast at h1
    linarith [Nat.le_ceil B]
  have : Finite H := h_step_hyp_26294.to_subtype
  refine ⟨Nat.card H, Nat.card_pos, ?_, ?_⟩
  · rw [show Nat.card H = Nat.card (H : Set (ℂ ⧸ Λ)) from rfl,
      Nat.card_eq_card_finite_toFinset h_step_hyp_26294]
    exact hfin _ (by simp)
  · intro γ hγ τ
    rw [hconst γ hγ τ I, ← nsmul_eq_mul, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply,
      map_nsmul]
    have hmem : χ (Additive.ofMul ⟨γ, hγ⟩) ∈ H := AddMonoidHom.mem_range.mpr ⟨_, rfl⟩
    have h_step_hyp_14332 := congrArg Subtype.val (card_nsmul_eq_zero' (G := H) (x := ⟨_, hmem⟩))
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at h_step_hyp_14332
    exact h_step_hyp_14332

end MatrixLinearNs2370

theorem matrix_linear_eq_lem_2998 : MatrixLinearNs2370 := by
  intro h_step_hyp_15686 h_step_hyp_44890 h_step_hyp_33030
  obtain ⟨C, hC⟩ := h_step_hyp_15686
  refine ⟨60 * C, ?_⟩
  intro W L M f a hΔ hL hM h_mem_hyp_4378 h_eq_hyp_4968
  obtain ⟨m, hm1, h_le_hyp_2342, hm⟩ := h_step_hyp_44890 W M f a hM h_mem_hyp_4378 h_eq_hyp_4968
  have hconst := (h_step_hyp_33030 M f a hM h_eq_hyp_4968).2.2.1
  obtain ⟨t, core_arithmetic_eq_lem_1284, h_step_hyp_23630, ht⟩ := MatrixLinearNs2370.matrix_linear_mem_lem_2492 (abelianHeightsDef_800 a) (Gamma1 M) L.lattice
    (fun γ hγ => hconst γ (Gamma1_in_Gamma0 M hγ)) (C * log (2 * M))
    (fun t δ hδ hinj => hC W L M M f a hΔ hL hM dvd_rfl h_mem_hyp_4378 h_eq_hyp_4968 t δ hδ hinj)
  refine ⟨m * t, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_, ?_⟩
  · have hm' : (m : ℝ) ≤ 60 := by exact_mod_cast h_le_hyp_2342
    have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    push_cast
    nlinarith
  · intro γ hγ τ
    obtain ⟨γ', hγ', h⟩ := hm γ hγ
    have key := ht γ' hγ' τ
    rw [← h] at key
    push_cast
    convert key using 1
    ring

end Corollaries
