module
public import Proofs.WittSubspace.CoreArithmeticNs1322WittTeichmullerPrime
public import Proofs.WittSubspace.CoreArithmeticNs1322PolynomialRingsNs182

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.WittSubspaceWeightNs10.Core

theorem witt_mvpoly_poly_prop_lem_6 (hE : IsWittTeichmullerPrimeEqPred) (hD : IsWittPrimeCoeffLtPred2) (hR : MatrixLinearNs2308) (hW : IsWittPrimeCoeffLtPred)
    (hC : IsWittSubspaceEqPred1166) (hT : IsWittSubspaceEqPred332) (hP : IsWittMvpolyPolyEqPred12) (h1 : IsWittMvpolyPolyLtPred20)
    (h_step_hyp_34740 : IsWittSubspaceEqPred1240) (hRT : IsWittSubspaceEqPred804) :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), ArtinGaloisStruct92 p K n den num := by
  intro p _ K _ _ n α β _ _ den num c t hn ht hden hnum h_step_hyp_40868
  exact ⟨norm_le_of_sum_lem p K n den num t, fun N A => hP p K n α β den num t N A, h1 p K n α β den num t hn ht,
    fun τ t₀ γ A h0 hτ hA => h_step_hyp_34740 hD hR p K n α β den num c t hn hden hnum τ t₀ γ A h0 hτ hA,
    fun b A hb hA hV => hRT (hT hE) (hC hD hR hW) hR p K n α β den num c t hn ht hden hnum h_step_hyp_40868 b A hb hA hV⟩

theorem witt_subspace_prop_of_witt_mvpoly_lem_78
    (hR : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), ArtinGaloisStruct92 p K n den num)
    (hT : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), WittMvpolyPolyStruct14 p K n) (hB : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), WittMvpolyPolyStruct20 p K n) (hP : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), InjStruct36 p K n)
    (hC : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), IsMvpolyPolyLogHeightExistsPred p K n) : PolynomialRingsNs54 :=
  fun p _ K _ _ n => ⟨fun α β _ _ den num => hR p K n α β den num, hT p K n, hB p K n, hP p K n, hC p K n⟩

theorem witt_subspace_prop_of_witt_mvpoly_lem_24 (hRE : PolynomialRingsNs182) (h_step_hyp_56438 : IsWittMvpolyPolyLePred2) (val_fld_5846 : IsWittMvpolyPolyLePred18)
    (hSC : IsWittMvpolyPolyLePred50) (h_step_hyp_12922 : IsWittMvpolyPolyNeZeroPred2) (h_mem_hyp_3354 : Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.WittSubspaceNs12) (hT : PolynomialRingsNs54)
    (s n k a κ : ℕ) (hn : 0 < n) (hκ : IsMvpolyPolyPrimeExistsPred70 (s * (n - 1)) ((a + wittSubspaceDef_182 s n) * k) κ)
    (p : ℕ) [Fact p.Prime] (hp : κ < p) (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type)
    [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α) (P : MatrixLinearNs166 K n (α ⊕ β))
    (hs : Fintype.card σ ≤ s) (he : Function.Injective e) (hden : den.totalDegree ≤ k)
    (hnum : ∀ l, (num l).totalDegree ≤ k) (h_step_hyp_40868 : coeffDef_64 p K n (β := β) den ≠ 0)
    (hIn : WittSubspaceStruct4 p K n den num e u k P) :
    ∃ 𝒳, SubmoduleStruct80 p K n den num e u a ((2 * k + n * k + 1) * wittSubspaceDef_182 s n) κ (wittSubspaceDef_614 n k (wittSubspaceDef_182 s n) a + wittSubspaceDef_828 n k (wittSubspaceDef_182 s n) a)
      (wittSubspaceDef_518 n k (wittSubspaceDef_182 s n) a + wittSubspaceDef_762 n k (wittSubspaceDef_182 s n) a + wittSubspaceDef_560 n k (wittSubspaceDef_182 s n) a + k * (wittSubspaceDef_614 n k (wittSubspaceDef_182 s n) a + wittSubspaceDef_828 n k (wittSubspaceDef_182 s n) a) + κ) P 𝒳 := by
  have hθ : 0 < wittSubspaceDef_182 s n := Nat.succ_pos _
  obtain ⟨T, h_prime_mem_hyp_6, val_fld_5822, h_step_hyp_26526, h_tendsto_hyp_58⟩ := (hT p K n).1 α β den num k (wittSubspaceDef_182 s n) hn hθ hden hnum h_step_hyp_40868
  have hspec : WittSubspaceStruct196 p K n den num T k (wittSubspaceDef_182 s n) := ⟨h_prime_mem_hyp_6, val_fld_5822, h_step_hyp_26526, h_tendsto_hyp_58⟩
  obtain ⟨IsPolyCoeffNatDegLePred6, h_eq_hyp_2368⟩ := h_step_hyp_56438 p K n α β den num T k (wittSubspaceDef_182 s n) a P hspec hIn.deg
  obtain ⟨Q, γ, A, j, hj, h_ne_zero_hyp_604, hQ, hγ, hA, hV⟩ := hIn.top
  refine ⟨IsWittMvpolyPolyExistsPred22 p K n T (wittSubspaceDef_182 s n) a P, ⟨IsPolyCoeffNatDegLePred6 _ (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _)), fun τ t₀ γ' h0 hτ hγ' hP => h_eq_hyp_2368 τ t₀ γ' h0 hτ hγ' hP, ?_, ?_⟩⟩
  · intro f X hX
    obtain ⟨R, hR, h_step_hyp_47260⟩ := hIn.loc f
    exact val_fld_5846 n k (wittSubspaceDef_182 s n) a p K α β den num T P R (u f) hRE hT h_mem_hyp_3354 hn hθ hden hnum h_step_hyp_40868 hspec hIn.deg hR h_step_hyp_47260 _ _
      (Nat.le_add_right _ _) ((Nat.add_le_add_right ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) _).trans
        (Nat.le_add_right _ _)) X hX
  · exact h_step_hyp_12922 s n k (wittSubspaceDef_182 s n) a κ hκ p hp K α β den num σ e _ _ _ _ Q γ hn hs le_rfl he (hT p K n).2.2.2.1 h_ne_zero_hyp_604 hQ hγ
      le_rfl fun I hI => hSC n k (wittSubspaceDef_182 s n) a p K α β den num σ e T P Q γ A j hRE hT h_mem_hyp_3354 hn hθ he hden hnum h_step_hyp_40868 hspec
        hIn.deg hj hQ hγ hA hV _ _ _ (Nat.le_add_left _ _)
        (Nat.add_le_add_right ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) _) (Nat.le_add_right _ _) I hI

theorem witt_subspace_prop_lem_656 (hRE : PolynomialRingsNs182) (h_step_hyp_56438 : IsWittMvpolyPolyLePred2) (val_fld_5846 : IsWittMvpolyPolyLePred18)
    (hSC : IsWittMvpolyPolyLePred50) (h_step_hyp_12922 : IsWittMvpolyPolyNeZeroPred2) (h_mem_hyp_3354 : Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.WittSubspaceNs12) : IsWittSubspaceEqPred1146 := by
  intro hT s n k hn
  refine ⟨(2 * k + n * k + 1) * wittSubspaceDef_182 s n, fun a => ?_⟩
  obtain ⟨κ, hκ⟩ := mvpoly_poly_prime_exists_lem_6 (s * (n - 1)) ((a + wittSubspaceDef_182 s n) * k)
  exact ⟨κ, _, _, fun p _ hp K _ _ _ α β σ φ _ _ _ _ den num e u P hs he hden hnum h_step_hyp_40868 hIn =>
    witt_subspace_prop_of_witt_mvpoly_lem_24 hRE h_step_hyp_56438 val_fld_5846 hSC h_step_hyp_12922 h_mem_hyp_3354 hT s n k a κ hn hκ p hp K α β σ φ den num e u P hs he hden hnum h_step_hyp_40868 hIn⟩

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
