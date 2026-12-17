module
public import Proofs.WittVector.WittMvpolyPrime12
public import Proofs.WittVector.WittMvpolySubmodule53

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10678.Core

theorem witt_mvpoly_lem_10 (hE : wittPrimeCoeffDef) (hD : wittPrimeCoeffDef_9) (hR : AuxNs5583) (hW : wittPrimeCoeffDef_3)
    (hC : auxDef_10221) (hT : auxDef_2854) (hP : wittMvpolyPrimeDef_35) (h1 : wittMvpolyPrimeDef_46)
    (h_step_30612 : auxDef_11064) (hRT : auxDef_7030) :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), auxDef_1888 p K n den num := by
  intro p _ K _ _ n α β _ _ den num c t hn ht hden hnum h_step_36098
  exact ⟨aux_decl_93 p K n den num t, fun N A => hP p K n α β den num t N A, h1 p K n α β den num t hn ht,
    fun τ t₀ γ A h0 hτ hA => h_step_30612 hD hR p K n α β den num c t hn hden hnum τ t₀ γ A h0 hτ hA,
    fun b A hb hA hV => hRT (hT hE) (hC hD hR hW) hR p K n α β den num c t hn ht hden hnum h_step_36098 b A hb hA hV⟩

theorem aux_lem_27563
    (hR : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), auxDef_1888 p K n den num)
    (hT : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), wittMvpolyDef_5 p K n) (hB : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), wittMvpolySubmoduleDef_13 p K n) (hP : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), wittDef_12 p K n)
    (hC : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), auxDef_132 p K n) : AuxNs210 :=
  fun p _ K _ _ n => ⟨fun α β _ _ den num => hR p K n α β den num, hT p K n, hB p K n, hP p K n, hC p K n⟩

theorem exists_of_witt_mvpoly_lem (hRE : AuxNs649) (h_step_49945 : wittMvpolyLinearMapDef) (aux_sym_9614 : wittMvpolyLinearMapDef_3)
    (hSC : wittMvpolyLinearMapDef_5) (h_step_11403 : wittMvpolySubmoduleDef_15) (h_step_43722 : aux_sym_5167.aux_sym_10678.AuxNs2143.AuxNs69) (hT : AuxNs210)
    (s n k a κ : ℕ) (hn : 0 < n) (hκ : mvpolyPrimeSumDef_6 (s * (n - 1)) ((a + auxDef_1877 s n) * k) κ)
    (p : ℕ) [Fact p.Prime] (hp : κ < p) (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type)
    [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α) (P : AuxNs536 K n (α ⊕ β))
    (hs : Fintype.card σ ≤ s) (he : Function.Injective e) (hden : den.totalDegree ≤ k)
    (hnum : ∀ l, (num l).totalDegree ≤ k) (h_step_36098 : aux_sym_5221 p K n (β := β) den ≠ 0)
    (hIn : AuxStruct25 p K n den num e u k P) :
    ∃ 𝒳, MvpolySubmoduleStruct2 p K n den num e u a ((2 * k + n * k + 1) * auxDef_1877 s n) κ (auxDef_8081 n k (auxDef_1877 s n) a + auxDef_11105 n k (auxDef_1877 s n) a)
      (auxDef_6629 n k (auxDef_1877 s n) a + auxDef_10033 n k (auxDef_1877 s n) a + auxDef_7361 n k (auxDef_1877 s n) a + k * (auxDef_8081 n k (auxDef_1877 s n) a + auxDef_11105 n k (auxDef_1877 s n) a) + κ) P 𝒳 := by
  have hθ : 0 < auxDef_1877 s n := Nat.succ_pos _
  obtain ⟨T, h_step_18917, aux_sym_9572, h_step_23456, h_step_23726⟩ := (hT p K n).1 α β den num k (auxDef_1877 s n) hn hθ hden hnum h_step_36098
  have hspec : LinearMapStruct p K n den num T k (auxDef_1877 s n) := ⟨h_step_18917, aux_sym_9572, h_step_23456, h_step_23726⟩
  obtain ⟨aux_sym_8921, h_step_13495⟩ := h_step_49945 p K n α β den num T k (auxDef_1877 s n) a P hspec hIn.deg
  obtain ⟨Q, γ, A, j, hj, h_step_17208, hQ, hγ, hA, hV⟩ := hIn.top
  refine ⟨submoduleLinearMapDef_8 p K n T (auxDef_1877 s n) a P, ⟨aux_sym_8921 _ (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _)), fun τ t₀ γ' h0 hτ hγ' hP => h_step_13495 τ t₀ γ' h0 hτ hγ' hP, ?_, ?_⟩⟩
  · intro f X hX
    obtain ⟨R, hR, h_step_41774⟩ := hIn.loc f
    exact aux_sym_9614 n k (auxDef_1877 s n) a p K α β den num T P R (u f) hRE hT h_step_43722 hn hθ hden hnum h_step_36098 hspec hIn.deg hR h_step_41774 _ _
      (Nat.le_add_right _ _) ((Nat.add_le_add_right ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) _).trans
        (Nat.le_add_right _ _)) X hX
  · exact h_step_11403 s n k (auxDef_1877 s n) a κ hκ p hp K α β den num σ e _ _ _ _ Q γ hn hs le_rfl he (hT p K n).2.2.2.1 h_step_17208 hQ hγ
      le_rfl fun I hI => hSC n k (auxDef_1877 s n) a p K α β den num σ e T P Q γ A j hRE hT h_step_43722 hn hθ he hden hnum h_step_36098 hspec
        hIn.deg hj hQ hγ hA hV _ _ _ (Nat.le_add_left _ _)
        (Nat.add_le_add_right ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) _) (Nat.le_add_right _ _) I hI

theorem aux_lem_21529 (hRE : AuxNs649) (h_step_49945 : wittMvpolyLinearMapDef) (aux_sym_9614 : wittMvpolyLinearMapDef_3)
    (hSC : wittMvpolyLinearMapDef_5) (h_step_11403 : wittMvpolySubmoduleDef_15) (h_step_43722 : aux_sym_5167.aux_sym_10678.AuxNs2143.AuxNs69) : auxDef_10144 := by
  intro hT s n k hn
  refine ⟨(2 * k + n * k + 1) * auxDef_1877 s n, fun a => ?_⟩
  obtain ⟨κ, hκ⟩ := mvpoly_prime_ne_zero_lem (s * (n - 1)) ((a + auxDef_1877 s n) * k)
  exact ⟨κ, _, _, fun p _ hp K _ _ _ α β σ φ _ _ _ _ den num e u P hs he hden hnum h_step_36098 hIn =>
    exists_of_witt_mvpoly_lem hRE h_step_49945 aux_sym_9614 hSC h_step_11403 h_step_43722 hT s n k a κ hn hκ p hp K α β σ φ den num e u P hs he hden hnum h_step_36098 hIn⟩

end aux_sym_5167.aux_sym_10678.AuxNs2322
