import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.MvPolynomial.MvpolyComplexOption2

set_option autoImplicit false

noncomputable section

open MvPolynomial aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_4033 aux_sym_4033.aux_sym_7037 aux_sym_4033.aux_sym_7037.aux_sym_10384

namespace aux_sym_7646.E

attribute [local irreducible] matrixCoeffEvalDef AuxNs3684 AuxStruct249.AuxStruct92 optionDef_24 optionSumDef

theorem MvpolyComplexNs8.aux_sym_110 (K : AuxStruct41) (ge : auxDef_11992) (go : auxDef_14254) (aux_sym_1403 : complexDef_391) (R : ℕ → Prop)
    (hR : ∀ (Γ : AuxStruct232) (b : Γ.α → ℕ), aux_sym_4937 Γ b → aux_sym_4950 Γ fun z => R (b z)) (Q : ∀ T p : ℕ, ℕ → ℕ → (Fin T → ℂ) → (Fin p → ℂ) → Prop)
    (hQ : ∀ (Γ : AuxStruct232) (T E b p : Γ.α → ℕ) (y : ∀ a, Fin (T a) → ℂ) (τ : ∀ a, Fin (p a) → ℂ), aux_sym_4937 Γ T → aux_sym_4937 Γ E → aux_sym_4937 Γ b → aux_sym_4937 Γ p →
      aux_sym_3583 Γ y → aux_sym_3583 Γ τ → aux_sym_4950 Γ fun a => Q (T a) (p a) (E a) (b a) (y a) (τ a)) :
    auxDef_1988 fun D k E => 0 < D.a ∧ R D.b → D.AuxStruct92 k → matrixCoeffEvalDef (aux_sym_6188 D.y) (D.N - (D.n + 1)) D.e (aux_sym_3187 D.G) →
      ∃ p ≤ k, ∃ τ : Fin p → ℂ, Q D.T p E k D.y τ ∧ AuxNs3684 k (aux_sym_3187 D.G) D.y τ := by
  intro Γ D k hs hN hn hd ha hb he hT hk hG hy hg E hE
  have h1 : aux_sym_4950 Γ fun z => 0 < (D z).a ∧ R (D z).b := aux_sym_5420 K (aux_sym_10707 K (aux_sym_2745 1) ha) (hR Γ _ hb)
  have h2 := ge Γ D k hs hN hn hd ha hb he hT hk hG hy hg
  have h3 := go Γ D (fun z => (D z).N - ((D z).n + 1)) hs hN hn hd ha hb he hT (aux_lem_20048 K hN (aux_lem_11114 K hn (aux_sym_2745 1))) hG hy hg
  have h5 : ∀ (Θ : AuxStruct232) (σ : Θ.α → Γ.α), aux_sym_328 Γ Θ σ → ∀ (p : Θ.α → ℕ) (τ : ∀ c, Fin (p c) → ℂ), aux_sym_4937 Θ p → aux_sym_3583 Θ τ → aux_sym_4950 Θ fun c =>
      Q (D (σ c)).T (p c) (E (σ c)) (k (σ c)) (D (σ c)).y (τ c) ∧ AuxNs3684 (k (σ c)) (aux_sym_3187 (D (σ c)).G) (D (σ c)).y (τ c) := by
    intro Θ σ m p τ hp hτ
    have m' : aux_sym_328 (Γ.aux_sym_9982 fun z => Fin ((D z).s + 1)) (Θ.aux_sym_9982 fun c => Fin ((D (σ c)).s + 1)) fun b => ⟨σ b.1, b.2⟩ :=
      ((K.mor Γ fun z => Fin ((D z).s + 1)).2.2.2.2.2 _ _ (aux_decl_406 K m (aux_lem_409 K Θ fun c => Fin ((D (σ c)).s + 1)))).2.1 _
        (aux_decl_434 K Θ fun c => Fin ((D (σ c)).s + 1))
    have g1 : aux_sym_8188 Θ fun c => (D (σ c)).G := (aux_sym_5409 K m' hG :)
    have g2 : aux_sym_3583 Θ fun c => (D (σ c)).y := (aux_sym_1632 K m hy :)
    have aux_sym_8244 : aux_sym_3583 Θ fun c (u : Fin (D (σ c)).N × Fin (D (σ c)).N) => (D (σ c)).g u.1 u.2 := (aux_sym_1632 K m hg :)
    exact aux_sym_5420 K (hQ Θ _ _ _ p _ τ (aux_sym_4826 K m hT) (aux_sym_4826 K m hE) (aux_sym_4826 K m hk) hp g2 hτ)
      (aux_sym_1403 Θ (fun c => D (σ c)) (fun c => k (σ c)) (aux_sym_4826 K m hs) (aux_sym_4826 K m hN) (aux_sym_4826 K m hn) (aux_sym_4826 K m hd) (aux_sym_4826 K m ha) (aux_sym_4826 K m hb)
        (aux_sym_4826 K m he) (aux_sym_4826 K m hT) (aux_sym_4826 K m hk) g1 g2 aux_sym_8244 p τ hp hτ)
  have h4 : aux_sym_4950 Γ fun z => ∃ p ≤ k z, ∃ τ : Fin p → ℂ, Q (D z).T p (E z) (k z) (D z).y τ ∧ AuxNs3684 (k z) (aux_sym_3187 (D z).G) (D z).y τ :=
    aux_sym_1504 K hk (Φ := fun z p => ∃ τ : Fin p → ℂ, Q (D z).T p (E z) (k z) (D z).y τ ∧ AuxNs3684 (k z) (aux_sym_3187 (D z).G) (D z).y τ)
      fun Δ σ m p hp => aux_sym_1878 K (aux_sym_7006 K hp) (Φ := fun b τ => Q (D (σ b)).T (p b) (E (σ b)) (k (σ b)) (D (σ b)).y τ ∧
        AuxNs3684 (k (σ b)) (aux_sym_3187 (D (σ b)).G) (D (σ b)).y τ) fun Θ σ' m' τ hτ =>
          h5 Θ (fun c => σ (σ' c)) (aux_decl_406 K m m') (fun c => p (σ' c)) τ (aux_sym_4826 K m' hp) hτ
  exact aux_decl_375 K h1 (aux_decl_375 K h2 (aux_decl_375 K h3 h4))

theorem aux_lem_8536 : LogStruct8 → auxDef_11992 → auxDef_14254 → complexDef_391 → auxDef_1988 complexDef_76 ∧ (complexDef_69 → auxDef_1988 complexDef_476) := fun f ge go aux_sym_1403 =>
  ⟨MvpolyComplexNs8.aux_sym_110 f.toAuxStruct41 ge go aux_sym_1403 (· = 0) (fun _ _ h => aux_decl_314 (aux_sym_10707 f.toAuxStruct41 h (aux_sym_2745 0)) fun _ => Nat.le_zero.symm)
      (fun _ _ E k y τ => optionDef_24 E k y τ) fun Γ _ E b p y τ hT => f.fld_1838 Γ _ (aux_sym_7006 f.toAuxStruct41 hT) E b p y τ,
    fun t => MvpolyComplexNs8.aux_sym_110 f.toAuxStruct41 ge go aux_sym_1403 (0 < ·) (fun _ _ h => aux_sym_10707 f.toAuxStruct41 (aux_sym_2745 1) h)
      (fun _ _ E k y τ => optionSumDef E k y τ) fun Γ _ E b p y τ hT => t Γ _ (aux_sym_7006 f.toAuxStruct41 hT) E b p y τ⟩

end aux_sym_7646.E
