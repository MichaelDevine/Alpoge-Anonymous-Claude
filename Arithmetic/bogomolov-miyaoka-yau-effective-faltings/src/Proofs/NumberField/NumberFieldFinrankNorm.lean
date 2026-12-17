module
public import Proofs.NumberField.NumberFieldFinrankAlgHom2
public import Proofs.General.AuxLemmas160

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open NumberField Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs416

def AuxNs4761 (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g j : ℕ) (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (q s : ℕ) (𝒜 : V.AuxStruct20 q s) (K A : V.AuxNs84)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.AuxNs32 g →
    K.auxDef_13528 (φ • AuxNs4790.aux_sym_245 𝒜.τ) → aux_sym_9536 g 𝒜.τ φ → (∀ i, 𝒜.aux_decl_540 g K i (κ i)) →
    A.auxDef_3255 m σ → m ≤ g → (∀ l, aux_sym_9536 g 𝒜.τ (σ l)) → (∀ i, 𝒜.aux_decl_540 g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    aux_sym_6190 (e g j (finrank ℚ F)) (P.aux_sym_42 ∘ 𝒜.τ) ∨
    ∀ (c : aux_sym_9762 F → Fin (q + 1)) (T : Finset (aux_sym_9762 F)) (D : T → V.AuxNs84) (h : T → V.K),
      (∀ w, 𝒜.auxDef_13083 P w (c w)) → (∀ w, (D w).algHomDef_115 ∧ 𝒜.aux_decl_540 g (D w) (c w) (h w)) →
      (∑ᶠ w : aux_sym_9762 F, -Real.log (w.norm (P.aux_sym_42 (κ (c w))))) +
          ∑ w : T, (-Real.log (w.1.norm (P.aux_sym_42 (h w))) - w.1.aux_sym_4393) ≤
        1 / (j + 1) * (∑ᶠ w : aux_sym_9762 F, -Real.log (w.norm (P.aux_sym_42 (a (c w))))) +
          err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|)

theorem AuxNs4761.aux_sym_4679 {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (h : AuxNs4761 e err) :
    numberFieldFinrankNormDef_4 (fun g => e g g) fun g => err g g := fun g => h g g

def auxDef_7953 (b j : ℕ) : ℕ := aux_sym_4157.aux_sym_8097 3 ((j + 2) ^ 2 ^ (2 * 10 ^ 15 * (b + 1) ^ 5))

def auxDef_2893 : Prop := AuxNs4761 (fun g j d => auxDef_7953 (g + d) j) fun g j d L => L + auxDef_7953 (g + d) j

end aux_sym_5167.V.AuxNs1303
