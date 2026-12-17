module
public import Proofs.Sheaf.SheafNumberFieldFinrank2
public import Proofs.General.AuxLemmas160

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2703
open aux_sym_4157 AlgebraicGeometry NumberField Module TopologicalSpace aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs416.AuxNs4368 AuxNs4790

def auxDef_4884 (a j : ℕ) : ℕ := aux_sym_8097 3 ((j + 2) ^ aux_sym_8097 2 (10 ^ 11 * (a + 1) ^ 2))

def auxDef_14213 (g : ℕ) : ℕ := aux_sym_8097 6 (10 ^ 12 * (g + 1) ^ 2)

def AuxNs4761 (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g n : ℕ) (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (q s : ℕ) (𝒜 : V.AuxStruct20 q s) (K A : V.AuxNs84)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.AuxNs32 g →
    K.auxDef_13528 (φ • aux_sym_245 𝒜.τ) → aux_sym_9536 g 𝒜.τ φ → (∀ i, 𝒜.aux_decl_540 g K i (κ i)) →
    A.auxDef_3255 m σ → m ≤ g → (∀ l, aux_sym_9536 g 𝒜.τ (σ l)) → (∀ i, 𝒜.aux_decl_540 g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    aux_sym_6190 (e g n (finrank ℚ F)) (P.aux_sym_42 ∘ 𝒜.τ) ∨
    ∀ (b : aux_sym_9762 F → Fin (q + 1)) (T : Finset (aux_sym_9762 F)) (Y W : T → V.X.IdealSheafData) (c : T → ℚ≥0)
      (h j : T → Fin g → V.K), (∀ w, 𝒜.auxDef_13083 P w (b w)) → (∀ w, auxDef_13720 (Y w) (c w) (W w) ∧
        (c w).num + (c w).den ≤ g ∧ sumDef_33 (Y w) (𝒜.U (b w)) (h w) ∧ sumDef_33 (W w) (𝒜.U (b w)) (j w) ∧
        ∀ i, aux_sym_9536 g 𝒜.τ (h w i) ∧ aux_sym_9536 g 𝒜.τ (j w i)) →
      (∑ᶠ w : aux_sym_9762 F, -Real.log (w.norm (P.aux_sym_42 (κ (b w))))) +
          ∑ w : T, (-(c w : ℝ) * Real.log (⨆ i, w.1.norm (P.aux_sym_42 (h w i))) +
            Real.log (⨆ i, w.1.norm (P.aux_sym_42 (j w i))) - w.1.aux_sym_4393) ≤
        1 / (n + 1) * (∑ᶠ w : aux_sym_9762 F, -Real.log (w.norm (P.aux_sym_42 (a (b w))))) +
          err g n (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def auxDef_2893 : Prop := AuxNs4761 (fun g n d => auxDef_4884 (g + d) n) fun g n d L => L + auxDef_4884 (g + d) n

def logDef_63 : Prop := AuxNs4761 (fun g n _ => auxDef_4884 g n) fun g n d L =>
  auxDef_4884 g n * (d * (1 + Real.log d) ^ auxDef_4884 g n + L)

def sheafNumberFieldFinrankDef_3 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (K A : V.AuxNs84) (p : ℕ) (Y W : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.AuxNs3658 → A.AuxNs6264 → (∀ i, auxDef_13720 (Y i) (c i) (W i)) → ∀ ε : ℝ, 0 < ε →
  ∃ (B : ℕ) (Z : Closeds V.X), Z ≠ ⊤ ∧ ∀ (h_step_55577 aux_sym_966 : V.AuxNs5602) (aux_sym_4378 aux_sym_3329 : Fin p → V.AuxNs5602),
    K.numberFieldNormLogDef_8 h_step_55577 → A.numberFieldNormLogDef_8 aux_sym_966 → (∀ i, numberFieldNormLogDef_8 (Y i) (aux_sym_4378 i)) →
    (∀ i, numberFieldNormLogDef_8 (W i) (aux_sym_3329 i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F), P.pt ∉ Z →
    ∀ (T : Finset (aux_sym_9762 F)) (j : T → Fin p),
      h_step_55577.aux_decl_136 P + (∑ w : T, ((c (j w) : ℝ) * aux_sym_4378 (j w) F P w - aux_sym_3329 (j w) F P w - w.1.aux_sym_4393)) / finrank k F ≤
        ε * aux_sym_966.aux_decl_136 P + C * ((1 + Real.log (finrank ℚ F)) ^ B + Real.log |(discr F : ℝ)| / finrank ℚ F)

end aux_sym_5167.AuxNs2703
