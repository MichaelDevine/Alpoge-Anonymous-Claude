module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly79
public import Proofs.NumberField.NumberFieldFinrankNorm

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs1827
open aux_sym_4157 NumberField MvPolynomial Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1303 aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs5494

def intermediateFieldNumberFieldMvpolyDef_10 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (n N : ℕ) (Φ : MvPolynomial (Option (Fin (n + 2))) ℤ),
    let Ψ : MvPolynomial (Fin (n + 2)) k := aeval (fun o : Option (Fin (n + 2)) => o.elim (C θ) X) Φ
    IntermediateField.adjoin ℚ {θ} = ⊤ → θ ≠ 0 → (aux_sym_6190 g fun _ : Unit => θ) → aux_sym_388 g Φ → 0 < n → n + 2 < N →
      Ψ.IsHomogeneous N → (∀ x : Fin (n + 2) → AlgebraicClosure k, (∀ i, aeval x (pderiv i Ψ) = 0) → x = 0) →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (n + 2) → F), aeval x Ψ = 0 → x 0 ≠ 0 →
        (aux_sym_6190 (e g (finrank ℚ F)) fun l : Fin n => x l.succ.castSucc / x 0) ∨
          Height.logHeight x / finrank ℚ F ≤ err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def auxDef_12996 : Prop :=
  intermediateFieldNumberFieldMvpolyDef_10 (fun g _ => auxDef_7394 ((g + 2) ^ 6)) fun g d L => logDef_58 (auxDef_7394 ((g + 2) ^ 6)) d L

def auxDef_4764 : Prop := intermediateFieldNumberFieldMvpolyDef_10 (fun g => auxDef_4561 auxDef_7394 ((g + 2) ^ 6)) fun g d L =>
  auxDef_7394 ((g + 2) ^ 6) * (L / d) + auxDef_7394 ((g + 2) ^ 6 + d)

def numberFieldFinrankNormDef_8 (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g j : ℕ) (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (q s : ℕ) (𝒜 : V.AuxStruct20 q s) (K D A : V.AuxNs84)
    (φ : V.K) (κ h a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.AuxNs32 g →
    K.auxDef_13528 (φ • AuxNs4790.aux_sym_245 𝒜.τ) → aux_sym_9536 g 𝒜.τ φ → (∀ i, 𝒜.aux_decl_540 g K i (κ i)) →
    D.algHomDef_115 → (∀ i, 𝒜.aux_decl_540 g D i (h i)) →
    A.auxDef_3255 m σ → m ≤ g → (∀ l, aux_sym_9536 g 𝒜.τ (σ l)) → (∀ i, 𝒜.aux_decl_540 g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    aux_sym_6190 (e g j (finrank ℚ F)) (P.aux_sym_42 ∘ 𝒜.τ) ∨
    ∀ (c : aux_sym_9762 F → Fin (q + 1)) (S : Finset (aux_sym_9762 F)), (∀ w, 𝒜.auxDef_13083 P w (c w)) →
      (∑ᶠ w : aux_sym_9762 F, -Real.log (w.norm (P.aux_sym_42 (κ (c w))))) +
          (∑ᶠ w : aux_sym_9762 F, -Real.log (w.norm (P.aux_sym_42 (h (c w))))) ≤
        (∑ᶠ (w : aux_sym_9762 F) (_ : w ∉ S), min (-Real.log (w.norm (P.aux_sym_42 (h (c w))))) w.aux_sym_4393) + ∑ w ∈ S, w.aux_sym_4393 +
          1 / (j + 1) * (∑ᶠ w : aux_sym_9762 F, -Real.log (w.norm (P.aux_sym_42 (a (c w))))) +
            err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def auxDef_10001 : Prop :=
  numberFieldFinrankNormDef_8 (fun g j d => auxDef_7953 (g + d) j) fun g j d L => L + auxDef_7953 (g + d) j

def logDef_145 : Prop := AuxNs4761 (fun g j _ => auxDef_7953 g j) fun g j d L =>
  auxDef_7953 g j * (d * (1 + Real.log d) ^ auxDef_7953 g j + L)

def logDef_77 : Prop := numberFieldFinrankNormDef_8 (fun g j _ => auxDef_7953 g j) fun g j d L =>
  auxDef_7953 g j * (d * (1 + Real.log d) ^ auxDef_7953 g j + L)

end aux_sym_5167.AuxNs1827
