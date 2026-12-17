module
public import Proofs.NumberField.NumberFieldFinrankAlgHom2
public import Proofs.IntermediateField.IntermediateFieldKaehlerMvpolyDefs

@[expose] public section

namespace aux_sym_5167.AuxNs416.AuxNs4368
def auxDef_10187 : ℕ → ℕ := V.aux_sym_7037.aux_sym_1727^[3] V.AuxNs1934.auxDef_12757
def auxDef_13708 : ℕ → ℕ := V.aux_sym_7037.aux_sym_1727^[3] V.AuxNs1934.auxDef_13708
end aux_sym_5167.AuxNs416.AuxNs4368

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs4368
open AlgebraicGeometry NumberField Module IsLocalRing TopologicalSpace aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 AuxNs4790

section Defs
variable {k : Type} [Field k] {V : AuxNs4790 k} (Y : V.X.IdealSheafData)

def algHomDef_261 (x : V.X) : Set V.K :=
  {f | ∃ (U : V.X.affineOpens) (hx : x ∈ U.1), ∃ a ∈ Y.ideal U, algebraMap _ V.K (V.X.presheaf.germ U.1 x hx a) = f}

def sumDef_33 (U : V.X.affineOpens) {n : ℕ} (h : Fin n → V.K) : Prop :=
  ∀ x ∈ U.1, ∀ f, f ∈ algHomDef_261 Y x ↔ ∃ c : Fin n → V.K, (∀ i, AuxNs1037 x (c i)) ∧ f = ∑ i, c i * h i

def numberFieldNormLogDef_8 (l : V.AuxNs5602) : Prop :=
  ∀ x : V.X, ∃ (U : V.X.affineOpens) (n : ℕ) (h : Fin n → V.K) (s : ℕ) (t : Fin s → V.K), x ∈ U.1 ∧
    sumDef_33 Y U h ∧ aux_decl_704 U t ∧ ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
      (P : V.AuxStruct13 F) (w : aux_sym_9762 F), P.pt ∈ U.1 → P.pt ∉ Y.support → (∀ j, w.norm (P.aux_sym_42 (t j)) ≤ w.bound N) →
        |l F P w + Real.log (⨆ i, w.norm (P.aux_sym_42 (h i)))| ≤ Real.log (w.bound N')

def auxDef_13720 (c : ℚ≥0) (W : V.X.IdealSheafData) : Prop := Y ≠ ⊥ ∧ W ≠ ⊥ ∧
  ∀ (x : V.X) (O : ValuationSubring V.K), mvpolyAlgHomAevalDef_18 k V.dim O → (∀ f, AuxNs1037 x f → f ∈ O) →
  (∀ a ∈ maximalIdeal (V.X.presheaf.stalk x), O.valuation (algebraMap _ V.K a) < 1) →
  ∀ η, sumDef_84 x η → ∀ j ∈ algHomDef_261 W x, ∃ (u : Fin V.dim → V.K) (g : V.K), ∃ h ∈ algHomDef_261 Y x, h ≠ 0 ∧
    η = (g / ∏ i, u i) • aux_sym_245 u ∧ (j * g) ^ c.den / h ^ c.num ∈ O

def auxDef_13621 (c : ℚ≥0) : Prop := auxDef_13720 Y c ⊤
end Defs

def sheafNumberFieldFinrankDef_6 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (K A : V.AuxNs84) (p : ℕ) (Y W : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.AuxNs3658 → A.AuxNs6264 → (∀ i, auxDef_13720 (Y i) (c i) (W i)) → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (h_step_55577 aux_sym_966 : V.AuxNs5602) (aux_sym_4378 aux_sym_3329 : Fin p → V.AuxNs5602), K.numberFieldNormLogDef_8 h_step_55577 →
    A.numberFieldNormLogDef_8 aux_sym_966 → (∀ i, numberFieldNormLogDef_8 (Y i) (aux_sym_4378 i)) → (∀ i, numberFieldNormLogDef_8 (W i) (aux_sym_3329 i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.AuxStruct13 F, P.pt ∉ Z →
    ∀ (T : Finset (aux_sym_9762 F)) (j : T → Fin p),
      h_step_55577.aux_decl_136 P + (∑ w : T, ((c (j w) : ℝ) * aux_sym_4378 (j w) F P w - aux_sym_3329 (j w) F P w - w.1.aux_sym_4393)) / finrank k F ≤
        numberFieldFinrankLogDef_100 k F + ε * aux_sym_966.aux_decl_136 P + C

def sheafNumberFieldFinrankDef_7 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (K A : V.AuxNs84) (p : ℕ) (Y W : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.AuxNs3658 → A.AuxNs6264 → (∀ i, auxDef_13720 (Y i) (c i) (W i)) → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (h_step_55577 aux_sym_966 : V.AuxNs5602) (aux_sym_4378 aux_sym_3329 : Fin p → V.AuxNs5602), K.numberFieldNormLogDef_8 h_step_55577 →
    A.numberFieldNormLogDef_8 aux_sym_966 → (∀ i, numberFieldNormLogDef_8 (Y i) (aux_sym_4378 i)) → (∀ i, numberFieldNormLogDef_8 (W i) (aux_sym_3329 i)) → ∀ r : ℕ,
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.AuxStruct13 F, P.pt ∉ Z →
    ∀ (T : Finset (aux_sym_9762 F)) (j : T → Fin p),
      h_step_55577.aux_decl_136 P + (∑ w : T, ((c (j w) : ℝ) * aux_sym_4378 (j w) F P w - aux_sym_3329 (j w) F P w - w.1.aux_sym_4393)) / finrank k F ≤
        ε * aux_sym_966.aux_decl_136 P + C * (1 + Real.log |(discr F : ℝ)|)

def sheafNumberFieldFinrankDef_4 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (K A : V.AuxNs84) (p : ℕ) (Y : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.AuxNs3658 → A.AuxNs6264 → (∀ i, auxDef_13621 (Y i) (c i)) → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (h_step_55577 aux_sym_966 : V.AuxNs5602) (aux_sym_4378 : Fin p → V.AuxNs5602),
    K.numberFieldNormLogDef_8 h_step_55577 → A.numberFieldNormLogDef_8 aux_sym_966 → (∀ i, numberFieldNormLogDef_8 (Y i) (aux_sym_4378 i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.AuxStruct13 F, P.pt ∉ Z →
    ∀ (T : Finset (aux_sym_9762 F)) (j : T → Fin p),
      h_step_55577.aux_decl_136 P + (∑ w : T, ((c (j w) : ℝ) * aux_sym_4378 (j w) F P w - w.1.aux_sym_4393)) / finrank k F ≤
        numberFieldFinrankLogDef_100 k F + ε * aux_sym_966.aux_decl_136 P + C

def numberFieldFinrankNormDef_4 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (q s : ℕ) (𝒜 : V.AuxStruct20 q s) (K A : V.AuxNs84)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.AuxNs32 g →
    K.auxDef_13528 (φ • aux_sym_245 𝒜.τ) → aux_sym_9536 g 𝒜.τ φ → (∀ i, 𝒜.aux_decl_540 g K i (κ i)) →
    A.auxDef_3255 m σ → m ≤ g → (∀ l, aux_sym_9536 g 𝒜.τ (σ l)) → (∀ i, 𝒜.aux_decl_540 g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    aux_sym_6190 (e g (finrank ℚ F)) (P.aux_sym_42 ∘ 𝒜.τ) ∨
    ∀ (b : aux_sym_9762 F → Fin (q + 1)) (T : Finset (aux_sym_9762 F)) (Y W : T → V.X.IdealSheafData) (c : T → ℚ≥0)
      (h j : T → Fin g → V.K), (∀ w, 𝒜.auxDef_13083 P w (b w)) → (∀ w, auxDef_13720 (Y w) (c w) (W w) ∧
        (c w).num + (c w).den ≤ g ∧ sumDef_33 (Y w) (𝒜.U (b w)) (h w) ∧ sumDef_33 (W w) (𝒜.U (b w)) (j w) ∧
        ∀ i, aux_sym_9536 g 𝒜.τ (h w i) ∧ aux_sym_9536 g 𝒜.τ (j w i)) →
      (∑ᶠ w : aux_sym_9762 F, -Real.log (w.norm (P.aux_sym_42 (κ (b w))))) +
          ∑ w : T, (-(c w : ℝ) * Real.log (⨆ i, w.1.norm (P.aux_sym_42 (h w i))) +
            Real.log (⨆ i, w.1.norm (P.aux_sym_42 (j w i))) - w.1.aux_sym_4393) ≤
        1 / (g + 1) * (∑ᶠ w : aux_sym_9762 F, -Real.log (w.norm (P.aux_sym_42 (a (b w))))) +
          err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def auxDef_7810 : Prop := numberFieldFinrankNormDef_4 (auxDef_4561 G) fun g d L => L + G (g + d)
def auxDef_11018 : Prop := numberFieldFinrankNormDef_4 (fun g _ => G g) fun g d L => G (g + d) * (1 + L)

def AuxNs3439 : Prop := (Computable auxDef_10187 ∧ auxDef_7810 auxDef_10187) ∧
  Computable auxDef_13708 ∧ auxDef_11018 auxDef_13708

end aux_sym_5167.AuxNs416.AuxNs4368
