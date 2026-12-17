import Proofs.NumberField.NumberFieldFinrankNorm7

noncomputable section
namespace aux_sym_5167.AuxNs1827
open NumberField Module TopologicalSpace aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs416 AuxNs4790

section
variable {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k}

structure AuxStruct29 (K D A : V.AuxNs84) (g : ℕ) where
  q : ℕ
  s : ℕ
  atlas : V.AuxStruct20 q s
  φ : V.K
  κ : Fin (q + 1) → V.K
  h : Fin (q + 1) → V.K
  a : Fin (q + 1) → V.K
  m : ℕ
  σ : Fin (V.dim + 1) → V.K
  nonempty : ∀ i, ∃ x, x ∈ (atlas.U i).1
  size : atlas.AuxNs32 g
  form : K.auxDef_13528 (φ • aux_sym_245 atlas.τ) ∧ aux_sym_9536 g atlas.τ φ
  equations : ∀ i, atlas.aux_decl_540 g K i (κ i) ∧ atlas.aux_decl_540 g D i (h i) ∧ atlas.aux_decl_540 g A i (a i)
  sections : A.auxDef_3255 m σ ∧ m ≤ g ∧ ∀ l, aux_sym_9536 g atlas.τ (σ l)

variable {K D A : V.AuxNs84} {g : ℕ}

def AuxStruct29.aux_decl_737 (Δ : AuxStruct29 K D A g) (e : ℕ) : Set V.X :=
  K.aux_decl_382 ∪ D.aux_decl_382 ∪ A.aux_decl_382 ∪ ({x | ∃ i, x ∉ (Δ.atlas.U i).1} ∪ {x | ¬ AuxNs5534 x (Δ.σ 0)} ∪
    {x | ∃ H : MvPolynomial (Fin V.dim) ℤ, H ≠ 0 ∧ aux_sym_388 e H ∧ ¬ AuxNs5534 x (MvPolynomial.aeval Δ.atlas.τ H)})

def AuxStruct29.auxDef_8123 (Δ : AuxStruct29 K D A g) (e : ℕ) (ε : ℝ) (h_step_55577 aux_sym_7133 aux_sym_966 : V.AuxNs5602) (N : ℕ+) : Prop :=
  numberFieldNormLogDef_4 Δ.atlas K Δ.κ h_step_55577 (aux_decl_18 e) N ∧ numberFieldNormLogDef_4 Δ.atlas D Δ.h aux_sym_7133 (aux_decl_18 e) N ∧
    numberFieldNormLogDef_4 Δ.atlas A Δ.a aux_sym_966 (aux_decl_18 e) N ∧
    (1 < ε → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F), P.pt ∉ Δ.aux_decl_737 e →
      -Real.log (N : ℕ) ≤ aux_sym_966.aux_decl_136 P / finrank ℚ k)

def numberFieldFinrankFinsetDef_23 (h_step_55577 aux_sym_7133 aux_sym_966 : V.AuxNs5602) (S : Finset (aux_sym_9762 k)) (ε : ℝ) {F : Type} [Field F] [NumberField F]
    [Algebra k F] (P : V.AuxStruct13 F) (err : ℝ) : Prop :=
  h_step_55577.aux_decl_136 P / finrank ℚ k + aux_sym_7133.aux_decl_136 P / finrank ℚ k ≤
    aux_sym_7133.finrankSumDef P S / finrank ℚ k + ε * (aux_sym_966.aux_decl_136 P / finrank ℚ k) + err

def weilTerm_2 (S : Finset (aux_sym_9762 k)) (ε : ℝ) (N : ℕ+) : ℝ :=
  (8 + ε) * Real.log (N : ℕ) + 2 * (Real.log 2 + ∑ v ∈ S, v.aux_sym_4393)
end

def logRoot_2 (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def numberFieldFinrankLogDef_48 (G : ℕ → ℕ) (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (K D A : V.AuxNs84),
    K.AuxNs3658 → D.algHomDef_115 → A.AuxNs6264 → (∃ g, Nonempty (AuxStruct29 K D A g)) ∧ ∀ (g : ℕ) (Δ : AuxStruct29 K D A g),
  (∀ e, IsClosed (Δ.aux_decl_737 e) ∧ Δ.aux_decl_737 e ≠ Set.univ) ∧ ∀ ε > (0 : ℝ), ∀ h_step_55577 aux_sym_7133 aux_sym_966 : V.AuxNs5602,
    (K.numberFieldNormLogDef_8 h_step_55577 → D.numberFieldNormLogDef_8 aux_sym_7133 → A.numberFieldNormLogDef_8 aux_sym_966 → ∃ N, Δ.auxDef_8123 (G g) ε h_step_55577 aux_sym_7133 aux_sym_966 N) ∧
  ∀ N, Δ.auxDef_8123 (G g) ε h_step_55577 aux_sym_7133 aux_sym_966 N →
    ∀ (S : Finset (aux_sym_9762 k)) (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F) (B : ℕ),
      P.pt ∉ Δ.aux_decl_737 (max (G g) B) →
      (∀ r, finrank k F ≤ r → B = T (g + r * finrank ℚ k) ⌊ε⁻¹⌋₊ →
        numberFieldFinrankFinsetDef_23 h_step_55577 aux_sym_7133 aux_sym_966 S ε P (logRoot_2 F + (B + weilTerm_2 S ε N))) ∧
      (B = T g ⌊ε⁻¹⌋₊ → numberFieldFinrankFinsetDef_23 h_step_55577 aux_sym_7133 aux_sym_966 S ε P
        (2 ^ B * (B + weilTerm_2 S ε N) * Real.log (2 * finrank ℚ F) ^ B * (1 + logRoot_2 F)))

def numberFieldFinrankLogDef_118 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (K D A : V.AuxNs84),
    K.AuxNs3658 → D.algHomDef_115 → A.AuxNs6264 → ∀ ε > (0 : ℝ),
  (∀ r : ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ K.aux_decl_382 ∪ D.aux_decl_382 ∪ A.aux_decl_382 ⊆ Z ∧
    ∀ (S : Finset (aux_sym_9762 k)) (h_step_55577 aux_sym_7133 aux_sym_966 : V.AuxNs5602),
      K.numberFieldNormLogDef_8 h_step_55577 → D.numberFieldNormLogDef_8 aux_sym_7133 → A.numberFieldNormLogDef_8 aux_sym_966 → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.AuxStruct13 F, P.pt ∉ Z →
      numberFieldFinrankFinsetDef_23 h_step_55577 aux_sym_7133 aux_sym_966 S ε P (logRoot_2 F + C)) ∧
  ∃ (Z : Closeds V.X) (B : ℕ), Z ≠ ⊤ ∧ K.aux_decl_382 ∪ D.aux_decl_382 ∪ A.aux_decl_382 ⊆ Z ∧
    ∀ (S : Finset (aux_sym_9762 k)) (h_step_55577 aux_sym_7133 aux_sym_966 : V.AuxNs5602),
      K.numberFieldNormLogDef_8 h_step_55577 → D.numberFieldNormLogDef_8 aux_sym_7133 → A.numberFieldNormLogDef_8 aux_sym_966 → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F), P.pt ∉ Z →
      numberFieldFinrankFinsetDef_23 h_step_55577 aux_sym_7133 aux_sym_966 S ε P (C * Real.log (2 * finrank ℚ F) ^ B * (1 + logRoot_2 F))

end aux_sym_5167.AuxNs1827
