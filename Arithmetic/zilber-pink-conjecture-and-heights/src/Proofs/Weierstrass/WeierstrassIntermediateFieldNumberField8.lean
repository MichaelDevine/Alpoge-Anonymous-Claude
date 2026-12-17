module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation22

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs5392
open NumberField Height IsDedekindDomain Real Module MvPolynomial
variable {F : Type} [Field F]

def aux_decl_39 (x y : Fin 2 → F) : F := x 0 * y 1 - x 1 * y 0
def auxDef_7984 (a b c u : Fin 2 → F) : F := aux_decl_39 a u * aux_decl_39 b c / (aux_decl_39 a b * aux_decl_39 u c)
def auxDef_10038 {k : ℕ} (x : Fin k → Fin 2 → F) : Prop := ∀ i j, i ≠ j → aux_decl_39 (x i) (x j) ≠ 0
def auxDef_4335 {k : ℕ} (x : Fin k → Fin 2 → F) (q : Fin 4 ↪ Fin k) : F := auxDef_7984 (x (q 0)) (x (q 1)) (x (q 2)) (x (q 3))
def prodDef_24 {k : ℕ} (x : Fin k → Fin 2 → F) (σ : Equiv.Perm (Fin k)) : F :=
  (∏ i, aux_decl_39 (x (σ i)) (x (σ (finRotate k i))))⁻¹

structure AuxNs2124 (F : Type) [Field F] (δ : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous δ
  coprime : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0
namespace AuxNs2124
variable {δ : ℕ} (f : AuxNs2124 F δ)
def lift (x : Fin 2 → F) : Fin 2 → F := fun e => eval x (f.form e)
def auxDef_7416 (x : Fin 2 → F) : Prop := x ≠ 0 ∧ ∃ i j : ℕ, i < j ∧ aux_decl_39 (f.lift^[i] x) (f.lift^[j] x) = 0
def auxDef_2468 (B : ℕ) : Prop := {P : Projectivization F (Fin 2 → F) | f.auxDef_7416 P.rep}.encard ≤ B
variable [NumberField F]
def size : ℝ := logHeight (fun p : Fin 2 × Fin (δ + 1) =>
  (f.form p.1).coeff (Finsupp.single (0 : Fin 2) (p.2 : ℕ) + Finsupp.single (1 : Fin 2) (δ - (p.2 : ℕ)))) + finrank ℚ F
def AuxNs39 (g : AuxNs2124 F δ) (M : GL (Fin 2) F) : Prop := ∀ x, g.lift (M.val.mulVec x) = M.val.mulVec (f.lift x)
def AuxNs3507 : Prop := f.auxDef_7416 ![0, 1] ∧ f.auxDef_7416 ![1, 1] ∧ f.auxDef_7416 ![1, 0]
def aux_decl_161 : Prop := f.AuxNs3507 ∧ ∀ g M, f.AuxNs39 g M → g.AuxNs3507 → f.size ≤ g.size
def AuxNs285 : Prop := f.aux_decl_161 ∧ IntermediateField.adjoin ℚ {t : F | f.auxDef_7416 ![t, 1]} = ⊤
end AuxNs2124

def AuxNs1607 : Prop := ∀ δ, 2 ≤ δ → ∀ d, ∃ B, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ f : AuxNs2124 F δ, f.auxDef_2468 B
def numberFieldDef_202 : Prop := ∀ δ, 2 ≤ δ → ∀ (F : Type) [Field F] [NumberField F], ∃ B, ∀ f : AuxNs2124 F δ, f.auxDef_2468 B
def weierstrassNumberFieldDef_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F], ∃ B : ℕ,
  ∀ (E : WeierstrassCurve F) [E.IsElliptic], {P : E.toAffine.Point | IsOfFinAddOrder P}.encard ≤ B
def numberFieldFinrankDef_22 : Prop := ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F], finrank ℚ F = d →
  ∀ (E : WeierstrassCurve F) [E.IsElliptic], {P : E.toAffine.Point | IsOfFinAddOrder P}.encard ≤ B

variable [NumberField F] {k : ℕ}
def idealLogSumDef_2 (x : Fin k → Fin 2 → F) : ℝ := ∑ᶠ (v : HeightOneSpectrum (𝓞 F))
  (_ : ∃ q, v.valuation F (auxDef_4335 x q) ≠ 1), log (Ideal.absNorm v.asIdeal)
def sumDef_78 (x : Fin k → Fin 2 → F) : ℝ := ∑ q, logHeight₁ (auxDef_4335 x q)
def mvpolyDef_47 (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) : Prop :=
  G ≠ 0 ∧ ∀ i, G.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) e

def numberFieldMvpolyFinrankDef_47 : Prop := ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), mvpolyDef_47 G e ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, auxDef_10038 x →
    aeval (fun p => x p.1 p.2) G ≠ 0 →
    logHeight (prodDef_24 x) ≤ idealLogSumDef_2 x + ε * sumDef_78 x + log |(discr F : ℝ)| + C
def numberFieldMvpolyFinrankDef_52 : Prop := ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), mvpolyDef_47 G e ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, auxDef_10038 x →
    aeval (fun p => x p.1 p.2) G ≠ 0 →
    logHeight (prodDef_24 x) ≤ idealLogSumDef_2 x + ε * sumDef_78 x + C * (1 + log |(discr F : ℝ)|)
def numberFieldFinrankDef : Prop := ∀ k, 13 ≤ k → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F),
  auxDef_10038 x → sumDef_78 x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (prodDef_24 x) - idealLogSumDef_2 x) +
    10 * k ^ 2 * idealLogSumDef_2 x + C * finrank ℚ F
def AuxNs353 : Prop := (∀ δ, 2 ≤ δ → ∀ d, ∃ B, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ f : AuxNs2124 F δ, f.AuxNs285 → f.auxDef_2468 B) → AuxNs1607
def numberFieldDef_49 : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ B : ℕ), 2 ≤ B →
  (∀ f : AuxNs2124 F δ, f.aux_decl_161 → f.auxDef_2468 B) → ∀ f : AuxNs2124 F δ, f.auxDef_2468 B
def numberFieldDef_101 : Prop := ∀ δ, 2 ≤ δ → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (f : AuxNs2124 F δ) x,
  f.auxDef_7416 x → logHeight x ≤ C * f.size
def AuxNs287 : Prop := ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) → IntermediateField.adjoin ℚ S = ⊤ → log |(discr F : ℝ)| ≤ C * J
def numberFieldDef_188 : Prop := ∀ δ, 2 ≤ δ → ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : AuxNs2124 F δ)
  (x : Fin (δ ^ j) → Fin 2 → F), auxDef_10038 x → (∀ i, f.auxDef_7416 (x i)) → idealLogSumDef_2 x ≤ C * δ ^ j * j * f.size
def choice {δ : ℕ} (f : AuxNs2124 F δ) (u : Fin k → Fin 2 → F) (s : Fin k → Bool) : Fin k → Fin 2 → F :=
  fun i => if s i then f.lift (u i) else u i
def AuxNs96 : Prop := ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : AuxNs2124 F δ),
  f.aux_decl_161 → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.auxDef_7416 (u i)) →
    (∀ s, auxDef_10038 (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ sumDef_78 (choice f u s)
def AuxNs4317 : Prop := ∀ δ, 1 ≤ δ → ∀ k e, ∃ B, ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, mvpolyDef_47 G e →
  ∀ (F : Type) [Field F] [NumberField F] (f : AuxNs2124 F δ), ¬ f.auxDef_2468 B → ∃ u : Fin k → Fin 2 → F,
    (∀ i, f.auxDef_7416 (u i)) ∧ ∀ s, auxDef_10038 (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0
def numberFieldDef_3 : Prop := ∀ (d : ℕ) (J : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  {t : F | logHeight₁ t ≤ J}.encard ≤ B
def AuxNs1830 : Prop := numberFieldMvpolyFinrankDef_47 → numberFieldFinrankDef → AuxNs353 → numberFieldDef_101 → AuxNs287 → numberFieldDef_188 → AuxNs96 → AuxNs4317 →
  numberFieldDef_3 → AuxNs1607
def auxDef_1274 : Prop := numberFieldMvpolyFinrankDef_52 → numberFieldFinrankDef → numberFieldDef_49 → numberFieldDef_101 → numberFieldDef_188 → AuxNs96 → AuxNs4317 →
  numberFieldDef_3 → numberFieldDef_202
def auxDef_8381 : Prop := (aux_sym_4157.auxDef_11775 → numberFieldMvpolyFinrankDef_47) ∧ (aux_sym_4157.auxDef_7018 → numberFieldMvpolyFinrankDef_52)
def weierstrassNumberFieldDef_12 : Prop := ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (B : ℕ),
  (∀ f : AuxNs2124 F 4, f.auxDef_2468 B) → ∀ (E : WeierstrassCurve F) [E.IsElliptic],
    {P : E.toAffine.Point | IsOfFinAddOrder P}.encard ≤ (2 * B : ℕ)
end aux_sym_5167.AuxNs5392
