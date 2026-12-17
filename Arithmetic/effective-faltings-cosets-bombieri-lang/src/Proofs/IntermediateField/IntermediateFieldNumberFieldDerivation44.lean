module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly94

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial IsDedekindDomain aux_sym_5167.AuxNs3151
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type}

def AuxNs70 {L : Type} [Field L] (ρ : ι → MvPolynomial (Fin (r + 1)) L) : Prop :=
  ∀ i, ∃ e, (ρ i).IsHomogeneous e

def InteriorInternal (Λ : Fin (r + 1) → Finset (Fin (r + 1))) {L : Type} [Field L] (x : Fin (r + 1) → L) : Prop :=
  ∃ o, Λ o = ∅ ∧ x o ≠ 0

def auxDef_5937 (M : ℕ) (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1))
    {L : Type} [Field L] [Algebra k L] (x y : Fin (r + 1) → L) : L :=
  (∑ l, aeval x (c l) * (if l ∈ Λ then x b / x l else 1) * y l) / x b ^ (M + 1)

structure AuxNs3590 (ρ : ι → MvPolynomial (Fin (r + 1)) k) where
  M : ℕ
  g : ℕ
  c : Fin g → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k
  Λ : Fin (r + 1) → Finset (Fin (r + 1))
  homogeneous : ∀ a b l, (c a b l).IsHomogeneous M
  unit : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), (∀ i, aeval x (ρ i) = 0) → InteriorInternal Λ x →
    ∀ b, x b ≠ 0 → ∀ l ∈ Λ b, x l ≠ 0
  aux_sym_931 : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), (∀ i, aeval x (ρ i) = 0) → InteriorInternal Λ x →
    ∀ a b, x b ≠ 0 → auxDef_5937 M (c a b) (Λ b) b x x = 0
  glue : ∀ (L : Type) [Field L] [Algebra k L] (x y : Fin (r + 1) → L), AuxNs332 ρ x y → InteriorInternal Λ x →
    ∀ a b b', x b ≠ 0 → x b' ≠ 0 → auxDef_5937 M (c a b) (Λ b) b x y = auxDef_5937 M (c a b') (Λ b') b' x y

namespace AuxNs3590
variable {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs3590 ρ)

def auxDef_5983 (o : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) : Prop :=
  ω.Λ o = ∅ ∧ x o = 1 ∧ ∀ i, aeval x (ρ i) = 0

def aux_sym_42 (a : Fin ω.g) (o : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) : L :=
  ∑ l, aeval x (ω.c a o l) * D (x l)

def aux_decl_392 : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L), ω.auxDef_5983 o x →
    ∀ D : Derivation k L L, (∀ a, ω.aux_sym_42 a o x D = 0) → ∀ l, D (x l) = 0

def aux_sym_223 : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L), ω.auxDef_5983 o x →
    ∀ a (D D' : Derivation k L L),
      D (ω.aux_sym_42 a o x D') - D' (ω.aux_sym_42 a o x D) = ω.aux_sym_42 a o x (⁅D, D'⁆ : Derivation k L L)

def AuxNs5216 {E : Type} [Field E] [Algebra k E] (z : Fin (r + 1) → E) : Prop :=
  ∃ (o : Fin (r + 1)) (K : Type) (_ : Field K) (_ : Algebra E K) (ξ : Fin (r + 1) → K), ω.Λ o = ∅ ∧ z o ≠ 0 ∧
    ξ o = 1 ∧ IntermediateField.adjoin E (Set.range ξ) = ⊤ ∧ (∀ i, aeval ξ (map (algebraMap k E) (ρ i)) = 0) ∧
    (∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → eval (fun l => z l / z o) q = 0) ∧
    0 < finrank K (KaehlerDifferential E K) ∧
    finrank E (Submodule.span E (Set.range fun a =>
      ∑ l, aeval ξ (map (algebraMap k E) (ω.c a o l)) • KaehlerDifferential.D E K (ξ l))) =
      finrank K (KaehlerDifferential E K)

def aux_sym_2182 {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ o, ω.Λ o = ∅ → ∃ j, v.valuation F (z o) < v.valuation F (z j)),
    Real.log (Ideal.absNorm v.asIdeal)

def AuxStruct13 (L : Type) [Field L] [Algebra k L] : Type :=
  {P : Projectivization L (Fin (r + 1) → L) // (∀ i, aeval P.rep (ρ i) = 0) ∧ InteriorInternal ω.Λ P.rep}

def AuxStruct13.AuxNs346 {ω : AuxNs3590 ρ} {L : Type} [Field L] [Algebra k L] (P : ω.AuxStruct13 L) (x : Fin (r + 1) → L) : Prop :=
  ∃ h : x ≠ 0, Projectivization.mk L x h = P.1

def AuxStruct13.aux_sym_7508 {ω : AuxNs3590 ρ} {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] (P : ω.AuxStruct13 L)
    (σ : ι' → MvPolynomial (Fin (r + 1)) E) : Prop :=
  ∀ i, aeval P.1.rep (σ i) = 0

structure AuxNs4382 where
  group : ∀ (L : Type) [Field L] [Algebra k L], AddCommGroup (ω.AuxStruct13 L)
  n : ℕ
  law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k
  complete : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.AuxStruct13 L) x y, P.AuxNs346 x → Q.AuxNs346 y →
    ∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0
  sound : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.AuxStruct13 L) x y, P.AuxNs346 x → Q.AuxNs346 y → ∀ j l,
    aeval (Sum.elim x y) (law j l) ≠ 0 → ((group L).sub P Q).AuxNs346 fun l => aeval (Sum.elim x y) (law j l)
  invariant : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.AuxStruct13 L) x y z o o' h_step_39265, P.AuxNs346 x → Q.AuxNs346 y →
    ((group L).sub P Q).AuxNs346 z → ω.auxDef_5983 o x → ω.auxDef_5983 o' y → ω.auxDef_5983 h_step_39265 z →
      ∀ a (D : Derivation k L L), ω.aux_sym_42 a h_step_39265 z D = ω.aux_sym_42 a o x D - ω.aux_sym_42 a o' y D

def AuxNs4382.AuxStruct13 {ω : AuxNs3590 ρ} (_ : ω.AuxNs4382) (L : Type) [Field L] [Algebra k L] : Type := ω.AuxStruct13 L

instance {ω : AuxNs3590 ρ} (G : ω.AuxNs4382) (L : Type) [Field L] [Algebra k L] : AddCommGroup (G.AuxStruct13 L) :=
  G.group L

end AuxNs3590

def AuxNs302 (g : ℕ) (θ : k) (p : MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∃ q, aux_sym_5167.V.aux_sym_7037.aux_sym_388 g q ∧ AuxNs4389.aux_sym_9076 θ q = p

def AuxNs4373 (g : ℕ) [NumberField k] (θ : k) [Fintype ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k)
    (ω : AuxNs3590 ρ) : Prop :=
  IntermediateField.adjoin ℚ {θ} = ⊤ ∧
  (∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ aux_sym_5167.V.aux_sym_7037.aux_sym_388 g μ ∧ aeval (fun _ => θ) μ = 0) ∧
  Fintype.card ι ≤ g ∧ r + 1 ≤ g ∧ ω.M ≤ g ∧ ω.g ≤ g ∧ (∀ i, AuxNs302 g θ (ρ i)) ∧ ∀ a b l, AuxNs302 g θ (ω.c a b l)

def numberFieldMvpolyFinrankDef_12 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ → ∀ ω : AuxNs3590 ρ, ω.aux_decl_392 → ω.aux_sym_223 →
    AuxNs4373 g θ ρ ω → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F),
      (∀ i, aeval z (ρ i) = 0) → InteriorInternal ω.Λ z → ¬ ω.AuxNs5216 (fun l => algebraMap F (AlgebraicClosure F) (z l)) →
      logHeight z ≤ A g * ω.aux_sym_2182 z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldMvpolyFinrankDef_33 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (G : ω.AuxNs4382), ω.aux_decl_392 →
    ω.aux_sym_223 → AuxNs4373 g θ ρ ω → ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, AuxNs70 σ →
    Fintype.card ι + Fintype.card ι' ≤ g → (∀ i, AuxNs302 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.AuxStruct13 E),
      P.AuxNs346 (fun l => algebraMap F E (z l)) → P.aux_sym_7508 σ →
      (∃ H : AddSubgroup (G.AuxStruct13 E), Infinite H ∧ ∀ b ∈ H, (P + b).aux_sym_7508 σ) ∨
        logHeight z ≤ A g * ω.aux_sym_2182 z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def auxDef_8294 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι ι' : Type) [Finite ι] [Finite ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (G : ω.AuxNs4382), ω.aux_decl_392 →
    ω.aux_sym_223 → ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, AuxNs70 σ → ∃ (A : ℝ) (B : ℕ → ℝ),
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.AuxStruct13 E),
      P.AuxNs346 (fun l => algebraMap F E (z l)) → P.aux_sym_7508 σ →
      (∃ H : AddSubgroup (G.AuxStruct13 E), Infinite H ∧ ∀ b ∈ H, (P + b).aux_sym_7508 σ) ∨
        logHeight z ≤ A * ω.aux_sym_2182 z + B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldMvpolyFinsetDef_3 (p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι ι' : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (G : ω.AuxNs4382), ω.aux_decl_392 → ω.aux_sym_223 → p ω.Λ →
    ∀ (E : Type) [Field E] [Algebra k E] [IsAlgClosure k E] (σ : ι' → MvPolynomial (Fin (r + 1)) E), AuxNs70 σ →
    ∀ Γ : AddSubgroup (G.AuxStruct13 E), Γ.FG →
      ∃ s : Finset (G.AuxStruct13 E × AddSubgroup (G.AuxStruct13 E)), ∀ P, (P ∈ Γ ∧ P.aux_sym_7508 σ) ↔ ∃ c ∈ s, P - c.1 ∈ c.2

def auxDef_11635 : Prop := numberFieldMvpolyFinsetDef_3 fun Λ => ∀ b, Λ b = ∅

def auxDef_10677 : Prop := numberFieldMvpolyFinsetDef_3 fun _ => True

end AuxNs3019.AuxNs3294
