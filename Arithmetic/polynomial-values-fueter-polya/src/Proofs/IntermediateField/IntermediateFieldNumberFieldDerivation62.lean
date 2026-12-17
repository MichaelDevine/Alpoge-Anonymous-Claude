module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly97

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892

section Defs
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def aux_sym_1962 (F : Type) [Field F] [Algebra F K] (t : K) (d : ℕ) : Set K :=
  {f | IsIntegral (Algebra.adjoin F {t}) f ∧ IsIntegral (Algebra.adjoin F {t⁻¹}) (f / t ^ d)}

def derivationPolyAevalDef (D : Derivation F K K) (t : K) (r : F[X]) (e i : ℕ) (f : K) : K :=
  (e : K) * (aeval t r * D f) + (i : K) * (aeval t (derivative r) * f)

def derivationPolyDef_3 (D : Derivation F K K) (t : K) (r : F[X]) (i : ℕ) : ℕ → K → K
  | 0 => id
  | n + 1 => derivationPolyAevalDef D t r (n + 1) i ∘ derivationPolyDef_3 D t r i n

def derivationPolyDef_4 (D : Derivation F K K) (t : K) (r : F[X]) (n : ℕ) : ℕ → K → K
  | 0 => id
  | M + 1 => derivationPolyDef_4 D t r n M ∘ derivationPolyDef_3 D t r (M + 1) n

end Defs

variable (G : ℕ → ℕ)

def AuxNs5094 : Prop := ∀ G : ℕ → ℕ, aux_sym_8606 G → ∀ (F K : Type) [Field F] [NumberField F]
  [Field K] [Algebra F K] (P₀ : F[X][X]) (t₀ y₀ : K) (g : ℕ) (H : ℝ), AuxNs699 F K →
  AuxNs6188 P₀ t₀ y₀ → auxDef_682 P₀ g → aux_decl_136 P₀ ≤ H →
    ∃ (t y : K) (P : F[X][X]) (e : ℕ), AuxNs6188 P t y ∧ P.Monic ∧ auxDef_682 P (G^[3] g) ∧
      aux_decl_136 P ≤ G^[3] g * (1 + H) ∧ e ≤ G^[3] g ∧
      aux_sym_96 F t y (G^[3] g) (G^[3] g * (1 + H)) t₀ ∧ aux_sym_96 F t y (G^[3] g) (G^[3] g * (1 + H)) y₀ ∧
      IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e) ∧
      ∀ f : K, IsIntegral (Algebra.adjoin F {t⁻¹}) f → ∃ (q : F[X]) (c : ℕ → F[X]), q.eval 0 ≠ 0 ∧
        aeval t⁻¹ q * f = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j

def numberFieldPolyFinsetDef_12 : Prop := auxDef_9374 → AuxNs6020 → AuxNs1765 → ∀ G : ℕ → ℕ, aux_sym_8606 G →
  auxDef_8623 G → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (t y : K)
  (P : F[X][X]) (e g : ℕ) (H : ℝ), AuxNs699 F K → AuxNs6188 P t y → P.Monic → auxDef_682 P (G^[3] g) →
  aux_decl_136 P ≤ G^[3] g * (1 + H) → e ≤ G^[3] g → 0 ≤ H →
  IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e) →
  (∀ f : K, IsIntegral (Algebra.adjoin F {t⁻¹}) f → ∃ (q : F[X]) (c : ℕ → F[X]), q.eval 0 ≠ 0 ∧
    aeval t⁻¹ q * f = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j) →
    ∃ 𝓑 : AuxNs143 F K, 𝓑.t = t ∧
      (∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t}) f →
        ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) ∧
      (∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f →
        ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) ∧
      Fintype.card 𝓑.AuxNs73 ≤ aux_sym_1727 G g ∧ (∀ l, 𝓑.d l ≤ aux_sym_1727 G g) ∧
      (∀ l, aux_sym_96 F t y (aux_sym_1727 G g) (aux_sym_1727 G g * (1 + H)) (𝓑.ω l) ∧
        aux_sym_96 F t y (aux_sym_1727 G g) (aux_sym_1727 G g * (1 + H)) (𝓑.dual l)) ∧
      ∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ aux_sym_1727 G g * (1 + H)

def numberFieldPolyCoeffDef_12 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (P : F[X][X]) (t y : K) (g : ℕ) (H : ℝ), AuxNs6188 P t y → P.Monic → auxDef_682 P g →
  aux_decl_136 P ≤ H → P.discr ≠ 0 ∧ P.discr.natDegree ≤ 2 * g ^ 2 ∧
    (∀ j, ht (P.discr.coeff j) ≤ G g * (1 + H)) ∧ ∃ r : F[X], Squarefree r ∧ r ∣ P.discr ∧
      P.discr ∣ r ^ P.discr.natDegree ∧ ∀ j, ht (r.coeff j) ≤ G g * (1 + H)

def derivationPolyAlgHomDef_4 : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (r : F[X]) (D : Derivation F K K) (k : ℕ) (O : ValuationSubring K),
  AuxNs699 F K → AuxNs6188 P t y → P.Monic → D t = 1 → Squarefree r → P.discr ∣ r ^ k →
  (∀ c : F, algebraMap F K c ∈ O) → t ∈ O →
    (O.valuation (aeval t r) = 1 → ∀ f ∈ O, D f ∈ O) ∧
    (O.valuation (aeval t r) < 1 → ∃ (e : ℕ) (π : K), 0 < e ∧ e ≤ P.natDegree ∧ π ≠ 0 ∧
      O.valuation π < 1 ∧ (∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m) ∧
      O.valuation (aeval t r) = O.valuation π ^ e ∧
      ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
        O.valuation (aeval t r * D f - (m : K) / e * (aeval t (derivative r) * f)) <
          O.valuation f)

def derivationPolyAlgHomDef : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (r : F[X]) (D : Derivation F K K) (k M : ℕ), AuxNs699 F K →
  AuxNs6188 P t y → P.Monic → D t = 1 → Squarefree r → P.discr ∣ r ^ k →
  P.natDegree * P.discr.natDegree ≤ M → ∀ (f : K) (A : F[X][X]),
    aeval t P.discr * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y →
      IsIntegral (Algebra.adjoin F {t}) (derivationPolyDef_4 D t r P.natDegree M f)

def derivationPolyAlgHomDef_2 : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (r : F[X]) (D : Derivation F K K) (k M : ℕ), AuxNs699 F K →
  AuxNs6188 P t y → P.Monic → D t = 1 → Squarefree r → P.discr ∣ r ^ k →
  P.natDegree * P.discr.natDegree ≤ M → ∀ x : K, IsIntegral (Algebra.adjoin F {t}) x →
    ∃ (A : F[X][X]) (c : ℕ → ℕ → F), x = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y +
      ∑ j ∈ Finset.range P.natDegree, ∑ i ∈ Finset.range (2 * P.discr.natDegree),
        algebraMap F K (c j i) * derivationPolyDef_4 D t r P.natDegree M (t ^ i * y ^ j / aeval t P.discr)

def numberFieldDerivationPolyDef_5 : Prop := ∀ G : ℕ → ℕ, aux_sym_8606 G → auxDef_8623 G → ∀ (F K : Type) [Field F]
  [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K) (r : F[X]) (D : Derivation F K K)
  (g M : ℕ) (H : ℝ), AuxNs6188 P t y → D t = 1 → auxDef_682 P g → aux_decl_136 P ≤ H → 0 ≤ H →
  P.discr ≠ 0 → P.discr.natDegree ≤ g → r.natDegree ≤ g → M ≤ g →
  (∀ j, ht (P.discr.coeff j) ≤ H) → (∀ j, ht (r.coeff j) ≤ H) →
    ∀ i j, i < 2 * P.discr.natDegree → j < P.natDegree →
      aux_sym_96 F t y (G^[(g + 2) ^ 9] g) (G^[(g + 2) ^ 9] g * (1 + H))
        (derivationPolyDef_4 D t r P.natDegree M (t ^ i * y ^ j / aeval t P.discr))

def numberFieldPolySubmoduleDef : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (e g : ℕ) (H : ℝ) (ι : Type) [Fintype ι] (f : ι → K), AuxNs699 F K →
  AuxNs6188 P t y → P.Monic → auxDef_682 P g → aux_decl_136 P ≤ H → e ≤ g → Fintype.card ι ≤ g →
  IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e) →
  (∀ x : K, IsIntegral (Algebra.adjoin F {t⁻¹}) x → ∃ (q : F[X]) (c : ℕ → F[X]), q.eval 0 ≠ 0 ∧
    aeval t⁻¹ q * x = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j) →
  (∀ i, IsIntegral (Algebra.adjoin F {t}) (f i) ∧ aux_sym_96 F t y g H (f i)) →
  (∀ x : K, IsIntegral (Algebra.adjoin F {t}) x → ∃ (A : F[X][X]) (c : ι → F),
    x = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y + ∑ i, algebraMap F K (c i) * f i) →
    ∀ d : ℕ, ∃ s : Finset K, s.card ≤ G (g + d) ∧
      (∀ b ∈ s, b ∈ aux_sym_1962 F t d ∧ aux_sym_96 F t y (G (g + d)) (G (g + d) * (1 + H)) b) ∧
      ∀ x ∈ aux_sym_1962 F t d, x ∈ Submodule.span F (s : Set K)

def polyTraceSubmoduleDef : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : ℕ) (s : ℕ → Finset K), AuxNs699 F K → AuxNs6188 P t y → P.Monic →
  (∀ j < P.natDegree, IsIntegral (Algebra.adjoin F {t⁻¹}) (y ^ j / t ^ D)) →
  (∀ d ≤ D, (∀ b ∈ s d, b ∈ aux_sym_1962 F t d) ∧
    ∀ x ∈ aux_sym_1962 F t d, x ∈ Submodule.span F (s d : Set K)) →
    ∃ 𝓑 : AuxNs143 F K, 𝓑.t = t ∧
      (∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t}) f →
        ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) ∧
      (∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f →
        ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) ∧
      (∀ l, 𝓑.d l ≤ D) ∧ 𝓑.ω 0 = 1 ∧ ∀ l, l ≠ 0 → ∃ b ∈ s (𝓑.d l),
        𝓑.ω l = b - ((Algebra.trace F⟮t⟯ K b : F⟮t⟯) : K) / (P.natDegree : K)

def numberFieldPolyTraceDef : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : AuxNs143 F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), AuxNs699 F K → AuxNs6188 P 𝓑.t y →
  P.Monic → auxDef_682 P g → aux_decl_136 P ≤ H → (∀ l, 𝓑.d l ≤ g) →
    (∀ b, aux_sym_96 F 𝓑.t y g H b → aux_sym_96 F 𝓑.t y (G g) (G g * (1 + H))
      (b - ((Algebra.trace F⟮𝓑.t⟯ K b : F⟮𝓑.t⟯) : K) / (P.natDegree : K))) ∧
    ((∀ l, aux_sym_96 F 𝓑.t y g H (𝓑.ω l)) → (∀ l, aux_sym_96 F 𝓑.t y (G g) (G g * (1 + H)) (𝓑.dual l)) ∧
      ∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ G g * (1 + H))

def auxDef_12309 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → numberFieldPolyCoeffDef_12 G'
def auxDef_6600 : Prop := AuxNs1765 → derivationPolyAlgHomDef_4
def auxDef_3003 : Prop := derivationPolyAlgHomDef_4 → derivationPolyAlgHomDef
def auxDef_9462 : Prop := derivationPolyAlgHomDef_4 → derivationPolyAlgHomDef_2
def auxDef_10028 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → numberFieldPolySubmoduleDef G'
def auxDef_8723 : Prop := AuxNs6020 → polyTraceSubmoduleDef
def auxDef_9774 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → numberFieldPolyTraceDef G'

def auxDef_9322 : Prop := auxDef_12309 → auxDef_6600 →
  auxDef_3003 → auxDef_9462 → numberFieldDerivationPolyDef_5 → auxDef_10028 → auxDef_8723 →
  auxDef_9774 → numberFieldPolyFinsetDef_12

def auxDef_14265 : Prop := AuxNs5094 → numberFieldPolyFinsetDef_12 → AuxNs5385

end AuxNs3019.AuxNs6255
