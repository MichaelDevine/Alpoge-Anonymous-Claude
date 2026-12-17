import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace39
import Proofs.Galois.GaloisIntermediateFieldNumberField24

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

def AuxNs1802.auxDef_107 (S : AuxNs1802) (g : ℕ) (θ : S.k) : Prop :=
  S.AuxNs3915 g θ ∧ ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
    (Z : S.G.AuxStruct13 K₀) (h_step_41578 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.AuxNs3565 g Z h_step_41578 ζ T₀ ∧ S.aux_sym_2671 Z = Set.univ

def AuxNs1802.auxDef_1922 (S : AuxNs1802) (N : ℕ) (x : S.G.AuxStruct13 S.E) : Prop :=
  ∀ O : ValuationSubring S.E, (N : S.E)⁻¹ ∈ O → S.Integral O x

variable (G : ℕ → ℕ)

def polyAlgHomAevalDef_2 : Prop :=
  ∀ (S : AuxNs1802) (g : ℕ) (θ : S.k), S.auxDef_107 g θ → ∀ O : ValuationSubring S.E, S.AuxNs6688 O →
    (∀ u : S.G.AuxStruct13 S.E, IsOfFinAddOrder u → S.Integral O u) →
    ∀ (q : ℕ) (σ : S.E ≃ₐ[S.k] S.E), 2 ≤ q → q ≤ g → auxDef_824 O q σ → ∃ Φ : Polynomial ℤ, polyDef_65 Φ ∧
      aux_decl_931 (G g) Φ ∧ ∀ u : S.G.AuxStruct13 S.E, IsOfFinAddOrder u → S.AuxNs56 O (Polynomial.aeval (S.aux_sym_47 σ) Φ u) 0

def finsetDef_357 : Prop :=
  ∀ (S : AuxNs1802) (g : ℕ) (θ : S.k), S.auxDef_107 g θ → ∃ V : Finset S.E, AuxNs6548 (G g) V ∧
    ∀ (m : ℕ) (u : S.G.AuxStruct13 S.E) y b, m ≠ 0 → m ≤ g → m • u = 0 → u.AuxNs346 y → y b = 1 → ∀ l, y l ∈ V

def finsetDef_162 : Prop :=
  ∀ (S : AuxNs1802) (g : ℕ) (θ : S.k), S.auxDef_107 g θ → ∃ V : Finset S.E, AuxNs6548 (G g) V ∧
    ∀ O : ValuationSubring S.E, (∀ t ∈ V, t ∈ O) → S.AuxNs6688 O

def galoisIntermediateFieldNumberFieldDef_4 : Prop :=
  ∀ (g N : ℕ) (k E : Type) [Field k] [NumberField k] [Field E] [Algebra k E] [IsAlgClosure k E] (V : Finset E),
    N ≠ 0 → N.primeFactors.card ≤ g → AuxNs6548 g V → ∃ (p : ℕ) (O : ValuationSubring E), p.Prime ∧ ¬ p ∣ N ∧
      g < p ∧ p ≤ G g ∧ O.valuation (p : E) < 1 ∧
      (∀ t ∈ V, t ∈ O) ∧ ∀ F : IntermediateField k E, FiniteDimensional k F →
        (∃ σ ∈ F.fixingSubgroup, ∃ q, 2 ≤ q ∧ q ≤ p ^ (finrank ℚ k * finrank k F) ∧ auxDef_824 O q σ) ∧
          {γ | O.valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ F.fixingSubgroup, auxDef_824 O 1 τ → τ a = a) ∧
            O.valuation a = γ}.encard ≤ (finrank ℚ k * finrank k F + 1 : ℕ)

def mvpolyFinsetCoeffDef_5 : Prop :=
  ∀ (S : AuxNs1802) (g : ℕ) (θ : S.k), S.auxDef_107 g θ →
    ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (δ : S.G.AuxStruct13 L) o b T (H : AddSubgroup (S.G.AuxStruct13 S.E)), S.AuxNs3565 g δ o b T → S.aux_sym_2671 δ = H →
    ∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.auxDef_5983 o e → (0 : S.G.AuxStruct13 S.E).AuxNs346 e →
    ∃ (n : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E) (V : Finset S.E), n ≠ 0 ∧ n ≤ G g ∧
      AuxNs6548 (G g) V ∧ (∀ l, e l ∈ V ∧ ∀ α, (f l).coeff α ∈ V) ∧ (∀ l, eval e (f l) = e l) ∧
      ∀ (p : S.G.AuxStruct13 S.E) x, p.AuxNs346 x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.AuxStruct13 S.E,
        p'.AuxNs346 (fun l => eval x (f l)) ∧ p' - n • p ∈ H ∧
          ∀ s ∈ H, ∀ y, (p + s).AuxNs346 y → y o = 1 → eval y (f o) ≠ 0 → p'.AuxNs346 fun l => eval y (f l)

def galoisIntermediateFieldPolyDef_3 : Prop :=
  ∀ (S : AuxNs1802) (g N : ℕ) (θ : S.k), S.auxDef_107 g θ → N ≠ 0 → N.primeFactors.card ≤ g → S.G.mvpolyDef_23 N →
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.AuxStruct13 Ω) o ξ T (Ψ : S.AuxNs1184 g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (σ : S.E ≃ₐ[S.k] S.E) (Φ : Polynomial ℤ), AuxNs6548 (G g) V ∧ Ψ.V ⊆ V ∧
      σ ∈ F.fixingSubgroup ∧ (∀ t ∈ V, σ t = t) ∧ polyDef_65 Φ ∧ aux_decl_931 (G g) Φ ∧
      ∀ (x : S.G.AuxStruct13 S.E) w (n : ℕ), x.AuxNs346 w → AuxNs1889 (G g) ξ T w → n ≠ 0 → S.auxDef_1922 N x →
        (∀ τ ∈ F.fixingSubgroup, S.aux_sym_47 τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          Polynomial.aeval (S.aux_sym_47 σ) Φ (S.aux_sym_47 τ x - x) ∈ Ψ.H

def galoisIntermediateFieldFinrankDef : Prop :=
  ∀ (S : AuxNs1802) (g N : ℕ) (θ : S.k), S.auxDef_107 g θ → N ≠ 0 → N.primeFactors.card ≤ g → S.G.mvpolyDef_23 N →
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.AuxStruct13 Ω) o ξ T (Ψ : S.AuxNs1184 g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (R : ℕ), AuxNs6548 (G g) V ∧ Ψ.V ⊆ V ∧ R ≠ 0 ∧ R ≤ G g ∧
      ∀ (x : S.G.AuxStruct13 S.E) w (n : ℕ), x.AuxNs346 w → AuxNs1889 (G g) ξ T w → n ≠ 0 → S.auxDef_1922 N x →
        (∀ τ ∈ F.fixingSubgroup, S.aux_sym_47 τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          R • (S.aux_sym_47 τ x - x) ∈ Ψ.H

def auxDef_8829 : Prop := AuxNs4364 → AuxNs2284 → AuxNs2887 → AuxNs2802 →
  ∀ G G', AuxNs156 1 G G' → mvpolyPolyAevalDef_2 G → polyAlgHomAevalDef_2 G'
def auxDef_9879 : Prop := ∀ G G' G'', AuxNs156 1 G G' → AuxNs156 1 G' G'' → AuxNs210 G → AuxNs2489 G G' → AuxNs1276 G →
  AuxNs4747 G → finsetDef_357 G''
def auxDef_4930 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs210 G → finsetDef_357 G → finsetDef_162 G'
def auxDef_6620 : Prop := ∀ G G', AuxNs156 1 G G' → galoisIntermediateFieldNumberFieldDef_7 G → galoisIntermediateFieldNumberFieldDef_4 G'
def auxDef_1687 : Prop :=
  ∀ G G', AuxNs156 1 G G' → AuxNs210 G → AuxNs3687 G → mvpolyPolyFinsetDef_24 G → mvpolyFinsetCardDef_9 G → mvpolyFinsetCoeffDef_5 G'
def auxDef_10121 : Prop := AuxNs2802 → AuxNs5432 → AuxNs2249 → ∀ G G', AuxNs156 1 G G' → AuxNs210 G →
  polyAlgHomAevalDef_2 G → finsetDef_357 G → finsetDef_162 G → galoisIntermediateFieldNumberFieldDef_4 G → AuxNs4747 G → mvpolyFinsetCoeffDef_5 G → galoisIntermediateFieldPolyDef_3 G'
def auxDef_7002 : Prop :=
  ∀ G G', AuxNs156 1 G G' → galoisIntermediateFieldPolyDef_3 G → polyAlgHomAevalDef_16 G → galoisIntermediateFieldFinrankDef G'
def auxDef_3864 : Prop := AuxNs2802 → ∀ G G' G'', AuxNs156 1 G G' → AuxNs156 1 G' G'' → AuxNs210 G →
  AuxNs2489 G G' → AuxNs3112 G → AuxNs1276 G → auxDef_4326 G → galoisIntermediateFieldFinrankDef G → intermediateFieldFinsetDef_2 G →
  derivationAlgHomFinsetDef_2 G → AuxNs2302 G → finsetDef_162 G → numberFieldPlaceDerivationDef_2 G → intermediateFieldNumberFieldFinrankDef_2 G → intermediateFieldNumberFieldPlaceDef_3 G''

end AuxNs3019.AuxNs3294
