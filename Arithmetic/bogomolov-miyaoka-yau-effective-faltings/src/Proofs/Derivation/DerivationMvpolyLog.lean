module
public import Proofs.Derivation.DerivationMvpolyPoly27

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270)
open Fintype (card)

def derivationMvpolyLogDef_2 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ),
  (∀ X' L' f, 1 ≤ X → X ≤ X' → L ≤ L' → 𝒢.aux_sym_8954 X L f → 𝒢.aux_sym_8954 X' L' f) ∧
  (2 ≤ X → 𝒢.aux_sym_311 X L 𝒢.D ∧ ∀ i, 𝒢.aux_sym_8954 X L (𝒢.T i)) ∧
  (∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i) ∧
  (∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L →
    2 ≤ X → card ι ≤ 2 ^ a → (∀ l, 𝒢.aux_sym_8954 X L (y l)) → aux_sym_270 X (size L) P →
      𝒢.aux_sym_8954 X (L + aux_sym_4185 a 1) (aeval y P)) ∧
  (∀ f, 𝒢.AuxNs1374 a X L 0 → 𝒢.aux_sym_8954 X L f →
    (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 1) f⁻¹) ∧
  (∀ f (v : Derivation ℚ 𝒢.K 𝒢.K), 𝒢.AuxNs1374 a X L 2 → 𝒢.aux_sym_8954 X L f →
    (∀ i, 𝒢.aux_sym_8954 X L (v (𝒢.T i))) → 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) (v f)) ∧
  ∀ L' J, 𝒢.aux_decl_607 a X L L' J → ((2 ^ size L' : ℕ) * Real.log X ≤ J) ∧
    ∀ a₁ L₁ L₁', 𝒢.s ≤ a₁ → a₁ ≤ L₁ → 0 < L₁ → (L₁' ≤ L' → 𝒢.aux_decl_607 a₁ X L₁ L₁' J) ∧
      (∀ k, L₁ + aux_sym_4185 a₁ k ≤ L' → 𝒢.AuxNs1374 a₁ X L₁ k) ∧
      ∀ k, L₁ + aux_sym_4185 a₁ k < L' → 𝒢.AuxNs1374 a₁ (X ^ 2 ^ size L₁) L₁ k

def auxDef_8619 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L X' L' : ℕ) (f : 𝒢.K),
  1 ≤ X → X ≤ X' → L ≤ L' → 𝒢.aux_sym_8954 X L f → 𝒢.aux_sym_8954 X' L' f

def AuxNs3139 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L : ℕ), 2 ≤ X →
  𝒢.aux_sym_311 X L 𝒢.D ∧ ∀ i, 𝒢.aux_sym_8954 X L (𝒢.T i)

def derivationSumDef_2 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F)
  (d : Derivation ℚ 𝒢.K 𝒢.K), d = ∑ i, d (𝒢.T i) • 𝒢.D i

def mvpolyCardAevalDef_5 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L : ℕ) (ι : Type)
  [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X →
    card ι ≤ 2 ^ a → (∀ l, 𝒢.aux_sym_8954 X L (y l)) → aux_sym_270 X (size L) P →
      𝒢.aux_sym_8954 X (L + aux_sym_4185 a 1) (aeval y P)

def AuxNs1446 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L : ℕ) (f : 𝒢.K),
  𝒢.AuxNs1374 a X L 0 → 𝒢.aux_sym_8954 X L f → f ≠ 0 → 𝒢.z.val f ≠ 0

def auxDef_10985 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L : ℕ) (f : 𝒢.K), 1 ≤ X →
  𝒢.aux_sym_8954 X L f → (f ≠ 0 → 𝒢.z.val f ≠ 0) → 𝒢.aux_sym_8954 X (L + 1) f⁻¹

def AuxNs2050 : Prop := ∀ (X L s : ℕ) (K : Type) [Field K] [CharZero K] (T : Fin s → K)
  (f : K), AlgebraicIndependent ℚ T → 2 ≤ X → AuxNs302 X L T f →
    ∃ Q : MvPolynomial (Option (Fin s)) ℤ, aux_sym_270 X (size (L + 1)) Q ∧
      (∀ o, aux_sym_270 X (size (L + 1)) (pderiv o Q)) ∧
      aeval (fun o : Option (Fin s) ↦ o.elim f T) Q = 0 ∧
      aeval (fun o : Option (Fin s) ↦ o.elim f T) (pderiv none Q) ≠ 0

def AuxNs4117 : Prop := ∀ (K : Type) [Field K] [CharZero K] (σ : Type) [Fintype σ]
  (y : σ → K) (f : K) (Q : MvPolynomial (Option σ) ℤ) (d : Derivation ℚ K K),
  aeval (fun o : Option σ ↦ o.elim f y) Q = 0 →
    d f * aeval (fun o : Option σ ↦ o.elim f y) (pderiv none Q) =
      -∑ i, d (y i) * aeval (fun o : Option σ ↦ o.elim f y) (pderiv (some i) Q)

def derivationDef_90 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L : ℕ) (f : 𝒢.K)
  (v : Derivation ℚ 𝒢.K 𝒢.K), 𝒢.AuxNs1374 a X L 2 → 𝒢.aux_sym_8954 X L f →
    (∀ i, 𝒢.aux_sym_8954 X L (v (𝒢.T i))) → 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) (v f)

def AuxNs2051 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L L' : ℕ) (J : ℝ),
  𝒢.aux_decl_607 a X L L' J → ((2 ^ size L' : ℕ) * Real.log X ≤ J) ∧
    ∀ a₁ L₁ L₁', 𝒢.s ≤ a₁ → a₁ ≤ L₁ → 0 < L₁ → L₁' ≤ L' → 𝒢.aux_decl_607 a₁ X L₁ L₁' J

def AuxNs1870 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L L' : ℕ) (J : ℝ),
  𝒢.aux_decl_607 a X L L' J → ∀ a₁ L₁ k, 𝒢.s ≤ a₁ → a₁ ≤ L₁ →
    (L₁ + aux_sym_4185 a₁ k ≤ L' → 𝒢.AuxNs1374 a₁ X L₁ k) ∧
    (L₁ + aux_sym_4185 a₁ k < L' → 𝒢.AuxNs1374 a₁ (X ^ 2 ^ size L₁) L₁ k)

def auxDef_11755 : Prop := cardAevalDef → mvpolyCardAevalDef_5
def AuxNs5291 : Prop := AuxNs5957.intermediateFieldDerivationDef_13 → derivationSumDef_2
def AuxNs4063 : Prop := auxDef_8619 → AuxNs3139 → derivationSumDef_2 →
  mvpolyCardAevalDef_5 → AuxNs1446 → auxDef_10985 → AuxNs2050 → AuxNs4117 → derivationDef_90
def auxDef_1752 : Prop := AuxNs5957.intermediateFieldDerivationDef_13 → cardAevalDef → derivationMvpolyLogDef_2

end aux_sym_5167.V.AuxNs1303
