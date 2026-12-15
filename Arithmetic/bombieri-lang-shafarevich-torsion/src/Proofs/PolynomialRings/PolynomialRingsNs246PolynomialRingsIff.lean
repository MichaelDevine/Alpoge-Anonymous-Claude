module
public import Proofs.PolynomialRings.PolynomialRingsNs246DecodeMvpolyPolyStruct230

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Fintype (card)

def IsPolynomialRingsIffPred16 : Prop :=
  (∀ (γ ι : Type) (P : ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b b' : ℕ), b ≤ b' →
    MvpolyPolyStruct230 P b → MvpolyPolyStruct230 P b') ∧
  (∀ (γ ι : Type) (P Q : ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b : ℕ),
    (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (u : ι → S), P S c u ↔ Q S c u) → MvpolyPolyStruct230 P b → MvpolyPolyStruct230 Q b) ∧
  ∀ (γ ι J : Type) [Fintype J] (P : J → ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b : ℕ),
    (∀ j, MvpolyPolyStruct230 (P j) b) → MvpolyPolyStruct230 (fun S _ _ c u => ∀ j, P j S c u) ((card J + 1) * b)

def PolyNatDegStruct4 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (W f : Polynomial R), W.Monic →
  ((∀ (K : Type) [Field K] [Algebra R K] (ϑ : K), Polynomial.aeval ϑ W = 0 → Polynomial.aeval ϑ f = 0) ↔
    f ^ W.natDegree %ₘ W = 0)

def MvpolyPolyStruct260 : Prop := ∀ (γ ι : Type) (s b : ℕ) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (D P : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)), W.Monic → PolynomialRingsNs1488 b W → PolynomialRingsNs1488 b D →
  PolynomialRingsNs1488 b P → ∃ (κ : Type) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), (∀ i, Bounded2 ((b + 2) ^ 4) (Y i)) ∧
    ∀ (S : Type) [Field S] (c : γ → S) (u : ι → S),
      ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        mvpolyPolyDef_1352 (algebraMap S S' ∘ c) t ϑ W = 0 → mvpolyPolyDef_1352 (algebraMap S S' ∘ Sum.elim c u) t ϑ D ≠ 0 →
          mvpolyPolyDef_1352 (algebraMap S S' ∘ Sum.elim c u) t ϑ P = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y i) = 0)

def IsPolynomialRingsEqPred506 : Prop := PolyNatDegStruct4 → MvpolyPolyStruct260

def IsMvpolyPolyExistsPred28 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), WittSubspaceNs1180 a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r n g : ℕ) (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.PolynomialRingsNs10 ρ g → ∀ (b : Fin (card σ)) (i : Fin r),
    ∃ D P : Polynomial (MvPolynomial ((γ ⊕ PolynomialRingsStruct292 γ σ s r n) ⊕ Fin s) ℤ), PolynomialRingsNs1488 (G g) D ∧
      PolynomialRingsNs1488 (G g) P ∧ ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
        (u : PolynomialRingsStruct292 γ σ s r n → S) (t : Fin s → S') (ϑ : S'),
        let c' := algebraMap S S' ∘ c
        let matrix_linear_eq_lem_2250 := algebraMap S S' ∘ Sum.elim c u
        ((𝒮.Regular2 c' t ϑ → ∑ l, aeval (𝒮.artinGaloisDef_50 c' t ϑ) (pderiv l (ρ i)) *
            (𝒮.artinGaloisDef_50 c' t ϑ l * 𝒮.polynomialRingsDef_630 c' t ϑ (Sum.elim (algebraMap S S' ∘ mvpolyPolyDef_590 u b) 0) l) = 0) ↔
          (mvpolyPolyDef_1352 c' t ϑ 𝒮.W = 0 → mvpolyPolyDef_1352 matrix_linear_eq_lem_2250 t ϑ D ≠ 0 → mvpolyPolyDef_1352 matrix_linear_eq_lem_2250 t ϑ P = 0))

def IsMvpolyPolyExistsPred6 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), WittSubspaceNs1180 a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r n g : ℕ) (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.PolynomialRingsNs10 ρ g →
  ∀ (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r),
    ∃ D P : Polynomial (MvPolynomial ((γ ⊕ PolynomialRingsStruct292 γ σ s r n) ⊕ Fin s) ℤ), PolynomialRingsNs1488 (G g) D ∧
      PolynomialRingsNs1488 (G g) P ∧ ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
        (u : PolynomialRingsStruct292 γ σ s r n → S) (t : Fin s → S') (ϑ : S'),
        let c' := algebraMap S S' ∘ c
        let matrix_linear_eq_lem_2250 := algebraMap S S' ∘ Sum.elim c u
        ((𝒮.Regular2 c' t ϑ → ∀ y, 𝒮.mvpolyPolyMvpolyDef c' t ϑ I ≠ 0 →
            let v := 𝒮.polynomialRingsDef_630 c' t ϑ (Sum.elim (algebraMap S S' ∘ mvpolyPolyDef_590 u b) y)
            (∀ j, v (I j) = 0) → v l ^ n +
              ∑ k, aeval (fun I' => 𝒮.mvpolyPolyMvpolyDef c' t ϑ I' / 𝒮.mvpolyPolyMvpolyDef c' t ϑ I) (IsMvpolyPolySumLePred u b I l k) * v l ^ (k : ℕ) = 0) ↔
          (mvpolyPolyDef_1352 c' t ϑ 𝒮.W = 0 → mvpolyPolyDef_1352 matrix_linear_eq_lem_2250 t ϑ D ≠ 0 → mvpolyPolyDef_1352 matrix_linear_eq_lem_2250 t ϑ P = 0))

def IsMvpolyPolyLePred74 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), WittSubspaceNs1180 a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r n g : ℕ) (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.PolynomialRingsNs10 ρ g →
    MvpolyPolyStruct230 (fun S _ _ c (u : PolynomialRingsStruct292 γ σ s r n → S) => IsMvpolyPolyPropPred2 𝒮 ρ c n (mvpolyPolyDef_590 u) (IsMvpolyPolySumLePred u)) (G^[3] g)

def IsPolynomialRingsEqPred1496 : Prop := IsPolynomialRingsIffPred16 → MvpolyPolyStruct260 → IsMvpolyPolyExistsPred28 → IsMvpolyPolyExistsPred6 → IsMvpolyPolyLePred74

def IsMvpolyPolyLePred50 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), WittSubspaceNs1180 a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r n g : ℕ) (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.PolynomialRingsNs10 ρ g →
    MvpolyPolyStruct230 (fun S _ _ c (u : PolynomialRingsStruct292 γ σ s r n → S) =>
      𝒮.Regular2 c (wittCoeffDef_12 u) (CoreArithmeticNs1824 u) ∧ 𝒮.IsMvpolyPolySumExistsPred c (wittCoeffDef_12 u) (CoreArithmeticNs1824 u) (mvpolyPolyDef_590 u)) (G g)

def MvpolyPolyCoeffStruct44 : Prop := ∀ (γ σ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S] (s r n : ℕ),
  (∀ (u : PolynomialRingsStruct292 γ σ s r n → S) b I l k, (IsMvpolyPolySumLePred u b I l k).totalDegree ≤ n ∧
    ∀ α, (IsMvpolyPolySumLePred u b I l k).coeff α ∈ insert 0 (Set.range u)) ∧
  ∀ (z : Fin (card σ) → γ → S) (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n →
    MvPolynomial (Fin s → σ ⊕ Fin r) S) (t₀ : Fin s → S) (h_step_hyp_47282 : S), (∀ b I l k, (q b I l k).totalDegree ≤ n) →
    ∃ u : PolynomialRingsStruct292 γ σ s r n → S, mvpolyPolyDef_590 u = z ∧ IsMvpolyPolySumLePred u = q ∧ wittCoeffDef_12 u = t₀ ∧ CoreArithmeticNs1824 u = h_step_hyp_47282

def IsPolynomialRingsEqPred668 : Prop := IsPolynomialRingsIffPred16 → MvpolyPolyCoeffStruct44 → IsMvpolyPolyLePred50 → IsMvpolyPolyLePred74 →
  ∀ a G G', CoreArithmeticNs24 a G G' → MvpolyPolyStruct250 a G'

def IsMvpolyPolyExistsPred178 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), WittSubspaceNs1180 a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r g : ℕ) (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ),
  card σ + r ≤ a → 𝒮.PolynomialRingsNs10 ρ g → ∃ (J : Type) (_ : Fintype J) (D P : J → Polynomial (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)),
    (∀ j, PolynomialRingsNs1488 (G g) (D j) ∧ PolynomialRingsNs1488 (G g) (P j)) ∧ ∀ (S : Type) [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S),
      ((𝒮.Regular2 c t ϑ → (∀ i, aeval (𝒮.artinGaloisDef_50 c t ϑ) (ρ i) = 0) ∧ ∀ j, 𝒮.artinGaloisDef_50 c t ϑ (.inl (e j)) = t j) ↔
        ∀ j, mvpolyPolyDef_1352 c t ϑ 𝒮.W = 0 → mvpolyPolyDef_1352 (Sum.elim c Empty.elim) t ϑ (D j) ≠ 0 →
          mvpolyPolyDef_1352 (Sum.elim c Empty.elim) t ϑ (P j) = 0)

def IsPolynomialRingsEqPred646 : Prop := MvpolyPolyStruct260 → IsMvpolyPolyExistsPred178 → ∀ a G G', CoreArithmeticNs24 a G G' → MvpolyPolyStruct70 a G'

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
