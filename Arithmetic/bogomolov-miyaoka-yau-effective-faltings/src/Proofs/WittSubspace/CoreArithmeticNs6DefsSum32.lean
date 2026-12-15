import Proofs.WittSubspace.FlatConvexMeasureNs280

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat.CoreArithmeticNs6
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section Defs
variable (p : ℕ) [Fact p.Prime]
def sumDef_32 : MvPolynomial (Fin 2) (AlgClosureLoc6 p) :=
  (WittVector.teichmuller p (X 0 : MvPolynomial (Fin 2) (AlgClosureLoc6 p)) + WittVector.teichmuller p (X 1)).coeff 1
variable {p} {S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S]
def matrix_linear_eq_lem_8932 (x y : WittVector p S) : S := x.coeff 0 ^ p * y.coeff 1 - y.coeff 0 ^ p * x.coeff 1
def mvpoly_poly_finrank_eq_zero_lem (B A : MvPolynomial (Fin 2) (AlgClosureLoc6 p)) (x y : WittVector p S) : S :=
  aeval ![x.coeff 0, y.coeff 0] B * matrix_linear_eq_lem_8932 x y + x.coeff 0 ^ p * y.coeff 0 ^ p * aeval ![x.coeff 0, y.coeff 0] A
def IsCoreArithmeticExistsPred338 (B A : MvPolynomial (Fin 2) (AlgClosureLoc6 p)) : Prop :=
  ∃ δ : ℕ, B.IsHomogeneous δ ∧ A.IsHomogeneous δ ∧ p ≤ 2 * δ + 1 ∧ 2 * δ ≤ p + 1
variable (p) in
def submoduleMvpolyPolyDef_2 {ι σ 𝒲 : Type} [Fintype σ] (w : ι → ℕ) (g : σ → MvPolynomial ι ℤ) (m : σ → ℕ) (o : 𝒲 → σ → ℝ) (D : ℕ)
    (E : ℝ) (V : 𝒲 → ℝ) : Submodule (AlgClosureLoc6 p) (ConvexMeasureNs280 p 2 ι) :=
  ⨆ (a : σ → ℕ) (_ : ∑ s, a s ≤ p * D) (_ : ∀ v, V v * p ≤ ∑ s, a s * o v s),
    Submodule.span (AlgClosureLoc6 p) {∏ s, (symbol p 2 (g s)).coeff 0 ^ a s} *
      (IsSubmoduleAbsLePred p _ _ 1 D ⊓ IsSubmoduleAbsLePred p _ _ (fun l => (w l : ℝ)) (E - (∑ s, a s * m s : ℕ) / p))
end Defs

abbrev WittSubspaceNs76 (r : ℕ) : Type := Fin 3 × Bool × Fin (r ^ 2) × Fin (r ^ 3 + 1) ⊕ Fin 3
abbrev CoreArithmeticNs2806 (r : ℕ) : Type := Fin 2 ⊕ WittSubspaceNs76 r × Fin 5
namespace WittSubspaceNs76
variable {r : ℕ} (f : WittSubspaceNs76 r)
def matrixDef_10 : Fin 3 := f.elim (·.1) id
def shift : Bool := f.elim (·.2.1) fun _ => false
def e : ℕ := f.elim (fun x => x.2.2.1 + 1) fun _ => 1
def k : ℕ := f.elim (fun x => x.2.2.2) fun _ => r
def mvpolyPolyIdealDef : Fin 5 → ℕ := f.elim (fun _ => ![7 * f.e, 14 * f.k + 20, 21 * f.k + 20, 7, 7]) fun _ => ![1, 2, r + 2, 7, 7]
def coreArithmeticDef_646 (i : Fin 5) : MvPolynomial (CoreArithmeticNs2806 r) ℤ := X (.inr (f, i))
def computable_eq_lem_10 : MvPolynomial (CoreArithmeticNs2806 r) ℤ := ![X (.inl 0), X (.inl 1), X (.inl 0) + X (.inl 1)] f.matrixDef_10
def snd : MvPolynomial (CoreArithmeticNs2806 r) ℤ := ![X (.inl 1), X (.inl 0), X (.inl 0)] f.matrixDef_10
def tensor_liouville_prop_lem_2 : MvPolynomial (CoreArithmeticNs2806 r) ℤ := if f.shift then f.coreArithmeticDef_646 3 else 1
def top : MvPolynomial (CoreArithmeticNs2806 r) ℤ := if f.shift then f.coreArithmeticDef_646 3 * f.computable_eq_lem_10 - f.coreArithmeticDef_646 4 * f.snd else f.computable_eq_lem_10
def mvpolyPolyAbsDef_2 : MvPolynomial (CoreArithmeticNs2806 r) ℤ :=
  (f.coreArithmeticDef_646 2 * f.top) ^ f.e - f.coreArithmeticDef_646 0 ^ f.k * (f.coreArithmeticDef_646 1 * (f.tensor_liouville_prop_lem_2 * f.snd)) ^ f.e
def sum_eq_lem_32 : Fin 6 → MvPolynomial (CoreArithmeticNs2806 r) ℤ := ![f.computable_eq_lem_10, f.snd, f.top, f.coreArithmeticDef_646 0, f.coreArithmeticDef_646 1, f.coreArithmeticDef_646 2]
def polynomialRingsDef_520 : Fin 6 → ℕ := ![1, 1, if f.shift then 8 else 1, f.mvpolyPolyIdealDef 0, f.mvpolyPolyIdealDef 1, f.mvpolyPolyIdealDef 2]
def lead : MvPolynomial (CoreArithmeticNs2806 r) ℤ := f.tensor_liouville_prop_lem_2 ^ 2 * f.coreArithmeticDef_646 2 ^ f.e * f.top ^ (f.e - 1)
def wittSubspaceDef_44 : ℕ := (if f.shift then 14 else 0) + f.e * f.mvpolyPolyIdealDef 2 + (f.e - 1) * f.polynomialRingsDef_520 2
def wittSubspaceDef_810 (o : Fin 6 → ℝ) : ℝ := f.e * o 5 + (f.e - 1) * o 2
structure WittSubspaceStruct284 (o : Fin 6 → ℝ) (G : ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ o s
  least : o 1 ≤ o 0 ∧ o 1 ≤ o 2 ∧ (f.shift = false → o 2 = o 0)
  rel : f.e * (o 5 + o 2) = f.k * o 3 + f.e * (o 4 + o 1)
  wittSubspaceDef_534 : G + o 3 ≤ o 2 + o 1 ∧ G + o 4 ≤ o 2 + o 1 ∧ G + o 5 ≤ o 2 + o 1 ∧ (f.shift = true → G ≤ 2 * o 1)
end WittSubspaceNs76
def mvpolyPolyIdealDef (r : ℕ) : CoreArithmeticNs2806 r → ℕ := Sum.elim (fun _ => 1) fun x => x.1.mvpolyPolyIdealDef x.2
def wittSubspaceDef_864 (r : ℕ) : ℕ := 8 * (r + 1) ^ 3

def WittSubspaceNs846 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (sumDef_32 p).IsHomogeneous p ∧
  ∀ (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] (x y : WittVector p S),
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aeval ![x.coeff 0, y.coeff 0] (sumDef_32 p) ∧
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 ∧ (-x).coeff 1 = -x.coeff 1
def IsMvpolyPolyPrimeExistsPred20 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ (B A : Fin 2 → MvPolynomial (Fin 2) (AlgClosureLoc6 p)) (c : AlgClosureLoc6 p), c ≠ 0 ∧
  (∀ i, IsCoreArithmeticExistsPred338 (B i) (A i) ∧ (X 0 + X 1) ^ p ∣ X 1 ^ p * A i - B i * sumDef_32 p) ∧
  B 1 * A 0 - B 0 * A 1 = C c * (X 0 + X 1) ^ p
def ArtinGaloisNs2698 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ B A : Fin 2 → Fin 3 → MvPolynomial (Fin 2) (AlgClosureLoc6 p),
  (∀ i v, IsCoreArithmeticExistsPred338 (B i v) (A i v)) ∧ (∀ (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] (a b : WittVector p S) i v,
    mvpoly_poly_finrank_eq_zero_lem (B i v) (A i v) (![a, b, a + b] v) (![b, a, a] v) = mvpoly_poly_finrank_eq_zero_lem (B i 0) (A i 0) a b) ∧
  ∀ a b : WittSubspaceNs46 p, IsUnit (a * b * (a + b)) → ∃ i, mvpoly_poly_finrank_eq_zero_lem (B i 0) (A i 0) a b ≠ 0
def WittSubspaceNs590 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι κ 𝒲 : Type) (w : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ)
  (g : Fin 6 → MvPolynomial ι ℤ) (m : Fin 6 → ℕ) (o : 𝒲 → Fin 6 → ℝ) (D T k E' : ℕ) (E : ℝ) (V : 𝒲 → ℝ)
  (Λ : MvPolynomial ι ℤ) (P : ConvexMeasureNs280 p 2 ι) (use : Finset (Fin 6 → Fin (T * D + 1))), (∀ v s, 0 ≤ o v s) →
  (∀ s, (g s).totalDegree ≤ 2 ∧ (g s).IsWeightedHomogeneous w (m s)) → mvpolyPolySubmoduleDef_26 p 2 Λ * P ∈ IsSubmoduleAbsLePred p _ _ 1 D →
  mvpolyPolySubmoduleDef_26 p 2 Λ * P ∈ submoduleMvpolyPolyDef_2 p w g m o D E V ⊔ submodulePrimeDef_6 p 2 D ρ → T * E ≤ E' → 3 * T * D + 12 ≤ k →
  (∀ ψ, (∀ v, T * V v - ∑ s, o v s ≤ ∑ s, (ψ s : ℕ) * o v s) → ψ ∈ use) →
  ArtinGaloisNs134 p 2 k ρ w (Λ ^ T) (fun ψ => ∏ s, g s ^ (ψ s : ℕ)) (fun ψ => ∑ s, (ψ s : ℕ) * m s) use E' (P ^ T)
def WittSubspaceNs278 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (f : WittSubspaceNs76 r) (𝒲 : Type) (o : 𝒲 → Fin 6 → ℝ) (G : 𝒲 → ℝ)
  (B A : MvPolynomial (Fin 2) (AlgClosureLoc6 p)), p ≠ 2 → f.e < p → IsCoreArithmeticExistsPred338 B A → (∀ v, f.WittSubspaceStruct284 (o v) (G v)) →
  mvpoly_poly_finrank_eq_zero_lem B A (symbol p 2 f.computable_eq_lem_10) (symbol p 2 f.snd) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 3 ∧
  mvpolyPolySubmoduleDef_26 p 2 f.lead * mvpoly_poly_finrank_eq_zero_lem B A (symbol p 2 f.computable_eq_lem_10) (symbol p 2 f.snd) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (wittSubspaceDef_864 r) ⊓
    (submoduleMvpolyPolyDef_2 p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o (wittSubspaceDef_864 r) (f.wittSubspaceDef_44 + 5 / 2 + 1 / (2 * p))
      (fun v => f.wittSubspaceDef_810 (o v) + G v + (1 / 2 - 1 / (2 * p)) * o v 1) ⊔ submodulePrimeDef_6 p 2 (wittSubspaceDef_864 r) WittSubspaceNs76.mvpolyPolyAbsDef_2)
def WittSubspaceNs872 : Prop := ∀ (r T k : ℕ) (f : WittSubspaceNs76 r), 0 < T → 50 * T * wittSubspaceDef_864 r ≤ k →
  (∀ l, 0 < mvpolyPolyIdealDef r l ∧ mvpolyPolyIdealDef r l ≤ k) ∧ (∃ D, IsForm k (mvpolyPolyIdealDef r) f.mvpolyPolyAbsDef_2 D) ∧
  IsForm k (mvpolyPolyIdealDef r) (f.lead ^ T) (T * f.wittSubspaceDef_44) ∧
  (∀ s, (f.sum_eq_lem_32 s).totalDegree ≤ 2 ∧ (f.sum_eq_lem_32 s).IsWeightedHomogeneous (mvpolyPolyIdealDef r) (f.polynomialRingsDef_520 s)) ∧
  ∀ ψ : Fin 6 → Fin (T * wittSubspaceDef_864 r + 1),
    IsForm k (mvpolyPolyIdealDef r) (∏ s, f.sum_eq_lem_32 s ^ (ψ s : ℕ)) (∑ s, (ψ s : ℕ) * f.polynomialRingsDef_520 s)

def WittSubspaceCharPNs2 : Prop := WittSubspaceNs846 → IsMvpolyPolyPrimeExistsPred20
def MatrixLinearNs882 : Prop := WittSubspaceNs846 → IsMvpolyPolyPrimeExistsPred20 → ArtinGaloisNs2698
def AbelianHeightsNs58 : Prop := WittSubspaceNs846 → WittSubspaceNs278

end Arithmetic2.Flat.CoreArithmeticNs6
