module
public import Proofs.PolynomialRings.MatrixLinearNs2836MvpolyPolyPred44
public import Mathlib.RingTheory.Etale.StandardEtale

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1512
open MvPolynomial Arithmetic2.V.EffectiveForm Fintype

def IsMvpolyPolyPrimeExistsPred46 : Prop := ∀ (p : ℕ) [Fact p.Prime] (σ S : Type) [CommRing S] [CharP S p]
  (P : StandardEtalePair (MvPolynomial σ ℤ)) (x : P.Ring →+* S) (ξ : σ → S),
    ∃ δ, MatrixLinearNs24.CoreArithmeticNs1076 p x 1 δ ∧ ∀ j, δ (algebraMap (MvPolynomial σ ℤ) P.Ring (X j)) = ξ j

def MvpolyPolyPrimeStruct22 : Prop := ∀ (k : Type) [Field k] (n : ℕ) (Δ f : MvPolynomial (Fin (n + 1)) k)
  (g : MvPolynomial (Fin n) k), Δ.IsHomogeneous Δ.totalDegree → Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0 →
    g ≠ 0 → Prime f → f ∣ Δ → ¬ f ∣ rename Fin.succ g

variable {ι α β γ K : Type} [Fintype α] [Fintype β] [Field K] [CharZero K]

def IsCardAbsSumLePred2 {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} (π : PolynomialRingsNs82 s ρ w θ u v n)
    {S : Type} [Field S] (t : Fin (n + 2) → S) (y : S) (o : Option ι) : S :=
  (aeval t π.Δ)⁻¹ * (π.num o).eval₂ (aeval t).toRingHom y

def IsMvpolyPolyPropPred82 {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} (π : PolynomialRingsNs82 s ρ w θ u v n)
    {k S : Type} [Field k] [Field S] [Algebra k S] (O : ValuationSubring S) (t : Fin (n + 2) → S) (y : S)
    (f : MvPolynomial (Fin (n + 2)) k) : Prop :=
  Function.Injective (aeval (R := k) t) ∧ Prime f ∧ f ∣ map (Int.castRingHom k) π.Δ ∧
    (∀ a, aeval t a ∈ O ∧ (O.valuation (aeval t a) < 1 ↔ f ∣ a)) ∧ π.F.eval₂ (aeval t).toRingHom y = 0

def PolynomialRingsNs2034 : Prop := IsMvpolyPolyPrimeExistsPred4 → IsMvpolyPolyPrimeExistsPred46 → MvpolyPolyPrimeStruct22 →
  ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Field K] [CharZero K] (s ρ b n : ℕ) (w : ι → K) (θ : α → ι)
  (u : β → ι) (v : γ → ι) (π : PolynomialRingsNs82 s ρ w θ u v n) (p : ℕ) [Fact p.Prime], 2 ^ s < p →
  (∃ a, w (θ a) = 1) → ∀ c : MvPolynomial ι (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p),
  (∀ (S : Type) [Field S] [Algebra (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) S] (O : ValuationSubring S) (x : ι → S) δ a,
    Specialises w x → IsMvpolyPolyPropPred126 p (ArtinGaloisNs1256.primePrimeDef w) x δ → IsMatrixLinearNeZeroPred56 p O (x ∘ θ) (fun b => δ (X (θ b))) a →
      ∀ j, ∃ i, O.valuation (aeval x c * x (v j) ^ p) ≤ O.valuation (x (u i) ^ p * x (θ a) ^ (p * ρ + b))) →
  ∀ (S : Type) [Field S] [Algebra (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) S] (O : ValuationSubring S) (t : Fin (n + 2) → S) (y : S)
    (f : MvPolynomial (Fin (n + 2)) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)), IsMvpolyPolyPropPred82 π O t y f → ∀ i j a,
    aeval (IsCardAbsSumLePred2 π t y ∘ some) c * (IsCardAbsSumLePred2 π t y (some (v j)) * IsCardAbsSumLePred2 π t y (some (θ a))) ^ p *
      IsCardAbsSumLePred2 π t y (some (u i)) ^ b * IsCardAbsSumLePred2 π t y none ^ (p + b) ∈ O

def PolynomialRingsRepresentsNs {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} (π : PolynomialRingsNs82 s ρ w θ u v n)
    {k : Type} [Field k] (G : MvPolynomial (Option ι) k) (P : MvPolynomial (Option (Fin (n + 2))) k) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra k S] (t : Fin (n + 2) → S) (y : S) (D : Sˣ), aeval t π.Δ = D →
    π.F.eval₂ (aeval t).toRingHom y = 0 →
    aeval (fun o : Option _ => o.elim y t) P = π.F.derivative.eval₂ (aeval t).toRingHom y *
      aeval (fun o => D⁻¹.1 * (π.num o).eval₂ (aeval t).toRingHom y) G

def IsMvpolyPolyPrimeLtPred8 : Prop := CombinatoricsGraphNs854 →
  ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Field K] [CharZero K] (s ρ n : ℕ) (w : ι → K) (θ : α → ι)
  (u : β → ι) (v : γ → ι) (π : PolynomialRingsNs82 s ρ w θ u v n) (p : ℕ) [Fact p.Prime], 2 ^ s < p →
  ∀ G : MvPolynomial (Option ι) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p),
  (∀ (S : Type) [Field S] [Algebra (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) S] (O : ValuationSubring S) (t : Fin (n + 2) → S) (y : S)
    (f : MvPolynomial (Fin (n + 2)) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)), IsMvpolyPolyPropPred82 π O t y f → aeval (IsCardAbsSumLePred2 π t y) G ∈ O) →
    ∃ P, PolynomialRingsRepresentsNs π G P

def IsMvpolyPolyWeightedHomogExistsPred8 : Prop :=
  ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Field K] [CharZero K] (s ρ n : ℕ) (w : ι → K) (θ : α → ι)
  (u : β → ι) (v : γ → ι) (π : PolynomialRingsNs82 s ρ w θ u v n) (p : ℕ) [Fact p.Prime], 2 ^ s < p →
  ∀ (G : MvPolynomial (Option ι) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) (e : ℕ) P,
    G.IsWeightedHomogeneous (fun o => o.elim 1 fun _ => 0) e → PolynomialRingsRepresentsNs π G P →
    ∃ P', P'.IsWeightedHomogeneous (fun o => o.elim π.wt fun _ => 1) (e + (π.F.natDegree - 1) * π.wt) ∧
      PolynomialRingsRepresentsNs π G P'

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1512
