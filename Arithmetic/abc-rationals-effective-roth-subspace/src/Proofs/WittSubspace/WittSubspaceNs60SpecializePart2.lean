import Proofs.WittSubspace.WittSubspaceNs940WittMvpolyPoly
import Proofs.WittSubspace.ExplicitBoundsMvpolyPoly56

noncomputable section

namespace ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module _root_.AbcStatement
open ExplicitBounds.WittSubspaceNs940 (WittMvpolyPolyStruct12 SubmoduleCoeffStruct4 matrixLinearDef_40 coeffDef_18 coeffDef_4
    wittSubspaceDef_40)

def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) :
    MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f

def WittSubspaceNs468 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (WittMvpolyPolyStruct12 K n (α ⊕ β)), 𝒳 ≤ IsSubmoduleAbsLePred p _ K 1 k ∧ 𝒳 ≤ IsSubmoduleAbsLePred p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 k,
      coeffDef_18 p K n den ^ E * (Q - coeffDef_4 p K n u ^ a * B) ∈
        Arithmetic2.submoduleAbsDef_20 p K n k (wittSubspaceDef_40 p K n den num) * IsSubmoduleAbsLePred p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      coeffDef_18 p K n den ^ E * IsPolynomialRingsExistsPred102 p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ Arithmetic2.submoduleAbsDef_20 p K n k (wittSubspaceDef_40 p K n den num)) * IsSubmoduleAbsLePred p _ K 1 k

def IsAbelianHeightsExistsPred40 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → WittMvpolyPolyStruct12 K n (α ⊕ β)) (A : Fin m → WittMvpolyPolyStruct12 K n α)
      (h : MvPolynomial σ K),
    (∀ i, P i ∈ IsSubmoduleAbsLePred p _ K τ γ ∧ P i ∈ IsSubmoduleAbsLePred p _ K 1 k ∧ R i ∈ IsSubmoduleAbsLePred p _ K 1 k ∧ A i ∈ IsSubmoduleAbsLePred p _ K 1 k ∧
      SubmoduleCoeffStruct4 p K n den num (P i - coeffDef_4 p K n u * R i)) ∧
    h ≠ 0 ∧ h.IsHomogeneous κ ∧
    SubmoduleCoeffStruct4 p K n den num
      (coeffDef_18 p K n den * IsPolynomialRingsExistsPred102 p _ K (rename (fun s => Sum.inl (e s)) h) -
        ∑ i, matrixLinearDef_40 p K n .inl (A i) * P i)

structure PolynomialRingsNs2298 {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F)
    (τ : α ⊕ β → ℝ) (M : ℤ) : Prop where
  discr : Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ ρ * J
  small : ∀ g, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (c g) ≤ ρ * J
  size : ∀ l, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ τ l ≤ k
  artin_galois_ne_zero_of_matrix_det_lem : mvpolyPolyDef_56 c (z ∘ .inl) den ≠ 0
  rel : ∀ l, mvpolyPolyDef_56 c (z ∘ .inl) den * z (.inr l) = mvpolyPolyDef_56 c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ Arithmetic2.artinGaloisDef M ≤ k * J

def IsMvpolyPolyCoeffExistsPred24 {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧
    (∀ a, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (H.coeff a) ≤ r) ∧ eval y H = 0

abbrev MvpolyPolyAbsStruct12 (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool

def mvpolyPolyAbsDef_8 {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) :
    β ⊕ Bool ⊕ μ × μ → MvPolynomial (MvpolyPolyAbsStruct12 α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))

abbrev WittSubspaceNs120 (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2

abbrev WittSubspaceStruct232 (ζ φ : Type) : Type := Option (φ × Bool × ζ)

def WittSubspaceNs120.mvpolyPolyDerivDef_4 {ι φ : Type} (f : φ) (s : Bool) : WittSubspaceNs120 ι φ :=
  .inr (.inl (f, if s then 1 else 0))

def WittSubspaceNs120.wittSubspaceDef_16 {σ ν φ : Type} (o : Option σ) : WittSubspaceNs120 (σ ⊕ ν) φ := .inl (o.map .inl)

open Classical in
def wittSubspaceDef_682 {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : WittSubspaceNs120 ι φ → R) (D : R)
    (β : φ → R) (j : Fin 4) (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (WittSubspaceNs120.mvpolyPolyDerivDef_4 f s) ^ A * D *
    ∏ f' ∈ Finset.univ.erase f, β f'

def CoreArithmeticNs3336 {γ ι ζ φ : Type} [Fintype φ] (𝒜 : WittSubspaceNs526 γ ι ζ φ) (A e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ WittSubspaceNs120 ι φ) ℤ)
    (num : WittSubspaceStruct232 ζ φ → MvPolynomial (Option γ ⊕ WittSubspaceNs120 ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : WittSubspaceNs120 ι φ → R),
    (IsUnit (mvpolyPolyDef_56 c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → mvpolyPolyDef_1012 c t Θ 𝒜.W = 0 →
      let D := mvpolyPolyDef_56 c t 𝒜.D
      let β := fun f => mvpolyPolyDef_1012 c t Θ (𝒜.β f)
      (IsUnit (mvpolyPolyDef_56 c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧
        (∀ f, IsUnit (β f)) ∧ (∀ f s, IsUnit (x (WittSubspaceNs120.mvpolyPolyDerivDef_4 f s))) ∧
        (∀ j, IsUnit (x (.inr (.inr j)))) ∧ IsUnit (wittSubspaceDef_682 A x D β 2 true)) ∧
      mvpolyPolyDef_56 c' x den * x (.inl none) ^ e * ∏ f, β f =
        mvpolyPolyDef_56 c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) *
          wittSubspaceDef_682 A x D β 2 true ∧
      (IsUnit (mvpolyPolyDef_56 c' x den) → ∀ w : WittSubspaceStruct232 ζ φ → R,
        (∀ l, mvpolyPolyDef_56 c' x den * w l = mvpolyPolyDef_56 c' x (num l)) ↔
          (∀ f s i, D * w (some (f, s, i)) =
              x (WittSubspaceNs120.mvpolyPolyDerivDef_4 f s) * mvpolyPolyDef_1012 c t Θ (𝒜.z f i)) ∧
          x (.inr (.inr 1)) * wittSubspaceDef_682 A x D β 2 true =
            x (.inr (.inr 0)) *
              (wittSubspaceDef_682 A x D β 3 false + w none * wittSubspaceDef_682 A x D β 2 true))

def InfPlaceIdealNormIdealStruct20 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * t w →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F,
      |Real.log (w (u : F)) - t w| ≤ 2 * finrank ℚ F * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F

def FinrankLogSumStruct2 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)

end ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60
