module
public import Proofs.PolynomialRings.Torsion2SumEqZero
public import Proofs.PolynomialRings.WittSubspaceNs58LogLePred30
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.WittSubspaceNs1002
open Filter MvPolynomial Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs

variable {n R : ℕ}

def Tangent2 (F : Fin R → MvPolynomial (Fin n) ℤ) (x : Fin n → ℤ) (V : Fin n → ℚ) : Prop :=
  ∀ k, ∑ j, (eval x (pderiv j (F k)) : ℚ) * V j = 0

structure MvpolyPolyStruct330 (F : Fin R → MvPolynomial (Fin n) ℤ) (par : Finset (Fin n)) (c : ℤ) (x V : Fin n → ℤ) :
    Prop where
  param : ∀ j ∈ par, V j = 0
  zero : ∀ j, x j = 0 → V j = 0
  tangent : Tangent2 F x fun j => (V j : ℚ)
  divides : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ c → ∀ j, V j = 0 ∨ padicValInt q (x j) ≤ padicValInt q (V j)

structure CoreArithmeticNs48 (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n) (C J : ℝ)
    (r : Fin n → ℝ) (T : Set (Fin n → ℤ)) : Prop where
  zeros : ∀ x ∈ T, ∀ k, eval x (F k) = 0
  size : ∀ x ∈ T, ∀ j, |(x j : ℝ)| ≤ Real.exp (C * J)
  param : ∀ x ∈ T, ∀ y ∈ T, ∀ j ∈ par, x j = y j
  close : ∀ x ∈ T, ∀ y ∈ T, ∀ j ∈ zc, |((x j - y j : ℤ) : ℝ)| ≤ r j
  modulus : ∀ x ∈ T, x i₀ ≠ 0

def IsMvpolyPolyPropPred204 (d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
    (b : Fin n → ℝ) (x : Fin n → ℤ) : Prop :=
  ∃ V : Fin d → Fin n → ℤ, (∀ a, MvpolyPolyStruct330 F par (x i₀) x (V a)) ∧ (∀ a, ∀ j ∈ zc, |(V a j : ℝ)| ≤ b j) ∧
    LinearIndependent ℚ fun a (j : zc) => (V a j : ℚ)

def IsMvpolyPolyExpNeZeroPred {d : ℕ} (IsDerivExistsPred14 : Fin d → Fin n) (D : ℕ) (δ J : ℝ) (T : Finset (Fin n → ℤ)) : Prop :=
  ∀ G : MvPolynomial (Fin d) ℚ, G ≠ 0 → G.totalDegree ≤ D →
    ((T.filter fun x => eval (fun a => (x (IsDerivExistsPred14 a) : ℚ)) G = 0).card : ℝ) ≤ Real.exp (δ * J / 3)

def IsMvpolyPolyExpExistsPred18 : Prop := ∀ (n R d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
  (IsDerivExistsPred14 : Fin d → Fin n) (C δ γ : ℝ), 0 < δ → 0 < γ → i₀ ∈ par → (∀ a, IsDerivExistsPred14 a ∈ zc) →
    ∃ D : ℕ, ∃ J₀ : ℝ, ∀ J ≥ J₀, ∀ (r : Fin n → ℝ) (T : Finset (Fin n → ℤ)), CoreArithmeticNs48 F par zc i₀ C J r T →
      Real.exp (δ * J) ≤ T.card → IsMvpolyPolyExpNeZeroPred IsDerivExistsPred14 D δ J T →
        ∃ x ∈ T, IsMvpolyPolyPropPred204 d F par zc i₀ (fun j => Real.exp (γ * J) * r j) x

def IsMvpolyPolyExpEqZeroPred {σ : Type} (ρ : ℕ → ℝ) (e : ℕ) (J : ℝ) (t : σ → ℚ) : Prop := ∀ P : MvPolynomial σ ℤ, P.totalDegree ≤ e →
  (∀ a, |(P.coeff a : ℝ)| ≤ Real.exp (ρ P.totalDegree * J)) → aeval t P = 0 → P = 0

def Choice : Prop := ∀ (n d k : ℕ) (IsDerivExistsPred14 : Fin d → Fin n), ∀ δ > (0 : ℝ), ∃ ρ : ℕ → ℝ, (∀ e, 0 < ρ e) ∧ ∀ e : ℕ,
  ∃ J₀ : ℝ, ∀ J ≥ J₀, ∀ T : Finset (Fin n → ℤ), Real.exp (δ * J) ≤ T.card → IsMvpolyPolyExpNeZeroPred IsDerivExistsPred14 e δ J T →
    ∃ x : Fin k → Fin n → ℤ, (∀ l, x l ∈ T) ∧ IsMvpolyPolyExpEqZeroPred ρ e J fun p : Fin k × Fin d => (x p.1 (IsDerivExistsPred14 p.2) : ℚ)

def IsMvpolyPolyPropPred6 {d : ℕ} (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
    (IsDerivExistsPred14 : Fin d → Fin n) (C γ : ℝ) (ρ : ℕ → ℝ) (e : ℕ) (J : ℝ) (r : Fin n → ℝ) {k : ℕ}
    (y : Fin (k + 1) → Fin n → ℤ) : Prop :=
  CoreArithmeticNs48 F par zc i₀ C J r (Set.range y) ∧
    (∀ l : Fin k, ¬ IsMvpolyPolyPropPred204 d F par zc i₀ (fun j => Real.exp (γ * J) * r j) (y l.succ)) ∧
    IsMvpolyPolyExpEqZeroPred ρ e J fun p : Fin k × Fin d => (y p.1.succ (IsDerivExistsPred14 p.2) : ℚ)

def ArtinGaloisNs24 : Prop := ∀ (n R d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
  (IsDerivExistsPred14 : Fin d → Fin n) (C γ : ℝ), 0 < γ → i₀ ∈ par → (∀ a, IsDerivExistsPred14 a ∈ zc) → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ρ : ℕ → ℝ,
    (∀ e, 0 < ρ e) → ∃ e : ℕ, ∀ J ≥ (e : ℝ), ∀ (r : Fin n → ℝ) (y : Fin (k + 1) → Fin n → ℤ),
      ¬ IsMvpolyPolyPropPred6 F par zc i₀ IsDerivExistsPred14 C γ ρ e J r y

structure MvpolyPolyStruct2 {d : ℕ} (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
    (IsDerivExistsPred14 : Fin d → Fin n) (C γ : ℝ) (k : ℕ) (ρ : ℕ → ℝ) : Type 1 where
  𝒮 : MatrixLinearNs708
  x : Fin (k + 1) → Fin n → 𝒮.𝔸.L
  y : ℕ → Fin (k + 1) → Fin n → ℤ
  r : ℕ → Fin n → ℝ
  val : ∀ l j, ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (x l j) = y i l j
  schemes_curves_prop_lem_1272 : ∀ e : ℕ, ∀ᶠ i in 𝒮.U, IsMvpolyPolyPropPred6 F par zc i₀ IsDerivExistsPred14 C γ ρ e (𝒮.J i) (r i) (y i)

def IsMvpolyPolyExistsPred8 : Prop := ∀ (n R d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
  (IsDerivExistsPred14 : Fin d → Fin n) (C γ : ℝ), 0 < γ → i₀ ∈ par → (∀ a, IsDerivExistsPred14 a ∈ zc) → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ρ : ℕ → ℝ,
    (∀ e, 0 < ρ e) → IsEmpty (MvpolyPolyStruct2 F par zc i₀ IsDerivExistsPred14 C γ k ρ)

def IsMvpolyPolyCoeffEqZeroPred4 : Prop := ∀ {n R d : ℕ} (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n))
  (i₀ : Fin n) (IsDerivExistsPred14 : Fin d → Fin n) (C γ : ℝ) (k : ℕ) (ρ : ℕ → ℝ) (Z : MvpolyPolyStruct2 F par zc i₀ IsDerivExistsPred14 C γ k ρ),
    (∀ e, 0 < ρ e) → ∀ P : MvPolynomial (Fin k × Fin d) Z.𝒮.𝔸.L, (∀ a, Z.𝒮.𝔸.ArtinGaloisNs60 (P.coeff a)) →
      eval (fun p => Z.x p.1.succ (IsDerivExistsPred14 p.2)) P = 0 → P = 0

def MatrixLinearNs1788 {k s : ℕ} (Λ : ℝ) (y : Fin (k + 1) → Fin n → ℤ) (D : Fin s → Fin (k + 1) → Fin n → ℚ) : Prop :=
  (∀ a l j, |(D a l j : ℝ)| ≤ Real.exp Λ * |(y l j : ℝ)| ∧
    |((D a l j - D a 0 j : ℚ) : ℝ)| ≤ Real.exp Λ * |((y l j - y 0 j : ℤ) : ℝ)|) ∧
  ∀ q : Nat.Primes, ∃ ρ : Fin s → ℚ, (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ a l j,
    (y l j ≠ 0 → padicNorm q (D a l j / y l j - padicValRat q (y l j) * ρ a) ≤ 1) ∧
    (y l j ≠ y 0 j → padicNorm q ((D a l j - D a 0 j) / (y l j - y 0 j : ℤ) -
      padicValRat q ((y l j - y 0 j : ℤ) : ℚ) * ρ a) ≤ 1)

def IsMvpolyPolyEqPred : Prop := ∀ (n R d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
  (IsDerivExistsPred14 : Fin d → Fin n) (C γ : ℝ), 0 < γ → i₀ ∈ par → (∀ a, IsDerivExistsPred14 a ∈ zc) → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ η > (0 : ℝ),
    ∃ J₀ : ℝ, ∀ J ≥ J₀, ∀ (r : Fin n → ℝ) (s : ℕ) (y : Fin (k + 1) → Fin n → ℤ)
      (D : Fin s → Fin (k + 1) → Fin n → ℚ), CoreArithmeticNs48 F par zc i₀ C J r (Set.range y) → MatrixLinearNs1788 (η * J) y D →
      (∀ a l, Tangent2 F (y l) (D a l)) →
      LinearIndependent ℚ (fun (p : Fin k × Fin d) (a : Fin s) => D a p.1.succ (IsDerivExistsPred14 p.2)) →
        ∃ l : Fin k, IsMvpolyPolyPropPred204 d F par zc i₀ (fun j => Real.exp (γ * J) * r j) (y l.succ)

def IsFinrankSubmoduleAbsExistsPred4 : Prop := ∀ (N H M : ℕ) (cl : (Fin N → Fin (H + 1)) → Fin M), 0 < M →
  ∃ c : Fin M, (H + 1) ^ N ≤ M * (H + 1) ^ Module.finrank ℚ (Submodule.span ℚ
    {v : Fin N → ℚ | ∃ x y, cl x = c ∧ cl y = c ∧ v = fun b => ((x b : ℕ) : ℚ) - ((y b : ℕ) : ℚ)})

def IsFinrankSubmoduleExistsPred6 : Prop := ∀ (k d : ℕ) (W : Submodule ℚ (Fin k → Fin d → ℚ)), (d - 1) * k < Module.finrank ℚ W →
  ∃ l : Fin k, W.map (LinearMap.proj l) = ⊤

def IsPadicNormPadicValPrimeExistsPred : Prop := ∀ (f : ℤ) (v : ℚ), f ≠ 0 → (∀ q : Nat.Primes, ∃ ρ : ℚ, padicNorm q ρ ≤ (q : ℕ) ∧
  padicNorm q (v / f - padicValRat q (f : ℚ) * ρ) ≤ 1) → v.den = 1 ∧ ∀ q : Nat.Primes, ∀ ρ : ℚ, padicNorm q ρ ≤ 1 →
    padicNorm q (v / f - padicValRat q (f : ℚ) * ρ) ≤ 1 → v = 0 ∨ padicValInt q f ≤ padicValInt q v.num

def IsWittSubspaceEqPred940 : Prop := IsFinrankSubmoduleAbsExistsPred4 → IsFinrankSubmoduleExistsPred6 → IsPadicNormPadicValPrimeExistsPred → IsMvpolyPolyEqPred
def IsWittSubspaceEqPred1550 : Prop := WittSubspaceNs58.SchemesCurvesNs258 → IsMvpolyPolyCoeffEqZeroPred4
def IsWittSubspaceEqPred1448 : Prop := WittSubspaceNs58.SchemesCurvesNs258 → IsAbsExistsPred228 → ArtinGaloisValuesNs6 → V.Torsion2.MvpolyPolyLinIndepStruct6 → IsMvpolyPolyCoeffEqZeroPred4 →
  IsMvpolyPolyEqPred → IsMvpolyPolyExistsPred8
def IsCoreArithmeticEqPred2476 : Prop := IsTendstoEqPred8 → IsMvpolyPolyExistsPred8 → ArtinGaloisNs24
def IsWittSubspaceEqPred1048 : Prop := Choice → ArtinGaloisNs24 → IsMvpolyPolyExpExistsPred18

theorem witt_subspace_prop_lem_910 (values : WittSubspaceNs58.SchemesCurvesNs258) (schemeDef_56 : IsTendstoEqPred8) (deriv_sum_eq_of_analytic_lem : IsAbsExistsPred228)
    (pole : ArtinGaloisValuesNs6) (rank : V.Torsion2.MvpolyPolyLinIndepStruct6) (choice : Choice) (box : IsFinrankSubmoduleAbsExistsPred4)
    (component : IsFinrankSubmoduleExistsPred6) (integral : IsPadicNormPadicValPrimeExistsPred) (h_step_hyp_34120 : IsWittSubspaceEqPred940) (witt_subspace_prop_of_exp_tot_deg_lem : IsWittSubspaceEqPred1550)
    (sequence : IsWittSubspaceEqPred1448) (relation : IsCoreArithmeticEqPred2476) (frames : IsWittSubspaceEqPred1048) : IsMvpolyPolyExpExistsPred18 :=
  frames choice (relation schemeDef_56 (sequence values deriv_sum_eq_of_analytic_lem pole rank (witt_subspace_prop_of_exp_tot_deg_lem values) (h_step_hyp_34120 box component integral)))

end Arithmetic2.TorusFourierNs28.WittSubspaceNs1002
