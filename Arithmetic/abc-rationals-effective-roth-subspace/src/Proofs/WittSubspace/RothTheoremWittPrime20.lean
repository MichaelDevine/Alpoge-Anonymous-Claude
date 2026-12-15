import Proofs.PolynomialRings.RothPolynomialRings1134Part2
import Proofs.CoreArithmetic.RothTheoremCoreArithmetic2692

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic2 Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

abbrev wittPrimeDef_20 (n : ℕ) : Fin 2 → ℕ := fun _ => n

def wittWittPrimeDef (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) :
    WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) :=
  WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n))) α * threeSiteGhzOrWittVar p (wittPrimeDef_20 n)
      (MatrixLinearNs370.AlgClosureLoc6 p) 0 +
    WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n))) β * threeSiteGhzOrWittVar p (wittPrimeDef_20 n)
        (MatrixLinearNs370.AlgClosureLoc6 p) 1

def wittIdealPrimeDef (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) : WittVector p
    (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) :=
  aeval (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p)) F

def idealWittPrimeDef {ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (dep : ι → ℕ) (n : ℕ)
    (f : WittVector p (CoreArithmeticNs16 K dep)) (t : ℝ) : Ideal (CoreArithmeticNs16 K dep) :=
  Ideal.span
      ((IsSubmoduleAbsLePred4 p (fun _ : Unit => n) K 1 t).map
      (ev K (fun _ : Unit => n) (fun _ => f)).toLinearMap : Set (CoreArithmeticNs16 K dep))

def primeDef_38 (p : ℕ) [Fact p.Prime] (n : ℕ) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p)
    (wittPrimeDef_20 n) →ₐ[MatrixLinearNs370.AlgClosureLoc6 p] CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin 3 => n) :=
  rename fun v => (⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩ : ConvexMeasureNs106 (fun _ : Fin 3 => n))

def mvpolyPolyMvpolyDef_270 (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    ArtinGaloisNs1088 p Unit (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin 3 => n) :=
  fun j => aeval (threeSiteGhzOrWittVar p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (mvpolyPolyMvpolyDef_88 F j)

def IsMvpolyPolyLogExistsPred8 : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → WittSubspaceNs82 d F → polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 ≠ 0 →
    ∃ D : ℤ, D ≠ 0 ∧ Arithmetic2.artinGaloisDef D ≤ (2 * d) ^ 3 * (1 + Real.log (PolynomialRingsNs2010 F)) ∧ ∀ (p : ℕ) [Fact p.Prime], ¬
        (p : ℤ) ∣ D →
      ¬ (p : ℤ) ∣ polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 ∧ Squarefree (MvPolynomial.map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) F)

def IsWittMvpolyPolyExistsPred30 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → F.IsHomogeneous d →
    ¬ (p : ℤ) ∣ polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 → Squarefree (MvPolynomial.map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) F) →
    ∃ α β : Fin d → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p),
        (∀ j < n, (wittIdealPrimeDef p n F).coeff j = (∏ i, wittWittPrimeDef p n (α i) (β i)).coeff j) ∧
      (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) ∧ ∀ i j, i ≠ j →
          (α i * β j - α j * β i).coeff 0 ≠ 0

def IsWittPrimeCoeffExistsPred (n d e ν : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (α β : Fin d → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)),
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
    ∃ Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n), Q ≠ 0 ∧ Q ∈ submoduleAbsDef_16 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 e ∧
      ∀ i, Q ∈ idealWittPrimeDef p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittWittPrimeDef p n (α i) (β i)) ν

def IsWittSubspaceLePred170 : Prop :=
  ∀ n d e ν : ℕ, 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * sumDef_52 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 →
        IsWittPrimeCoeffExistsPred n d e ν

def IsWittSubspaceLePred204 : Prop :=
  ∀ (n d e ν : ℕ) (lam : ℝ), 1 ≤ n → 0 < e → 0 ≤ lam →
    (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n) →
        IsWittPrimeCoeffExistsPred n d e ν

def IsWittPrimeCoeffNeZeroPred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t : ℕ) (α β : Fin d → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    (Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) (E : ℝ), 1 ≤ n → 1 ≤ d →
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
        (∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0) →
    Q ∈ submoduleAbsDef_16 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 E →
    (∀ i, Q ∈ idealWittPrimeDef p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittWittPrimeDef p n (α i) (β i)) t) →
    IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ ((d - 1) * (n + 2) * (t + 1)) * Q ∈
      idealWittPrimeDef p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (∏ i, wittWittPrimeDef p n (α i) (β i)) t

def IsWittPrimeLePred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
      (Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n))
    (ν c : ℝ) (I : CombinatoricsGraphNs4 (wittPrimeDef_20 n)), Q ∈ idealWittPrimeDef p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittWittPrimeDef p n α β) ν →
        deg_ne_lem p 1 I ≤ c →
    D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q ∈ idealWittPrimeDef p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittWittPrimeDef p n α β) (ν - c)

def IsMvpolyPolyPrimeExistsPred2 : Prop :=
  ∀ (n N₁ : ℕ) (p : ℕ) [Fact p.Prime], 1 ≤ n → coreArithmeticDef_2692 (2 * (n - 1)) N₁ < p →
    ∀ (K : Type) [Field K] [CharP K p] (Q : CoreArithmeticNs16 K (wittPrimeDef_20 n)) (γ : ℝ), Q ≠ 0 →
        Q ∈ submoduleAbsDef_16 p (wittPrimeDef_20 n) K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
        δ ≤ coreArithmeticDef_2692 (2 * (n - 1)) N₁ ∧ IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) K h ∈ IsIdealSuppAbsExistsPred p (4 * n - 1) Q

def MvpolyPolyTotDegStruct28 : Prop :=
  ∀ (K : Type) [Field K] (h : MvPolynomial (Fin 2) K) (δ H : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ H →
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 1 ^ (3 * H)) ∧
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 0 ^ (3 * H))

def IsMvpolyPolyPrimeLePred34 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k t : ℕ) (F : MvPolynomial (Fin 2) ℤ)
      (A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n))
    (E κ lam s : ℝ) (τ : Fin 3 → ℝ), 1 ≤ n → F.IsHomogeneous d → A ∈ submoduleAbsDef_16 p (wittPrimeDef_20 n)
        (MatrixLinearNs370.AlgClosureLoc6 p) 1 E →
    E ≤ k → A ∈ idealWittPrimeDef p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittIdealPrimeDef p n F) t → 0 ≤ κ → 0 ≤ lam → 0 ≤ s →
    0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam → 0 ≤ τ 1 → τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤
        (d * (1 + s) - κ) * lam →
    ∃ P ∈ IsSubmoduleAbsLePred p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k ⊓
        IsSubmoduleAbsLePred p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) τ (lam * ((1 + s) * E - κ * ((t : ℝ) - 1))),
      primeDef_38 p n A - P ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyMvpolyDef_270 p n F) * IsSubmoduleAbsLePred p
          (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 E

def IsMvpolyPolyPrimeNeZeroPred8 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n H : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), 1 ≤ n → ¬
      (p : ℤ) ∣ x * y →
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin 3 => n) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (matrixMatrixDef_34 F x y))
      (IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 0 * X 1) ^ (2 * H)) ≠ 0

def IsWittSubspaceLePred58 : Prop :=
  ∀ (n : ℕ) (c s : ℝ), 1 ≤ n → 0 ≤ c → c ≤ 1 → 0 ≤ s → s ≤ 1 / 2 → sumDef_52 n (c * s) ≤ c
      * sumDef_52 n s

def IsWittSubspaceLePred18 (n d k K h e t₀ ν : ℕ) : Prop :=
  1 ≤ n ∧ t₀ + 4 * n ≤ ν + 1 ∧ (d - 1) * (n + 2) * (t₀ + 1) ≤ K ∧
    coreArithmeticDef_2692 (2 * (n - 1)) e + K + 4 * n ≤ h ∧
    5 * h + e ≤ k ∧ (2 * d) ^ 3 ≤ k

def IsWittSubspaceExistsPred100 : Prop :=
  IsWittSubspaceLePred58 → ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, IsPolynomialRingsLePred96 n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ ν : ℕ, IsPolynomialRingsLePred16 n d (coreArithmeticDef_118 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
        IsWittSubspaceLePred18 n d (coreArithmeticDef_118 n d t) K h e t₀ ν ∧
      0 < e ∧ 2 * (ν + 2) ≤ e + 4 ∧
      (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * sumDef_52 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1

def IsWittSubspaceExistsPred306 : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, IsPolynomialRingsLePred90 n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ (K h e t₀ ν : ℕ) (lam : ℝ), IsPolynomialRingsLePred16 n d (coreArithmeticDef_118 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      IsWittSubspaceLePred18 n d (coreArithmeticDef_118 n d t) K h e t₀ ν ∧ 0 < e ∧ 0 ≤ lam ∧
      (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n)

def IsWittSubspaceLePred50 : Prop :=
  IsMvpolyPolyLogExistsPred8 → IsWittMvpolyPolyExistsPred30 → IsWittPrimeCoeffNeZeroPred2 → IsWittPrimeLePred2 →
      IsMvpolyPolyPrimeExistsPred2 → MvpolyPolyTotDegStruct28 → IsMvpolyPolyPrimeLePred34 → IsMvpolyPolyPrimeNeZeroPred8 →
    ∀ (n d k K h e t₀ ν : ℕ) (κ : ℝ), 3 ≤ d → 0 ≤ κ → IsWittSubspaceLePred18 n d k K h e t₀ ν →
        IsWittPrimeCoeffExistsPred n d e ν →
      IsMvpolyPolyLogExistsPred12 n d k K h e t₀ κ

theorem witt_subspace_prop_lem_402 (hC : IsWittSubspaceLePred58) (hP : IsWittSubspaceExistsPred100) (h5 :
    IsWittSubspaceLePred170)
    (hA : IsWittSubspaceLePred50) (h1 : IsMvpolyPolyLogExistsPred8)
    (h2 : IsWittMvpolyPolyExistsPred30) (h4 : IsWittPrimeCoeffNeZeroPred2) (core_arithmetic_eq_lem_23628 : IsWittPrimeLePred2)
        (h7 : IsMvpolyPolyPrimeExistsPred2) (h_dvd_hyp_98 : MvpolyPolyTotDegStruct28) (h_eq_hyp_32 : IsMvpolyPolyPrimeLePred34)
    (h_step_hyp_48100 : IsMvpolyPolyPrimeNeZeroPred8) : IsCoreArithmeticExistsPred436 coreArithmeticDef_118 IsPolynomialRingsLePred96 := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, hG, hA', he, hν, hc⟩ := hP hC n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 h_step_hyp_48100 n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν hA'.1 he hν hc)⟩

theorem witt_subspace_prop_lem_738 (hP : IsWittSubspaceExistsPred306) (h5 :
    IsWittSubspaceLePred204)
    (hA : IsWittSubspaceLePred50) (h1 : IsMvpolyPolyLogExistsPred8) (h2 : IsWittMvpolyPolyExistsPred30)
    (h4 : IsWittPrimeCoeffNeZeroPred2) (core_arithmetic_eq_lem_23628 : IsWittPrimeLePred2) (h7 : IsMvpolyPolyPrimeExistsPred2)
        (h_dvd_hyp_98 : MvpolyPolyTotDegStruct28) (h_eq_hyp_32 : IsMvpolyPolyPrimeLePred34) (h_step_hyp_48100 : IsMvpolyPolyPrimeNeZeroPred8) :
    IsCoreArithmeticExistsPred436 coreArithmeticDef_118 IsPolynomialRingsLePred90 := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, lam, hG, hA', he, hl, hc⟩ := hP n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 h_step_hyp_48100 n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν lam hA'.1 he hl hc)⟩

end ExplicitBounds.RothTheorem
