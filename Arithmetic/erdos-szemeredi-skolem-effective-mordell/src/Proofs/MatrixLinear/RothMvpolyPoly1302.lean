module
public import Proofs.PolynomialRings.RothPolynomialRings418
public import Proofs.WittSubspace.RothWittPrime20

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def mvpolyPolyDef_1302 (p : ℕ) [Fact p.Prime] (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    ArtinGaloisNs1088 p (PolynomialRingsStruct322 R) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct234 R => n) :=
  fun j => aeval (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (mvpolyPolyAbsDef_42 F R j)

def primeDef_244 (p : ℕ) [Fact p.Prime] (n R : ℕ) :
    CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) →ₐ[MatrixLinearNs370.AlgClosureLoc6 p] CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct234 R => n) :=
  rename fun v => (⟨(mvpolyPolyDef_292 R v.1.1, v.1.2), v.2⟩ : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct234 R => n))

def matrixLinearDef_618 (R : ℕ) : PolynomialRingsStruct234 R → ℝ := fun l => if l = Sum.inl 2 then 1 else 0

def IsMvpolyPolyPrimeDvdPred : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (l k : ℕ), F.IsHomogeneous d → IsCoprime x y → l.Prime →
    (l : ℤ) ^ k ∣ y → (l : ℤ) ^ k ∣ polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y → (l : ℤ) ^ k ∣ polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0

def IsPrimeCoprimeNeZeroPred2 : Prop :=
  ∀ a₀ y m : ℤ, a₀ ≠ 0 → y ≠ 0 → m ≠ 0 →
    (∀ l k : ℕ, l.Prime → (l : ℤ) ^ k ∣ y → (l : ℤ) ^ k ∣ m → (l : ℤ) ^ k ∣ a₀) →
    wittSubspaceDef_428 a₀ y m * IsProdLePred4 a₀ y m = y.natAbs ∧ IsProdLePred4 a₀ y m ∣ a₀.natAbs ∧ prodDef_60 a₀ y m ∣ m.natAbs ∧
      m.natAbs / prodDef_60 a₀ y m ∣ a₀.natAbs ∧ Nat.Coprime (prodDef_60 a₀ y m) (wittSubspaceDef_428 a₀ y m)

def IsMatrixLinearLePred6 : Prop :=
  ∀ n r v : ℕ, 1 ≤ n → 2 ≤ r → n ≤ r → 1 ≤ v →
    core_arithmetic_eq_lem_4614 r v ≤ r ^ 2 ∧ abelian_heights_eq_lem_2828 r v * core_arithmetic_eq_lem_4614 r v ≤ v ∧
      (v : ℝ) - ((abelian_heights_eq_lem_2828 r v * (core_arithmetic_eq_lem_4614 r v - (n - 1)) : ℕ) : ℝ) ≤ ((min v (n - 1) : ℕ) : ℝ) + n * v / r

def IsCoprimeNeZeroPred : Prop :=
  IsMatrixLinearLePred6 → ∀ (r : ℕ) (a₀ y m : ℤ), 2 ≤ r → m ≠ 0 →
    (∀ e, mvpolyPolyProdDef_24 r e a₀ y m ^ e ∣ m.natAbs) ∧ (∀ e e', e ≠ e' → Nat.Coprime (mvpolyPolyProdDef_24 r e a₀ y m) (mvpolyPolyProdDef_24 r e' a₀ y m)) ∧
      ∀ e, Nat.Coprime (mvpolyPolyProdDef_24 r e a₀ y m) (wittSubspaceDef_428 a₀ y m)

def IsLogAbsSumNeZeroPred : Prop :=
  IsMatrixLinearLePred6 → ∀ (n r : ℕ) (a₀ y m : ℤ), 2 ≤ r → n ≤ r → 1 ≤ n → m ≠ 0 →
    Real.log (prodDef_60 a₀ y m) - IsPrimeSpectrumIdealNormIdealLtPred4 (n - 1) m - n / r * Real.log |(m : ℝ)| ≤
      ∑ e ∈ Finset.range (r ^ 2 + 1), ((e - (n - 1) : ℕ) : ℝ) * Real.log (mvpolyPolyProdDef_24 r e a₀ y m)

def IsMatrixLinearLePred156 : Prop :=
  ∀ (d K e t₀ k : ℕ) (κ β η s L M IsSubmoduleAbsExistsPred58 G : ℝ), 0 < K + e → s = 1 / ((K : ℝ) + e) → 0 ≤ η → η ≤ β / 2 →
    η ≤ s / 2 → 0 ≤ L → 0 ≤ M → M ≤ (1 + s) * d → 3 ≤ t₀ → 0 < k → (1 - η) * L ≤ IsSubmoduleAbsExistsPred58 →
    (M - η - (d - κ) + β / 2) * L ≤ G → (e : ℝ) + 3 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 2) →
    (1 + s) * (K + e) * L - ((t₀ : ℝ) - 1) * ((1 + s) * d - M) * L + 4 * ((d : ℝ) + 2) * L / k ≤
      K * IsSubmoduleAbsExistsPred58 + ((t₀ : ℝ) - 2) * G

def IsIdealPrimeCoeffLePred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (i i' : ι) (e j : ℕ)
    (hj : j < dep i), j ≤ e →
    ((threeSiteGhzOrWittVar p dep (MatrixLinearNs370.AlgClosureLoc6 p) i) ^ e * threeSiteGhzOrWittVar p dep (MatrixLinearNs370.AlgClosureLoc6 p) i').coeff j ∈
      Ideal.span {(X (⟨(i, 0), lt_of_le_of_lt (Nat.zero_le j) hj⟩ : ConvexMeasureNs106 dep) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep) ^
        ((e - j) * p ^ j)}

def IsMvpolyPolyPrimeLePred28 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k t R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n))
    (E lam s M : ℝ) (τ : PolynomialRingsStruct234 R → ℝ), 1 ≤ n → 1 ≤ d → F.IsHomogeneous d →
    A ∈ submoduleAbsDef_16 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 E →
    E ≤ k → A ∈ idealWittPrimeDef p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittIdealPrimeDef p n F) t → 0 ≤ lam → 0 ≤ s → 0 ≤ M →
    M ≤ d * (1 + s) → (∀ l, 0 ≤ τ l) → τ (Sum.inl 0) ≤ (1 + s) * lam → τ (Sum.inl 1) ≤ (1 + s) * lam →
    τ (Sum.inl 2) ≤ M * lam →
    ∃ P ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k ⊓
        IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) τ
          (lam * ((1 + s) * E - ((t : ℝ) - 1) * ((1 + s) * d - M))) ⊓
        IsSubmoduleAbsLePred4 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_618 R) ((t : ℝ) - 1),
      primeDef_244 p n R A - P ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyDef_1302 p n R F) *
        IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k

def IsMvpolyPolySubmoduleLePred4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k R K : ℕ) (F : MvPolynomial (Fin 2) ℤ)
    (B : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct234 R => n), 1 ≤ n → K ≤ k →
    B ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((k - K : ℕ) : ℝ) →
    IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 1) : MvPolynomial (PolynomialRingsStruct234 R) ℤ)) ^ K * B ∈
      (Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p)
          {IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 3) : MvPolynomial (PolynomialRingsStruct234 R) ℤ)) ^ K} ⊔
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyDef_1302 p n R F)) * IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k

def IsMvpolyPolySubmoduleLePred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (g : ℕ) (e : Fin R)
    (E : ℝ) (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct234 R => n), 1 ≤ n → ((e : ℕ) + 1 : ℝ) * E ≤ k →
    P ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 E ⊓
      IsSubmoduleAbsLePred4 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_618 R) ((g : ℝ) + 1) →
    P ∈ (Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p)
          {IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inr (e, 0)) : MvPolynomial (PolynomialRingsStruct234 R) ℤ)) ^
            (((e : ℕ) - (n - 1)) * g)} ⊔
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyDef_1302 p n R F)) * IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k

def IsMvpolyPolyPrimeNeZeroPred10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n r H : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), 1 ≤ n → ¬ (p : ℤ) ∣ x * y →
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct234 (r ^ 2 + 1) => n) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyPrimeDef_20 r F x y))
      (IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 (r ^ 2 + 1) => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H)) ≠ 0

def IsMatrixLinearLePred116 : Prop :=
  IsMvpolyPolyLogExistsPred20 → IsWittMvpolyPolyExistsPred48 → IsWittPrimeCoeffNeZeroPred10 → IsWittPrimeLePred6 → IsMvpolyPolyPrimeExistsPred44 → MvpolyPolyTotDegStruct44 → IsIdealPrimeCoeffLePred → IsMvpolyPolyPrimeLePred28 → IsMvpolyPolySubmoduleLePred4 →
    IsMvpolyPolySubmoduleLePred2 → IsMvpolyPolyPrimeNeZeroPred10 → ∀ (n d k r K h e t₀ ν : ℕ), 3 ≤ d → 3 ≤ t₀ → 1 ≤ r → IsWittSubspaceLePred210 n d k K h e t₀ ν →
      (r ^ 2 + 1) * (K + e) ≤ k → IsWittPrimeCoeffExistsPred8 n d e ν → IsMvpolyPolyLogExistsPred6 n d k r K h e t₀

def IsSqrtLePred12 : Prop := ∀ (d : ℕ) (κ : ℝ), 1 ≤ d → IsPolynomialRingsLePred96 2 d κ → Real.sqrt (2 * d) ≤ κ

def IsMatrixLinearExistsPred150 : Prop :=
  IsWittSubspaceLePred146 → ∀ n d t : ℕ, 3 ≤ n → 3 ≤ d → ∀ κ : ℝ, IsPolynomialRingsLePred96 n d κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ K h e t₀ ν : ℕ,
      IsPolynomialRingsLePred118 n d (polynomialRingsDef_190 n d t) (polynomialRingsDef_418 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      IsWittSubspaceLePred210 n d (polynomialRingsDef_190 n d t) K h e t₀ ν ∧ 0 < e ∧ 2 * (ν + 2) ≤ e + 4 ∧
      (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * sumDef_52 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1

def IsSqrtExistsPred8 : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ κ : ℝ, Real.sqrt (2 * d) ≤ κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ K h e t₀ : ℕ,
      IsPolynomialRingsLePred118 2 d (polynomialRingsDef_190 2 d t) (polynomialRingsDef_418 2 d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      IsMvpolyPolyLogExistsPred6 2 d (polynomialRingsDef_190 2 d t) (polynomialRingsDef_418 2 d t) K h e t₀

def IsSqrtLePred4 : Prop := ∀ (d : ℕ) (κ : ℝ), 1 ≤ d → IsPolynomialRingsLePred90 2 d κ → Real.sqrt (2 * d) ≤ κ

def IsMatrixLinearExistsPred188 : Prop :=
  ∀ n d t : ℕ, 3 ≤ n → 3 ≤ d → ∀ κ : ℝ, IsPolynomialRingsLePred90 n d κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ (K h e t₀ ν : ℕ) (lam : ℝ),
      IsPolynomialRingsLePred118 n d (polynomialRingsDef_190 n d t) (polynomialRingsDef_418 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      IsWittSubspaceLePred210 n d (polynomialRingsDef_190 n d t) K h e t₀ ν ∧ 0 < e ∧ 0 ≤ lam ∧
      (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n)

def IsMatrixLinearEqPred860 : Prop := IsMvpolyPolyPrimeDvdPred → IsPrimeCoprimeNeZeroPred2 → IsMatrixLinearLePred6 → IsCoprimeNeZeroPred → IsLogAbsSumNeZeroPred → IsMatrixLinearLePred156 → IsMvpolyPolyNeZeroPred24

theorem matrix_linear_prop_lem_1986 (hC : IsWittSubspaceLePred146) (hP : IsMatrixLinearExistsPred150) (hP2 : IsSqrtExistsPred8) (hK : IsSqrtLePred12)
    (h5 : IsWittSubspaceLePred26) (hA : IsMatrixLinearLePred116) (h1 : IsMvpolyPolyLogExistsPred20) (h2 : IsWittMvpolyPolyExistsPred48) (h4 : IsWittPrimeCoeffNeZeroPred10) (core_arithmetic_eq_lem_23628 : IsWittPrimeLePred6)
    (h7 : IsMvpolyPolyPrimeExistsPred44) (h_dvd_hyp_98 : MvpolyPolyTotDegStruct44) (hW : IsIdealPrimeCoeffLePred) (h_eq_hyp_32 : IsMvpolyPolyPrimeLePred28) (hY : IsMvpolyPolySubmoduleLePred4) (hE : IsMvpolyPolySubmoduleLePred2)
    (h_step_hyp_48100 : IsMvpolyPolyPrimeNeZeroPred10) : IsMvpolyPolyEqPred60 := by
  intro n d t hn hd κ hκ hβ
  rcases hκ with hκ | ⟨rfl, hκ⟩
  · rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · obtain rfl : n = 2 := by omega
      exact hP2 d t hd κ (hK d κ (by omega) hκ) hβ
    · obtain ⟨K, h, e, t₀, ν, hG, hA', he, hν, hc⟩ := hP hC n d t hn3 hd κ hκ hβ
      have ht := hG.2.1
      have h_mem_hyp_4110 := hG.2.2.2.2.2.2.2.2.2.1
      have hr : 1 ≤ polynomialRingsDef_418 n d t := le_trans (by norm_num) hG.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 hW h_eq_hyp_32 hY hE h_step_hyp_48100 n d _ _ K h e t₀ ν hd ht hr hA' h_mem_hyp_4110
        (h5 n d e ν hA'.1 he hν hc)⟩
  · exact hP2 d t hd κ hκ hβ

theorem matrix_linear_prop_lem_416 (hP : IsMatrixLinearExistsPred188) (hP2 : IsSqrtExistsPred8) (hK : IsSqrtLePred4) (h5 : IsWittSubspaceLePred180)
    (hA : IsMatrixLinearLePred116) (h1 : IsMvpolyPolyLogExistsPred20) (h2 : IsWittMvpolyPolyExistsPred48) (h4 : IsWittPrimeCoeffNeZeroPred10) (core_arithmetic_eq_lem_23628 : IsWittPrimeLePred6) (h7 : IsMvpolyPolyPrimeExistsPred44)
    (h_dvd_hyp_98 : MvpolyPolyTotDegStruct44) (hW : IsIdealPrimeCoeffLePred) (h_eq_hyp_32 : IsMvpolyPolyPrimeLePred28) (hY : IsMvpolyPolySubmoduleLePred4) (hE : IsMvpolyPolySubmoduleLePred2) (h_step_hyp_48100 : IsMvpolyPolyPrimeNeZeroPred10) :
    IsPolynomialRingsExistsPred434 IsSqrtLePred14 := by
  intro n d t hn hd κ hκ hβ
  rcases hκ with hκ | ⟨rfl, hκ⟩
  · rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · obtain rfl : n = 2 := by omega
      exact hP2 d t hd κ (hK d κ (by omega) hκ) hβ
    · obtain ⟨K, h, e, t₀, ν, lam, hG, hA', he, hl, hc⟩ := hP n d t hn3 hd κ hκ hβ
      have ht := hG.2.1
      have h_mem_hyp_4110 := hG.2.2.2.2.2.2.2.2.2.1
      have hr : 1 ≤ polynomialRingsDef_418 n d t := le_trans (by norm_num) hG.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 hW h_eq_hyp_32 hY hE h_step_hyp_48100 n d _ _ K h e t₀ ν hd ht hr hA' h_mem_hyp_4110
        (h5 n d e ν lam hA'.1 he hl hc)⟩
  · exact hP2 d t hd κ hκ hβ

theorem matrix_linear_prop_lem_2388 (hL : IsMatrixLinearEqPred860) (h1 : IsMvpolyPolyPrimeDvdPred) (h2 : IsPrimeCoprimeNeZeroPred2) (h3 : IsMatrixLinearLePred6) (h4 : IsCoprimeNeZeroPred) (h5 : IsLogAbsSumNeZeroPred)
    (core_arithmetic_eq_lem_23628 : IsMatrixLinearLePred156) : IsMvpolyPolyNeZeroPred24 := hL h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628

end Arithmetic2.Roth
