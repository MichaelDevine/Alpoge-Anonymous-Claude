import Proofs.WittSubspace.PolynomialRingsNs32ValuesSubmoduleAbsSubmodulePart2
import Proofs.PolynomialRings.PolynomialRingsNs1018PolynomialRingsLePart3
import Proofs.WittSubspace.PolynomialRingsNs32GenWittSubspaceEqPart2
import Proofs.WittSubspace.PolynomialRingsNs32PolynomialRingsLe
import Proofs.WittSubspace.ConstantTuplePrimeCoeffLt

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple.PolynomialRingsNs1018.Over
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2.AllDegreesForm
  Arithmetic2.AllDegreesForm.PolynomialRingsNs32 WittSubspaceNs70
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

variable [PolynomialRingsNs10]

def WittSubspaceGenNs8 : Prop := PolynomialRingsNs1518 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) →
    ∀ (i : Fin s) (B : CombinatoricsGraphNs4 (fun _ : κ => n)) (A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s)) (complex_analytic_eq_lem_248 : ℝ),
      3 * artinGaloisDef_1422 k s * N < deg_ne_lem p 1 B → A ∈ IsSubmoduleAbsLePred p _ _ 1 complex_analytic_eq_lem_248 → k * deg_ne_lem p 1 B + complex_analytic_eq_lem_248 < N →
      IsMvpolyPolyPrimeExistsPred58 p (absDef_140 ι κ Unit n s) N (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl) (polynomialRingsDef_1168 κ n i ⊓ absDef_304 κ n)
        (IsCoreArithmeticEqPred10 (κ := κ) (φ := Unit) (s := s) p n
          (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) (mvpolyPolyDef_534 p n ρ) (monomial B 1)) * A)

def MatrixLinearNs348 : Prop := PolynomialRingsNs1518 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s)) (complex_analytic_eq_lem_248 : ℝ),
      0 ≤ gg → (gg + 3 * artinGaloisDef_1422 k s) * N < E → A ∈ IsSubmoduleAbsLePred p _ _ 1 complex_analytic_eq_lem_248 → k * (E : ℝ) + complex_analytic_eq_lem_248 < N →
      IsMvpolyPolyPrimeExistsPred58 p (absDef_140 ι κ Unit n s) N (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl)
        (polynomialRingsDef_1168 κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + artinGaloisDef_1422 k s)))
        (IsCoreArithmeticEqPred10 (κ := κ) (φ := Unit) (s := s) p n (IsPolynomialRingsExistsPred102 p _ _ (X (pl i))) ^ E * A)

def MatrixLinearNs1820 : Prop := PolynomialRingsNs1518 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (C : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n))
        (A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s)) (IsArtinGaloisEqPred1512 complex_analytic_eq_lem_248 : ℝ),
      0 < (i : ℕ) → C ∈ IsSubmoduleAbsLePred p _ _ 1 IsArtinGaloisEqPred1512 → A ∈ IsSubmoduleAbsLePred p _ _ 1 complex_analytic_eq_lem_248 → IsArtinGaloisEqPred1512 + complex_analytic_eq_lem_248 < N →
      ∃ S : Finset (CombinatoricsGraphNs4 (fun _ : ι => n)), (∀ J ∈ S, deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N ∧
          polynomialRingsDef_544 (κ := κ) (φ := Unit) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (polynomialRingsDef_1062 (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) ∈
              IsSubmoduleAbsLePred p _ _ 1 IsArtinGaloisEqPred1512 ∧
          ∀ i' : Fin s, i' < i → polynomialRingsDef_544 (κ := κ) (φ := Unit) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (polynomialRingsDef_1062 (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) ∈
              IsSubmoduleAbsLePred p _ _ (wittSubspaceDef_564 (IsAbsLePred118 κ i')) (2 * artinGaloisDef_1422 k s * N)) ∧
        IsMvpolyPolyPrimeExistsPred58 p (absDef_140 ι κ Unit n s) N (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl) (polynomialRingsDef_1168 κ n i)
            (IsCoreArithmeticEqPred10 (κ := κ) (φ := Unit) (s := s) p n C * A -
          ∑ J ∈ S, polynomialRingsDef_544 (κ := κ) (φ := Unit) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (polynomialRingsDef_1062 (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) * A)

def MvpolyPolyPrimeStruct16 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → ConvexMeasureConeNs24 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι)
      (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CoreArithmeticNs30 ι Unit s k) (N : ℝ),
    IsPolynomialRingsLePred62 x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    PolynomialRingsNs10.sz k < p → (PolynomialRingsNs10.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    ∀ (i : Fin s) (P : Fin (polynomialRingsDef_1172 k s (i + 1) N) → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n)),
      (∀ a, P a ∈ submodulePrimeDef_4 p n k (mvpolyPolyDef_534 p n ρ) τ γ (fun j (_ : Unit) => IsPolynomialRingsExistsPred102 p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s),
          R ∈ IsSubmoduleAbsLePred p _ _ (wittSubspaceDef_564 (IsAbsLePred118 κ i)) (polynomialRingsDef_974 k s (i + 1) * N) →
        R ∈ IsSubmoduleAbsLePred p _ _ 1 (sumDef_160 k s (i + 1) * N) →
        IsMvpolyPolyPrimeExistsPred58 p (absDef_140 ι κ Unit n s) N (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl) (polynomialRingsDef_194 κ n x i)
          ((∏ a, IsCoreArithmeticEqPred10 (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)

def MatrixLinearNs1130 : Prop := PolynomialRingsNs1518 → PrimeCardStruct2 → WittSubspaceNs736 → WittSubspaceGenNs8 → MatrixLinearNs348 → MatrixLinearNs1820 → MvpolyPolyPrimeStruct16

def MatrixLinearListsNs : Prop := MatrixLinearLinNs2 → PolynomialRingsNs1518 → IsMvpolyPolyPrimeLePred12 PolynomialRingsNs10.measurableDef_6 →
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → ConvexMeasureConeNs24 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι)
    (x : CoreArithmeticNs30 ι Unit s k) (N : ℝ) (dp : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ Unit s → ℝ)
    (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    PolynomialRingsNs10.sz k < p → (PolynomialRingsNs10.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → HeightGap x dq →
    E.IsPolynomialRingsLePred6 (polynomialRingsDef_1060 ι κ Unit n s k x) (finrankDef_26 p (absDef_140 ι κ Unit n s) N
        (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl)) dp (1 / (PolynomialRingsNs10.sz k : ℝ)) →
    ∀ i : Fin s, finrankDef_26 p (absDef_140 ι κ Unit n s) N (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl) (MatrixLinearNs2734 κ n i)
        (polynomialRingsDef_194 κ n x i) ≤ polynomialRingsDef_984 k s i / PolynomialRingsNs10.sz k

def MatrixLinearNs2186 : Prop := MatrixLinearLinNs2 → MatrixLinearNs2278 → PolynomialRingsNs1518 → IsMvpolyPolyPrimeLePred12 PolynomialRingsNs10.measurableDef_6 → MvpolyPolyPrimeStruct16 →
    MatrixLinearListsNs → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → ConvexMeasureConeNs24 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CoreArithmeticNs30 ι Unit s k) (N : ℝ)
    (dp : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    PolynomialRingsNs10.sz k < p → (PolynomialRingsNs10.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → HeightGap x dq →
    E.IsPolynomialRingsLePred6 (polynomialRingsDef_1060 ι κ Unit n s k x) (finrankDef_26 p (absDef_140 ι κ Unit n s) N
        (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl)) dp (1 / (PolynomialRingsNs10.sz k : ℝ)) →
    IsPolynomialRingsLePred62 x (fun j _ => g j) τ γ → IsMvpolyPolyPropPred136 p n s k z ρ pl g τ γ

def PolynomialRingsStruct136 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : CoreArithmeticNs30 ι Unit s k),
  IsWittSubspaceLePred48 (polynomialRingsDef_1060 ι κ Unit n s k x)

def PolynomialRingsNs690 : Prop := PolynomialRingsNs1564 → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type)
    [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k →
        ConvexMeasureConeNs24 ι κ Unit n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : CoreArithmeticNs30 ι Unit s k),
    (((Q + 1) * PolynomialRingsNs10.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ logNorm (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * PolynomialRingsNs10.sz k : ℕ) : ℝ) *
        (logHeightFinrankDef_2 (y l) - e l * Real.log q) ≤ J) →
    (∀ i, IsMvpolyPolySubmoduleLePred6 k ((Q + 1) * PolynomialRingsNs10.sz k) J (ρ i)) → (∀ j < s, y (pl j) = w j) →
        IsPolynomialRingsLePred62 x (fun j _ => g j) τ γ →
    LogStruct30 (polynomialRingsDef_1060 ι κ Unit n s k x) Q J q M (IsAbsMvpolyPolyLePred6 (s := s) (k := k) n y ρ pl)
      (IsAbsLePred42 (s := s) (k := k) n e pl)

end Arithmetic2.ConstantTuple.PolynomialRingsNs1018.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple.PolynomialRingsNs1018.Over
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

open Arithmetic2.AllDegreesForm.PolynomialRingsNs32.WittSubspaceGenNs8 in
theorem matrix_linear_le_lem_1830 [PolynomialRingsNs10] : WittSubspaceGenNs8 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ i B A complex_analytic_eq_lem_248 hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (CombinatoricsGraphNs618 ι κ Unit s)) l, 0 ≤ wittSubspaceDef_564 T l := fun T l => by
    unfold wittSubspaceDef_564; split_ifs <;> norm_num
  rw [← witt_subspace_eq_of_mvpoly_poly_lem_72 (s := s) p ρ B, sum_mem_lem_1864 _ _ A
      (fun a => artinGaloisDef_1422 k s * N < deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_88 κ)) a)]
  set G := ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) (suppDef_6 κ n p) (monomial B 1) with hG
  set σ := ev (MatrixLinearNs370.AlgClosureLoc6 p) (IsWittSubspaceLePred148 κ n) (wittMvpolyPolyDef_14 (n := n) s p ρ) with hσ
  set y := mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl with hy
  have IsPolyCoeffNatDegLePred6 : ∀ a ∈ G.support, deg_ne_lem p (wittSubspaceDef_564 (Finset.univ : Finset (Bool × κ))) a = deg_ne_lem p 1 B :=
      fun a ha => by
    have e1 : deg_ne_lem p (1 : κ → ℝ) B = deg_ne_lem p (wittSubspaceDef_564 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [wittSubspaceDef_564]
    rw [e1, supp_sum_mem_lem_48 (p := p) (dep := IsWittSubspaceLePred148 κ n) (n := n) (fun _ => le_rfl) _ a,
      supp_sum_mem_lem_48 (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B,
          witt_subspace_eq_of_supp_lem_16 p B a ha]
  have h_prod_mem_hyp_44 : ∀ S : Finset (CombinatoricsGraphNs4 (IsWittSubspaceLePred148 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ submoduleDef_258 p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := witt_subspace_prop_of_mvpoly_poly_lem_86 (s := s) p hn hk ρ hρ a
      rw [IsPolyCoeffNatDegLePred6 a (hS ha)] at h1
      have h2 := witt_subspace_mem_lem_190 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact supp_iff_lem_40.2 fun b hb => (supp_iff_lem_50.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => artinGaloisDef_1422 k s * N < deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_88 κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        submoduleDef_36 (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) (y (.inl ()))
          (wittSubspaceDef_564 (absDef_418 (ι := ι) (φ := Unit) (s := s) κ)) (artinGaloisDef_1422 k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, witt_subspace_le_lem_392]
    refine Submodule.sum_mem _ fun a ha => ?_
    have matrix_linear_eq_lem_2406 := (Finset.mem_filter.1 ha).2
    have h1 := witt_subspace_prop_of_mvpoly_poly_lem_266 (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ IsSubmoduleAbsLtPred6 p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p)
        (wittSubspaceDef_564 (absDef_418 (ι := ι) (φ := Unit) (s := s) κ)) (artinGaloisDef_1422 k s * N) :=
      supp_iff_lem_16.2 fun b hb => matrix_linear_eq_lem_2406.trans_le (supp_iff_lem_72.1 h1 b hb)
    have h3 := witt_subspace_mem_lem_364 h2 (supp_iff_lem_72.2 fun b _ => witt_subspace_le_lem_98 (hω _) b : A ∈ IsSubmoduleAbsLePred4 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have h_step_hyp_31558 : ∀ g : ι → Fin (matrixLinearDef_164 ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ artinGaloisDef_1422 k s * N < deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_88 κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        submoduleDef_36 (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) (y (.inr (.inr (i, g))))
          (wittSubspaceDef_564 (IsAbsLePred118 (ι := ι) (φ := Unit) κ i)) (2 * artinGaloisDef_1422 k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := Finset.mem_filter.1 ha
    have hsplit : deg_ne_lem p (wittSubspaceDef_564 (Finset.univ : Finset (Bool × κ))) a =
        deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_88 κ)) a + deg_ne_lem p (wittSubspaceDef_564 (IsCoeffLtPred2 κ)) a := by
      rw [← witt_subspace_eq_lem_1478]; congr 1; funext complexAnalyticDef_134
      rcases complexAnalyticDef_134 with ⟨b, c⟩; cases b <;> simp [wittSubspaceDef_564, wittSubspaceDef_88, IsCoeffLtPred2]
    have hE : 2 * artinGaloisDef_1422 k s * N < deg_ne_lem p (wittSubspaceDef_564 (IsCoeffLtPred2 κ)) a := by
      have := IsPolyCoeffNatDegLePred6 a polynomial_rings_lt_lem_106; push Not at matrix_linear_eq_lem_2406; linarith
    have h1 := witt_subspace_prop_of_mvpoly_poly_lem_34 (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ submoduleDef_36 (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) (y (.inr (.inr (i, g))))
        (wittSubspaceDef_564 (IsAbsLePred118 (ι := ι) (φ := Unit) κ i)) (2 * artinGaloisDef_1422 k s * N) :=
      Submodule.mem_comap.2 (supp_iff_lem_16.2 fun b hb => hE.trans_le (supp_iff_lem_72.1 h1 b hb))
    have h3 := witt_subspace_mem_lem_166 (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold IsMvpolyPolyPrimeExistsPred58
  refine ⟨add_mem (h_prod_mem_hyp_44 _ (Finset.filter_subset _ _)) (h_prod_mem_hyp_44 _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ submoduleAbsDef_22 p (absDef_140 ι κ Unit n s) N y (polynomialRingsDef_1168 κ n i) ⊔ submoduleAbsDef_22 p (absDef_140 ι κ Unit n s) N y (absDef_304 κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, h_prod_mem_hyp_44 _ (Finset.filter_subset _ _)⟩, ?_,
      ⟨_, h_prod_mem_hyp_44 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold polynomialRingsDef_1168
  refine matrix_linear_mem_of_prime_lem p _ N y _ _ (h_step_hyp_31558 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact h_step_hyp_31558 _

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940 (matrix_linear_mem_lem_974 core_arithmetic_ne_zero_lem_34) in
theorem matrix_linear_exists_lem_408 [PolynomialRingsNs10] : MatrixLinearNs1820 := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N i C A IsArtinGaloisEqPred1512 complex_analytic_eq_lem_248 _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have h_step_hyp_22448 : IsCoreArithmeticEqPred10 (κ := κ) (φ := Unit) (s := s) p (m + 1) C =
      ∑ J ∈ (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support,
        polynomialRingsDef_544 (κ := κ) (φ := Unit) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
          ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := Unit) (n := m + 1) p i)
              (monomial J 1) := by
    rw [← WittSubspaceGenNs4.witt_subspace_eq_lem_730 (κ := κ) (φ := Unit) (m := m) (s := s) (p := p) C,
      ← WittSubspaceGenNs4.witt_subspace_eq_lem_1496 (ι := ι) (κ := κ) (φ := Unit) (m := m) (p := p) i,
      deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [WittSubspaceGenNs4.witt_subspace_eq_lem_430]
  have IsPolyCoeffNatDegLePred6 : ∀ J : CombinatoricsGraphNs4 (fun _ : ι => m + 1),
      polynomialRingsDef_544 (κ := κ) (φ := Unit) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := Unit) (n := m + 1) p i)
            (monomial J 1) ∈
        IsSubmoduleAbsLePred p _ _ 1 IsArtinGaloisEqPred1512 := by
    intro J
    have hB := WittSubspaceGenNs4.witt_subspace_mem_lem_170 (PolynomialRingsNs32.MatrixLinearNs1820.matrix_linear_le_lem_1368 (ι := ι) (κ := κ) (s := s)) zero_le_one
      (WittSubspaceGenNs4.witt_subspace_prop_lem_160 (p := p) i) (witt_subspace_mem_lem_516 J hC)
    have hH := WittSubspaceGenNs4.witt_subspace_mem_lem_164 (PolynomialRingsNs32.MatrixLinearNs1820.matrix_linear_le_lem_1368 (ι := ι) (κ := κ) (s := s))
      (WittSubspaceGenNs4.witt_subspace_prop_lem_488 (p := p) Finset.univ i) J 1
    rw [WittSubspaceGenNs4.witt_subspace_eq_lem_430, PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940.witt_subspace_eq_lem_980] at hB
    rw [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940.witt_subspace_eq_lem_980] at hH
    exact matrix_linear_mem_lem_974 (fun _ => le_rfl) (by
        simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (witt_subspace_mem_lem_190 hB hH)
  have hoff : ∀ J : CombinatoricsGraphNs4 (fun _ : ι => m + 1), deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N → ∀ i' : Fin s, i' < i →
      polynomialRingsDef_544 (κ := κ) (φ := Unit) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := Unit) (n := m + 1) p i)
            (monomial J 1) ∈
        IsSubmoduleAbsLePred p _ _ (wittSubspaceDef_564 (IsAbsLePred118 κ i')) (2 * artinGaloisDef_1422 k s * N) := by
    intro J matrix_eq_zero_lem_168 i' hi'
    have hB := WittSubspaceGenNs4.witt_subspace_mem_lem_170 (PolynomialRingsNs32.MatrixLinearNs1820.matrix_linear_le_lem_1368 (ι := ι) (κ := κ) (s := s)) le_rfl
      (WittSubspaceGenNs4.witt_subspace_prop_lem_632 (p := p) hi') (witt_subspace_mem_lem_516 J hC)
    have hH := WittSubspaceGenNs4.witt_subspace_mem_lem_164 (PolynomialRingsNs32.MatrixLinearNs1820.matrix_linear_le_lem_1368 (ι := ι) (κ := κ) (s := s))
      (WittSubspaceGenNs4.witt_subspace_prop_lem_488 (p := p) (IsAbsLePred118 κ i') i) J 1
    rw [WittSubspaceGenNs4.witt_subspace_eq_lem_430] at hB
    exact matrix_linear_mem_lem_974 (fun _ => le_rfl)
      (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact matrix_eq_zero_lem_168)
          (witt_subspace_mem_lem_190 hB hH)
  refine ⟨(core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support.filter
      (fun J => deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N),
    fun J matrix_eq_zero_lem_168 => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 matrix_eq_zero_lem_168).2
    exact ⟨hJ', IsPolyCoeffNatDegLePred6 J, hoff J hJ'⟩
  ·
    have hsplit : IsCoreArithmeticEqPred10 (κ := κ) (φ := Unit) (s := s) p (m + 1) C * A -
        ∑ J ∈ (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support.filter
            (fun J => deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N),
          polynomialRingsDef_544 (κ := κ) (φ := Unit) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A =
        ∑ J ∈ (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support.filter
            (fun J => ¬ deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N),
          polynomialRingsDef_544 (κ := κ) (φ := Unit) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A := by
      rw [h_step_hyp_22448, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support
            (fun J => deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have h_prod_mem_hyp_44 : ∑ J ∈ (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support.filter
            (fun J => ¬ deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N),
          polynomialRingsDef_544 (κ := κ) (φ := Unit) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A ∈
        submoduleDef_258 p (absDef_140 ι κ Unit (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) N :=
      Submodule.sum_mem _ fun J _ => supp_iff_lem_40.2 fun a ha =>
          (supp_iff_lem_50.1 (witt_subspace_mem_lem_190 (IsPolyCoeffNatDegLePred6 J) hA) a ha).trans_lt hN
    have matrix_linear_exists_lem_288 : ∀ g : ι → Fin (matrixLinearDef_164 ι (m + 1) s k + 1),
        ∑ J ∈ (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support.filter
            (fun J => ¬ deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N),
          polynomialRingsDef_544 (κ := κ) (φ := Unit) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A ∈
        submoduleDef_36 (absDef_140 ι κ Unit (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p)
            (mvpolyPolyDef_328 (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
          (wittSubspaceDef_564 (IsAbsLePred118 κ i)) (2 * artinGaloisDef_1422 k s * N) := by
      intro g
      refine Submodule.sum_mem _ fun J matrix_eq_zero_lem_168 => ?_
      have hJ' : 2 * artinGaloisDef_1422 k s * N < deg_ne_lem p 1 J := not_le.1 (Finset.mem_filter.1 matrix_eq_zero_lem_168).2
      have hI := WittSubspaceGenNs4.witt_subspace_mem_lem_46 (PolynomialRingsNs32.MatrixLinearNs1820.matrix_linear_le_lem_1368 (ι := ι) (κ := κ) (s := s))
        (PolynomialRingsNs32.MatrixLinearNs1820.witt_subspace_prop_lem_266 (p := p) i _ (PolynomialRingsNs32.MatrixLinearNs1820.matrix_linear_prop_of_mvpoly_poly_lem_358 (m + 1) z ρ pl i g)) hJ'
      have := witt_subspace_mem_lem_166 (core_arithmetic_ne_zero_lem_34 _) hI
          (polynomialRingsDef_544 (κ := κ) (φ := Unit) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) * A)
      convert this using 1
      ring
    refine ⟨h_prod_mem_hyp_44, ?_⟩
    unfold polynomialRingsDef_1168
    refine PolynomialRingsNs32.MatrixLinearNs1820.matrix_linear_mem_of_prime_lem _ _ (matrix_linear_exists_lem_288 _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact matrix_linear_exists_lem_288 _

end Arithmetic2.ConstantTuple.PolynomialRingsNs1018.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple.PolynomialRingsNs1018.Over
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.PolynomialRingsNs32
  ConstantTuple.Place ConstantTuple.MatrixLinearNs1690
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

section IsCombinatoricsGraphIffPred16
variable {L V : Type} [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ}
  {y : V → L → WittSubspaceNs46 p}

variable (p dep N y) in
private def IsSubmoduleIffPred26 (w : PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisJoinNs (CoreArithmeticNs2806 L V)) :
    Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep) :=
  (submoduleAbsDef_22 p dep N y w).map (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).subtype

private theorem witt_subspace_iff_lem_118 {w : PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisJoinNs (CoreArithmeticNs2806 L V)} {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep} :
    Q ∈ IsSubmoduleIffPred26 p dep N y w ↔ IsMvpolyPolyPrimeExistsPred58 p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

private theorem witt_subspace_eq_lem_1668 (w w' : PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisJoinNs (CoreArithmeticNs2806 L V)) :
    IsSubmoduleIffPred26 p dep N y (w ⊓ w') = IsSubmoduleIffPred26 p dep N y w ⊔ IsSubmoduleIffPred26 p dep N y w' :=
  Submodule.map_sup _ _ _

private theorem witt_subspace_mem_lem_14 {w : PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisJoinNs (CoreArithmeticNs2806 L V)}
    {l : List (PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisJoinNs (CoreArithmeticNs2806 L V))}
    {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep} (h : Q ∈ IsSubmoduleIffPred26 p dep N y w)
    (hl : ∀ x ∈ l, Q ∈ IsSubmoduleIffPred26 p dep N y x) :
    Q ∈ IsSubmoduleIffPred26 p dep N y (.coreArithmeticDef_30 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := witt_subspace_iff_lem_118.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := witt_subspace_iff_lem_118.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact witt_subspace_iff_lem_118.2 ⟨h1, h2, h3⟩

private theorem witt_subspace_mem_lem_62 {v : V} {T : Finset L} {θ : ℝ} {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep}
    (h : Q ∈ submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N)
    (hQ : Q ∈ submoduleDef_36 dep (MatrixLinearNs370.AlgClosureLoc6 p) (y v) (wittSubspaceDef_564 T) (θ * N)) :
    Q ∈ IsSubmoduleIffPred26 p dep N y (.atom (.t v T θ)) :=
  witt_subspace_iff_lem_118.2 ⟨h, hQ⟩
end IsCombinatoricsGraphIffPred16

private theorem coeff_eq_of_prime_lem_4 {L : Type} {dep : L → ℕ} {p : ℕ} [Fact p.Prime]
    (y : ArtinGaloisNs1088 p L (MatrixLinearNs370.AlgClosureLoc6 p)) (l : L)
    (h : 0 < dep l) : mvpoly_poly_eq_lem_4 dep (MatrixLinearNs370.AlgClosureLoc6 p) y (X (IsPrimeCoeffLtPred l h)) =
        C ((y l).coeff 0) + X (IsPrimeCoeffLtPred l h) := by
  rw [mvpoly_poly_eq_lem_4, ev, aeval_X]
  show ((ArtinGaloisNs1088.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep) y + threeSiteGhzOrWittVar p dep (MatrixLinearNs370.AlgClosureLoc6 p) :
      ArtinGaloisNs1088 p L _) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, coeff_eq_lem_426 l h]
  rfl

private theorem coeff_eq_of_witt_prime_lem_10 {p : ℕ} [Fact p.Prime] {w : WittSubspaceNs46 p}
    (hw : WittVector.frobenius w = w) (j : ℕ) :
    w.coeff 0 ^ p ^ j = w.coeff 0 := by
  induction j with
  | zero => rw [pow_zero, pow_one]
  | succ j ih => rw [pow_succ, pow_mul, ih, ← WittVector.coeff_frobenius_charP, hw]

theorem witt_subspace_exists_lem_94 [PolynomialRingsNs10] : MatrixLinearNs348 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N i gg E A complex_analytic_eq_lem_248 _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have hm0 : 0 < absDef_140 ι κ Unit (m + 1) s (.inl (pl i)) := Nat.succ_pos m
  have h0 : 0 < absDef_140 ι κ Unit (m + 1) s (.inr (.inr (.inl (i, ())))) := Nat.one_pos
  have combinatoricsGraphDef_120 : IsCoreArithmeticEqPred10 (κ := κ) (φ := Unit) (s := s) p (m + 1) (IsPolynomialRingsExistsPred102 p _ _ (X (pl i))) =
      X (IsPrimeCoeffLtPred _ hm0) ^ p ^ m := by
    rw [IsPolynomialRingsExistsPred102, aeval_X, map_pow, coeff_eq_lem_426 (pl i) (Nat.succ_pos m), Nat.add_sub_cancel]
    exact congrArg (· ^ p ^ m) (rename_X _ _)
  rw [combinatoricsGraphDef_120]
  have matrix_linear_eq_lem_1834 := fun ω j => matrix_linear_mem_lem_1114 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ω := ω) hm0 rfl j
  have h_eq_zero_hyp_74 := fun ω j => matrix_linear_mem_lem_1114 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at h_eq_zero_hyp_74
  have h_step_hyp_9896 : (X (IsPrimeCoeffLtPred _ h0) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit (m + 1) s)) ∈ IsSubmoduleAbsLePred p _ _ 1 k := by
    have := WittSubspaceNs372.matrix_linear_mem_lem_370 (h_eq_zero_hyp_74 1 1)
    rw [pow_one] at this
    exact matrix_linear_le_lem_748 (by simpa using hk) this
  have h_step_hyp_14952 : (X (IsPrimeCoeffLtPred _ hm0) ^ p ^ m : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit (m + 1) s)) ∈ IsSubmoduleAbsLePred p _ _
      1 k := by
    have := WittSubspaceNs372.matrix_linear_mem_lem_370 (matrix_linear_eq_lem_1834 1 1)
    rw [pow_one] at this
    exact matrix_linear_le_lem_748 (by simpa using hk) this
  have iU : ∀ g : ι → Fin (matrixLinearDef_164 ι (m + 1) s k + 1), mvpoly_poly_eq_lem_4 (absDef_140 ι κ Unit (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p)
      (mvpolyPolyDef_328 (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
      (X (IsPrimeCoeffLtPred _ hm0) ^ p ^ m - X (IsPrimeCoeffLtPred _ h0)) ∈ IsSubmoduleAbsLePred4 p _ _ (wittSubspaceDef_564 (IsAbsLePred118 κ i)) 1 := fun g => by
    have primeDef_66 : mvpolyPolyDef_328 (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inl (pl i)) =
        ((g (pl i) : ℕ) : WittSubspaceNs46 p) := by
      show (⇑WittVector.frobenius)^[m + 1 - (m + 1)] _ = _
      rw [Nat.sub_self]
      rfl
    have mvpolyPolyIdealDef_200 : mvpolyPolyDef_328 (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g)))
        (.inr (.inr (.inl (i, ())))) =
        ((g (pl i) : ℕ) : WittSubspaceNs46 p) :=
      Function.iterate_fixed (map_natCast _ _) _
    have hw : WittVector.frobenius ((g (pl i) : ℕ) : WittSubspaceNs46 p) = ((g (pl i) : ℕ) : WittSubspaceNs46 p) :=
        map_natCast _ _
    rw [map_sub, map_pow, coeff_eq_of_prime_lem_4, coeff_eq_of_prime_lem_4, primeDef_66, mvpolyPolyIdealDef_200, add_pow_char_pow, ← map_pow,
        coeff_eq_of_witt_prime_lem_10 hw,
      add_sub_add_left_eq_sub]
    have h1 := WittSubspaceNs372.matrix_linear_lt_lem_114 (matrix_linear_eq_lem_1834 (wittSubspaceDef_564 (IsAbsLePred118 κ i)) 1)
    have h2 := WittSubspaceNs372.matrix_linear_lt_lem_114 (h_eq_zero_hyp_74 (wittSubspaceDef_564 (IsAbsLePred118 κ i)) 1)
    rw [pow_one, Nat.cast_one, one_mul, wittSubspaceDef_564, ite_eq_left (by simp [IsAbsLePred118])] at h1 h2
    exact Submodule.sub_mem _ h1 h2
  have sumDef_200 : mvpolyPolyDef_328 (s := s) (k := k) (m + 1) z ρ pl (.inl ()) = 0 :=
    funext fun _ => Function.iterate_fixed (map_zero _) _
  generalize (X (IsPrimeCoeffLtPred _ hm0) ^ p ^ m : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit (m + 1) s)) =
      U at h_step_hyp_14952 iU ⊢
  generalize (X (IsPrimeCoeffLtPred _ h0) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit (m + 1) s)) = π at h_eq_zero_hyp_74 h_step_hyp_9896 iU ⊢
  refine witt_subspace_iff_lem_118.1 ?_
  have combinatoricsGraphDef_120 : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [witt_subspace_eq_lem_1668, combinatoricsGraphDef_120, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have h_le_hyp_9772 : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have h_prod_mem_hyp_44 : π ^ j * (U - π) ^ (E - j) * A ∈ submoduleDef_258 p (absDef_140 ι κ Unit (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) N :=
    WittSubspaceNs372.witt_subspace_le_lem_714 (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_step_hyp_9896 j)
        (abs_mem_lem_232 (Submodule.sub_mem _ h_step_hyp_14952 h_step_hyp_9896) _)) hA) (by
      rw [Nat.cast_sub h_le_hyp_9772]
      linarith)
  by_cases hj' : (gg + artinGaloisDef_1422 k s) * N < j
  · refine Submodule.mem_sup_right (witt_subspace_mem_lem_62 h_prod_mem_hyp_44 ?_)
    rw [sumDef_200, witt_subspace_le_lem_392, mul_assoc]
    refine WittSubspaceNs372.witt_subspace_mem_lem_300 (WittSubspaceNs372.core_arithmetic_ne_zero_lem_34 _)
      (WittSubspaceNs372.matrix_linear_le_lem_1962 (WittSubspaceNs372.matrix_linear_lt_lem_114 (h_eq_zero_hyp_74 _ j)) ?_) _
    rwa [wittSubspaceDef_564, ite_eq_left (Finset.mem_singleton_self _), mul_one]
  · have measurableDef_6 : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ IsSubmoduleIffPred26 p _ N
        (mvpolyPolyDef_328 (s := s) (k := k) (m + 1) z ρ pl)
        (.atom (.t (.inr (.inr (i, g))) (IsAbsLePred118 κ i) (2 * artinGaloisDef_1422 k s))) := fun g =>
      witt_subspace_mem_lem_62 h_prod_mem_hyp_44 (artin_galois_mem_lem_384 (WittSubspaceNs372.core_arithmetic_ne_zero_lem_34 _) (iU g) (by
        rw [Nat.cast_sub h_le_hyp_9772]
        linarith) _ _)
    refine Submodule.mem_sup_left (witt_subspace_mem_lem_14 (measurableDef_6 _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact measurableDef_6 _

end Arithmetic2.ConstantTuple.PolynomialRingsNs1018.Over

end

end
