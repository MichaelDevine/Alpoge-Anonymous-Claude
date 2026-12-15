import Mathlib
import Proofs.ArtinGalois.PolynomialRingsNs360ComplexAnalytic42
import Proofs.CombinatoricsGraph.PMatrixLinearNs1222
import Proofs.MatrixLinear.JMatrixLinearNs120
import Proofs.ArtinGalois.CPoly30
import Proofs.ArtinGalois.GArtinGalois778

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.C

noncomputable section

def IsNatDegAbsLePred (m : ℕ) : Set ℂ :=
  {x | IsCM x ∧ x ∈ algebraicClosure ℚ ℂ ∧ (minpoly ℚ x).natDegree ≤ m}

def IsArtinGaloisExistsPred210 {n : ℕ} (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  if i = k then IsCM (x i) else ¬ IsCM (x i) ∧ ∃ N : ℕ, IsPolynomialRingsExistsPred266 N (x i) (x k)

def artinGaloisDef_1258 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (y : Fin n → K) : Fin n → ℂ :=
  fun a => algebraMap K ℂ (y a)

def IsAbsLePred138 : Prop := ∀ N : ℕ, 2 ≤ N → {x : ℂ | IsPolynomialRingsExistsPred266 N x x}.Finite

def IsArtinGaloisEqPred1110 : Prop :=
  ∀ (N : ℕ) (σ : ℂ →+* ℂ) (x : ℂ), IsPolynomialRingsExistsPred266 N x x → IsPolynomialRingsExistsPred266 N (σ x) (σ x)

def IsDerivEqPred18 : Prop := ∀ N : ℕ, 2 ≤ N → ∀ x : ℂ, IsPolynomialRingsExistsPred266 N x x → x ∈ algebraicClosure ℚ ℂ

def MatrixLinearNs540 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B → ∀ m : ℕ, (IsNatDegAbsLePred m).Finite

def IsNatDegExistsPred24 : Prop :=
  ∀ B : ℕ, ∃ κ : ℝ, 1 ≤ κ ∧ ∀ A : ℝ, 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
      (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (MatrixLinearNs972 t) x → IsAlgebraic (MatrixLinearNs972 t) y →
          (minpoly (MatrixLinearNs972 t) x).natDegree ≤ m → (minpoly (MatrixLinearNs972 t) y).natDegree ≤ m →
            ¬ IsCM x → IsPolynomialRingsExistsPred266 N x y → (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ)) ∧
        ∀ x : ℂ, IsAlgebraic (MatrixLinearNs972 t) x → (minpoly (MatrixLinearNs972 t) x).natDegree ≤ m → IsCM x →
          ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ IsPolynomialRingsExistsPred266 N x x

def MvpolyPolyIdealStruct18 : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (n : ℕ) (p : Ideal (MvPolynomial (Fin n) K)),
    ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧
      ∃ K0 : IntermediateField (MatrixLinearNs972 t) ℂ, FiniteDimensional (MatrixLinearNs972 t) K0 ∧
        ∀ σ : ℂ →ₐ[K0] ℂ, ∀ x ∈ mvpolyPolyDef_1024 p, (fun a => σ (x a)) ∈ mvpolyPolyDef_1024 p

def IsPolynomialRingsLePred174 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → IsMvpolyPolyPropPred132 {i, k, i', k'} p →
          {x | x ∈ mvpolyPolyDef_1024 p ∧ IsArtinGaloisExistsPred210 x i k ∧ IsArtinGaloisExistsPred210 x i' k'}.Finite

def IsArtinGaloisEqPred1824 : Prop := PolynomialRingsNs360.ZilberPinkHolds

def MvpolyPolyLinIndepStruct : Prop :=
  ∀ (k : Type) [Field k] [Algebra k ℂ] (ι : Type) (G : MvPolynomial ι ℂ),
    ∃ (q : ℕ) (b : Fin q → ℂ) (Ψ : Fin q → MvPolynomial ι k),
      LinearIndependent k b ∧
        G = ∑ j, MvPolynomial.C (b j) * MvPolynomial.map (algebraMap k ℂ) (Ψ j)

def MvpolyPolyIdealStruct20 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ∀ G : MvPolynomial (Fin n) ℂ, (∀ y ∈ IsMvpolyPolyIdealEqZeroPred6 p, MvPolynomial.eval (artinGaloisDef_1258 y) G = 0) →
        ∀ x ∈ mvpolyPolyDef_1024 p, MvPolynomial.eval x G = 0

def IsArtinGaloisEqPred1172 : Prop :=
  PolynomialRingsNs360.J.IsPolyIffPred → PolynomialRingsNs360.J.IsMatrixLinearIffPred146 → PolynomialRingsNs360.G.MvpolyPolyCardStruct66 → SchemesCurvesNs34 → IsAbsLePred138 ∧ IsDerivEqPred18

def IsArtinGaloisEqPred2034 : Prop := IsAbsLePred138 → IsFinrankExistsPred28 → MatrixLinearNs540

def IsArtinGaloisEqPred724 : Prop :=
  MatrixLinearNs540 → MatrixLinearNs1582 → PolynomialRingsNs1868 → MatrixLinearNs1222 → PolynomialRingsNs360.G.MvpolyPolyCardStruct66 → PolynomialRingsNs360.J.IsMatrixLinearIffPred146 → IsFinrankExistsPred28 → IsDerivEqPred18 → IsNatDegExistsPred24

def IsArtinGaloisEqPred1746 : Prop :=
  SchemesCurvesNs34 → MatrixLinearNs1222 → PolynomialRingsNs360.G.MvpolyPolyCardStruct66 → PolynomialRingsNs360.J.IsMatrixLinearIffPred146 → MvpolyPolyIdealStruct166 → IsNatDegExistsPred24 → MvpolyPolyIdealStruct18 → IsPolynomialRingsLePred174

def IsArtinGaloisEqPred738 : Prop := IsPolynomialRingsLePred174 → PolynomialRingsNs360.J.IsMatrixLinearIffPred114 → IsArtinGaloisEqPred1824

def IsArtinGaloisEqPred1156 : Prop := MvpolyPolyLinIndepStruct → MvpolyPolyIdealStruct20

def IsArtinGaloisEqPred1902 : Prop :=
  IsPolynomialRingsLePred174 → MvpolyPolyIdealStruct20 → PolynomialRingsNs360.P.CoreArithmeticNs820 → PolynomialRingsNs360.J.IsPolyIffPred → PolynomialRingsNs360.J.IsMatrixLinearEqPred898 → PolynomialRingsNs360.IsMvpolyPolyIdealExistsPred144

def IsArtinGaloisEqPred650 : Prop :=
  IsAbsLePred138 ∧ IsArtinGaloisEqPred1110 ∧ IsDerivEqPred18 ∧ MatrixLinearNs540 ∧ IsNatDegExistsPred24 ∧ MvpolyPolyIdealStruct18 ∧ IsPolynomialRingsLePred174 ∧ MvpolyPolyLinIndepStruct ∧ MvpolyPolyIdealStruct20

def IsArtinGaloisEqPred744 : Prop :=
  MvpolyPolyIdealStruct166 → IsFinrankExistsPred28 → PolynomialRingsNs360.G.MvpolyPolyCardStruct66 → PolynomialRingsNs360.J.IsPolyIffPred → PolynomialRingsNs360.J.IsMatrixLinearIffPred114 → PolynomialRingsNs360.J.IsMatrixLinearIffPred146 →
    SchemesCurvesNs34 → IsMatrixLinearEqPred740 → IsPolyLinIndepSumIffPred → PolynomialRingsNs1868 → MatrixLinearNs1222 → MvpolyPolyIdealStruct18 → PolynomialRingsNs360.ZilberPinkHolds

def IsArtinGaloisEqPred1442 : Prop :=
  MvpolyPolyIdealStruct166 → IsFinrankExistsPred28 → PolynomialRingsNs360.G.MvpolyPolyCardStruct66 → PolynomialRingsNs360.J.IsPolyIffPred → PolynomialRingsNs360.J.IsMatrixLinearEqPred898 → PolynomialRingsNs360.J.IsMatrixLinearIffPred146 → PolynomialRingsNs360.P.CoreArithmeticNs820 →
    SchemesCurvesNs34 → IsMatrixLinearEqPred740 → IsPolyLinIndepSumIffPred → PolynomialRingsNs1868 → MatrixLinearNs1222 → MvpolyPolyIdealStruct18 → MvpolyPolyLinIndepStruct → PolynomialRingsNs360.IsMvpolyPolyIdealExistsPred144

theorem artin_galois_eq_lem_4224 : IsArtinGaloisEqPred1824 = PolynomialRingsNs360.ZilberPinkHolds := rfl

theorem artin_galois_eq_lem_5238 (h : PolynomialRingsNs360.G.MvpolyPolyCardStruct66) : IsArtinGaloisEqPred1110 := fun N σ x hx => h σ N x x hx

theorem mvpoly_poly_ideal_exists_lem_14 {n : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : IsArtinGaloisExistsPred210 x i k) : IsMvpolyPolyIdealExistsPred180 x i k := by
  unfold IsArtinGaloisExistsPred210 at h
  unfold IsMvpolyPolyIdealExistsPred180
  split_ifs at h ⊢ with hik
  · exact h
  · exact h.2

theorem abs_exists_of_mvpoly_poly_lem_2 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (i k i' k' : Fin n) (coeff_ne_zero_of_val_lem : s(i, k) ≠ s(i', k')) :
    {x | x ∈ mvpolyPolyDef_1024 p ∧ IsArtinGaloisExistsPred210 x i k ∧ IsArtinGaloisExistsPred210 x i' k'} ⊆
      {x | x ∈ mvpolyPolyDef_1024 p ∧ ∃ i k i' k' : Fin n, s(i, k) ≠ s(i', k') ∧ IsMvpolyPolyIdealExistsPred180 x i k ∧ IsMvpolyPolyIdealExistsPred180 x i' k'} :=
  fun _ ⟨hx, h1, h2⟩ => ⟨hx, i, k, i', k', coeff_ne_zero_of_val_lem, mvpoly_poly_ideal_exists_lem_14 h1, mvpoly_poly_ideal_exists_lem_14 h2⟩

theorem artin_galois_mem_of_mvpoly_poly_lem_26 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (y : Fin n → K) (hy : y ∈ IsMvpolyPolyIdealEqZeroPred6 p) : artinGaloisDef_1258 y ∈ mvpolyPolyDef_1024 p :=
  artin_galois_mem_of_mvpoly_poly_lem_48 p y hy

theorem artin_galois_prop_lem_2430 (h2 : IsArtinGaloisEqPred1172) (hB : IsArtinGaloisEqPred2034) (hL : IsArtinGaloisEqPred724) (hC : IsArtinGaloisEqPred1746)
    (IsConvexMeasureExistsPred82 : IsArtinGaloisEqPred738) : IsArtinGaloisEqPred744 := by
  intro h_step_hyp_24008 h_step_hyp_52242 val_fld_2938 h_step_hyp_39536 h_step_hyp_63420 h_eq_hyp_3868 val_fld_5610 h_step_hyp_36696 h_step_hyp_36410 val_fld_4990 h_ne_zero_hyp_1506 hT
  have c2 := h2 h_step_hyp_39536 h_eq_hyp_3868 val_fld_2938 val_fld_5610
  have mvpoly_poly_le_lem_86 := hB c2.1 h_step_hyp_52242
  have h_eq_hyp_8410 := hL mvpoly_poly_le_lem_86 (artin_galois_eq_lem_3746 h_step_hyp_39536 h_step_hyp_36696 h_step_hyp_36410) val_fld_4990 h_ne_zero_hyp_1506 val_fld_2938 h_eq_hyp_3868 h_step_hyp_52242 c2.2
  exact IsConvexMeasureExistsPred82 (hC val_fld_5610 h_ne_zero_hyp_1506 val_fld_2938 h_eq_hyp_3868 h_step_hyp_24008 h_eq_hyp_8410 hT) h_step_hyp_63420

theorem artin_galois_prop_lem_1216 (h2 : IsArtinGaloisEqPred1172) (hB : IsArtinGaloisEqPred2034) (hL : IsArtinGaloisEqPred724) (hC : IsArtinGaloisEqPred1746)
    (h_subset_hyp_210 : IsArtinGaloisEqPred1156) (hA : IsArtinGaloisEqPred1902) : IsArtinGaloisEqPred1442 := by
  intro h_step_hyp_24008 h_step_hyp_52242 val_fld_2938 h_step_hyp_39536 h_step_hyp_61562 h_eq_hyp_3868 hJ2 val_fld_5610 h_step_hyp_36696 h_step_hyp_36410 val_fld_4990 h_ne_zero_hyp_1506 hT h_eq_hyp_8532
  have c2 := h2 h_step_hyp_39536 h_eq_hyp_3868 val_fld_2938 val_fld_5610
  have mvpoly_poly_le_lem_86 := hB c2.1 h_step_hyp_52242
  have h_eq_hyp_8410 := hL mvpoly_poly_le_lem_86 (artin_galois_eq_lem_3746 h_step_hyp_39536 h_step_hyp_36696 h_step_hyp_36410) val_fld_4990 h_ne_zero_hyp_1506 val_fld_2938 h_eq_hyp_3868 h_step_hyp_52242 c2.2
  exact hA (hC val_fld_5610 h_ne_zero_hyp_1506 val_fld_2938 h_eq_hyp_3868 h_step_hyp_24008 h_eq_hyp_8410 hT) (h_subset_hyp_210 h_eq_hyp_8532) hJ2 h_step_hyp_39536 h_step_hyp_61562

end

end PolynomialRingsNs360.C
