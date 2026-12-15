module

public import Proofs.WittSubspace.WittSubspaceNs1056ArtinGaloisNs2116
import Proofs.PolynomialRings.PolynomialRingsNs940MvpolyPolyExistsPart2

public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940 (mvpoly_poly_eq_lem_1514)

namespace PolynomialRingsNs166

variable {K : Type} [Field K] {d r : ℕ}

theorem tot_deg_le_of_mvpoly_poly_lem_86 {σ : Type} {φ : MvPolynomial σ K} {n : ℕ}
    (hφ : φ.IsHomogeneous n) : φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (hφ.totalDegree h0).le

theorem tot_deg_sum_le_of_mvpoly_poly_lem_14 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (hf : ∀ j ∈ s, (f j).totalDegree ≤ n) : (∑ j ∈ s, f j).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le hf)

theorem mvpoly_poly_tot_deg_eq_zero_lem_2 {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _

def mvpolyPolyDef_268 (r : ℕ) (i : Fin d) : Fin 2 → CoreArithmeticNs2806 r × Fin d := ![(CoreArithmeticNs2806.mvpolyPolyDerivDef, i), (CoreArithmeticNs2806.coreArithmeticDef_472, i)]

def mvpolyPolyMvpolyDef_272 (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K := rename (Equiv.swap (0 : Fin 2) 1) h

theorem mvpoly_poly_ne_zero_lem_182 {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : mvpolyPolyMvpolyDef_272 h ≠ 0 := by
  intro e
  apply h0
  exact rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective (by rw [map_zero]; exact e)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1000 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (mvpolyPolyMvpolyDef_272 h).IsHomogeneous δ :=
  hh.rename_isHomogeneous

theorem polynomial_rings_eq_of_mvpoly_poly_lem_40 (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (mvpolyPolyDef_268 r i) (mvpolyPolyMvpolyDef_272 (h i)) = mvpolyPolyMvpolyDef_162 K d r h i := by
  have e : (rename (mvpolyPolyDef_268 r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp
      (rename (Equiv.swap (0 : Fin 2) 1)) = aeval ![X (CoreArithmeticNs2806.coreArithmeticDef_472, i), X (CoreArithmeticNs2806.mvpolyPolyDerivDef, i)] :=
    algHom_ext fun j => by fin_cases j <;> simp [mvpolyPolyDef_268]
  exact DFunLike.congr_fun e (h i)

def mvpolyPolyDef_320 (r : ℕ) (i : Fin d) : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K :=
  X (CoreArithmeticNs2806.wittSubspaceDef_140, i) * X (CoreArithmeticNs2806.coreArithmeticDef_472, i) + X (CoreArithmeticNs2806.wittSubspaceDef_288, i) * X (CoreArithmeticNs2806.mvpolyPolyDerivDef, i)

def mvpolyPolyDef_492 (r : ℕ) (i : Fin d) (G k : ℕ) : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K :=
  X (CoreArithmeticNs2806.wittSubspaceDef_140, i) ^ k * X (CoreArithmeticNs2806.wittSubspaceDef_288, i) ^ (G - k) * (G.choose k : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K)

def mvpolyPolySumDef_40 (r : ℕ) (i : Fin d) (c : K) (G : ℕ) : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K :=
  ∑ j ∈ Finset.range G, mvpolyPolyDef_320 r i ^ j * C c ^ (G - 1 - j)

theorem polynomial_rings_prop_lem_380 (i : Fin d) :
    (mvpolyPolyDef_320 (K := K) r i).totalDegree ≤ 2 := by
  unfold mvpolyPolyDef_320
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
    refine (totalDegree_mul _ _).trans ?_ <;> simp

theorem polynomial_rings_prop_lem_1252 (i : Fin d) {G k : ℕ} (hk : k ≤ G) :
    (mvpolyPolyDef_492 (K := K) r i G k).totalDegree ≤ G := by
  unfold mvpolyPolyDef_492
  have h1 := totalDegree_mul (X (CoreArithmeticNs2806.wittSubspaceDef_140, i) ^ k * X (CoreArithmeticNs2806.wittSubspaceDef_288, i) ^ (G - k) :
    MvPolynomial (CoreArithmeticNs2806 r × Fin d) K) (G.choose k : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K)
  have h2 := totalDegree_mul (X (CoreArithmeticNs2806.wittSubspaceDef_140, i) ^ k : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K)
    (X (CoreArithmeticNs2806.wittSubspaceDef_288, i) ^ (G - k))
  rw [mvpoly_poly_tot_deg_eq_zero_lem_2] at h1
  simp only [totalDegree_X_pow] at h2
  omega

theorem tot_deg_le_lem_188 (i : Fin d) (c : K) (G : ℕ) :
    (mvpolyPolySumDef_40 r i c G).totalDegree ≤ 2 * G := by
  refine tot_deg_sum_le_of_mvpoly_poly_lem_14 _ _ _ fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have h1 := totalDegree_mul (mvpolyPolyDef_320 (K := K) r i ^ j) (C c ^ (G - 1 - j))
  have h2 := totalDegree_pow (mvpolyPolyDef_320 (K := K) r i) j
  have h3 := Nat.mul_le_mul_left j (polynomial_rings_prop_lem_380 (K := K) (r := r) i)
  have h4 : (C c ^ (G - 1 - j) : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K).totalDegree = 0 := by
    rw [← map_pow, totalDegree_C]
  omega

theorem mvpoly_poly_tot_deg_le_lem_80 (h : Fin d → MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (h0 : h i ≠ 0)
    (hh : (h i).IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      mvpolyPolyMvpolyDef_162 K d r h i * Q₁ + X (CoreArithmeticNs2806.coreArithmeticDef_472, i) ^ G * Q₂ =
        X (CoreArithmeticNs2806.coreArithmeticDef_472, i) ^ δ * mvpolyPolyDef_320 r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 1 ^ k * X 0 ^ (G - k)) = mvpolyPolyMvpolyDef_272 (h i) * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 1 ^ k * X 0 ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (1 : Fin 2) k).mul (isHomogeneous_X_pow (R := K) (0 : Fin 2) (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := mvpoly_poly_eq_lem_1514 (mvpoly_poly_ne_zero_lem_182 h0) (polynomial_rings_prop_of_mvpoly_poly_lem_1000 hh) hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), mvpolyPolyDef_492 r i G k * rename (mvpolyPolyDef_268 r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), mvpolyPolyDef_492 r i G k * rename (mvpolyPolyDef_268 r i) (q₂ k), ?_, ?_, ?_⟩
  · refine tot_deg_sum_le_of_mvpoly_poly_lem_14 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (polynomial_rings_prop_lem_1252 i hk')
      ((totalDegree_rename_le _ _).trans (tot_deg_le_of_mvpoly_poly_lem_86 (h₁ k)))).trans (by omega))
  · refine tot_deg_sum_le_of_mvpoly_poly_lem_14 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (polynomial_rings_prop_lem_1252 i hk')
      ((totalDegree_rename_le _ _).trans (tot_deg_le_of_mvpoly_poly_lem_86 (h₂ k)))).trans (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, mvpolyPolyDef_320, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have mvpolyPolyDef_862 := congrArg (rename (mvpolyPolyDef_268 r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have linear_recurrence_eq_lem_96 : mvpolyPolyDef_268 r i 0 = (CoreArithmeticNs2806.mvpolyPolyDerivDef, i) := rfl
    have f1 : mvpolyPolyDef_268 r i 1 = (CoreArithmeticNs2806.coreArithmeticDef_472, i) := rfl
    simp only [map_mul, map_add, map_pow, rename_X, polynomial_rings_eq_of_mvpoly_poly_lem_40, linear_recurrence_eq_lem_96, f1] at mvpolyPolyDef_862
    unfold mvpolyPolyDef_492
    simp only [mul_pow]
    linear_combination (-(X (CoreArithmeticNs2806.wittSubspaceDef_140, i) ^ k * X (CoreArithmeticNs2806.wittSubspaceDef_288, i) ^ (G - k) *
      (G.choose k : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K))) * mvpolyPolyDef_862

end PolynomialRingsNs166

open PolynomialRingsNs166 in
theorem polynomial_rings_eq_lem_1534 : PolynomialRingsNs166 := by
  intro K _ d r h δ G c i h0 hh _
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := mvpoly_poly_tot_deg_le_lem_80 (r := r) h (δ i) G i h0 hh
  refine ⟨Q₁, Q₂, -(X (CoreArithmeticNs2806.coreArithmeticDef_472, i) ^ δ i * mvpolyPolySumDef_40 r i c G), hQ₁, hQ₂, ?_, ?_⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (CoreArithmeticNs2806.coreArithmeticDef_472, i) ^ δ i : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K)
      (mvpolyPolySumDef_40 r i c G)
    have := tot_deg_le_lem_188 (r := r) i c G
    simp only [totalDegree_X_pow] at *
    omega
  · have hg : mvpolyPolySumDef_40 r i c G * (mvpolyPolyDef_320 r i - C c) = mvpolyPolyDef_320 r i ^ G - C c ^ G :=
      geom_sum₂_mul _ _ _
    have hb : mvpolyPolyDef_144 K d r c i = mvpolyPolyDef_320 r i - C c := rfl
    rw [hb]
    linear_combination (-1 : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K) * hsum + X (CoreArithmeticNs2806.coreArithmeticDef_472, i) ^ δ i * hg

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
