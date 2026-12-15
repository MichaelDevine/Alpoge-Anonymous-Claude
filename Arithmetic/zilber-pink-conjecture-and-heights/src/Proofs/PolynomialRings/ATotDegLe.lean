import Proofs.MatrixLinear.AMatrixLinearLePart2
import Proofs.PolynomialRings.PolynomialRingsNs940MvpolyPolyExistsPart2

noncomputable section
namespace Arithmetic2.A
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940 (mvpoly_poly_eq_lem_1514)

section h_step_hyp_49002
variable {K : Type} [Field K]

theorem tot_deg_le_of_mvpoly_poly_lem_150 {σ : Type} {φ : MvPolynomial σ K} {n : ℕ} (h : φ.IsHomogeneous n) :
    φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (h.totalDegree h0).le

theorem tot_deg_sum_le_of_mvpoly_poly_lem_4 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ n) : (∑ i ∈ s, f i).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem mvpoly_poly_tot_deg_eq_zero_lem_14 {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _

def mvpolyPolyMvpolyDef_348 (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K := aeval ![X 0, X 1 - X 0] h

theorem mvpoly_poly_ne_zero_lem_166 {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : mvpolyPolyMvpolyDef_348 h ≠ 0 := by
  have coreArithmeticDef_2274 : (aeval ![X 0, X 0 + X 1] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K).comp
      (aeval ![X 0, X 1 - X 0]) = AlgHom.id K _ := algHom_ext fun j => by
    fin_cases j <;> simp
  intro e
  apply h0
  have := DFunLike.congr_fun coreArithmeticDef_2274 h
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
  rw [← this]
  unfold mvpolyPolyMvpolyDef_348 at e
  rw [e, map_zero]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_438 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (mvpolyPolyMvpolyDef_348 h).IsHomogeneous δ := by
  have := hh.aeval (![X 0, X 1 - X 0] : Fin 2 → MvPolynomial (Fin 2) K) (n := 1) fun j => by
    fin_cases j
    · exact isHomogeneous_X K 0
    · exact (isHomogeneous_X K 1).sub (isHomogeneous_X K 0)
  simpa [mvpolyPolyMvpolyDef_348] using this

def mvpolyPolyDef_360 {d : ℕ} (r : ℕ) (i : Fin d) : Fin 2 → ArtinGaloisFramesNs r × Fin d := ![(ArtinGaloisFramesNs.a, i), (ArtinGaloisFramesNs.c, i)]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_728 {d r : ℕ} (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (mvpolyPolyDef_360 r i) (mvpolyPolyMvpolyDef_348 h) = mvpolyPolyMvpolyDef_162 K d r h i := by
  have : (rename (mvpolyPolyDef_360 r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp (aeval ![X 0, X 1 - X 0]) =
      aeval ![X (ArtinGaloisFramesNs.a, i), X (ArtinGaloisFramesNs.c, i) - X (ArtinGaloisFramesNs.a, i)] := algHom_ext fun j => by
    fin_cases j <;> simp [mvpolyPolyDef_360]
  exact DFunLike.congr_fun this h

end h_step_hyp_49002

section h_step_hyp_45526
variable (K : Type) [Field K] {d : ℕ} (r : ℕ) (i : Fin d)

def mvpolyPolyDef_714 : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K :=
  X (ArtinGaloisFramesNs.t, i) * X (ArtinGaloisFramesNs.a, i) + X (ArtinGaloisFramesNs.s, i) * (X (ArtinGaloisFramesNs.c, i) - X (ArtinGaloisFramesNs.a, i))

def mvpolyPolyDef_520 (G k : ℕ) : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K :=
  X (ArtinGaloisFramesNs.t, i) ^ k * X (ArtinGaloisFramesNs.s, i) ^ (G - k) * (G.choose k : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K)

def IsMvpolyPolyTotDegLePred6 (G : ℕ) : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K :=
  ∑ j ∈ Finset.range G, X (ArtinGaloisFramesNs.m, i) ^ j * mvpolyPolyDef_714 K r i ^ (G - 1 - j)

theorem tot_deg_le_lem_150 : (mvpolyPolyDef_714 K r i).totalDegree ≤ 2 := by
  unfold mvpolyPolyDef_714
  have h1 := totalDegree_mul (X (ArtinGaloisFramesNs.t, i) : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K) (X (ArtinGaloisFramesNs.a, i))
  have h2 := totalDegree_mul (X (ArtinGaloisFramesNs.s, i) : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K) (X (ArtinGaloisFramesNs.c, i) - X (ArtinGaloisFramesNs.a, i))
  have h3 := totalDegree_sub (X (ArtinGaloisFramesNs.c, i) : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K) (X (ArtinGaloisFramesNs.a, i))
  have h4 := totalDegree_add (X (ArtinGaloisFramesNs.t, i) * X (ArtinGaloisFramesNs.a, i) : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K)
    (X (ArtinGaloisFramesNs.s, i) * (X (ArtinGaloisFramesNs.c, i) - X (ArtinGaloisFramesNs.a, i)))
  simp only [totalDegree_X, max_self] at h1 h2 h3
  have h5 : max (X (ArtinGaloisFramesNs.t, i) * X (ArtinGaloisFramesNs.a, i) : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K).totalDegree
      (X (ArtinGaloisFramesNs.s, i) * (X (ArtinGaloisFramesNs.c, i) - X (ArtinGaloisFramesNs.a, i))).totalDegree ≤ 2 := max_le (by omega) (by omega)
  exact h4.trans h5

theorem tot_deg_le_lem_218 {G k : ℕ} (hk : k ≤ G) : (mvpolyPolyDef_520 K r i G k).totalDegree ≤ G := by
  unfold mvpolyPolyDef_520
  have h1 := totalDegree_mul (X (ArtinGaloisFramesNs.t, i) ^ k * X (ArtinGaloisFramesNs.s, i) ^ (G - k) : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K)
    (G.choose k : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K)
  have h2 := totalDegree_mul (X (ArtinGaloisFramesNs.t, i) ^ k : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K) (X (ArtinGaloisFramesNs.s, i) ^ (G - k))
  rw [mvpoly_poly_tot_deg_eq_zero_lem_14] at h1
  simp only [totalDegree_X_pow] at h2
  omega

theorem mvpoly_poly_tot_deg_le_lem_262 (G j : ℕ) (hj : j < G) :
    (X (ArtinGaloisFramesNs.s, i) * (X (ArtinGaloisFramesNs.m, i) ^ j * mvpolyPolyDef_714 K r i ^ (G - 1 - j)) : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K).totalDegree
      ≤ 2 * G - 1 - j ∧
    (X (ArtinGaloisFramesNs.m, i) ^ j * mvpolyPolyDef_714 K r i ^ (G - 1 - j) : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K).totalDegree ≤ 2 * G := by
  have h1 := totalDegree_mul (X (ArtinGaloisFramesNs.s, i) : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K)
    (X (ArtinGaloisFramesNs.m, i) ^ j * mvpolyPolyDef_714 K r i ^ (G - 1 - j))
  have h2 := totalDegree_mul (X (ArtinGaloisFramesNs.m, i) ^ j : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K) (mvpolyPolyDef_714 K r i ^ (G - 1 - j))
  have h3 := totalDegree_pow (mvpolyPolyDef_714 K r i) (G - 1 - j)
  have h4 := Nat.mul_le_mul_left (G - 1 - j) (tot_deg_le_lem_150 K r i)
  simp only [totalDegree_X, totalDegree_X_pow] at h1 h2
  constructor <;> omega

theorem tot_deg_le_lem_100 (G : ℕ) : (IsMvpolyPolyTotDegLePred6 K r i G).totalDegree ≤ 2 * G :=
  tot_deg_sum_le_of_mvpoly_poly_lem_4 _ _ _ fun j hj => (mvpoly_poly_tot_deg_le_lem_262 K r i G j (Finset.mem_range.mp hj)).2

theorem tot_deg_le_lem_174 (G : ℕ) : (X (ArtinGaloisFramesNs.s, i) * IsMvpolyPolyTotDegLePred6 K r i G).totalDegree ≤ 2 * G := by
  unfold IsMvpolyPolyTotDegLePred6
  rw [Finset.mul_sum]
  exact tot_deg_sum_le_of_mvpoly_poly_lem_4 _ _ _ fun j hj => (mvpoly_poly_tot_deg_le_lem_262 K r i G j (Finset.mem_range.mp hj)).1.trans (by omega)

end h_step_hyp_45526

section h_step_hyp_58710
variable {K : Type} [Field K] {d r : ℕ}

theorem polynomial_rings_eq_lem_3024 (i : Fin d) :
    mvpolyPolyDef_1310 K d r 4 i = X (ArtinGaloisFramesNs.c, i) - (X (ArtinGaloisFramesNs.a, i) + X (ArtinGaloisFramesNs.b, i)) := by
  have : rel r 4 = X ArtinGaloisFramesNs.c - (X ArtinGaloisFramesNs.a + X ArtinGaloisFramesNs.b) := rfl
  simp [mvpolyPolyDef_1310, this]

theorem polynomial_rings_eq_lem_786 (i : Fin d) :
    mvpolyPolyDef_1310 K d r 5 i = X (ArtinGaloisFramesNs.m, i) - (X (ArtinGaloisFramesNs.s, i) * X (ArtinGaloisFramesNs.b, i) + X (ArtinGaloisFramesNs.t, i) * X (ArtinGaloisFramesNs.a, i)) := by
  have : rel r 5 = X ArtinGaloisFramesNs.m - (X ArtinGaloisFramesNs.s * X ArtinGaloisFramesNs.b + X ArtinGaloisFramesNs.t * X ArtinGaloisFramesNs.a) := rfl
  simp [mvpolyPolyDef_1310, this]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1278 (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (Q₁ Q₂ : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K)
    (hsum : mvpolyPolyMvpolyDef_162 K d r h i * Q₁ + X (ArtinGaloisFramesNs.c, i) ^ G * Q₂ = X (ArtinGaloisFramesNs.c, i) ^ δ * mvpolyPolyDef_714 K r i ^ G) :
    X (ArtinGaloisFramesNs.c, i) ^ δ * X (ArtinGaloisFramesNs.m, i) ^ G = mvpolyPolyMvpolyDef_162 K d r h i * Q₁ + X (ArtinGaloisFramesNs.c, i) ^ G * Q₂ +
      mvpolyPolyDef_1310 K d r 4 i * (-(X (ArtinGaloisFramesNs.c, i) ^ δ * (X (ArtinGaloisFramesNs.s, i) * IsMvpolyPolyTotDegLePred6 K r i G))) +
      mvpolyPolyDef_1310 K d r 5 i * (X (ArtinGaloisFramesNs.c, i) ^ δ * IsMvpolyPolyTotDegLePred6 K r i G) := by
  have hg : IsMvpolyPolyTotDegLePred6 K r i G * (X (ArtinGaloisFramesNs.m, i) - mvpolyPolyDef_714 K r i) = X (ArtinGaloisFramesNs.m, i) ^ G - mvpolyPolyDef_714 K r i ^ G :=
    geom_sum₂_mul _ _ _
  rw [polynomial_rings_eq_lem_3024, polynomial_rings_eq_lem_786]
  unfold mvpolyPolyDef_714 at hsum hg
  linear_combination (-1 : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K) * hsum - X (ArtinGaloisFramesNs.c, i) ^ δ * hg

theorem mvpoly_poly_tot_deg_le_lem_120 (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      mvpolyPolyMvpolyDef_162 K d r h i * Q₁ + X (ArtinGaloisFramesNs.c, i) ^ G * Q₂ = X (ArtinGaloisFramesNs.c, i) ^ δ * mvpolyPolyDef_714 K r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 0 ^ k * (X 1 - X 0) ^ (G - k)) = mvpolyPolyMvpolyDef_348 h * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 0 ^ k * (X 1 - X 0) ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) k).mul
          (((isHomogeneous_X K (1 : Fin 2)).sub (isHomogeneous_X K 0)).pow (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := mvpoly_poly_eq_lem_1514 (mvpoly_poly_ne_zero_lem_166 h0) (polynomial_rings_prop_of_mvpoly_poly_lem_438 hh) hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), mvpolyPolyDef_520 K r i G k * rename (mvpolyPolyDef_360 r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), mvpolyPolyDef_520 K r i G k * rename (mvpolyPolyDef_360 r i) (q₂ k), ?_, ?_, ?_⟩
  · refine tot_deg_sum_le_of_mvpoly_poly_lem_4 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (tot_deg_le_lem_218 K r i hk')
      ((totalDegree_rename_le _ _).trans (tot_deg_le_of_mvpoly_poly_lem_150 (h₁ k)))).trans (by omega))
  · refine tot_deg_sum_le_of_mvpoly_poly_lem_4 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (tot_deg_le_lem_218 K r i hk')
      ((totalDegree_rename_le _ _).trans (tot_deg_le_of_mvpoly_poly_lem_150 (h₂ k)))).trans (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, mvpolyPolyDef_714, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have mvpolyPolyDef_862 := congrArg (rename (mvpolyPolyDef_360 r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have linear_recurrence_eq_lem_96 : mvpolyPolyDef_360 r i 0 = (ArtinGaloisFramesNs.a, i) := rfl
    have f1 : mvpolyPolyDef_360 r i 1 = (ArtinGaloisFramesNs.c, i) := rfl
    simp only [map_mul, map_add, map_pow, map_sub, rename_X, polynomial_rings_eq_of_mvpoly_poly_lem_728, linear_recurrence_eq_lem_96, f1] at mvpolyPolyDef_862
    unfold mvpolyPolyDef_520
    simp only [mul_pow]
    linear_combination (-(X (ArtinGaloisFramesNs.t, i) ^ k * X (ArtinGaloisFramesNs.s, i) ^ (G - k) *
      (G.choose k : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K))) * mvpolyPolyDef_862

theorem IsWittSubspaceLtPred : PolynomialRingsNs166 := by
  intro K _ d r h δ G i h0 hh
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := mvpoly_poly_tot_deg_le_lem_120 (r := r) h δ G i h0 hh
  refine ⟨Q₁, Q₂, -(X (ArtinGaloisFramesNs.c, i) ^ δ * (X (ArtinGaloisFramesNs.s, i) * IsMvpolyPolyTotDegLePred6 K r i G)), X (ArtinGaloisFramesNs.c, i) ^ δ * IsMvpolyPolyTotDegLePred6 K r i G,
    hQ₁, hQ₂.trans (by omega), ?_, ?_, polynomial_rings_eq_of_mvpoly_poly_lem_1278 h δ G i Q₁ Q₂ hsum⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (ArtinGaloisFramesNs.c, i) ^ δ : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K) (X (ArtinGaloisFramesNs.s, i) * IsMvpolyPolyTotDegLePred6 K r i G)
    have := tot_deg_le_lem_174 K r i G
    simp only [totalDegree_X_pow] at *
    omega
  · have := totalDegree_mul (X (ArtinGaloisFramesNs.c, i) ^ δ : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K) (IsMvpolyPolyTotDegLePred6 K r i G)
    have := tot_deg_le_lem_100 K r i G
    simp only [totalDegree_X_pow] at *
    omega

end h_step_hyp_58710

end Arithmetic2.A
