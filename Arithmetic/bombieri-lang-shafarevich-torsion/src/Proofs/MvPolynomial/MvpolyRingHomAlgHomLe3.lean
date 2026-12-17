module

public import Proofs.WittVector.WittMvpolyPrime14
import Proofs.MvPolynomial.MvpolyAlgHomFinsetEqZero2

public section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477
open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845 (mvpoly_eq_lem_134)

namespace AuxNs629

variable {K : Type} [Field K] {d r : ℕ}

theorem mvpoly_le_lem_90 {σ : Type} {φ : MvPolynomial σ K} {n : ℕ}
    (hφ : φ.IsHomogeneous n) : φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (hφ.totalDegree h0).le

theorem mvpoly_sum_le_of_finset_lem_5 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (hf : ∀ j ∈ s, (f j).totalDegree ≤ n) : (∑ j ∈ s, f j).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le hf)

theorem mvpoly_eq_zero_lem_5 {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _

def auxDef_2471 (r : ℕ) (i : Fin d) : Fin 2 → AuxNs4792 r × Fin d := ![(AuxNs4792.aux_decl_84, i), (AuxNs4792.aux_sym_1845, i)]

def aux_sym_6942 (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K := rename (Equiv.swap (0 : Fin 2) 1) h

theorem ne_zero_of_mvpoly_lem_19 {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : aux_sym_6942 h ≠ 0 := by
  intro e
  apply h0
  exact rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective (by rw [map_zero]; exact e)

theorem of_mvpoly_lem_399 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (aux_sym_6942 h).IsHomogeneous δ :=
  hh.rename_isHomogeneous

theorem eq_of_mvpoly_lem_6 (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (auxDef_2471 r i) (aux_sym_6942 (h i)) = aux_sym_4367 K d r h i := by
  have e : (rename (auxDef_2471 r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp
      (rename (Equiv.swap (0 : Fin 2) 1)) = aeval ![X (AuxNs4792.aux_sym_1845, i), X (AuxNs4792.aux_decl_84, i)] :=
    algHom_ext fun j => by fin_cases j <;> simp [auxDef_2471]
  exact DFunLike.congr_fun e (h i)

def aux_sym_2463 (r : ℕ) (i : Fin d) : MvPolynomial (AuxNs4792 r × Fin d) K :=
  X (AuxNs4792.aux_sym_1180, i) * X (AuxNs4792.aux_sym_1845, i) + X (AuxNs4792.aux_sym_2686, i) * X (AuxNs4792.aux_decl_84, i)

def mvpolyDef_112 (r : ℕ) (i : Fin d) (G k : ℕ) : MvPolynomial (AuxNs4792 r × Fin d) K :=
  X (AuxNs4792.aux_sym_1180, i) ^ k * X (AuxNs4792.aux_sym_2686, i) ^ (G - k) * (G.choose k : MvPolynomial (AuxNs4792 r × Fin d) K)

def mvpolyFinsetSumDef_9 (r : ℕ) (i : Fin d) (c : K) (G : ℕ) : MvPolynomial (AuxNs4792 r × Fin d) K :=
  ∑ j ∈ Finset.range G, aux_sym_2463 r i ^ j * C c ^ (G - 1 - j)

theorem mvpoly_le_lem_70 (i : Fin d) :
    (aux_sym_2463 (K := K) r i).totalDegree ≤ 2 := by
  unfold aux_sym_2463
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
    refine (totalDegree_mul _ _).trans ?_ <;> simp

theorem mvpoly_le_lem_212 (i : Fin d) {G k : ℕ} (hk : k ≤ G) :
    (mvpolyDef_112 (K := K) r i G k).totalDegree ≤ G := by
  unfold mvpolyDef_112
  have h1 := totalDegree_mul (X (AuxNs4792.aux_sym_1180, i) ^ k * X (AuxNs4792.aux_sym_2686, i) ^ (G - k) :
    MvPolynomial (AuxNs4792 r × Fin d) K) (G.choose k : MvPolynomial (AuxNs4792 r × Fin d) K)
  have h2 := totalDegree_mul (X (AuxNs4792.aux_sym_1180, i) ^ k : MvPolynomial (AuxNs4792 r × Fin d) K)
    (X (AuxNs4792.aux_sym_2686, i) ^ (G - k))
  rw [mvpoly_eq_zero_lem_5] at h1
  simp only [totalDegree_X_pow] at h2
  omega

theorem mvpoly_le_lem_304 (i : Fin d) (c : K) (G : ℕ) :
    (mvpolyFinsetSumDef_9 r i c G).totalDegree ≤ 2 * G := by
  refine mvpoly_sum_le_of_finset_lem_5 _ _ _ fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have h1 := totalDegree_mul (aux_sym_2463 (K := K) r i ^ j) (C c ^ (G - 1 - j))
  have h2 := totalDegree_pow (aux_sym_2463 (K := K) r i) j
  have h3 := Nat.mul_le_mul_left j (mvpoly_le_lem_70 (K := K) (r := r) i)
  have h4 : (C c ^ (G - 1 - j) : MvPolynomial (AuxNs4792 r × Fin d) K).totalDegree = 0 := by
    rw [← map_pow, totalDegree_C]
  omega

theorem mvpoly_le_lem_122 (h : Fin d → MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (h0 : h i ≠ 0)
    (hh : (h i).IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (AuxNs4792 r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      aux_sym_4367 K d r h i * Q₁ + X (AuxNs4792.aux_sym_1845, i) ^ G * Q₂ =
        X (AuxNs4792.aux_sym_1845, i) ^ δ * aux_sym_2463 r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 1 ^ k * X 0 ^ (G - k)) = aux_sym_6942 (h i) * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 1 ^ k * X 0 ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (1 : Fin 2) k).mul (isHomogeneous_X_pow (R := K) (0 : Fin 2) (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := mvpoly_eq_lem_134 (ne_zero_of_mvpoly_lem_19 h0) (of_mvpoly_lem_399 hh) hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), mvpolyDef_112 r i G k * rename (auxDef_2471 r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), mvpolyDef_112 r i G k * rename (auxDef_2471 r i) (q₂ k), ?_, ?_, ?_⟩
  · refine mvpoly_sum_le_of_finset_lem_5 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvpoly_le_lem_212 i hk')
      ((totalDegree_rename_le _ _).trans (mvpoly_le_lem_90 (h₁ k)))).trans (by omega))
  · refine mvpoly_sum_le_of_finset_lem_5 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvpoly_le_lem_212 i hk')
      ((totalDegree_rename_le _ _).trans (mvpoly_le_lem_90 (h₂ k)))).trans (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, aux_sym_2463, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have aux_sym_6527 := congrArg (rename (auxDef_2471 r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have aux_sym_1305 : auxDef_2471 r i 0 = (AuxNs4792.aux_decl_84, i) := rfl
    have f1 : auxDef_2471 r i 1 = (AuxNs4792.aux_sym_1845, i) := rfl
    simp only [map_mul, map_add, map_pow, rename_X, eq_of_mvpoly_lem_6, aux_sym_1305, f1] at aux_sym_6527
    unfold mvpolyDef_112
    simp only [mul_pow]
    linear_combination (-(X (AuxNs4792.aux_sym_1180, i) ^ k * X (AuxNs4792.aux_sym_2686, i) ^ (G - k) *
      (G.choose k : MvPolynomial (AuxNs4792 r × Fin d) K))) * aux_sym_6527

end AuxNs629

open AuxNs629 in
theorem aux_lem_7237 : AuxNs629 := by
  intro K _ d r h δ G c i h0 hh _
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := mvpoly_le_lem_122 (r := r) h (δ i) G i h0 hh
  refine ⟨Q₁, Q₂, -(X (AuxNs4792.aux_sym_1845, i) ^ δ i * mvpolyFinsetSumDef_9 r i c G), hQ₁, hQ₂, ?_, ?_⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (AuxNs4792.aux_sym_1845, i) ^ δ i : MvPolynomial (AuxNs4792 r × Fin d) K)
      (mvpolyFinsetSumDef_9 r i c G)
    have := mvpoly_le_lem_304 (r := r) i c G
    simp only [totalDegree_X_pow] at *
    omega
  · have hg : mvpolyFinsetSumDef_9 r i c G * (aux_sym_2463 r i - C c) = aux_sym_2463 r i ^ G - C c ^ G :=
      geom_sum₂_mul _ _ _
    have hb : mvpolyDef_27 K d r c i = aux_sym_2463 r i - C c := rfl
    rw [hb]
    linear_combination (-1 : MvPolynomial (AuxNs4792 r × Fin d) K) * hsum + X (AuxNs4792.aux_sym_1845, i) ^ δ i * hg

end aux_sym_5167.AuxNs477.aux_sym_9507
