import Proofs.CoreArithmetic.WittSubspaceNs1058
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Proofs.WittSubspace.WittSubspaceNs1048Prime54
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54

noncomputable section
namespace ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
open Arithmetic2
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

namespace WittSubspaceNs1188

variable {K : Type} [Field K] {m : ℕ}

def polynomialRingsDef_672 {m : ℕ} (v : Fin 3) (w : ConvexMeasureNs106 (primeDef_54 2 (m + 1))) : ConvexMeasureNs106 fun _ : Fin 3 => m + 1 :=
  ⟨(v, w.1.2), w.2⟩

def primeDef_206 (m : ℕ) (j : Fin 2) (v : Fin 3) : CoreArithmeticNs16 K (primeDef_54 2 (m + 1)) →ₐ[K] CoreArithmeticNs16 K fun _ :
    Fin 3 => m + 1 :=
  aeval fun w => if w.1.1 = j then X (polynomialRingsDef_672 v w) else 0

theorem supp_zmod_mem_lem {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra K S] (j : Fin 2)
    (v : Fin 3) (y : ArtinGaloisNs1088 p (Fin 3) S)
    (Q : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) :
    ev K (primeDef_54 2 (m + 1)) (Pi.single j (y v) : ArtinGaloisNs1088 p (Fin 2) S) Q =
      ev K (fun _ : Fin 3 => m + 1) y (primeDef_206 m j v Q) := by
  have h : (ev K (primeDef_54 2 (m + 1)) (Pi.single j (y v) : ArtinGaloisNs1088 p (Fin 2) S)) =
      (ev K (fun _ : Fin 3 => m + 1) y).comp (primeDef_206 m j v) := by
    refine algHom_ext fun w => ?_
    rw [AlgHom.comp_apply, ideal_eq_lem_354, primeDef_206, aeval_X, Pi.single_apply]
    by_cases hw : w.1.1 = j
    · simp only [hw, ↓reduceIte, ideal_eq_lem_354]
      rfl
    · simp only [hw, ↓reduceIte, map_zero, WittVector.zero_coeff]
  exact DFunLike.congr_fun h Q

theorem witt_subspace_prop_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (j : Fin 2) (v : Fin 3)
    (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    primeDef_206 (K := K) m j v (monomial I 1) ∈ submoduleAbsDef_16 p (fun _ : Fin 3 => m + 1) K 1 (deg_ne_lem p 1 I) := by
  classical
  induction I using Finsupp.induction with
  | zero =>
    rw [monomial_zero', C_1, map_one, show deg_ne_lem p 1 (0 : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) = 0 from map_zero _]
    simpa using supp_abs_exists_lem_4 (p := p) (ω := (1 : Fin 3 → ℝ)) (γ := 0)
        (Q := (0 : CoreArithmeticNs16 K fun _ : Fin 3 => m + 1))
      (zero_mem _) 0
  | single_add w n I _ hn ih =>
    rw [monomial_single_add, map_mul, map_pow, witt_subspace_le_lem_1044, WittSubspaceNs372.polynomial_rings_eq_lem_1690]
    refine witt_subspace_mem_lem_150 ?_ ih
    rw [primeDef_206, aeval_X]
    split_ifs with hw
    · have h := WittSubspaceNs372.supp_mem_lem_30 (p := p) (K := K) (ω := (1 : Fin 3 → ℝ))
        (polynomialRingsDef_672 v w) n
      have h_step_hyp_42908 : val_iff_lem_160 p (polynomialRingsDef_672 v w) = val_iff_lem_160 p w := rfl
      simpa [h_step_hyp_42908] using h
    · rw [zero_pow hn]
      exact zero_mem _

end WittSubspaceNs1188
open WittSubspaceNs1188

theorem witt_subspace_eq_lem_2168 : IsMatrixLinearEqPred1308 := by
  classical
  intro coreArithmeticDef_1500 IsPolyCoeffNatDegLePred6 p _ K _ r m N G k v e g P hk hP core_arithmetic_eq_lem_15176 hg
  obtain ⟨ψ, h_step_hyp_46422, h_step_hyp_7392, h_step_hyp_47690⟩ := coreArithmeticDef_1500 p K r m v e
  obtain ⟨h_nat_deg_hyp_56, h_le_hyp_6498⟩ := IsPolyCoeffNatDegLePred6 p K r m
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have he : ((((e : ℕ) + 1 : ℕ) : ℝ) + 1) ≤ r + 1 := by
    have := e.isLt
    exact_mod_cast (by omega : (e : ℕ) + 1 + 1 ≤ r + 1)
  have h_le_hyp_14672 : ((r : ℝ) + 2) ^ 3 * (N + 1) ≤ k := by exact_mod_cast hk
  have h_le_hyp_9864 : (N : ℝ) ≤ k := by
    have h : N ≤ k := le_trans (le_trans (Nat.le_succ N)
        (Nat.le_mul_of_pos_left _ (by positivity))) hk
    exact_mod_cast h
  have hbound : ((r : ℝ) ^ 2 + 1) * (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) +
      ((r : ℝ) ^ 2 + 1) * 1 ≤ k := by
    have h1 : ((r : ℝ) ^ 2 + 1) * (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) ≤ ((r : ℝ) ^ 2 + 1) *
        ((r + 1) * N) := by
      gcongr
    nlinarith [mul_nonneg hr hN, mul_nonneg (mul_nonneg hr hr) hN, mul_nonneg (mul_nonneg hr hr) hr]
  have mono : ∀ {Q : CoreArithmeticNs16 K fun _ : MatrixLinearStruct354 r => m + 1} {γ γ' : ℝ}, Q ∈ IsSubmoduleAbsLePred p _ K 1 γ → γ ≤ γ' →
      Q ∈ IsSubmoduleAbsLePred p _ K 1 γ' := fun h hγ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h a ha).trans hγ
  have hI0 : ∀ I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1)), 0 ≤ deg_ne_lem p 1 I := fun I => witt_subspace_le_lem_98
      (fun _ => zero_le_one) I
  rw [h_step_hyp_47690 P, deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ P (subset_refl _)]
  refine Submodule.sum_mem _ fun I _ => ?_
  rw [← witt_eq_lem_238 ψ, supp_zmod_mem_lem (![0, 1, 0] v) v (submoduleDef_218 p K r m)]
  have h_eq_hyp_7458 : D p K I P ∈ IsSubmoduleAbsLePred p _ K 1 N :=
    supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 (witt_subspace_mem_lem_516 I hP) a ha).trans (by linarith [hI0 I])
  have h_mem_hyp_2284 := h_nat_deg_hyp_56 v ((e : ℕ) + 1) N (D p K I P) hN h_eq_hyp_7458
  have h_eq_hyp_9552 := witt_subspace_prop_of_prime_lem_2 (K := K) p (![0, 1, 0] v) v I
  by_cases h1 : 1 ≤ deg_ne_lem p 1 I
  · by_cases hIN : deg_ne_lem p 1 I ≤ N
    · have h_step_hyp_34084 : ev K _ (submoduleDef_218 p K r m) (primeDef_206 m (![0, 1, 0] v) v (monomial I 1)) ∈
          submoduleAbsDef_20 p K (m + 1) k (submoduleDef_218 p K r m) := by
        refine Submodule.mem_map_of_mem (f := (ev K _ (submoduleDef_218 p K r m)).toLinearMap) ⟨?_, ?_⟩
        · exact supp_iff_lem_72.2 fun a ha => (supp_iff_lem_32.1 h_eq_hyp_9552 a ha).symm ▸ h1
        · refine supp_iff_lem_50.2 fun a ha => ?_
          rw [supp_iff_lem_32.1 h_eq_hyp_9552 a ha]
          linarith
      rw [mul_comm (ψ _) _]
      exact Submodule.mul_mem_mul (Submodule.mem_sup_right h_step_hyp_34084)
        (mono (h_step_hyp_7392 _ _ (by positivity) h_mem_hyp_2284) (by nlinarith))
    · have hz : D p K I P = 0 := by
        by_contra coeff_ne_zero_of_val_lem
        obtain ⟨a, ha⟩ := support_nonempty.2 coeff_ne_zero_of_val_lem
        have h2 := supp_iff_lem_50.1 (witt_subspace_mem_lem_516 I hP) a ha
        linarith [hI0 a]
      rw [hz, map_zero, map_zero, zero_mul]
      exact zero_mem _
  · replace h1 := not_le.1 h1
    have hM : ∀ a ∈ (ev K _ (wittSubspaceDef_382 p K m v ((e : ℕ) + 1)) (D p K I P)).support,
        p ^ m * G ≤ a (submoduleDef_8 m) := by
      intro a ha
      have h2 : g - ((((e : ℕ) + 1 : ℕ) : ℝ) + m + 1) * deg_ne_lem p 1 I ≤ (a (submoduleDef_8 m) : ℝ) / (p : ℝ) ^ m :=
        witt_subspace_iff_lem_34.1 core_arithmetic_eq_lem_15176 I ha
      rw [le_div_iff₀ (by positivity)] at h2
      have h3 : (G : ℝ) ≤ g - ((((e : ℕ) + 1 : ℕ) : ℝ) + m + 1) * deg_ne_lem p 1 I := by
        push_cast at hg ⊢
        nlinarith [hI0 I]
      have h4 : ((p ^ m * G : ℕ) : ℝ) ≤ a (submoduleDef_8 m) := by
        push_cast
        nlinarith [pow_pos hp m]
      exact_mod_cast h4
    obtain ⟨R, hR⟩ := WittSubspaceNs372.witt_subspace_dvd_of_mvpoly_poly_lem_2 hM
    have h_deg_hyp_20 : R ∈ IsSubmoduleAbsLePred p _ K 1 (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) := by
      refine supp_iff_lem_50.2 fun b hb => ?_
      have hs : Finsupp.single (submoduleDef_8 m) (p ^ m * G) + b ∈
          (ev K _ (wittSubspaceDef_382 p K m v ((e : ℕ) + 1)) (D p K I P)).support := by
        rw [hR, mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
        exact mem_support_iff.1 hb
      have h5 := supp_iff_lem_50.1 h_mem_hyp_2284 _ hs
      rw [witt_subspace_le_lem_1044] at h5
      linarith [witt_subspace_le_lem_98 (p := p) (dep := primeDef_54 3 (m + 1)) (ω := 1) (fun _ => zero_le_one)
        (Finsupp.single (submoduleDef_8 m) (p ^ m * G))]
    have h_eq_hyp_8844 : ev K _ (submoduleDef_218 p K r m) (primeDef_206 m (![0, 1, 0] v) v (monomial I 1)) ∈
        IsSubmoduleAbsLePred p _ K 1 (((r : ℝ) ^ 2 + 1) * 1) :=
      h_le_hyp_6498 1 _ zero_le_one (supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 h_eq_hyp_9552 a ha).le.trans h1.le)
    have hU : IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearStruct354 r => m + 1) K (X (.inr (.inr (v, e)))) ^ G =
        X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ ^ (p ^ m * G) := by
      rw [pow_mul, IsPolynomialRingsExistsPred102, aeval_X]
      simp [threeSiteGhzOrWittVar, WittVector.coeff_mk]
    rw [hR, map_mul, map_pow, h_step_hyp_46422, ← hU, mul_assoc]
    exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (mono (witt_subspace_mem_lem_190 (h_step_hyp_7392 _ R (by positivity) h_deg_hyp_20) h_eq_hyp_8844) hbound)

end ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
