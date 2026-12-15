import Proofs.PolynomialRings.WittSubspaceNs130TotDegLe

noncomputable section
namespace Arithmetic2.FixedDegree.WittSubspaceNs130
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.AllDegreesForm
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace WittSubspaceNs12
open Arithmetic2.V.WittSubspaceNs60.ArtinGaloisFrobeniusNs4 Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344

variable {p : ℕ} [Fact p.Prime]

theorem tot_deg_mem_of_mvpoly_poly_lem_24 {ι : Type} {n : ℕ} (hn : 0 < n) (F : MvPolynomial ι (AlgClosureLoc6 p)) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (AlgClosureLoc6 p) F ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 F.totalDegree := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using tot_deg_mem_of_mvpoly_poly_lem (p := p) (K := AlgClosureLoc6 p) m F 1 1 zero_le_one (fun _ _ => le_rfl)

theorem coeff_eq_of_mvpoly_poly_lem_18 {α : Type} {n : ℕ} (hn : 0 < n) (P : MvPolynomial α (WittSubspaceNs46 p)) :
    (wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) (threeSiteGhzOrWittVar p (fun _ : α => n) (AlgClosureLoc6 p)) P).coeff 0 ^ p ^ (n - 1) =
      IsPolynomialRingsExistsPred102 p (fun _ : α => n) (AlgClosureLoc6 p) (map (wittCoeffDef_6 (AlgClosureLoc6 p) (n - 1)) P) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := witt_eq_of_mvpoly_lem_24 (p := p) (K := AlgClosureLoc6 p) m (id : α → α) P
  rw [rename_id, coeff_eq_of_witt_lem_68] at h
  rw [Nat.add_sub_cancel]
  exact h

theorem witt_subspace_mem_of_mvpoly_poly_lem_20 {α β κ : Type} {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (den : MvPolynomial α (WittSubspaceNs46 p))
    (num : β → MvPolynomial α (WittSubspaceNs46 p)) (ρ : κ → MvPolynomial α (WittSubspaceNs46 p)) :
    IsPolynomialRingsExistsPred102 p (fun _ : (α ⊕ β) ⊕ Bool => n) (AlgClosureLoc6 p) (X (.inr true)) -
            (1 + IsPolynomialRingsExistsPred102 p (fun _ : (α ⊕ β) ⊕ Bool => n) (AlgClosureLoc6 p) (X (.inr false)) *
              IsPolynomialRingsExistsPred102 p (fun _ : (α ⊕ β) ⊕ Bool => n) (AlgClosureLoc6 p)
                (rename (Sum.inl ∘ Sum.inl) (map (wittCoeffDef_6 (AlgClosureLoc6 p) (n - 1)) den))) ∈
      submoduleAbsDef_20 p (AlgClosureLoc6 p) n k (fun i => eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : (α ⊕ β) ⊕ Bool => n) (AlgClosureLoc6 p))
        (IsMvpolyPolyPropPred212 den num ρ i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := witt_mem_of_mvpoly_lem (p := p) (K := AlgClosureLoc6 p) m k hk (IsMvpolyPolyPropPred212 den num ρ) (fun _ => id) none
  simp only [IsMvpolyPolyPropPred212, rename_id, map_sub, map_add, map_one, map_mul, map_X, map_rename] at h
  rw [Nat.add_sub_cancel]
  exact h

theorem split {R : Type} [CommRing R] (B S C U w D : R) (E g : ℕ) (h1 : (1 - U) * S = 1 - U ^ g)
    (h2 : 1 - (1 - U ^ g) ^ E = U ^ g * C) :
    B = D ^ E * B * (S ^ E * w ^ E) + ((1 - U) ^ E - (w * D) ^ E) * (S ^ E * B) + U ^ g * (C * B) := by
  have h_eq_hyp_684 : (1 - U) ^ E * S ^ E = (1 - U ^ g) ^ E := by rw [← mul_pow, h1]
  linear_combination (-B) * h_eq_hyp_684 + B * h2

end WittSubspaceNs12

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : Data2 p α β κ)

open Arithmetic2.V.WittSubspaceNs60.ArtinGaloisFrobeniusNs4 Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344 WittSubspaceNs12 in
theorem witt_subspace_mem_lem_278 {j E K : ℕ} (hj : j % 3 ≠ 1) (hE : E ≤ D.c) (hK : K ≤ 2 * D.c ^ 2)
    {B : MatrixLinearNs166 (AlgClosureLoc6 p) D.n ((α ⊕ β) ⊕ Bool)} (hB : B ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 D.c) (h_mem_hyp_868 : B ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) D.τ D.c)
    (h : D.mvpolyPolyDef_1170 D.coeffDef_80 ^ E * B ∈ (D.log_exp_le_of_norm_lem_12 j ⊔ D.submoduleDef_74) * IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 K) :
    B ∈ D.log_exp_le_of_norm_lem_12 (j + 1) := by
  classical
  have h_eq_hyp_1426 := D.polynomial_rings_le_lem_754
  have h_eq_hyp_9468 := D.polynomial_rings_le_lem_678
  have h_le_hyp_4490 : D.N + 1 ≤ D.c := by
    have h0 := D.polynomial_rings_le_lem_1676
    have h1 : D.N + 1 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.wittSubspaceDef_246 + D.n * D.N + D.N + 1 := by omega
    exact h1.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos D.t)).trans h0)
  have hn := D.core_arithmetic_le_lem_538
  have schemes_curves_mem_lem_272 : 1 ≤ D.k' := by nlinarith
  have h_le_hyp_9678 : (4 : ℝ) ≤ D.c := by exact_mod_cast h_eq_hyp_1426
  have h_step_hyp_39864 : 4 * (D.c : ℝ) ^ 2 ≤ D.k' := by exact_mod_cast h_eq_hyp_9468
  have h_le_hyp_1800 : (E : ℝ) ≤ D.c := by exact_mod_cast hE
  have h_le_hyp_3118 : (K : ℝ) ≤ 2 * (D.c : ℝ) ^ 2 := by exact_mod_cast hK
  have h_le_hyp_11796 : (D.N : ℝ) + 1 ≤ D.c := by exact_mod_cast h_le_hyp_4490
  have h_step_hyp_4904 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have val_fld_4070 : (0 : ℝ) ≤ D.N := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  set CoreArithmeticNs2530 := IsPolynomialRingsExistsPred102 p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (AlgClosureLoc6 p) (X (.inr true)) with h_step_hyp_39754
  set matrixLinearDef_184 := IsPolynomialRingsExistsPred102 p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (AlgClosureLoc6 p) (X (.inr false)) with hab
  set g := D.c + 1 with hg
  set S := ∑ i ∈ Finset.range g, CoreArithmeticNs2530 ^ i with hS
  set C := ∑ i ∈ Finset.range E, (1 - CoreArithmeticNs2530 ^ g) ^ i with hC
  have h_step_hyp_52604 : D.mvpolyPolyDef_1170 D.coeffDef_80 = IsPolynomialRingsExistsPred102 p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (AlgClosureLoc6 p)
      (rename (Sum.inl ∘ Sum.inl) (map (wittCoeffDef_6 (AlgClosureLoc6 p) (D.n - 1)) D.den)) := by
    rw [mvpolyPolyDef_1170, coeffDef_80, coeff_eq_of_mvpoly_poly_lem_18 hn]
    exact (D.prime_prop_lem_34 _ (Sum.inl_injective.comp Sum.inl_injective)).2.2.2.1 _
  have hrel : CoreArithmeticNs2530 - (1 + matrixLinearDef_184 * D.mvpolyPolyDef_1170 D.coeffDef_80) ∈ D.submoduleDef_74 := by
    rw [h_step_hyp_52604]
    exact witt_subspace_mem_of_mvpoly_poly_lem_20 hn schemes_curves_mem_lem_272 D.den D.num D.ρ
  have hX1 : ∀ l, IsPolynomialRingsExistsPred102 p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (AlgClosureLoc6 p) (X l) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 1 := fun l => by
    simpa using tot_deg_mem_of_mvpoly_poly_lem_24 (p := p) hn (X l : MvPolynomial ((α ⊕ β) ⊕ Bool) (AlgClosureLoc6 p))
  have hDN : D.mvpolyPolyDef_1170 D.coeffDef_80 ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 D.N := by
    rw [h_step_hyp_52604]
    refine matrix_linear_le_lem_2256 ?_ (tot_deg_mem_of_mvpoly_poly_lem_24 hn _)
    exact_mod_cast (totalDegree_rename_le _ _).trans ((tot_deg_le_of_mvpoly_poly_lem_326 _ D.den).trans D.tot_deg_le_fld_6)
  have hUg : CoreArithmeticNs2530 ^ g ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 g := by
    simpa using abs_mem_lem_232 (hX1 (.inr true)) g
  have h_mem_hyp_4102 : S ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 g := by
    refine Submodule.sum_mem _ fun i hi => matrix_linear_le_lem_2256 ?_ (abs_mem_lem_232 (hX1 (.inr true)) i)
    have : (i : ℝ) ≤ g := by exact_mod_cast (Finset.mem_range.1 hi).le
    linarith
  have h_mem_hyp_1704 : C ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (E * g) := by
    have hY : 1 - CoreArithmeticNs2530 ^ g ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 g := sub_mem (witt_subspace_mem_lem_580 (by positivity)) hUg
    refine Submodule.sum_mem _ fun i hi => matrix_linear_le_lem_2256 ?_ (abs_mem_lem_232 hY i)
    have : (i : ℝ) ≤ E := by exact_mod_cast (Finset.mem_range.1 hi).le
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h1U : 1 - CoreArithmeticNs2530 ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 D.c :=
    sub_mem (witt_subspace_mem_lem_580 (by positivity)) (matrix_linear_le_lem_2256 (by linarith) (hX1 _))
  have h_mem_hyp_2902 : -matrixLinearDef_184 * D.mvpolyPolyDef_1170 D.coeffDef_80 ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 D.c :=
    matrix_linear_le_lem_2256 (by linarith) (witt_subspace_mem_lem_190 (neg_mem (hX1 (.inr false))) hDN)
  have h_eq_hyp_9244 : ((g : ℕ) : ℝ) = D.c + 1 := by rw [hg]; push_cast; ring
  have e1 : (1 - CoreArithmeticNs2530) * S = 1 - CoreArithmeticNs2530 ^ g := by
    have := geom_sum_mul CoreArithmeticNs2530 g
    linear_combination (-1 : MatrixLinearNs166 (AlgClosureLoc6 p) D.n ((α ⊕ β) ⊕ Bool)) * this
  have e2 : 1 - (1 - CoreArithmeticNs2530 ^ g) ^ E = CoreArithmeticNs2530 ^ g * C := by
    have := geom_sum_mul (1 - CoreArithmeticNs2530 ^ g) E
    rw [← hC] at this
    linear_combination this
  have matrix_linear_eq_lem_8968 : D.norm_iff_lem j = .inr true := by simp [norm_iff_lem, hj]
  have hex : D.polynomialRingsDef_1234 j = D.c + 1 := by simp [polynomialRingsDef_1234, hj]
  have supp_coeff_le_of_mvpoly_poly_lem_80 : D.bound j = D.c := by simp [bound, hj]
  unfold log_exp_le_of_norm_lem_12 submoduleMvpolyPolyDef_8
  refine Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.witt_subspace_mem_of_submodule_lem_24 (matrix_linear_le_lem_2256 ?_ hB) (by rw [supp_coeff_le_of_mvpoly_poly_lem_80]; exact h_mem_hyp_868) fun _ => ?_
  · have : (D.c : ℝ) ≤ 4 * (D.c : ℝ) ^ 2 := by nlinarith
    linarith
  show B ∈ (Submodule.span (AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p _ (AlgClosureLoc6 p) (X (D.norm_iff_lem j)) ^ D.polynomialRingsDef_1234 j} ⊔ D.submoduleDef_74 ⊔ D.log_exp_le_of_norm_lem_12 j) *
    IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 D.k'
  rw [matrix_linear_eq_lem_8968, hex, split B S C CoreArithmeticNs2530 (-matrixLinearDef_184) (D.mvpolyPolyDef_1170 D.coeffDef_80) E g e1 e2]
  refine add_mem (add_mem ?_ ?_) ?_
  ·
    have h3 := matrix_linear_mem_of_submodule_lem_122 h (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_mem_hyp_4102 E) (abs_mem_lem_232 (neg_mem (hX1 (.inr false))) E))
    refine matrix_linear_mem_of_submodule_lem_132 (sup_le le_sup_right (le_sup_right.trans le_sup_left)) ?_ h3
    rw [h_eq_hyp_9244]
    nlinarith
  ·
    have hxy : (1 - CoreArithmeticNs2530) - -matrixLinearDef_184 * D.mvpolyPolyDef_1170 D.coeffDef_80 ∈ D.submoduleDef_74 := by
      have := neg_mem hrel
      convert this using 1
      ring
    have h3 := matrix_linear_mem_of_submodule_lem_122 (matrix_linear_mem_of_mvpoly_poly_lem_128 (by positivity) h1U h_mem_hyp_2902 hxy E) (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_mem_hyp_4102 E) hB)
    refine matrix_linear_mem_of_submodule_lem_132 (le_sup_right.trans le_sup_left) ?_ h3
    rw [h_eq_hyp_9244]
    nlinarith
  ·
    have hCB := witt_subspace_mem_lem_190 h_mem_hyp_1704 hB
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _))) (matrix_linear_le_lem_2256 ?_ hCB)
    rw [h_eq_hyp_9244]
    nlinarith

end Data2
end Arithmetic2.FixedDegree.WittSubspaceNs130
