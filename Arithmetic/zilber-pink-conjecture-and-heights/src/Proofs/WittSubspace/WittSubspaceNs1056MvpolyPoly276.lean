import Proofs.WittSubspace.WittSubspaceNs1056WittSubspaceNs170
import Proofs.WittSubspace.WittSubspaceNs1056DegreesMvpolyPoly212

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (primeDef_86)
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.WittSubspaceNs572 (WittSubspaceStruct224 suppMvpolyPolyDef wittMvpolyPolyDef_62 IsWittMvpolyPolyLtPred6 IsWittMvpolyPolyLtPred14 wittMvpolyPolyDef_4 coeffProdDef witt_subspace_prop_of_witt_lem_34
  matrix_linear_eq_of_prime_lem_70 witt_subspace_eq_lem_1150 witt_subspace_mem_lem_394 sum_prod_mem_lem_142 witt_subspace_mem_of_coeff_lem_10)

namespace WittSubspaceNs572

section mvpolyPolyDef_276
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)}
  {w : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))} {c' : WittVector p K} {j₀ : Fin 5}

variable (p K m) in
def mvpolyPolyDef_276 (r : ℕ) (ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)) (w : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) :
    MvPolynomial (WittSubspaceStruct224 m) K →ₐ[K] CoreArithmeticNs16 K (matrixLinearDef_134 r m) :=
  aeval (Sum.elim (fun v => (matrixLinearDef_780 p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

theorem witt_mvpoly_poly_eq_lem_2 (l : Fin 2) :
    WittVector.truncate (m + 1)
        (ArtinGaloisNs1088.map (mvpolyPolyDef_276 p K m r ρ w : MvPolynomial (WittSubspaceStruct224 m) K →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m)) (wittMvpolyPolyDef_4 p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * matrixLinearDef_780 p K r m ρ j₀ * w] : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) l) := by
  fin_cases l
  · simp [ArtinGaloisNs1088.map, wittMvpolyPolyDef_4]
  · show WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C c' * IsWittMvpolyPolyLtPred6 p K m j₀ * IsWittMvpolyPolyLtPred14 p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * matrixLinearDef_780 p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine WittJetPolynomials.witt_coeff_iff_lem_8.2 fun j hj => ?_
    · simp [mvpolyPolyDef_276]
    · simp only [IsWittMvpolyPolyLtPred6, mvpolyPolyDef_276, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [IsWittMvpolyPolyLtPred14, mvpolyPolyDef_276, hj]

theorem witt_eq_lem_148 (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    ev K (primeDef_54 2 (m + 1)) (![0, WittVector.map C c' * matrixLinearDef_780 p K r m ρ j₀ * w] : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_134 r m)))
        (monomial I 1) =
      mvpolyPolyDef_276 p K m r ρ w (ev K (primeDef_54 2 (m + 1)) (wittMvpolyPolyDef_4 p K m c' j₀) (monomial I 1)) := by
  rw [witt_eq_lem_238, combinatorics_graph_eq_of_supp_zmod_lem_2 (fun l => (witt_mvpoly_poly_eq_lem_2 l).symm)]

theorem coeff_prop_of_prod_lem (d : WittSubspaceStruct224 m →₀ ℕ) :
    mvpolyPolyDef_276 p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (matrixLinearDef_780 p K r m ρ) (monomial (coeffProdDef d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [mvpolyPolyDef_276, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [coeffProdDef]

theorem coeff_mem_of_prod_lem {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (Γ * p ^ j / p ^ m))
    (d : WittSubspaceStruct224 m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (Γ * ((Finsupp.weight (wittMvpolyPolyDef_62 p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine witt_subspace_mem_lem_394 (le_of_eq ?_)
    (sum_prod_mem_lem_142 Finset.univ _ _ fun j _ => abs_mem_lem_232 (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [wittMvpolyPolyDef_62, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end mvpolyPolyDef_276

section norm_sum_exists_of_diff_on_diff_lem
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m k : ℕ}
  {ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)} {w : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))} {c' : WittVector p K}
  {j₀ : Fin 5}

theorem witt_subspace_mem_lem_626 {d : WittSubspaceStruct224 m →₀ ℕ} (h1 : 1 ≤ deg_ne_lem p 1 (coeffProdDef d)) (hk : deg_ne_lem p 1 (coeffProdDef d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (matrixLinearDef_780 p K r m ρ) (monomial (coeffProdDef d) 1) ∈ submoduleDef_232 p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

theorem witt_prop_of_coeff_lem {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (Γ * p ^ j / p ^ m)) (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1)))
    (h1 : 1 ≤ deg_ne_lem p 1 I) (hID : deg_ne_lem p 1 I ≤ D') (hD' : D' ≤ k) {Q : CoreArithmeticNs16 K (matrixLinearDef_134 r m)}
    (hQ : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (Λ * (D' - deg_ne_lem p 1 I))) :
    Q * ev K (primeDef_54 2 (m + 1))
        (![0, WittVector.map C c' * matrixLinearDef_780 p K r m ρ j₀ * w] : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) (monomial I 1) ∈
      submoduleDef_232 p K r m k ρ * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 ((Λ + Γ) * D') := by
  have hrel := witt_subspace_prop_of_witt_lem_34 (K := K) (w := suppMvpolyPolyDef p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have h_eq_hyp_4600 := witt_subspace_prop_of_witt_lem_34 (K := K) (w := wittMvpolyPolyDef_62 p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [witt_eq_lem_148, (ev K (primeDef_54 2 (m + 1)) (wittMvpolyPolyDef_4 p K m c' j₀) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (primeDef_54 2 (m + 1)) (wittMvpolyPolyDef_4 p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (primeDef_54 2 (m + 1)) (wittMvpolyPolyDef_4 p K m c' j₀) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 (coeffProdDef d) = deg_ne_lem p 1 I := by rw [witt_subspace_eq_lem_1150, matrix_linear_eq_of_prime_lem_70 hrel I hd]
  have h_eq_hyp_6536 := coeff_mem_of_prod_lem hw d
  rw [matrix_linear_eq_of_prime_lem_70 h_eq_hyp_4600 I hd] at h_eq_hyp_6536
  rw [hm, map_smul, coeff_prop_of_prod_lem, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (matrixLinearDef_780 p K r m ρ) (monomial (coeffProdDef d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (matrixLinearDef_780 p K r m ρ) (monomial (coeffProdDef d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul (witt_subspace_mem_lem_626 (IsPolyCoeffNatDegLePred6 ▸ h1) (IsPolyCoeffNatDegLePred6 ▸ hID.trans hD'))
    (witt_subspace_mem_lem_394 ?_ (witt_subspace_mem_lem_190 h_eq_hyp_6536 hQ)))
  nlinarith [witt_subspace_le_lem_98 (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end norm_sum_exists_of_diff_on_diff_lem

end WittSubspaceNs572

open WittSubspaceNs572 in
theorem submodule_le_lem_30 : WittSubspaceNs572 := by
  intro p _ K _ r m k ρ j₀ c' P x w D' Λ Γ hP hD' hΛ hΓ hx hw
  rw [deriv_sum_eq_of_mvpoly_poly_lem_4 x _ P (subset_refl _), primeDef_86,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => deg_ne_lem p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ deg_ne_lem p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : deg_ne_lem p 1 I ≤ D'
  · exact witt_prop_of_coeff_lem hΛ hΓ hw I h1 hID hD'
      (witt_subspace_mem_of_coeff_lem_10 (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (witt_subspace_mem_lem_516 I hP))
  · have witt_subspace_eq_zero_lem_174 : D p K I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : deg_ne_lem p 1 a ≤ D' - deg_ne_lem p 1 I := witt_subspace_mem_lem_516 I hP ha
      rw [not_le] at hID
      linarith [witt_subspace_le_lem_98 (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [witt_subspace_eq_zero_lem_174, map_zero, zero_mul]
    exact zero_mem _

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
