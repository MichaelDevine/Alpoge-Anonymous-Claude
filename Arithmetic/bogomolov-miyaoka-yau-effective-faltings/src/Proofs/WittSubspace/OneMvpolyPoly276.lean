import Proofs.WittSubspace.OneWittPrime22
import Proofs.WittSubspace.WittSubspaceNs1056DegreesMvpolyPoly212

noncomputable section
namespace Arithmetic2.Flat.One
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm
open Arithmetic2.WittSubspaceNs82
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (primeDef_86)
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.WittSubspaceNs572 (WittSubspaceStruct224 suppMvpolyPolyDef wittMvpolyPolyDef_62 IsWittMvpolyPolyLtPred6 IsWittMvpolyPolyLtPred14 wittMvpolyPolyDef_4 coeffProdDef witt_subspace_prop_of_witt_lem_34
  matrix_linear_eq_of_prime_lem_70 witt_subspace_eq_lem_1150 witt_subspace_mem_lem_394 sum_prod_mem_lem_142 witt_subspace_mem_of_coeff_lem_10)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace WittSubspaceNs228

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {m k : ℕ} {y w : WittVector p (CoreArithmeticNs16 K (wittPrimeDef_22 ι m))}

private def mvpolyPolyDef_276 (y w : WittVector p (CoreArithmeticNs16 K (wittPrimeDef_22 ι m))) : MvPolynomial (WittSubspaceStruct224 m) K →ₐ[K] CoreArithmeticNs16 K (wittPrimeDef_22 ι m) :=
  aeval (Sum.elim (fun v => y.coeff v.1.2) fun j => w.coeff j)

private theorem witt_eq_lem_148 (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    ev K (primeDef_54 2 (m + 1)) (![0, y * w] : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (wittPrimeDef_22 ι m))) (monomial I 1) =
      mvpolyPolyDef_276 y w (ev K (primeDef_54 2 (m + 1)) (wittMvpolyPolyDef_4 p K m 1 0) (monomial I 1)) := by
  rw [witt_eq_lem_238]
  refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => ?_) _
  fin_cases l
  · simp [ArtinGaloisNs1088.map, wittMvpolyPolyDef_4]
  · show WittVector.truncate (m + 1) (y * w) =
      WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C 1 * IsWittMvpolyPolyLtPred6 p K m 0 * IsWittMvpolyPolyLtPred14 p K m))
    rw [map_one, one_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) ?_ ?_ <;> refine (WittJetPolynomials.witt_coeff_iff_lem_8.2 fun j hj => ?_).symm
    · simp only [IsWittMvpolyPolyLtPred6, mvpolyPolyDef_276, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [IsWittMvpolyPolyLtPred14, mvpolyPolyDef_276, hj]

private theorem coeff_prop_of_prod_lem (d : WittSubspaceStruct224 m →₀ ℕ) :
    mvpolyPolyDef_276 y w (monomial d 1) = ev K (fun _ : Fin 5 => m + 1) (fun _ => y) (monomial (coeffProdDef d) 1) *
      ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [mvpolyPolyDef_276, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [coeffProdDef]

private theorem coeff_mem_of_prod_lem {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ IsSubmoduleAbsLePred p (wittPrimeDef_22 ι m) K 1 (Γ * p ^ j / p ^ m))
    (d : WittSubspaceStruct224 m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      IsSubmoduleAbsLePred p (wittPrimeDef_22 ι m) K 1 (Γ * ((Finsupp.weight (wittMvpolyPolyDef_62 p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine witt_subspace_mem_lem_394 (le_of_eq ?_)
    (sum_prod_mem_lem_142 Finset.univ _ _ fun j _ => abs_mem_lem_232 (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [wittMvpolyPolyDef_62, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem matrix_linear_mem_of_coeff_lem_12 (ρ : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K (wittPrimeDef_22 ι m))) (i₀ : κ) {a : CombinatoricsGraphNs4 fun _ : Fin 5 => m + 1}
    (h1 : 1 ≤ deg_ne_lem p 1 a) (hk : deg_ne_lem p 1 a ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (fun _ => ρ i₀) (monomial a 1) ∈ submoduleAbsDef_20 p K (m + 1) k ρ := by
  let f : ConvexMeasureNs106 (fun _ : Fin 5 => m + 1) → ConvexMeasureNs106 fun _ : κ => m + 1 := fun v => ⟨(i₀, v.1.2), v.2⟩
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 (a.mapDomain f) = deg_ne_lem p 1 a := by
    rw [deg_ne_lem, deg_ne_lem, Finsupp.weight_apply, Finsupp.weight_apply]
    exact Finsupp.sum_mapDomain_index (h := fun v c => c • ((1 : κ → ℝ) v.1.1 * val_iff_lem_160 p v)) (fun _ => zero_smul _ _)
      fun _ _ _ => add_smul _ _ _
  refine ⟨monomial (a.mapDomain f) 1, Submodule.mem_inf.2 ⟨fun b hb => ?_, fun b hb => ?_⟩, ?_⟩
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact h1.trans IsPolyCoeffNatDegLePred6.ge
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact IsPolyCoeffNatDegLePred6.le.trans hk
  · rw [AlgHom.toLinearMap_apply, ← rename_monomial, ev, ev, aeval_rename]
    rfl

private theorem witt_prop_of_coeff_lem (ρ : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K (wittPrimeDef_22 ι m))) (i₀ : κ) {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ IsSubmoduleAbsLePred p (wittPrimeDef_22 ι m) K 1 (Γ * p ^ j / p ^ m)) (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1)))
    (h1 : 1 ≤ deg_ne_lem p 1 I) (hID : deg_ne_lem p 1 I ≤ D') (hD' : D' ≤ k) {Q : CoreArithmeticNs16 K (wittPrimeDef_22 ι m)}
    (hQ : Q ∈ IsSubmoduleAbsLePred p (wittPrimeDef_22 ι m) K 1 (Λ * (D' - deg_ne_lem p 1 I))) :
    Q * ev K (primeDef_54 2 (m + 1)) (![0, ρ i₀ * w] : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (wittPrimeDef_22 ι m))) (monomial I 1) ∈
      submoduleAbsDef_20 p K (m + 1) k ρ * IsSubmoduleAbsLePred p (wittPrimeDef_22 ι m) K 1 ((Λ + Γ) * D') := by
  have hrel := witt_subspace_prop_of_witt_lem_34 (K := K) (w := suppMvpolyPolyDef p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero)
    (1 : WittVector p K) 0
  have h_eq_hyp_4600 := witt_subspace_prop_of_witt_lem_34 (K := K) (w := wittMvpolyPolyDef_62 p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j)
    (1 : WittVector p K) 0
  rw [witt_eq_lem_148, (ev K (primeDef_54 2 (m + 1)) (wittMvpolyPolyDef_4 p K m 1 0) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (primeDef_54 2 (m + 1)) (wittMvpolyPolyDef_4 p K m 1 0) (monomial I 1)).coeff d) =
      (ev K (primeDef_54 2 (m + 1)) (wittMvpolyPolyDef_4 p K m 1 0) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 (coeffProdDef d) = deg_ne_lem p 1 I := by rw [witt_subspace_eq_lem_1150, matrix_linear_eq_of_prime_lem_70 hrel I hd]
  have h_eq_hyp_6536 := coeff_mem_of_prod_lem hw d
  rw [matrix_linear_eq_of_prime_lem_70 h_eq_hyp_4600 I hd] at h_eq_hyp_6536
  rw [hm, map_smul, coeff_prop_of_prod_lem, mul_smul_comm, mul_comm Q, mul_assoc]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul
    (matrix_linear_mem_of_coeff_lem_12 ρ i₀ (IsPolyCoeffNatDegLePred6 ▸ h1) (IsPolyCoeffNatDegLePred6 ▸ hID.trans hD')) (witt_subspace_mem_lem_394 ?_ (witt_subspace_mem_lem_190 h_eq_hyp_6536 hQ)))
  nlinarith [witt_subspace_le_lem_98 (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end

theorem witt_subspace_prop_of_witt_mvpoly_lem_34 {p : ℕ} [Fact p.Prime] {ι κ : Type} {m k : ℕ} (ρ : κ → MvPolynomial ι ℤ) (i₀ : κ)
    (P : CoreArithmeticNs16 (AlgClosureLoc6 p) (primeDef_54 2 (m + 1))) (x : ArtinGaloisNs1088 p (Fin 2) (ConvexMeasureNs280 p (m + 1) ι)) (w : WittVector p (ConvexMeasureNs280 p (m + 1) ι))
    (D' Λ Γ : ℝ) (hP : P ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 D') (hD' : D' ≤ k) (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ IsSubmoduleAbsLePred p (wittPrimeDef_22 ι m) (AlgClosureLoc6 p) 1 (Λ * p ^ j / p ^ m))
    (hw : ∀ j ≤ m, w.coeff j ∈ IsSubmoduleAbsLePred p (wittPrimeDef_22 ι m) (AlgClosureLoc6 p) 1 (Γ * p ^ j / p ^ m)) :
    ev (AlgClosureLoc6 p) _ (x + ![0, Flat.symbol p (m + 1) (ρ i₀) * w]) P -
        primeDef_86 p (AlgClosureLoc6 p) m P x ![0, Flat.symbol p (m + 1) (ρ i₀) * w] ∈
      submoduleAbsDef_20 p (AlgClosureLoc6 p) (m + 1) k (fun i => Flat.symbol p (m + 1) (ρ i)) * IsSubmoduleAbsLePred p (wittPrimeDef_22 ι m) (AlgClosureLoc6 p) 1 ((Λ + Γ) * D') := by
  rw [deriv_sum_eq_of_mvpoly_poly_lem_4 x _ P (subset_refl _), primeDef_86,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => deg_ne_lem p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ deg_ne_lem p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : deg_ne_lem p 1 I ≤ D'
  · exact witt_prop_of_coeff_lem (fun i => Flat.symbol p (m + 1) (ρ i)) i₀ hΛ hΓ hw I h1 hID hD'
      (witt_subspace_mem_of_coeff_lem_10 (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (witt_subspace_mem_lem_516 I hP))
  · have witt_subspace_eq_zero_lem_174 : D p (AlgClosureLoc6 p) I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : deg_ne_lem p 1 a ≤ D' - deg_ne_lem p 1 I := witt_subspace_mem_lem_516 I hP ha
      rw [not_le] at hID
      linarith [witt_subspace_le_lem_98 (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [witt_subspace_eq_zero_lem_174, map_zero, zero_mul]
    exact zero_mem _

end WittSubspaceNs228
end Arithmetic2.Flat.One
