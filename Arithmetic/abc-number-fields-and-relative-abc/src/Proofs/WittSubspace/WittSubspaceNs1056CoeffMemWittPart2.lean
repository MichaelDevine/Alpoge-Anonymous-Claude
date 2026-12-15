import Proofs.WittSubspace.WittSubspaceNs1056CoreArithmeticNs2806Part2
import Proofs.WittSubspace.WittSubspaceNs1056WittSubspaceMemPart4
import Proofs.WittSubspace.WittSubspaceNs1056DegreesWittSubspaceMem

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.AllDegreesForm
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (witt_subspace_eq_lem_164)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem coeff_mem_of_witt_lem_24 (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K)
    (v : Fin q) : (wittWittDef p K r m g₀ θ v).coeff 0 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (q / p ^ m) := by
  have hu : ∀ l, (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K l).coeff 0 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (1 / p ^ m) :=
      fun l => by
    simpa using Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.WittSubspaceNs864.coeff_mem_lem_132 (ω := 1) m l rfl 0 (Nat.zero_le m)
  have hf : ∀ u ∈ Finset.univ.erase v, (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.mvpolyPolyDerivDef).coeff 0 -
      C ((θ u).coeff 0) * (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472).coeff 0 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1
          (1 / p ^ m) :=
    fun u _ => sub_mem (hu _)
      (by simpa using witt_subspace_mem_lem_190 (Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.WittSubspaceNs864.supp_coeff_sum_mem_lem_50 ((θ u).coeff 0)) (hu _))
  have mvpoly_poly_tot_deg_le_lem_206 := Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.MatrixLinearNs1596.sum_prod_mem_lem_72 (Finset.univ.erase v) _
      (fun _ => 1) _ hf
  simp only [pow_one, Nat.cast_one, one_mul, Finset.sum_const, nsmul_eq_mul] at mvpoly_poly_tot_deg_le_lem_206
  rw [← WittVector.constantCoeff_apply]
  simp only [wittWittDef, map_mul, map_prod, map_sub, WittVector.constantCoeff_apply,
      WittVector.map_coeff]
  refine Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.WittSubspaceNs864.witt_subspace_mem_lem_394 ?_
    (witt_subspace_mem_lem_190 (Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.WittSubspaceNs864.supp_coeff_sum_mem_lem_50 (g₀.coeff 0)) mvpoly_poly_tot_deg_le_lem_206)
  have hcard : ((Finset.univ.erase v).card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [zero_add, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right hcard matrix_linear_eq_lem_7668.le

theorem witt_subspace_eq_lem_2160 (hP : WittSubspaceNs976) (hH : WittSubspaceNs572) : WittSubspaceNs154 := by
  intro p _ K _ r m k q g₀ θ v ρ j₀ c' Y w P N₀ D Λ Γ hw hG h_eq_hyp_998 hN h_eq_hyp_7178 hΛ hΓ hx0 hx1 h_nat_deg_hyp_52
  set y := wittWittDef p K r m g₀ θ v with hy
  set c := y.coeff 0 ^ (m + 1) with hc
  set x : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) :=
    ![WittVector.teichmuller p c * threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472,
      WittVector.map C (θ v) * (WittVector.teichmuller p c * threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472) +
          Y * w] with hx
  set e : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) :=
      ![0, WittVector.map C c' * matrixLinearDef_780 p K r m ρ j₀ * w] with he
  have nat_deg_eq_of_mvpoly_poly_lem_12 : c ^ N₀ * ev K _ (wittMvpolyPolyDef_36 p K r m) P = ev K _ (x + e) P := by
    rw [← witt_subspace_eq_lem_164 p K (primeDef_54 2 (m + 1)) _ (wittMvpolyPolyDef_36 p K r m) c N₀ P h_eq_hyp_998]
    refine congrArg (fun f => f P) (combinatorics_graph_eq_of_supp_zmod_lem_2 (K := K) (dep := primeDef_54 2 (m + 1))
      (z := fun l => WittVector.teichmuller p c * wittMvpolyPolyDef_36 p K r m l) (z' := x + e) ?_)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, wittMvpolyPolyDef_36, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := hP p K r m q g₀ θ v w hw
      rw [hG, ← hy, ← hc] at hs
      simp only [x, e, wittMvpolyPolyDef_36, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show primeDef_54 2 (m + 1) 1 = m + 1 from rfl, hs]
      exact congrArg (WittVector.truncate (m + 1)) (by ring)
  have deriv_coeff_nat_deg_le_lem_6 : y.coeff 0 ^ (p ^ m * ((m + 1) * D)) = c ^ (p ^ m * D - N₀) * c ^ N₀ := by
    rw [← pow_add, Nat.sub_add_cancel hN, hc, ← pow_mul]
    ring_nf
  have h_step_hyp_34514 := hH p K r m k ρ j₀ c' P x w D Λ Γ
    (Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.WittSubspaceNs154.witt_subspace_mem_of_weighted_homog_lem h_eq_hyp_998 hN) h_eq_hyp_7178 hΛ hΓ
    (by intro i; fin_cases i; exacts [hx0, hx1]) h_nat_deg_hyp_52
  have h_step_hyp_47460 : c ^ (p ^ m * D - N₀) ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 ((m + 1) * q * D) := by
    have h1 := abs_mem_lem_232 (abs_mem_lem_232 (coeff_mem_of_witt_lem_24 r m q g₀ θ v) (m + 1)) (p ^ m * D - N₀)
    refine Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.WittSubspaceNs864.witt_subspace_mem_lem_394 ?_ h1
    have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hE : ((p ^ m * D - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast Nat.sub_le _ _
    have h_exp_le_hyp_114 : ((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m ≤ D := by
      rw [div_le_iff₀ matrix_linear_eq_lem_7668]; linarith
    calc ((p ^ m * D - N₀ : ℕ) : ℝ) * ((m + 1 : ℕ) * (q / (p : ℝ) ^ m))
        = (m + 1) * q * (((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m) := by push_cast; ring
      _ ≤ (m + 1) * q * D := mul_le_mul_of_nonneg_left h_exp_le_hyp_114 (by positivity)
  have hmul := Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.WittSubspaceNs154.matrix_linear_mem_of_submodule_lem_122 h_step_hyp_47460 h_step_hyp_34514
  have heq : ((Λ + Γ + (m + 1) * q) * D : ℝ) = (Λ + Γ) * D + (m + 1) * q * D := by ring
  rw [heq, deriv_coeff_nat_deg_le_lem_6, mul_assoc (c ^ (p ^ m * D - N₀)), nat_deg_eq_of_mvpoly_poly_lem_12, ← mul_sub]
  exact hmul

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm

namespace WittSubspaceNs976

theorem witt_prod_eq_of_prime_lem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    wittWittMvpolyDef_4 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.mvpolyPolyDerivDef - WittVector.map C (θ v) * threeSiteGhzOrWittVar p
          (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472) *
        wittWittDef p K r m g₀ θ v := by
  simp only [wittWittMvpolyDef_4, wittWittDef, eval₂_mul, eval₂_C, eval₂_prod, eval₂_sub, eval₂_X, wittMvpolyPolyDef_36,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  ring

end WittSubspaceNs976

theorem witt_subspace_eq_lem_484 : WittSubspaceNs976 := by
  intro p _ K _ r m q g₀ θ v w h
  rw [WittSubspaceNs976.witt_prod_eq_of_prime_lem, mul_assoc, map_add, map_mul _ (_ - _), h, ← map_mul, ← map_add]
  generalize (WittVector.teichmuller p ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) :
    WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) = t
  generalize threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.mvpolyPolyDerivDef = b
  generalize threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472 = a
  generalize WittVector.map C (θ v) = s
  exact congrArg _ (by ring)

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (primeDef_86)
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.WittSubspaceNs572 (WittSubspaceStruct224 suppMvpolyPolyDef wittMvpolyPolyDef_62 IsWittMvpolyPolyLtPred6 IsWittMvpolyPolyLtPred14 wittMvpolyPolyDef_4 coeffProdDef
  witt_subspace_prop_of_witt_lem_34
  matrix_linear_eq_of_prime_lem_70 witt_subspace_eq_lem_1150 witt_subspace_mem_lem_394 sum_prod_mem_lem_142 witt_subspace_mem_of_coeff_lem_10)

namespace WittSubspaceNs572

section mvpolyPolyDef_276
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)}
  {w : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))} {c' : WittVector p K} {j₀ : Fin 5}

variable (p K m) in
def mvpolyPolyDef_276 (r : ℕ) (ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K))
    (w : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) :
    MvPolynomial (WittSubspaceStruct224 m) K →ₐ[K] CoreArithmeticNs16 K (matrixLinearDef_134 r m) :=
  aeval (Sum.elim (fun v => (matrixLinearDef_780 p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

theorem witt_mvpoly_poly_eq_lem_2 (l : Fin 2) :
    WittVector.truncate (m + 1)
        (ArtinGaloisNs1088.map (mvpolyPolyDef_276 p K m r ρ w : MvPolynomial (WittSubspaceStruct224 m) K →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m))
            (wittMvpolyPolyDef_4 p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * matrixLinearDef_780 p K r m ρ j₀ * w] :
            ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) l) := by
  fin_cases l
  · simp [ArtinGaloisNs1088.map, wittMvpolyPolyDef_4]
  · show WittVector.truncate (m + 1) (WittVector.map _
        (WittVector.map C c' * IsWittMvpolyPolyLtPred6 p K m j₀ * IsWittMvpolyPolyLtPred14 p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * matrixLinearDef_780 p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine WittJetPolynomials.witt_coeff_iff_lem_8.2 fun j
        hj => ?_
    · simp [mvpolyPolyDef_276]
    · simp only [IsWittMvpolyPolyLtPred6, mvpolyPolyDef_276, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj,
          ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [IsWittMvpolyPolyLtPred14, mvpolyPolyDef_276, hj]

theorem witt_eq_lem_148 (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    ev K (primeDef_54 2 (m + 1)) (![0, WittVector.map C c' * matrixLinearDef_780 p K r m ρ j₀ * w] :
        ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_134 r m)))
        (monomial I 1) =
      mvpolyPolyDef_276 p K m r ρ w (ev K (primeDef_54 2 (m + 1)) (wittMvpolyPolyDef_4 p K m c' j₀) (monomial I 1)) := by
  rw [witt_eq_lem_238, combinatorics_graph_eq_of_supp_zmod_lem_2 (fun l => (witt_mvpoly_poly_eq_lem_2 l).symm)]

theorem coeff_prop_of_prod_lem (d : WittSubspaceStruct224 m →₀ ℕ) :
    mvpolyPolyDef_276 p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (matrixLinearDef_780 p K r m ρ) (monomial (coeffProdDef d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [mvpolyPolyDef_276, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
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
  {ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)} {w : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))}
  {c' : WittVector p K}
  {j₀ : Fin 5}

theorem witt_subspace_mem_lem_626 {d : WittSubspaceStruct224 m →₀ ℕ} (h1 : 1 ≤ deg_ne_lem p 1 (coeffProdDef d))
    (hk : deg_ne_lem p 1 (coeffProdDef d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (matrixLinearDef_780 p K r m ρ)
        (monomial (coeffProdDef d) 1) ∈ submoduleDef_232 p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

theorem witt_prop_of_coeff_lem {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (Γ * p ^ j / p ^ m))
    (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1)))
    (h1 : 1 ≤ deg_ne_lem p 1 I) (hID : deg_ne_lem p 1 I ≤ D') (hD' : D' ≤ k) {Q : CoreArithmeticNs16 K (matrixLinearDef_134 r m)}
    (hQ : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (Λ * (D' - deg_ne_lem p 1 I))) :
    Q * ev K (primeDef_54 2 (m + 1))
        (![0, WittVector.map C c' * matrixLinearDef_780 p K r m ρ j₀ * w] : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_134 r m)))
            (monomial I 1) ∈
      submoduleDef_232 p K r m k ρ * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 ((Λ + Γ) * D') := by
  have hrel := witt_subspace_prop_of_witt_lem_34 (K := K) (w := suppMvpolyPolyDef p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j)
        (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have h_eq_hyp_4600 := witt_subspace_prop_of_witt_lem_34 (K := K) (w := wittMvpolyPolyDef_62 p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero)
        (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [witt_eq_lem_148, (ev K (primeDef_54 2 (m + 1)) (wittMvpolyPolyDef_4 p K m c' j₀) (monomial I 1)).as_sum, map_sum,
      Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (primeDef_54 2 (m + 1)) (wittMvpolyPolyDef_4 p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (primeDef_54 2 (m + 1)) (wittMvpolyPolyDef_4 p K m c' j₀) (monomial I 1)).coeff d • monomial d
          (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 (coeffProdDef d) = deg_ne_lem p 1 I := by rw [witt_subspace_eq_lem_1150, matrix_linear_eq_of_prime_lem_70 hrel I hd]
  have h_eq_hyp_6536 := coeff_mem_of_prod_lem hw d
  rw [matrix_linear_eq_of_prime_lem_70 h_eq_hyp_4600 I hd] at h_eq_hyp_6536
  rw [hm, map_smul, coeff_prop_of_prod_lem, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (matrixLinearDef_780 p K r m ρ) (monomial (coeffProdDef d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (matrixLinearDef_780 p K r m ρ) (monomial (coeffProdDef d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul
      (witt_subspace_mem_lem_626 (IsPolyCoeffNatDegLePred6 ▸ h1) (IsPolyCoeffNatDegLePred6 ▸ hID.trans hD'))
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

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm
open Arithmetic2.WittSubspaceNs82 (wittSubmoduleWittDef)
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (primeDef_86 mvpolyPolyDef_18 primeDef_202)

theorem witt_supp_exists_lem (hF : WittSubspaceNs170) : WittSubspaceNs164 := by
  intro p _ K _ r m θ e g P y L U E' N hP hN hLU
  have key : ∀ I ∈ (core_arithmetic_eq_of_prime_lem_4 p (primeDef_54 2 (m + 1)) K P).support.filter (fun I => deg_ne_lem p 1 I < 1),
      ∃ R : CoreArithmeticNs16 K (matrixLinearDef_134 r m), ev K (primeDef_54 2 (m + 1))
        ![L, WittVector.map C θ * L + threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y ^ e * U] (D p K I P) =
            mvpolyPolyDef_868 p K r m y ^ N * R := by
    intro I hI
    have hlt := (Finset.mem_filter.1 hI).2
    have h0 : 0 ≤ deg_ne_lem p 1 I := witt_subspace_le_lem_98 (p := p) (fun _ => zero_le_one) I
    refine hF p K r m θ e g P I y L U N hP ?_ hLU
    have : ((e : ℝ) + m + 1) * deg_ne_lem p 1 I ≤ (e + m + 1) := by
      have : (0 : ℝ) ≤ e + m + 1 := by positivity
      nlinarith
    linarith
  choose R hR using key
  classical
  refine ⟨∑ I ∈ (core_arithmetic_eq_of_prime_lem_4 p (primeDef_54 2 (m + 1)) K P).support.filter (fun I => deg_ne_lem p 1 I < 1),
    (if hI : I ∈ (core_arithmetic_eq_of_prime_lem_4 p (primeDef_54 2 (m + 1)) K P).support.filter
        (fun I => deg_ne_lem p 1 I < 1) then R I hI else 0) *
      ev K (primeDef_54 2 (m + 1)) E' (monomial I 1), ?_⟩
  rw [primeDef_86, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hI, ↓reduceDIte]
  rw [hR I hI, mul_assoc]

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm
open Arithmetic2.WittSubspaceNs82 (coreArithmeticDef_2142 wittSubmoduleWittDef)

namespace WittSubspaceNs170

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem witt_eq_lem_100 (θ : WittVector p K) (e : ℕ) (y : CoreArithmeticNs2806 r)
    (L U : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m)))
    (Q : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) :
    ev K (primeDef_54 3 (m + 1)) ![L, threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y, U]
        (ev K (primeDef_54 2 (m + 1)) (coreArithmeticDef_2142 p K m θ e) Q) =
      ev K (primeDef_54 2 (m + 1)) ![L, WittVector.map C θ * L + threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y ^ e * U] Q := by
  set φ := ev K (primeDef_54 3 (m + 1)) ![L, threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m))
      (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K l)) = WittVector.truncate (m + 1)
          (![L, threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y, U] l) :=
    fun l => witt_eq_lem_228 (dep := primeDef_54 3 (m + 1)) _ l
  have hC : WittVector.map (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [witt_eq_lem_238]
  refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => ?_) Q
  fin_cases l
  · simpa [coreArithmeticDef_2142, ArtinGaloisNs1088.map] using h 0
  · have h0 : WittVector.truncate (m + 1)
        (WittVector.map (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m))
        (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1)
        (WittVector.map (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m))
        (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y) := h 1
    have h2 : WittVector.truncate (m + 1)
        (WittVector.map (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m))
        (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m))
        (WittVector.map C θ * threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 0 +
          threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1 ^ e * threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]

theorem witt_subspace_dvd_of_witt_lem_2 (y : CoreArithmeticNs2806 r) (L U : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) {N : ℕ} {s : ℝ}
    {Q : CoreArithmeticNs16 K (primeDef_54 3 (m + 1))} (hQ : Q ∈ IsSubmoduleAbsLePred14 p K m s) (hs : (N : ℝ) ≤ s) :
    mvpolyPolyDef_868 p K r m y ^ N ∣ ev K (primeDef_54 3 (m + 1)) ![L, threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y, U] Q := by
  have hb : mvpolyPolyDef_868 p K r m y ^ N = (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y).coeff 0 ^ (p ^ m * N) := by
    rw [mvpolyPolyDef_868, IsPolynomialRingsExistsPred102, aeval_X, pow_mul]
    rfl
  rw [hb, ← Q.support_sum_monomial_coeff, map_sum]
  refine Finset.dvd_sum fun a ha => ?_
  have hN : p ^ m * N ≤ a (submoduleDef_8 m) := by
    have h : s ≤ (a (submoduleDef_8 m) : ℝ) / (p : ℝ) ^ m := (mem_restrictSupport_iff K).1 hQ ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have h' : (N : ℝ) * (p : ℝ) ^ m ≤ a (submoduleDef_8 m) := (le_div_iff₀ hp).1 (hs.trans h)
    rw [mul_comm]
    exact_mod_cast h'
  rw [ev, aeval_monomial]
  refine Dvd.dvd.mul_left ((pow_dvd_pow _ hN).trans ?_) _
  by_cases h0 : a (submoduleDef_8 m) = 0
  · simp [h0]
  · exact Finset.dvd_prod_of_mem (fun v =>
        ((![L, threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)

end WittSubspaceNs170

theorem witt_subspace_mem_lem_634 : WittSubspaceNs170 := by
  intro p _ K _ r m θ e g P I y L U N hP hN _
  have hQ : ev K _ (coreArithmeticDef_2142 p K m θ e) (D p K I P) ∈ IsSubmoduleAbsLePred14 p K m (g - (e + m + 1) * deg_ne_lem p 1 I) :=
    (Submodule.mem_iInf _).1 hP I
  obtain ⟨R, hR⟩ := WittSubspaceNs170.witt_subspace_dvd_of_witt_lem_2 y L U hQ hN
  exact ⟨R, by rw [← WittSubspaceNs170.witt_eq_lem_100, hR]⟩

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm

namespace WittSubspaceNs798

theorem supp_iff_of_mvpoly_poly_lem_14 {σ K : Type} [Field K] (s : σ →₀ ℕ) (Q : MvPolynomial σ K) :
    monomial s (1 : K) ∣ Q ↔ ∀ a ∈ Q.support, s ≤ a := by
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton (f := fun s => monomial s (1 : K)),
    mem_ideal_span_monomial_image_iff_dvd]
  refine forall₂_congr fun a ha => ?_
  simp only [Set.mem_singleton_iff, exists_eq_left, monomial_dvd_monomial, one_dvd, and_true]
  exact or_iff_right (mem_support_iff.1 ha)

def primeDef_144 (r m : ℕ) (y : CoreArithmeticNs2806 r) : ConvexMeasureNs106 (matrixLinearDef_134 r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem witt_subspace_eq_of_prime_lem_28 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : CoreArithmeticNs2806 r) :
    mvpolyPolyDef_868 p K r m y = X (primeDef_144 r m y) ^ p ^ m := by
  simp only [mvpolyPolyDef_868, IsPolynomialRingsExistsPred102, aeval_X, threeSiteGhzOrWittVar, WittVector.coeff_mk, primeDef_144, matrixLinearDef_134, Nat.add_sub_cancel,
    Nat.succ_pos, ↓reduceDIte]

end WittSubspaceNs798

open WittSubspaceNs798 in
theorem inj_eq_lem_376 : WittSubspaceNs798 := by
  intro p _ K _ r m n y N Q hy hQ
  have core_arithmetic_eq_lem_15176 : Function.Injective fun j => primeDef_144 r m (y j) := fun i j h =>
    hy (congrArg (fun v : ConvexMeasureNs106 (matrixLinearDef_134 r m) => v.1.1) h)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ j, mvpolyPolyDef_868 p K r m (y j) ^ N j =
      monomial (Finsupp.single (primeDef_144 r m (y j)) (p ^ m * N j)) 1 := by
    intro j
    rw [witt_subspace_eq_of_prime_lem_28, ← pow_mul, X_pow_eq_monomial]
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ j, mvpolyPolyDef_868 p K r m (y j) ^ N j) =
      monomial (∑ j, Finsupp.single (primeDef_144 r m (y j)) (p ^ m * N j)) 1 := by
    simp only [deriv_coeff_nat_deg_le_lem_6, monomial_sum_one]
  rw [← dvd_iff_exists_eq_mul_right, mvpoly_poly_tot_deg_le_lem_206, supp_iff_of_mvpoly_poly_lem_14]
  intro a ha u
  rw [Finsupp.finsetSum_apply]
  by_cases hu : ∃ j, primeDef_144 r m (y j) = u
  · obtain ⟨j, rfl⟩ := hu
    rw [Finset.sum_eq_single j (fun i _ hij => Finsupp.single_eq_of_ne (fun h => hij (core_arithmetic_eq_lem_15176 h.symm)))
      (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same]
    have hj := hQ j
    rw [← dvd_iff_exists_eq_mul_right, deriv_coeff_nat_deg_le_lem_6, supp_iff_of_mvpoly_poly_lem_14] at hj
    simpa using hj a ha (primeDef_144 r m (y j))
  · simp only [not_exists] at hu
    rw [Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (Ne.symm (hu i))]
    exact Nat.zero_le _

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056

end
