import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem matrix_linear_eq_lem_9262 : IsMatrixLinearEqPred178 := by
  intro hC h_step_hyp_19992 hN hL hK val_fld_6544 k F _ _ _ _ X hg Q E i hE s hs hs0 P' P hP
  obtain ⟨hs1, det_eq_lem_132⟩ := Submodule.mem_inf.1 hs
  obtain ⟨r, u, q, hu, hq, h_mem_hyp_1296, h_ne_zero_hyp_1862, rfl⟩ := hN k F F (matrixDef_200 k E) (matrixDef_200 k E) _ hs1
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; simp at hs0
    · exact h
  have polynomial_rings_eq_lem_1442 : ∀ l, q l ≠ 0 := fun l => hq.ne_zero l
  obtain ⟨l₀, -, hl₀⟩ :=
    Finset.exists_min_image Finset.univ (fun l => P.nat_deg_exists_lem (q l)) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  set e := P.nat_deg_exists_lem (q l₀) with he
  have artin_galois_exists_of_submodule_matrix_lem : ∀ l, e ≤ P.nat_deg_exists_lem (q l) := fun l => hl₀ l (Finset.mem_univ _)
  obtain ⟨-, -, h_step_hyp_8644⟩ := (hK k F X hg Q).1 P' P hP
  have hM := hC.val_eq_lem_308
  have h_step_hyp_36954 : ∀ f, P.suppSumProdDef 0 f → P'.suppSumProdDef 0 (Q.j f) := by
    intro f hf
    by_cases h0 : f = 0
    · left; rw [h0, map_zero]
    · right; rw [hP f]; exact (P.matrix_linear_iff_lem_570 h0).1 hf
  have h_eq_hyp_7040 : ∀ f, f ≠ 0 → Q.j f ≠ 0 := fun f h0 h => h0 (Q.j.toRingHom.injective (by simpa using h))
  set t := P.polynomial_rings_exists_lem_18 with h_step_hyp_45322
  have ht : P.nat_deg_exists_lem t = 1 := P.matrix_linear_exists_lem_1188 hC.val_fld_3306
  have matrix_linear_exists_lem_1318 : t ≠ 0 := P.matrix_linear_ne_zero_lem_230 hC.val_fld_3306
  set q' : Fin r → F := fun l => q l * t ^ (-e) with h_step_hyp_4258
  have h_ne_zero_hyp_1986 : ∀ l, q' l ≠ 0 := fun l => mul_ne_zero (polynomial_rings_eq_lem_1442 l) (zpow_ne_zero _ matrix_linear_exists_lem_1318)
  have h_step_hyp_29310 : ∀ l, P.nat_deg_exists_lem (q' l) = P.nat_deg_exists_lem (q l) - e := fun l => by
    show P.nat_deg_exists_lem (q l * t ^ (-e)) = _
    rw [hM k F P _ _ (polynomial_rings_eq_lem_1442 l) (zpow_ne_zero _ matrix_linear_exists_lem_1318), P.artin_galois_eq_zero_lem_668 hM matrix_linear_exists_lem_1318, ht]; ring
  have h_step_hyp_34092 : ∀ l, P.suppSumProdDef 0 (q' l) := fun l => (P.matrix_linear_iff_lem_570 (h_ne_zero_hyp_1986 l)).2 (by rw [h_step_hyp_29310]; linarith [artin_galois_exists_of_submodule_matrix_lem l])
  have h_step_hyp_62604 : ∀ l, q l = q' l * t ^ e := fun l => by
    rw [h_step_hyp_4258, mul_assoc, ← zpow_add₀ matrix_linear_exists_lem_1318, neg_add_cancel, zpow_zero, mul_one]
  set c : Fin r → k := fun l => P.val (q' l) with h_step_hyp_53444
  have hc0 : c l₀ ≠ 0 := by
    intro h
    have := P.matrix_linear_prop_lem_254 hC.val_fld_4816 (h_step_hyp_34092 l₀)
    rw [show P.val (q' l₀) = 0 from h, map_zero, sub_zero, P.matrix_linear_iff_lem_570 (h_ne_zero_hyp_1986 l₀), h_step_hyp_29310] at this
    omega
  set w : Q.G := ∑ l, algebraMap Q.Φ Q.G (Q.i (u l)) * Q.j (q' l) with h_step_hyp_24272
  have h_step_hyp_55250 : Q.ι (∑ l, u l ⊗ₜ[k] q l) = Q.j t ^ e * w := by
    rw [h_step_hyp_24272, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [MatrixLinearLinearNs.matrix_linear_eq_lem_6696, h_step_hyp_62604 l, map_mul, map_zpow₀]
    ring
  have h_exp_le_hyp_40 : P'.suppSumProdDef 0 w := P'.sum_mem_lem_1008 hC.artinGaloisDef_482 _ 0 _ fun l _ => by
    simpa using P'.matrix_linear_le_lem_176 hM (P'.artin_galois_eq_lem_1500 hC.val_fld_270 _) (h_step_hyp_36954 _ (h_step_hyp_34092 l))
  have h_step_hyp_35812 : P'.val w = Q.i (∑ l, c l • u l) := by
    rw [map_sum]
    apply P'.matrix_linear_eq_lem_226 hM hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816
    have e1 : w - algebraMap Q.Φ Q.G (∑ l, Q.i (c l • u l)) = ∑ l, algebraMap Q.Φ Q.G (Q.i (u l)) *
        (Q.j (q' l) - algebraMap Q.Φ Q.G (P'.val (Q.j (q' l)))) := by
      rw [h_step_hyp_24272, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h_step_hyp_8644 _ (h_step_hyp_34092 l), map_smul, Algebra.smul_def, h_step_hyp_53444]
      simp only [map_mul, mul_sub]
      ring
    rw [e1]
    refine P'.sum_mem_lem_1008 hC.artinGaloisDef_482 _ 1 _ fun l _ => ?_
    simpa using P'.matrix_linear_le_lem_176 hM (P'.artin_galois_eq_lem_1500 hC.val_fld_270 _) (P'.matrix_linear_prop_lem_254 hC.val_fld_4816 (h_step_hyp_36954 _ (h_step_hyp_34092 l)))
  have abs_sum_le_lem_246 : P'.val w ≠ 0 := by
    rw [h_step_hyp_35812]
    intro h
    have h2 : ∑ l, c l • u l = 0 := Q.i.toRingHom.injective (by simpa using h)
    exact hc0 (Fintype.linearIndependent_iff.1 hu c h2 l₀)
  have hw0 : w ≠ 0 := fun h => abs_sum_le_lem_246 (by
    rw [h]; exact P'.matrix_linear_eq_lem_226 hM hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (c := 0) (Or.inl (by simp)))
  have h_step_hyp_38392 : P'.nat_deg_exists_lem w = 0 := by
    have h0 := (P'.matrix_linear_iff_lem_570 hw0).1 h_exp_le_hyp_40
    by_contra coeff_ne_zero_of_val_lem
    apply abs_sum_le_lem_246
    exact P'.matrix_linear_eq_lem_226 hM hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (c := 0) (Or.inr (by rw [map_zero, sub_zero]; omega))
  have h_ne_zero_hyp_614 : Q.j t ^ e ≠ 0 := zpow_ne_zero _ (h_eq_hyp_7040 t matrix_linear_exists_lem_1318)
  have h_step_hyp_38816 : P'.nat_deg_exists_lem (Q.ι (∑ l, u l ⊗ₜ[k] q l)) = e := by
    rw [h_step_hyp_55250, hM Q.Φ Q.G P' _ _ h_ne_zero_hyp_614 hw0, P'.artin_galois_eq_zero_lem_668 hM (h_eq_hyp_7040 t matrix_linear_exists_lem_1318), hP t, ht, h_step_hyp_38392]
    ring
  have h_lt_hyp_2068 : Q.ι (∑ l, u l ⊗ₜ[k] q l) ≠ 0 := by rw [h_step_hyp_55250]; exact mul_ne_zero h_ne_zero_hyp_614 hw0
  have h_step_hyp_12922 : -E P ≤ e := (P.matrix_linear_iff_lem_570 (polynomial_rings_eq_lem_1442 l₀)).1 ((hC.val_fld_2362 k F _ _).1 (h_ne_zero_hyp_1862 l₀) P)
  set E₁ : SchemesCurvesNs8 k F := E + Finsupp.single P (-e - E P) with h_step_hyp_23638
  have h_mem_hyp_608 : ∀ l, q l ∈ matrixDef_200 k E₁ := by
    intro l
    refine (hC.val_fld_2362 k F _ _).2 fun P'' => ?_
    by_cases h_eq_hyp_7050 : P'' = P
    · rw [h_eq_hyp_7050, h_step_hyp_23638, Finsupp.add_apply, Finsupp.single_eq_same]
      exact (P.matrix_linear_iff_lem_570 (polynomial_rings_eq_lem_1442 l)).2 (by have := artin_galois_exists_of_submodule_matrix_lem l; omega)
    · rw [h_step_hyp_23638, Finsupp.add_apply, Finsupp.single_eq_of_ne h_eq_hyp_7050, add_zero]
      exact (hC.val_fld_2362 k F _ _).1 (h_ne_zero_hyp_1862 l) P''
  set D₀ : SchemesCurvesNs8 k F := (12 : ℤ) • X.K - E with h_eq_hyp_3386
  set D₁ : SchemesCurvesNs8 k F := (12 : ℤ) • X.K - E₁ with h_le_hyp_11480
  have h_ne_zero_hyp_186 : (2 : ℤ) ≤ genus k F := by exact_mod_cast hg
  have h_det_mem_hyp := hC.val_fld_2456 k F X
  have h_step_hyp_53686 : D₀.deg_ne_lem = 12 * (2 * genus k F - 2) - E.deg_ne_lem := by rw [h_eq_hyp_3386, tot_deg_le_of_mvpoly_poly_lem_258, matrix_linear_eq_lem_10116, h_det_mem_hyp]
  have h_nat_deg_hyp_56 : D₁.deg_ne_lem = 12 * (2 * genus k F - 2) - (E.deg_ne_lem - e - E P) := by
    rw [h_le_hyp_11480, h_step_hyp_23638, tot_deg_le_of_mvpoly_poly_lem_258, matrix_linear_eq_lem_10116, h_det_mem_hyp, witt_subspace_le_lem_1044, polynomial_rings_eq_lem_1690]; ring
  obtain ⟨-, -, -, h_le_hyp_11646, -, -, -⟩ := (h_step_hyp_19992 k F X).2 D₀
  obtain ⟨η, hη, h_lt_hyp_1032⟩ := h_le_hyp_11646 (by rw [h_step_hyp_53686]; linarith)
  obtain ⟨-, -, -, -, h_not_hyp_54, -, -⟩ := (h_step_hyp_19992 k F X).2 D₁
  obtain ⟨η', val_fld_128, h_lt_hyp_1718, h_step_hyp_9086⟩ := h_not_hyp_54 (by rw [h_nat_deg_hyp_56]; linarith) P
  have h_step_hyp_40022 : D₁ P = 12 * X.K P + e := by
    rw [h_le_hyp_11480, h_step_hyp_23638]
    simp [Finsupp.single_eq_same]
  refine ⟨η ⊗ₜ[k] η' * ∑ l, u l ⊗ₜ[k] q l, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    refine matrix_linear_mem_of_submodule_lem_96 ?_ ?_
    · have := ((h_step_hyp_19992 k F X).2 D₀).2.1 E η hη (u l) (h_mem_hyp_1296 l)
      rwa [h_eq_hyp_3386, sub_add_cancel, ← add_zero ((12 : ℤ) • X.K)] at this
    · have := ((h_step_hyp_19992 k F X).2 D₁).2.1 E₁ η' val_fld_128 (q l) (h_mem_hyp_608 l)
      rwa [h_le_hyp_11480, sub_add_cancel, ← add_zero ((12 : ℤ) • X.K)] at this
  · have := (hL k F X.D 1 η η' i _ det_eq_lem_132).1
    rwa [one_smul] at this
  · have h_step_hyp_30726 : algebraMap Q.Φ Q.G (Q.i η) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap Q.Φ Q.G).injective]
      exact fun h => h_lt_hyp_1032 (Q.i.toRingHom.injective (by simpa using h))
    intro h
    have := congrArg Q.ι h
    rw [map_mul, MatrixLinearLinearNs.matrix_linear_eq_lem_6696, map_zero] at this
    exact mul_ne_zero (mul_ne_zero h_step_hyp_30726 (h_eq_hyp_7040 η' h_lt_hyp_1718)) h_lt_hyp_2068 this
  · have h_step_hyp_30726 : Q.i η ≠ 0 := fun h => h_lt_hyp_1032 (Q.i.toRingHom.injective (by simpa using h))
    have hc : algebraMap Q.Φ Q.G (Q.i η) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap Q.Φ Q.G).injective]; exact h_step_hyp_30726
    rw [map_mul, MatrixLinearLinearNs.matrix_linear_eq_lem_6696, hM Q.Φ Q.G P' _ _ (mul_ne_zero hc (h_eq_hyp_7040 η' h_lt_hyp_1718)) h_lt_hyp_2068,
      hM Q.Φ Q.G P' _ _ hc (h_eq_hyp_7040 η' h_lt_hyp_1718), hC.val_fld_270 Q.Φ Q.G P' _ h_step_hyp_30726, hP η', h_step_hyp_38816]
    rw [h_step_hyp_40022] at h_step_hyp_9086
    linarith

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
