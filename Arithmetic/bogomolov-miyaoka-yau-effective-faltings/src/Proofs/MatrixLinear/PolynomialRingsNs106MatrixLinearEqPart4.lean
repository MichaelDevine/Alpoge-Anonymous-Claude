import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem matrix_linear_eq_lem_3844 : IsMatrixLinearEqPred1218 := by
  intro cl hK hD hL k F _ _ _ _ X E i P hi
  obtain ⟨hloc, matrix_linear_eq_lem_7804⟩ := hK k F X
  have hz := P.matrix_linear_exists_lem_1188 cl.val_fld_3306
  have h_step_hyp_21172 := P.matrix_linear_ne_zero_lem_230 cl.val_fld_3306
  set z := P.polynomial_rings_exists_lem_18
  obtain ⟨h0, hKP⟩ := X.matrix_linear_ne_zero_lem_864 cl.val_fld_270 cl.val_fld_2444 cl.val_fld_2134 cl.val_fld_2682 P hz
  have deriv_sum_eq_of_coeff_lem := (hD k F X P z hz).2
  set δ := (X.D z)⁻¹ • X.D with hδ
  let V : Submodule k F := (matrixDef_200 k E).comap (LinearMap.mulLeft k (z ^ (-E P))) ⊓ core_arithmetic_eq_lem_236 P 0
  have reg : ∀ j, ∀ s ∈ box (core_arithmetic_eq_lem_236 P 0) V, P.suppSumProdDef 0 (artinGaloisDef_1108 δ j s) := fun j s hs =>
    matrix_linear_prop_of_submodule_lem_96 (p := fun s => P.suppSumProdDef 0 (artinGaloisDef_1108 δ j s))
      (fun u hu q hq => by
        simpa [matrix_linear_eq_lem_5928] using P.matrix_linear_le_lem_176 cl.val_eq_lem_308 ((hloc _ _ _).1 hu) ((deriv_sum_eq_of_coeff_lem q ((hloc _ _ _).1 hq.2)).1 j))
      (fun s s' h h' => by rw [map_add]; exact cl.artinGaloisDef_482 k F P 0 _ _ h h') hs
  have matrix_linear_le_lem_2338 : ∀ f, P.suppSumProdDef 0 f → ∀ s ∈ box (core_arithmetic_eq_lem_236 P 0) V, f • s ∈ box (core_arithmetic_eq_lem_236 P 0) V := fun f hf s hs =>
    matrix_linear_mem_of_submodule_lem_98 (fun u hu => (hloc _ _ _).2 (by simpa using P.matrix_linear_le_lem_176 cl.val_eq_lem_308 hf ((hloc _ _ _).1 hu))) hs
  have main : ∀ m ≤ i, ∃ t ∈ box (core_arithmetic_eq_lem_236 P 0) V ⊓ matrix_det_eq_lem_252 δ m, artinGaloisDef_1108 δ m t = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro hm
    obtain ⟨q, hq, polynomial_rings_eq_lem_1442, ho⟩ : ∃ q ∈ V, q ≠ 0 ∧ P.nat_deg_exists_lem q = m := by
      obtain ⟨f, hf, core_arithmetic_eq_zero_lem_46, ho⟩ := (matrix_linear_eq_lem_7804 (E - .single P (m : ℤ))).2.2.2.2.1 (by rw [tot_deg_le_of_mvpoly_poly_lem_258, polynomial_rings_eq_lem_1690]; omega) P
      have h1 : P.nat_deg_exists_lem (z ^ E P * f) = m := by
        rw [cl.val_eq_lem_308 k F P _ _ (zpow_ne_zero _ h_step_hyp_21172) core_arithmetic_eq_zero_lem_46, P.artin_galois_eq_zero_lem_668 cl.val_eq_lem_308 h_step_hyp_21172, hz]
        simp only [Finsupp.sub_apply, Finsupp.single_eq_same] at ho
        omega
      refine ⟨_, ⟨?_, (hloc _ _ _).2 (Or.inr (by omega))⟩, mul_ne_zero (zpow_ne_zero _ h_step_hyp_21172) core_arithmetic_eq_zero_lem_46, h1⟩
      have := artin_galois_le_lem_3462 cl.val_fld_2362 (sub_le_self E (Finsupp.single_nonneg.2 (by positivity))) hf
      simpa [zpow_ne_zero _ h_step_hyp_21172] using this
    obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := deriv_sum_eq_of_coeff_lem q (Or.inr (by omega))
    have matrix_linear_ne_zero_lem_334 := (core_arithmetic_exists_lem_182 m).1 (Or.inr ho.ge)
    have core_arithmetic_exists_lem_1208 : ¬P.suppSumProdDef 1 (δ^[m] q) := fun h => by
      have := (core_arithmetic_exists_lem_182 (m + 1)).2 fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (matrix_linear_ne_zero_lem_334 j) fun e =>
        e ▸ (P.matrix_linear_iff_lem_4 cl (witt_subspace_eq_lem_336 m)).2 h
      rw [P.matrix_linear_iff_lem_570 polynomial_rings_eq_lem_1442] at this
      omega
    have elim : ∀ j ≤ m, ∃ r ∈ box (core_arithmetic_eq_lem_236 P 0) V ⊓ matrix_det_eq_lem_252 δ j, ∀ l, P.suppSumProdDef 1 (artinGaloisDef_1108 δ l r - δ^[l] q) := by
      intro j
      induction j with
      | zero => exact fun _ => ⟨1 ⊗ₜ q, ⟨matrix_linear_mem_of_submodule_lem_96 ((hloc _ _ _).2 (Or.inr (P.artin_galois_eq_zero_lem_10 cl.val_eq_lem_308).ge)) hq,
          by simp [polynomial_rings_le_of_mvpoly_poly_lem_182]⟩, fun l => Or.inl (by simp [matrix_linear_eq_lem_5928])⟩
      | succ j h_eq_hyp_6438 =>
        intro hj
        obtain ⟨r, hr, h⟩ := h_eq_hyp_6438 (by omega)
        obtain ⟨t, ht, core_arithmetic_eq_lem_1284⟩ := ih j (by omega) (by omega)
        have h1 : P.suppSumProdDef 1 (artinGaloisDef_1108 δ j r) := by
          simpa using cl.artinGaloisDef_482 k F P 1 _ _ (h j) ((P.matrix_linear_iff_lem_4 cl (witt_subspace_eq_lem_336 j)).1 (matrix_linear_ne_zero_lem_334 j (by omega)))
        refine ⟨r - artinGaloisDef_1108 δ j r • t, ⟨sub_mem hr.1 (matrix_linear_le_lem_2338 _ (reg j r hr.1) t ht.1), ?_⟩, fun l => ?_⟩
        · rw [submodule_le_lem_148]
          exact ⟨sub_mem hr.2 (matrix_linear_mem_lem_360 _ ht.2), by simp [abs_iff_lem_26, core_arithmetic_eq_lem_1284]⟩
        · rw [map_sub, abs_iff_lem_26, sub_right_comm]
          exact P.matrix_linear_eq_lem_4472 cl.val_eq_lem_308 cl.artinGaloisDef_482 (h l) (by simpa using P.matrix_linear_le_lem_176 cl.val_eq_lem_308 h1 (reg l t ht.1))
    obtain ⟨r, hr, h⟩ := elim m le_rfl
    have h1 : ¬P.suppSumProdDef 1 (artinGaloisDef_1108 δ m r) := fun h' => core_arithmetic_exists_lem_1208 (by simpa using P.matrix_linear_eq_lem_4472 cl.val_eq_lem_308 cl.artinGaloisDef_482 h' (h m))
    have h2 : artinGaloisDef_1108 δ m r ≠ 0 := fun h' => h1 (Or.inl h')
    have h3 := reg m r hr.1
    rw [P.matrix_linear_iff_lem_570 h2] at h1 h3
    exact ⟨(artinGaloisDef_1108 δ m r)⁻¹ • r, ⟨matrix_linear_le_lem_2338 _ (P.core_arithmetic_ne_zero_lem_790 cl h2 (by omega)) r hr.1, matrix_linear_mem_lem_360 _ hr.2⟩,
      by rw [abs_iff_lem_26, inv_mul_cancel₀ h2]⟩
  obtain ⟨t, ht, core_arithmetic_eq_lem_1284⟩ := main i le_rfl
  obtain ⟨h1, h2⟩ := hL k F δ (X.D z) (z ^ E P * (X.D z)⁻¹ ^ i) (z ^ (-E P)) i t ht.2
  rw [hδ, smul_inv_smul₀ h0] at h1 h2
  refine ⟨_, ⟨matrix_linear_mem_lem_1666 (U' := V) (fun u hu => (hloc _ _ _).2 ?_) (fun q hq => hq.1) ht.1, h1⟩, ?_⟩
  · have : P.nat_deg_exists_lem (z ^ E P * (X.D z)⁻¹ ^ i) = E P + i * X.K P := by
      rw [cl.val_eq_lem_308 k F P _ _ (zpow_ne_zero _ h_step_hyp_21172) (pow_ne_zero _ (inv_ne_zero h0)), P.artin_galois_eq_zero_lem_668 cl.val_eq_lem_308 h_step_hyp_21172, hz,
        P.artin_galois_eq_lem_18 cl.val_eq_lem_308 (inv_ne_zero h0), P.artin_galois_eq_lem_9850 cl.val_eq_lem_308 h0, hKP, mul_one]
    simpa using P.matrix_linear_le_lem_176 cl.val_eq_lem_308 (Or.inr this.ge) ((hloc _ _ _).1 hu)
  · rw [h2, ← hδ, core_arithmetic_eq_lem_1284, zpow_neg, inv_pow]
    have := zpow_ne_zero (E P) h_step_hyp_21172
    field_simp

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
