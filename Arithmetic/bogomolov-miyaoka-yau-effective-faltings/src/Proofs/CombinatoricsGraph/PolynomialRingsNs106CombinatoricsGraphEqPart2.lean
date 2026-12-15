import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem combinatorics_graph_eq_lem_5266 : IsMatrixLinearEqPred116 := by
  intro cl hK hD hL k F _ _ _ hc X σ R e e' i hσ s hs
  have := hc.val_fld_5046
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hloc := (hK k F X).1
  have hz := R.matrix_linear_exists_lem_1188 cl.val_fld_3306
  have h_step_hyp_21172 := R.matrix_linear_ne_zero_lem_230 cl.val_fld_3306
  set z := R.polynomial_rings_exists_lem_18
  have h0 := (X.matrix_linear_ne_zero_lem_864 cl.val_fld_270 cl.val_fld_2444 cl.val_fld_2134 cl.val_fld_2682 R hz).1
  obtain ⟨core_arithmetic_eq_lem_15176, -⟩ := hL k F X.D (X.D z)⁻¹ (z ^ (-e)) (z ^ (-e')) i s hs.2
  have hδ : ((X.D z)⁻¹ • X.D) z = 1 := by simp [h0]
  generalize (X.D z)⁻¹ • X.D = δ at core_arithmetic_eq_lem_15176 hδ
  have up : ∀ n f, R.suppSumProdDef n f → R.suppSumProdDef n (σ f) := fun n f h => h.imp (fun h => by simp [h]) fun h => by rwa [hσ]
  have down : ∀ (j : ℕ) n f, R.suppSumProdDef n f → R.suppSumProdDef (n - j) (δ^[j] f) := fun j n f h => by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have := ((hD k F X R z hz).1 0 _ (matrix_linear_eq_lem_294 δ)).1 0 (by norm_num)
        (Or.inr (by simp [hδ, R.artin_galois_eq_zero_lem_10 cl.val_eq_lem_308])) _ _ ih
      exact R.sum_mem_lem_1812 (by push_cast; omega) this
  have hε : ∀ j : ℕ, R.suppSumProdDef j ((σ z - z) ^ j) := fun j => by
    induction j with
    | zero => exact Or.inr (by simp [R.artin_galois_eq_zero_lem_10 cl.val_eq_lem_308])
    | succ j ih =>
      rw [pow_succ]
      exact R.matrix_linear_le_lem_176 cl.val_eq_lem_308 ih (R.matrix_linear_eq_lem_4472 cl.val_eq_lem_308 cl.artinGaloisDef_482 (up _ _ (Or.inr hz.ge)) (Or.inr hz.ge))
  let π := Algebra.TensorProduct.productMap (AlgHom.id k F) σ
  let T : F ⊗[k] F →ₗ[k] F := π.toLinearMap -
    ∑ j ∈ Finset.range i, ((j.factorial : k)⁻¹) • LinearMap.mulRight k ((σ z - z) ^ j) ∘ₗ artinGaloisDef_1108 δ j
  have hT : ∀ s, T s = π s - ∑ j ∈ Finset.range i, algebraMap k F (j.factorial : k)⁻¹ * (artinGaloisDef_1108 δ j s * (σ z - z) ^ j) :=
    fun s => by simp [T, LinearMap.sum_apply, Algebra.smul_def]
  have val_fld_5822 : ∀ u f, T (u ⊗ₜ f) = u * T (1 ⊗ₜ f) := fun u f => by
    simp only [hT, matrix_linear_eq_lem_5928, π, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, mul_sub, Finset.mul_sum,
      one_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have tensorPower : ∀ m j : ℕ, δ^[j] (z ^ m) = m.descFactorial j * z ^ (m - j) := fun m j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Nat.descFactorial_succ, Derivation.leibniz, Derivation.leibniz_pow, hδ]
      simp [Nat.sub_sub]
      ring
  have mono : ∀ m < i, T (1 ⊗ₜ (z ^ m)) = 0 := fun m hm => by
    have e1 : π (1 ⊗ₜ (z ^ m)) = (σ z - z + z) ^ m := by simp [π]
    rw [hT, e1, add_pow, sub_eq_zero, Finset.sum_subset (Finset.range_subset_range.2 (by omega : m + 1 ≤ i))
      fun j _ hj => by simp [Nat.choose_eq_zero_of_lt (by simpa using hj : m < j)]]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (j.factorial : F) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    rw [matrix_linear_eq_lem_5928, tensorPower, Nat.descFactorial_eq_factorial_mul_choose, map_inv₀, map_natCast]
    push_cast
    field_simp
  have taylor : ∀ d m : ℕ, m + d = i → ∀ f, R.suppSumProdDef m f → R.suppSumProdDef i (T (1 ⊗ₜ f)) := by
    intro d
    induction d with
    | zero =>
      rintro m rfl f hf
      rw [hT]
      refine R.matrix_linear_eq_lem_4472 cl.val_eq_lem_308 cl.artinGaloisDef_482 (by simpa [π] using up _ _ hf) (R.sum_mem_lem_1008 cl.artinGaloisDef_482 _ _ _ fun j _ => ?_)
      have := R.matrix_linear_le_lem_176 cl.val_eq_lem_308 (R.artin_galois_eq_lem_1500 cl.val_fld_270 (j.factorial : k)⁻¹)
        (R.matrix_linear_le_lem_176 cl.val_eq_lem_308 (down j _ _ hf) (hε j))
      rw [matrix_linear_eq_lem_5928, one_mul]
      exact R.sum_mem_lem_1812 (by simp) this
    | succ d ih =>
      intro m hm f hf
      have hp : R.nat_deg_exists_lem (z ^ m) = m := by rw [R.artin_galois_eq_lem_18 cl.val_eq_lem_308 h_step_hyp_21172, hz, mul_one]
      have h1 : R.suppSumProdDef 0 (f * (z ^ m)⁻¹) := by
        simpa using R.matrix_linear_le_lem_176 cl.val_eq_lem_308 hf (Or.inr (by rw [R.artin_galois_eq_lem_9850 cl.val_eq_lem_308 (pow_ne_zero _ h_step_hyp_21172), hp]) :
          R.suppSumProdDef (-m) (z ^ m)⁻¹)
      have h2 := R.matrix_linear_le_lem_176 cl.val_eq_lem_308 (R.core_arithmetic_eq_lem_11278 cl h1) (Or.inr hp.ge)
      rw [sub_mul, inv_mul_cancel_right₀ (pow_ne_zero _ h_step_hyp_21172), ← Algebra.smul_def] at h2
      have := ih (m + 1) (by omega) _ (R.sum_mem_lem_1812 (by push_cast; omega) h2)
      rwa [tmul_sub, tmul_smul, map_sub, map_smul, mono m (by omega), smul_zero, sub_zero] at this
  have coreArithmeticDef_1360 : ∀ n : ℤ, R.suppSumProdDef n (z ^ n) := fun n => Or.inr (by rw [R.artin_galois_eq_zero_lem_668 cl.val_eq_lem_308 h_step_hyp_21172, hz, mul_one])
  have h1 := matrix_linear_prop_of_submodule_lem_96 (p := fun s => R.suppSumProdDef i (T s))
    (fun u hu q hq => by
      rw [val_fld_5822]
      simpa using R.matrix_linear_le_lem_176 cl.val_eq_lem_308 ((hloc _ _ _).1 hu) (taylor i 0 (by simp) q ((hloc _ _ _).1 hq)))
    (fun s s' h h' => by rw [map_add]; exact cl.artinGaloisDef_482 k F R _ _ _ h h')
    (matrix_linear_mem_lem_1666 (W := core_arithmetic_eq_lem_236 R 0) (W' := core_arithmetic_eq_lem_236 R 0)
      (fun f hf => (hloc _ _ _).2 (by simpa using R.matrix_linear_le_lem_176 cl.val_eq_lem_308 (coreArithmeticDef_1360 (-e)) ((hloc _ _ _).1 hf)))
      (fun f hf => (hloc _ _ _).2 (by simpa using R.matrix_linear_le_lem_176 cl.val_eq_lem_308 (coreArithmeticDef_1360 (-e')) ((hloc _ _ _).1 hf))) hs.1 :
        (z ^ (-e)) ⊗ₜ[k] (z ^ (-e')) * s ∈ _)
  rw [hT, Finset.sum_eq_zero fun j hj => by rw [mvpoly_poly_submodule_eq_zero_lem.1 core_arithmetic_eq_lem_15176 j (Finset.mem_range.1 hj), zero_mul, mul_zero],
    sub_zero] at h1
  have h2 := R.matrix_linear_le_lem_176 cl.val_eq_lem_308 (R.matrix_linear_le_lem_176 cl.val_eq_lem_308 (coreArithmeticDef_1360 e) (up _ _ (coreArithmeticDef_1360 e'))) h1
  have e2 : z ^ e * σ (z ^ e') = π ((z ^ e) ⊗ₜ (z ^ e')) := rfl
  rwa [e2, ← map_mul, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, ← zpow_add₀ h_step_hyp_21172, ← zpow_add₀ h_step_hyp_21172,
    add_neg_cancel, add_neg_cancel, zpow_zero, ← Algebra.TensorProduct.one_def, one_mul] at h2

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
