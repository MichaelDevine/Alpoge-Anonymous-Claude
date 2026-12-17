import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_27821 : auxDef_1007 := by
  intro cl hK hD hL k F _ _ _ hc X σ R e e' i hσ s hs
  have := hc.fld_2218
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hloc := (hK k F X).1
  have hz := R.aux_eq_lem_12895 cl.fld_1474
  have h_step_18726 := R.aux_ne_zero_lem_266 cl.fld_1474
  set z := R.aux_sym_350
  have h0 := (X.aux_ne_zero_lem_1183 cl.fld_124 cl.aux_sym_4124 cl.fld_949 cl.fld_1197 R hz).1
  obtain ⟨aux_sym_6589, -⟩ := hL k F X.D (X.D z)⁻¹ (z ^ (-e)) (z ^ (-e')) i s hs.2
  have hδ : ((X.D z)⁻¹ • X.D) z = 1 := by simp [h0]
  generalize (X.D z)⁻¹ • X.D = δ at aux_sym_6589 hδ
  have up : ∀ n f, R.aux_decl_218 n f → R.aux_decl_218 n (σ f) := fun n f h => h.imp (fun h => by simp [h]) fun h => by rwa [hσ]
  have down : ∀ (j : ℕ) n f, R.aux_decl_218 n f → R.aux_decl_218 (n - j) (δ^[j] f) := fun j n f h => by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have := ((hD k F X R z hz).1 0 _ (derivation_lem_2 δ)).1 0 (by norm_num)
        (Or.inr (by simp [hδ, R.aux_lem_603 cl.aux_sym_7194])) _ _ ih
      exact R.aux_lem_27824 (by push_cast; omega) this
  have hε : ∀ j : ℕ, R.aux_decl_218 j ((σ z - z) ^ j) := fun j => by
    induction j with
    | zero => exact Or.inr (by simp [R.aux_lem_603 cl.aux_sym_7194])
    | succ j ih =>
      rw [pow_succ]
      exact R.aux_sym_1014 cl.aux_sym_7194 ih (R.aux_sym_3675 cl.aux_sym_7194 cl.aux_sym_3120 (up _ _ (Or.inr hz.ge)) (Or.inr hz.ge))
  let π := Algebra.TensorProduct.productMap (AlgHom.id k F) σ
  let T : F ⊗[k] F →ₗ[k] F := π.toLinearMap -
    ∑ j ∈ Finset.range i, ((j.factorial : k)⁻¹) • LinearMap.mulRight k ((σ z - z) ^ j) ∘ₗ aux_sym_7426 δ j
  have hT : ∀ s, T s = π s - ∑ j ∈ Finset.range i, algebraMap k F (j.factorial : k)⁻¹ * (aux_sym_7426 δ j s * (σ z - z) ^ j) :=
    fun s => by simp [T, LinearMap.sum_apply, Algebra.smul_def]
  have aux_sym_9572 : ∀ u f, T (u ⊗ₜ f) = u * T (1 ⊗ₜ f) := fun u f => by
    simp only [hT, eq_of_derivation_lem_311, π, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, mul_sub, Finset.mul_sum,
      one_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have aux_sym_9569 : ∀ m j : ℕ, δ^[j] (z ^ m) = m.descFactorial j * z ^ (m - j) := fun m j => by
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
    rw [eq_of_derivation_lem_311, aux_sym_9569, Nat.descFactorial_eq_factorial_mul_choose, map_inv₀, map_natCast]
    push_cast
    field_simp
  have taylor : ∀ d m : ℕ, m + d = i → ∀ f, R.aux_decl_218 m f → R.aux_decl_218 i (T (1 ⊗ₜ f)) := by
    intro d
    induction d with
    | zero =>
      rintro m rfl f hf
      rw [hT]
      refine R.aux_sym_3675 cl.aux_sym_7194 cl.aux_sym_3120 (by simpa [π] using up _ _ hf) (R.sum_mem_of_finset_lem_38 cl.aux_sym_3120 _ _ _ fun j _ => ?_)
      have := R.aux_sym_1014 cl.aux_sym_7194 (R.aux_sym_1816 cl.fld_124 (j.factorial : k)⁻¹)
        (R.aux_sym_1014 cl.aux_sym_7194 (down j _ _ hf) (hε j))
      rw [eq_of_derivation_lem_311, one_mul]
      exact R.aux_lem_27824 (by simp) this
    | succ d ih =>
      intro m hm f hf
      have hp : R.aux_sym_61 (z ^ m) = m := by rw [R.aux_lem_108 cl.aux_sym_7194 h_step_18726, hz, mul_one]
      have h1 : R.aux_decl_218 0 (f * (z ^ m)⁻¹) := by
        simpa using R.aux_sym_1014 cl.aux_sym_7194 hf (Or.inr (by rw [R.aux_eq_lem_15486 cl.aux_sym_7194 (pow_ne_zero _ h_step_18726), hp]) :
          R.aux_decl_218 (-m) (z ^ m)⁻¹)
      have h2 := R.aux_sym_1014 cl.aux_sym_7194 (R.alg_hom_lem_99 cl h1) (Or.inr hp.ge)
      rw [sub_mul, inv_mul_cancel_right₀ (pow_ne_zero _ h_step_18726), ← Algebra.smul_def] at h2
      have := ih (m + 1) (by omega) _ (R.aux_lem_27824 (by push_cast; omega) h2)
      rwa [tmul_sub, tmul_smul, map_sub, map_smul, mono m (by omega), smul_zero, sub_zero] at this
  have aux_sym_5163 : ∀ n : ℤ, R.aux_decl_218 n (z ^ n) := fun n => Or.inr (by rw [R.aux_eq_lem_11419 cl.aux_sym_7194 h_step_18726, hz, mul_one])
  have h1 := of_submodule_lem_39 (p := fun s => R.aux_decl_218 i (T s))
    (fun u hu q hq => by
      rw [aux_sym_9572]
      simpa using R.aux_sym_1014 cl.aux_sym_7194 ((hloc _ _ _).1 hu) (taylor i 0 (by simp) q ((hloc _ _ _).1 hq)))
    (fun s s' h h' => by rw [map_add]; exact cl.aux_sym_3120 k F R _ _ _ h h')
    (aux_mem_lem_1640 (W := aux_decl_367 R 0) (W' := aux_decl_367 R 0)
      (fun f hf => (hloc _ _ _).2 (by simpa using R.aux_sym_1014 cl.aux_sym_7194 (aux_sym_5163 (-e)) ((hloc _ _ _).1 hf)))
      (fun f hf => (hloc _ _ _).2 (by simpa using R.aux_sym_1014 cl.aux_sym_7194 (aux_sym_5163 (-e')) ((hloc _ _ _).1 hf))) hs.1 :
        (z ^ (-e)) ⊗ₜ[k] (z ^ (-e')) * s ∈ _)
  rw [hT, Finset.sum_eq_zero fun j hj => by rw [aux_iff_lem_205.1 aux_sym_6589 j (Finset.mem_range.1 hj), zero_mul, mul_zero],
    sub_zero] at h1
  have h2 := R.aux_sym_1014 cl.aux_sym_7194 (R.aux_sym_1014 cl.aux_sym_7194 (aux_sym_5163 e) (up _ _ (aux_sym_5163 e'))) h1
  have e2 : z ^ e * σ (z ^ e') = π ((z ^ e) ⊗ₜ (z ^ e')) := rfl
  rwa [e2, ← map_mul, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, ← zpow_add₀ h_step_18726, ← zpow_add₀ h_step_18726,
    add_neg_cancel, add_neg_cancel, zpow_zero, ← Algebra.TensorProduct.one_def, one_mul] at h2

end aux_sym_5167.AuxNs6291.AuxNs417
