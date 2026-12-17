import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Valuation.ValuationRingHomAlgHomEq
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

theorem aux_lem_14962 : auxDef_7397 := by
  intro hA hK hC hP aux_sym_5952 L Ω F _ _ _ _ _ _ t hb hg C r d₀ d a₀ a hs b q e c hq he
  obtain ⟨hu, ⟨w, hw, hwu⟩, hint⟩ := (hA.mean L Ω t hb).aux_sym_4795 C.N b
  obtain ⟨d0, aux_sym_1254, -⟩ := hC L Ω t hb C.N b d₀ hs.aux_sym_6637.1 hs.aux_sym_6637.2 w hw hwu
  obtain ⟨-, aux_sym_7167, -, -, aux_sym_4350⟩ := aux_sym_5952 L Ω F t hb hg C r d₀ d a₀ a hs
  have keep := (hK L Ω t hb C.N).2
  have n0 := (keep d₀ (.inr hs.aux_sym_6637.1) fun c => ⟨0, by rw [hs.aux_sym_6637.2, map_zero]⟩).1 w hw
  have n1 := fun i => (keep (d i) (.inl (hs.aux_sym_648 i).1) (hs.aux_sym_648 i).2).1 w hw
  have bne : ∀ {x : Ω}, x ≠ 0 → b.1 x ≠ 0 := fun h => (Valuation.ne_zero_iff _).2 h
  have hc0 : ∀ j, c j ≠ 0 := fun j h => hq.on.lin_indep_lem.ne_zero j (by rw [h, zero_smul])
  have h_step_14299 : ∀ j, q j ∈ C.X.R 2 0 := fun j => hq.span ▸ Submodule.subset_span ⟨j, rfl⟩
  have hν : ∀ j, C.ν 2 b (q j) = (b.1 (c j))⁻¹ := fun j => by
    have := hq.on.smul (c j)⁻¹ (Submodule.subset_span ⟨j, rfl⟩)
    rwa [hq.on.apply, mul_one, inv_smul_smul₀ (hc0 j), map_inv₀] at this
  have aux_sym_6188 : ∀ j, ∀ y ∈ C.N.1, b.1 y ≤ C.ν 2 b (q j) → y ∈ b.1.integer := fun j y hy h => by
    rcases eq_or_ne y 0 with rfl | h0
    · exact zero_mem _
    obtain ⟨n, hn⟩ := hint y hy
    have h1 := aux_sym_6850 (pos_iff_ne_zero.2 (bne h0)) h
    rw [hν, aux_eq_lem_503, hn] at h1
    have h2 : (-1 : ℝ) < n := lt_of_mul_lt_mul_right (by linarith [(hq.size j).2]) hu.le
    have h3 : (0 : ℝ) ≤ n := by exact_mod_cast (by exact_mod_cast h2 : (-1 : ℤ) < n)
    exact (iff_of_nnreal_lem_7 one_ne_zero (bne h0)).1 (by rw [aux_sym_1385, hn]; positivity)
  obtain ⟨x, x0, h_step_43117, xl, hx⟩ : ∃ x, x ≠ 0 ∧ x ∈ C.N.1 ∧ aux_sym_6360 (b.1 x) = (if C.aux_sym_8606 b then 0 else b.aux_sym_303 C.N) ∧
      (if C.aux_sym_8606 b then 1 else w) = x := by
    split_ifs
    · exact ⟨1, one_ne_zero, one_mem _, by rw [map_one, aux_sym_1385], rfl⟩
    · refine ⟨w, ?_, hw, hwu, rfl⟩
      rintro rfl
      rw [map_zero, aux_sym_3619] at hwu
      exact hu.ne hwu
  have aux_sym_5331 := fun j => hP L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu _ (h_step_14299 j)
  have rat := fun j => aux_sym_7167 _ (h_step_14299 j) fun γ => hq.inv γ j
  rw [hx] at aux_sym_5331
  have key : x / d₀ w * aux_sym_211 C.X a₀ a q ∈ b.1.integer := by
    let B : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω := Matrix.of fun i j => aux_sym_1211 C.X (Matrix.vecCons a₀ a i) (q j)
    let k : Fin (r + 1) → Ω := Matrix.vecCons 0 fun i => -(d i w / d₀ w)
    have h1 := Matrix.det_eq_of_forall_row_eq_smul_add_const (A := Matrix.of fun i j => B i j + k i * B 0 j) (B := B)
      k 0 rfl fun _ _ => rfl
    have h2 := Matrix.det_mul_column (Matrix.vecCons (x / d₀ w) 1) (Matrix.of fun i j => B i j + k i * B 0 j)
    rw [h1, Fin.prod_univ_succ] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.one_apply, prod_const_one, mul_one] at h2
    rw [aux_sym_211, ← h2, Matrix.det_apply']
    refine sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ => ?_)
    refine Fin.cases ?_ (fun i => ?_) (σ j)
    · simpa [B, k] using aux_sym_6188 j _ (mul_mem (div_mem h_step_43117 n0) (rat j).1) (aux_sym_5331 j).1
    · simpa [B, k, sub_eq_add_neg] using
        aux_sym_6188 j _ (sub_mem ((rat j).2 i) (mul_mem (div_mem (n1 i) n0) (rat j).1)) ((aux_sym_5331 j).2 i)
  obtain ⟨-, q0, aux_sym_6258⟩ := aux_sym_4350 q hq.span
  choose g hg' using fun i => AuxNs3290.aux_sym_143 (e i) (hq.span ▸ he ▸ Submodule.subset_span ⟨i, rfl⟩ :
    e i ∈ Submodule.span Ω (Set.range q))
  have e1 : aux_sym_211 C.X a₀ a e = (Matrix.of g).det * aux_sym_211 C.X a₀ a q := by
    rw [← aux_sym_6258]
    exact congrArg _ (funext hg')
  have aux_sym_6713 : (Matrix.of g).det ≠ 0 := left_ne_zero_of_mul (e1 ▸ (aux_sym_4350 e he).2.1)
  have e2 : aux_sym_10069 Ω (C.ν 2 b) e = (∏ j, b.1 (c j))⁻¹ * b.1 (Matrix.of g).det := by
    rw [← map_prod, ← map_inv₀, ← map_mul, ← prod_inv_distrib, ← Matrix.det_mul_row,
      ← (hA.norm Ω F F b.1).aux_sym_3275 _ _ _ _ hq.on]
    refine congrArg _ (funext fun i => (hg' i).trans (sum_congr rfl fun j _ => ?_))
    rw [smul_smul, Matrix.of_apply, Matrix.of_apply, mul_comm, mul_inv_cancel_left₀ (hc0 j)]
  have h5 := (iff_of_nnreal_lem_7 one_ne_zero (bne (mul_ne_zero (div_ne_zero x0 d0) q0))).2 key
  rw [aux_sym_1385, map_mul, aux_lem_10854 (bne (div_ne_zero x0 d0)) (bne q0), div_eq_mul_inv, map_mul,
    aux_lem_10854 (bne x0) (bne (inv_ne_zero d0)), map_inv₀, aux_eq_lem_503, aux_sym_1254, xl] at h5
  rw [aux_sym_3781, e1, e2, map_mul, aux_lem_10854 (bne aux_sym_6713) (bne q0),
    aux_lem_10854 (inv_ne_zero (prod_ne_zero_iff.2 fun j _ => bne (hc0 j))) (bne aux_sym_6713), aux_eq_lem_503,
    sum_prod_eq_of_nnreal_lem _ _ fun j _ => bne (hc0 j)]
  linarith

end aux_sym_5167.AuxNs6291.AuxNs3879
