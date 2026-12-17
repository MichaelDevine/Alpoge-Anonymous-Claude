module
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq12

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial

namespace AuxNs353

variable {k L aux_sym_1352 aux_sym_1288 : Type} [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]
  {R : AuxNs353 k L aux_sym_1352 aux_sym_1288}
variable [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288]

omit [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288] in
theorem mem_of_derivation_lem_12 {x : L} (hx : Transcendental aux_sym_1352 (R.aux_sym_269 x)) (d : Derivation k L L)
    (hd : d x ∈ R.W) {c : L} (hc : c ∈ k⟮x⟯) (hW : c ∈ R.W) : d c ∈ R.W := by
  obtain ⟨a, b, hb, rfl⟩ := poly_aeval_eq_lem_4 hx hc hW
  have hxW : x ∈ R.W := aux_iff_lem_1694.mpr (aux_eq_lem_1877 hx).le
  have hd' : ∀ p : R.algHomComapDef_15[X], d (aeval x p) ∈ R.W := fun p => by
    rw [← aeval_map_algebraMap k, Derivation.map_aeval, derivative_map, aeval_map_algebraMap, smul_eq_mul]
    exact mul_mem (aux_lem_21921 hxW _).1 hd
  have h_step_45370 : (aeval x b)⁻¹ ∈ R.W := aux_iff_lem_1694.mpr (by rw [map_inv₀, hb, inv_one])
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  exact mul_mem (pow_mem h_step_45370 2) (sub_mem (mul_mem (aux_lem_21921 hxW b).1 (hd' a))
    (mul_mem (aux_lem_21921 hxW a).1 (hd' b)))

omit [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288] in
private theorem aux_eq_lem_2061 (m : ℕ) : (m : L) ∈ R.W ∧ R.aux_sym_269 (m : L) = m := by
  refine ⟨natCast_mem R.W m, ?_⟩
  rw [show (m : L) = ((m : R.W) : L) by simp, aux_eq_lem_8651, map_natCast]

omit [IsAlgClosed k] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288] in
theorem AuxNs564.mem_of_derivation_lem_44 {x y : L} {n : ℕ} (h : R.AuxNs564 x fun j : Fin n => y ^ (j : ℕ)) (hy : y ∈ R.W)
    (hs : auxDef_12956 aux_sym_1352 (R.aux_sym_269 x)) (d : Derivation k L L) (hd : d x ∈ R.W) {f : L} (hf : f ∈ R.W) :
    d f ∈ R.W := by
  classical
  have h_step_14262 := h.fld_2138.transcendental
  have h_step_4077 : ∀ j : ℕ, y ^ j ∈ R.W := fun j => pow_mem hy j
  obtain ⟨g, h_step_11129, hgy⟩ := h.sum_lem_116 (pow_mem hy n)
  have h_step_9680 : y ^ n = ∑ j : Fin n, (g j : L) * y ^ (j : ℕ) := by
    rw [hgy]
    simp only [Algebra.smul_def]
    rfl
  have aux_sym_4448 : ∀ j, d (g j : L) ∈ R.W := fun j => mem_of_derivation_lem_12 h_step_14262 d hd (g j).2 (h_step_11129 j)
  set u : L := (n : L) * y ^ (n - 1) - ∑ j : Fin n, (g j : L) * ((j : ℕ) : L) * y ^ ((j : ℕ) - 1) with hu
  have key : u * d y = ∑ j : Fin n, y ^ (j : ℕ) * d (g j : L) := by
    have e := congrArg d h_step_9680
    simp only [Derivation.leibniz_pow, map_sum, Derivation.leibniz, smul_eq_mul, nsmul_eq_mul,
      Finset.sum_add_distrib] at e
    rw [hu, sub_mul, Finset.sum_mul, Finset.sum_congr rfl fun j _ =>
      show (g j : L) * ((j : ℕ) : L) * y ^ ((j : ℕ) - 1) * d y = (g j : L) * (((j : ℕ) : L) * (y ^ ((j : ℕ) - 1) * d y))
        by ring]
    linear_combination e
  set K := aux_sym_1352⟮R.aux_sym_269 x⟯
  let gb : Fin n → K := fun j => ⟨R.aux_sym_269 (g j), aux_lem_28227 h_step_14262 (g j).2⟩
  have hgb : ∀ j, algebraMap K aux_sym_1288 (gb j) = R.aux_sym_269 (g j) := fun _ => rfl
  let G : K[X] := X ^ n - ∑ j : Fin n, C (gb j) * X ^ (j : ℕ)
  have h_step_40784 : G.Monic := monic_X_pow_sub (degree_sum_fin_lt _)
  have h_step_53182 : G.natDegree ≤ n := natDegree_le_of_degree_le
    ((degree_sub_le _ _).trans (max_le (degree_X_pow_le n) (degree_sum_fin_lt _).le))
  have h_step_17368 : ∀ j : Fin n, (g j : L) * y ^ (j : ℕ) ∈ R.W := fun j => mul_mem (h_step_11129 j) (h_step_4077 j)
  have h_step_17485 : aeval (R.aux_sym_269 y) G = 0 := by
    have h0 : R.aux_sym_269 (y ^ n - ∑ j : Fin n, (g j : L) * y ^ (j : ℕ)) = 0 := by
      rw [← h_step_9680, sub_self, aux_eq_zero_lem_1071]
    rw [aux_eq_lem_7224 (h_step_4077 n) (R.W.sum_mem fun j _ => h_step_17368 j), aux_eq_lem_15916,
      sum_eq_of_finset_lem_95 fun j _ => h_step_17368 j] at h0
    simp only [G, map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, hgb]
    rw [← h0]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [aux_eq_lem_5377 (h_step_11129 j) (h_step_4077 j), aux_eq_lem_15916]
  let b := Basis.mk h.linearIndependent h.span_eq_top.ge
  have : FiniteDimensional K aux_sym_1288 := Module.Finite.of_basis b
  have hint : IsIntegral K (R.aux_sym_269 y) := .of_finite K _
  have htop : K⟮R.aux_sym_269 y⟯ = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    have hle : Submodule.span K (Set.range fun j : Fin n => R.aux_sym_269 (y ^ (j : ℕ))) ≤
        Subalgebra.toSubmodule (K⟮R.aux_sym_269 y⟯).toSubalgebra := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      show R.aux_sym_269 (y ^ (j : ℕ)) ∈ K⟮R.aux_sym_269 y⟯
      rw [aux_eq_lem_15916]
      exact pow_mem (mem_adjoin_simple_self K _) _
    exact hle (h.span_eq_top ▸ Submodule.mem_top)
  have aux_sym_2099 : (minpoly K (R.aux_sym_269 y)).natDegree = n := by
    rw [← adjoin.finrank hint, htop, finrank_top', finrank_eq_card_basis b, Fintype.card_fin]
  have h_step_25590 : G = minpoly K (R.aux_sym_269 y) :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) h_step_40784 (minpoly.dvd K _ h_step_17485) (h_step_53182.trans aux_sym_2099.ge)
  have := hs.2
  have hsep : G.Separable := by
    rw [h_step_25590]
    exact Algebra.IsSeparable.isSeparable K (R.aux_sym_269 y)
  have aux_sym_2511 : aeval (R.aux_sym_269 y) (derivative G) ≠ 0 := hsep.aeval_derivative_ne_zero h_step_17485
  have h_step_12338 : ∀ j : Fin n, (g j : L) * ((j : ℕ) : L) * y ^ ((j : ℕ) - 1) ∈ R.W := fun j =>
    mul_mem (mul_mem (h_step_11129 j) (aux_eq_lem_2061 _).1) (h_step_4077 _)
  have h_step_13070 : R.aux_sym_269 u = aeval (R.aux_sym_269 y) (derivative G) := by
    rw [hu, aux_eq_lem_7224 (mul_mem (aux_eq_lem_2061 n).1 (h_step_4077 _)) (R.W.sum_mem fun j _ => h_step_12338 j),
      aux_eq_lem_5377 (aux_eq_lem_2061 n).1 (h_step_4077 _), (aux_eq_lem_2061 n).2, aux_eq_lem_15916,
      sum_eq_of_finset_lem_95 fun j _ => h_step_12338 j]
    simp only [G, derivative_X_pow, derivative_C_mul_X_pow, map_sub, map_mul,
      aeval_C, aeval_X_pow, map_sum, map_natCast, hgb]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aux_eq_lem_5377 (mul_mem (h_step_11129 j) (aux_eq_lem_2061 _).1) (h_step_4077 _),
      aux_eq_lem_5377 (h_step_11129 j) (aux_eq_lem_2061 _).1, (aux_eq_lem_2061 _).2, aux_eq_lem_15916]
  have hu1 : R.valuationDef u = 1 := aux_iff_lem_649.mp (h_step_13070 ▸ aux_sym_2511)
  have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu1
  have hdy : d y ∈ R.W := by
    have hS : ∑ j : Fin n, y ^ (j : ℕ) * d (g j : L) ∈ R.W := R.W.sum_mem fun j _ => mul_mem (h_step_4077 _) (aux_sym_4448 j)
    have e : d y = (∑ j : Fin n, y ^ (j : ℕ) * d (g j : L)) / u :=
      eq_div_of_mul_eq hu0 (by rw [mul_comm]; exact key)
    rw [e]
    exact (aux_eq_lem_11679 hS hu1).1
  obtain ⟨c, h_step_37944, rfl⟩ := h.sum_lem_116 hf
  rw [map_sum]
  refine R.W.sum_mem fun j _ => ?_
  rw [Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul]
  exact add_mem (mul_mem (h_step_37944 j) (mul_mem (aux_eq_lem_2061 _).1 (mul_mem (h_step_4077 _) hdy)))
    (mul_mem (h_step_4077 _) (mem_of_derivation_lem_12 h_step_14262 d hd (c j).2 (h_step_37944 j)))

end AuxNs353

end aux_sym_5167.aux_sym_3096
