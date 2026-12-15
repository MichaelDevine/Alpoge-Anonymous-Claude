module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart15

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial

namespace MatrixLinearNs112

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
  {R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380}
variable [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] in
theorem artin_galois_mem_lem_260 {x : L} (hx : Transcendental coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x)) (d : Derivation k L L)
    (hd : d x ∈ R.W) {c : L} (hc : c ∈ k⟮x⟯) (hW : c ∈ R.W) : d c ∈ R.W := by
  obtain ⟨a, b, hb, rfl⟩ := artin_galois_eq_lem_1542 hx hc hW
  have hxW : x ∈ R.W := val_iff_lem_396.mpr (artin_galois_eq_lem_1108 hx).le
  have hd' : ∀ p : R.matrixLinearDef_1540[X], d (aeval x p) ∈ R.W := fun p => by
    rw [← aeval_map_algebraMap k, Derivation.map_aeval, derivative_map, aeval_map_algebraMap, smul_eq_mul]
    exact mul_mem (polynomial_rings_prop_of_mvpoly_poly_lem_744 hxW _).1 hd
  have h_le_hyp_12640 : (aeval x b)⁻¹ ∈ R.W := val_iff_lem_396.mpr (by rw [map_inv₀, hb, inv_one])
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  exact mul_mem (pow_mem h_le_hyp_12640 2) (sub_mem (mul_mem (polynomial_rings_prop_of_mvpoly_poly_lem_744 hxW b).1 (hd' a))
    (mul_mem (polynomial_rings_prop_of_mvpoly_poly_lem_744 hxW a).1 (hd' b)))

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] in
private theorem artin_galois_mem_lem_176 (m : ℕ) : (m : L) ∈ R.W ∧ R.combinatoricsGraphDef_30 (m : L) = m := by
  refine ⟨natCast_mem R.W m, ?_⟩
  rw [show (m : L) = ((m : R.W) : L) by simp, artin_galois_eq_zero_lem_502, map_natCast]

omit [IsAlgClosed k] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] in
theorem IsFrame.artin_galois_mem_lem_1104 {x y : L} {n : ℕ} (h : R.IsFrame x fun j : Fin n => y ^ (j : ℕ)) (hy : y ∈ R.W)
    (hs : IsDerivCoeffExistsPred2 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x)) (d : Derivation k L L) (hd : d x ∈ R.W) {f : L} (hf : f ∈ R.W) :
    d f ∈ R.W := by
  classical
  have h_step_hyp_16180 := h.val_fld_4866.transcendental
  have h_step_hyp_4652 : ∀ j : ℕ, y ^ j ∈ R.W := fun j => pow_mem hy j
  obtain ⟨g, h_mem_hyp_906, hgy⟩ := h.sum_eq_lem_1220 (pow_mem hy n)
  have h_step_hyp_11018 : y ^ n = ∑ j : Fin n, (g j : L) * y ^ (j : ℕ) := by
    rw [hgy]
    simp only [Algebra.smul_def]
    rfl
  have matrix_linear_eq_lem_5466 : ∀ j, d (g j : L) ∈ R.W := fun j => artin_galois_mem_lem_260 h_step_hyp_16180 d hd (g j).2 (h_mem_hyp_906 j)
  set u : L := (n : L) * y ^ (n - 1) - ∑ j : Fin n, (g j : L) * ((j : ℕ) : L) * y ^ ((j : ℕ) - 1) with hu
  have key : u * d y = ∑ j : Fin n, y ^ (j : ℕ) * d (g j : L) := by
    have e := congrArg d h_step_hyp_11018
    simp only [Derivation.leibniz_pow, map_sum, Derivation.leibniz, smul_eq_mul, nsmul_eq_mul,
      Finset.sum_add_distrib] at e
    rw [hu, sub_mul, Finset.sum_mul, Finset.sum_congr rfl fun j _ =>
      show (g j : L) * ((j : ℕ) : L) * y ^ ((j : ℕ) - 1) * d y = (g j : L) * (((j : ℕ) : L) * (y ^ ((j : ℕ) - 1) * d y))
        by ring]
    linear_combination e
  set K := coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯
  let gb : Fin n → K := fun j => ⟨R.combinatoricsGraphDef_30 (g j), polynomial_rings_prop_lem_1712 h_step_hyp_16180 (g j).2⟩
  have hgb : ∀ j, algebraMap K MatrixLinearNs380 (gb j) = R.combinatoricsGraphDef_30 (g j) := fun _ => rfl
  let G : K[X] := X ^ n - ∑ j : Fin n, C (gb j) * X ^ (j : ℕ)
  have h_measurable_hyp_90 : G.Monic := monic_X_pow_sub (degree_sum_fin_lt _)
  have h_supp_le_hyp_2 : G.natDegree ≤ n := natDegree_le_of_degree_le
    ((degree_sub_le _ _).trans (max_le (degree_X_pow_le n) (degree_sum_fin_lt _).le))
  have h_step_hyp_19612 : ∀ j : Fin n, (g j : L) * y ^ (j : ℕ) ∈ R.W := fun j => mul_mem (h_mem_hyp_906 j) (h_step_hyp_4652 j)
  have h_tendsto_hyp_40 : aeval (R.combinatoricsGraphDef_30 y) G = 0 := by
    have h0 : R.combinatoricsGraphDef_30 (y ^ n - ∑ j : Fin n, (g j : L) * y ^ (j : ℕ)) = 0 := by
      rw [← h_step_hyp_11018, sub_self, polynomial_rings_eq_zero_lem_280]
    rw [artin_galois_eq_lem_4492 (h_step_hyp_4652 n) (R.W.sum_mem fun j _ => h_step_hyp_19612 j), abs_ne_zero_lem_310,
      sum_mem_lem_1140 fun j _ => h_step_hyp_19612 j] at h0
    simp only [G, map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, hgb]
    rw [← h0]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [polynomial_rings_eq_lem_2366 (h_mem_hyp_906 j) (h_step_hyp_4652 j), abs_ne_zero_lem_310]
  let b := Basis.mk h.linearIndependent h.span_eq_top.ge
  have : FiniteDimensional K MatrixLinearNs380 := Module.Finite.of_basis b
  have hint : IsIntegral K (R.combinatoricsGraphDef_30 y) := .of_finite K _
  have htop : K⟮R.combinatoricsGraphDef_30 y⟯ = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    have hle : Submodule.span K (Set.range fun j : Fin n => R.combinatoricsGraphDef_30 (y ^ (j : ℕ))) ≤
        Subalgebra.toSubmodule (K⟮R.combinatoricsGraphDef_30 y⟯).toSubalgebra := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      show R.combinatoricsGraphDef_30 (y ^ (j : ℕ)) ∈ K⟮R.combinatoricsGraphDef_30 y⟯
      rw [abs_ne_zero_lem_310]
      exact pow_mem (mem_adjoin_simple_self K _) _
    exact hle (h.span_eq_top ▸ Submodule.mem_top)
  have artin_galois_exists_of_submodule_matrix_lem : (minpoly K (R.combinatoricsGraphDef_30 y)).natDegree = n := by
    rw [← adjoin.finrank hint, htop, finrank_top', finrank_eq_card_basis b, Fintype.card_fin]
  have h_deriv_eq_hyp_16 : G = minpoly K (R.combinatoricsGraphDef_30 y) :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) h_measurable_hyp_90 (minpoly.dvd K _ h_tendsto_hyp_40) (h_supp_le_hyp_2.trans artin_galois_exists_of_submodule_matrix_lem.ge)
  have := hs.2
  have hsep : G.Separable := by
    rw [h_deriv_eq_hyp_16]
    exact Algebra.IsSeparable.isSeparable K (R.combinatoricsGraphDef_30 y)
  have diff_deriv_eq_lem_12 : aeval (R.combinatoricsGraphDef_30 y) (derivative G) ≠ 0 := hsep.aeval_derivative_ne_zero h_tendsto_hyp_40
  have h_abs_hyp_36 : ∀ j : Fin n, (g j : L) * ((j : ℕ) : L) * y ^ ((j : ℕ) - 1) ∈ R.W := fun j =>
    mul_mem (mul_mem (h_mem_hyp_906 j) (artin_galois_mem_lem_176 _).1) (h_step_hyp_4652 _)
  have h_step_hyp_14820 : R.combinatoricsGraphDef_30 u = aeval (R.combinatoricsGraphDef_30 y) (derivative G) := by
    rw [hu, artin_galois_eq_lem_4492 (mul_mem (artin_galois_mem_lem_176 n).1 (h_step_hyp_4652 _)) (R.W.sum_mem fun j _ => h_abs_hyp_36 j),
      polynomial_rings_eq_lem_2366 (artin_galois_mem_lem_176 n).1 (h_step_hyp_4652 _), (artin_galois_mem_lem_176 n).2, abs_ne_zero_lem_310,
      sum_mem_lem_1140 fun j _ => h_abs_hyp_36 j]
    simp only [G, derivative_X_pow, derivative_C_mul_X_pow, map_sub, map_mul,
      aeval_C, aeval_X_pow, map_sum, map_natCast, hgb]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [polynomial_rings_eq_lem_2366 (mul_mem (h_mem_hyp_906 j) (artin_galois_mem_lem_176 _).1) (h_step_hyp_4652 _),
      polynomial_rings_eq_lem_2366 (h_mem_hyp_906 j) (artin_galois_mem_lem_176 _).1, (artin_galois_mem_lem_176 _).2, abs_ne_zero_lem_310]
  have hu1 : R.artinGaloisDef_2 u = 1 := polynomial_rings_iff_of_val_lem_4.mp (h_step_hyp_14820 ▸ diff_deriv_eq_lem_12)
  have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu1
  have hdy : d y ∈ R.W := by
    have hS : ∑ j : Fin n, y ^ (j : ℕ) * d (g j : L) ∈ R.W := R.W.sum_mem fun j _ => mul_mem (h_step_hyp_4652 _) (matrix_linear_eq_lem_5466 j)
    have e : d y = (∑ j : Fin n, y ^ (j : ℕ) * d (g j : L)) / u :=
      eq_div_of_mul_eq hu0 (by rw [mul_comm]; exact key)
    rw [e]
    exact (artin_galois_mem_lem_960 hS hu1).1
  obtain ⟨c, h_step_hyp_42952, rfl⟩ := h.sum_eq_lem_1220 hf
  rw [map_sum]
  refine R.W.sum_mem fun j _ => ?_
  rw [Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul]
  exact add_mem (mul_mem (h_step_hyp_42952 j) (mul_mem (artin_galois_mem_lem_176 _).1 (mul_mem (h_step_hyp_4652 _) hdy)))
    (mul_mem (h_step_hyp_4652 _) (artin_galois_mem_lem_260 h_step_hyp_16180 d hd (c j).2 (h_step_hyp_42952 j)))

end MatrixLinearNs112

end Arithmetic2.CurveReduction
