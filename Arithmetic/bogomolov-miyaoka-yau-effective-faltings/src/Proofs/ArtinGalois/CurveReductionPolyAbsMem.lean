module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart2
public import Proofs.ArtinGalois.CurveReductionIrred42

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [CoreArithmeticNs2252 k K] {σ : WittSubspaceNs8} {ξ υ : K}
  {x : σ.AbsVariant6 → k}

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem poly_abs_mem_lem (u v : K) (q : k[X][Y]) : aevalAeval u v q ∈ adjoin k {u, v} := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine mul_mem ?_ (pow_mem (subset_adjoin _ _ (by simp)) n)
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial m a =>
      rw [aeval_monomial]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (subset_adjoin _ _ (by simp)) m)

namespace WittSubspaceNs8

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem deriv_eq_lem_518 (c : σ.Γ) (j : Fin 3) :
    σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c j =
      aevalAeval ξ υ (coreArithmeticDef_2572 x (σ.s c j)) /
        aevalAeval ξ υ (derivative (mvpolyPolyDef_326 x)) ^ (4 * σ.coreArithmeticDef_362) :=
  rfl

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem artin_galois_eq_of_deriv_lem_6 (hy : aevalAeval ξ υ (derivative (mvpolyPolyDef_326 x)) ≠ 0) (c : σ.Γ) :
    σ.artinGaloisDef_1550 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c =
      aevalAeval ξ υ (coreArithmeticDef_2572 x (σ.s c 1)) / aevalAeval ξ υ (coreArithmeticDef_2572 x (σ.s c 0)) := by
  rw [artinGaloisDef_1550, artinGaloisDef_278, deriv_eq_lem_518, deriv_eq_lem_518, div_div_div_cancel_right₀ (pow_ne_zero _ hy)]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem artin_galois_eq_of_deriv_lem_8 (hy : aevalAeval ξ υ (derivative (mvpolyPolyDef_326 x)) ≠ 0) (c : σ.Γ) :
    σ.artinGaloisDef_428 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c =
      aevalAeval ξ υ (coreArithmeticDef_2572 x (σ.s c 2)) / aevalAeval ξ υ (coreArithmeticDef_2572 x (σ.s c 0)) := by
  rw [artinGaloisDef_428, artinGaloisDef_1564, deriv_eq_lem_518, deriv_eq_lem_518, div_div_div_cancel_right₀ (pow_ne_zero _ hy)]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem Core.artin_galois_ne_zero_lem_702 (h : Core x) (hc : ArtinGaloisNs1122 ξ υ (mvpolyPolyDef_326 x)) (c : σ.Γ) :
    aevalAeval ξ υ (coreArithmeticDef_2572 x (σ.s c 0)) ≠ 0 ∧
      aevalAeval ξ υ (σ.derivDef_90 (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c) ≠ 0 := by
  rw [← mul_ne_zero_iff, ← map_mul, Ne, hc.polynomial_rings_iff_lem_186]
  intro hdvd
  have h1 := CoreArithmeticNs2890.core_arithmetic_eq_zero_of_sum_lem (nat_deg_eq_lem_10 x σ.polynomial_rings_eq_lem_6236) (h.nonzero c) (c := fun _ => 1)
    (by simpa using hdvd)
  exact one_ne_zero (congrFun h1 ())

private theorem Core.artin_galois_prop_of_deriv_lem_8 (h : Core x) (hk : ArtinGaloisNs1268 k σ.coreArithmeticDef_362)
    (hc : ArtinGaloisNs1122 ξ υ (mvpolyPolyDef_326 x)) (hsep : IsDerivCoeffExistsPred2 k ξ)
    (hy : aevalAeval ξ υ (derivative (mvpolyPolyDef_326 x)) ≠ 0) (c : σ.Γ) :
    ArtinGaloisNs1122 (σ.artinGaloisDef_1550 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c) (σ.artinGaloisDef_428 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c)
        (mvpolyPolyDef_636 x c) ∧ IsDerivCoeffExistsPred2 k (σ.artinGaloisDef_1550 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c) := by
  set u := σ.artinGaloisDef_1550 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c with h_step_hyp_27284
  set v := σ.artinGaloisDef_428 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c with h_step_hyp_56988
  obtain ⟨hd, hp⟩ := h.artin_galois_ne_zero_lem_702 hc c
  have hu : u * aevalAeval ξ υ (coreArithmeticDef_2572 x (σ.s c 0)) = aevalAeval ξ υ (coreArithmeticDef_2572 x (σ.s c 1)) := by
    rw [h_step_hyp_27284, artin_galois_eq_of_deriv_lem_6 hy, div_mul_cancel₀ _ hd]
  have core_arithmetic_eq_lem_15176 : v * aevalAeval ξ υ (coreArithmeticDef_2572 x (σ.s c 0)) = aevalAeval ξ υ (coreArithmeticDef_2572 x (σ.s c 2)) := by
    rw [h_step_hyp_56988, artin_galois_eq_of_deriv_lem_8 hy, div_mul_cancel₀ _ hd]
  obtain ⟨h0, -, -, κ, hκ, hN⟩ := h.deriv_eq_zero_lem_76 hc.aeval_eq_zero hu core_arithmetic_eq_lem_15176 hd.isUnit hp.isUnit
  obtain ⟨κ', hκ', hT⟩ := core_arithmetic_eq_lem_21092 (G := mvpolyPolyDef_636 x) (N := coreArithmeticDef_2572 x) hc.aeval_eq_zero hu core_arithmetic_eq_lem_15176
    hd.isUnit hp.isUnit
  have hW : aevalAeval ξ υ (σ.coreArithmeticDef_2314 (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c) ≠ 0 := by
    intro hw
    have h_le_hyp_5262 : κ' = 0 := by
      rw [hw, zero_mul, mul_zero] at hκ'
      exact (mul_eq_zero.1 hκ').resolve_right (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ hp))
    refine hd ?_
    rw [hT _ _ _ (polynomial_rings_prop_lem_674 x c _) (h.transition c (σ.s c 0)), h_le_hyp_5262,
      zero_pow (σ.matrix_linear_lt_lem_62 _).ne', mul_zero]
  set δ := matrixLinearDef_196 k ξ
  have h1 := deriv_eq_lem_636 δ hc.aeval_eq_zero (coreArithmeticDef_2572 x (σ.s c 1))
  have h_deriv_hyp_28 := deriv_eq_lem_636 δ hc.aeval_eq_zero (coreArithmeticDef_2572 x (σ.s c 0))
  rw [artin_galois_eq_lem_9070 hsep, mul_one] at h1 h_deriv_hyp_28
  have hl := congrArg δ hu
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hl
  have h_le_hyp_8298 : aevalAeval ξ υ (σ.coreArithmeticDef_2314 (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c) =
      aevalAeval ξ υ (derivative (mvpolyPolyDef_326 x)) * (aevalAeval ξ υ (coreArithmeticDef_2572 x (σ.s c 0)) ^ 2 * δ u) := by
    simp only [coreArithmeticDef_2314, polynomial_rings_eq_lem_1032, map_sub, map_mul]
    rw [h1, h_deriv_hyp_28]
    linear_combination (aevalAeval ξ υ (coreArithmeticDef_2572 x (σ.s c 0)) * aevalAeval ξ υ (derivative (mvpolyPolyDef_326 x))) *
      hl.symm + (aevalAeval ξ υ (derivative (mvpolyPolyDef_326 x)) * δ (aevalAeval ξ υ (coreArithmeticDef_2572 x (σ.s c 0)))) * hu
  have hδ : δ u ≠ 0 := fun h' => hW (by rw [h_le_hyp_8298, h', mul_zero, mul_zero])
  have artin_galois_eq_lem_9628 : IsDerivCoeffExistsPred2 k u := (artin_galois_iff_lem_552 hsep).2 hδ
  have h_eq_hyp_4880 : ∀ j : Fin 3, aevalAeval ξ υ (coreArithmeticDef_2572 x (σ.s σ.polynomial_rings_eq_lem_6236 j)) /
      aevalAeval ξ υ (coreArithmeticDef_2572 x (σ.s σ.polynomial_rings_eq_lem_6236 0)) ∈ adjoin k {u, v} := by
    intro j
    rw [hN, hN, σ.prop_fld_1860, σ.prop_fld_1860, mul_div_mul_right _ _ (pow_ne_zero _ hκ.ne_zero)]
    exact div_mem (poly_abs_mem_lem u v _) (poly_abs_mem_lem u v _)
  have core_arithmetic_exists_lem_828 := (h.artin_galois_ne_zero_lem_702 hc σ.polynomial_rings_eq_lem_6236).1
  have hξ : ξ = aevalAeval ξ υ (coreArithmeticDef_2572 x (σ.s σ.polynomial_rings_eq_lem_6236 1)) /
      aevalAeval ξ υ (coreArithmeticDef_2572 x (σ.s σ.polynomial_rings_eq_lem_6236 0)) := by
    have := hc.polynomial_rings_iff_lem_186.2 h.val_fld_3562
    rw [map_sub, map_mul, aevalAeval_C, aeval_X, sub_eq_zero] at this
    rw [this, mul_div_cancel_right₀ _ core_arithmetic_exists_lem_828]
  have h_mem_hyp_920 : υ = aevalAeval ξ υ (coreArithmeticDef_2572 x (σ.s σ.polynomial_rings_eq_lem_6236 2)) /
      aevalAeval ξ υ (coreArithmeticDef_2572 x (σ.s σ.polynomial_rings_eq_lem_6236 0)) := by
    have := hc.polynomial_rings_iff_lem_186.2 h.zmodDef_402
    rw [map_sub, map_mul, aevalAeval_Y, sub_eq_zero] at this
    rw [this, mul_div_cancel_right₀ _ core_arithmetic_exists_lem_828]
  have htop : adjoin k {u, v} = ⊤ := by
    refine top_le_iff.1 (hc.artin_galois_eq_lem_5068 ▸ adjoin_le_iff.2
      (Set.insert_subset_iff.2 ⟨?_, Set.singleton_subset_iff.2 ?_⟩))
    · exact (congrArg (· ∈ adjoin k {u, v}) hξ).mpr (h_eq_hyp_4880 1)
    · exact (congrArg (· ∈ adjoin k {u, v}) h_mem_hyp_920).mpr (h_eq_hyp_4880 2)
  exact ⟨artin_galois_prop_of_irred_lem_2 artin_galois_eq_lem_9628.1 (nat_deg_eq_lem_10 x c) h0 htop
    (irred_prop_lem_42 (nat_deg_eq_lem_10 x c) (h.irreducible hk c)), artin_galois_eq_lem_9628⟩

theorem Core.nat_deg_eq_lem_198 (h : Core x) (hk : ArtinGaloisNs1268 k σ.coreArithmeticDef_362) (hc : ArtinGaloisNs1122 ξ υ (mvpolyPolyDef_326 x)) :
    σ.ArtinGaloisNs640 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) := by
  have hn : (finrank k⟮ξ⟯ K : k) ≠ 0 := by
    rw [← hc.natDegree_eq, nat_deg_eq_lem_148]
    exact hk _ (by have := polynomial_rings_le_lem_472 σ; omega) le_rfl
  have hsep : IsDerivCoeffExistsPred2 k ξ := artin_galois_prop_of_finrank_lem_14 hc.transcendental hc.artin_galois_eq_lem_5068 hn
  have hy := hc.deriv_iff_lem_8.2 hsep
  have core_arithmetic_exists_lem_828 := (h.artin_galois_ne_zero_lem_702 hc σ.polynomial_rings_eq_lem_6236).1
  refine ⟨nat_deg_eq_lem_10 x, nat_deg_eq_lem_148 x, polynomial_rings_eq_lem_4630 x, fun c => ?_,
    fun c => (h.artin_galois_prop_of_deriv_lem_8 hk hc hsep hy c).1, fun c => (h.artin_galois_prop_of_deriv_lem_8 hk hc hsep hy c).2, ?_, ?_⟩
  · rw [deriv_eq_lem_518]
    exact div_ne_zero (h.artin_galois_ne_zero_lem_702 hc c).1 (pow_ne_zero _ hy)
  · have := hc.polynomial_rings_iff_lem_186.2 h.val_fld_3562
    rw [map_sub, map_mul, aevalAeval_C, aeval_X, sub_eq_zero] at this
    rw [artin_galois_eq_of_deriv_lem_6 hy, this, mul_div_cancel_right₀ _ core_arithmetic_exists_lem_828]
  · have := hc.polynomial_rings_iff_lem_186.2 h.zmodDef_402
    rw [map_sub, map_mul, aevalAeval_Y, sub_eq_zero] at this
    rw [artin_galois_eq_of_deriv_lem_8 hy, this, mul_div_cancel_right₀ _ core_arithmetic_exists_lem_828]

end WittSubspaceNs8

end Arithmetic2.CurveReduction
