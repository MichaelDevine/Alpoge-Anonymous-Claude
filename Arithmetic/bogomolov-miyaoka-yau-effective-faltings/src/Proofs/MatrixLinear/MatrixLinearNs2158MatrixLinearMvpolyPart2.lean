import Proofs.ArtinGalois.MatrixLinearNs2158PolynomialRingsExistsPart2
import Proofs.MatrixLinear.MatrixLinearNs2158SumNeZeroPart2
import Proofs.CoreArithmetic.MatrixLinearNs2158ConvexMeasureNonemptyPart2

noncomputable section

open MvPolynomial

namespace Arithmetic2.Hyperbolic.MatrixLinearNs2158

open Arithmetic2.Hyperbolic

theorem matrix_linear_prop_of_mvpoly_poly_lem_338 (hD : NormStruct2) {k K κ ι : Type} [Field k] [Algebra k ℂ]
    [Field K] [Algebra k K]
    [Fintype κ] [Fintype ι] {n : ℕ} {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k}
    {Z : CombinatoricsGraphNs30 n}
    {c : ι → ℂ} {F : ι → Polynomial (MvPolynomial (Fin n) k)}
    {G : κ → Polynomial (MvPolynomial (Fin n) k)}
    {B : ℝ}
    (h_step_hyp_26672 : ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B],
      IsReduced (TensorProduct k ℂ B))
    (IsConvexMeasureExistsPred82 : PolynomialRingsNs1774 ξ t Δ Z) (hc : LinearIndependent k c)
    (hB : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ‖∑ a, c a * abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 (F a)) p‖ ^ 2 ≤
      B * matrixNormSumDef fun j => abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 (G j)) p)
    (O : ValuationSubring K) (hO : ∀ a : k, algebraMap k K a ∈ O) (a0 : ι)
    (core_arithmetic_eq_zero_lem_46 : mvpolyPolyDef_778 ξ t (F a0) ≠ 0)
    (hu : ∀ a, mvpolyPolyDef_778 ξ t (F a) / mvpolyPolyDef_778 ξ t (F a0) ∈ O)
    (hw : ∀ j, O.valuation (mvpolyPolyDef_778 ξ t (G j) / mvpolyPolyDef_778 ξ t (F a0)) < 1) : False := by
  classical
  set linear_recurrence_eq_lem_96 := mvpolyPolyDef_778 ξ t (F a0) with h_step_hyp_38008
  set u : ι → K := fun a => mvpolyPolyDef_778 ξ t (F a) / linear_recurrence_eq_lem_96 with h_step_hyp_42056
  set w : κ → K := fun j => mvpolyPolyDef_778 ξ t (G j) / linear_recurrence_eq_lem_96 with h_step_hyp_24272
  set val_fld_48 : Fin n → K := fun i => if ξ i ∈ O then ξ i else (ξ i)⁻¹ with h_step_hyp_27512
  set t' : K := if t ∈ O then t else t⁻¹ with h_step_hyp_34364
  have h_mem_hyp_2298 : ∀ i, val_fld_48 i ∈ O := fun i => by
    simp only [h_step_hyp_27512]
    split_ifs with h
    exacts [h, (O.mem_or_inv_mem _).resolve_left h]
  have h_mem_hyp_692 : t' ∈ O := by
    simp only [h_step_hyp_34364]
    split_ifs with h
    exacts [h, (O.mem_or_inv_mem _).resolve_left h]
  set complex_analytic_eq_lem_98 : Set K := Set.range u ∪ Set.range w ∪ Set.range val_fld_48 ∪ {t'} with h_ideal_mem_hyp_38
  set A : Subalgebra k K := Algebra.adjoin k complex_analytic_eq_lem_98 with h_step_hyp_60346
  have hgf : complex_analytic_eq_lem_98.Finite :=
    (((Set.finite_range u).union (Set.finite_range w)).union (Set.finite_range val_fld_48)).union
      (Set.finite_singleton t')
  have : Algebra.FiniteType k A := by
    rw [← Subalgebra.fg_iff_finiteType, h_step_hyp_60346, ← hgf.coe_toFinset]
    exact Subalgebra.fg_adjoin_finset _
  have h_step_hyp_18290 : ∀ x ∈ A, x ∈ O := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨a, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) | hx
      · exact hu a
      · exact (O.valuation_le_one_iff _).1 (hw j).le
      · exact h_mem_hyp_2298 i
      · rw [Set.mem_singleton_iff.1 hx]; exact h_mem_hyp_692
    | algebraMap r => exact hO r
    | add x y _ _ hx hy => exact O.add_mem _ _ hx hy
    | mul x y _ _ hx hy => exact O.mul_mem _ _ hx hy
  have h_abs_le_hyp_170 : ∀ a, u a ∈ A := fun a => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, rfl⟩)))
  have h_step_hyp_3576 : ∀ j, w j ∈ A := fun j => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  have h_mem_hyp_3902 : ∀ i, ξ i ∈ A ∨ (ξ i)⁻¹ ∈ A := fun i => by
    have : val_fld_48 i ∈ A := Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    simp only [h_step_hyp_27512] at this
    split_ifs at this
    exacts [Or.inl this, Or.inr this]
  have htA : t ∈ A ∨ t⁻¹ ∈ A := by
    have : t' ∈ A := Algebra.subset_adjoin (Or.inr rfl)
    simp only [h_step_hyp_34364] at this
    split_ifs at this
    exacts [Or.inl this, Or.inr this]
  obtain ⟨h, abelianHeightsDef_168, infPlaceFinPlaceDiscrDef, hhx⟩ := polynomial_rings_exists_lem_640 A (artin_galois_exists_of_mvpoly_poly_lem_12 IsConvexMeasureExistsPred82 A h_mem_hyp_3902 htA)
    (Sum.elim ξ ![t, (aeval ξ Δ)⁻¹, linear_recurrence_eq_lem_96, linear_recurrence_eq_lem_96⁻¹] : Fin n ⊕ Fin 4 → K)
  let ρ : A →+* O := (A.val.toRingHom).codRestrict O.toSubring (fun x => h_step_hyp_18290 x x.2)
  let q : Ideal A := (IsLocalRing.maximalIdeal O).comap ρ
  have : q.IsPrime := Ideal.comap_isPrime _ _
  let φ : ι → A ⧸ q := fun a => Ideal.Quotient.mk q ⟨u a, h_abs_le_hyp_170 a⟩
  have hu0 : (⟨u a0, h_abs_le_hyp_170 a0⟩ : A) = 1 := Subtype.ext (show linear_recurrence_eq_lem_96 / linear_recurrence_eq_lem_96 = 1 from div_self core_arithmetic_eq_zero_lem_46)
  have hφ : φ ≠ 0 := by
    intro h0
    have := congrFun h0 a0
    simp only [φ, hu0, map_one, Pi.zero_apply] at this
    exact one_ne_zero this
  obtain ⟨surjDef_24, hzb⟩ := sum_ne_zero_of_lin_indep_lem_2 (h_step_hyp_26672 (A ⧸ q)) hc hφ
  let z : A →ₐ[k] ℂ := surjDef_24.comp (Ideal.Quotient.mkₐ k q)
  have hzw : ∀ j, z ⟨w j, h_step_hyp_3576 j⟩ = 0 := by
    intro j
    have : (⟨w j, h_step_hyp_3576 j⟩ : A) ∈ q := by
      change ρ _ ∈ IsLocalRing.maximalIdeal O
      rw [ValuationSubring.valuation_lt_one_iff]
      exact hw j
    simp [z, Ideal.Quotient.eq_zero_iff_mem.2 this]
  obtain ⟨ε, hε, h_norm_hyp_96⟩ := norm_sum_exists_lem_4 (κ := κ) c (fun a => z ⟨u a, h_abs_le_hyp_170 a⟩) B hzb
  have h_step_hyp_39132 : (⟨h, abelianHeightsDef_168⟩ : A) ≠ 0 := fun h0 => infPlaceFinPlaceDiscrDef (congrArg Subtype.val h0)
  obtain ⟨z', h_step_hyp_27980, hz'⟩ := hD k A (ι ⊕ κ) ⟨h, abelianHeightsDef_168⟩
    (Sum.elim (fun a => (⟨u a, h_abs_le_hyp_170 a⟩ : A)) (fun j => (⟨w j, h_step_hyp_3576 j⟩ : A))) z h_step_hyp_39132 ε hε
  obtain ⟨R, h_step_hyp_11562, h_step_hyp_61294, hR, h_step_hyp_28538⟩ := convex_measure_nonempty_lem A ⟨h, abelianHeightsDef_168⟩ h_step_hyp_39132 z' h_step_hyp_27980
  have hxR : ∀ e, (Sum.elim ξ ![t, (aeval ξ Δ)⁻¹, linear_recurrence_eq_lem_96, linear_recurrence_eq_lem_96⁻¹] : Fin n ⊕ Fin 4 → K) e ∈ R :=
    fun e => hR _ (hhx e)
  have h_step_hyp_28618 : ∀ i, ξ i ∈ R := fun i => hxR (Sum.inl i)
  have h_norm_le_hyp_128 : t ∈ R := hxR (Sum.inr 0)
  have h_ne_zero_hyp_1774 : (aeval ξ Δ)⁻¹ ∈ R := hxR (Sum.inr 1)
  have h_mem_hyp_796 : linear_recurrence_eq_lem_96 ∈ R := hxR (Sum.inr 2)
  have h_mem_hyp_144 : linear_recurrence_eq_lem_96⁻¹ ∈ R := hxR (Sum.inr 3)
  obtain ⟨p, hp, hpS⟩ := mvpoly_poly_ne_zero_lem_8 IsConvexMeasureExistsPred82 R h_step_hyp_28618 h_norm_le_hyp_128 h_ne_zero_hyp_1774 h_step_hyp_61294
  set CoreArithmeticNs2152 := h_step_hyp_61294 ⟨linear_recurrence_eq_lem_96, h_mem_hyp_796⟩ with h_step_hyp_18108
  have h_prod_ne_zero_hyp_6 : CoreArithmeticNs2152 ≠ 0 := by
    intro h0
    have h1 : (⟨linear_recurrence_eq_lem_96, h_mem_hyp_796⟩ * ⟨linear_recurrence_eq_lem_96⁻¹, h_mem_hyp_144⟩ : R) = 1 := Subtype.ext (mul_inv_cancel₀ core_arithmetic_eq_zero_lem_46)
    have := congrArg h_step_hyp_61294 h1
    rw [map_mul, ← h_step_hyp_18108, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have zmodDef_48 : ∀ (S : Polynomial (MvPolynomial (Fin n) k))
      (x : K) (hx : x ∈ A), mvpolyPolyDef_778 ξ t S = x * linear_recurrence_eq_lem_96 →
      abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 S) p = z' ⟨x, hx⟩ * CoreArithmeticNs2152 := by
    intro S x hx hS
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_610, hpS, ← h_step_hyp_28538, h_step_hyp_18108, ← map_mul]
    congr 1
    apply Subtype.ext
    simp [artin_galois_eq_of_mvpoly_poly_lem_388, hS]
  have hFa : ∀ a, abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 (F a)) p = z' ⟨u a, h_abs_le_hyp_170 a⟩ * CoreArithmeticNs2152 := fun a =>
    zmodDef_48 _ _ _ (by simp [h_step_hyp_42056, div_mul_cancel₀ _ core_arithmetic_eq_zero_lem_46])
  have h_sum_le_hyp_66 : ∀ j, abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 (G j)) p = z' ⟨w j, h_step_hyp_3576 j⟩ * CoreArithmeticNs2152 := fun j =>
    zmodDef_48 _ _ _ (by simp [h_step_hyp_24272, div_mul_cancel₀ _ core_arithmetic_eq_zero_lem_46])
  have hbound := hB p hp
  simp only [hFa, h_sum_le_hyp_66] at hbound
  have hsum : ∑ a, c a * (z' ⟨u a, h_abs_le_hyp_170 a⟩ * CoreArithmeticNs2152) = (∑ a, c a * z' ⟨u a, h_abs_le_hyp_170 a⟩) * CoreArithmeticNs2152 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h_step_hyp_41780 : (matrixNormSumDef fun j => z' ⟨w j, h_step_hyp_3576 j⟩ * CoreArithmeticNs2152) = (matrixNormSumDef fun j => z' ⟨w j, h_step_hyp_3576 j⟩) * ‖CoreArithmeticNs2152‖ ^ 2 := by
    unfold matrixNormSumDef
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [norm_mul, mul_pow]
  rw [hsum, h_step_hyp_41780, norm_mul, mul_pow] at hbound
  have hlt := h_norm_hyp_96 (fun a => z' ⟨u a, h_abs_le_hyp_170 a⟩) (fun j => z' ⟨w j, h_step_hyp_3576 j⟩)
    (fun a => by simpa using hz' (Sum.inl a)) (fun j => by simpa [hzw] using hz' (Sum.inr j))
  have hW : 0 < ‖CoreArithmeticNs2152‖ ^ 2 := by positivity
  nlinarith

end Arithmetic2.Hyperbolic.MatrixLinearNs2158
