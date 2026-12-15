import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred8
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs2744

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F] {ρ r : ℕ}

theorem core_arithmetic_eventually_lem_10 (hL : ArtinGaloisStruct480) (X : Frame Ω F) (P : Place Ω F) : X.tensor_liouville_le_lem_2 P 0 = 0 := by
  simpa using (hL Ω F X P 0 0 0).2

theorem sum_mem_lem_152 (hL : ArtinGaloisStruct480) (X : Frame Ω F) (P : Place Ω F) {ι : Type} (s : Finset ι)
    (f : ι → F) : X.tensor_liouville_le_lem_2 P (∑ i ∈ s, f i) = ∑ i ∈ s, X.tensor_liouville_le_lem_2 P (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using core_arithmetic_eventually_lem_10 hL X P
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, (hL Ω F X P _ _ 0).1, ih]

theorem artin_galois_eq_lem_6118 (hL : ArtinGaloisStruct480) (X : Frame Ω F) (P : Place Ω F) (c : Ω) (f : F) :
    X.tensor_liouville_le_lem_2 P (c • f) = c * X.tensor_liouville_le_lem_2 P f := by
  rw [Algebra.smul_def]
  exact (hL Ω F X P f 0 c).2

theorem artin_galois_eq_zero_lem_754 (hT : SumStruct20) (hL : ArtinGaloisStruct480) (E : Ext Ω F ρ r) (q : Fin ρ → F) :
    ∃ S : Finset (Place Ω F), ∀ P ∉ S, ∀ i l, E.X.tensor_liouville_le_lem_2 P (E.complexAnalyticDef_2 P.R i * q l) = 0 := by
  choose S hS using fun p : Fin ρ × Fin ρ => hT Ω F E.X (E.h p.1 * q p.2)
  refine ⟨Finset.univ.biUnion S, fun P hP i l => ?_⟩
  unfold Ext.complexAnalyticDef_2
  split_ifs
  · rw [zero_mul]
    exact core_arithmetic_eventually_lem_10 hL E.X P
  · exact (hS (i, l)).1 P fun h => hP (Finset.mem_biUnion.2 ⟨(i, l), Finset.mem_univ _, h⟩)

omit [MatrixLinearNs232 Ω F] in
theorem sum_mem_lem_868 {g : Place Ω F → Ω} (S : Finset (Place Ω F)) (h : ∀ P ∉ S, g P = 0) :
    ∑ᶠ P, g P = ∑ P ∈ S, g P :=
  finsum_eq_sum_of_support_subset g (Function.support_subset_iff'.2 h)

theorem det_eq_of_matrix_lem_100 (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (k l : Fin ρ) :
    ∑ j, m⁻¹ k j * m j l = if k = l then 1 else 0 := by
  rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul m (isUnit_iff_ne_zero.2 hm), Matrix.one_apply]

theorem det_eq_of_matrix_lem_56 (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (k l : Fin ρ) :
    ∑ j, m k j * m⁻¹ j l = if k = l then 1 else 0 := by
  rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv m (isUnit_iff_ne_zero.2 hm), Matrix.one_apply]

theorem abs_le_of_sum_lem (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) {M : Type} [AddCommGroup M]
    [Module Ω M] (v : Fin ρ → M) (j : Fin ρ) : ∑ i, m⁻¹ j i • ∑ l, m i l • v l = v j := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, det_eq_of_matrix_lem_100 m hm]
  simp

omit [MatrixLinearNs232 Ω F] in
theorem sum_eq_of_matrix_lem_256 (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (V : ValuationSubring F)
    (i : Fin ρ) : (E.complex_analytic_eq_lem_4 m).complexAnalyticDef_2 V i = ∑ k, m⁻¹ k i • E.complexAnalyticDef_2 V k := by
  dsimp only [Ext.complexAnalyticDef_2, Ext.complex_analytic_eq_lem_4]
  split_ifs
  · simp
  · simp [Matrix.vecMul, dotProduct, Algebra.smul_def, mul_comm]

theorem artin_galois_eq_zero_lem_346 (k : ArtinGaloisNs206) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (E : Ext Ω F ρ r)
    (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) (hE : E.Is L t η ξ) (S : Finset (Place Ω F))
    (hS : ∀ P ∉ S, ∀ i l, E.X.tensor_liouville_le_lem_2 P (E.complexAnalyticDef_2 P.R i * η l) = 0) :
    ∀ P ∉ S, ∀ l, E.X.tensor_liouville_le_lem_2 P (η l * E.a P.polynomial_rings_exists_lem_18 / E.X.D P.polynomial_rings_exists_lem_18) = 0 := by
  intro P hP l
  have hL := k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_5768
  have hM := k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308
  have hη : P.suppSumProdDef (-(2 * E.X.K P)) (η l) := by
    have h1 : η l ∈ E.X.R 2 0 := hE.span ▸ Submodule.subset_span ⟨l, rfl⟩
    have h2 := (k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_2362 Ω F ((2 : ℤ) • E.X.K + 0) (η l)).1 h1 P
    simpa using h2
  have IsSumExistsPred28 : P.suppSumProdDef (-(E.X.K P)) (η l * (E.a P.polynomial_rings_exists_lem_18 / E.X.D P.polynomial_rings_exists_lem_18 - ∑ j, E.κ j • E.complexAnalyticDef_2 P.R j)) :=
    P.sum_mem_lem_1812 (by linarith) (P.matrix_linear_le_lem_176 hM hη (hE.reg P))
  have e1 : ∑ j, E.κ j • (E.complexAnalyticDef_2 P.R j * η l) = η l * ∑ j, E.κ j • E.complexAnalyticDef_2 P.R j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring
  have hsplit : η l * E.a P.polynomial_rings_exists_lem_18 / E.X.D P.polynomial_rings_exists_lem_18 =
      η l * (E.a P.polynomial_rings_exists_lem_18 / E.X.D P.polynomial_rings_exists_lem_18 - ∑ j, E.κ j • E.complexAnalyticDef_2 P.R j) +
        ∑ j, E.κ j • (E.complexAnalyticDef_2 P.R j * η l) := by
    rw [e1, ← mul_add, sub_add_cancel, mul_div_assoc]
  rw [hsplit, (hL Ω F E.X P _ _ 0).1, k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_6264 Ω F E.X P _ IsSumExistsPred28, sum_mem_lem_152 hL]
  simp [artin_galois_eq_lem_6118 hL, hS P hP]

theorem ideal_exists_of_prime_lem (k : ArtinGaloisNs206) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (E : Ext Ω F ρ r)
    (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) (hE : E.Is L t η ξ) (m : Matrix (Fin ρ) (Fin ρ) Ω)
    (hm : m.det ≠ 0) : (E.complex_analytic_eq_lem_4 m).Is L t (fun i => ∑ j, m i j • η j) ξ := by
  have hL := k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_5768
  obtain ⟨S, hS⟩ := artin_galois_eq_zero_lem_754 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_2920 hL E η
  have matrix_linear_exists_of_surj_lem := artin_galois_eq_zero_lem_346 k E η ξ hE S hS
  refine ⟨?_, ?_, ?_, hE.lift, ?_, ?_, ?_, hE.can⟩
  · show _ = E.X.R 2 0
    rw [← hE.span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [← abs_le_of_sum_lem m hm η j]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : ∀ l, ∑ i, g i * m i l = 0 := by
      have h0 : ∑ l, (∑ i, g i * m i l) • η l = 0 := by
        rw [← hg]
        simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
        exact Finset.sum_comm
      exact Fintype.linearIndependent_iff.1 hE.ind _ h0
    intro i
    calc g i = ∑ l, (∑ j, g j * m j l) * m⁻¹ l i := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, det_eq_of_matrix_lem_56 m hm]
          simp
      _ = 0 := by simp [h1]
  · intro i j
    have hd : ∀ k l, ∑ P ∈ S, E.X.tensor_liouville_le_lem_2 P (E.complexAnalyticDef_2 P.R k * η l) = if k = l then 1 else 0 :=
      fun k l => by rw [← hE.dual k l, sum_mem_lem_868 S fun P hP => hS P hP k l]
    have hsum : ∀ P : Place Ω F, E.X.tensor_liouville_le_lem_2 P ((E.complex_analytic_eq_lem_4 m).complexAnalyticDef_2 P.R i * ∑ l, m j l • η l) =
        ∑ k, ∑ l, m⁻¹ k i * m j l * E.X.tensor_liouville_le_lem_2 P (E.complexAnalyticDef_2 P.R k * η l) := by
      intro P
      rw [sum_eq_of_matrix_lem_256, Finset.sum_mul_sum, sum_mem_lem_152 hL]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sum_mem_lem_152 hL]
      refine Finset.sum_congr rfl fun l _ => ?_
      have e : m⁻¹ k i • E.complexAnalyticDef_2 P.R k * m j l • η l = (m⁻¹ k i * m j l) • (E.complexAnalyticDef_2 P.R k * η l) := by
        simp only [Algebra.smul_def, map_mul]
        ring
      rw [e, artin_galois_eq_lem_6118 hL]
    show ∑ᶠ P : Place Ω F, E.X.tensor_liouville_le_lem_2 P ((E.complex_analytic_eq_lem_4 m).complexAnalyticDef_2 P.R i * ∑ l, m j l • η l) = _
    rw [sum_mem_lem_868 S fun P hP => by rw [hsum]; simp [hS P hP]]
    simp_rw [hsum]
    calc ∑ P ∈ S, ∑ k, ∑ l, m⁻¹ k i * m j l * E.X.tensor_liouville_le_lem_2 P (E.complexAnalyticDef_2 P.R k * η l)
        = ∑ k, ∑ l, m⁻¹ k i * m j l * ∑ P ∈ S, E.X.tensor_liouville_le_lem_2 P (E.complexAnalyticDef_2 P.R k * η l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
      _ = ∑ k, m j k * m⁻¹ k i := by
          simp only [hd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = if i = j then 1 else 0 := by
          rw [det_eq_of_matrix_lem_56 m hm]
          simp [eq_comm]
  · intro j
    have hk : ∀ l, sumDef_80 E.X E.a (η l) = ∑ P ∈ S, E.X.tensor_liouville_le_lem_2 P (η l * E.a P.polynomial_rings_exists_lem_18 / E.X.D P.polynomial_rings_exists_lem_18) :=
      fun l => sum_mem_lem_868 S fun P hP => matrix_linear_exists_of_surj_lem P hP l
    have hsum : ∀ P : Place Ω F, E.X.tensor_liouville_le_lem_2 P ((∑ l, m j l • η l) * E.a P.polynomial_rings_exists_lem_18 / E.X.D P.polynomial_rings_exists_lem_18) =
        ∑ l, m j l * E.X.tensor_liouville_le_lem_2 P (η l * E.a P.polynomial_rings_exists_lem_18 / E.X.D P.polynomial_rings_exists_lem_18) := by
      intro P
      rw [Finset.sum_mul, Finset.sum_div, sum_mem_lem_152 hL]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_mul_assoc, smul_div_assoc, artin_galois_eq_lem_6118 hL]
    show (m *ᵥ E.κ) j = sumDef_80 E.X E.a (∑ l, m j l • η l)
    unfold sumDef_80
    rw [sum_mem_lem_868 S fun P hP => by rw [hsum]; simp [matrix_linear_exists_of_surj_lem P hP]]
    simp_rw [hsum, Matrix.mulVec, dotProduct, hE.pair, hk, Finset.mul_sum]
    exact Finset.sum_comm
  · intro y
    have hc : ∀ k, ∑ j, (∑ l, m j l * E.κ l) * m⁻¹ k j = E.κ k := by
      intro k
      have e : ∀ j l, m j l * E.κ l * m⁻¹ k j = m⁻¹ k j * m j l * E.κ l := fun _ _ => by ring
      simp_rw [Finset.sum_mul, e]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, det_eq_of_matrix_lem_100 m hm]
      simp
    have e : ∑ j, (E.complex_analytic_eq_lem_4 m).κ j • (E.complex_analytic_eq_lem_4 m).complexAnalyticDef_2 y.R j = ∑ k, E.κ k • E.complexAnalyticDef_2 y.R k := by
      simp_rw [sum_eq_of_matrix_lem_256]
      show ∑ j, (m *ᵥ E.κ) j • ∑ k, m⁻¹ k j • E.complexAnalyticDef_2 y.R k = _
      simp_rw [Matrix.mulVec, dotProduct, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, hc]
    have h := hE.reg y
    rw [← e] at h
    exact h
  · intro a j
    show (E.Ξ * mᵀ) a j = ξ a (∑ l, m j l • η l)
    rw [Matrix.mul_apply, map_sum]
    simp_rw [map_smul, ← hE.forms, smul_eq_mul, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end ArtinGaloisNs2744

theorem artin_galois_eq_lem_9894 : IsMatrixLinearEqPred1742 := fun k _ _ _ _ _ _ _ _ _ _ _ _ _ _ E η ξ hE m hm =>
  ArtinGaloisNs2744.ideal_exists_of_prime_lem k E η ξ hE m hm

end Arithmetic2.Parshin.ArtinGaloisNs2
