import Proofs.WittSubspace.FixedDegreeDefsCoreArithmetic724
import Proofs.WittSubspace.Subspace2ExpLeInf

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Matrix
open Arithmetic2.Roth.Subspace2 (IsFinrankAbsSubmoduleLePred finrank_abs_le_of_submodule_lem abs_le_of_submodule_lem_4)

namespace MatrixLinearNs1308
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s : ℕ}

theorem matrix_linear_le_of_fin_place_lem_2 (w : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  have h := FinitePlace.norm_le_one (K := F) (FinitePlace.maximalIdeal w) (⟨x, hx⟩ : 𝓞 F)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

theorem fin_place_ne_zero_of_matrix_lem (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ (w : FinitePlace F) l j, w ((c : F) * (Φ w * V) l j) ≤ 1 := by
  classical
  let M : Option S → Matrix ι (Fin s) F := fun o => o.elim V fun w => Φ w * V
  obtain ⟨c, hc, hint⟩ := exists_integral_multiples ℤ ℚ
    (Finset.univ.image fun p : Option S × ι × Fin s => M p.1 p.2.1 p.2.2)
  refine ⟨c, hc, fun w l j => ?_⟩
  obtain ⟨o, ho⟩ : ∃ o, Φ w * V = M o := by
    by_cases hw : w ∈ S
    · exact ⟨some ⟨w, hw⟩, rfl⟩
    · exact ⟨none, by simp [M, hΦ w hw]⟩
  rw [ho, ← zsmul_eq_mul]
  exact matrix_linear_le_of_fin_place_lem_2 w (hint _ (Finset.mem_image_of_mem _ (Finset.mem_univ (o, l, j))))

theorem matrix_linear_exists_of_fin_place_submodule_lem (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1) {W : Submodule F (Fin s → F)}
    (hW : W ≠ ⊤) : ∃ z ∈ coreArithmeticDef_724 V Φ, z ∉ W := by
  obtain ⟨c, hc, polynomial_rings_eq_lem_148⟩ := fin_place_ne_zero_of_matrix_lem V Φ S hΦ
  have hc' : (c : F) ≠ 0 := Int.cast_ne_zero.mpr hc
  obtain ⟨j, hj⟩ : ∃ j : Fin s, (Pi.single j (1 : F) : Fin s → F) ∉ W := by
    by_contra h
    push Not at h
    apply hW
    rw [eq_top_iff, ← (Pi.basisFun F (Fin s)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa using h j
  refine ⟨Pi.single j (c : F), fun w l => ?_, fun h => hj ?_⟩
  · have h1 : ((Φ w * V) *ᵥ Pi.single j (c : F)) l = (c : F) * (Φ w * V) l j := by
      simp [Matrix.mulVec, dotProduct_single, mul_comm]
    rw [h1]
    exact polynomial_rings_eq_lem_148 w l j
  · have h' : (c : F) • (Pi.single j (1 : F) : Fin s → F) ∈ W := by
      rwa [← Pi.single_smul, smul_eq_mul, mul_one]
    exact (Submodule.smul_mem_iff W hc').mp h'

theorem matrix_linear_exists_of_fin_place_submodule_lem_2 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1)
    (hfin : ∀ R : ℝ, {a | a ∈ coreArithmeticDef_724 V Φ ∧ infPlaceFinPlaceMatrixDef V a ≤ R}.Finite)
    {W : Submodule F (Fin s → F)} (hW : W ≠ ⊤) :
    ∃ y ∈ coreArithmeticDef_724 V Φ, y ∉ W ∧
      ∀ z ∈ coreArithmeticDef_724 V Φ, z ∉ W → infPlaceFinPlaceMatrixDef V y ≤ infPlaceFinPlaceMatrixDef V z := by
  obtain ⟨z₀, hz₀, h_step_hyp_46318⟩ := matrix_linear_exists_of_fin_place_submodule_lem V Φ S hΦ hW
  have hf : {z | (z ∈ coreArithmeticDef_724 V Φ ∧ z ∉ W) ∧ infPlaceFinPlaceMatrixDef V z ≤ infPlaceFinPlaceMatrixDef V z₀}.Finite :=
    (hfin (infPlaceFinPlaceMatrixDef V z₀)).subset fun z hz => ⟨hz.1.1, hz.2⟩
  obtain ⟨y, ⟨⟨hy, h_step_hyp_4652⟩, h_step_hyp_31726⟩, artin_galois_exists_of_submodule_matrix_lem⟩ :=
    Set.exists_min_image _ (infPlaceFinPlaceMatrixDef V) hf ⟨z₀, ⟨hz₀, h_step_hyp_46318⟩, le_rfl⟩
  refine ⟨y, hy, h_step_hyp_4652, fun z hz h_le_hyp_14420 => ?_⟩
  by_cases h : infPlaceFinPlaceMatrixDef V z ≤ infPlaceFinPlaceMatrixDef V z₀
  · exact artin_galois_exists_of_submodule_matrix_lem z ⟨⟨hz, h_le_hyp_14420⟩, h⟩
  · exact h_step_hyp_31726.trans (not_le.mp h).le

end MatrixLinearNs1308

open MatrixLinearNs1308 in
theorem matrix_linear_eq_lem_1722 : MatrixLinearNs1308 := by
  intro hfin F ι _ _ _ _ s V Φ S hst
  have hΦ : ∀ w ∉ S, Φ w = 1 := fun w hw => (hst.2 w).2.2 hw
  have hex : ∀ U : Submodule F (Fin s → F), U ≠ ⊤ → ∃ y ∈ coreArithmeticDef_724 V Φ, y ∉ U ∧
      ∀ z ∈ coreArithmeticDef_724 V Φ, z ∉ U → infPlaceFinPlaceMatrixDef V y ≤ infPlaceFinPlaceMatrixDef V z :=
    fun U hU => matrix_linear_exists_of_fin_place_submodule_lem_2 V Φ S hΦ (hfin F ι s V Φ S hst) hU
  choose! g hgl hgU h_step_hyp_47678 using hex
  set x : Fin s → Fin s → F := fun i => g (IsFinrankAbsSubmoduleLePred g i.val)
  have hrank := finrank_abs_le_of_submodule_lem g hgU
  have h_eq_hyp_4292 := abs_le_of_submodule_lem_4 g
  have coeff_ne_zero_of_val_lem : ∀ k < s, IsFinrankAbsSubmoduleLePred g k ≠ ⊤ := by
    intro k hk h
    have := hrank k hk.le
    rw [h, finrank_top, Module.finrank_fin_fun] at this
    omega
  have hli : LinearIndependent F x := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · have htop : IsFinrankAbsSubmoduleLePred g s = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hrank s le_rfl, Module.finrank_fin_fun])
      have hr : Set.range x = x '' {j : Fin s | j.val < s} := by
        rw [← Set.image_univ]
        congr 1
        ext j
        simp
      rw [hr, ← htop, ← h_eq_hyp_4292 s le_rfl]
      rfl
    · simp
  refine ⟨(Matrix.of x)ᵀ, ?_, fun k => ?_⟩
  · rw [det_transpose]
    exact ((Matrix.linearIndependent_rows_iff_isUnit.mp hli).map detMonoidHom).ne_zero
  · have hk := coeff_ne_zero_of_val_lem k.val k.isLt
    refine ⟨hgl _ hk, fun z hz hzf => h_step_hyp_47678 _ hk z hz ?_⟩
    rw [← h_eq_hyp_4292 k.val k.isLt.le]
    exact hzf

end Arithmetic2.FixedDegree
