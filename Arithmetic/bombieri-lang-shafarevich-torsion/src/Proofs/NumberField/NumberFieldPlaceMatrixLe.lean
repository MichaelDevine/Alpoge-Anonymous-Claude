import Proofs.NumberField.NumberFieldPlaceMatrix15
import Proofs.NumberField.NumberFieldPlaceMatrixLe15

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module Matrix
open aux_sym_5167.AuxNs191.AuxNs380 (submoduleDef_6 finrank_le_of_submodule_lem_8 le_of_submodule_lem_62)

namespace AuxNs3289
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s : ℕ}

theorem aux_le_lem_8623 (w : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  have h := FinitePlace.norm_le_one (K := F) (FinitePlace.maximalIdeal w) (⟨x, hx⟩ : 𝓞 F)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

theorem aux_ne_zero_lem_289 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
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
  exact aux_le_lem_8623 w (hint _ (Finset.mem_image_of_mem _ (Finset.mem_univ (o, l, j))))

theorem mem_of_place_matrix_lem (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1) {W : Submodule F (Fin s → F)}
    (hW : W ≠ ⊤) : ∃ z ∈ auxDef_3356 V Φ, z ∉ W := by
  obtain ⟨c, hc, aux_sym_446⟩ := aux_ne_zero_lem_289 V Φ S hΦ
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
    exact aux_sym_446 w l j
  · have h' : (c : F) • (Pi.single j (1 : F) : Fin s → F) ∈ W := by
      rwa [← Pi.single_smul, smul_eq_mul, mul_one]
    exact (Submodule.smul_mem_iff W hc').mp h'

theorem le_of_place_matrix_lem_13 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1)
    (hfin : ∀ R : ℝ, {a | a ∈ auxDef_3356 V Φ ∧ placeMatrixISupDef V a ≤ R}.Finite)
    {W : Submodule F (Fin s → F)} (hW : W ≠ ⊤) :
    ∃ y ∈ auxDef_3356 V Φ, y ∉ W ∧
      ∀ z ∈ auxDef_3356 V Φ, z ∉ W → placeMatrixISupDef V y ≤ placeMatrixISupDef V z := by
  obtain ⟨z₀, hz₀, h_step_40901⟩ := mem_of_place_matrix_lem V Φ S hΦ hW
  have hf : {z | (z ∈ auxDef_3356 V Φ ∧ z ∉ W) ∧ placeMatrixISupDef V z ≤ placeMatrixISupDef V z₀}.Finite :=
    (hfin (placeMatrixISupDef V z₀)).subset fun z hz => ⟨hz.1.1, hz.2⟩
  obtain ⟨y, ⟨⟨hy, h_step_4077⟩, h_step_27977⟩, aux_sym_2099⟩ :=
    Set.exists_min_image _ (placeMatrixISupDef V) hf ⟨z₀, ⟨hz₀, h_step_40901⟩, le_rfl⟩
  refine ⟨y, hy, h_step_4077, fun z hz h_step_52143 => ?_⟩
  by_cases h : placeMatrixISupDef V z ≤ placeMatrixISupDef V z₀
  · exact aux_sym_2099 z ⟨⟨hz, h_step_52143⟩, h⟩
  · exact h_step_27977.trans (not_le.mp h).le

end AuxNs3289

open AuxNs3289 in
theorem aux_lem_4172 : AuxNs3289 := by
  intro hfin F ι _ _ _ _ s V Φ S hst
  have hΦ : ∀ w ∉ S, Φ w = 1 := fun w hw => (hst.2 w).2.2 hw
  have hex : ∀ U : Submodule F (Fin s → F), U ≠ ⊤ → ∃ y ∈ auxDef_3356 V Φ, y ∉ U ∧
      ∀ z ∈ auxDef_3356 V Φ, z ∉ U → placeMatrixISupDef V y ≤ placeMatrixISupDef V z :=
    fun U hU => le_of_place_matrix_lem_13 V Φ S hΦ (hfin F ι s V Φ S hst) hU
  choose! g hgl hgU h_step_42173 using hex
  set x : Fin s → Fin s → F := fun i => g (submoduleDef_6 g i.val)
  have hrank := finrank_le_of_submodule_lem_8 g hgU
  have h_step_24349 := le_of_submodule_lem_62 g
  have aux_sym_8036 : ∀ k < s, submoduleDef_6 g k ≠ ⊤ := by
    intro k hk h
    have := hrank k hk.le
    rw [h, finrank_top, Module.finrank_fin_fun] at this
    omega
  have hli : LinearIndependent F x := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · have htop : submoduleDef_6 g s = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hrank s le_rfl, Module.finrank_fin_fun])
      have hr : Set.range x = x '' {j : Fin s | j.val < s} := by
        rw [← Set.image_univ]
        congr 1
        ext j
        simp
      rw [hr, ← htop, ← h_step_24349 s le_rfl]
      rfl
    · simp
  refine ⟨(Matrix.of x)ᵀ, ?_, fun k => ?_⟩
  · rw [det_transpose]
    exact ((Matrix.linearIndependent_rows_iff_isUnit.mp hli).map detMonoidHom).ne_zero
  · have hk := aux_sym_8036 k.val k.isLt
    refine ⟨hgl _ hk, fun z hz hzf => h_step_42173 _ hk z hz ?_⟩
    rw [← h_step_24349 k.val k.isLt.le]
    exact hzf

end aux_sym_5167.AuxNs1036
