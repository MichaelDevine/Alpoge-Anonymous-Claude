import Proofs.IntermediateField.IntermediateFieldValuationDerivation32
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

namespace AuxNs5966

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F] {ρ r : ℕ}

theorem aux_lem_1295 (hL : algHomDef_197) (X : Frame Ω F) (P : aux_sym_9762 Ω F) : X.aux_sym_81 P 0 = 0 := by
  simpa using (hL Ω F X P 0 0 0).2

theorem sum_eq_of_finset_lem_13 (hL : algHomDef_197) (X : Frame Ω F) (P : aux_sym_9762 Ω F) {ι : Type} (s : Finset ι)
    (f : ι → F) : X.aux_sym_81 P (∑ i ∈ s, f i) = ∑ i ∈ s, X.aux_sym_81 P (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_1295 hL X P
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, (hL Ω F X P _ _ 0).1, ih]

theorem aux_eq_lem_9793 (hL : algHomDef_197) (X : Frame Ω F) (P : aux_sym_9762 Ω F) (c : Ω) (f : F) :
    X.aux_sym_81 P (c • f) = c * X.aux_sym_81 P f := by
  rw [Algebra.smul_def]
  exact (hL Ω F X P f 0 c).2

theorem finset_eq_zero_lem_17 (hT : finsetSumDef_14) (hL : algHomDef_197) (E : Ext Ω F ρ r) (q : Fin ρ → F) :
    ∃ S : Finset (aux_sym_9762 Ω F), ∀ P ∉ S, ∀ i l, E.X.aux_sym_81 P (E.aux_sym_260 P.R i * q l) = 0 := by
  choose S hS using fun p : Fin ρ × Fin ρ => hT Ω F E.X (E.h p.1 * q p.2)
  refine ⟨Finset.univ.biUnion S, fun P hP i l => ?_⟩
  unfold Ext.aux_sym_260
  split_ifs
  · rw [zero_mul]
    exact aux_lem_1295 hL E.X P
  · exact (hS (i, l)).1 P fun h => hP (Finset.mem_biUnion.2 ⟨(i, l), Finset.mem_univ _, h⟩)

omit [AuxNs699 Ω F] in
theorem sum_eq_of_finset_lem_68 {g : aux_sym_9762 Ω F → Ω} (S : Finset (aux_sym_9762 Ω F)) (h : ∀ P ∉ S, g P = 0) :
    ∑ᶠ P, g P = ∑ P ∈ S, g P :=
  finsum_eq_sum_of_support_subset g (Function.support_subset_iff'.2 h)

theorem of_matrix_lem_158 (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (k l : Fin ρ) :
    ∑ j, m⁻¹ k j * m j l = if k = l then 1 else 0 := by
  rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul m (isUnit_iff_ne_zero.2 hm), Matrix.one_apply]

theorem eq_of_matrix_lem_240 (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (k l : Fin ρ) :
    ∑ j, m k j * m⁻¹ j l = if k = l then 1 else 0 := by
  rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv m (isUnit_iff_ne_zero.2 hm), Matrix.one_apply]

theorem aux_decl_16 (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) {M : Type} [AddCommGroup M]
    [Module Ω M] (v : Fin ρ → M) (j : Fin ρ) : ∑ i, m⁻¹ j i • ∑ l, m i l • v l = v j := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, of_matrix_lem_158 m hm]
  simp

omit [AuxNs699 Ω F] in
theorem eq_of_matrix_lem_761 (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (V : ValuationSubring F)
    (i : Fin ρ) : (E.aux_sym_78 m).aux_sym_260 V i = ∑ k, m⁻¹ k i • E.aux_sym_260 V k := by
  dsimp only [Ext.aux_sym_260, Ext.aux_sym_78]
  split_ifs
  · simp
  · simp [Matrix.vecMul, dotProduct, Algebra.smul_def, mul_comm]

theorem eq_zero_of_linear_map_finset_lem (k : AuxStruct41) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (E : Ext Ω F ρ r)
    (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) (hE : E.Is L t η ξ) (S : Finset (aux_sym_9762 Ω F))
    (hS : ∀ P ∉ S, ∀ i l, E.X.aux_sym_81 P (E.aux_sym_260 P.R i * η l) = 0) :
    ∀ P ∉ S, ∀ l, E.X.aux_sym_81 P (η l * E.a P.aux_sym_350 / E.X.D P.aux_sym_350) = 0 := by
  intro P hP l
  have hL := k.aux_sym_5632.fld_2548
  have hM := k.aux_sym_5632.aux_sym_7194
  have hη : P.aux_decl_218 (-(2 * E.X.K P)) (η l) := by
    have h1 : η l ∈ E.X.R 2 0 := hE.span ▸ Submodule.subset_span ⟨l, rfl⟩
    have h2 := (k.aux_sym_5632.aux_sym_3971 Ω F ((2 : ℤ) • E.X.K + 0) (η l)).1 h1 P
    simpa using h2
  have aux_sym_1561 : P.aux_decl_218 (-(E.X.K P)) (η l * (E.a P.aux_sym_350 / E.X.D P.aux_sym_350 - ∑ j, E.κ j • E.aux_sym_260 P.R j)) :=
    P.aux_lem_27824 (by linarith) (P.aux_sym_1014 hM hη (hE.reg P))
  have e1 : ∑ j, E.κ j • (E.aux_sym_260 P.R j * η l) = η l * ∑ j, E.κ j • E.aux_sym_260 P.R j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring
  have hsplit : η l * E.a P.aux_sym_350 / E.X.D P.aux_sym_350 =
      η l * (E.a P.aux_sym_350 / E.X.D P.aux_sym_350 - ∑ j, E.κ j • E.aux_sym_260 P.R j) +
        ∑ j, E.κ j • (E.aux_sym_260 P.R j * η l) := by
    rw [e1, ← mul_add, sub_add_cancel, mul_div_assoc]
  rw [hsplit, (hL Ω F E.X P _ _ 0).1, k.aux_sym_5632.fld_2770 Ω F E.X P _ aux_sym_1561, sum_eq_of_finset_lem_13 hL]
  simp [aux_eq_lem_9793 hL, hS P hP]

theorem aux_decl_21 (k : AuxStruct41) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (E : Ext Ω F ρ r)
    (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) (hE : E.Is L t η ξ) (m : Matrix (Fin ρ) (Fin ρ) Ω)
    (hm : m.det ≠ 0) : (E.aux_sym_78 m).Is L t (fun i => ∑ j, m i j • η j) ξ := by
  have hL := k.aux_sym_5632.fld_2548
  obtain ⟨S, hS⟩ := finset_eq_zero_lem_17 k.aux_sym_5632.fld_1305 hL E η
  have aux_sym_1427 := eq_zero_of_linear_map_finset_lem k E η ξ hE S hS
  refine ⟨?_, ?_, ?_, hE.lift, ?_, ?_, ?_, hE.can⟩
  · show _ = E.X.R 2 0
    rw [← hE.span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [← aux_decl_16 m hm η j]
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
          simp_rw [← Finset.mul_sum, eq_of_matrix_lem_240 m hm]
          simp
      _ = 0 := by simp [h1]
  · intro i j
    have hd : ∀ k l, ∑ P ∈ S, E.X.aux_sym_81 P (E.aux_sym_260 P.R k * η l) = if k = l then 1 else 0 :=
      fun k l => by rw [← hE.dual k l, sum_eq_of_finset_lem_68 S fun P hP => hS P hP k l]
    have hsum : ∀ P : aux_sym_9762 Ω F, E.X.aux_sym_81 P ((E.aux_sym_78 m).aux_sym_260 P.R i * ∑ l, m j l • η l) =
        ∑ k, ∑ l, m⁻¹ k i * m j l * E.X.aux_sym_81 P (E.aux_sym_260 P.R k * η l) := by
      intro P
      rw [eq_of_matrix_lem_761, Finset.sum_mul_sum, sum_eq_of_finset_lem_13 hL]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sum_eq_of_finset_lem_13 hL]
      refine Finset.sum_congr rfl fun l _ => ?_
      have e : m⁻¹ k i • E.aux_sym_260 P.R k * m j l • η l = (m⁻¹ k i * m j l) • (E.aux_sym_260 P.R k * η l) := by
        simp only [Algebra.smul_def, map_mul]
        ring
      rw [e, aux_eq_lem_9793 hL]
    show ∑ᶠ P : aux_sym_9762 Ω F, E.X.aux_sym_81 P ((E.aux_sym_78 m).aux_sym_260 P.R i * ∑ l, m j l • η l) = _
    rw [sum_eq_of_finset_lem_68 S fun P hP => by rw [hsum]; simp [hS P hP]]
    simp_rw [hsum]
    calc ∑ P ∈ S, ∑ k, ∑ l, m⁻¹ k i * m j l * E.X.aux_sym_81 P (E.aux_sym_260 P.R k * η l)
        = ∑ k, ∑ l, m⁻¹ k i * m j l * ∑ P ∈ S, E.X.aux_sym_81 P (E.aux_sym_260 P.R k * η l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
      _ = ∑ k, m j k * m⁻¹ k i := by
          simp only [hd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = if i = j then 1 else 0 := by
          rw [eq_of_matrix_lem_240 m hm]
          simp [eq_comm]
  · intro j
    have hk : ∀ l, aux_sym_1211 E.X E.a (η l) = ∑ P ∈ S, E.X.aux_sym_81 P (η l * E.a P.aux_sym_350 / E.X.D P.aux_sym_350) :=
      fun l => sum_eq_of_finset_lem_68 S fun P hP => aux_sym_1427 P hP l
    have hsum : ∀ P : aux_sym_9762 Ω F, E.X.aux_sym_81 P ((∑ l, m j l • η l) * E.a P.aux_sym_350 / E.X.D P.aux_sym_350) =
        ∑ l, m j l * E.X.aux_sym_81 P (η l * E.a P.aux_sym_350 / E.X.D P.aux_sym_350) := by
      intro P
      rw [Finset.sum_mul, Finset.sum_div, sum_eq_of_finset_lem_13 hL]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_mul_assoc, smul_div_assoc, aux_eq_lem_9793 hL]
    show (m *ᵥ E.κ) j = aux_sym_1211 E.X E.a (∑ l, m j l • η l)
    unfold aux_sym_1211
    rw [sum_eq_of_finset_lem_68 S fun P hP => by rw [hsum]; simp [aux_sym_1427 P hP]]
    simp_rw [hsum, Matrix.mulVec, dotProduct, hE.pair, hk, Finset.mul_sum]
    exact Finset.sum_comm
  · intro y
    have hc : ∀ k, ∑ j, (∑ l, m j l * E.κ l) * m⁻¹ k j = E.κ k := by
      intro k
      have e : ∀ j l, m j l * E.κ l * m⁻¹ k j = m⁻¹ k j * m j l * E.κ l := fun _ _ => by ring
      simp_rw [Finset.sum_mul, e]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, of_matrix_lem_158 m hm]
      simp
    have e : ∑ j, (E.aux_sym_78 m).κ j • (E.aux_sym_78 m).aux_sym_260 y.R j = ∑ k, E.κ k • E.aux_sym_260 y.R k := by
      simp_rw [eq_of_matrix_lem_761]
      show ∑ j, (m *ᵥ E.κ) j • ∑ k, m⁻¹ k j • E.aux_sym_260 y.R k = _
      simp_rw [Matrix.mulVec, dotProduct, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, hc]
    have h := hE.reg y
    rw [← e] at h
    exact h
  · intro a j
    show (E.Ξ * mᵀ) a j = ξ a (∑ l, m j l • η l)
    rw [Matrix.mul_apply, map_sum]
    simp_rw [map_smul, ← hE.aux_sym_4531, smul_eq_mul, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end AuxNs5966

theorem aux_sym_10346 : auxDef_12451 := fun k _ _ _ _ _ _ _ _ _ _ _ _ _ _ E η ξ hE m hm =>
  AuxNs5966.aux_decl_21 k E η ξ hE m hm

end aux_sym_5167.AuxNs6225.AuxNs18
