module
public import Proofs.Galois.GaloisIntermediateFieldNumberField24
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyIff7
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe15

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs2694
open AuxNs3590

theorem intermediate_field_eq_lem_28 {S : AuxNs1802} {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] {W : S.G.AuxStruct13 L}
    {b b' : Fin (S.r + 1)} {y y' : Fin (S.r + 1) → L} (hy : W.AuxNs346 y) (hy' : W.AuxNs346 y') (hb : S.ω.auxDef_5983 b y)
    (hb' : S.ω.auxDef_5983 b' y') :
    IntermediateField.adjoin S.E (Set.range y) = IntermediateField.adjoin S.E (Set.range y') := by
  have key : ∀ {c : Fin (S.r + 1)} {z z' : Fin (S.r + 1) → L}, W.AuxNs346 z → W.AuxNs346 z' → S.ω.auxDef_5983 c z →
      IntermediateField.adjoin S.E (Set.range z) ≤ IntermediateField.adjoin S.E (Set.range z') := by
    intro c z z' hz hz' hc
    obtain ⟨u, -, hzu⟩ := hz'.aux_lem_11091 hz
    have hu : u = (z' c)⁻¹ := by
      have := congrFun hzu c
      simp only [hc.2.1, Pi.smul_apply, smul_eq_mul] at this
      exact eq_inv_of_mul_eq_one_left this.symm
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨l, rfl⟩
    rw [hzu, Pi.smul_apply, smul_eq_mul, hu]
    exact mul_mem (inv_mem (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩))
      (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)
  exact le_antisymm (key hy hy' hb) (key hy' hy hb')

theorem aux_lem_1917 {S : AuxNs1802} {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L] (δ : S.G.AuxStruct13 L) {H : AddSubgroup (S.G.AuxStruct13 S.E)} (h : S.aux_sym_2671 δ = H) :
    AuxNs53 H := by
  have aux_sym_446 : ∀ p : S.G.AuxStruct13 S.E, S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) p → p ∈ H := by
    intro p hp
    rw [← h] at hp
    have hp' : p ∈ S.aux_sym_2671 δ := (AuxNs1802.IntermediateFieldNumberFieldNs17.aux_iff_lem_537 S δ p).1 hp
    rwa [h] at hp'
  obtain ⟨b, y, hb, hy⟩ := AuxStruct13.aux_exists_lem_557 S.homogeneous δ
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1
    ((AuxNs5230.intermediate_field_le_lem_5 S.E y).trans_lt Cardinal.natCast_lt_aleph0)
  have hδ : S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) δ := by
    rw [← h]
    exact (AuxNs1802.IntermediateFieldNumberFieldNs17.aux_iff_lem_537 S δ δ).2 fun _ _ _ h0 => h0
  refine AuxNs2887.of_intermediate_field_lem_12 S H aux_sym_446 (d := d) ?_ hδ hy hb hd.ge H h
  intro L' _ _ _ _ W hW b' y' hy' hb'
  rw [← h, AuxNs1802.IntermediateFieldNumberFieldNs17.aux_iff_lem_537] at hW
  obtain ⟨c, ξ, x, hξ, hx, h_step_31287, hxc, hrel⟩ := hW.aux_lem_7012 S.homogeneous
  rw [← hd, intermediate_field_eq_lem_28 hy' hx hb' hxc, intermediate_field_eq_lem_28 hy hξ hb h_step_31287]
  exact AuxNs4208.intermediate_field_le_of_mvpoly_aeval_lem_2 ξ x hrel

end AuxNs3019.AuxNs3294.AuxNs2694
