import Proofs.IntermediateField.IntermediateFieldDerivationMatrixDefs
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module aux_sym_5167.AuxNs6291 IntermediateField

namespace AuxNs101

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem alg_hom_ne_lem_11 (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := fun h => by
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem aux_lem_22938 [IsAlgClosed Ω] (X : Frame Ω F) : Transcendental Ω X.x := fun h => by
  have := isAlgebraic_adjoin_simple h.isIntegral
  obtain ⟨c, hc⟩ := adjoin_simple_eq_bot_iff.1 (eq_bot_of_isAlgClosed_of_isAlgebraic Ω⟮X.x⟯)
  exact alg_hom_ne_lem_11 X c hc.symm

theorem aux_mem_lem_23 {K : Type} [Field K] [Algebra Ω K] [Algebra F K] [IsScalarTower Ω F K] (x : F)
    (a : Ω⟮x⟯) : algebraMap F K a ∈ Ω⟮algebraMap F K x⟯ := by
  have h : (Ω⟮x⟯).map (IsScalarTower.toAlgHom Ω F K) = Ω⟮algebraMap F K x⟯ := by
    rw [adjoin_map, Set.image_singleton]
    rfl
  exact h ▸ (mem_map _).2 ⟨a, a.2, rfl⟩

theorem alg_hom_lem_67 {K : Type} [Field K] [Algebra Ω K] [Algebra F K] [IsScalarTower Ω F K]
    [Algebra.IsAlgebraic F K] (x : F) [FiniteDimensional Ω⟮x⟯ F] :
    Algebra.IsAlgebraic Ω⟮algebraMap F K x⟯ K := by
  have := Algebra.IsAlgebraic.trans Ω⟮x⟯ F K
  let φ : Ω⟮x⟯ →+* Ω⟮algebraMap F K x⟯ :=
    (algebraMap Ω⟮x⟯ K).codRestrict Ω⟮algebraMap F K x⟯ (aux_mem_lem_23 x)
  refine ⟨fun z => ?_⟩
  simpa using (Algebra.IsAlgebraic.isAlgebraic (R := Ω⟮x⟯) z).ringHom_of_comp_eq φ (RingHom.id K)
    φ.injective (by ext; rfl)

end AuxNs101

open AuxNs101 in
theorem aux_sym_2170 : auxDef_6484 := by
  intro k L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE
  have : IsAlgClosed Ω := AuxNs699.fld_78 (k := Ω) (F := F)
  have : CharZero Ω := AuxNs699.fld_2218 (k := Ω) (F := F)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  obtain ⟨hfin, -⟩ := k.aux_sym_5632.aux_sym_5160 Ω F E.X.x (alg_hom_ne_lem_11 E.X)
  refine ⟨⟨inferInstance, inferInstance, inferInstance,
    (transcendental_algebraMap_iff (algebraMap F (AlgebraicClosure F)).injective).2 (aux_lem_22938 E.X),
    alg_hom_lem_67 E.X.x⟩, finrank_pos, ?_⟩
  obtain ⟨A, hA, -⟩ := k.aux_sym_5632.fld_2684 F (AlgebraicClosure F) E.a
  obtain ⟨A', hA', -⟩ := k.aux_sym_5632.fld_2684 F (AlgebraicClosure F) (E.X.D.restrictScalars ℤ)
  obtain ⟨d, aux_sym_1538, h_step_40507, hlift⟩ := hE.lift
  have hA' : ∀ f, A' (algebraMap F _ f) = algebraMap F _ (E.X.D f) := hA'
  refine ⟨A, A', ⟨fun c => ?_, ?_, fun c => ?_, ?_⟩, fun f => ⟨hA f, hA' f⟩⟩
  · rw [aux_sym_2745, IsScalarTower.algebraMap_apply Ω F, hA, hlift, h_step_40507, map_zero, map_zero]
  · rw [IsScalarTower.algebraMap_apply Ω F, hA, hlift, aux_sym_1538, map_one, map_one]
  · rw [IsScalarTower.algebraMap_apply Ω F, hA', Derivation.map_algebraMap, map_zero]
  · rw [hA', E.X.hD, map_one]

end aux_sym_5167.AuxNs6225.AuxNs18
