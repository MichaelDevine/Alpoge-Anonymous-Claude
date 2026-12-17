import Proofs.IntermediateField.IntermediateFieldMvpolyComplex3
import Proofs.IntermediateField.IntermediateFieldDerivationMatrix
import Proofs.IntermediateField.IntermediateFieldRingHomAlgHom4
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs5783
open IntermediateField GT Set aux_sym_9017 aux_sym_9017.AuxNs4671
open AuxNs5946 (aux_sym_7787)
variable {k F K L : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k K] [CharZero k]
section
variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] {m : ℕ}

theorem of_alg_hom_lem_195 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_8860 : aux_sym_9017.auxDef_14185) (aux_sym_8551 : aux_sym_9017.auxDef_13503) (j : K →ₐ[k] L) (aux_sym_3431 : AuxNs360 k K) (fr : aux_sym_9017.aux_sym_311 F j) (h : AuxNs34 k K m) : AuxNs34 F L m := by
  have := aux_sym_7755 k F
  obtain ⟨σ, _, _, z, D, aux_sym_4243, g, aux_sym_6713, hg⟩ := h
  have h_step_55982 : IsTranscendenceBasis F (j ∘ z) :=
    (AuxNs6253.aux_lem_26172 j aux_sym_4243.tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (AuxNs6253.aux_sym_299 j aux_sym_4243.tb fr.1)
  obtain ⟨D', h_step_34112, -⟩ := (aux_sym_7649 F L (AuxNs3543.aux_lem_3165 j fr.1 aux_sym_4243.fg) σ _ h_step_55982).1
  have r : ∀ a ∈ aux_sym_4644 D m, j a ∈ aux_sym_4644 D' m := fun a ha => (aux_sym_8860 k F L K j aux_sym_3431 fr σ z D D' m aux_sym_4243 h_step_34112).ge (Submodule.subset_span ⟨a, ha, rfl⟩)
  have a1 := r g (aux_sym_1372.2 fun O o => (hg O o).mono ((inv_le_one₀ (aux_lt_lem_574 z O)).2 (aux_le_lem_338 z O)))
  have a2 := fun i => r (z i * g) (aux_sym_1372.2 fun O o => (hg O o).smul ((mul_inv_le_iff₀ (aux_lt_lem_574 z O)).2 ((aux_le_lem_7029 z O i).trans_eq (one_mul _).symm)))
  have aux_sym_3336 : j g ≠ 0 := (map_ne_zero j).2 aux_sym_6713
  refine (aux_sym_8551 F L h_step_34112.fg σ _ D' h_step_34112 m).2.2.2.1.2 ⟨(Submodule.ne_bot_iff _).2 ⟨_, a1, aux_sym_3336⟩,
    aux_lem_2477 (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨_, a2 i, _, a1, ?_⟩)) h_step_55982.isAlgebraic_field⟩
  rw [map_mul, mul_div_cancel_right₀ _ aux_sym_3336]
  rfl

theorem of_alg_hom_lem_207 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_8860 : aux_sym_9017.auxDef_14185) (aux_sym_8551 : aux_sym_9017.auxDef_13503) (j : K →ₐ[k] L) (f : AuxNs15 k K) (aux_sym_3431 : AuxNs360 k K) (fr : aux_sym_9017.aux_sym_311 F j) (h : AuxNs34 F L m) : AuxNs34 k K m := by
  classical
  have := aux_sym_7755 k F
  obtain ⟨σ, _, z, tb⟩ := AuxNs6253.aux_exists_lem_105 f
  have := Fintype.ofFinite σ
  have h_step_55982 : IsTranscendenceBasis F (j ∘ z) :=
    (AuxNs6253.aux_lem_26172 j tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (AuxNs6253.aux_sym_299 j tb fr.1)
  obtain ⟨D, aux_sym_4243, -⟩ := (aux_sym_7649 k K f σ z tb).1
  obtain ⟨D', h_step_34112, -⟩ := (aux_sym_7649 F L (AuxNs3543.aux_lem_3165 j fr.1 f) σ _ h_step_55982).1
  have e := aux_sym_8860 k F L K j aux_sym_3431 fr σ z D D' m aux_sym_4243 h_step_34112
  obtain ⟨n0, al⟩ := (aux_sym_8551 F L h_step_34112.fg σ _ D' h_step_34112 m).2.2.2.1.1 h
  have n1 : aux_sym_4644 D m ≠ ⊥ := fun b => n0 (by rw [e, b]; simp)
  obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff _).1 n1
  refine (aux_sym_8551 k K f σ z D aux_sym_4243 m).2.2.2.1.2 ⟨n1, aux_sym_9767 (F := F) j _ (aux_lem_2477 (adjoin_le_iff.2 ?_) al)
    (tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fintype σ)) fr.2⟩
  have q : ∀ y ∈ aux_sym_4644 D' m, y / j u ∈ adjoin F (range (j.comp (adjoin k {a | ∃ g ∈ aux_sym_4644 D m, ∃ g' ∈ aux_sym_4644 D m, a = g / g'}).val)) := fun y hy =>
    aux_sym_10745 _ (fun c => IntermediateField.algebraMap_mem _ c) (by
      rintro _ ⟨a, ha, rfl⟩
      exact subset_adjoin _ _ (mem_range.2 ⟨⟨a / u, subset_adjoin _ _ (mem_setOf.2 ⟨a, ha, u, hu, rfl⟩)⟩, map_div₀ j a u⟩)) (e.le hy)
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [← div_div_div_cancel_right₀ ((map_ne_zero j).2 u0) a b]
  exact div_mem (q a ha) (q b hb)
end

theorem aux_lem_3451 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_4751 : aux_sym_9017.auxDef_5391) (aux_sym_8860 : aux_sym_9017.auxDef_14185) (aux_sym_8551 : aux_sym_9017.auxDef_13503) (aux_sym_5256 : aux_sym_9017.auxDef_2537) [Algebra aux_sym_7787 k] {n m w : ℕ} (f : AuxNs15 k K) (aux_sym_3431 : AuxNs360 k K)
    (t : Algebra.trdeg k K = n) (m0 : 0 < m) (h : AuxNs34 k K m) (hw : (n + 2) * (m + 1) ^ 2 ≤ w) : aux_sym_9917 k K w := by
  obtain ⟨k₁, K₁, fr, f₁, f₂, h_step_45994⟩ := AuxNs5970.aux_decl_200 aux_sym_7787 f aux_sym_3431
  have := aux_sym_7755 aux_sym_7787 k₁
  exact (aux_sym_79 aux_sym_7649 aux_sym_4751 aux_sym_8860 aux_sym_8551 K₁.val f₂ h_step_45994 fr w).1 (aux_sym_363 aux_sym_8551 aux_sym_5256 f₁ m0 (fr.2.symm.trans t) (of_alg_hom_lem_207 aux_sym_7649 aux_sym_8860 aux_sym_8551 K₁.val f₂ h_step_45994 fr h)
    ((Nat.le.intro (k := m * m + n * m + n + m + 1) (by ring)).trans hw))

theorem aux_sym_2134 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_4751 : aux_sym_9017.auxDef_5391) (aux_sym_8860 : aux_sym_9017.auxDef_14185) (aux_sym_8551 : aux_sym_9017.auxDef_13503) (aux_sym_5256 : aux_sym_9017.auxDef_2537) : AuxNs2186.auxDef_4428 := by
  intro k K _ _ _ _ fg σ _ _ z D aux_sym_4243 aux_sym_3431 m m0 lv w hw
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra aux_sym_7787 F) := by
    have : Algebra.IsAlgebraic ℚ aux_sym_7787 := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
      ⟨(IsAlgClosed.lift : aux_sym_7787 →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := aux_sym_7755 k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := aux_sym_4751.2 k K fg F
  exact aux_sym_805 aux_sym_8551 ((aux_sym_79 aux_sym_7649 aux_sym_4751 aux_sym_8860 aux_sym_8551 j fg aux_sym_3431 fr w).2 (aux_lem_3451 aux_sym_7649 aux_sym_4751 aux_sym_8860 aux_sym_8551 aux_sym_5256 (AuxNs3543.aux_lem_3165 j fr.1 fg) (aux_sym_4751.1 k F L K j fg aux_sym_3431 fr).1
    (fr.2.trans (aux_sym_4243.tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fintype σ))) m0 (of_alg_hom_lem_195 aux_sym_7649 aux_sym_8860 aux_sym_8551 j aux_sym_3431 fr lv) hw)) aux_sym_4243
end AuxNs2186.AuxNs5783
