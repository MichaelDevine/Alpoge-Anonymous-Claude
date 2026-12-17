import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs5
import Proofs.IntermediateField.IntermediateFieldDerivationMatrixLe3
import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleEq2
import Proofs.IntermediateField.IntermediateFieldRingHomAlgHomExists
import Proofs.IntermediateField.IntermediateFieldSubmoduleLinIndepEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs4671
open IntermediateField GT Set
open AuxNs5946 (aux_sym_7787)
variable {k F K L σ : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k K] [Fintype σ] [DecidableEq σ]

variable (k K) in
def aux_sym_9917 (w : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (z : σ → K) (D : _), AuxStruct153 (k := k) z D ∧ auxDef_3098 k (aux_sym_4644 D w : Set K)

theorem aux_sym_1372 {D : σ → Derivation k K K} {m : ℕ} {g : K} : g ∈ aux_sym_4644 D m ↔ AuxStruct77 D m (fun _ => 1) g := by simp only [aux_sym_4644, aux_iff_lem_279]

variable [CharZero k]

theorem aux_sym_805 (aux_sym_8551 : aux_sym_9017.auxDef_13503) {w : ℕ} (h : aux_sym_9917 k K w) {z : σ → K} {D : σ → Derivation k K K} (aux_sym_4243 : AuxStruct153 z D) : auxDef_3098 k (aux_sym_4644 D w : Set K) := by
  obtain ⟨σ', _, _, z', D', h_step_34112, a⟩ := h
  obtain ⟨c, c0, hc⟩ := (aux_sym_8551 k K aux_sym_4243.fg σ' z' D' h_step_34112 w).2.2.1 σ z D aux_sym_4243
  exact aux_sym_5205 (pow_ne_zero w c0) (fun g p => (hc w g).1 p) a

theorem aux_sym_363 (aux_sym_8551 : aux_sym_9017.auxDef_13503) (aux_sym_5256 : aux_sym_9017.auxDef_2537) [Algebra aux_sym_7787 k] (f : AuxNs15 aux_sym_7787 k) {n m w : ℕ} (m0 : 0 < m) (t : Algebra.trdeg k K = n)
    (h : AuxNs34 k K m) (hw : (n + 1) * m + 1 + m + m * ((n + 1) * m + 1) ≤ w) : aux_sym_9917 k K w := by
  obtain ⟨σ, _, _, z, D, aux_sym_4243, g, aux_sym_6713, hg⟩ := h
  have c : Fintype.card σ = n := by
    have e := aux_sym_4243.tb.cardinalMk_eq_trdeg.trans t
    rw [Cardinal.mk_fintype] at e
    exact_mod_cast e
  have sp := aux_sym_5256 k K aux_sym_4243.fg σ z D aux_sym_4243 f m g aux_sym_6713 hg
  rw [c] at sp
  exact ⟨σ, _, _, z, D, aux_sym_4243, aux_sym_9646 (aux_sym_4644 D) (aux_sym_1372.2 fun O _ => aux_sym_7083.2 (map_one _).le)
    (fun a => (aux_sym_8551 k K aux_sym_4243.fg σ z D aux_sym_4243 a).2.1) z m0 aux_sym_6713
    (aux_sym_1372.2 fun O o => (hg O o).mono ((inv_le_one₀ (aux_lt_lem_574 z O)).2 (aux_le_lem_338 z O)))
    (fun i => aux_sym_1372.2 fun O o => (hg O o).smul ((mul_inv_le_iff₀ (aux_lt_lem_574 z O)).2 ((aux_le_lem_7029 z O i).trans_eq (one_mul _).symm))) sp hw⟩

variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]

theorem aux_sym_79 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_4751 : aux_sym_9017.auxDef_5391) (aux_sym_8860 : aux_sym_9017.auxDef_14185) (aux_sym_8551 : aux_sym_9017.auxDef_13503) (j : K →ₐ[k] L) (f : AuxNs15 k K) (aux_sym_3431 : AuxNs360 k K)
    (fr : aux_sym_311 F j) (w : ℕ) : aux_sym_9917 k K w ↔ aux_sym_9917 F L w := by
  classical
  have := aux_sym_7755 k F
  obtain ⟨σ, _, z, tb⟩ := AuxNs6253.aux_exists_lem_105 f
  have := Fintype.ofFinite σ
  have h_step_55982 : IsTranscendenceBasis F (j ∘ z) :=
    (AuxNs6253.aux_lem_26172 j tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (AuxNs6253.aux_sym_299 j tb fr.1)
  obtain ⟨D, aux_sym_4243, -⟩ := (aux_sym_7649 k K f σ z tb).1
  obtain ⟨D', h_step_34112, -⟩ := (aux_sym_7649 F L (AuxNs3543.aux_lem_3165 j fr.1 f) σ _ h_step_55982).1
  have e := aux_sym_8860 k F L K j aux_sym_3431 fr σ z D D' w aux_sym_4243 h_step_34112
  refine ⟨fun h => ⟨σ, inferInstance, inferInstance, _, D', h_step_34112, ?_⟩,
    fun h => ⟨σ, inferInstance, inferInstance, z, D, aux_sym_4243, aux_decl_44 j (aux_sym_4751.1 k F L K j f aux_sym_3431 fr).2.1 ?_⟩⟩
  · rw [e]
    exact up j fr.1 (aux_sym_805 aux_sym_8551 h aux_sym_4243)
  · rw [← e]
    exact aux_sym_805 aux_sym_8551 h h_step_34112

theorem mid (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_9054 : aux_sym_9017.AuxNs5791) (aux_sym_4751 : aux_sym_9017.auxDef_5391) (aux_sym_8860 : aux_sym_9017.auxDef_14185) (aux_sym_8551 : aux_sym_9017.auxDef_13503) [Algebra aux_sym_7787 k] {n w : ℕ}
    (h : ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Algebra aux_sym_7787 k], AuxNs15 aux_sym_7787 k → AuxNs360 k K →
      Algebra.trdeg k K = n → auxDef_13048 k K → aux_sym_9917 k K w) (aux_sym_3431 : AuxNs360 k K) (t : Algebra.trdeg k K = n)
    (gt : auxDef_13048 k K) : aux_sym_9917 k K w := by
  obtain ⟨k₁, K₁, fr, f₁, f₂, h_step_45994⟩ := AuxNs5970.aux_decl_200 aux_sym_7787 gt.1 aux_sym_3431
  have := aux_sym_7755 aux_sym_7787 k₁
  exact (aux_sym_79 aux_sym_7649 aux_sym_4751 aux_sym_8860 aux_sym_8551 K₁.val f₂ h_step_45994 fr w).1 (h k₁ K₁ f₁ h_step_45994 (fr.2.symm.trans t) (aux_sym_9054 k₁ k K K₁ K₁.val f₂ fr gt))

theorem aux_sym_1068 : aux_sym_9017.auxDef_9459 := by
  intro aux_sym_7649 sub aux_sym_9054 aux_sym_4751 _ aux_sym_8860 aux_sym_8551 _ aux_sym_5256 hm0 n
  obtain ⟨m, m0, hm⟩ := hm0 n
  refine ⟨(n + 1) * m + 1 + m + m * ((n + 1) * m + 1), fun w hw k K _ _ _ _ z D aux_sym_3431 gt tb du => ?_⟩
  have aux_sym_4243 : AuxStruct153 z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra aux_sym_7787 F) := by
    have : Algebra.IsAlgebraic ℚ aux_sym_7787 := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
      ⟨(IsAlgClosed.lift : aux_sym_7787 →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := aux_sym_7755 k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := aux_sym_4751.2 k K gt.1 F
  have g := aux_sym_805 aux_sym_8551 ((aux_sym_79 aux_sym_7649 aux_sym_4751 aux_sym_8860 aux_sym_8551 j gt.1 aux_sym_3431 fr w).2 (mid aux_sym_7649 aux_sym_9054 aux_sym_4751 aux_sym_8860 aux_sym_8551 (n := n)
    (fun k K _ _ _ _ _ f aux_sym_3431 t gt => aux_sym_363 aux_sym_8551 aux_sym_5256 f m0 t (hm k K f aux_sym_3431 t gt) hw) (aux_sym_4751.1 k F L K j gt.1 aux_sym_3431 fr).1
    (fr.2.trans (tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n)))
    (sub k F L K j gt (AuxNs3543.aux_lem_3165 j fr.1 gt.1) (AuxNs3543.aux_lem_24894 _ fr.1)))) aux_sym_4243
  have rr : ∀ g, g ∈ aux_sym_4644 D w → AuxNs315 D w g := fun g h => (AuxNs3543.aux_iff_lem_395 D w g).2 fun O o =>
    (aux_sym_1372.1 h O o).imp fun _ hu => ⟨hu.1, hu.2.trans_eq (one_mul _)⟩
  refine top_unique (g.ge.trans (adjoin.mono _ _ _ ?_))
  rintro _ ⟨a, p, b, q, rfl⟩
  exact ⟨a, b, rr a p, rr b q, rfl⟩

end aux_sym_9017.AuxNs4671
