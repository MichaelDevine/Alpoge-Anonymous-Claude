import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs1572

variable {L : Type} [Field L]

theorem submodule_finite_lem {S : MatrixLinearNs2202 L} (hC : LinearRecurrenceNs64) (E : ∀ i, SchemesCurvesNs8 L (S.K i))
    (A : Set (∀ i, S.K i)) (hA : ∀ q ∈ A, ∀ i, q i ∈ matrixDef_200 L (E i)) :
    Module.Finite L (Submodule.span L A) := by
  have : ∀ i, FiniteDimensional L (matrixDef_200 L (E i)) := fun i => hC.val_fld_3990 L (S.K i) (E i)
  let f : (∀ i, matrixDef_200 L (E i)) →ₗ[L] (∀ i, S.K i) :=
    LinearMap.pi fun i => (matrixDef_200 L (E i)).subtype ∘ₗ LinearMap.proj i
  have hle : Submodule.span L A ≤ LinearMap.range f := by
    rw [Submodule.span_le]
    intro q hq
    exact ⟨fun i => ⟨q i, hA q hq i⟩, by ext i; rfl⟩
  exact Submodule.finiteDimensional_of_le hle

end ArtinGaloisNs1572

theorem ArtinGaloisNs1572 : IsArtinGaloisEqPred1516 := by
  intro k h_eq_hyp_7482 h_step_hyp_19804 h_step_hyp_31798 hMul L Ω F _ _ _ _ _ _ t ht X b S M hM G T hG h_step_hyp_54720
  obtain ⟨-, h_step_hyp_5546, h_step_hyp_31912, h_step_hyp_24516, -, -⟩ := h_step_hyp_19804 L Ω F t ht X b S M hM G hG
  have hK : M.toCoreArithmeticNs3360.ArtinGaloisNs206 b.1 := k.artin_galois_prop_lem_12 ht hM
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hMod : IsModel X b.1 M := k.coreArithmeticDef_8 ht X hM
  have hV := hM.toCoreArithmeticNs1792
  have log_height_finrank_log_le_lem_8 : ∀ i, ∃ c : Ω, b.1 c = artinGaloisDef_732 M G i := by
    intro i
    have := hC.val_fld_5518 L (S.K i)
    obtain ⟨P⟩ := Infinite.nonempty (Place L (S.K i))
    obtain ⟨c, hc⟩ := hMod.group i (G ⟨i, P⟩)
    exact ⟨c, by rw [← hc]; exact ((h_step_hyp_5546 ⟨i, P⟩).2.2.1).symm⟩
  choose s hs using log_height_finrank_log_le_lem_8
  have hs0 : ∀ i, s i ≠ 0 := fun i h0 => h_step_hyp_31912 i (by rw [← hs i, h0, map_zero])
  obtain ⟨sF, hsF⟩ : ∃ sF : S.ι → F, ∀ i, sF i = algebraMap Ω F (s i) := ⟨_, fun _ => rfl⟩
  have h_ne_zero_hyp_998 : ∀ i, sF i ≠ 0 := fun i => by rw [hsF]; exact (map_ne_zero _).mpr (hs0 i)
  have hvs : ∀ i, M.v i (sF i) = artinGaloisDef_732 M G i := fun i => by rw [hsF, hV.ext, hs]
  have h_step_hyp_44404 : ∀ i (f : F), M.v i (f * (sF i)⁻¹) = M.v i f / artinGaloisDef_732 M G i := fun i f => by
    rw [map_mul, map_inv₀, hvs, div_eq_mul_inv]
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ i (f : F), (s i)⁻¹ • f = f * (sF i)⁻¹ := fun i f => by
    rw [Algebra.smul_def, map_inv₀, ← hsF, mul_comm]
  have h_step_hyp_7080 : ∀ β γ : S.CoreArithmeticNs3758, (γ = β ∨ γ = S.matrix_linear_eq_lem_3368 β) → M.v β.1 (G γ) = artinGaloisDef_732 M G β.1 := by
    rintro β γ (rfl | rfl)
    · exact ((h_step_hyp_5546 _).2.2.1).symm
    · have h := (h_step_hyp_5546 (S.matrix_linear_eq_lem_3368 β)).2.2.2
      rw [S.prop_fld_1118] at h
      exact h.symm
  have h_step_hyp_42908 : ∀ β γ : S.CoreArithmeticNs3758, (γ = β ∨ γ = S.matrix_linear_eq_lem_3368 β) → artinGaloisDef_404 M G β.1 β.2 = -M.idealIdealDef Ω β (G γ) := by
    rintro β γ (rfl | rfl)
    · exact (h_step_hyp_5546 _).1
    · have h := (h_step_hyp_5546 (S.matrix_linear_eq_lem_3368 β)).2.1
      rw [S.prop_fld_1118] at h
      exact h
  have hu : ∀ β γ : S.CoreArithmeticNs3758, (γ = β ∨ γ = S.matrix_linear_eq_lem_3368 β) → M.v β.1 (G γ * (sF β.1)⁻¹) = 1 := by
    intro β γ hγ
    rw [map_mul, map_inv₀, h_step_hyp_7080 β γ hγ, hvs, mul_inv_cancel₀ (h_step_hyp_31912 _)]
  have h_step_hyp_17126 : ∀ i (f : F), M.v i f = 1 → M.red i f ≠ 0 := fun i f hf h0 => by
    have := (hV.core_arithmetic_eq_zero_lem_196 i f hf.le).mp h0
    rw [hf] at this
    exact lt_irrefl _ this
  have h_step_hyp_30152 : ∀ β γ : S.CoreArithmeticNs3758, (γ = β ∨ γ = S.matrix_linear_eq_lem_3368 β) →
      β.2.nat_deg_exists_lem (M.red β.1 (G γ * (sF β.1)⁻¹)) = -artinGaloisDef_404 M G β.1 β.2 := by
    intro β γ hγ
    have h1 : M.v β.1 ((s β.1)⁻¹ • G γ) = 1 := by rw [polynomial_rings_eq_of_mvpoly_poly_lem_560]; exact hu β γ hγ
    rw [h_step_hyp_42908 β γ hγ, neg_neg, hK.matrix_linear_eq_of_ideal_lem_72 β (G γ) _ h1, polynomial_rings_eq_of_mvpoly_poly_lem_560]
  have h_finrank_le_hyp_46 : ∀ i (f : F), (∀ P, M.v i (f / G ⟨i, P⟩) ≤ 1 ∧ P.suppSumProdDef 0 (M.red i (f / G ⟨i, P⟩))) →
      M.v i (f * (sF i)⁻¹) ≤ 1 ∧ M.red i (f * (sF i)⁻¹) ∈ matrixDef_200 L (artinGaloisDef_404 M G i) := by
    intro i f hf
    have e : ∀ P, f * (sF i)⁻¹ = f / G ⟨i, P⟩ * (G ⟨i, P⟩ * (sF i)⁻¹) := fun P => by
      simp only [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ (hG.ne _)]
    have := hC.val_fld_5518 L (S.K i)
    obtain ⟨P0⟩ := Infinite.nonempty (Place L (S.K i))
    refine ⟨?_, (hC.val_fld_2362 L (S.K i) _ _).mpr fun P => ?_⟩
    · rw [e P0, map_mul, hu ⟨i, P0⟩ _ (Or.inl rfl), mul_one]
      exact (hf P0).1
    · rw [e P, hV.zmod_le_lem_74 i _ _ (hf P).1 (hu ⟨i, P⟩ _ (Or.inl rfl)).le]
      have h2 : P.suppSumProdDef (-artinGaloisDef_404 M G i P) (M.red i (G ⟨i, P⟩ * (sF i)⁻¹)) :=
        Or.inr (h_step_hyp_30152 ⟨i, P⟩ _ (Or.inl rfl)).ge
      have := P.matrix_linear_le_lem_176 hC.val_eq_lem_308 (hf P).2 h2
      rwa [zero_add] at this
  have h_mem_hyp_1866 : ∀ q ∈ matrixDef_200 Ω (log_height_le_lem_26 M G), (∀ i, M.v i (q * (sF i)⁻¹) ≤ 1) → q ∈ IsAbsMemPred10 M G := by
    intro q hq core_arithmetic_eq_lem_15176
    refine (h_step_hyp_24516 q).mpr ⟨hq, ?_⟩
    unfold artinGaloisDef_1494
    refine Finset.sup_le fun i _ => ?_
    rw [← h_step_hyp_44404]
    exact core_arithmetic_eq_lem_15176 i
  let : LinearOrder S.CoreArithmeticNs3758 := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨σ, hσ, h_eq_hyp_1278⟩ : ∃ σ : S.CoreArithmeticNs3758 → S.CoreArithmeticNs3758, (∀ β, σ β = β ∨ σ β = S.matrix_linear_eq_lem_3368 β) ∧
      ∀ β, σ (S.matrix_linear_eq_lem_3368 β) = σ β :=
    ⟨fun β => min β (S.matrix_linear_eq_lem_3368 β), fun β => min_choice _ _, fun β => by
      show min (S.matrix_linear_eq_lem_3368 β) (S.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 β)) = min β (S.matrix_linear_eq_lem_3368 β)
      rw [S.prop_fld_1118, min_comm]⟩
  obtain ⟨γ', hγ'⟩ : ∃ γ' : ∀ β : S.CoreArithmeticNs3758, S.K β.1, ∀ β, γ' β = M.red β.1 (sF β.1 / G (σ β)) :=
    ⟨_, fun _ => rfl⟩
  have hv1 : ∀ β : S.CoreArithmeticNs3758, M.v β.1 (sF β.1 / G (σ β)) = 1 := fun β => by
    rw [map_div₀, hvs, h_step_hyp_7080 β _ (hσ β), div_self (h_step_hyp_31912 _)]
  have h_eq_hyp_322 : ∀ β : S.CoreArithmeticNs3758, ∀ f : F, M.v β.1 (f * (sF β.1)⁻¹) ≤ 1 →
      M.red β.1 (f * (sF β.1)⁻¹) * γ' β = M.red β.1 (f / G (σ β)) := by
    intro β f hf
    rw [hγ', ← hV.zmod_le_lem_74 β.1 _ _ hf (hv1 β).le]
    congr 1
    simp only [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ (h_ne_zero_hyp_998 _)]
  have h_le_hyp_8336 : ∀ β, γ' β ≠ 0 ∧ β.2.nat_deg_exists_lem (γ' β) = artinGaloisDef_404 M G β.1 β.2 := by
    intro β
    have e : sF β.1 / G (σ β) = (G (σ β) * (sF β.1)⁻¹)⁻¹ := by
      rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
    have h1 := hu β (σ β) (hσ β)
    have hn := h_step_hyp_17126 _ _ h1
    rw [hγ', e, hK.inv β.1 _ h1]
    exact ⟨inv_ne_zero hn, by rw [β.2.artin_galois_eq_lem_9850 hC.val_eq_lem_308 hn, h_step_hyp_30152 β _ (hσ β), neg_neg]⟩
  have hgl : ∀ f : S.ι → F, (∀ i, M.v i (f i * (sF i)⁻¹) ≤ 1 ∧
        M.red i (f i * (sF i)⁻¹) ∈ matrixDef_200 L (artinGaloisDef_404 M G i)) →
      (∀ β ∈ S.convexMeasureDef_14, M.ev β (f β.1 / G (σ β)) = M.ev (S.matrix_linear_eq_lem_3368 β) (f (S.matrix_linear_eq_lem_3368 β).1 / G (σ β))) →
      (fun i => M.red i (f i * (sF i)⁻¹)) ∈ S.CoreArithmeticNs3992 1 (artinGaloisDef_404 M G) γ' := by
    intro f hf matrix_linear_eq_of_mvpoly_poly_lem_12
    refine ⟨fun i => (hf i).2, fun β hβ => ?_⟩
    show β.2.val (M.red β.1 (f β.1 * (sF β.1)⁻¹) * γ' β) =
      1 * (S.matrix_linear_eq_lem_3368 β).2.val (M.red (S.matrix_linear_eq_lem_3368 β).1 (f (S.matrix_linear_eq_lem_3368 β).1 * (sF (S.matrix_linear_eq_lem_3368 β).1)⁻¹) * γ' (S.matrix_linear_eq_lem_3368 β))
    rw [h_eq_hyp_322 β _ (hf β.1).1, h_eq_hyp_322 (S.matrix_linear_eq_lem_3368 β) _ (hf _).1, h_eq_hyp_1278, one_mul]
    exact matrix_linear_eq_of_mvpoly_poly_lem_12 β hβ
  obtain ⟨U, hU⟩ : ∃ U : Submodule L (∀ i, S.K i), U = Submodule.span L (S.CoreArithmeticNs3992 1 (artinGaloisDef_404 M G) γ') :=
    ⟨_, rfl⟩
  have h_mem_hyp_1732 : Module.Finite L U := by
    rw [hU]
    exact ArtinGaloisNs1572.submodule_finite_lem hC (artinGaloisDef_404 M G) _ fun q hq => hq.1
  have h_finite_hyp_196 : FiniteDimensional Ω (matrixDef_200 Ω (log_height_le_lem_26 M G)) := hC.val_fld_3990 Ω F _
  have hfin : FiniteDimensional Ω (matrixDef_200 Ω (X.K - log_height_le_lem_26 M G)) := hC.val_fld_3990 Ω F _
  have h_step_hyp_4224 := k.form.val_fld_4576 L S 1 (artinGaloisDef_404 M G) γ' T (one_mul 1) (fun β _ => h_le_hyp_8336 β) h_step_hyp_54720.1 h_step_hyp_54720.2.1
    h_step_hyp_54720.2.2
  rw [← hU] at h_step_hyp_4224
  have h_step_hyp_26672 : ∀ q ∈ matrixDef_200 Ω (log_height_le_lem_26 M G), (∀ i, M.v i (q * (fun i => (sF i)⁻¹) i) ≤ 1) →
      (fun i => M.red i (q * (fun i => (sF i)⁻¹) i)) ∈ U := by
    intro q hq core_arithmetic_eq_lem_15176
    have hms := h_mem_hyp_1866 q hq core_arithmetic_eq_lem_15176
    have h_step_hyp_53646 : ∀ β, q / G β ∈ M.CoreArithmeticNs16 β := hms
    rw [hU]
    refine Submodule.subset_span (hgl (fun _ => q) (fun i => h_finrank_le_hyp_46 i q fun P =>
      ⟨(h_step_hyp_53646 ⟨i, P⟩).2.1, (hMod.value ⟨i, P⟩ _ (h_step_hyp_53646 ⟨i, P⟩)).1⟩) fun β hβ => ?_)
    have hO : q / G (σ β) ∈ M.CoreArithmeticNs16 β := by
      rcases hσ β with e | e <;> rw [e]
      · exact h_step_hyp_53646 β
      · rw [← M.artin_galois_iff_lem_772]
        exact h_step_hyp_53646 _
    exact hMod.combinatorics_graph_eq_lem_5750 (fun c hc => b.core_arithmetic_le_lem_50 hc) hO
  have hsne : (fun i => (sF i)⁻¹) ≠ 0 := by
    intro h0
    obtain ⟨i⟩ := S.pos
    exact inv_ne_zero (h_ne_zero_hyp_998 i) (congrFun h0 i)
  have hR := k.form.reduce L Ω F t ht X b S M hM (fun i => (sF i)⁻¹) (matrixDef_200 Ω (log_height_le_lem_26 M G)) U hsne
    inferInstance h_mem_hyp_1732 h_step_hyp_26672
  have h_eq_hyp_1778 := hC.val_fld_1850 Ω F X (log_height_le_lem_26 M G)
  have IsPolyCoeffNatDegLePred6 := (h_step_hyp_31798 L Ω F t ht X b S M hM G hG).1
  have hd := k.model.degree L Ω F t ht X b S M hM
  have hsum : ∑ i, (2 * (artinGaloisDef_404 M G i).deg_ne_lem - S.d i) =
      2 * (log_height_le_lem_26 M G).deg_ne_lem - (2 * (genus Ω F : ℤ) - 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hd, IsPolyCoeffNatDegLePred6]
    rfl
  rw [hsum] at h_step_hyp_4224
  have h1 := hR.1
  have hK0 : finrank Ω (matrixDef_200 Ω (X.K - log_height_le_lem_26 M G)) = 0 := by omega
  have hUW : finrank L U ≤ finrank Ω (matrixDef_200 Ω (log_height_le_lem_26 M G)) := by omega
  refine ⟨Submodule.finrank_eq_zero.mp hK0, fun h hh matrix_linear_eq_of_mvpoly_poly_lem_12 => ?_⟩
  have h_step_hyp_1130 : ∀ i, M.v i (h i * (sF i)⁻¹) ≤ 1 ∧ M.red i (h i * (sF i)⁻¹) ∈ matrixDef_200 L (artinGaloisDef_404 M G i) :=
    fun i => h_finrank_le_hyp_46 i (h i) fun P =>
      (((h_eq_hyp_7482 L Ω F t ht X b S M hM).2 ⟨i, P⟩).1 (h i / G ⟨i, P⟩)).mp (hh ⟨i, P⟩)
  have hy : (fun i => M.red i (h i * (sF i)⁻¹)) ∈ U := by
    rw [hU]
    refine Submodule.subset_span (hgl h h_step_hyp_1130 fun β hβ => ?_)
    rcases hσ β with e | e <;> rw [e]
    · exact matrix_linear_eq_of_mvpoly_poly_lem_12 β hβ
    · have := matrix_linear_eq_of_mvpoly_poly_lem_12 (S.matrix_linear_eq_lem_3368 β) (S.artin_galois_ne_zero_lem_92.mpr hβ)
      rw [S.prop_fld_1118] at this
      exact this.symm
  obtain ⟨q, hqW, hq⟩ := hR.2 hUW _ hy
  have hq' : ∀ i, M.v i (q * (sF i)⁻¹) ≤ 1 ∧ M.red i (q * (sF i)⁻¹) = M.red i (h i * (sF i)⁻¹) :=
    hq
  refine ⟨q, h_mem_hyp_1866 q hqW fun i => (hq' i).1, fun i => ?_⟩
  have hr : M.red i ((q - h i) * (sF i)⁻¹) = 0 := by
    rw [sub_mul, hV.core_arithmetic_eq_lem_7778 (hq' i).1 (h_step_hyp_1130 i).1, (hq' i).2, sub_self]
  have hle : M.v i ((q - h i) * (sF i)⁻¹) ≤ 1 := by
    rw [sub_mul]
    exact Valuation.map_sub_le _ (hq' i).1 (h_step_hyp_1130 i).1
  have hlt := (hV.core_arithmetic_eq_zero_lem_196 i _ hle).mp hr
  rw [h_step_hyp_44404] at hlt
  exact (div_lt_one (pos_iff_ne_zero.mpr (h_step_hyp_31912 i))).mp hlt

end Arithmetic2.Parshin.CoreArithmeticNs12
