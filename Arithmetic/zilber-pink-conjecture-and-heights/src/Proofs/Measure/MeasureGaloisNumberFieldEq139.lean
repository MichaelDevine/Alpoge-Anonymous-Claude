module
public import Proofs.Galois.GaloisNumberFieldAlgHomEq29
public import Proofs.Measure.MeasureIntegralFilterLe4
public import Proofs.Measure.MeasurableMeasureIntegrableLe44
public import Proofs.Measure.MeasureFilterNnrealLe14
public import Proofs.Measure.MeasurableMeasureIntegrable62

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
open MeasureTheory

namespace aux_sym_9833.Field.AuxNs2043.MeasureGaloisNs146
open aux_sym_4249 aux_sym_10020 AuxStruct315 aux_sym_7861

variable {Λ : Type*} [aux_sym_7861 Λ]

theorem sum_eq_of_finset_lem_80 {ι : Type*} (s : Finset ι) (f : ι → Λ → ℝ) (h0 : ∀ i, f i ⊥ = 0)
    {x : aux_sym_6440 Λ} (hx : (Set.range x.step).Finite) :
    aux_sym_6440.integralDef_6 (fun S => ∑ i ∈ s, f i S) x = ∑ i ∈ s, aux_sym_6440.integralDef_6 (f i) x := by
  have h_step_1239 : (fun S => ∑ i ∈ s, f i S) ⊥ = 0 := by simp [h0]
  rw [AuxNs6445.integral_le_of_integrable_lem_4 (AuxNs6445.integrable_le_lem_6 h_step_1239 hx),
    Finset.sum_congr rfl fun i _ => AuxNs6445.integral_le_of_integrable_lem_4 (AuxNs6445.integrable_le_lem_6 (h0 i) hx),
    ← integral_finset_sum s fun i _ => AuxNs6445.integrable_le_lem_6 (h0 i) hx]
  congr 1
  funext a
  split_ifs <;> simp [Finset.sum_sub_distrib]

theorem aux_eq_lem_1597 {f g : Λ → ℝ} {x : aux_sym_6440 Λ} (hs : ∀ a, f (x.step a) = g (x.step a)) (ht : f ⊤ = g ⊤) :
    aux_sym_6440.integralDef_6 f x = aux_sym_6440.integralDef_6 g x := by
  unfold aux_sym_6440.integralDef_6
  simp only [hs, ht]

theorem aux_eq_lem_4916 (x : aux_sym_6440 Λ) : aux_sym_6440.integralDef_6 (fun S => val S) x = x.aux_sym_181 := by
  have h := aux_sym_6440.aux_eq_lem_15238 x (aux_sym_6440.aux_sym_294 ⊤)
  simp only [aux_sym_6440.aux_eq_lem_4130, inf_top_eq] at h
  rw [← h, aux_sym_876, aux_sym_6440.aux_eq_lem_4633]

end aux_sym_9833.Field.AuxNs2043.MeasureGaloisNs146

namespace aux_sym_9833.Field.AuxNs2043
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field AuxStruct315 aux_sym_7861

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem eq_of_alg_hom_lem_282 (f : h.W.M.Sub Unit → ℝ) (σ : L ≃ₐ[ℚ] L) (u : h.W.M.F) :
    aux_sym_6440.integralDef_6 f (h.alg_hom_aux_3 σ u) = aux_sym_6440.integralDef_6 (fun T => f (h.aux_sym_7594 σ Unit T)) u := by
  unfold aux_sym_6440.integralDef_6 Ext.alg_hom_aux_3
  simp only [aux_sym_6440.aux_sym_824, OrderHom.coe_mk, h.eq_of_alg_hom_lem_274 σ]
  rfl

theorem eq_zero_of_alg_hom_lem_29 (σ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub Unit) : val (h.aux_sym_7594 σ Unit ⊥ ⊓ S) = 0 := by
  refine le_antisymm ((aux_sym_5520 inf_le_left).trans ?_) (aux_sym_10201 _)
  rw [aux_sym_3844.aux_eq_lem_4150, h.eq_of_alg_hom_lem_250, ← aux_sym_3844.aux_eq_lem_4150, val_bot]

theorem alg_hom_card_eq_of_finset_lem_2
    (h_step_14244 : ∀ (I J : Finset aux_sym_247), Disjoint I J → ∀ (S T : h.W.M.Sub Unit),
      AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F I) Unit S → AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F J) Unit T →
      ∑ᶠ σ : L ≃ₐ[ℚ] L, aux_sym_3844.aux_sym_6360 (S ⊓ h.aux_sym_7594 σ Unit T) = Fintype.card h.D * aux_sym_3844.aux_sym_6360 S * aux_sym_3844.aux_sym_6360 T)
    (I J : Finset aux_sym_247) (hIJ : Disjoint I J) (y u : h.W.M.F) (hy : h.AuxNs1526 y) (hu : h.AuxNs1526 u)
    (hyI : ∀ a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F I) Unit (y.step a))
    (h_step_31377 : ∀ a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F J) Unit (u.step a)) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, aux_sym_6129 y (h.alg_hom_aux_3 σ u) = Fintype.card h.D * y.aux_sym_181 * u.aux_sym_181 := by
  classical
  haveI : Fintype (L ≃ₐ[ℚ] L) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  obtain ⟨a0, ha0⟩ := AuxNs4732.aux_lem_21736 hy.1
  obtain ⟨aux_sym_3389, aux_sym_989⟩ := AuxNs4732.aux_lem_21736 hu.1
  have h_step_24796 : AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F I) Unit ⊤ := ha0 ▸ hyI a0
  have h_step_47075 : AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F J) Unit ⊤ := aux_sym_989 ▸ h_step_31377 aux_sym_3389
  have hst : ∀ S T, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F I) Unit S → AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F J) Unit T →
      ∑ σ, val (h.aux_sym_7594 σ Unit T ⊓ S) = Fintype.card h.D * val S * val T := by
    intro S T hS hT
    rw [Finset.sum_congr rfl fun σ _ => by rw [inf_comm, aux_sym_3844.aux_eq_lem_4150], ← finsum_eq_sum_of_fintype,
      aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150]
    exact h_step_14244 I J hIJ S T hS hT
  have inner : ∀ S, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F I) Unit S →
      ∑ σ, aux_sym_6440.integralDef_6 (fun T => val (h.aux_sym_7594 σ Unit T ⊓ S)) u = Fintype.card h.D * val S * u.aux_sym_181 := by
    intro S hS
    have key := MeasureGaloisNs146.sum_eq_of_finset_lem_80 Finset.univ (fun σ T => val (h.aux_sym_7594 σ Unit T ⊓ S))
      (fun σ => eq_zero_of_alg_hom_lem_29 h σ S) hu.1
    beta_reduce at key
    rw [← key, MeasureGaloisNs146.aux_eq_lem_1597 (g := fun T => (Fintype.card h.D * val S) * val T)
      (fun a => hst S _ hS (h_step_31377 a)) (hst S ⊤ hS h_step_47075), aux_sym_6440.aux_eq_lem_2115, MeasureGaloisNs146.aux_eq_lem_4916]
  have hip : ∀ σ S, aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (h.alg_hom_aux_3 σ u) = aux_sym_6440.integralDef_6 (fun T => val (h.aux_sym_7594 σ Unit T ⊓ S)) u := by
    intro σ S
    rw [aux_sym_876, aux_sym_6440.aux_eq_lem_15238, eq_of_alg_hom_lem_282]
    simp only [aux_sym_6440.aux_eq_lem_4130]
  have aux_sym_6713 : ∀ σ, aux_sym_6440.integralDef_6 (fun T => val (h.aux_sym_7594 σ Unit T ⊓ (⊥ : h.W.M.Sub Unit))) u = 0 := by
    intro σ
    simp [aux_sym_6440.integralDef_6, val_bot]
  rw [Finset.sum_congr rfl fun σ _ => aux_sym_6440.aux_eq_lem_15238 y (h.alg_hom_aux_3 σ u)]
  simp_rw [hip]
  have key := MeasureGaloisNs146.sum_eq_of_finset_lem_80 Finset.univ
    (fun σ S => aux_sym_6440.integralDef_6 (fun T => val (h.aux_sym_7594 σ Unit T ⊓ S)) u) aux_sym_6713 hy.1
  beta_reduce at key
  rw [← key, MeasureGaloisNs146.aux_eq_lem_1597 (g := fun S => (Fintype.card h.D * u.aux_sym_181) * val S)
    (fun a => by rw [inner _ (hyI a)]; ring) (by rw [inner _ h_step_24796]; ring),
    aux_sym_6440.aux_eq_lem_2115, MeasureGaloisNs146.aux_eq_lem_4916]
  ring

end aux_sym_9833.Field.AuxNs2043
