module
public import Proofs.Measure.MeasureGaloisNumberField367
public import Proofs.Galois.GaloisNumberFieldDist27
public import Proofs.Measure.MeasureDistLogLe22
public import Proofs.Metric.ZmodDistLog12
public import Proofs.ZMod.ZmodFinsetCard35
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureLogFinsetEq2
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs5384
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ring_hom_log_le_of_nnreal_lem (w : AuxNs1686 L) (p : aux_sym_360 L) {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν]
    [DecidableEq ν] {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ))
    (hX : AuxNs2909 (fun o γ => X γ o)) (pos : κ → ν) (hpos : Function.Injective pos) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    aux_sym_2804 (nnrealDef_53 w p X pos t) ^ 2 ≤ Fintype.card κ * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) := by
  classical
  let r : (∀ γ, aux_sym_8728 w.D (aux_sym_4014 γ)) →+ (∀ α : κ, aux_sym_8728 w.D (aux_sym_4014 (pos α))) :=
    { toFun := fun y α => y (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hr : Function.Surjective r := by
    intro z
    refine ⟨fun γ => if h : ∃ α, pos α = γ then h.choose_spec ▸ z h.choose else 0, ?_⟩
    funext α
    have key : ∀ β (e : pos β = pos α), (e ▸ z β : aux_sym_8728 w.D (aux_sym_4014 (pos α))) = z α := by
      intro β e
      obtain rfl := hpos e
      rfl
    show (if h : ∃ β, pos β = pos α then h.choose_spec ▸ z h.choose else 0) = z α
    rw [dif_pos ⟨α, rfl⟩]
    exact key _ _
  have hU : AuxNs2909 fun o (α : κ) => X (pos α) o := hX.comp (aux_lem_30302 r hr)
  have hI : AuxNs2970 fun α => X (pos α) := (aux_iff_lem_1763.mp hU).2
  have hC : AuxNs2970 fun α => auxDef_7175 p (X (pos α)) :=
    aux_lem_30452 hI (fun _ x => p.1.ι (aux_sym_1850 (w.aux_decl_33 1) x))
  have hKP : ∃ a : aux_sym_7243 p.1.P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (aux_sym_7243 p.1.P))
    exact ⟨a, fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
  have hsq : aux_sym_2804 (nnrealDef_53 w p X pos t) ^ 2 = ∑ α, (t α : ℝ) * t α * H (auxDef_7175 p (X (pos α))) := by
    rw [← aux_sym_2604]
    exact eq_of_nnreal_lem_197 (w.A.res p.1.P) hKP hC hC.1 t t
  have aux_sym_8036 : RingHom.ker p.1.ι ≠ ⊥ := by
    intro h0
    have hm := ring_hom_mem_lem_6 p.1.ι
    rw [h0, Ideal.mem_bot] at hm
    exact (Nat.cast_ne_zero (R := 𝓞 L)).2 p.1.P.2.ne_zero hm
  have : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) := Ideal.finiteQuotientOfFreeOfNeBot _ aux_sym_8036
  let _ : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofFinite _
  set q : ℝ := Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) with hq
  have hH : ∀ α, H (auxDef_7175 p (X (pos α))) ≤ q := by
    intro α
    let Y : aux_sym_1797 → 𝓞 L ⧸ RingHom.ker p.1.ι := fun o => Ideal.Quotient.mk _ (aux_sym_1850 (w.aux_decl_33 1) (X (pos α) o))
    have hY : Loc Y := (hI.1 α).comp (fun x => Ideal.Quotient.mk (RingHom.ker p.1.ι) (aux_sym_1850 (w.aux_decl_33 1) x))
    have h_step_55675 : auxDef_10189 (auxDef_7175 p (X (pos α))) Y := by
      intro o o' e
      have e' := Ideal.Quotient.eq.mp e
      exact (RingHom.sub_mem_ker_iff p.1.ι).mp e'
    rw [hq, Nat.card_eq_fintype_card]
    exact (aux_le_lem_9674 hY h_step_55675).trans (aux_sym_9833.log_card_le_lem_38 hY)
  rw [hsq, show (Fintype.card κ : ℝ) * q = ∑ _α : κ, q by simp]
  refine Finset.sum_le_sum fun α _ => ?_
  have h0 : 0 ≤ H (auxDef_7175 p (X (pos α))) := aux_le_lem_8290 _
  have aux_sym_9449 : (0 : ℝ) ≤ t α := (t α).2
  have aux_sym_799 : (t α : ℝ) ≤ 1 := by exact_mod_cast ht α
  have h_step_36891 : (t α : ℝ) * t α ≤ 1 := by nlinarith
  calc (t α : ℝ) * t α * H (auxDef_7175 p (X (pos α))) ≤ 1 * H (auxDef_7175 p (X (pos α))) :=
        mul_le_mul_of_nonneg_right h_step_36891 h0
    _ ≤ q := by rw [one_mul]; exact hH α

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs5384
