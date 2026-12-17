module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs18
public import Proofs.Galois.GaloisNumberFieldAlgHomEqZero9
public import Proofs.Ideal.IdealRingHomZmodEq
public import Proofs.Measure.MeasureFilterDist28
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasureFilterDistExists3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs3556
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_eq_lem_2669 {K : Type} [Field K] (M : AuxStruct53 K) {Γ Δ : Type} (f : Γ → Δ)
    (hf : Function.Injective f) (Y : aux_sym_1797 → Γ) : aux_sym_9505 M (fun o => f (Y o)) = aux_sym_9505 M Y :=
  aux_eq_lem_12077 (fun ω ω' h => by simp only [h]) (fun ω ω' h => hf h)

theorem of_alg_hom_nnreal_lem_11 {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ}
    {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172} {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → aux_sym_1797 → aux_sym_8728 w.D ω} (hG : AlgHomNnrealCardStruct2 K aux_sym_4014 a Λ X pos ω W) {aux_sym_6369 : aux_sym_788} (hBX : aux_sym_6369.Is (fun o α => X (pos α) o)) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    aux_sym_4646 w.W (fun α o => auxDef_7175 p (X (pos α)) o + auxDef_7175 p (W α) o) t ⊞₂ aux_sym_6369.top w.W =
      aux_sym_4646 w.W (fun α => auxDef_7175 p (W α)) t ⊞₂ aux_sym_6369.top w.W := by
  classical
  haveI : w.W.IsDense := w.toExt.aux_lem_6289
  obtain ⟨R, _, e, he⟩ := aux_sym_9833.Field.IdealRingHomNs.ideal_ring_hom_eq_lem_4 (w.aux_decl_33 1) p.1.ι hG.dvd
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofSurjective (fun x => (e x).1) fun c => by
    obtain ⟨x, hx⟩ := e.surjective (c, (e 0).2)
    exact ⟨x, by simp only [hx]⟩
  set E : aux_sym_1797 → κ → 𝓞 L ⧸ RingHom.ker p.1.ι := fun o α => Ideal.Quotient.mk (RingHom.ker p.1.ι) (aux_sym_1850 (w.aux_decl_33 1) (W α o)) with h_step_41183
  set Z : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (aux_sym_4014 (pos α)) := fun o α => X (pos α) o with h_step_28647
  set f : (∀ α, aux_sym_8728 w.D (aux_sym_4014 (pos α))) → κ → 𝓞 L ⧸ RingHom.ker p.1.ι := fun z α => Ideal.Quotient.mk (RingHom.ker p.1.ι) (aux_sym_1850 (w.aux_decl_33 1) (z α)) with h_step_21895
  obtain ⟨-, h_step_29740, h_step_16836⟩ := aux_sym_3104.1 hG.fld_1969
  have h_step_50981 : AuxNs2909 E := by
    have h1 := aux_sym_1069.aux_lem_17925 h_step_29740
      ((Equiv.piCongrRight fun _ : κ => e).trans (Equiv.arrowProdEquivProdArrow κ (fun _ => 𝓞 L ⧸ RingHom.ker p.1.ι) (fun _ => R)))
    have h2 : AuxNs2909 (aux_sym_352 (fun o α => (e (W α o)).1) fun o α => (e (W α o)).2) := h1
    have h3 := (aux_sym_3104.1 h2).1
    have h4 : (fun o α => (e (W α o)).1) = E := by
      funext o α
      simp only [he, h_step_41183]
    rwa [h4] at h3
  have h_step_26938 : Indep E Z := by
    refine h_step_16836.symm.mono (fun ω₁ ω₂ h => ?_) (fun ω₁ ω₂ h => ?_)
    · funext α
      have := congrFun h α
      simp only at this
      simp only [h_step_41183, this]
    · funext α
      have := congrFun h (pos α)
      simp only at this
      simp only [h_step_28647, this]
  have hx := (aux_sym_9833.Field.AuxNs305.aux_sym_2680 (h := w.toAuxStruct6) (G := fun _ : κ => 𝓞 L ⧸ RingHom.ker p.1.ι) t).eqv
  have hle := aux_sym_9833.Field.AuxNs305.aux_sym_1350 (h := w.toAuxStruct6) (G := fun _ : κ => 𝓞 L ⧸ RingHom.ker p.1.ι) (s₀ := 1) ht
  have key := eq_of_nnreal_lem_301 hx hle h_step_50981 h_step_26938 f
  rw [one_smul] at key
  have htop : aux_sym_6369.top w.W = aux_sym_9505 w.W Z := aux_sym_788.Is.top hBX
  rw [htop]
  have hl : aux_sym_4646 w.W (fun α o => auxDef_7175 p (X (pos α)) o + auxDef_7175 p (W α) o) t =
      aux_sym_4646 w.toAuxStruct6.W (fun α o => (E o + f (Z o)) α) t := by
    unfold aux_sym_4646
    refine aux_eq_lem_11186 fun α _ => ?_
    congr 1
    show aux_sym_9505 w.W (fun o => auxDef_7175 p (X (pos α)) o + auxDef_7175 p (W α) o) = aux_sym_9505 w.W (fun o => (E o + f (Z o)) α)
    have : (fun o => auxDef_7175 p (X (pos α)) o + auxDef_7175 p (W α) o) =
        fun o => RingHom.kerLift p.1.ι ((E o + f (Z o)) α) := by
      funext o
      simp only [h_step_41183, h_step_21895, h_step_28647, Pi.add_apply, map_add, RingHom.kerLift_mk, auxDef_7175, AuxNs1686.algHomDef_175]
      exact add_comm _ _
    rw [this]
    exact aux_eq_lem_2669 _ _ (RingHom.kerLift_injective _) _
  have hr : aux_sym_4646 w.W (fun α => auxDef_7175 p (W α)) t = aux_sym_4646 w.toAuxStruct6.W (fun α o => E o α) t := by
    unfold aux_sym_4646
    refine aux_eq_lem_11186 fun α _ => ?_
    congr 1
    show aux_sym_9505 w.W (auxDef_7175 p (W α)) = aux_sym_9505 w.W (fun o => E o α)
    have : auxDef_7175 p (W α) = fun o => RingHom.kerLift p.1.ι (E o α) := by
      funext o
      simp only [h_step_41183, RingHom.kerLift_mk, auxDef_7175, AuxNs1686.algHomDef_175]
    rw [this]
    exact aux_eq_lem_2669 _ _ (RingHom.kerLift_injective _) _
  rw [hl, hr]
  exact key

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs3556
