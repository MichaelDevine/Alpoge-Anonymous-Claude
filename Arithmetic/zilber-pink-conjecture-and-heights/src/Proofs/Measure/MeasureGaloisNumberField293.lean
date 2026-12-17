module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs18
public import Proofs.Measure.MeasureGaloisNumberFieldEq137
public import Proofs.Measure.MeasureGaloisNumberField289
public import Proofs.Galois.GaloisNumberFieldDistEqZero6
public import Proofs.General.NnrealEq10
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureFilterDistEq14

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs4082
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_finset_lem_380 {K : Type} [Field K] {W : AuxStruct53 K} {Ξ h_step_14826 : W.M.F} (h_step_53136 : aux_sym_6440.aux_sym_9799 Ξ h_step_14826)
    {ι : Type} (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, aux_sym_6440.AuxNs5301 Ξ h_step_14826 (u i)) :
    aux_sym_6440.AuxNs5301 Ξ h_step_14826 (aux_sym_4518 s u) := by
  apply aux_sym_6440.aux_sym_9799.aux_lem_31647 h_step_53136
  have h₁ := sum_lem_175 Ξ s u
  have h₂ := sum_lem_175 h_step_14826 s u
  have h₀ : ∑ i ∈ s, (aux_sym_6129 Ξ (u i) + aux_sym_6129 h_step_14826 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [aux_sym_876 Ξ, aux_sym_876 h_step_14826]; exact aux_sym_6440.aux_sym_9799.aux_sym_187 h_step_53136 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [aux_sym_876 (aux_sym_4518 s u) Ξ, aux_sym_876 (aux_sym_4518 s u) h_step_14826]
  linarith

theorem aux_lem_6631 {B : aux_sym_788} {Γ Δ : Type} {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : B.auxDef_7216 Z)
    (hf : auxDef_10189 Z' Z) : B.auxDef_7216 Z' := by
  obtain ⟨⟨I, hI⟩, hc⟩ := h
  exact ⟨⟨I, fun x y hxy => hf x y (hI hxy)⟩, fun x y hxy => hf x y (hc hxy)⟩

theorem aux_lem_29852 {w : AuxNs1686 L} (p : aux_sym_360 L) {B : aux_sym_788} {Γ Δ : Type} {Y : aux_sym_1797 → Δ} (aux_sym_2192 : B.Is Y)
    {Z : aux_sym_1797 → Γ} (aux_sym_5944 : B.auxDef_7216 Z) :
    aux_sym_6440.AuxNs5301 (B.top (w.A.res p.1.P)) (B.aux_sym_191 (w.A.res p.1.P)) (aux_sym_9505 (w.A.res p.1.P) Z) := by
  haveI : w.W.IsDense := w.toAuxStruct6.aux_lem_6289
  have h_step_19063 : aux_sym_6440.aux_sym_9799 (B.top w.W) (B.aux_sym_191 w.W) := aux_lem_32829 w.toAuxStruct6 B
  have hy : aux_sym_6440.AuxNs5301 (B.top w.W) (B.aux_sym_191 w.W) (aux_sym_9505 w.W Z) :=
    (aux_lem_24048 w.toAuxStruct6 B (aux_lem_13361 aux_sym_5944.1) (aux_sym_34.aux_sym_90 (aux_sym_9660 aux_sym_5944.1) aux_sym_5944)).1
  have htop : B.top w.W = aux_sym_9505 w.W Y := by
    have hB' : Setoid.ker Y = B.aux_sym_353 := aux_sym_2192
    unfold aux_sym_9505 aux_sym_788.top
    rw [hB']
  have hu : AuxNs6591 w.toAuxStruct6 (B.top w.W) := by
    rw [htop]
    exact aux_lem_23461 aux_sym_2192.aux_decl_367
  have hu' : AuxNs6591 w.toAuxStruct6 (B.aux_sym_191 w.W) := aux_lem_8548 B
  have hr : aux_sym_6440.aux_sym_9799 (w.auxDef_6224 p (B.top w.W)) (w.auxDef_6224 p (B.aux_sym_191 w.W)) := by
    simpa only [one_smul] using of_nnreal_lem_53 w.toAuxStruct6 p B 1
  have hk := (aux_eq_lem_16120 w.toAuxStruct6 p hu hu' h_step_19063 h_step_19063 hy hr).1
  rwa [aux_eq_lem_7841 w.toAuxStruct6 p B, aux_eq_lem_8801 w.toAuxStruct6 p B, aux_eq_lem_6944 w.toAuxStruct6 p aux_sym_5944.1] at hk

theorem of_alg_hom_nnreal_lem {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ}
    {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172} {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → aux_sym_1797 → aux_sym_8728 w.D ω} (hG : AlgHomNnrealCardStruct2 K aux_sym_4014 a Λ X pos ω W) {k : auxDef_4947} {aux_sym_6369 aux_sym_7144 : aux_sym_788}
    (hk : ∀ γ, aux_decl_574 k (X γ) = auxDef_5517 w X pos W γ) (h_step_4176 : ∀ α, aux_decl_574 k (W α) = W α)
    (hBX : aux_sym_6369.Is (fun o α => X (pos α) o)) (h_step_41714 : aux_sym_7144.Is (fun o α => W α o))
    (h_step_3508 : aux_sym_7144.auxDef_7216 (fun o γ => X γ o))
    (h_step_34770 : aux_sym_6369.auxDef_7216 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    aux_sym_6440.AuxNs5301 (aux_sym_6369.top (w.A.res p.1.P)) (aux_sym_6369.aux_sym_191 (w.A.res p.1.P)) (aux_sym_4646 (w.A.res p.1.P) (fun α => auxDef_7175 p (W α)) t) ∧
      aux_sym_6440.AuxNs5301 (aux_sym_6369.top (w.A.res p.1.P)) (aux_sym_6369.aux_sym_191 (w.A.res p.1.P)) (aux_sym_7144.top (w.A.res p.1.P)) := by
  have h_step_25290 : aux_sym_6369.auxDef_7216 (fun o α => W α o) :=
    aux_lem_6631 h_step_34770 fun o o' h => congrArg Prod.snd h
  have h_step_19063 : aux_sym_6440.aux_sym_9799 (aux_sym_6369.top (w.A.res p.1.P)) (aux_sym_6369.aux_sym_191 (w.A.res p.1.P)) := aux_sym_788.aux_sym_2786 aux_sym_6369
  refine ⟨?_, ?_⟩
  · unfold aux_sym_4646
    refine of_finset_lem_380 h_step_19063 _ fun α _ => h_step_19063.aux_sym_5039 ?_ _
    refine aux_lem_29852 p hBX (aux_lem_6631 h_step_25290 fun o o' h => ?_)
    show p.1.ι (w.algHomDef_175 1 (W α) o) = p.1.ι (w.algHomDef_175 1 (W α) o')
    have h2 : W α o = W α o' := congrFun h α
    simp only [AuxNs1686.algHomDef_175, h2]
  · have htop : aux_sym_7144.top (w.A.res p.1.P) = aux_sym_9505 (w.A.res p.1.P) (fun o α => W α o) := by
      have hB' : Setoid.ker (fun o α => W α o) = aux_sym_7144.aux_sym_353 := h_step_41714
      unfold aux_sym_9505 aux_sym_788.top
      rw [hB']
    rw [htop]
    exact aux_lem_29852 p hBX h_step_25290

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs4082
