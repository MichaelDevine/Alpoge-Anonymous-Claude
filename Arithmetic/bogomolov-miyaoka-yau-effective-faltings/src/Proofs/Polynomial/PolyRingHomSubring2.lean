import Proofs.General.AuxDefs32

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs6146
open Polynomial

variable {K Ω : Type} [Field K] [Field Ω]

def subringDef_39 (G : Subring (K × Ω)) : Prop := ∀ b : Ω, ((0 : K), b) ∈ G → b = 0

theorem aux_lem_165 (Γ : Subring (K × Ω)) (hΓ : subringDef_39 Γ) :
    ∃ M, Γ ≤ M ∧ subringDef_39 M ∧ ∀ G, M ≤ G → subringDef_39 G → G = M := by
  obtain ⟨M, h_step_8075, hM⟩ := zorn_le_nonempty₀ {G : Subring (K × Ω) | subringDef_39 G}
    (fun c hc ch y hy => ⟨sSup c, fun b hb => by
      obtain ⟨G, hG, h⟩ := (Subring.mem_sSup_of_directedOn ⟨y, hy⟩ ch.directedOn).1 hb
      exact hc hG b h, fun G hG => le_sSup hG⟩) Γ hΓ
  exact ⟨M, h_step_8075, hM.prop, fun G h hG => (hM.eq_of_le hG h).symm⟩

def aux_sym_297 (M : Subring (K × Ω)) : M →+* K := (RingHom.fst K Ω).comp M.subtype

theorem aux_lem_16450 {M : Subring (K × Ω)} (hM : subringDef_39 M) : Function.Injective (aux_sym_297 M) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h1 : a.1.1 = 0 := ha
  have m : ((0 : K), a.1.2) ∈ M := by
    have := a.2
    rwa [show a.1 = (0, a.1.2) from Prod.ext h1 rfl] at this
  exact Subtype.ext (Prod.ext h1 (hM _ m))

def aux_sym_94 (M : Subring (K × Ω)) : Subring K := (aux_sym_297 M).range

def aux_decl_23 {M : Subring (K × Ω)} (hM : subringDef_39 M) : M ≃+* aux_sym_94 M :=
  RingEquiv.ofBijective (aux_sym_297 M).rangeRestrict ⟨fun _ _ h => aux_lem_16450 hM (congrArg Subtype.val h),
    (aux_sym_297 M).rangeRestrict_surjective⟩

def aux_sym_262 {M : Subring (K × Ω)} (hM : subringDef_39 M) : aux_sym_94 M →+* Ω :=
  ((RingHom.snd K Ω).comp M.subtype).comp (aux_decl_23 hM).symm.toRingHom

theorem aux_lem_9343 {M : Subring (K × Ω)} {m : K × Ω} (hm : m ∈ M) : m.1 ∈ aux_sym_94 M := ⟨⟨m, hm⟩, rfl⟩

theorem aux_lem_23434 {M : Subring (K × Ω)} (hM : subringDef_39 M) {m : K × Ω} (hm : m ∈ M) :
    aux_sym_262 hM ⟨m.1, aux_lem_9343 hm⟩ = m.2 := by
  have : (⟨m.1, aux_lem_9343 hm⟩ : aux_sym_94 M) = aux_decl_23 hM ⟨m, hm⟩ := rfl
  simp only [aux_sym_262, this, RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
    RingEquiv.symm_apply_apply]
  rfl

def polyRingHomSubringDef (B : Subring K) (g : B →+* Ω) : Prop :=
  ∀ (y : K) (ω : Ω), (∀ p : B[X], eval₂ B.subtype y p = 0 → eval₂ g ω p = 0) → y ∈ B

theorem of_subring_lem_21 {M : Subring (K × Ω)} (hM : subringDef_39 M) (hmax : ∀ G, M ≤ G → subringDef_39 G → G = M) :
    polyRingHomSubringDef (aux_sym_94 M) (aux_sym_262 hM) := fun y ω h => by
  let Φ : (aux_sym_94 M)[X] →+* K × Ω := RingHom.prod (eval₂RingHom (aux_sym_94 M).subtype y) (eval₂RingHom (aux_sym_262 hM) ω)
  have hle : M ≤ Φ.range := fun m hm => ⟨C ⟨m.1, aux_lem_9343 hm⟩, by
    simp only [Φ, RingHom.prod_apply, coe_eval₂RingHom, eval₂_C, aux_lem_23434 hM hm]; rfl⟩
  have hf : subringDef_39 Φ.range := by
    rintro b ⟨p, hp⟩
    have h1 : eval₂ (aux_sym_94 M).subtype y p = 0 := congrArg Prod.fst hp
    have h2 : eval₂ (aux_sym_262 hM) ω p = b := congrArg Prod.snd hp
    rw [← h2]
    exact h p h1
  have e := hmax _ hle hf
  have hX : (y, ω) ∈ M := e ▸ ⟨X, by simp [Φ]⟩
  exact aux_lem_9343 hX

end aux_sym_5167.AuxNs99.AuxNs6146
