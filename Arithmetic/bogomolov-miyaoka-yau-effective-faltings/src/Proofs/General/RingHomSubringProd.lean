import Proofs.General.AuxDefs32
import Proofs.Topology.FilterFinsetIInter
import Proofs.Polynomial.PolyRingHomSubring3

noncomputable section
namespace aux_sym_5167.AuxNs99
open AuxNs6146

theorem aux_lem_11196 (_h : AuxStruct185) : finsetDef_181 := by
  intro K _
  refine ⟨fun R Ω _ _ ψ => ?_, aux_lem_371⟩
  let Γ : Subring (K × Ω) := (RingHom.prod R.subtype ψ).range
  have hΓ : subringDef_39 Γ := by
    rintro b ⟨r, hr⟩
    have h1 : (r : K) = 0 := congrArg Prod.fst hr
    have h2 : ψ r = b := congrArg Prod.snd hr
    rw [← h2, show r = 0 from Subtype.ext h1, map_zero]
  obtain ⟨M, h_step_8075, hM, hmax⟩ := aux_lem_165 Γ hΓ
  have hE := of_subring_lem_21 hM hmax
  let W : ValuationSubring K :=
    { aux_sym_94 M with
      mem_or_inv_mem' := fun x => by
        rcases eq_or_ne x 0 with rfl | x0
        · exact .inl (aux_sym_94 M).zero_mem
        · exact val hE x0 }
  have h_step_28865 : R ≤ W.toSubring := fun a ha => aux_lem_9343 (h_step_8075 ⟨⟨a, ha⟩, rfl⟩)
  let ψ' : W →+* Ω :=
    { toFun := fun a => aux_sym_262 hM ⟨a.1, a.2⟩
      map_one' := (aux_sym_262 hM).map_one
      map_mul' := fun a b => (aux_sym_262 hM).map_mul ⟨a.1, a.2⟩ ⟨b.1, b.2⟩
      map_zero' := (aux_sym_262 hM).map_zero
      map_add' := fun a b => (aux_sym_262 hM).map_add ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ }
  refine ⟨W, h_step_28865, ψ', fun a => aux_lem_23434 hM (h_step_8075 ⟨a, rfl⟩), fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra c
    have v1 : W.valuation (a : K) = 1 := le_antisymm (W.valuation_le_one a) (not_lt.1 c)
    have u := ((W.valuation_eq_one_iff a).2 v1).map ψ'
    rw [h, isUnit_zero_iff] at u
    exact zero_ne_one u
  · by_contra c
    have m := AuxNs6146.aux_decl_367 hE (s := ⟨a.1, a.2⟩) c
    have u : IsUnit a := IsUnit.of_mul_eq_one (b := ⟨_, m⟩) (Subtype.ext (mul_inv_cancel₀ (aux_ne_zero_lem_180 c)))
    rw [W.valuation_eq_one_iff] at u
    exact (ne_of_lt h) u

end aux_sym_5167.AuxNs99
