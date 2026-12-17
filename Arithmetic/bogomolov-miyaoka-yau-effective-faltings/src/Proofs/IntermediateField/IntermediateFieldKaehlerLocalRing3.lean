import Proofs.Scheme.SchemeIntermediateFieldNumberField34

noncomputable section
namespace aux_sym_5167.AuxNs99.aux_sym_5586
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126

theorem aux_lem_9043 (h : AuxStruct84) : AuxNs4199 := by
  intro K L _ _ _ _ _ _ Φ Φ' d S S' hO U hU
  let W : ValuationSubring K := U.comap (algebraMap K L)
  have aux_sym_1303 : AuxNs4698 W U := fun _ => Iff.rfl
  have rat : ∀ V : ValuationSubring L, (∀ a ∈ W, algebraMap K L a ∈ V) → AuxNs243 V := fun V hV q => by
    rw [← map_ratCast (algebraMap K L)]
    exact hV _ ((aux_sym_1303 _).1 (by rw [map_ratCast]; exact hU q))
  have hW : AuxNs243 W := fun q => (aux_sym_1303 _).1 (by rw [map_ratCast]; exact hU q)
  obtain ⟨j, hj, η, γ, h_step_27162, eη, up⟩ := h.fld_1869 K L Φ d S W U hW aux_sym_1303
  obtain ⟨s, γ', sU, ⟨x₀, m₀, d₀⟩, low⟩ := h.fld_837 K L Φ' d S' U hU
  have le : ∀ V a a', S.AuxNs32 V a → S'.AuxNs32 V a' → (S.Le S' V ↔ V.valuation a ≤ V.valuation a') :=
    fun V a a' p p' => (h.fld_1536 L V _ _ _ _ _ a Φ.pos S.fld_781 p).2 _ _ _ _ _ a' Φ'.pos S'.fld_781 p'
  have n' : γ' ≠ 0 := (low U hU sU).1.1
  have mem : ∀ V : ValuationSubring L, η / γ' ^ j ∈ V ↔ V.valuation η ≤ V.valuation γ' ^ j := fun V => by
    rw [← V.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 (by simpa using n')) _)]
  rw [le U γ γ' h_step_27162 (low U hU sU).1, ← pow_le_pow_iff_left₀ zero_le zero_le hj.ne', ← eη, ← mem]
  refine h.fld_1551 K L W hW U s _ aux_sym_1303 sU ⟨x₀, m₀, fun a => d₀ ?_⟩ (fun O o aux_sym_2887 => ?_) fun V sV x m mv => ?_
  · obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one K x₀
      (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible a.isIntegral))
    exact d.map_algebraMap c
  · obtain ⟨a, aux_sym_6198, la⟩ := up O fun a _ => o a
    exact (mem O).2 (la.trans (pow_le_pow_left₀ zero_le
      ((le O a γ' aux_sym_6198 (low O (rat O fun a _ => o a) aux_sym_2887).1).1 (hO O o)) j))
  · have c : ∀ a ∈ W, algebraMap K L a ∈ V.V := fun a => (V.above a).2
    obtain ⟨a, aux_sym_6198, la⟩ := up V.V c
    obtain ⟨b, v, aux_sym_6682, lb⟩ := h.aux_sym_6114 K L Φ d S V.V (rat _ c)
    obtain ⟨aux_sym_3501, aux_sym_3308, -⟩ := h.derive K L W hW d (fun e => d₀ (by simp [e])) V x mv
    have := (V.V.valuation_le_one_iff _).2 (aux_sym_3308 v)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using aux_sym_3501))] at this
    refine (mem _).2 (la.trans (pow_le_pow_left₀ zero_le ?_ j))
    exact ((h.fld_1536 L _ _ _ _ _ _ a Φ.pos S.fld_781 aux_sym_6198).1 b aux_sym_6682).trans_le
      (lb.trans (this.trans ((low _ (rat _ c) sV).2 x m)))

end aux_sym_5167.AuxNs99.aux_sym_5586
