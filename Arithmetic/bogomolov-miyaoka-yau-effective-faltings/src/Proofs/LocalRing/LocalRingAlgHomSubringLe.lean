import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace75
import Proofs.LocalRing.LocalRingAlgHomSubringMem

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V IsLocalRing

namespace LocalRingAlgHomNs
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem aux_lem_5070 {U : ValuationSubring L} (hf : f ∈ U) : gen W.toSubring {f} ≤ aux_decl_367 W f U := fun x hx =>
  Subring.subset_closure ⟨f, .inl rfl, hf, 1, one_mem _, map_one _, by
    rw [one_mul]
    exact iff_of_subring_lem_4.2 (isIntegral_algebraMap (R := gen W.toSubring {f}) (x := ⟨x, hx⟩))⟩

theorem alg_hom_eq_lem_374 [IsAlgClosed K] [aux_sym_6047 K L] (P : aux_sym_360 K L) (a : K) (h : P.1 (f - algebraMap K L a) ≤ 1) :
    aux_sym_2999 P f = aux_sym_2999 P (f - algebraMap K L a) := by
  have e : P.ev f = a + P.ev (f - algebraMap K L a) := P.aux_sym_4299 (by
    rw [map_add, ← sub_sub]
    exact P.aux_lem_12156 h)
  rw [aux_sym_2999, e, map_add, ← sub_sub]

end LocalRingAlgHomNs

theorem aux_lem_21618 (h : AuxStruct48) : AuxNs4949.auxDef_282 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν aux_sym_939 i
  obtain ⟨aux_sym_7635, aux_sym_4725, hV, hb, hs⟩ := h.basic K L W hW
  obtain ⟨-, huniq, -, -⟩ := h.exact K L W hW f m Q ν
  have on := ν.fld_797 i
  have lw := h.fld_2605 K L W hW f ν.tr
  have lb := lw _ (hb (ν.aux_sym_6215 i)).1
  have hQ : auxDef_12769 ν i (Q i) := (ν.centre i).symm
  have only : ∀ b : AuxNs364 L W, b.1 ∈ aux_decl_481 W f → b.aux_decl_367 f = subringDef_44 ν i → b = ν.aux_sym_6215 i := fun b aux_sym_10396 e =>
    by_contra fun ne => ν.off i (huniq _ b on aux_sym_10396 e.symm (Ne.symm ne)).1
  have aux_sym_9404 : ∀ z ∈ subringDef_44 ν i, z ∈ (ν.aux_sym_6215 i).1.V ∧ (ν.aux_sym_6215 i).2.1 ((ν.aux_sym_6215 i).1.aux_sym_27 z) ≤ 1 := fun z hz =>
    ((hb _).2 z).2.1.1 (lb.2.2.1 hz)
  have aux_sym_8069 : ∀ P, auxDef_12769 ν i P → ∀ z ∈ subringDef_44 ν i, P.1 z ≤ 1 ∧ P.ev z ∈ W := fun P e z hz =>
    ((hs P).2 z).2.1.1 ((lw _ (hs P).1).2.2.1 (e.ge hz))
  have small : ∀ P, auxDef_12769 ν i P → ∀ z ∈ subringDef_44 ν i,
      (W.valuation (P.ev z) < 1 ↔ (ν.aux_sym_6215 i).2.1 ((ν.aux_sym_6215 i).1.aux_sym_27 z) < 1) := fun P e z hz =>
    ⟨fun s => (((hb _).2 z).2.2.1 ((((lw _ (hs P).1).2.2.2.2.2.2.2.1 _ (hb _).1).1 e z (e.ge hz)).2
      (((hs P).2 z).2.2.2 ⟨(aux_sym_8069 P e z hz).1, s⟩))).2,
    fun s => (((hs P).2 z).2.2.1 (((lb.2.2.2.2.2.2.2.1 _ (hs P).1).1 e.symm z hz).2
      (((hb _).2 z).2.2.2 ⟨(aux_sym_9404 z hz).1, s⟩))).2⟩
  have aux_sym_1002 : ∀ z, z ∈ subringDef_44 ν i ↔ z ∈ (ν.aux_sym_6215 i).1.V ∧ ∀ P : aux_sym_360 K L, auxDef_12769 ν i P → P.1 z ≤ 1 := fun z =>
    ⟨fun hz => ⟨(aux_sym_9404 z hz).1, fun P e => (aux_sym_8069 P e z hz).1⟩, fun hz =>
      h.locality K L W hW f ν.tr _ (hb (ν.aux_sym_6215 i)).1 ((hb _).2 f).1 z (fun b aux_sym_10396 e => only b aux_sym_10396 e ▸ hz.1) hz.2⟩
  obtain ⟨a, a1, o⟩ := aux_sym_939.1 (ν.aux_sym_6215 i) (.inr ⟨i, rfl⟩)
  have aux_sym_9400 : a ∈ W := (W.valuation_le_one_iff _).1 a1.le
  have aux_sym_6612 : (ν.aux_sym_6215 i).1.aux_sym_27 (f - algebraMap K L a) ≠ 0 := fun e => by simp [e, aux_sym_360.aux_sym_61] at o
  have lt : (ν.aux_sym_6215 i).2.1 ((ν.aux_sym_6215 i).1.aux_sym_27 (f - algebraMap K L a)) < 1 := (aux_sym_360.aux_lem_281 _ aux_sym_6612).1 (by omega)
  have aux_sym_3082 : f - algebraMap K L a ∈ (ν.aux_sym_6215 i).1.V := sub_mem on.1 (((ν.aux_sym_6215 i).1.above a).2 aux_sym_9400)
  have fb : f ∈ (ν.aux_sym_6215 i).ring := by
    have := add_mem (((hb _).2 _).2.1.2 ⟨aux_sym_3082, lt.le⟩) (((hb (ν.aux_sym_6215 i)).1 a).2 aux_sym_9400)
    rwa [sub_add_cancel] at this
  have h_step_42461 : ∀ c ∈ W, algebraMap K L c ∈ subringDef_44 ν i := fun c hc => LocalRingAlgHomNs.aux_lem_5070 fb (alg_hom_mem_of_subring_lem hc)
  have aux_sym_2492 : f ∈ subringDef_44 ν i := LocalRingAlgHomNs.aux_lem_5070 fb (aux_sym_6336 rfl)
  have ce : ∀ P, auxDef_12769 ν i P → ∀ z ∈ subringDef_44 ν i, aux_sym_2999 P z ∈ subringDef_44 ν i := fun P e z hz =>
    sub_mem hz (h_step_42461 _ (aux_sym_8069 P e z hz).2)
  have h_step_43934 := sub_mem aux_sym_2492 (h_step_42461 a aux_sym_9400)
  have red : ∀ P, auxDef_12769 ν i P → (ν.aux_sym_6215 i).1.aux_sym_27 (aux_sym_2999 P f) = (ν.aux_sym_6215 i).1.aux_sym_27 (f - algebraMap K L a) :=
    fun P e => by
      obtain ⟨aux_sym_1323, aux_sym_1492⟩ := aux_sym_8069 P e _ h_step_43934
      rw [LocalRingAlgHomNs.alg_hom_eq_lem_374 P a aux_sym_1323, aux_sym_2999, (ν.aux_sym_6215 i).1.aux_eq_lem_5028 aux_sym_3082 (((ν.aux_sym_6215 i).1.above _).2 aux_sym_1492),
        (ν.aux_sym_6215 i).1.aux_sym_4371 ⟨_, aux_sym_1492⟩,
        (residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 ((small P e _ h_step_43934).2 lt)), map_zero, sub_zero]
  have par := fun P (e : auxDef_12769 ν i P) => ((h.aux_sym_1139 K L W hW f m Q ν).2 _ on (ν.off i) P e).2 _ (ce P e f aux_sym_2492)
    (by rw [red P e, o]) (P.aux_lem_12156 (aux_sym_8069 P e f aux_sym_2492).1)
  have away : ∀ P, auxDef_12769 ν i P → P ≠ Q i → P.1 (aux_sym_2999 (Q i) f) = 1 := fun P e ne =>
    (aux_sym_8069 P e _ (ce _ hQ f aux_sym_2492)).1.eq_of_not_lt fun s => ne ((par _ hQ).2 P e s)
  refine ⟨⟨(par _ hQ).1, ce _ hQ f aux_sym_2492, by rw [red _ hQ, o]⟩, only, aux_sym_1002,
    fun P e => ⟨(par P e).1, fun ne => ⟨away P e ne, ?_⟩⟩,
    fun z hz => ⟨(aux_sym_8069 _ hQ z hz).2, (aux_sym_1002 _).2 ⟨?_, fun P e => ?_⟩, (aux_sym_9404 z hz).2, small _ hQ z hz⟩⟩
  · rintro ⟨j, rfl⟩
    exact ne (congrArg Q (ν.inj (only _ (ν.fld_797 j) ((ν.centre j).trans e))))
  · rw [← ValuationSubring.valuation_le_one_iff, map_div₀, (ν.aux_sym_6215 i).1.aux_iff_lem_786.1 ((red _ hQ).trans_ne aux_sym_6612),
      div_one, ValuationSubring.valuation_le_one_iff]
    exact (aux_sym_9404 _ (ce _ hQ z hz)).1
  · rw [map_div₀]
    by_cases ne : P = Q i
    · subst ne
      have aux_sym_9003 := (par _ hQ).1
      have u0 : aux_sym_2999 (Q i) f ≠ 0 := fun e => by simp [e, aux_sym_360.aux_sym_61] at aux_sym_9003
      refine div_le_one_of_le₀ ?_ zero_le
      rw [(Q i).aux_eq_lem_12141 u0, aux_sym_9003]
      exact IntermediateFieldValuationNs10.aux_lem_166.1 ((Q i).aux_lem_12156 (aux_sym_8069 _ hQ z hz).1)
    · rw [away P e ne, div_one]
      exact (aux_sym_8069 P e _ (ce _ hQ z hz)).1

end aux_sym_5167.AuxNs99.AuxNs4949
