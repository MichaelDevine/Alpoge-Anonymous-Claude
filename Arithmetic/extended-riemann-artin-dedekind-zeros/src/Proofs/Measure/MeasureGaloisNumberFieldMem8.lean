module

public import Proofs.Measure.MeasureGaloisNumberField69
public import Proofs.Measure.MeasureGaloisNumberFieldMem9
public import Proofs.Measure.MeasureGaloisNumberFieldLe184
public import Proofs.Galois.GaloisNumberFieldDistEq7
public import Proofs.Measure.MeasureZmodPrime146

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs3638
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964.MeasureGaloisNs80

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def finsetOptionDef_5 (E : AuxNs3964 L) {μ : Type} [DecidableEq μ] {q : Option μ → ℕ} (S : Finset μ)
    (V : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)
  | none => V none
  | some k => if k ∈ S then E.aux_sym_10502 (V (some k)) (V none) else V (some k)

theorem dist_le_of_finset_card_lem (E : AuxNs3964 L) {μ : Type} [Fintype μ] [DecidableEq μ] {m r e : ℕ} {s : aux_sym_4209 L}
    {q : Option μ → ℕ} [∀ i, NeZero (q i)] (V : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (hc : 1 ≤ E.aux_sym_2847)
    (hnone : q none = E.P ^ e) (hsome : ∀ k, q (some k) = E.P ^ e * E.Υ ^ 2)
    (hcard : 2 * (Fintype.card (Option μ) : ℝ) ≤ E.sc.T) (h_step_34073 : ∀ i, E.AuxNs2627 m s (q i))
    (h_step_51285 : ∀ i, E.AuxNs421 m r (q i)) (hV : E.auxDef_4480 V) (S : Finset μ) (k : μ) (hk : k ∉ S)
    (h_step_3873 : aux_sym_297 (fun o => E.w.algHomDef_175 1 (E.aux_sym_10502 (V (some k)) (V none)) o ≠
      E.w.algHomDef_175 1 (V (some k)) o + E.w.algHomDef_175 1 (V none) o) ≤ E.sc.τ / 8) :
    dist (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q (finsetOptionDef_5 E (insert k S) V)))
      (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q (finsetOptionDef_5 E S V))) ≤ E.sc.e * E.sc.T ^ 2 := by
  have aux_sym_5952 : ∀ T : Finset μ, E.auxDef_4480 (finsetOptionDef_5 E T V) := by
    intro T
    have h := aux_sym_1069.aux_lem_17925 hV (MeasureGaloisNs54.finsetOptionDef_10 E.w.D T q)
    have he : (fun o i => finsetOptionDef_5 E T V i o) =
        fun o => MeasureGaloisNs54.finsetOptionDef_10 E.w.D T q (fun i => V i o) := by
      funext o i
      cases i with
      | none => rfl
      | some j =>
        by_cases hj : j ∈ T
        · simp only [finsetOptionDef_5, MeasureGaloisNs54.finsetOptionDef_10, MeasureGaloisNs54.zmodFinsetOptionDef, Equiv.coe_fn_mk,
            hj, ↓reduceIte]
          rfl
        · simp only [finsetOptionDef_5, MeasureGaloisNs54.finsetOptionDef_10, MeasureGaloisNs54.zmodFinsetOptionDef, Equiv.coe_fn_mk,
            hj, ↓reduceIte]
    unfold AuxNs3964.auxDef_4480
    rw [he]
    exact h
  have aux_sym_8036 : (some k : Option μ) ≠ none := Option.some_ne_none k
  have hsplit : ∀ T : Finset μ, E.finsetDef_88 (fun _ => s) q (finsetOptionDef_5 E T V) =
      (E.ℛ.aux_sym_3555 s (q (some k)) (finsetOptionDef_5 E T V (some k)) ⊞₂ E.ℛ.aux_sym_3555 s (q none) (V none)) ⊞₂
        aux_sym_4518 ((Finset.univ.erase (some k)).erase none) (fun i => E.ℛ.aux_sym_3555 s (q i) (finsetOptionDef_5 E T V i)) := by
    intro T
    unfold AuxNs3964.finsetDef_88
    exact (MeasureGaloisNs54.finset_lem_40 E (fun _ => s) q (finsetOptionDef_5 E T V) h_step_34073 (aux_sym_5952 T)).aux_eq_lem_7357
      (Finset.mem_univ _) (Finset.mem_univ _) aux_sym_8036
  have h_step_12352 : aux_sym_4518 ((Finset.univ.erase (some k)).erase none)
        (fun i => E.ℛ.aux_sym_3555 s (q i) (finsetOptionDef_5 E (insert k S) V i)) =
      aux_sym_4518 ((Finset.univ.erase (some k)).erase none) (fun i => E.ℛ.aux_sym_3555 s (q i) (finsetOptionDef_5 E S V i)) := by
    apply aux_sym_7945.aux_eq_lem_11186
    intro i hi
    rcases i with _ | j
    · simp at hi
    · have hjk : j ≠ k := by
        rintro rfl
        simp at hi
      have h1 : finsetOptionDef_5 E (insert k S) V (some j) = finsetOptionDef_5 E S V (some j) := by
        by_cases hj : j ∈ S <;> simp [finsetOptionDef_5, hj, hjk]
      rw [h1]
  have aux_sym_6640 : finsetOptionDef_5 E (insert k S) V (some k) = E.aux_sym_10502 (V (some k)) (V none) := by
    simp [finsetOptionDef_5]
  have aux_sym_6142 : finsetOptionDef_5 E S V (some k) = V (some k) := by
    simp [finsetOptionDef_5, hk]
  rw [hsplit (insert k S), hsplit S, h_step_12352, aux_sym_6640, aux_sym_6142]
  refine (aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_64 E.S _ _).trans ?_
  refine (aux_sym_9833.dist_le_lem_246 _ _ _).trans ?_
  have hXY : AuxNs2909 (aux_sym_352 (V (some k)) (V none)) :=
    aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs4729.aux_lem_5659 V hV aux_sym_8036
  have hX' : AuxNs2909 (E.aux_sym_10502 (V (some k)) (V none)) :=
    (hXY.aux_lem_5600 (fun y j => (((y j).val : ℕ) : ZMod (q (some k))))).aux_decl_90
  have ht := AuxNs2492.aux_lem_33213 E (h_step_34073 (some k))
  exact E.ℛ.dist_le_lem_268 hc ht ht (fun _ _ _ => le_rfl) (h_step_34073 (some k)).2.2.2.2 (h_step_34073 none).2.2.2.2
    (h_step_34073 (some k)).2.2.2.2 hXY hX' 1 (Or.inl rfl) (by simpa only [one_mul] using h_step_3873)

end aux_sym_10207.AuxNs3964.AuxNs3638

end
