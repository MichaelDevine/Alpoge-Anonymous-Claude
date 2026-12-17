module

public import Proofs.Scheme.MeasureSchemeGalois2
import Proofs.General.Card29

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs1879
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : AuxNs3964 L}

theorem aux_lem_2022 (F : E.AuxNs1635) {k : ℕ} (hk : k < F.r) :
    AuxNs2909 fun ω => (F.X.X k ω, T₀ F k ω, F.X.X (k + 1) ω) := by
  have hk' : k < F.S.r := by rw [F.r_eq]; exact hk
  have hfr := F.X.aux_lem_18355 k hk'.le
  have hp : AuxNs2909 (aux_sym_352 (fun ω => (F.X.X k ω, T₀ F k ω, F.X.X (k + 1) ω)) F.X.U) := by
    refine of_card_lem_76 hfr (fun ω ω' => ?_) ?_
    · simp only [aux_sym_352, T₀, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, hU⟩
        refine ⟨⟨by simpa using congrFun h2 ⟨0, by omega⟩, ⟨h1, funext fun i => congrFun h2 ⟨i + 2, by omega⟩⟩,
          congrFun h2 ⟨1, by omega⟩⟩, hU⟩
      · rintro ⟨⟨h0, ⟨h1, hh⟩, h_step_48525⟩, hU⟩
        refine ⟨h1, funext fun i => ?_, hU⟩
        rcases i with ⟨i, hi⟩
        match i, hi with
        | 0, _ => simpa using h0
        | 1, _ => exact h_step_48525
        | i + 2, hi => exact congrFun hh ⟨i, by omega⟩
    · have e1 : (∏ x : Fin (F.S.r + 1 - k), ∏ _c : E.w.D, Fintype.card (ZMod (F.S.N (k + (x : ℕ))))) =
          (∏ _c : E.w.D, Fintype.card (ZMod (F.S.N k))) * (∏ _c : E.w.D, Fintype.card (ZMod (F.S.N (k + 1)))) *
            ∏ x : Fin (F.S.r - k - 1), ∏ _c : E.w.D, Fintype.card (ZMod (F.S.N (k + ((x : ℕ) + 2)))) := by
        rw [show F.S.r + 1 - k = F.S.r - k - 1 + 2 by omega, Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.val_succ, Fin.val_zero, add_zero, zero_add, Nat.reduceAdd, add_assoc]
        ring
      simp only [Fintype.card_prod, Fintype.card_pi, aux_sym_8659]
      rw [e1]
      ring
  exact aux_sym_1069.aux_sym_9113 hp

theorem aux_lem_33406 (F : E.AuxNs1635) {k : ℕ} (hk : k < F.r) : AuxNs2909 fun ω γ => aux_sym_5124 F k γ ω := by
  have h2 : AuxNs2909 (aux_sym_352 (T₀ F k) (F.X.X (k + 1))) :=
    aux_sym_1069.aux_sym_10511 (E := F.X.X k) (aux_lem_2022 F hk)
  refine of_card_lem_76 h2 (fun ω ω' => ?_) ?_
  · simp only [aux_sym_352, T₀, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hc⟩
      funext γ
      rcases γ with (i | i) | u
      · rw [congrFun (aux_eq_lem_13603 F k i) ω, congrFun (aux_eq_lem_13603 F k i) ω']; exact congrFun ha i
      · rw [congrFun (aux_eq_lem_8209 F k i) ω, congrFun (aux_eq_lem_8209 F k i) ω']; exact congrFun hb i
      · rw [congrFun (aux_eq_lem_3636 F k) ω, congrFun (aux_eq_lem_3636 F k) ω']; exact hc
    · intro h
      refine ⟨⟨funext fun i => ?_, funext fun i => ?_⟩, ?_⟩
      · have := congrFun h (.inl (.inl i))
        rw [congrFun (aux_eq_lem_13603 F k i) ω, congrFun (aux_eq_lem_13603 F k i) ω'] at this
        exact this
      · have := congrFun h (.inl (.inr i))
        rw [congrFun (aux_eq_lem_8209 F k i) ω, congrFun (aux_eq_lem_8209 F k i) ω'] at this
        exact this
      · have := congrFun h (.inr ())
        rw [congrFun (aux_eq_lem_3636 F k) ω, congrFun (aux_eq_lem_3636 F k) ω'] at this
        exact this
  · simp only [Fintype.card_prod, Fintype.card_pi, Fintype.prod_sum_type, Fintype.prod_unique, aux_sym_8659]
    rfl

end aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs1879

end
