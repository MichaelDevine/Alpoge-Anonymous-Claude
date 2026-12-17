import Proofs.Measure.MeasureMvpolyTrace
import Proofs.Measure.MeasurePrimeFilterLe
import Proofs.Measure.MeasurableMeasureFilter5
import Proofs.Measure.MeasureLinearMapPrimeEq

open scoped NNReal
noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249 aux_sym_4249.aux_sym_3844 aux_sym_4249.AuxStruct26
open aux_sym_4249.AuxNs4096.AuxNs5507

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem card_lem (j s : B → ℕ) : Fintype.card (aux_sym_8115 p j s) =
    {I : AuxNs4096.aux_sym_9450.aux_sym_87 (auxDef_1572 j) |
      ∀ β, AuxNs4096.aux_sym_9450.aux_sym_8248 p I β ≤ s β}.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)

private theorem card_lt_lem_3 (j s : B → ℕ) : 0 < Fintype.card (aux_sym_8115 p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [AuxNs4096.aux_sym_9450.aux_sym_8248]⟩⟩

private theorem aux_le_lem_9109 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι : Type}
    (G : AuxNs3239 M ι) {S : M.Sub Unit} (hS : G.AuxNs427 S) (H : Set ι) : S.linearMapDef_4 (G.aux_sym_297 H) ≤ S := by
  classical
  unfold AuxNs3239.aux_sym_297 Finsupp.sum
  refine Finset.sum_induction _ (fun f => S.linearMapDef_4 f ≤ S)
    (fun f g hf hg => (Sub.aux_le_lem_6401 f g S).trans (sup_le hf hg))
    ((Sub.aux_sym_7480 S).trans_le bot_le) fun i _ => ?_
  dsimp only
  split_ifs
  · exact hS i
  · exact (Sub.aux_sym_7480 S).trans_le bot_le

theorem aux_lem_10427 : primeDef_191 := by
  intro p _ B _ _ j c η hη
  obtain ⟨s, aux_sym_4420⟩ := aux_le_lem_9549 p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  rw [← card_lem j s, ← card_lem j fun β => s β + c * p ^ j β] at aux_sym_4420
  refine ⟨Finset.univ.sup fun β => s β + c * p ^ j β, fun M w => ?_⟩
  have bound : ∀ β, s β + c * p ^ j β ≤ Finset.univ.sup fun β => s β + c * p ^ j β := fun β =>
    Finset.le_sup (f := fun β => s β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (aux_sym_8115 p j s) := Nat.cast_pos.2 (card_lt_lem_3 j s)
  obtain ⟨C⟩ := aux_lem_28708 w s
  obtain ⟨Z⟩ : Nonempty (AuxNs6414.AuxNs1544 C.𝕄 (Fintype.card (aux_sym_8115 p j s) : ℝ)⁻¹) :=
    AuxNs6414.aux_lem_31265 C.𝕄 (Fintype.card (aux_sym_8115 p j s) : ℝ≥0)⁻¹
      (inv_ne_zero (Nat.cast_ne_zero.2 (card_lt_lem_3 j s).ne'))
  obtain ⟨a, ha⟩ := AuxNs6414.aux_exists_lem_147 C Z
  have mono : Monotone Z.lift := fun S S' h => by
    have meet := Z.aux_lem_275 S S'
    rw [inf_eq_left.2 h] at meet
    rw [meet]
    exact inf_le_right
  refine ⟨{ N := Z.N
            a := a
            lift := Z.lift
            lift_inf := Z.aux_lem_275
            lift_top := Z.aux_lem_232
            length := fun S => ⟨?_, ?_⟩
            aux_sym_6678 := fun S hS => ?_
            le_lift := fun d => ?_
            lift_le := fun H => ?_
            move := fun ε d => ?_ }⟩
  ·
    let incl : aux_sym_8115 p j s → aux_sym_8115 p j fun β => s β + c * p ^ j β :=
      fun I => ⟨I.1, fun β => (I.2 β).trans le_self_add⟩
    have inj : Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := Z.aux_le_lem_4809 (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  ·
    have nonneg : 0 ≤ aux_sym_6360 S := ENNReal.toReal_nonneg
    refine (Z.card_le_lem_236 (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 aux_sym_4420) nonneg
  ·
    intro d
    rintro _ ⟨y, hy, rfl⟩
    refine (Z.mem_lift _ _).2 fun I => ?_
    have coeff := (Z.mem_lift S y).1 hy I
    change (fun _ : Unit => Z.rep ((a.G.π d).1 (y ())) I) ∈ S.1
    rw [ha.aux_sym_5325, AuxNs6414.aux_eq_lem_14753]
    exact aux_le_lem_9109 w.G hS _ ⟨_, coeff, rfl⟩
  · exact (ha.aux_sym_6609 bound d).trans
      (mono (w.G.aux_le_lem_365 fun h hh _ β => ⟨(hh β).1.trans (Nat.le_add_right _ _), (hh β).2⟩))
  · exact (ha.aux_sym_4507 bound H).trans (a.G.aux_le_lem_365 fun d ⟨h, hH, hh⟩ _ =>
      ⟨h, hH, fun β => ⟨(hh β).1.trans (Nat.le_add_right _ _), (hh β).2⟩⟩)
  · refine (ha.move ε d).trans
      (mono ((Sub.aux_lem_23800 _).monotone_l (w.G.aux_le_lem_365 fun h hh _ β => ?_)))
    have := bound β
    have := hh β
    omega

end aux_sym_5167.AuxNs6095
