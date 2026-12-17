import Proofs.General.AuxLemmas1114
import Proofs.General.AuxLemmas1186
import Proofs.Computability.ComputableFinsetSum6

namespace aux_sym_5167.aux_sym_10678.AuxNs239
open aux_sym_5167.E.AuxNs306 aux_sym_5167.V.aux_sym_280 Loc Loc.AuxNs6441 Loc.AuxNs302 Loc.PolyMatrixNs33 AuxNs2322 AuxNs2143 AuxNs2143.AuxNs4538 AuxNs5246 AuxNs1796

section
variable {α : Type} [Primcodable α] {f g h : α → ℕ}

theorem log_computable_lem (hf : Computable f) : Computable fun a => Nat.log 2 (f a) := by
  have pow : Primrec₂ fun (_ k : ℕ) => 2 ^ k :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp₂ (Primrec₂.const 2) Primrec₂.right
  refine ((Primrec.nat_findGreatest (p := fun n k => 2 ^ k ≤ n) Primrec.id
    (Primrec.nat_le.comp₂ pow Primrec₂.left)).to_comp.of_eq fun n => ?_).comp hf
  exact Nat.findGreatest_eq_iff.2 ⟨Nat.log_le_self 2 n, fun h => Nat.pow_log_le_self 2 fun e => h (by simp [e]),
    fun j hj _ => (Nat.lt_pow_of_log_lt one_lt_two hj).not_ge⟩

theorem computable_lem_372 (hf : Computable f) (hg : Computable g) (hh : Computable h) :
    Computable fun a => aux_decl_717 (f a) (g a) (h a) := by
  have key : ∀ G c k : ℕ, Nat.rec (motive := fun _ => ℕ) c (fun _ IH => 2 * c + (G + 1) * IH) k = aux_decl_717 G c k := by
    intro G c k
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun x => 2 * c + (G + 1) * x) ih
  have step : Computable fun q : α × ℕ × ℕ => 2 * g q.1 + (f q.1 + 1) * q.2.2 :=
    aux_sym_10502 (aux_sym_828 (aux_sym_435 2) (hg.comp Computable.fst))
      (aux_sym_828 (aux_sym_10502 (hf.comp Computable.fst) (aux_sym_435 1)) (Computable.snd.comp Computable.snd))
  exact (Computable.nat_rec (h := fun a p => 2 * g a + (f a + 1) * p.2) hh hg step.to₂).of_eq fun _ => key _ _ _

end

theorem computable_lem_241 : Computable (auxDef_6524 auxDef_827) ∧ Computable₂ (auxDef_13984 auxDef_827) ∧ Computable auxDef_2424 ∧
    Computable auxDef_12670 ∧ Computable (auxDef_3999 auxDef_8586) := by
  have step : ∀ {F F' : ℕ → ℕ} {P : Prop}, (∀ g, F g = F' g) → Computable F' → (Computable F → P) → P :=
    fun e h k => k (h.of_eq fun g => (e g).symm)
  refine step (auxDef_8503.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_10914.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_13983.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_13955.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_11931.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_4423.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_4845.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_11527.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_8945.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_9285.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_1519.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_8157.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_12701.eq_1 auxDef_8157) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_8702.eq_1 auxDef_8157) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_5276.eq_1 auxDef_2093) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_5753.eq_1 auxDef_2093 auxDef_9285) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_10204.eq_1 auxDef_2093 (auxDef_12701 auxDef_8157) (auxDef_8702 auxDef_8157) auxDef_9285) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_11720.eq_1 auxDef_2093 (auxDef_12701 auxDef_8157) (auxDef_8702 auxDef_8157) auxDef_9285) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_12691.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_8042.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_6524.eq_1 auxDef_827) ?_ fun _ => ?_
  rotate_left
  refine step (aux_decl_993.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (aux_sym_8732.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_2424.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_10994.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_2498.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_4138.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_2525.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_12641.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_1566.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_3932.eq_1 auxDef_8586) ?_ fun _ => ?_
  rotate_left
  refine step (aux_sym_2476.eq_1 auxDef_8586) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_3643.eq_1 auxDef_8586) ?_ fun _ => ?_
  rotate_left
  refine step (auxDef_3999.eq_1 auxDef_8586) ?_ fun _ => ?_
  rotate_left
  refine ⟨?_, Computable₂.mk ?_, ?_, ?_, ?_⟩
  all_goals
    try delta auxDef_13984 auxDef_6521 auxDef_79 auxDef_884 auxDef_3846 auxDef_26 auxDef_8081 auxDef_11105 auxDef_6629 auxDef_10033 auxDef_7361
    try delta auxDef_12670 auxDef_4200 auxDef_4294 auxDef_13072 aux_sym_5555 auxDef_7235 WittMvpolyNs3.bound logDef_106 auxDef_8890
    repeat' first
      | with_reducible assumption
      | with_reducible exact aux_lem_27408
      | with_reducible exact Computable.fst
      | with_reducible exact Computable.snd
      | with_reducible exact aux_sym_435 _
      | with_reducible apply aux_sym_10502
      | with_reducible apply aux_sym_828
      | with_reducible apply aux_lem_67
      | with_reducible apply computable_lem_847
      | with_reducible apply log_computable_lem
      | with_reducible apply computable_lem_372
      | with_reducible apply computable_lem_33 computable_lem_797
      | with_reducible refine Computable.comp (by with_reducible assumption) ?_
      | delta auxDef_8586 auxDef_3184 auxDef_2093 auxDef_827

theorem aux_lem_235 {size : ℕ → ℕ} {aux_sym_7575 : ℕ → ℕ → ℕ} (hs : Computable size) (ht : Computable₂ aux_sym_7575) :
    Computable₂ (auxDef_7485 size aux_sym_7575) :=
  Computable₂.mk (aux_sym_828 (aux_sym_10502 (ht.comp (hs.comp Computable.fst) Computable.snd) (aux_sym_435 1)) (hs.comp Computable.fst))

theorem aux_lem_23827 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable (f ∘ g) := hf.comp hg

theorem aux_lem_55 {B : ℕ → ℕ} {size : ℕ → ℕ → ℕ} (hB : Computable B) (hs : Computable₂ size) :
    Computable₂ fun g m => (B (size g m) + 1) * size g m := Computable₂.mk (aux_sym_828 (aux_sym_10502 (hB.comp hs) (aux_sym_435 1)) hs)

end aux_sym_5167.aux_sym_10678.AuxNs239

namespace aux_sym_5167.aux_sym_10678
open AuxNs239

def auxDef_3693 : ℕ → ℕ → ℕ := auxDef_6993 E.aux_sym_9577 auxDef_8586 auxDef_12670

theorem aux_lem_19133 (d n : ℕ) : aux_sym_4157.SharpInequalityAtInternal d (1 / (n + 1)) (auxDef_3693 d n) := aux_lem_14995 aux_lem_22999 d n

theorem computable_lem_826 : Computable₂ auxDef_3693 := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := computable_lem_241
  delta auxDef_3693 auxDef_6993 auxDef_10318 auxDef_13872
  exact computable_lem_562 (aux_lem_23827 (aux_lem_23827 (aux_lem_23827 h₀ h₂) h₃) h₄)
    (aux_lem_235 h₄ (aux_lem_235 h₃ (aux_lem_235 h₂ (aux_lem_55
      (E.AuxNs377.aux_lem_16319.2 E.aux_sym_5792.aux_decl_896 E.aux_decl_982 E.aux_sym_5792.aux_lem_32065 E.AuxNs377.aux_lem_16319.1) h₁))))

theorem aux_lem_6244 : aux_sym_4157.computableDef_48 := ⟨auxDef_3693, computable_lem_826, aux_lem_19133⟩

end aux_sym_5167.aux_sym_10678
