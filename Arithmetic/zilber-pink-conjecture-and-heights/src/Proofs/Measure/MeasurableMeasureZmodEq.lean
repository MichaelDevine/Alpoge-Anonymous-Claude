import Proofs.Topology.ZmodPrimeTendsto
import Proofs.Measure.MeasureZmodPrimeDefs6
import Proofs.Measure.MeasurableMeasureSubmodule7
import Proofs.Measure.MeasureMvpolyMatrix36
import Proofs.WittVector.WittDerivationMvpolyEq9
import Proofs.WittVector.WittMvpolyFinrankLt2

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.G
open aux_sym_4249
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (AuxStruct249 zmodDef_134 nnrealDef_67 aux_sym_7006 aux_sym_10603 aux_sym_378 aux_sym_4028 AuxNs34 aux_sym_4076 aux_sym_325 aux_sym_5591 AuxStruct92 measurable_lem_27)

namespace MeasurableZmodNs

section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [aux_sym_7861 L] (C : AuxNs3234 Ω L) {F : B → Set Ω}

theorem i_inter_eq_of_measurable_finset_lem (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.fld_1812
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert, C.measurable_fld_2 _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih,
      Finset.inf_insert]

theorem i_union_eq_of_measurable_finset_lem (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.aux_eq_lem_8136
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert, C.measurable_fld_5 _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih,
      Finset.sup_insert]

variable [Fintype B]

theorem iff_of_measurable_lem_3 (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e : {ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, i_inter_eq_of_measurable_finset_lem C hF]
  simp

theorem iff_of_measurable_lem (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e : {ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, i_union_eq_of_measurable_finset_lem C hF]
  simp
end Finite

section AuxNs5246
variable {B : Type} [Fintype B] [DecidableEq B] (β : B) (ω : AuxNs34 B)

theorem aux_eq_lem_8677 : aux_sym_378 (Pi.single β 1) (Pi.single β 1) ω = aux_sym_4028 ω β := by
  simp [aux_sym_378, aux_sym_4028, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]

theorem aux_eq_lem_1498 : aux_sym_378 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [aux_sym_378, Pi.single_apply, apply_ite NNReal.toReal]

theorem sum_eq_lem_953 : aux_sym_378 0 1 ω = ∑ β, (ω β).2 := by
  simp [aux_sym_378]

theorem measurable_le_lem_5 (a : ℝ) : MeasurableSet {ω : AuxNs34 B | a ≤ aux_sym_4028 ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp measurable_lem_27)
theorem measurable_le_lem_9 : MeasurableSet {ω : AuxNs34 B | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)
end AuxNs5246

section Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem aux_nonempty_lem_17 (hι : Nonempty ι) (h_step_32633 : ∀ l, 0 < dep l) : Nonempty (aux_sym_788 dep) :=
  ⟨⟨(hι.some, 0), h_step_32633 hι.some⟩⟩

theorem aux_eq_lem_13941 (T : Finset ι) : aux_sym_5 dep T = (aux_sym_325 dep T).card := by
  unfold aux_sym_5 aux_sym_325 aux_sym_788.aux_sym_73
  congr 1
  exact Finset.filter_congr_decidable _ _ _

theorem eval_iff_lem_7 {L : Type} [Lattice L] (s : AuxStruct286) {V : Type} [Zero V] (f : AuxNs470 dep V → L)
    (hB : Nonempty (aux_sym_788 dep)) (S : L) :
    S ≤ (AuxStruct286.M dep s (V := V)).eval f ↔ ∀ β, S ≤ (AuxStruct286.aux_sym_1920 dep s β).eval f := by
  have hmem : ∀ β : aux_sym_788 dep, β ∈ (Finset.univ : Finset (aux_sym_788 dep)).toList :=
    fun β => Finset.mem_toList.2 (Finset.mem_univ β)
  unfold AuxStruct286.M
  split
  next h =>
    have := hmem hB.some
    rw [h] at this
    exact absurd this List.not_mem_nil
  next β₀ l h =>
    rw [aux_sym_7815.eval_iff_of_list_lem]
    simp only [List.forall_mem_map]
    constructor
    · rintro ⟨h0, hl⟩ β
      have hβ := hmem β
      rw [h] at hβ
      rcases List.mem_cons.1 hβ with rfl | hβ
      exacts [h0, hl β hβ]
    · intro H
      exact ⟨H β₀, fun β _ => H β⟩
end Blocks

section Atoms
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs1028.AuxNs5297 W n} {κ : ℝ}

omit [Fact p.Prime] in
theorem aux_lem_2735 (y : ι → ZMod (p ^ n)) (E : AuxStruct196 dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ n)) :
    aux_sym_53 dep y E = zmodDef_134 (fun β : aux_sym_788 dep => ((y β.1.1).val : ℤ)) E := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
  funext ⟨β, b⟩
  cases b
  · show E (β, false) + y β.1.1 • E (β, true) = E (β, false) + (((y β.1.1).val : ℤ) : ZMod (p ^ n)) • E (β, true)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rfl

theorem aux_eq_lem_16482 (s t : aux_sym_788 dep → ℝ≥0) : wt dep (n := n) s t = nnrealDef_67 n (aux_sym_10603 dep) s t := rfl

variable {E : AuxStruct196 dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ n)} (d : AuxStruct249 ζ κ (aux_sym_10603 dep) E) (σ : ℝ)

include d in
theorem of_zmod_lem_41 (x : AuxNs470 dep (ι → ZMod (p ^ n))) : aux_sym_7011 ζ E σ x =
    d.aux_sym_3431.Y (fun β => ((x.y β.1.1).val : ℤ)) x.s x.t (x.β * σ) := by
  unfold aux_sym_7011
  rw [aux_lem_2735, aux_eq_lem_16482]
  rfl

theorem le_of_nnreal_lem_136 (s t : aux_sym_788 dep → ℝ≥0) (c : ℝ) :
    aux_sym_7011 ζ E σ ⟨0, s, t, c⟩ = d.aux_sym_3431.C.cell {ω | c * σ ≤ aux_sym_378 s t ω} := by
  rw [of_zmod_lem_41 d, ← d.aux_sym_3431.aux_sym_6181]
  congr 1
  funext β
  simp

theorem aux_le_lem_7349 (β : aux_sym_788 dep) (α : ℝ) :
    aux_sym_7011 ζ E σ (AuxStruct286.aux_sym_10069 dep β α) = d.aux_sym_3431.C.cell {ω | α * σ ≤ aux_sym_4028 ω β} := by
  simp only [AuxStruct286.aux_sym_10069, le_of_nnreal_lem_136 d, aux_eq_lem_8677]

theorem aux_le_lem_5551 (β : aux_sym_788 dep) :
    aux_sym_7011 ζ E σ ⟨0, 0, Pi.single β 1, 0⟩ = d.aux_sym_3431.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [le_of_nnreal_lem_136 d, aux_eq_lem_1498, zero_mul]

variable {σ} {s : AuxStruct286} {P : aux_sym_5591} (hB : Nonempty (aux_sym_788 dep)) (hA : P.A = s.A * σ) (hN : P.N = s.N * σ)
  (hΔ : P.Δ = s.ε * P.N)
include hB hA in
theorem aux_sym_2783 : (AuxStruct286.M dep s (V := ι → ZMod (p ^ n))).eval (aux_sym_7011 ζ E σ) = d.aux_sym_3431.M P := by
  refine eq_of_forall_le_iff fun S => ?_
  have cell := iff_of_measurable_lem_3 d.aux_sym_3431.C (S := S) fun β => (measurable_le_lem_5 (B := aux_sym_788 dep) β P.A).inter (measurable_le_lem_9 β)
  simp only [d.aux_sym_3431.C.measurable_fld_2 _ _ (measurable_le_lem_5 _ _) (measurable_le_lem_9 _), le_inf_iff] at cell
  refine Iff.trans ?_ cell.symm
  rw [eval_iff_lem_7 s _ hB]
  simp only [AuxStruct286.aux_sym_1920, aux_sym_7815.eval_eq_lem_21, aux_sym_7815.eval_eq_lem_46, le_inf_iff, aux_le_lem_7349 d, aux_le_lem_5551 d, hA]

include hB hA hN hΔ
theorem aux_sym_2056 : (AuxStruct286.AuxStruct4 dep s (V := ι → ZMod (p ^ n))).eval (aux_sym_7011 ζ E σ) = d.aux_sym_3431.AuxStruct4 P := by
  have h_step_41828 : MeasurableSet {ω : AuxNs34 (aux_sym_788 dep) | ∃ β, P.A + P.Δ ≤ aux_sym_4028 ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => measurable_le_lem_5 β _
  have h_step_17084 : MeasurableSet {ω : AuxNs34 (aux_sym_788 dep) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
  have cut : aux_sym_7011 ζ E σ (AuxStruct286.aux_sym_23 dep s 1 1) = d.aux_sym_3431.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [AuxStruct286.aux_sym_23, le_of_nnreal_lem_136 d, one_mul, hN]
    congr 1
    ext ω
    simp [aux_sym_378]
  have scale : (s.A + s.ε * s.N) * σ = P.A + P.Δ := by rw [hΔ, hA, hN]; ring
  rw [AuxStruct286.AuxStruct4, aux_sym_7815.eval_eq_lem_21, aux_sym_2783 d hB hA, AuxStruct92.AuxStruct4, aux_sym_5591.aux_sym_2339,
    d.aux_sym_3431.C.measurable_fld_2 _ _ P.measurable_lem_72 (h_step_41828.union h_step_17084), d.aux_sym_3431.C.measurable_fld_5 _ _ h_step_41828 h_step_17084]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right' (iff_of_measurable_lem d.aux_sym_3431.C fun β => measurable_le_lem_5 (B := aux_sym_788 dep) β (P.A + P.Δ)).symm)
  simp only [aux_sym_7815.eval_iff_of_list_lem_2, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const, aux_sym_7815.eval_eq_lem_46,
    aux_le_lem_7349 d, cut, scale]

theorem aux_sym_7982 (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ) :
    (AuxStruct286.S dep s (.t z T θ)).eval (aux_sym_7011 ζ E σ) =
      d.aux_sym_3431.M P ⊓ d.aux_sym_3431.Y (fun β => ((z β.1.1).val : ℤ)) (aux_sym_4076 (aux_sym_325 dep T)) 0
        ((aux_sym_325 dep T).card * P.A - θ * P.N) ⊔ d.aux_sym_3431.AuxStruct4 P := by
  have weight : (fun β : aux_sym_788 dep => if aux_sym_788.aux_sym_73 β ∈ T then (1 : ℝ≥0) else 0) = aux_sym_4076 (aux_sym_325 dep T) := by
    funext β
    by_cases h : β.1.1 ∈ T <;> simp [aux_sym_4076, aux_sym_325, aux_sym_788.aux_sym_73, h]
  have scale : (aux_sym_5 dep T * s.A - θ * s.N) * σ = (aux_sym_325 dep T).card * P.A - θ * P.N := by
    rw [aux_eq_lem_13941, hA, hN]; ring
  simp only [AuxStruct286.S, aux_sym_7815.eval_eq_lem_45, aux_sym_7815.eval_eq_lem_21, aux_sym_7815.eval_eq_lem_46, aux_sym_2783 d hB hA, aux_sym_2056 d hB hA hN hΔ, of_zmod_lem_41 d,
    AuxStruct286.aux_sym_3679, weight, scale]

theorem aux_sym_2845 (ω : ι → ℝ≥0) (γ : ℝ) :
    (AuxStruct286.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (aux_sym_7011 ζ E σ) =
      d.aux_sym_3431.M P ⊓ d.aux_sym_3431.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.aux_sym_3431.AuxStruct4 P := by
  simp only [AuxStruct286.S, aux_sym_7815.eval_eq_lem_45, aux_sym_7815.eval_eq_lem_21, aux_sym_7815.eval_eq_lem_46, aux_sym_2783 d hB hA, aux_sym_2056 d hB hA hN hΔ, AuxStruct286.aux_sym_23,
    le_of_nnreal_lem_136 d, d.aux_sym_3431.aux_sym_6181, aux_sym_788.aux_sym_73, hN, mul_assoc]

end Atoms

section Mirror
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {n : ℕ}

theorem zmod_lem_70 {m : ℕ} (hm : m ≤ n) (y : ℤ) : (((y : ZMod (p ^ n)).val : ℤ)) ≡ y [ZMOD (p : ℤ) ^ m] := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold Int.ModEq
  rw [ZMod.val_intCast]
  push_cast
  exact Int.emod_emod_of_dvd y (pow_dvd_pow _ hm)

theorem aux_sym_968 (h_step_32633 : ∀ l, dep l ≤ n) (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ) :
    AuxNs4096.aux_sym_9450.submoduleComapDef dep (aux_sym_1256.aux_sym_7932 p) (AuxNs4096.aux_sym_9450.wittDef_21 p (aux_sym_1256.aux_sym_7932 p) y) w θ =
      AuxNs4096.aux_sym_9450.submoduleComapDef dep (aux_sym_1256.aux_sym_7932 p)
        (AuxNs4096.aux_sym_9450.wittDef_21 p (aux_sym_1256.aux_sym_7932 p) fun l => (((y l : ZMod (p ^ n))).val : ℤ)) w θ :=
  AuxNs4096.aux_sym_9450.eq_of_witt_lem_23 fun l _ =>
    AuxNs4096.aux_sym_9450.witt_eq_lem_2 (zmod_lem_70 (h_step_32633 l) _).symm

variable (p dep) {V : Type} (N : ℝ)
theorem zmod_eq_lem_27 (h_step_32633 : ∀ l, dep l ≤ n) (y : V → ι → ℤ) (a : AuxNs4792 ι V) :
    auxDef_2058 p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) a = auxDef_2058 p dep N y a := by
  cases a with
  | t z T θ =>
    exact congrArg (AuxNs4096.aux_sym_9450.aux_decl_558 p dep _ N)
      (AuxNs4096.aux_sym_9450.eq_of_witt_lem_23 fun l _ =>
        AuxNs4096.aux_sym_9450.witt_eq_lem_2 (zmod_lem_70 (h_step_32633 l) _))
  | c ω γ => rfl

theorem zmod_eq_lem_233 (h_step_32633 : ∀ l, dep l ≤ n) (y : V → ι → ℤ) (x x' : aux_sym_7815 (AuxNs4792 ι V)) :
    aux_sym_8177 p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) x x' = aux_sym_8177 p dep N y x x' := by
  have e : auxDef_2058 p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) = auxDef_2058 p dep N y :=
    funext (zmod_eq_lem_27 p dep N h_step_32633 y)
  rw [aux_sym_8177, aux_sym_8177, e]
end Mirror

end MeasurableZmodNs

theorem aux_lem_25749 : ZmodPrimeNnrealStruct :=
  ⟨fun d => MeasurableZmodNs.aux_sym_2783 d, fun d => MeasurableZmodNs.aux_sym_2056 d, fun d => MeasurableZmodNs.aux_sym_7982 d,
    fun d => MeasurableZmodNs.aux_sym_2845 d, MeasurableZmodNs.aux_sym_968⟩
end aux_sym_5167.G
