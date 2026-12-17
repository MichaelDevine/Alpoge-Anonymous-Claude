module

public import Proofs.Measure.MeasureZmodPrime77

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2648
open aux_sym_10020 AuxNs355 AuxNs112

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
theorem aux_lem_376 (S : ∀ n, AuxStruct23 K p n) (d : ∀ n, AuxNs1852 (S n).O.a (S (n + 1)).O.a)
    (aux_sym_1814 : ∀ n, ∀ i ≤ n, (d n).aux_sym_9908 ((S n).G i) ((S (n + 1)).G i)) :
    ∃ (Ω : AuxNs12 K (AuxNs6406 p)) (l : ∀ n, AuxNs1852 (S n).O.a Ω.a) (Y : ℕ → AuxNs112 Ω.a),
      ∀ n, ∀ i ≤ n, (l n).aux_sym_9908 ((S n).G i) (Y i) := by
  obtain ⟨Ω, l, hl, hip⟩ := aux_lem_292 (fun n ↦ (S n).O) d
  have up : ∀ i n, i ≤ n → aux_sym_2804 (((S n).G i).f 0) = aux_sym_2804 (((S i).G i).f 0) ∧
      (l n).aux_sym_4638 (((S n).G i).f 0) = (l i).aux_sym_4638 (((S i).G i).f 0) ∧
      (l n).aux_sym_4638 (((S n).G i).h 0) = (l i).aux_sym_4638 (((S i).G i).h 0) := fun i n h ↦ by
    induction n, h using Nat.le_induction with
    | base => exact ⟨rfl, rfl, rfl⟩
    | succ n h ih => rw [(aux_sym_1814 n i h).1, (aux_sym_1814 n i h).2, hl, hl, AuxNs1852.aux_sym_4638, aux_eq_lem_5348]; exact ih
  have keep : ∀ i, (l i).AuxNs5301 ((S i).G i) := fun i ↦ aux_sym_3915 _ _ <|
    hip i (fun m ↦ ((S m).G i).f 0) (fun m ↦ ((S m).G i).h 0) _ fun m hm ↦ ⟨(aux_sym_1814 m i hm).1,
      (aux_sym_1814 m i hm).2, (dist_eq_lem_16 ((S m).G i).aux_sym_2786).2.1.trans (by rw [(up i m hm).1])⟩
  exact ⟨Ω, l, fun i ↦ ((S i).G i).map (l i) (keep i),
    fun n i h ↦ ⟨(up i n h).2.1.symm, (up i n h).2.2.symm⟩⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem AuxNs2319.aux_sym_7052 {n : ℕ} {S : AuxStruct23 K p (n + 1)} {t : AuxNs45} (h : AuxNs2319 S.G n t)
    {Ω : AuxNs12 K (AuxNs6406 p)} {l : AuxNs1852 S.O.a Ω.a} {Y : ℕ → AuxNs112 Ω.a}
    (hl : ∀ i ≤ n + 1, l.aux_sym_9908 (S.G i) (Y i)) : AuxNs2319 Y n t := by
  cases t
  exacts [fun a b ↦ aux_sym_1365 (h a b) ((hl _ a.step).smul _) ((hl _ b.step).smul _)
    (hl _ le_rfl), fun a ↦ (h a).aux_sym_7052 S.O.one (hl _ a.step) (hl _ le_rfl)]

theorem aux_exists_lem_346 (O : AuxNs12 K (AuxNs6406 p)) (X : AuxNs112 O.a) (τ : ℕ → AuxNs45) :
    ∃ (Ω : AuxNs12 K (AuxNs6406 p)) (d : AuxNs1852 O.a Ω.a) (Y : ℕ → AuxNs112 Ω.a), d.aux_sym_9908 X (Y 0) ∧
      (∀ i j, AuxNs415 (Y i) (Y j)) ∧ ∀ n, AuxNs2319 Y n (τ n) := by
  choose T e aux_sym_1814 done using fun n (S : AuxStruct23 K p n) ↦ S.aux_sym_302
  let S : ∀ n, AuxStruct23 K p n := fun n ↦
    Nat.rec ⟨O, fun _ ↦ X, fun _ _ _ _ ↦ X.aux_sym_9629⟩ (fun n S ↦ T n S (τ n)) n
  obtain ⟨Ω, l, Y, h⟩ := aux_lem_376 S (fun n ↦ e n (S n) (τ n)) fun n ↦ aux_sym_1814 n (S n) (τ n)
  refine ⟨Ω, l 0, Y, h 0 0 le_rfl, fun i j ↦ ?_, fun n ↦ (done n _ _).aux_sym_7052 (h (n + 1))⟩
  have a : i ≤ i + j := le_self_add
  exact ((h _ i a).aux_sym_258 (h _ j le_add_self) ((S _).compat i a j le_add_self)).1

end aux_sym_4249.aux_sym_1256.AuxNs2648
