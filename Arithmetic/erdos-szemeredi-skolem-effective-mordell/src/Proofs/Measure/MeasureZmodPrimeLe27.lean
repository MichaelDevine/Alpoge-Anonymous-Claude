module

public import Proofs.Measure.MeasureZmodPrime15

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
  obtain ⟨Ω, l, comm, hip⟩ := aux_lem_292 (fun n => (S n).O) d
  have norm : ∀ i, ∀ n ≥ i, aux_sym_2804 (((S n).G i).f 0) = aux_sym_2804 (((S i).G i).f 0) := fun i n hn => by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [(aux_sym_1814 n i hn).1, AuxNs1852.aux_sym_4638, aux_eq_lem_5348, ih]
  have aux_sym_10934 : ∀ i, (l i).AuxNs5301 ((S i).G i) := fun i =>
    aux_sym_3915 _ _ <| hip i (fun n => ((S n).G i).f 0) (fun n => ((S n).G i).h 0) _ fun n hn =>
      ⟨(aux_sym_1814 n i hn).1, (aux_sym_1814 n i hn).2, by rw [← norm i n hn]; exact (dist_eq_lem_16 ((S n).G i).aux_sym_2786).2.1⟩
  refine ⟨Ω, l, fun i => ((S i).G i).map (l i) (aux_sym_10934 i), fun n i hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact aux_lem_25474 _ _
  | succ n hn ih => exact ⟨by rw [ih.1, (aux_sym_1814 n i hn).1, comm], by rw [ih.2, (aux_sym_1814 n i hn).2, comm]⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem AuxNs2319.aux_sym_7052 {n : ℕ} {S : AuxStruct23 K p (n + 1)} {t : AuxNs45} (h : AuxNs2319 S.G n t) {Ω : AuxNs12 K (AuxNs6406 p)}
    {l : AuxNs1852 S.O.a Ω.a} {Y : ℕ → AuxNs112 Ω.a} (hl : ∀ i ≤ n + 1, l.aux_sym_9908 (S.G i) (Y i)) : AuxNs2319 Y n t := by
  cases t with
  | comb i j s t =>
    exact fun hi hj => aux_sym_1365 (h hi hj) ((hl i (Nat.le_succ_of_le hi)).smul _)
      ((hl j (Nat.le_succ_of_le hj)).smul _) (hl _ le_rfl)
  | adj i => exact fun hi => (h hi).aux_sym_7052 S.O.one (hl i (Nat.le_succ_of_le hi)) (hl _ le_rfl)
theorem aux_exists_lem_346 (O : AuxNs12 K (AuxNs6406 p)) (X : AuxNs112 O.a) (τ : ℕ → AuxNs45) :
    ∃ (Ω : AuxNs12 K (AuxNs6406 p)) (d : AuxNs1852 O.a Ω.a) (Y : ℕ → AuxNs112 Ω.a), d.aux_sym_9908 X (Y 0) ∧
      (∀ i j, AuxNs415 (Y i) (Y j)) ∧ ∀ n, AuxNs2319 Y n (τ n) := by
  choose next d aux_sym_1814 done using fun n (S : AuxStruct23 K p n) => S.aux_sym_302 (τ n)
  let S : ∀ n, AuxStruct23 K p n := fun n => n.rec ⟨O, fun _ => X, fun _ _ _ _ => X.aux_sym_9629⟩ next
  obtain ⟨Ω, l, Y, hl⟩ := aux_lem_376 S (fun n => d n (S n)) fun n => aux_sym_1814 n (S n)
  refine ⟨Ω, l 0, Y, hl 0 0 le_rfl, fun i j => ?_, fun n => (done n (S n)).aux_sym_7052 (hl (n + 1))⟩
  exact ((hl _ i (le_max_left i j)).aux_sym_258 (hl _ j (le_max_right i j))
    ((S _).compat i (le_max_left i j) j (le_max_right i j))).1

end aux_sym_4249.aux_sym_1256.AuxNs2648
