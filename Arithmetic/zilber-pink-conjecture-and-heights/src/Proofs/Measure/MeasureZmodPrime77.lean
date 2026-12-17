module

public import Proofs.Measure.MeasureZmodPrimeLe73

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2648
open aux_sym_10020 AuxNs355 AuxNs112

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
section Images
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}
theorem aux_sym_1365 {d : AuxNs1852 a b} {X Y Z : AuxNs112 a} {X' Y' Z' : AuxNs112 b} (h : AuxNs3724 X Y Z)
    (hX : d.aux_sym_9908 X X') (hY : d.aux_sym_9908 Y Y') (aux_sym_5944 : d.aux_sym_9908 Z Z') : AuxNs3724 X' Y' Z' := by
  have hc := (hX.aux_sym_258 hY h.1).1
  have hs := hX.aux_sym_39 hY h (aux_lem_16033 hc)
  exact ⟨hc, aux_sym_5944.1.trans hs.1.symm, aux_sym_5944.2.trans hs.2.symm⟩
theorem aux_sym_3915 (d : AuxNs1852 a b) (X : AuxNs112 a)
    (h : aux_sym_6129 (d.aux_sym_4638 (X.f 0)) (d.aux_sym_4638 (X.h 0)) = -aux_sym_2804 (X.f 0) ^ 2) : d.AuxNs5301 X :=
  aux_eq_zero_lem_249 (by rw [AuxNs1852.aux_sym_4638, AuxNs1852.aux_sym_4638, aux_eq_lem_5348, aux_eq_lem_5348, (dist_eq_lem_16 X.aux_sym_2786).1])
    (by rw [h, AuxNs1852.aux_sym_4638, aux_eq_lem_5348])
end Images

inductive AuxNs45 : Type
  | comb (i j : ℕ) (s t : ℚ≥0)
  | adj (i : ℕ)
  deriving Countable
instance : Nonempty AuxNs45 := ⟨.adj 0⟩
theorem aux_eq_lem_10138 : ∃ τ : ℕ → AuxNs45, ∀ t m, ∃ n ≥ m, τ n = t := by
  obtain ⟨f, hf⟩ := exists_surjective_nat AuxNs45
  refine ⟨fun n => f n.unpair.1, fun t m => ?_⟩
  obtain ⟨k, rfl⟩ := hf t
  exact ⟨Nat.pair k m, Nat.right_le_pair k m, by simp⟩

structure AuxStruct23 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (n : ℕ) : Type 1 where
  O : AuxNs12 K (AuxNs6406 p)
  G : ℕ → AuxNs112 O.a
  compat : ∀ i ≤ n, ∀ j ≤ n, AuxNs415 (G i) (G j)
section Snoc
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {G : ℕ → AuxNs112 a} {n : ℕ} {W : AuxNs112 a}
def auxDef_217 (G : ℕ → AuxNs112 a) (n : ℕ) (W : AuxNs112 a) (i : ℕ) : AuxNs112 a := if i ≤ n then G i else W
theorem aux_eq_lem_7871 {i : ℕ} (h : i ≤ n) : auxDef_217 G n W i = G i := ite_eq_left h
theorem aux_eq_lem_232 : auxDef_217 G n W (n + 1) = W := ite_eq_right (Nat.not_succ_le_self n)
theorem aux_lem_7417 (h : ∀ i ≤ n, ∀ j ≤ n, AuxNs415 (G i) (G j)) (hW : ∀ i ≤ n, AuxNs415 (G i) W)
    (i j : ℕ) : AuxNs415 (auxDef_217 G n W i) (auxDef_217 G n W j) := by
  unfold auxDef_217; split_ifs with hi hj hj
  exacts [h i hi j hj, hW i hi, (hW j hj).symm, W.aux_sym_9629]
private theorem of_nnreal_lem_126 {X Y : AuxNs112 a} (h : AuxNs415 X Y) (s : ℝ≥0) : AuxNs415 (s • X) Y :=
  ⟨Y.aux_sym_2786.aux_sym_5039 h.1 s, Y.aux_sym_2786.aux_sym_5039 h.2.1 s, Y.aux_sym_2786.aux_sym_5039 h.2.2.1 s,
    Y.aux_sym_2786.aux_sym_5039 h.2.2.2 s⟩
end Snoc

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
def AuxNs2319 {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} (G : ℕ → AuxNs112 a) (n : ℕ) : AuxNs45 → Prop
  | .comb i j s t => i ≤ n → j ≤ n → AuxNs3724 ((s : ℝ≥0) • G i) ((t : ℝ≥0) • G j) (G (n + 1))
  | .adj i => i ≤ n → AuxNs6722 (G i) (G (n + 1))
private theorem aux_le_lem_8367 {n : ℕ} (S : AuxStruct23 K p n) (W : AuxNs112 S.O.a) (hW : ∀ i ≤ n, AuxNs415 (S.G i) W)
    (t : AuxNs45) (h : AuxNs2319 (auxDef_217 S.G n W) n t) : ∃ (T : AuxStruct23 K p (n + 1)) (d : AuxNs1852 S.O.a T.O.a),
      (∀ i ≤ n, d.aux_sym_9908 (S.G i) (T.G i)) ∧ AuxNs2319 T.G n t :=
  ⟨⟨S.O, auxDef_217 S.G n W, fun i _ j _ => aux_lem_7417 S.compat hW i j⟩, (AuxNs651.aux_sym_169 _).aux_sym_10573,
    fun i hi => by dsimp only; rw [aux_eq_lem_7871 hi]; exact ⟨rfl, rfl⟩, h⟩
variable [IsAlgClosed K]
theorem AuxStruct23.aux_sym_302 {n : ℕ} (S : AuxStruct23 K p n) (t : AuxNs45) : ∃ (T : AuxStruct23 K p (n + 1)) (d : AuxNs1852 S.O.a T.O.a),
    (∀ i ≤ n, d.aux_sym_9908 (S.G i) (T.G i)) ∧ AuxNs2319 T.G n t := by
  cases t with
  | comb i j s t =>
    by_cases hij : i ≤ n ∧ j ≤ n
    · have hc := (S.compat i hij.1 j hij.2).smul (s : ℝ≥0) (t : ℝ≥0)
      refine aux_le_lem_8367 S (AuxNs112.box _ _ hc) (fun k hk => ?_) _ fun _ _ => ?_
      · exact ((aux_lem_16033 hc).aux_sym_258 (of_nnreal_lem_126 (S.compat i hij.1 k hk) _)
          (of_nnreal_lem_126 (S.compat j hij.2 k hk) _)).symm
      · rw [aux_eq_lem_232, aux_eq_lem_7871 hij.1, aux_eq_lem_7871 hij.2]; exact aux_lem_16033 hc
    · exact aux_le_lem_8367 S (S.G 0) (fun k hk => S.compat k hk 0 n.zero_le) _
        fun hi hj => (hij ⟨hi, hj⟩).elim
  | adj i =>
    by_cases hi : i ≤ n
    · obtain ⟨O', d, G', P, hd, hP, h_step_14342⟩ := aux_decl_366 S.O (fun k : Fin (n + 1) => S.G k) (fun k l =>
        S.compat k (Nat.le_of_lt_succ k.2) l (Nat.le_of_lt_succ l.2)) ⟨i, Nat.lt_succ_of_le hi⟩
      refine ⟨⟨O', fun k => if hk : k < n + 1 then G' ⟨k, hk⟩ else P, fun k _ l _ => ?_⟩, d,
        fun k hk => ?_, fun _ => ?_⟩
      · split_ifs with hk hl hl
        exacts [((hd ⟨k, hk⟩).aux_sym_258 (hd ⟨l, hl⟩)
          (S.compat k (Nat.le_of_lt_succ hk) l (Nat.le_of_lt_succ hl))).1, hP ⟨k, hk⟩,
          (hP ⟨l, hl⟩).symm, P.aux_sym_9629]
      · dsimp only; rw [dite_eq_left (Nat.lt_succ_of_le hk)]
        exact hd ⟨k, Nat.lt_succ_of_le hk⟩
      · dsimp only; rw [dite_eq_left (Nat.lt_succ_of_le hi), dite_eq_right (lt_irrefl _)]
        exact h_step_14342
    · exact aux_le_lem_8367 S (S.G 0) (fun k hk => S.compat k hk 0 n.zero_le) _ fun h => (hi h).elim

end aux_sym_4249.aux_sym_1256.AuxNs2648
