module

public import Proofs.Measure.MeasureZmodPrimeLe25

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
  have hb := hX.aux_sym_39 hY h (aux_lem_16033 hc)
  exact ⟨hc, aux_sym_5944.1.trans hb.1.symm, aux_sym_5944.2.trans hb.2.symm⟩
theorem aux_sym_3915 (d : AuxNs1852 a b) (X : AuxNs112 a) (h : aux_sym_6129 (d.aux_sym_4638 (X.f 0)) (d.aux_sym_4638 (X.h 0)) = -aux_sym_2804 (X.f 0) ^ 2) :
    d.AuxNs5301 X := by
  refine aux_eq_zero_lem_249 ?_ ?_
  · rw [AuxNs1852.aux_sym_4638, AuxNs1852.aux_sym_4638, aux_eq_lem_5348, aux_eq_lem_5348, (dist_eq_lem_16 X.aux_sym_2786).1]
  · rw [h, AuxNs1852.aux_sym_4638, aux_eq_lem_5348]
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
  exact ⟨k.pair m, Nat.right_le_pair k m, by simp only [Nat.unpair_pair]⟩

structure AuxStruct23 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (n : ℕ) : Type 1 where
  O : AuxNs12 K (AuxNs6406 p)
  G : ℕ → AuxNs112 O.a
  compat : ∀ i ≤ n, ∀ j ≤ n, AuxNs415 (G i) (G j)
section Snoc
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {G : ℕ → AuxNs112 a} {n : ℕ} {W : AuxNs112 a}
def auxDef_217 (G : ℕ → AuxNs112 a) (n : ℕ) (W : AuxNs112 a) (i : ℕ) : AuxNs112 a := if i ≤ n then G i else W
theorem aux_eq_lem_7871 {i : ℕ} (h : i ≤ n) : auxDef_217 G n W i = G i := ite_eq_left h
theorem aux_eq_lem_232 : auxDef_217 G n W (n + 1) = W := ite_eq_right n.not_succ_le_self
theorem aux_lem_7417 (h : ∀ i ≤ n, ∀ j ≤ n, AuxNs415 (G i) (G j)) (hW : ∀ i ≤ n, AuxNs415 (G i) W) (i j : ℕ) :
    AuxNs415 (auxDef_217 G n W i) (auxDef_217 G n W j) := by
  unfold auxDef_217
  split_ifs with hi hj hj
  exacts [h i hi j hj, hW i hi, (hW j hj).symm, W.aux_sym_9629]
end Snoc

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
def AuxNs2319 {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} (G : ℕ → AuxNs112 a) (n : ℕ) : AuxNs45 → Prop
  | .comb i j s t => i ≤ n → j ≤ n → AuxNs3724 ((s : ℝ≥0) • G i) ((t : ℝ≥0) • G j) (G (n + 1))
  | .adj i => i ≤ n → AuxNs6722 (G i) (G (n + 1))
private theorem aux_le_lem_8367 {n : ℕ} (S : AuxStruct23 K p n) (W : AuxNs112 S.O.a) (hW : ∀ i ≤ n, AuxNs415 (S.G i) W) (t : AuxNs45)
    (h : AuxNs2319 (auxDef_217 S.G n W) n t) :
    ∃ (T : AuxStruct23 K p (n + 1)) (d : AuxNs1852 S.O.a T.O.a), (∀ i ≤ n, d.aux_sym_9908 (S.G i) (T.G i)) ∧ AuxNs2319 T.G n t :=
  ⟨⟨S.O, auxDef_217 S.G n W, fun i _ j _ => aux_lem_7417 S.compat hW i j⟩, (AuxNs651.aux_sym_169 _).aux_sym_10573,
    fun i hi => by simp only [aux_eq_lem_7871 hi]; exact ⟨rfl, rfl⟩, h⟩
variable [IsAlgClosed K]
theorem AuxStruct23.aux_sym_302 {n : ℕ} (S : AuxStruct23 K p n) (t : AuxNs45) :
    ∃ (T : AuxStruct23 K p (n + 1)) (d : AuxNs1852 S.O.a T.O.a), (∀ i ≤ n, d.aux_sym_9908 (S.G i) (T.G i)) ∧ AuxNs2319 T.G n t := by
  have idle : ∀ i ≤ n, AuxNs415 (S.G i) (S.G 0) := fun i hi => S.compat i hi 0 n.zero_le
  cases t with
  | comb i j s t =>
    by_cases h : i ≤ n ∧ j ≤ n
    · have hs := aux_lem_16033 ((S.compat i h.1 j h.2).smul s t)
      have left : ∀ (c : ℝ≥0), ∀ k ≤ n, ∀ l ≤ n, AuxNs415 (c • S.G k) (S.G l) := fun c k hk l hl => by
        simpa only [AuxNs112.nnreal_eq_lem] using (S.compat k hk l hl).smul c 1
      refine aux_le_lem_8367 S _ (fun k hk => (hs.aux_sym_258 (left _ i h.1 k hk) (left _ j h.2 k hk)).symm) _ fun hi hj => ?_
      rwa [aux_eq_lem_7871 hi, aux_eq_lem_7871 hj, aux_eq_lem_232]
    · exact aux_le_lem_8367 S _ idle _ fun hi hj => absurd ⟨hi, hj⟩ h
  | adj i =>
    by_cases h : i ≤ n
    · obtain ⟨O', d, G', P, aux_sym_1814, hP, aux_sym_8809⟩ := aux_decl_366 S.O (fun k : Set.Iic n => S.G k)
        (fun k l => S.compat k k.2 l l.2) ⟨i, h⟩
      obtain ⟨G, hG⟩ : ∃ G : ℕ → AuxNs112 O'.a, ∀ k : Set.Iic n, G' k = G k :=
        ⟨fun k => if hk : k ≤ n then G' ⟨k, hk⟩ else P, fun k => by simp [show k.1 ≤ n from k.2]⟩
      simp only [hG] at aux_sym_1814 hP aux_sym_8809
      have hc : ∀ k ≤ n, ∀ l ≤ n, AuxNs415 (G k) (G l) := fun k hk l hl =>
        ((aux_sym_1814 ⟨k, hk⟩).aux_sym_258 (aux_sym_1814 ⟨l, hl⟩) (S.compat k hk l hl)).1
      refine ⟨⟨O', auxDef_217 G n P, fun k _ l _ => aux_lem_7417 hc (fun k hk => hP ⟨k, hk⟩) k l⟩, d, fun k hk => ?_,
        fun _ => ?_⟩
      · simp only [aux_eq_lem_7871 hk]
        exact aux_sym_1814 ⟨k, hk⟩
      · change AuxNs6722 (auxDef_217 G n P i) (auxDef_217 G n P (n + 1))
        rwa [aux_eq_lem_7871 h, aux_eq_lem_232]
    · exact aux_le_lem_8367 S _ idle _ fun hi => absurd hi h

end aux_sym_4249.aux_sym_1256.AuxNs2648
