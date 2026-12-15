module

public import Proofs.CoreArithmetic.CoreArithmeticNs762CoreArithmetic1360Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762.CoreArithmeticNs3798
variable {H : CoreArithmeticNs2198} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
@[reducible] def matrixDef_316 (K : Type) [Fintype K] (P : CoreArithmeticNs3798 H K') : CoreArithmeticNs3798 H K where
  O := P.O
  Z := (P.Z × K') × K
  T a b k x := if b.2 = k then P.T a b.1.1 b.1.2 x else 0
  w := P.w

@[reducible] def core_arithmetic_prop_lem_12 (Y : CoreArithmeticNs3798 H K) {ι : Type} [Fintype ι] (J : ι → Y.O) : CoreArithmeticNs3798 H K where
  O := ι
  Z := Y.Z
  T i := Y.T (J i)
  w i := Y.w (J i)

theorem abs_lt_lem_62 (P P' : CoreArithmeticNs3798 H K') : ((P ⊞ P').matrixDef_316 K).TensorRestricts (P.matrixDef_316 K ⊞ P'.matrixDef_316 K) := by
  refine .core_arithmetic_prop_lem_984 id (fun ((b, k), k') => b.map (fun z => ((z, k), k')) fun z => ((z, k), k'))
    (fun a b => ?_) fun _ => le_rfl
  rcases a with a | a <;> rcases b with ⟨⟨b | b, _⟩, _⟩ <;> funext k x <;> simp [CoreArithmeticNs3798.add]

variable (Y : CoreArithmeticNs3798 H K) {ι : Type} [Fintype ι] (J : ι → Y.O)

@[reducible] def det_eq_lem_342 : CoreArithmeticNs3798 H K where
  O := Y.O ⊕ ι
  Z := Y.Z ⊕ (Y.Z × K) × K
  T | .inl a, .inl b => Y.T a b
    | .inl a, .inr b => (Y.matrixDef_316 K).T a b
    | .inr _, .inl _ => 0
    | .inr i, .inr b => ((Y.core_arithmetic_prop_lem_12 J).matrixDef_316 K).T i b
  w := Sum.elim Y.w (Y.core_arithmetic_prop_lem_12 J).w

theorem core_arithmetic_eq_lem_24270 : (det_eq_lem_342 Y J).TensorRestricts (Y.matrixDef_316 K ⊞ Y.core_arithmetic_prop_lem_12 J) := by
  classical
  refine ⟨Sum.elim (fun a a' => if a' = .inl a then 1 else 0)
      fun i a' => (if a' = .inl (J i) then 1 else 0) - if a' = .inr i then 1 else 0,
    Sum.elim (fun b => Sum.elim (fun c => if c.1.1 = b ∧ c.1.2 = c.2 then 1 else 0)
      fun b' => if b' = b then 1 else 0) fun c => Sum.elim (fun c' => if c' = c then 1 else 0) 0,
    fun a b k x => ?_, fun a a' h => ?_⟩
  · simp only [Fintype.sum_sum_type, mul_assoc, ← mul_sum]
    rcases a with a | i <;> rcases b with b | c <;> simp [det_eq_lem_342, CoreArithmeticNs3798.add] <;>
      first
      | rw [sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]; simp
      | rw [sum_eq_single ((b, k), k) (fun ⟨⟨_, _⟩, _⟩ _ _ => by grind) (by simp)]; simp
  · rcases a with a | i <;> rcases a' with a' | a' <;> simp_all [det_eq_lem_342, CoreArithmeticNs3798.add]

variable {F : Flat} {h s G : ℝ}

theorem core_arithmetic_eq_lem_18682 (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.core_arithmetic_prop_lem_12 J).matrixDef_316 K) (det_eq_lem_342 Y J) := fun Z => by
  rw [one_mul]
  refine (core_arithmetic_le_lem_2246 F (det_eq_lem_342 Y J ⊞ Z) (Sum.elim (Sum.elim 1 0) 1) (Sum.elim (Sum.elim 0 1) 0) 1
      (fun a b k x hx => ?_) hG).trans'
    (TensorRestricts.combinatorics_graph_le_lem_722 F (.core_arithmetic_prop_lem_984 id id (fun a b => ?_) fun _ => le_rfl) hG) <;>
    rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> (try funext k x) <;>
    simp_all [det_eq_lem_342, CoreArithmeticNs3798.add]

theorem convexMeasureDef_12 (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.core_arithmetic_prop_lem_12 J).matrixDef_316 K) (Y.matrixDef_316 K ⊞ Y.core_arithmetic_prop_lem_12 J) :=
  (core_arithmetic_eq_lem_18682 Y J hG).core_arithmetic_lt_lem_524 (core_arithmetic_eq_lem_24270 Y J) zero_le_one hG

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762.CoreArithmeticNs3798
