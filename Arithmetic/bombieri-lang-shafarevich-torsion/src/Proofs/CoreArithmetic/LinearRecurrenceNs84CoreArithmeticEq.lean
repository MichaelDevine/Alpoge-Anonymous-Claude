import Proofs.LinearRecurrence.LinearRecurrenceNs84ConvexMeasureNs1330
import Proofs.LinearRecurrence.LinearRecurrenceNs142Prime58

namespace LinearRecurrenceNs142.LinearRecurrenceNs84

theorem core_arithmetic_eq_lem_3184 {b t b' t' : ℕ} {e e' : ConvexMeasureNs1330} (h : linearRecurrenceDef b t e = linearRecurrenceDef b' t' e') :
    b = b' ∧ t = t' ∧ e = e' := by
  simp only [linearRecurrenceDef, Nat.add_right_cancel_iff, Nat.pair_eq_pair, Encodable.encode_inj] at h
  exact ⟨h.1.1, h.1.2, Prod.ext h.2.1 h.2.2⟩

theorem core_arithmetic_exists_lem_1250 (b t : ℕ) (e : ConvexMeasureNs1330) (i : ℕ) : e.1.getD i e.2 < linearRecurrenceDef b t e := by
  refine Nat.lt_succ_of_le (le_trans ?_ (Nat.right_le_pair _ _))
  by_cases h : i < e.1.length
  · refine le_trans ?_ ((TensorLiouvilleNs198.prime_abs_iff_lem e.1 i).trans (Nat.left_le_pair _ _))
    rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]
    exact Nat.right_le_pair _ _

variable {Ω : Type} [Field Ω] (P O : Set Ω)

theorem core_arithmetic_exists_lem_704 : ∃ ι : ℕ → Ω, (∀ (s : LinearRecurrenceNs8) e, ι (linearRecurrenceDef 0 s.tensorLiouvilleDef_16 e) = s.eval (linearRecurrenceDef_4 ι e)) ∧
    ∀ (φ : LinearRecurrenceNs106) e, (∃ x, φ.MatrixLinearNs622 P O fun i => Nat.casesOn i x (linearRecurrenceDef_4 ι e)) →
      φ.MatrixLinearNs622 P O fun i => Nat.casesOn i (ι (linearRecurrenceDef 1 φ.tensorLiouvilleDef_16 e)) (linearRecurrenceDef_4 ι e) := by
  classical
  have : Inhabited Ω := ⟨0⟩
  obtain ⟨ι, h⟩ := linear_recurrence_eq_lem_240 (X := Ω) (fun n f =>
    if h : ∃ y : LinearRecurrenceNs8 × ConvexMeasureNs1330, n = linearRecurrenceDef 0 y.1.tensorLiouvilleDef_16 y.2 then h.choose.1.eval (linearRecurrenceDef_4 f h.choose.2) else
    if h : ∃ y : LinearRecurrenceNs106 × ConvexMeasureNs1330, n = linearRecurrenceDef 1 y.1.tensorLiouvilleDef_16 y.2 then Classical.epsilon fun x =>
      h.choose.1.MatrixLinearNs622 P O fun i => Nat.casesOn i x (linearRecurrenceDef_4 f h.choose.2) else 0) (by
      intro n f g H
      have key : ∀ b t e, n = linearRecurrenceDef b t e → linearRecurrenceDef_4 f e = linearRecurrenceDef_4 g e := fun b t e hn =>
        funext fun i => H _ (hn ▸ core_arithmetic_exists_lem_1250 b t e i)
      split_ifs with h1 h2
      · rw [key _ _ _ h1.choose_spec]
      · rw [key _ _ _ h2.choose_spec]
      · rfl)
  refine ⟨ι, fun s e => ?_, fun φ e H => ?_⟩
  · have h1 : ∃ y : LinearRecurrenceNs8 × ConvexMeasureNs1330, linearRecurrenceDef 0 s.tensorLiouvilleDef_16 e = linearRecurrenceDef 0 y.1.tensorLiouvilleDef_16 y.2 := ⟨(s, e), rfl⟩
    obtain ⟨-, a, b⟩ := core_arithmetic_eq_lem_3184 h1.choose_spec
    rw [h, dif_pos h1, ← b, ← LinearRecurrenceNs8.abs_lt_lem_328 a]
  · have h1 : ∃ y : LinearRecurrenceNs106 × ConvexMeasureNs1330, linearRecurrenceDef 1 φ.tensorLiouvilleDef_16 e = linearRecurrenceDef 1 y.1.tensorLiouvilleDef_16 y.2 := ⟨(φ, e), rfl⟩
    obtain ⟨-, a, b⟩ := core_arithmetic_eq_lem_3184 h1.choose_spec
    rw [h (linearRecurrenceDef 1 φ.tensorLiouvilleDef_16 e), dif_neg fun ⟨_, h2⟩ => one_ne_zero (core_arithmetic_eq_lem_3184 h2).1, dif_pos h1, ← b,
      ← LinearRecurrenceNs106.abs_lt_lem_328 a]
    exact Classical.epsilon_spec H

set_option linter.unusedSimpArgs false in
theorem sound {matrixDef_332 : ℕ → LinearRecurrenceNs106} {φ : LinearRecurrenceNs106} (h1 : ∀ n v, (matrixDef_332 n).MatrixLinearNs622 P O v)
    (h2 : ¬ φ.MatrixLinearNs622 P O fun _ => 0) :
    ∃ τ, ∀ k, ConvexMeasureGenNs (fun n => (matrixDef_332 n).tensorLiouvilleDef_16) φ.tensorLiouvilleDef_16 k → IsSaturated τ k := by
  obtain ⟨ι, a, b⟩ := core_arithmetic_exists_lem_704 P O
  let τ : U → Prop := fun u => ∃ ψ : LinearRecurrenceNs106, ψ.tensorLiouvilleDef_16 = u.1 ∧ ψ.MatrixLinearNs622 P O (linearRecurrenceDef_4 ι u.2)
  have t : ∀ (ψ : LinearRecurrenceNs106) e, τ (ψ.tensorLiouvilleDef_16, e) ↔ ψ.MatrixLinearNs622 P O (linearRecurrenceDef_4 ι e) := fun ψ e =>
    ⟨fun ⟨_, h, h'⟩ => LinearRecurrenceNs106.abs_lt_lem_328 h ▸ h', fun h => ⟨ψ, rfl, h⟩⟩
  have q : ∀ x y, τ (Q x y) ↔ ι x = ι y := fun x y => t _ _
  have p : ∀ x, τ (MatrixLinearNs1276 x) ↔ ι x ∈ P := fun x => t _ _
  have o : ∀ x, τ (linearRecurrenceDef_24 x) ↔ ι x ∈ O := fun x => t _ _
  have a1 : ∀ x y, ι (A x y) = ι x + ι y := fun x y => a _ _
  have a2 : ∀ x y, ι (M x y) = ι x * ι y := fun x y => a _ _
  have a3 : ∀ x, ι (N x) = -ι x := fun x => a _ _
  have polynomial_rings_le_lem_1128 : ∀ x, ι (I x) = (ι x)⁻¹ := fun x => a _ _
  have polynomial_rings_le_lem_1056 : ι Z = 0 := (a _ _).trans Nat.cast_zero
  have polynomial_rings_exists_lem_148 : ι E = 1 := (a _ _).trans Nat.cast_one
  refine ⟨τ, linear_recurrence_iff_lem_94.2 ⟨fun x y z w => ?_, fun s s' x e => ?_, fun ψ χ x l e => ?_,
    fun n e => (t _ _).2 (h1 n _), fun h => h2 ?_⟩⟩
  · simp only [linearRecurrenceDef_190, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      linear_recurrence_iff_lem_98, linear_recurrence_iff_lem_50, linear_recurrence_iff_lem_70, linear_recurrence_iff_lem_80, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, linear_recurrence_eq_lem_96, linear_recurrence_eq_lem_6, linear_recurrence_eq_lem_10, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14, q, p, o, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  · simp only [linearRecurrenceDef_238, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      linear_recurrence_iff_lem_98, linear_recurrence_iff_lem_50, linear_recurrence_iff_lem_70, linear_recurrence_iff_lem_80, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, linear_recurrence_eq_lem_96, linear_recurrence_eq_lem_6, linear_recurrence_eq_lem_10, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14, q, p, o, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a, t,
      LinearRecurrenceNs8.eval, LinearRecurrenceNs106.MatrixLinearNs622]
    simp [linearRecurrenceDef_4]
  · simp only [linearRecurrenceDef_116, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      linear_recurrence_iff_lem_98, linear_recurrence_iff_lem_50, linear_recurrence_iff_lem_70, linear_recurrence_iff_lem_80, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, linear_recurrence_eq_lem_96, linear_recurrence_eq_lem_6, linear_recurrence_eq_lem_10, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14, t, LinearRecurrenceNs106.MatrixLinearNs622, linear_recurrence_eq_lem_108, linear_recurrence_eq_lem_458]
    exact ⟨fun h h' => h h', fun h => h, fun h => h.1, fun h => h.2, fun h h' => ⟨h, h'⟩,
      fun h => ⟨_, h⟩, b ψ e, id, id⟩
  · have : linearRecurrenceDef_4 ι ([], Z) = fun _ => 0 := funext fun _ => polynomial_rings_le_lem_1056
    rwa [t, this] at h

end LinearRecurrenceNs142.LinearRecurrenceNs84
