import Proofs.CoreArithmetic.LinearRecurrenceNs84CoreArithmeticEq

namespace LinearRecurrenceNs142.LinearRecurrenceNs84

set_option linter.unusedSimpArgs false in
theorem matrix_exists_of_lin_indep_lem {matrixDef_332 : ℕ → LinearRecurrenceNs106} {φ : LinearRecurrenceNs106} {τ : U → Prop}
    (h : ∀ k, ConvexMeasureGenNs (fun n => (matrixDef_332 n).tensorLiouvilleDef_16) φ.tensorLiouvilleDef_16 k → IsSaturated τ k) :
    ∃ (Ω : Type) (_ : Field Ω) (P O : Set Ω), (∀ n v, (matrixDef_332 n).MatrixLinearNs622 P O v) ∧
      ¬ φ.MatrixLinearNs622 P O fun _ => 0 := by
  have : Nonempty LinearRecurrenceNs8 := ⟨.nat 0⟩
  have : Nonempty LinearRecurrenceNs106 := ⟨φ⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := linear_recurrence_iff_lem_94.1 h
  simp only [linearRecurrenceDef_190, linearRecurrenceDef_238, linearRecurrenceDef_116, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      linear_recurrence_iff_lem_98, linear_recurrence_iff_lem_50, linear_recurrence_iff_lem_70, linear_recurrence_iff_lem_80, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, linear_recurrence_eq_lem_96, linear_recurrence_eq_lem_6, linear_recurrence_eq_lem_10, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14, forall_and, forall_const] at h1 h2 h3
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950, val_fld_864, prop_fld_2136, prop_fld_1418, prop_fld_2338, h_step_hyp_53632, h_step_hyp_29400⟩ := h1
  obtain ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402, matrix_linear_prop_lem_1706, matrix_linear_eq_lem_1684, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500⟩ := h2
  obtain ⟨g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, artin_galois_eq_lem_4184, matrix_linear_eq_lem_266, matrix_linear_eq_lem_11610, finrank_eq_lem_10⟩ := h3
  let S : Setoid ℕ := ⟨fun x y => τ (Q x y), e1, e2 _ _, matrix_linear_eq_lem_9940 _ _ _⟩
  let Ω := Quotient S
  let ι : ℕ → Ω := Quotient.mk S
  have q : ∀ x y, ι x = ι y ↔ τ (Q x y) := fun x y => Quotient.eq
  let _ : Add Ω := ⟨Quotient.map₂ A fun _ _ h _ _ h' => c1 _ _ _ _ h h'⟩
  let _ : Mul Ω := ⟨Quotient.map₂ M fun _ _ h _ _ h' => c2 _ _ _ _ h h'⟩
  let _ : Neg Ω := ⟨Quotient.map N fun _ _ h => matrix_linear_eq_lem_12938 _ _ h⟩
  let _ : Inv Ω := ⟨Quotient.map I fun _ _ h => combinatoricsGraphDef_634 _ _ h⟩
  let _ : Zero Ω := ⟨ι Z⟩
  let _ : One Ω := ⟨ι E⟩
  let _ : Field Ω := Field.ofMinimalAxioms Ω
    (fun a b c => Quotient.inductionOn₃ a b c fun a b c => (q _ _).2 (r1 a b c))
    (fun a => Quotient.inductionOn a fun a => (q _ _).2 (r2 a))
    (fun a => Quotient.inductionOn a fun a => (q _ _).2 (matrix_linear_le_lem_238 a))
    (fun a b c => Quotient.inductionOn₃ a b c fun a b c => (q _ _).2 (matrix_linear_le_lem_1950 a b c))
    (fun a b => Quotient.inductionOn₂ a b fun a b => (q _ _).2 (val_fld_864 a b))
    (fun a => Quotient.inductionOn a fun a => (q _ _).2 (prop_fld_2136 a))
    (fun a => Quotient.inductionOn a fun a h => (q _ _).2 (prop_fld_1418 a fun h' => h ((q _ _).2 h')))
    ((q _ _).2 prop_fld_2338)
    (fun a b c => Quotient.inductionOn₃ a b c fun a b c => (q _ _).2 (h_step_hyp_53632 a b c))
    ⟨ι Z, ι E, fun h => h_step_hyp_29400 ((q _ _).1 h)⟩
  have hn : ∀ n e, ι (linearRecurrenceDef 0 (LinearRecurrenceNs8.nat n).tensorLiouvilleDef_16 e) = (n : Ω) := by
    intro n e
    induction n with
    | zero => exact ((q _ _).2 (t2 e)).trans Nat.cast_zero.symm
    | succ n ih =>
      rw [Nat.cast_succ, ← ih]
      exact (q _ _).2 (matrix_linear_le_lem_2088 n e)
  have ht : ∀ (s : LinearRecurrenceNs8) e, ι (linearRecurrenceDef 0 s.tensorLiouvilleDef_16 e) = s.eval (linearRecurrenceDef_4 ι e) := by
    intro s e
    induction s with
    | var i => exact (q _ _).2 (t1 i e)
    | nat n => exact hn n e
    | add a b ha hb =>
      rw [LinearRecurrenceNs8.eval, ← ha, ← hb]
      exact (q _ _).2 (matrix_linear_lt_lem_352 a b e)
    | mul a b ha hb =>
      rw [LinearRecurrenceNs8.eval, ← ha, ← hb]
      exact (q _ _).2 (matrix_linear_eq_lem_12402 a b e)
    | neg a ha =>
      rw [LinearRecurrenceNs8.eval, ← ha]
      exact (q _ _).2 (matrix_linear_prop_lem_1706 a e)
    | inv a ha =>
      rw [LinearRecurrenceNs8.eval, ← ha]
      exact (q _ _).2 (matrix_linear_eq_lem_1684 a e)
  let P : Set Ω := ι '' {x | τ (MatrixLinearNs1276 x)}
  let O : Set Ω := ι '' {x | τ (linearRecurrenceDef_24 x)}
  have p : ∀ x, ι x ∈ P ↔ τ (MatrixLinearNs1276 x) := fun x =>
    ⟨fun ⟨y, h, h'⟩ => combinatoricsGraphDef_290 y x ((q _ _).1 h') h, fun h => ⟨x, h, rfl⟩⟩
  have o : ∀ x, ι x ∈ O ↔ τ (linearRecurrenceDef_24 x) := fun x =>
    ⟨fun ⟨y, h, h'⟩ => polynomial_rings_prop_lem_1164 y x ((q _ _).1 h') h, fun h => ⟨x, h, rfl⟩⟩
  have hf : ∀ (ψ : LinearRecurrenceNs106) e, τ (ψ.tensorLiouvilleDef_16, e) ↔ ψ.MatrixLinearNs622 P O (linearRecurrenceDef_4 ι e) := by
    intro ψ
    induction ψ with
    | eq a b =>
      intro e
      rw [LinearRecurrenceNs106.MatrixLinearNs622, ← ht, ← ht, q]
      exact ⟨mvpoly_poly_eq_lem_1986 a b e, polynomial_rings_eq_lem_4406 a b e⟩
    | base a =>
      intro e
      rw [LinearRecurrenceNs106.MatrixLinearNs622, ← ht, p]
      exact ⟨polynomial_rings_eq_lem_3516 a e, polynomial_rings_exists_lem_690 a e⟩
    | int a =>
      intro e
      rw [LinearRecurrenceNs106.MatrixLinearNs622, ← ht, o]
      exact ⟨core_arithmetic_le_lem_4402 a e, val_fld_2500 a e⟩
    | not a ha =>
      intro e
      rw [LinearRecurrenceNs106.MatrixLinearNs622, ← ha]
      exact ⟨g1 a e, g2 a e⟩
    | and a b ha hb =>
      intro e
      rw [LinearRecurrenceNs106.MatrixLinearNs622, ← ha, ← hb]
      exact ⟨fun h => ⟨coreArithmeticDef_2204 a b e h, artin_galois_eq_lem_10278 a b e h⟩, fun h => artin_galois_eq_lem_1364 a b e h.1 h.2⟩
    | ex a ha =>
      intro e
      refine ⟨fun h => ⟨_, linear_recurrence_eq_lem_108 ι _ e ▸ (ha _).1 (matrix_linear_eq_lem_266 a e h)⟩, fun ⟨x, hx⟩ => ?_⟩
      obtain ⟨x, rfl⟩ := Quotient.exists_rep x
      exact artin_galois_eq_lem_4184 a x e ((ha (x :: e.1, e.2)).2 (linear_recurrence_eq_lem_108 ι x e ▸ hx))
    | core_arithmetic_eq_lem_22754 l a ha =>
      intro e
      rw [LinearRecurrenceNs106.MatrixLinearNs622, ← linear_recurrence_eq_lem_458, ← ha]
      exact ⟨matrix_linear_eq_lem_11610 a l e, finrank_eq_lem_10 a l e⟩
  refine ⟨Ω, inferInstance, P, O, fun n v => ?_, fun h => h5 ((hf φ _).2 h)⟩
  choose u hu using fun i => Quotient.exists_rep (v i)
  refine (linear_recurrence_iff_lem_82 _ fun i hi => ?_).1
    ((hf _ _).1 (h4 n ((List.range ((matrixDef_332 n).tensorLiouvilleDef_16 + 1)).map u, 0)))
  rw [linearRecurrenceDef_4, List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
  simpa using hu i

theorem valid {matrixDef_332 : ℕ × ℕ → LinearRecurrenceNs106} (h : Computable fun x => (matrixDef_332 x).tensorLiouvilleDef_16) :
    REPred fun x : ℕ × ℕ => ∃ φ : LinearRecurrenceNs106, φ.tensorLiouvilleDef_16 = x.2 ∧ ∀ (Ω : Type) [Field Ω] (P O : Set Ω),
      (∀ n v, (matrixDef_332 (x.1, n)).MatrixLinearNs622 P O v) → φ.MatrixLinearNs622 P O fun _ => 0 := by
  refine (ArtinGaloisNs1542.linear_recurrence_eq_lem_754 (LinearRecurrenceNatNs8.computable_eq_lem_722 computable_exists_lem_18 Computable.snd).to_re (linear_recurrence_exists_lem_86
    (C := fun x : ℕ × ℕ => ConvexMeasureGenNs (fun n => (matrixDef_332 (x.1, n)).tensorLiouvilleDef_16) x.2) (linear_recurrence_eq_of_computable_lem_16 h))).of_eq fun x => ?_
  constructor
  · rintro ⟨⟨φ, e⟩, h1⟩
    refine ⟨φ, e, fun Ω _ P O h2 => by_contra fun h3 => h1 ?_⟩
    rw [← e]
    exact sound P O h2 h3
  · rintro ⟨φ, e, h1⟩
    refine ⟨⟨φ, e⟩, ?_⟩
    rw [← e]
    rintro ⟨τ, h2⟩
    obtain ⟨Ω, _, P, O, h3, h4⟩ := matrix_exists_of_lin_indep_lem h2
    exact h4 (h1 Ω P O h3)

end LinearRecurrenceNs142.LinearRecurrenceNs84

namespace LinearRecurrenceNs142

theorem inj_eq_of_computable_lem : ComputablePred fun c : ℕ => ∃ φ : LinearRecurrenceNs106, φ.tensorLiouvilleDef_16 = c := by
  exact LinearRecurrenceNs84.computable_exists_lem_18

theorem inj_iff_lem_28 : Function.Injective LinearRecurrenceNs106.tensorLiouvilleDef_16 := by
  exact fun _ _ => LinearRecurrenceNs106.abs_lt_lem_328

theorem linear_recurrence_eq_of_computable_lem_10 {matrixDef_332 : ℕ × ℕ → LinearRecurrenceNs106} (h : Computable fun x => (matrixDef_332 x).tensorLiouvilleDef_16) :
    REPred fun x : ℕ × ℕ => ∃ φ : LinearRecurrenceNs106, φ.tensorLiouvilleDef_16 = x.2 ∧ ∀ (Ω : Type) [Field Ω] (P O : Set Ω),
      (∀ n v, (matrixDef_332 (x.1, n)).MatrixLinearNs622 P O v) → φ.MatrixLinearNs622 P O fun _ => 0 := by
  exact LinearRecurrenceNs84.valid h

end LinearRecurrenceNs142
