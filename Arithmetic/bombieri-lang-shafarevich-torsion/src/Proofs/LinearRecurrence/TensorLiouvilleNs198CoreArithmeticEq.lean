import Proofs.ArtinGalois.LinearRecurrenceNs142MatrixLinearExists

namespace LinearRecurrenceNs142.TensorLiouvilleNs198

open LinearRecurrenceNatNs8

theorem core_arithmetic_eq_lem_2612 {Ω : Type} [Field Ω] {v w : ℕ → Ω} (t : LinearRecurrenceNs8) :
    (∀ i ≤ t.tensorLiouvilleDef_16, v i = w i) → t.eval v = t.eval w := by
  have l := Nat.left_le_pair
  have r := Nat.right_le_pair
  induction t with
  | var i => exact fun h => h i (r _ _)
  | nat n => exact fun _ => rfl
  | add a b ha hb =>
    intro h
    rw [LinearRecurrenceNs8.eval, LinearRecurrenceNs8.eval, ha fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      hb fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | mul a b ha hb =>
    intro h
    rw [LinearRecurrenceNs8.eval, LinearRecurrenceNs8.eval, ha fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      hb fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | neg a ha =>
    intro h
    rw [LinearRecurrenceNs8.eval, LinearRecurrenceNs8.eval, ha fun i hi => h i (hi.trans (r _ _))]
  | inv a ha =>
    intro h
    rw [LinearRecurrenceNs8.eval, LinearRecurrenceNs8.eval, ha fun i hi => h i (hi.trans (r _ _))]

theorem prime_abs_iff_lem (l : List ℕ) : ∀ i, l.getD i 0 ≤ Encodable.encode l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro i
    rw [Encodable.encode_list_cons]
    cases i with
    | zero => exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
    | succ i => exact (ih i).trans ((Nat.right_le_pair _ _).trans (Nat.le_succ _))

theorem core_arithmetic_iff_of_prime_lem_8 {p : ℕ} [Fact p.Prime] (φ : LinearRecurrenceNs106) : ∀ {v w : ℕ → PadicAlgCl p},
    (∀ i ≤ φ.tensorLiouvilleDef_16, v i = w i) → (φ.IsSaturated p v ↔ φ.IsSaturated p w) := by
  have l := Nat.left_le_pair
  have r := Nat.right_le_pair
  induction φ with
  | eq a b =>
    intro v w h
    rw [LinearRecurrenceNs106.IsSaturated, LinearRecurrenceNs106.IsSaturated, core_arithmetic_eq_lem_2612 a fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      core_arithmetic_eq_lem_2612 b fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | base a =>
    intro v w h
    rw [LinearRecurrenceNs106.IsSaturated, LinearRecurrenceNs106.IsSaturated, core_arithmetic_eq_lem_2612 a fun i hi => h i (hi.trans (r _ _))]
  | int a =>
    intro v w h
    rw [LinearRecurrenceNs106.IsSaturated, LinearRecurrenceNs106.IsSaturated, core_arithmetic_eq_lem_2612 a fun i hi => h i (hi.trans (r _ _))]
  | not a ha => exact fun h => not_congr (ha fun i hi => h i (hi.trans (r _ _)))
  | and a b ha hb =>
    exact fun h => and_congr (ha fun i hi => h i (hi.trans ((l _ _).trans (r _ _))))
      (hb fun i hi => h i (hi.trans ((r _ _).trans (r _ _))))
  | ex a ha =>
    intro v w h
    refine exists_congr fun x => ha fun i hi => ?_
    cases i with
    | zero => rfl
    | succ i => exact h i ((Nat.le_succ i).trans (hi.trans (r _ _)))
  | core_arithmetic_eq_lem_22754 k a ha =>
    exact fun h => ha fun i _ => h _ ((prime_abs_iff_lem k i).trans ((l _ _).trans (r _ _)))

variable {A : Type} [Primcodable A] {P : primeDef_58 A}

theorem prime_eq_of_computable_lem_4 (h : IsPrimeComputableExistsPred) (hP : LinearRecurrenceNs10 P) :
    ComputablePred fun x : ℕ × A => ∃ _ : Fact x.1.Prime, P x.2 x.1 fun _ => 0 := by
  obtain ⟨φ, hφ, h'⟩ := hP
  refine (computable_eq_lem_722 h (g := fun x : ℕ × A => (x.1, (φ x.2).tensorLiouvilleDef_16))
    (Computable.fst.pair (hφ.comp Computable.snd))).of_eq fun x => ⟨?_, ?_⟩
  · rintro ⟨hp, ψ, e, hs⟩
    exact ⟨hp, (h' _ _ _).2 (LinearRecurrenceNs106.abs_lt_lem_328 e ▸ hs)⟩
  · rintro ⟨hp, hs⟩
    exact ⟨hp, _, rfl, (h' _ _ _).1 hs⟩

theorem prime_exists_of_computable_lem (h : IsPrimeComputableExistsPred) (hP : LinearRecurrenceNs10 P) :
    ComputablePred fun x : ℕ × A => ∃ _ : Fact x.1.Prime, ∃ v, P x.2 x.1 v := by
  obtain ⟨φ, hφ, h'⟩ := id hP
  refine (prime_eq_of_computable_lem_4 h (hP.linear_recurrence_eq_of_computable_lem_22 (computable_eq_lem_30 hφ))).of_eq fun x => exists_congr fun hp =>
    ⟨fun ⟨_, _, h1⟩ => ⟨_, h1⟩, fun ⟨v, core_arithmetic_eq_lem_15176⟩ => ⟨(List.range (φ x.2).tensorLiouvilleDef_16.succ).map v, by simp, ?_⟩⟩
  rw [h'] at core_arithmetic_eq_lem_15176 ⊢
  refine (core_arithmetic_iff_of_prime_lem_8 _ fun i hi => ?_).2 core_arithmetic_eq_lem_15176
  rw [linear_recurrence_eq_lem_652 _ (by simpa using Nat.lt_succ_of_le hi)]
  simp

theorem mvpolyPolyDef_1390 (h : IsPrimeComputableExistsPred) :
    LinearRecurrenceNs10 fun (c : ℕ) p _ v => ∃ φ : LinearRecurrenceNs106, φ.tensorLiouvilleDef_16 = c ∧ φ.IsSaturated p v := by
  classical
  have core_arithmetic_eq_lem_15176 : ComputablePred fun c : ℕ => ∃ φ : LinearRecurrenceNs106, φ.tensorLiouvilleDef_16 = c := by
    refine (computable_eq_lem_870 (computable_eq_lem_722 h (g := fun c : ℕ => (2, c)) (by fun_prop))
      (computable_eq_lem_722 h (g := fun c : ℕ => (2, Nat.pair 3 c)) (by fun_prop))).of_eq fun c => ⟨?_, ?_⟩
    · rintro (⟨_, φ, h1, -⟩ | ⟨_, φ, h1, -⟩)
      · exact ⟨φ, h1⟩
      · cases φ <;> simp [LinearRecurrenceNs106.tensorLiouvilleDef_16] at h1
        exact ⟨_, h1⟩
    · rintro ⟨φ, rfl⟩
      by_cases h1 : φ.IsSaturated 2 fun _ => 0
      · exact Or.inl ⟨inferInstance, φ, rfl, h1⟩
      · exact Or.inr ⟨inferInstance, .not φ, rfl, h1⟩
  refine ⟨fun c => if h : ∃ φ : LinearRecurrenceNs106, φ.tensorLiouvilleDef_16 = c then h.choose else .eq (.nat 0) (.nat 1),
    (computable_eq_lem_50 core_arithmetic_eq_lem_15176 id' (const (LinearRecurrenceNs106.eq (.nat 0) (.nat 1)).tensorLiouvilleDef_16)).of_eq fun c => ?_, fun c p _ v => ?_⟩
  · beta_reduce
    split_ifs with h1
    · exact h1.choose_spec.symm
    · rfl
  · beta_reduce
    split_ifs with h1
    · exact ⟨fun ⟨φ, h2, h3⟩ => LinearRecurrenceNs106.abs_lt_lem_328 (h2.trans h1.choose_spec.symm) ▸ h3,
        fun h2 => ⟨_, h1.choose_spec, h2⟩⟩
    · exact iff_of_false (fun ⟨φ, h2, _⟩ => h1 ⟨φ, h2⟩) (by simp [LinearRecurrenceNs106.IsSaturated, LinearRecurrenceNs8.eval])

noncomputable def IsCoreArithmeticEqPred10 (p : ℕ) [Fact p.Prime] : AlgebraicNumbers →+* PadicAlgCl p :=
  haveI : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] PadicAlgCl p)

end LinearRecurrenceNs142.TensorLiouvilleNs198
