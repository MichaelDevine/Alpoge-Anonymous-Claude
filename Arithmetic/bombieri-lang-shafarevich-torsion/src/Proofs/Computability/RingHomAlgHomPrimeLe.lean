import Proofs.IntermediateField.IntermediateFieldPolyFinrank8

namespace aux_sym_9224.AuxNs6566

open aux_sym_7783

theorem aux_lem_3520 {Ω : Type} [Field Ω] {v w : ℕ → Ω} (t : aux_sym_170) :
    (∀ i ≤ t.aux_sym_293, v i = w i) → t.eval v = t.eval w := by
  have l := Nat.left_le_pair
  have r := Nat.right_le_pair
  induction t with
  | var i => exact fun h => h i (r _ _)
  | nat n => exact fun _ => rfl
  | add a b ha hb =>
    intro h
    rw [aux_sym_170.eval, aux_sym_170.eval, ha fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      hb fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | mul a b ha hb =>
    intro h
    rw [aux_sym_170.eval, aux_sym_170.eval, ha fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      hb fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | neg a ha =>
    intro h
    rw [aux_sym_170.eval, aux_sym_170.eval, ha fun i hi => h i (hi.trans (r _ _))]
  | inv a ha =>
    intro h
    rw [aux_sym_170.eval, aux_sym_170.eval, ha fun i hi => h i (hi.trans (r _ _))]

theorem computable_le_of_list_lem (l : List ℕ) : ∀ i, l.getD i 0 ≤ Encodable.encode l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro i
    rw [Encodable.encode_list_cons]
    cases i with
    | zero => exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
    | succ i => exact (ih i).trans ((Nat.right_le_pair _ _).trans (Nat.le_succ _))

theorem iff_of_prime_lem_16 {p : ℕ} [Fact p.Prime] (φ : aux_sym_7387) : ∀ {v w : ℕ → PadicAlgCl p},
    (∀ i ≤ φ.aux_sym_293, v i = w i) → (φ.aux_sym_305 p v ↔ φ.aux_sym_305 p w) := by
  have l := Nat.left_le_pair
  have r := Nat.right_le_pair
  induction φ with
  | eq a b =>
    intro v w h
    rw [aux_sym_7387.aux_sym_305, aux_sym_7387.aux_sym_305, aux_lem_3520 a fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      aux_lem_3520 b fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | base a =>
    intro v w h
    rw [aux_sym_7387.aux_sym_305, aux_sym_7387.aux_sym_305, aux_lem_3520 a fun i hi => h i (hi.trans (r _ _))]
  | int a =>
    intro v w h
    rw [aux_sym_7387.aux_sym_305, aux_sym_7387.aux_sym_305, aux_lem_3520 a fun i hi => h i (hi.trans (r _ _))]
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
  | aux_sym_9758 k a ha =>
    exact fun h => ha fun i _ => h _ ((computable_le_of_list_lem k i).trans ((l _ _).trans (r _ _)))

variable {A : Type} [Primcodable A] {P : primeDef_38 A}

theorem prime_exists_lem_3 (h : primeDef_19) (hP : AuxNs344 P) :
    ComputablePred fun x : ℕ × A => ∃ _ : Fact x.1.Prime, P x.2 x.1 fun _ => 0 := by
  obtain ⟨φ, hφ, h'⟩ := hP
  refine (aux_lem_18339 h (g := fun x : ℕ × A => (x.1, (φ x.2).aux_sym_293))
    (Computable.fst.pair (hφ.comp Computable.snd))).of_eq fun x => ⟨?_, ?_⟩
  · rintro ⟨hp, ψ, e, hs⟩
    exact ⟨hp, (h' _ _ _).2 (aux_sym_7387.aux_lem_21362 e ▸ hs)⟩
  · rintro ⟨hp, hs⟩
    exact ⟨hp, _, rfl, (h' _ _ _).1 hs⟩

theorem aux_lem_8759 (h : primeDef_19) (hP : AuxNs344 P) :
    ComputablePred fun x : ℕ × A => ∃ _ : Fact x.1.Prime, ∃ v, P x.2 x.1 v := by
  obtain ⟨φ, hφ, h'⟩ := id hP
  refine (prime_exists_lem_3 h (hP.list_eq_of_computable_lem_2 (aux_decl_289 hφ))).of_eq fun x => exists_congr fun hp =>
    ⟨fun ⟨_, _, h1⟩ => ⟨_, h1⟩, fun ⟨v, aux_sym_6589⟩ => ⟨(List.range (φ x.2).aux_sym_293.succ).map v, by simp, ?_⟩⟩
  rw [h'] at aux_sym_6589 ⊢
  refine (iff_of_prime_lem_16 _ fun i hi => ?_).2 aux_sym_6589
  rw [eq_of_list_lem_100 _ (by simpa using Nat.lt_succ_of_le hi)]
  simp

theorem aux_sym_10631 (h : primeDef_19) :
    AuxNs344 fun (c : ℕ) p _ v => ∃ φ : aux_sym_7387, φ.aux_sym_293 = c ∧ φ.aux_sym_305 p v := by
  classical
  have aux_sym_6589 : ComputablePred fun c : ℕ => ∃ φ : aux_sym_7387, φ.aux_sym_293 = c := by
    refine (aux_lem_21777 (aux_lem_18339 h (g := fun c : ℕ => (2, c)) (by fun_prop))
      (aux_lem_18339 h (g := fun c : ℕ => (2, Nat.pair 3 c)) (by fun_prop))).of_eq fun c => ⟨?_, ?_⟩
    · rintro (⟨_, φ, h1, -⟩ | ⟨_, φ, h1, -⟩)
      · exact ⟨φ, h1⟩
      · cases φ <;> simp [aux_sym_7387.aux_sym_293] at h1
        exact ⟨_, h1⟩
    · rintro ⟨φ, rfl⟩
      by_cases h1 : φ.aux_sym_305 2 fun _ => 0
      · exact Or.inl ⟨inferInstance, φ, rfl, h1⟩
      · exact Or.inr ⟨inferInstance, .not φ, rfl, h1⟩
  refine ⟨fun c => if h : ∃ φ : aux_sym_7387, φ.aux_sym_293 = c then h.choose else .eq (.nat 0) (.nat 1),
    (aux_lem_591 aux_sym_6589 id' (const (aux_sym_7387.eq (.nat 0) (.nat 1)).aux_sym_293)).of_eq fun c => ?_, fun c p _ v => ?_⟩
  · beta_reduce
    split_ifs with h1
    · exact h1.choose_spec.symm
    · rfl
  · beta_reduce
    split_ifs with h1
    · exact ⟨fun ⟨φ, h2, h3⟩ => aux_sym_7387.aux_lem_21362 (h2.trans h1.choose_spec.symm) ▸ h3,
        fun h2 => ⟨_, h1.choose_spec, h2⟩⟩
    · exact iff_of_false (fun ⟨φ, h2, _⟩ => h1 ⟨φ, h2⟩) (by simp [aux_sym_7387.aux_sym_305, aux_sym_170.eval])

noncomputable def aux_sym_240 (p : ℕ) [Fact p.Prime] : aux_sym_4014 →+* PadicAlgCl p :=
  haveI : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
  (IsAlgClosed.lift : aux_sym_4014 →ₐ[ℚ] PadicAlgCl p)

end aux_sym_9224.AuxNs6566
