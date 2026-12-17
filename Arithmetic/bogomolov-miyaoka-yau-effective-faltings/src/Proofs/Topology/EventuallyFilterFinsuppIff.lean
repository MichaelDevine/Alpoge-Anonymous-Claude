import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly102

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs96

open AuxNs6291 Filter

namespace EventuallyFilterNs9

theorem eventually_iff_of_filter_lem {I : Type} {l : Filter I} [l.NeBot] {A : I → Prop} {B : Prop}
    (h : ∀ᶠ i in l, (A i ↔ B)) : (∀ᶠ i in l, A i) ↔ B := by
  refine ⟨fun hA => ?_, fun hB => h.mono fun i hi => hi.2 hB⟩
  obtain ⟨i, h1, h2⟩ := (hA.and h).exists
  exact h2.1 h1

theorem eventually_iff_lem {I : Type} (U : Ultrafilter I) {A : I → Prop} {B : Prop}
    (h : (∀ᶠ i in U, A i) ↔ B) : ∀ᶠ i in U, (A i ↔ B) := by
  by_cases hB : B
  · exact (h.2 hB).mono fun i hi => iff_of_true hi hB
  · have hn : ∀ᶠ i in U, ¬A i := Ultrafilter.eventually_not.2 (mt h.1 hB)
    exact hn.mono fun i hi => iff_of_false hi hB

theorem aux_lem_816 {k F : Type} [Field k] [Field F] [Algebra k F] (P : aux_sym_9762 k F) {n : ℤ} {a : F}
    (ha : a ∈ P.R) (hn : n ≤ 0) : P.aux_decl_218 n a := by
  refine Or.inr ?_
  unfold aux_sym_9762.aux_sym_61
  simp only [ha, ↓reduceIte]
  exact hn.trans (Int.natCast_nonneg _)

theorem aux_iff_lem_1880 {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ}
    (b : Fin s → k) : AuxNs364 X b ↔ Function.Injective b ∧ 2 ≤ s ∧
      (∀ y : aux_sym_9762 k K, y.aux_decl_218 0 X.x → X.K y ≠ 0 → y.val X.x ∈ Set.range b) ∧
      ∀ y : aux_sym_9762 k K, y.aux_decl_218 (-1) X.x :=
  ⟨fun h => ⟨h.inj, h.two, h.aux_sym_5212, h.inf⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

end EventuallyFilterNs9

open EventuallyFilterNs9 in
theorem aux_lem_17062 : auxDef_4310 := by
  intro hL hC I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ h_step_53029 X₀ X sp hx aux_sym_2720 s b
  obtain ⟨hK, h_step_21855, -⟩ := hC I U k₀ F₀ k F φ Φ h_step_53029 X₀ X sp hx aux_sym_2720
  have hinj : ∀ᶠ i in U, (Function.Injective (fun j => φ i (b j)) ↔ Function.Injective b) := by
    have h2 : ∀ᶠ i in U, ∀ p : Fin s × Fin s, (φ i (b p.1) = φ i (b p.2) ↔ b p.1 = b p.2) :=
      eventually_all.2 fun p => h_step_53029.const.aux_iff_lem_34 (b p.1) (b p.2)
    filter_upwards [h2] with i hi
    exact ⟨fun h j j' e => h ((hi (j, j')).2 e), fun h j j' e => h ((hi (j, j')).1 e)⟩
  have h_step_5122 : (∀ᶠ i in U, ∀ y : aux_sym_9762 k (F i), y.aux_decl_218 0 (X i).x → (X i).K y ≠ 0 →
      y.val (X i).x ∈ Set.range (fun j => φ i (b j))) ↔
      ∀ y : aux_sym_9762 k₀ F₀, y.aux_decl_218 0 X₀.x → X₀.K y ≠ 0 → y.val X₀.x ∈ Set.range b := by
    constructor
    · intro h P hP hKP
      have h1 : ∀ᶠ i in (U : Filter I), P.val X₀.x ∈ Set.range b := by
        filter_upwards [h, hx, aux_sym_2720.ge P 0 X₀.x, hK P, aux_sym_2720.val P X₀.x,
          eventually_all.2 fun j => h_step_53029.const.aux_iff_lem_34 (P.val X₀.x) (b j)] with i hi hxi aux_sym_1561 h_step_15994 aux_sym_6589 heq
        obtain ⟨j, hj⟩ := hi (sp i P) (by rw [hxi]; exact aux_sym_1561.2 hP) (by rw [h_step_15994]; exact hKP)
        rw [hxi, aux_sym_6589] at hj
        exact ⟨j, ((heq j).1 hj.symm).symm⟩
      exact h1.exists.elim fun _ h => h
    · intro h0
      filter_upwards [h_step_21855, hx, (eventually_all_finset X₀.K.support).2 fun P _ => aux_sym_2720.ge P 0 X₀.x,
        (eventually_all_finset X₀.K.support).2 fun P _ => aux_sym_2720.val P X₀.x] with i h1 hxi h2 h3
      intro y hy h_step_9499
      obtain ⟨P, hP, rfl⟩ := h1 y h_step_9499
      have h_step_32314 : P ∈ X₀.K.support := Finsupp.mem_support_iff.2 hP
      rw [hxi] at hy ⊢
      obtain ⟨j, hj⟩ := h0 P ((h2 P h_step_32314).1 hy) hP
      exact ⟨j, by rw [h3 P h_step_32314, ← hj]⟩
  have hinf : (∀ᶠ i in U, ∀ y : aux_sym_9762 k (F i), y.aux_decl_218 (-1) (X i).x) ↔ ∀ y : aux_sym_9762 k₀ F₀, y.aux_decl_218 (-1) X₀.x := by
    constructor
    · intro h P
      have h1 : ∀ᶠ i in (U : Filter I), P.aux_decl_218 (-1) X₀.x := by
        filter_upwards [h, hx, aux_sym_2720.ge P (-1) X₀.x] with i hi hxi aux_sym_1561
        exact aux_sym_1561.1 (hxi ▸ hi (sp i P))
      exact h1.exists.elim fun _ h => h
    · intro h0
      have : ∀ i, Nonempty (aux_sym_9762 k (F i)) := fun i => @Infinite.nonempty _ (hL.fld_2430 k (F i))
      refine eventually_lem_2 U (fun i (y : aux_sym_9762 k (F i)) => y.aux_decl_218 (-1) (X i).x) fun Q => ?_
      rcases aux_sym_2720.all Q with h_step_31574 | ⟨P, hP⟩
      · filter_upwards [h_step_31574 X₀.x, hx] with i h1 h2
        rw [h2]
        exact aux_lem_816 (Q i) h1 (by norm_num)
      · filter_upwards [hP, hx, aux_sym_2720.ge P (-1) X₀.x] with i h1 h2 h3
        rw [h1, h2]
        exact h3.2 (h0 P)
  refine ⟨eventually_iff_lem U ?_, fun h => eventually_all.2 fun j => ?_⟩
  · simp only [aux_iff_lem_1880, eventually_and, eventually_const]
    rw [eventually_iff_of_filter_lem hinj, h_step_5122, hinf]
  · rcases h j with ⟨n, hn⟩ | ⟨y, hy0, h_step_15471, hyv⟩
    · filter_upwards [h_step_53029.const.natCast n] with i hi
      exact Or.inl ⟨n, by rw [hn, hi]⟩
    · filter_upwards [hx, aux_sym_2720.ge y 0 X₀.x, hK y, aux_sym_2720.val y X₀.x] with i h1 h2 h3 h4
      exact Or.inr ⟨sp i y, by rw [h1]; exact h2.2 hy0, by rw [h3]; exact h_step_15471, by rw [h1, h4, hyv]⟩

end aux_sym_5167.AuxNs6225.AuxNs96
