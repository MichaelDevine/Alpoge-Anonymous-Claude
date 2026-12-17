import Proofs.IntermediateField.IntermediateFieldSubmoduleRingHom2

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs6759
open MvPolynomial IntermediateField AuxNs5946 Set aux_sym_9017.AuxStruct27
variable {k : Type} [Field k] {N : ℕ}

theorem i_union_le_lem_5 {α β : Type} {s : Set α} (hs : s.Finite) (f : α → Set β) (b : ℕ∞) (h : ∀ i ∈ s, (f i).encard ≤ b) : (⋃ i ∈ s, f i).encard ≤ s.encard * b := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | insert ha _ ih =>
    rw [biUnion_insert, encard_insert_of_notMem ha, add_mul, one_mul, add_comm]
    exact (encard_union_le _ _).trans (add_le_add (h _ (mem_insert _ _)) (ih fun i hi => h i (mem_insert_of_mem _ hi)))

def mvpolyIdealRingHomDef_36 (Z : Set (Fin N → k)) : Ideal (MvPolynomial (Fin N) k) := ⨅ x ∈ Z, RingHom.ker (eval x)
theorem eval_iff_of_mvpoly_lem {Z : Set (Fin N → k)} {P : MvPolynomial (Fin N) k} : P ∈ mvpolyIdealRingHomDef_36 Z ↔ ∀ x ∈ Z, eval x P = 0 := by
  simp only [mvpolyIdealRingHomDef_36, Ideal.mem_iInf, RingHom.mem_ker]
theorem aux_lem_7972 {X Z : Set (Fin N → k)} (h : auxDef_7465 X Z) : (mvpolyIdealRingHomDef_36 Z).IsPrime := by
  refine ⟨fun e => ?_, fun {A B} q => ?_⟩
  · obtain ⟨x, hx⟩ := h.2.1
    simpa using eval_iff_of_mvpoly_lem.1 ((Ideal.eq_top_iff_one _).1 e) x hx
  · simpa only [eval_iff_of_mvpoly_lem] using h.2.2 A B (eval_iff_of_mvpoly_lem.1 q)
theorem aux_le_lem_2264 {X Z : Set (Fin N → k)} (h : auxDef_7465 X Z) : (mvpolyIdealRingHomDef_36 Z).height ≤ N := by
  have := Ideal.height_le_ringKrullDim_of_ne_top (aux_lem_7972 h).ne_top
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
  exact WithBot.coe_le_coe.1 this
theorem aux_subset_lem_95 {X Z : Set (Fin N → k)} (h : auxDef_7465 X Z) : Z ⊆ X := by
  obtain ⟨T, rfl⟩ := h.1
  exact fun _ hx => hx.1
theorem aux_sym_3433 {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : AuxStruct27.AuxNs200 δ X) : AuxStruct27.AuxNs200 δ' X := c.imp fun _ c => ⟨fun A hA => (c.1 A hA).trans h, c.2⟩
theorem aux_lem_11839 {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : AuxStruct27.AuxNs4911 δ X) : AuxStruct27.AuxNs4911 δ' X := by
  obtain ⟨L, _, _, ξ, a, b, W, h1, h2, h3, h4, h5⟩ := c
  refine ⟨L, inferInstance, inferInstance, ξ, fun i => if q : i.1 < δ then a ⟨i, q⟩ else 0, b, W, h1, fun i => ?_, h3.trans h, h4.trans (le_antisymm ?_ ?_), h5⟩
  · by_cases q : i.1 < δ
    · simpa only [q, dite_true] using (h2 _).trans h
    · simp [q]
  · refine adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨⟨i, i.2.trans_le h⟩, ?_⟩)
    simp only [i.2, dite_true]
  · refine adjoin_le_iff.2 (range_subset_iff.2 fun i => ?_)
    by_cases q : i.1 < δ
    · simp only [q, dite_true]
      exact subset_adjoin k _ ⟨⟨i, q⟩, rfl⟩
    · simp only [q, dite_false, map_zero, zero_div]
      exact zero_mem _

theorem aux_sym_294 (μ : ℕ → ℕ) (Q : Set k → Prop)
    (comp : ∀ δ, ∃ B : ℕ, ∀ X : Set (Fin N → k), AuxStruct27.AuxNs200 δ X → ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, auxDef_7465 X Z ∧ AuxStruct27.AuxNs200 B Z)
    (aux_sym_3790 : ∀ δ, ∃ B : ℕ, ∀ K, Q K → ∀ X : Set (Fin N → k), AuxStruct27.AuxNs200 δ X → AuxStruct27.AuxNs4911 δ X → ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧
      ∀ x ∈ AuxStruct27.aux_decl_252 K X, eval x P = 0) (n : ℕ) : ∀ δ, ∃ B : ℕ, ∀ K, Q K → ∀ X : Set (Fin N → k), AuxStruct27.AuxNs200 δ X → (∀ Z, auxDef_7465 X Z → (N : ℕ∞) < (mvpolyIdealRingHomDef_36 Z).height + n) →
      ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ B ∧ AuxStruct27.aux_decl_252 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, auxDef_7465 X Z ∧ ∃ e ≤ B, AuxStruct27.AuxNs200 e Z ∧ ¬ AuxStruct27.AuxNs4911 (μ e) Z := by
  induction n with
  | zero =>
    intro δ
    obtain ⟨B, hB⟩ := comp δ
    refine ⟨B, fun K _ X c h => ?_⟩
    obtain ⟨𝒵, h1, h2, h3⟩ := hB X c
    refine ⟨𝒵, h1, fun x hx => h2.ge hx.1, fun Z aux_sym_5944 => ((h Z (h3 Z aux_sym_5944).1).not_ge ?_).elim⟩
    simpa using aux_le_lem_2264 (h3 Z aux_sym_5944).1
  | succ n ih =>
    intro δ
    obtain ⟨B₁, h₁⟩ := comp δ
    obtain ⟨B₂, h₂⟩ := aux_sym_3790 (max B₁ (μ B₁))
    obtain ⟨B₃, h₃⟩ := ih (max B₁ B₂)
    refine ⟨B₁ * (B₃ + 1) + (B₁ + B₃), fun K hK X c h => ?_⟩
    obtain ⟨𝒵, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := h₁ X c
    have : ∀ Z ∈ 𝒵, ∃ 𝒴 : Set (Set (Fin N → k)), 𝒴.encard ≤ (B₃ + 1 : ℕ) ∧ AuxStruct27.aux_decl_252 K Z ⊆ ⋃₀ 𝒴 ∧
        ∀ Y ∈ 𝒴, auxDef_7465 X Y ∧ ∃ e ≤ B₁ + B₃, AuxStruct27.AuxNs200 e Y ∧ ¬ AuxStruct27.AuxNs4911 (μ e) Y := fun Z aux_sym_5944 => by
      obtain ⟨iZ, aux_sym_6010⟩ := aux_sym_2634 Z aux_sym_5944
      by_cases q : AuxStruct27.AuxNs4911 (μ B₁) Z
      · obtain ⟨P, p1, ⟨x, hx, p2⟩, aux_sym_838⟩ := h₂ K hK Z (aux_sym_3433 (le_max_left _ _) aux_sym_6010) (aux_lem_11839 (le_max_right _ _) q)
        obtain ⟨𝒴, aux_sym_2778, y2, h_step_28263⟩ := h₃ K hK {x ∈ Z | eval x P = 0} (by
          obtain ⟨T, hT, rfl⟩ := aux_sym_6010
          refine ⟨insert P T, forall_mem_insert.2 ⟨p1.trans (le_max_right _ _), fun A hA => (hT A hA).trans (le_max_left _ _)⟩, Set.ext fun y => ?_⟩
          exact and_comm.trans (forall_mem_insert (P := fun A => eval y A = 0)).symm) fun Y iY => by
            have := aux_lem_7972 iZ
            have := aux_lem_7972 iY
            have lt : mvpolyIdealRingHomDef_36 Z < mvpolyIdealRingHomDef_36 Y := ⟨fun A hA => eval_iff_of_mvpoly_lem.2 fun y hy => eval_iff_of_mvpoly_lem.1 hA y (aux_subset_lem_95 iY hy).1,
              fun le => p2 (eval_iff_of_mvpoly_lem.1 (le (eval_iff_of_mvpoly_lem.2 fun y hy => (aux_subset_lem_95 iY hy).2)) x hx)⟩
            refine (h Z iZ).trans_le ?_
            rw [Nat.cast_succ, add_comm (n : ℕ∞), ← add_assoc]
            exact add_le_add (Ideal.height_add_one_le_of_lt_of_isPrime lt) le_rfl
        refine ⟨𝒴, aux_sym_2778.trans (Nat.cast_le.2 B₃.le_succ), fun y hy => y2 ⟨⟨hy.1, aux_sym_838 y hy⟩, hy.2⟩, fun Y hY => ?_⟩
        obtain ⟨iY, e, he, aux_sym_2906, aux_sym_4386⟩ := h_step_28263 Y hY
        refine ⟨⟨?_, iY.2⟩, e, he.trans (Nat.le_add_left _ _), aux_sym_2906, aux_sym_4386⟩
        obtain ⟨T, -, hT⟩ := aux_sym_2906
        exact ⟨T, Set.ext fun y => ⟨fun hy => ⟨aux_subset_lem_95 iZ (aux_subset_lem_95 iY hy).1, hT.le hy⟩, fun hy => hT.ge hy.2⟩⟩
      · refine ⟨{Z}, by rw [encard_singleton]; exact Nat.one_le_cast.2 B₃.succ_pos, fun y hy => ⟨Z, rfl, hy.1⟩, ?_⟩
        rintro _ rfl
        exact ⟨iZ, B₁, Nat.le_add_right _ _, aux_sym_6010, q⟩
    choose! f f1 f2 aux_sym_2616 using this
    refine ⟨⋃ Z ∈ 𝒵, f Z, (i_union_le_lem_5 (finite_of_encard_le_coe aux_sym_7014) f _ f1).trans ?_, fun x hx => ?_, fun Y hY => ?_⟩
    · refine (mul_le_mul' aux_sym_7014 le_rfl).trans ?_
      rw [← Nat.cast_mul]
      exact Nat.cast_le.2 (Nat.le_add_right _ _)
    · obtain ⟨Z, aux_sym_5944, aux_sym_6084⟩ := aux_sym_619.ge hx.1
      obtain ⟨Y, hY, aux_sym_9477⟩ := f2 Z aux_sym_5944 ⟨aux_sym_6084, hx.2⟩
      exact ⟨Y, mem_biUnion aux_sym_5944 hY, aux_sym_9477⟩
    · obtain ⟨Z, aux_sym_5944, hY⟩ := mem_iUnion₂.1 hY
      obtain ⟨iY, e, he, q⟩ := aux_sym_2616 Z aux_sym_5944 Y hY
      exact ⟨iY, e, he.trans (Nat.le_add_left _ _), q⟩

theorem aux_lem_12024 : aux_sym_9017.auxDef_9894 := by
  intro comp aux_sym_3790 μ k _ _ _ N δ d
  obtain ⟨B, hB⟩ := aux_sym_294 μ (fun K => ∃ t : Set k, AlgebraicIndepOn ℚ id t ∧ ∃ K' : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K' ≤ d ∧ K = K') (comp k N)
    (fun δ => (aux_sym_3790 k N δ d).imp fun B hB K ⟨t, ht, K', hK, e⟩ => e ▸ hB t ht K' hK) (N + 1) δ
  exact ⟨B, fun t ht K hK X c => hB K ⟨t, ht, K, hK, rfl⟩ X c fun Z _ => (Nat.cast_lt.2 N.lt_succ_self).trans_le le_add_self⟩

end aux_sym_9017.AuxNs6759
