import Proofs.General.AuxDefs2
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule
set_option autoImplicit false

namespace aux_sym_7646.K.aux_sym_10825
open Matrix IntermediateField Set aux_sym_9017 AuxNs5267.aux_sym_2504.J

variable {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}

theorem aux_sym_4111 (A : Subalgebra k E) (e : E) (eA : e ∈ A) (e0 : e ≠ 0) (T : Set E) (hT : ∀ t ∈ T, e * t ∈ A) (top : adjoin k T = ⊤) :
    IsFractionRing A E := by
  have h : ∀ x ∈ adjoin k T, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b := by
    intro x hx
    induction hx using adjoin_induction with
    | mem t ht => exact ⟨e * t, hT t ht, e, eA, e0, (mul_div_cancel_left₀ t e0).symm⟩
    | algebraMap c => exact ⟨_, A.algebraMap_mem c, 1, A.one_mem, one_ne_zero, (div_one _).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, aux_sym_3389, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', h_step_18787, rfl⟩ := hy
      exact ⟨_, add_mem (mul_mem ha hb') (mul_mem hb ha'), _, mul_mem hb hb', mul_ne_zero aux_sym_3389 h_step_18787, div_add_div _ _ aux_sym_3389 h_step_18787⟩
    | inv x _ hx =>
      obtain ⟨a, ha, b, hb, aux_sym_3389, rfl⟩ := hx
      by_cases a0 : a = 0
      · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by simp [a0]⟩
      · exact ⟨b, hb, a, ha, a0, inv_div _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, aux_sym_3389, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', h_step_18787, rfl⟩ := hy
      exact ⟨_, mul_mem ha ha', _, mul_mem hb hb', mul_ne_zero aux_sym_3389 h_step_18787, div_mul_div_comm _ _ _ _⟩
  refine IsFractionRing.of_field A E fun x => ?_
  obtain ⟨a, ha, b, hb, -, rfl⟩ := h x (top ▸ mem_top)
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

structure AuxStruct76 (A : Subalgebra k E) (𝓛 : Set (ValuationSubring E)) : Prop where
  aux_sym_8177 : ∀ O ∈ 𝓛, aux_sym_10287 k O ∧ ∀ a ∈ A, a ∈ O
  fin : ∀ f, {O ∈ 𝓛 | f ∉ O}.Finite
  keep : ∀ δ : Derivation k E E, (∀ a ∈ A, δ a ∈ A) → ∀ O ∈ 𝓛, ∀ a ∈ O, δ a ∈ O
  aux_sym_9696 : ∀ q, (∀ O ∈ 𝓛, q ∈ O) → ∀ O : ValuationSubring E, (∀ a ∈ A, a ∈ O) → q ∈ O

theorem AuxStruct76.mem_of_derivation_subalgebra_lem {A : Subalgebra k E} {𝓛 : Set (ValuationSubring E)} (h : AuxStruct76 A 𝓛) (fg : A.FG) (fr : IsFractionRing A E)
    (δ : Derivation k E E) : {O ∈ 𝓛 | ¬ AuxNs5301 δ O univ}.Finite := by
  obtain ⟨s, hs⟩ := fg
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) s fun x => δ x
  have c0 : ((c : A) : E) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero c.2 (Subtype.ext h0)
  have h1 : ∀ a ∈ A, (((c : A) : E) • δ) a ∈ A := by
    intro a ha
    have ha' : a ∈ Algebra.adjoin k (s : Set E) := hs.symm ▸ ha
    clear ha
    induction ha' using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨b, hb⟩ := hc x hx
      have e : (((c : A) : E) • δ) x = (b : E) := hb.symm
      rw [e]; exact b.2
    | algebraMap r => rw [Derivation.map_algebraMap]; exact A.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y aux_sym_4537 my hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem (hs ▸ aux_sym_4537) hy) (mul_mem (hs ▸ my) hx)
  refine (h.fin ((c : A) : E)⁻¹).subset fun O hO => ⟨hO.1, fun hi => hO.2 fun a _ ha => ?_⟩
  have h2 := mul_mem hi (h.keep _ h1 O hO.1 a ha)
  rwa [Derivation.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ c0] at h2

theorem aux_lem_3629 (D : Fin n → Derivation k E E) (O : ValuationSubring E) (u : Fin n → E) (h : ∀ a b, D a (u b) ∈ O) :
    O.valuation (aux_sym_7980 D u) ≤ 1 :=
  aux_sym_6832 u fun _ => Finset.prod_le_one' fun _ _ => (O.valuation_le_one_iff _).2 (h _ _)

theorem le_of_derivation_lem_9 (D : Fin n → Derivation k E E) (O : ValuationSubring E) (u : Fin n → E) (h : ∀ a b, D a (u b) ∈ O) (i : Fin n)
    (γ : O.ValueGroup) (hi : ∀ a, O.valuation (D a (u i)) ≤ γ) : O.valuation (aux_sym_7980 D u) ≤ γ :=
  aux_sym_6832 u fun τ => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact (mul_le_of_le_one_right' (Finset.prod_le_one' fun _ _ => (O.valuation_le_one_iff _).2 (h _ _))).trans (hi _)

theorem aux_decl_207 [CharZero k] (O : ValuationSubring E) (hO : aux_sym_10287 k O) (δ : Derivation k E E) (hδ : ∀ a ∈ O, δ a ∈ O) (e : E) (e0 : e ≠ 0)
    (e1 : O.valuation e < 1) (he : δ e / e ∈ O) (x : E) (hx : O.valuation x < 1) : O.valuation (δ x) < 1 := by
  have := hO.1
  have := aux_sym_7755 k E
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible O
  have aux_sym_2833 : e ∈ O := (O.valuation_le_one_iff e).1 e1.le
  have aux_sym_8180 : x ∈ O := (O.valuation_le_one_iff x).1 hx.le
  have p1 : O.valuation (p : E) < 1 := (O.valuation_lt_one_iff p).1 (by
    rw [hp.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self p)
  have p0 : (p : E) ≠ 0 := fun h => hp.ne_zero (Subtype.ext h)
  obtain ⟨a, ε, hε⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := (⟨e, aux_sym_2833⟩ : O)) (fun h => e0 (congrArg Subtype.val h)) hp
  have h1 : e = ((ε : O) : E) * (p : E) ^ a := congrArg Subtype.val hε
  have h2 : ((ε : O) : E) * ((ε⁻¹ : Oˣ) : O) = 1 := congrArg Subtype.val ε.mul_inv
  have ε0 : ((ε : O) : E) ≠ 0 := left_ne_zero_of_mul_eq_one h2
  have h3 : ((ε : O) : E)⁻¹ ∈ O := by rw [inv_eq_of_mul_eq_one_right h2]; exact Subtype.prop _
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := by
    rcases a with _ | b
    · rw [h1, pow_zero, mul_one, O.valuation_unit] at e1
      exact absurd e1 (lt_irrefl _)
    · exact ⟨b, rfl⟩
  have aux_sym_3389 : ((b : E) + 1) ≠ 0 := Nat.cast_add_one_ne_zero b
  have h4 : ((b : E) + 1)⁻¹ ∈ O := by simpa using hO.2 ((b : k) + 1)⁻¹
  have h5 : δ p = p * (((b : E) + 1)⁻¹ * (δ e / e - δ ((ε : O) : E) * ((ε : O) : E)⁻¹)) := by
    rw [h1, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have aux_sym_10106 := mul_mem h4 (sub_mem he (mul_mem (hδ _ (ε : O).2) h3))
  generalize ((b : E) + 1)⁻¹ * (δ e / e - δ ((ε : O) : E) * ((ε : O) : E)⁻¹) = r at h5 aux_sym_10106
  have h7 : (⟨x, aux_sym_8180⟩ : O) ∈ Ideal.span {p} := hp.maximalIdeal_eq ▸ (O.valuation_lt_one_iff ⟨x, aux_sym_8180⟩).2 hx
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h7
  have h_step_21241 : x = (p : E) * c := congrArg Subtype.val hc
  have h_step_256 : δ x = p * (δ c + c * r) := by rw [h_step_21241, Derivation.leibniz, h5, smul_eq_mul, smul_eq_mul]; ring
  rw [h_step_256, map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (add_mem (hδ _ c.2) (mul_mem c.2 aux_sym_10106)))).trans_lt p1

variable [CharZero k] {z : Fin n → E} {D : Fin n → Derivation k E E}

theorem aux_sym_1457 (F : AuxStruct153 z D) (D' : Fin n → Derivation k E E) (u : Fin n → E) : aux_sym_7980 D' u = aux_sym_7980 D' z * aux_sym_7980 D u := by
  have := F.aux_decl_321
  exact eq_of_derivation_lem_281 F.dual (AlgHom.id k E) D' u

theorem aux_decl_305 (F : AuxStruct153 z D) (D' : Fin n → Derivation k E E) (O : ValuationSubring E) (h : ∀ b, ∀ a ∈ O, D' b a ∈ O) {M : ℕ} {g : E}
    (hg : aux_sym_6738 D O M g 1) : g * aux_sym_7980 D' z ^ M ∈ O := by
  obtain ⟨u, hu, h1⟩ := hg
  have h2 := aux_lem_3629 D' O u fun a b => h a _ (hu b)
  rw [aux_sym_1457 F, map_mul] at h2
  rw [← O.valuation_le_one_iff, map_mul, map_pow]
  rw [one_mul] at h1
  refine (mul_le_mul' h1 le_rfl).trans ?_
  rw [← mul_pow, mul_comm]
  exact pow_le_one' h2 M

theorem aux_lem_27811 (F : AuxStruct153 z D) (D' : Fin n → Derivation k E E) (O : ValuationSubring E) (u : Fin n → E) (π : E) (h_step_47251 : π ≠ 0)
    (h_step_31248 : O.valuation π ≤ 1) (h : O.valuation (aux_sym_7980 D' u) ≤ O.valuation π) {M s : ℕ} (hs : s ≤ M) {g : E}
    (hg : O.valuation (g * π ^ s) ≤ O.valuation (aux_sym_7980 D u) ^ M) : g * aux_sym_7980 D' z ^ M ∈ O := by
  have p0 : 0 < O.valuation π ^ M := pow_pos (O.valuation.pos_iff.2 h_step_47251) M
  rw [aux_sym_1457 F, map_mul] at h
  rw [map_mul, map_pow] at hg
  rw [← O.valuation_le_one_iff, map_mul, map_pow, ← mul_le_mul_iff_left₀ p0, one_mul]
  calc O.valuation g * O.valuation (aux_sym_7980 D' z) ^ M * O.valuation π ^ M
      = O.valuation (aux_sym_7980 D' z) ^ M * (O.valuation g * O.valuation π ^ M) := by rw [mul_comm (O.valuation g), mul_assoc]
    _ ≤ O.valuation (aux_sym_7980 D' z) ^ M * O.valuation (aux_sym_7980 D u) ^ M :=
        mul_le_mul' le_rfl ((mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' h_step_31248 hs)).trans hg)
    _ ≤ O.valuation π ^ M := by rw [← mul_pow]; exact pow_le_pow_left' h M

theorem aux_decl_349 (aux_sym_9242 : auxDef_14280) (F : AuxStruct153 z D) {A : Subalgebra k E} {𝓛 : Set (ValuationSubring E)} (c : AuxStruct76 A 𝓛) (D' : Fin n → Derivation k E E)
    (hD : ∀ b, ∀ a ∈ A, D' b a ∈ A) (aux_sym_6643 : aux_sym_7980 D' z ≠ 0) (q : E)
    (hq : ∀ O ∈ 𝓛, ∀ (u : Fin n → E) i, aux_sym_2744 k O u i → AuxNs2909 O (u i) → q ∈ O) (O : ValuationSubring E) (hO : ∀ a ∈ A, a ∈ O) : q ∈ O := by
  refine c.aux_sym_9696 q (fun O' h' => ?_) O hO
  rcases aux_sym_9242 k E F.fg (Fin n) z D F O' (c.aux_sym_8177 O' h').1 with h | ⟨u, i, h1, h2⟩
  · have := aux_decl_305 F D' O' (fun b => c.keep _ (hD b) O' h') (h (q / aux_sym_7980 D' z))
    rwa [pow_one, div_mul_cancel₀ _ aux_sym_6643] at this
  · exact hq O' h' u i h1 h2

omit [CharZero k] in
theorem aux_lem_29541 {O : ValuationSubring E} (h : ∀ a, aux_sym_6738 D O 1 a 1) (M : ℕ) (g : E) : aux_sym_6738 D O (M + 1) g 1 := by
  simpa using ((h 1).pow M).mul (h g)

theorem aux_decl_21 (o : AuxStruct310) (ex : ∀ A : Subalgebra k E, A.FG → IsFractionRing A E → ∃ 𝓛, AuxStruct76 A 𝓛) {q : ℕ} (y : Fin q → E)
    (μ : ValuationSubring E → ℕ) (F : AuxStruct153 z D) (aux_sym_1032 : auxDef_2167 k y μ) : ∃ 𝒜, aux_decl_856 D μ 𝒜 := by
  obtain ⟨q₁, P, A, z₁, D₁, hA, aux_sym_10311⟩ := o.fld_2755 k E (range y) (finite_range y) aux_sym_1032.1
  obtain ⟨q₂, B, e, D₂, z₂, hB, aux_sym_519⟩ := o.fld_2293 k E n z (range y) F.fg F.tb (finite_range y)
  obtain rfl : P = n := by
    obtain ⟨ν, -⟩ := aux_sym_10311 ⊤ (fun _ => trivial) fun _ _ => trivial
    have := (hA ν).2.2.1.tb.cardinalMk_eq_trdeg.trans F.tb.cardinalMk_eq_trdeg.symm
    simpa using this
  have aux_sym_5055 : ∀ ν, IsFractionRing (A ν) E := fun ν =>
    aux_sym_4111 (A ν) 1 (one_mem _) one_ne_zero _ (fun t ht => by rw [one_mul]; exact (hA ν).2.1 ht) aux_sym_1032.1
  have aux_sym_10569 : ∀ ν, IsFractionRing (B ν) E := fun ν => aux_sym_4111 (B ν) (e ν) (hB ν).2.1 (hB ν).2.2.1 _ (hB ν).2.2.2.1 aux_sym_1032.1
  choose aux_sym_867 h_step_32148 using fun ν => ex (A ν) (hA ν).1 (aux_sym_5055 ν)
  choose aux_sym_8344 h_step_27821 using fun ν => ex (B ν) (hB ν).1 (aux_sym_10569 ν)
  have h_step_43106 : ∀ p : ValuationSubring E → Prop, (∀ ν, {O ∈ aux_sym_867 ν | p O}.Finite) → (∀ ν, {O ∈ aux_sym_8344 ν | p O}.Finite) →
      {O ∈ {O : ValuationSubring E | (∃ (u : Fin P → E) (i : Fin P), aux_sym_2744 k O u i ∧ AuxNs2909 O (u i)) ∧
        ((∃ ν, O ∈ aux_sym_867 ν) ∨ (∃ ν, O ∈ aux_sym_8344 ν) ∨ (¬ (∀ i, y i ∈ O) ∧ μ O ≠ 0))} | p O}.Finite := by
    intro p h1 h2
    refine ((finite_iUnion h1).union ((finite_iUnion h2).union aux_sym_1032.2.2)).subset ?_
    rintro O ⟨⟨-, ⟨ν, h⟩ | ⟨ν, h⟩ | h⟩, hp⟩
    · exact Or.inl (mem_iUnion.2 ⟨ν, h, hp⟩)
    · exact Or.inr (Or.inl (mem_iUnion.2 ⟨ν, h, hp⟩))
    · exact Or.inr (Or.inr h)
  have kf : ∀ (A : Subalgebra k E) (𝓛 : Set (ValuationSubring E)), AuxStruct76 A 𝓛 → A.FG → IsFractionRing A E →
      {O ∈ 𝓛 | ¬ ∀ j, AuxNs5301 (D j) O univ}.Finite := fun A 𝓛 c fg fr =>
    (finite_iUnion fun j => c.mem_of_derivation_subalgebra_lem fg fr (D j)).subset fun O hO => by
      obtain ⟨j, hj⟩ := not_forall.1 hO.2
      exact mem_iUnion.2 ⟨j, hO.1, hj⟩
  refine ⟨_, fun O hO => hO.1, fun f => h_step_43106 _ (fun ν => (h_step_32148 ν).fin f) fun ν => (h_step_27821 ν).fin f,
    h_step_43106 _ (fun ν => kf _ _ (h_step_32148 ν) (hA ν).1 (aux_sym_5055 ν)) fun ν => kf _ _ (h_step_27821 ν) (hB ν).1 (aux_sym_10569 ν), fun M g H => ?_⟩
  have one : ∀ (O : ValuationSubring E) (π : E), (∀ i, y i ∈ O) → g * π ^ (M - M ⌈/⌉ μ O) = g := fun O π h => by
    rw [aux_sym_1032.2.1 O h, ceilDiv_one, Nat.sub_self, pow_zero, mul_one]
  have h_step_49215 : ∀ O, aux_sym_10287 k O → ∀ π, AuxNs2909 O π → aux_sym_6738 D O M (g * π ^ M) 1 := by
    intro O hO π hπ
    obtain ⟨ν, sub, -, dt⟩ := aux_sym_519 O hO.2
    have e1 : (Matrix.of fun b i => D₂ ν b (z₂ ν i) / z₂ ν i).det = (∏ i, z₂ ν i)⁻¹ * aux_sym_7980 (D₂ ν) (z₂ ν) := by
      rw [aux_sym_7980, ← Finset.prod_inv_distrib, ← Matrix.det_mul_row]
      exact congrArg _ (Matrix.ext fun b i => div_eq_inv_mul _ _)
    rw [e1, aux_sym_1457 F, map_mul, map_inv₀] at dt
    have e2 : O.valuation (aux_sym_7980 (D₂ ν) z * aux_sym_7980 D (z₂ ν)) = O.valuation (∏ i, z₂ ν i) := by
      rw [eq_inv_of_mul_eq_one_right dt, inv_inv]
    have aux_sym_7858 : aux_sym_7980 (D₂ ν) z * aux_sym_7980 D (z₂ ν) ≠ 0 := fun h => by rw [h, map_zero, mul_zero] at dt; exact zero_ne_one dt
    have hq : g * aux_sym_7980 (D₂ ν) z ^ M ∈ O := by
      refine aux_decl_349 o.aux_sym_9242 F (h_step_27821 ν) (D₂ ν) (fun b => ((hB ν).2.2.2.2 b).1) (left_ne_zero_of_mul aux_sym_7858) _ (fun O' h' u i h1 h2 => ?_) O sub
      have aux_sym_4428 := fun b => (h_step_27821 ν).keep _ ((hB ν).2.2.2.2 b).1 O' h'
      have h3 := H O' ⟨⟨u, i, h1, h2⟩, Or.inr (Or.inl ⟨ν, h'⟩)⟩ (u i) h2
      obtain ⟨aux_sym_8177, aux_sym_6682⟩ := (h_step_27821 ν).aux_sym_8177 O' h'
      by_cases hy : ∀ i, y i ∈ O'
      · rw [one O' _ hy] at h3
        exact aux_decl_305 F _ O' aux_sym_4428 h3
      · obtain ⟨j, hj⟩ := not_forall.1 hy
        have h4 : O'.valuation (e ν) < 1 := by
          refine lt_of_le_of_ne ((O'.valuation_le_one_iff _).2 (aux_sym_6682 _ (hB ν).2.1)) fun h => hj ?_
          have h5 := (O'.valuation_le_one_iff _).2 (aux_sym_6682 _ ((hB ν).2.2.2.1 _ ⟨j, rfl⟩))
          rwa [map_mul, h, one_mul, O'.valuation_le_one_iff] at h5
        have aux_sym_10106 := ((o.aux_sym_9394 k E F.fg (Fin P) z D F O' aux_sym_8177).2.1 u i _ _ _ h1 h2).1 h3
        rw [one_mul] at aux_sym_10106
        have aux_sym_8300 := (o.aux_sym_1466 k E F.fg (Fin P) O' u i h1).2.1
        exact aux_lem_27811 F _ O' u (u i) h2.1 h2.2.1.le (le_of_derivation_lem_9 _ O' u (fun a b => aux_sym_4428 a _ (aux_sym_8300 b)) i _ fun a => h2.2.2 _
          (aux_decl_207 O' aux_sym_8177 _ (aux_sym_4428 a) (e ν) (hB ν).2.2.1 h4 (aux_sym_6682 _ ((hB ν).2.2.2.2 a).2) _ h2.2.1)) (Nat.sub_le _ _) aux_sym_10106
    rcases o.aux_sym_9242 k E F.fg (Fin P) z D F O hO with h | ⟨u, i, h1, h2⟩
    · rcases M with _ | M
      · rw [pow_zero] at hq ⊢
        exact aux_sym_7083.2 ((O.valuation_le_one_iff _).2 hq)
      · exact aux_lem_29541 h M _
    · obtain ⟨⟨D', F', -⟩, -⟩ := o.aux_sym_7649 k E F.fg (Fin P) u h1.1
      obtain ⟨-, aux_sym_8300, -, -, h3, -⟩ := o.aux_sym_1466 k E F.fg (Fin P) O u i h1
      have h4 := (h3 D' F' (z₂ ν)).1
      rw [aux_sym_1457 F' D] at e2 aux_sym_7858
      have aux_sym_3336 : 0 < O.valuation (aux_sym_7980 D' (z₂ ν)) := O.valuation.pos_iff.2 (right_ne_zero_of_mul (right_ne_zero_of_mul aux_sym_7858))
      rw [← map_prod, ← e2, map_mul, map_mul, map_mul, ← mul_assoc, mul_comm, mul_le_mul_iff_left₀ aux_sym_3336] at h4
      refine ⟨u, aux_sym_8300, ?_⟩
      have h5 := (O.valuation_le_one_iff _).2 hq
      rw [map_mul, map_pow] at h5 ⊢
      calc O.valuation g * O.valuation π ^ M ≤ O.valuation g * (O.valuation (aux_sym_7980 (D₂ ν) z) * O.valuation (aux_sym_7980 D u)) ^ M :=
            mul_le_mul' le_rfl (pow_le_pow_left' ((h2.2.2 π hπ.2.1).trans h4) M)
        _ = O.valuation g * O.valuation (aux_sym_7980 (D₂ ν) z) ^ M * O.valuation (aux_sym_7980 D u) ^ M := by rw [mul_pow, mul_assoc]
        _ ≤ 1 * O.valuation (aux_sym_7980 D u) ^ M := mul_le_mul' h5 le_rfl
  intro O hO π hπ
  by_cases hy : ∀ i, y i ∈ O
  · rw [one O π hy]
    obtain ⟨ν, sub⟩ := aux_sym_10311 O hO.2 (range_subset_iff.2 hy)
    obtain ⟨-, aux_sym_10926, F', hz⟩ := hA ν
    have e1 : aux_sym_7980 (D₁ ν) z * aux_sym_7980 D (z₁ ν) = 1 := by
      rw [← aux_sym_1457 F, aux_sym_7980, ← Matrix.det_one (n := Fin P)]
      exact congrArg _ (Matrix.ext fun a b => by rw [Matrix.of_apply, F'.dual, Matrix.one_apply])
    have hq : g * aux_sym_7980 (D₁ ν) z ^ M ∈ O := by
      refine aux_decl_349 o.aux_sym_9242 F (h_step_32148 ν) (D₁ ν) (fun b => (hz b).2.2) (left_ne_zero_of_mul_eq_one e1) _ (fun O' h' u i h1 h2 => ?_) O
        fun a ha => sub ha
      have h3 := H O' ⟨⟨u, i, h1, h2⟩, Or.inl ⟨ν, h'⟩⟩ (u i) h2
      rw [one O' _ fun j => ((h_step_32148 ν).aux_sym_8177 O' h').2 _ (aux_sym_10926 ⟨j, rfl⟩)] at h3
      exact aux_decl_305 F _ O' (fun b => (h_step_32148 ν).keep _ (hz b).2.2 O' h') h3
    refine ⟨z₁ ν, fun i => sub (hz i).1, ?_⟩
    have e2 : g = g * aux_sym_7980 (D₁ ν) z ^ M * aux_sym_7980 D (z₁ ν) ^ M := by rw [mul_assoc, ← mul_pow, e1, one_pow, mul_one]
    calc O.valuation g = O.valuation (g * aux_sym_7980 (D₁ ν) z ^ M) * O.valuation (aux_sym_7980 D (z₁ ν)) ^ M := by rw [← map_pow, ← map_mul, ← e2]
      _ ≤ _ := mul_le_mul' ((O.valuation_le_one_iff _).2 hq) le_rfl
  · by_cases hμ : μ O = 0
    · have := h_step_49215 O hO π hπ
      simpa [hμ] using this
    · rcases o.aux_sym_9242 k E F.fg (Fin P) z D F O hO with h | h
      · rcases M with _ | M
        · simpa using h_step_49215 O hO π hπ
        · exact aux_lem_29541 h M _
      · exact H O ⟨h, Or.inr (Or.inr ⟨hy, hμ⟩)⟩ π hπ

end aux_sym_7646.K.aux_sym_10825
