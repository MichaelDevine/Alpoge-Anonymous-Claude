import Proofs.CoreArithmetic.KCoreArithmeticStruct478
import Proofs.ArtinGalois.UniformBoundsSubmodule248
set_option autoImplicit false

namespace ProjectiveVarieties.K.CoreArithmeticNs3954
open Matrix IntermediateField Set UniformBounds MatrixLinearNs2160.MatrixLinearNs718.J

variable {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}

theorem mvpoly_poly_exists_lem_126 (A : Subalgebra k E) (e : E) (eA : e ∈ A) (e0 : e ≠ 0) (T : Set E) (hT : ∀ t ∈ T, e * t ∈ A) (top : adjoin k T = ⊤) :
    IsFractionRing A E := by
  have h : ∀ x ∈ adjoin k T, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b := by
    intro x hx
    induction hx using adjoin_induction with
    | mem t ht => exact ⟨e * t, hT t ht, e, eA, e0, (mul_div_cancel_left₀ t e0).symm⟩
    | algebraMap c => exact ⟨_, A.algebraMap_mem c, 1, A.one_mem, one_ne_zero, (div_one _).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, matrix_linear_eq_lem_4104, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', h_lt_hyp_748, rfl⟩ := hy
      exact ⟨_, add_mem (mul_mem ha hb') (mul_mem hb ha'), _, mul_mem hb hb', mul_ne_zero matrix_linear_eq_lem_4104 h_lt_hyp_748, div_add_div _ _ matrix_linear_eq_lem_4104 h_lt_hyp_748⟩
    | inv x _ hx =>
      obtain ⟨a, ha, b, hb, matrix_linear_eq_lem_4104, rfl⟩ := hx
      by_cases a0 : a = 0
      · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by simp [a0]⟩
      · exact ⟨b, hb, a, ha, a0, inv_div _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, matrix_linear_eq_lem_4104, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', h_lt_hyp_748, rfl⟩ := hy
      exact ⟨_, mul_mem ha ha', _, mul_mem hb hb', mul_ne_zero matrix_linear_eq_lem_4104 h_lt_hyp_748, div_mul_div_comm _ _ _ _⟩
  refine IsFractionRing.of_field A E fun x => ?_
  obtain ⟨a, ha, b, hb, -, rfl⟩ := h x (top ▸ mem_top)
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

structure CoreArithmeticNs812 (A : Subalgebra k E) (𝓛 : Set (ValuationSubring E)) : Prop where
  IsConvexMeasureLePred102 : ∀ O ∈ 𝓛, MatrixLinearRingNs4 k O ∧ ∀ a ∈ A, a ∈ O
  fin : ∀ f, {O ∈ 𝓛 | f ∉ O}.Finite
  keep : ∀ δ : Derivation k E E, (∀ a ∈ A, δ a ∈ A) → ∀ O ∈ 𝓛, ∀ a ∈ O, δ a ∈ O
  matrix_linear_eq_zero_lem_1486 : ∀ q, (∀ O ∈ 𝓛, q ∈ O) → ∀ O : ValuationSubring E, (∀ a ∈ A, a ∈ O) → q ∈ O

theorem CoreArithmeticNs812.abs_mem_lem_42 {A : Subalgebra k E} {𝓛 : Set (ValuationSubring E)} (h : CoreArithmeticNs812 A 𝓛) (fg : A.FG) (fr : IsFractionRing A E)
    (δ : Derivation k E E) : {O ∈ 𝓛 | ¬ WittSubspacePointsNs4 δ O univ}.Finite := by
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
    | mul x y IsMatrixLinearLePred76 my hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem (hs ▸ IsMatrixLinearLePred76) hy) (mul_mem (hs ▸ my) hx)
  refine (h.fin ((c : A) : E)⁻¹).subset fun O hO => ⟨hO.1, fun hi => hO.2 fun a _ ha => ?_⟩
  have h2 := mul_mem hi (h.keep _ h1 O hO.1 a ha)
  rwa [Derivation.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ c0] at h2

theorem matrix_eq_lem_354 (D : Fin n → Derivation k E E) (O : ValuationSubring E) (u : Fin n → E) (h : ∀ a b, D a (u b) ∈ O) :
    O.valuation (IsDerivExistsPred14 D u) ≤ 1 :=
  matrix_det_le_of_prod_lem u fun _ => Finset.prod_le_one' fun _ _ => (O.valuation_le_one_iff _).2 (h _ _)

theorem val_le_lem_28 (D : Fin n → Derivation k E E) (O : ValuationSubring E) (u : Fin n → E) (h : ∀ a b, D a (u b) ∈ O) (i : Fin n)
    (γ : O.ValueGroup) (hi : ∀ a, O.valuation (D a (u i)) ≤ γ) : O.valuation (IsDerivExistsPred14 D u) ≤ γ :=
  matrix_det_le_of_prod_lem u fun τ => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact (mul_le_of_le_one_right' (Finset.prod_le_one' fun _ _ => (O.valuation_le_one_iff _).2 (h _ _))).trans (hi _)

theorem tangent_2 [CharZero k] (O : ValuationSubring E) (hO : MatrixLinearRingNs4 k O) (δ : Derivation k E E) (hδ : ∀ a ∈ O, δ a ∈ O) (e : E) (e0 : e ≠ 0)
    (e1 : O.valuation e < 1) (he : δ e / e ∈ O) (x : E) (hx : O.valuation x < 1) : O.valuation (δ x) < 1 := by
  have := hO.1
  have := submoduleDef_248 k E
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible O
  have matrix_linear_le_lem_604 : e ∈ O := (O.valuation_le_one_iff e).1 e1.le
  have val_mem_fld : x ∈ O := (O.valuation_le_one_iff x).1 hx.le
  have p1 : O.valuation (p : E) < 1 := (O.valuation_lt_one_iff p).1 (by
    rw [hp.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self p)
  have p0 : (p : E) ≠ 0 := fun h => hp.ne_zero (Subtype.ext h)
  obtain ⟨a, ε, hε⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := (⟨e, matrix_linear_le_lem_604⟩ : O)) (fun h => e0 (congrArg Subtype.val h)) hp
  have h1 : e = ((ε : O) : E) * (p : E) ^ a := congrArg Subtype.val hε
  have h2 : ((ε : O) : E) * ((ε⁻¹ : Oˣ) : O) = 1 := congrArg Subtype.val ε.mul_inv
  have ε0 : ((ε : O) : E) ≠ 0 := left_ne_zero_of_mul_eq_one h2
  have h3 : ((ε : O) : E)⁻¹ ∈ O := by rw [inv_eq_of_mul_eq_one_right h2]; exact Subtype.prop _
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := by
    rcases a with _ | b
    · rw [h1, pow_zero, mul_one, O.valuation_unit] at e1
      exact absurd e1 (lt_irrefl _)
    · exact ⟨b, rfl⟩
  have matrix_linear_eq_lem_4104 : ((b : E) + 1) ≠ 0 := Nat.cast_add_one_ne_zero b
  have h4 : ((b : E) + 1)⁻¹ ∈ O := by simpa using hO.2 ((b : k) + 1)⁻¹
  have h5 : δ p = p * (((b : E) + 1)⁻¹ * (δ e / e - δ ((ε : O) : E) * ((ε : O) : E)⁻¹)) := by
    rw [h1, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have core_arithmetic_eq_lem_23628 := mul_mem h4 (sub_mem he (mul_mem (hδ _ (ε : O).2) h3))
  generalize ((b : E) + 1)⁻¹ * (δ e / e - δ ((ε : O) : E) * ((ε : O) : E)⁻¹) = r at h5 core_arithmetic_eq_lem_23628
  have h7 : (⟨x, val_mem_fld⟩ : O) ∈ Ideal.span {p} := hp.maximalIdeal_eq ▸ (O.valuation_lt_one_iff ⟨x, val_mem_fld⟩).2 hx
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h7
  have h_dvd_hyp_98 : x = (p : E) * c := congrArg Subtype.val hc
  have h_eq_hyp_32 : δ x = p * (δ c + c * r) := by rw [h_dvd_hyp_98, Derivation.leibniz, h5, smul_eq_mul, smul_eq_mul]; ring
  rw [h_eq_hyp_32, map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (add_mem (hδ _ c.2) (mul_mem c.2 core_arithmetic_eq_lem_23628)))).trans_lt p1

variable [CharZero k] {z : Fin n → E} {D : Fin n → Derivation k E E}

theorem mvpoly_poly_deriv_eq_lem_24 (F : ArtinGaloisNs1316 z D) (D' : Fin n → Derivation k E E) (u : Fin n → E) : IsDerivExistsPred14 D' u = IsDerivExistsPred14 D' z * IsDerivExistsPred14 D u := by
  have := F.sum_exists_lem_6
  exact matrix_det_eq_lem_118 F.dual (AlgHom.id k E) D' u

theorem matrixDef_8 (F : ArtinGaloisNs1316 z D) (D' : Fin n → Derivation k E E) (O : ValuationSubring E) (h : ∀ b, ∀ a ∈ O, D' b a ∈ O) {M : ℕ} {g : E}
    (hg : ArtinGaloisNs1958 D O M g 1) : g * IsDerivExistsPred14 D' z ^ M ∈ O := by
  obtain ⟨u, hu, h1⟩ := hg
  have h2 := matrix_eq_lem_354 D' O u fun a b => h a _ (hu b)
  rw [mvpoly_poly_deriv_eq_lem_24 F, map_mul] at h2
  rw [← O.valuation_le_one_iff, map_mul, map_pow]
  rw [one_mul] at h1
  refine (mul_le_mul' h1 le_rfl).trans ?_
  rw [← mul_pow, mul_comm]
  exact pow_le_one' h2 M

theorem log_sum_prod_le_lem_2 (F : ArtinGaloisNs1316 z D) (D' : Fin n → Derivation k E E) (O : ValuationSubring E) (u : Fin n → E) (π : E) (h_eq_hyp_8246 : π ≠ 0)
    (h_step_hyp_35446 : O.valuation π ≤ 1) (h : O.valuation (IsDerivExistsPred14 D' u) ≤ O.valuation π) {M s : ℕ} (hs : s ≤ M) {g : E}
    (hg : O.valuation (g * π ^ s) ≤ O.valuation (IsDerivExistsPred14 D u) ^ M) : g * IsDerivExistsPred14 D' z ^ M ∈ O := by
  have p0 : 0 < O.valuation π ^ M := pow_pos (O.valuation.pos_iff.2 h_eq_hyp_8246) M
  rw [mvpoly_poly_deriv_eq_lem_24 F, map_mul] at h
  rw [map_mul, map_pow] at hg
  rw [← O.valuation_le_one_iff, map_mul, map_pow, ← mul_le_mul_iff_left₀ p0, one_mul]
  calc O.valuation g * O.valuation (IsDerivExistsPred14 D' z) ^ M * O.valuation π ^ M
      = O.valuation (IsDerivExistsPred14 D' z) ^ M * (O.valuation g * O.valuation π ^ M) := by rw [mul_comm (O.valuation g), mul_assoc]
    _ ≤ O.valuation (IsDerivExistsPred14 D' z) ^ M * O.valuation (IsDerivExistsPred14 D u) ^ M :=
        mul_le_mul' le_rfl ((mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' h_step_hyp_35446 hs)).trans hg)
    _ ≤ O.valuation π ^ M := by rw [← mul_pow]; exact pow_le_pow_left' h M

theorem coeffSumDef_2 (val_iff_lem_404 : IsMatrixLinearExistsPred654) (F : ArtinGaloisNs1316 z D) {A : Subalgebra k E} {𝓛 : Set (ValuationSubring E)} (c : CoreArithmeticNs812 A 𝓛) (D' : Fin n → Derivation k E E)
    (hD : ∀ b, ∀ a ∈ A, D' b a ∈ A) (polynomial_rings_lt_lem_158 : IsDerivExistsPred14 D' z ≠ 0) (q : E)
    (hq : ∀ O ∈ 𝓛, ∀ (u : Fin n → E) i, IsMvpolyPolyValNeZeroPred k O u i → MatrixLinearNs1134 O (u i) → q ∈ O) (O : ValuationSubring E) (hO : ∀ a ∈ A, a ∈ O) : q ∈ O := by
  refine c.matrix_linear_eq_zero_lem_1486 q (fun O' h' => ?_) O hO
  rcases val_iff_lem_404 k E F.fg (Fin n) z D F O' (c.IsConvexMeasureLePred102 O' h').1 with h | ⟨u, i, h1, h2⟩
  · have := matrixDef_8 F D' O' (fun b => c.keep _ (hD b) O' h') (h (q / IsDerivExistsPred14 D' z))
    rwa [pow_one, div_mul_cancel₀ _ polynomial_rings_lt_lem_158] at this
  · exact hq O' h' u i h1 h2

omit [CharZero k] in
theorem artin_galois_exists_lem_926 {O : ValuationSubring E} (h : ∀ a, ArtinGaloisNs1958 D O 1 a 1) (M : ℕ) (g : E) : ArtinGaloisNs1958 D O (M + 1) g 1 := by
  simpa using ((h 1).pow M).mul (h g)

theorem ideal_exists_of_prime_lem (o : CoreArithmeticStruct478) (ex : ∀ A : Subalgebra k E, A.FG → IsFractionRing A E → ∃ 𝓛, CoreArithmeticNs812 A 𝓛) {q : ℕ} (y : Fin q → E)
    (μ : ValuationSubring E → ℕ) (F : ArtinGaloisNs1316 z D) (abelian_heights_le_lem_94 : IsAbsNeZeroPred10 k y μ) : ∃ 𝒜, IsAbsExistsPred288 D μ 𝒜 := by
  obtain ⟨q₁, P, A, z₁, D₁, hA, coreArithmeticDef_2748⟩ := o.val_fld_6236 k E (range y) (finite_range y) abelian_heights_le_lem_94.1
  obtain ⟨q₂, B, e, D₂, z₂, hB, artinGaloisDef_92⟩ := o.val_fld_5226 k E n z (range y) F.fg F.tb (finite_range y)
  obtain rfl : P = n := by
    obtain ⟨ν, -⟩ := coreArithmeticDef_2748 ⊤ (fun _ => trivial) fun _ _ => trivial
    have := (hA ν).2.2.1.tb.cardinalMk_eq_trdeg.trans F.tb.cardinalMk_eq_trdeg.symm
    simpa using this
  have coreArithmeticDef_1330 : ∀ ν, IsFractionRing (A ν) E := fun ν =>
    mvpoly_poly_exists_lem_126 (A ν) 1 (one_mem _) one_ne_zero _ (fun t ht => by rw [one_mul]; exact (hA ν).2.1 ht) abelian_heights_le_lem_94.1
  have schemesCurvesDef_832 : ∀ ν, IsFractionRing (B ν) E := fun ν => mvpoly_poly_exists_lem_126 (B ν) (e ν) (hB ν).2.1 (hB ν).2.2.1 _ (hB ν).2.2.2.1 abelian_heights_le_lem_94.1
  choose MatrixLinearNs260 h_step_hyp_36432 using fun ν => ex (A ν) (hA ν).1 (coreArithmeticDef_1330 ν)
  choose IdealPrimeStruct52 h_log_hyp_276 using fun ν => ex (B ν) (hB ν).1 (schemesCurvesDef_832 ν)
  have h_step_hyp_48704 : ∀ p : ValuationSubring E → Prop, (∀ ν, {O ∈ MatrixLinearNs260 ν | p O}.Finite) → (∀ ν, {O ∈ IdealPrimeStruct52 ν | p O}.Finite) →
      {O ∈ {O : ValuationSubring E | (∃ (u : Fin P → E) (i : Fin P), IsMvpolyPolyValNeZeroPred k O u i ∧ MatrixLinearNs1134 O (u i)) ∧
        ((∃ ν, O ∈ MatrixLinearNs260 ν) ∨ (∃ ν, O ∈ IdealPrimeStruct52 ν) ∨ (¬ (∀ i, y i ∈ O) ∧ μ O ≠ 0))} | p O}.Finite := by
    intro p h1 h2
    refine ((finite_iUnion h1).union ((finite_iUnion h2).union abelian_heights_le_lem_94.2.2)).subset ?_
    rintro O ⟨⟨-, ⟨ν, h⟩ | ⟨ν, h⟩ | h⟩, hp⟩
    · exact Or.inl (mem_iUnion.2 ⟨ν, h, hp⟩)
    · exact Or.inr (Or.inl (mem_iUnion.2 ⟨ν, h, hp⟩))
    · exact Or.inr (Or.inr h)
  have kf : ∀ (A : Subalgebra k E) (𝓛 : Set (ValuationSubring E)), CoreArithmeticNs812 A 𝓛 → A.FG → IsFractionRing A E →
      {O ∈ 𝓛 | ¬ ∀ j, WittSubspacePointsNs4 (D j) O univ}.Finite := fun A 𝓛 c fg fr =>
    (finite_iUnion fun j => c.abs_mem_lem_42 fg fr (D j)).subset fun O hO => by
      obtain ⟨j, hj⟩ := not_forall.1 hO.2
      exact mem_iUnion.2 ⟨j, hO.1, hj⟩
  refine ⟨_, fun O hO => hO.1, fun f => h_step_hyp_48704 _ (fun ν => (h_step_hyp_36432 ν).fin f) fun ν => (h_log_hyp_276 ν).fin f,
    h_step_hyp_48704 _ (fun ν => kf _ _ (h_step_hyp_36432 ν) (hA ν).1 (coreArithmeticDef_1330 ν)) fun ν => kf _ _ (h_log_hyp_276 ν) (hB ν).1 (schemesCurvesDef_832 ν), fun M g H => ?_⟩
  have one : ∀ (O : ValuationSubring E) (π : E), (∀ i, y i ∈ O) → g * π ^ (M - M ⌈/⌉ μ O) = g := fun O π h => by
    rw [abelian_heights_le_lem_94.2.1 O h, ceilDiv_one, Nat.sub_self, pow_zero, mul_one]
  have h_step_hyp_55590 : ∀ O, MatrixLinearRingNs4 k O → ∀ π, MatrixLinearNs1134 O π → ArtinGaloisNs1958 D O M (g * π ^ M) 1 := by
    intro O hO π hπ
    obtain ⟨ν, sub, -, dt⟩ := artinGaloisDef_92 O hO.2
    have e1 : (Matrix.of fun b i => D₂ ν b (z₂ ν i) / z₂ ν i).det = (∏ i, z₂ ν i)⁻¹ * IsDerivExistsPred14 (D₂ ν) (z₂ ν) := by
      rw [IsDerivExistsPred14, ← Finset.prod_inv_distrib, ← Matrix.det_mul_row]
      exact congrArg _ (Matrix.ext fun b i => div_eq_inv_mul _ _)
    rw [e1, mvpoly_poly_deriv_eq_lem_24 F, map_mul, map_inv₀] at dt
    have e2 : O.valuation (IsDerivExistsPred14 (D₂ ν) z * IsDerivExistsPred14 D (z₂ ν)) = O.valuation (∏ i, z₂ ν i) := by
      rw [eq_inv_of_mul_eq_one_right dt, inv_inv]
    have matrix_linear_eq_lem_9940 : IsDerivExistsPred14 (D₂ ν) z * IsDerivExistsPred14 D (z₂ ν) ≠ 0 := fun h => by rw [h, map_zero, mul_zero] at dt; exact zero_ne_one dt
    have hq : g * IsDerivExistsPred14 (D₂ ν) z ^ M ∈ O := by
      refine coeffSumDef_2 o.val_iff_lem_404 F (h_log_hyp_276 ν) (D₂ ν) (fun b => ((hB ν).2.2.2.2 b).1) (left_ne_zero_of_mul matrix_linear_eq_lem_9940) _ (fun O' h' u i h1 h2 => ?_) O sub
      have abs_ne_zero_lem_140 := fun b => (h_log_hyp_276 ν).keep _ ((hB ν).2.2.2.2 b).1 O' h'
      have h3 := H O' ⟨⟨u, i, h1, h2⟩, Or.inr (Or.inl ⟨ν, h'⟩)⟩ (u i) h2
      obtain ⟨IsConvexMeasureLePred102, artin_galois_le_lem_2234⟩ := (h_log_hyp_276 ν).IsConvexMeasureLePred102 O' h'
      by_cases hy : ∀ i, y i ∈ O'
      · rw [one O' _ hy] at h3
        exact matrixDef_8 F _ O' abs_ne_zero_lem_140 h3
      · obtain ⟨j, hj⟩ := not_forall.1 hy
        have h4 : O'.valuation (e ν) < 1 := by
          refine lt_of_le_of_ne ((O'.valuation_le_one_iff _).2 (artin_galois_le_lem_2234 _ (hB ν).2.1)) fun h => hj ?_
          have h5 := (O'.valuation_le_one_iff _).2 (artin_galois_le_lem_2234 _ ((hB ν).2.2.2.1 _ ⟨j, rfl⟩))
          rwa [map_mul, h, one_mul, O'.valuation_le_one_iff] at h5
        have core_arithmetic_eq_lem_23628 := ((o.val_exists_lem_172 k E F.fg (Fin P) z D F O' IsConvexMeasureLePred102).2.1 u i _ _ _ h1 h2).1 h3
        rw [one_mul] at core_arithmetic_eq_lem_23628
        have artinGaloisDef_1218 := (o.val_abs_ne_zero_lem_4 k E F.fg (Fin P) O' u i h1).2.1
        exact log_sum_prod_le_lem_2 F _ O' u (u i) h2.1 h2.2.1.le (val_le_lem_28 _ O' u (fun a b => abs_ne_zero_lem_140 a _ (artinGaloisDef_1218 b)) i _ fun a => h2.2.2 _
          (tangent_2 O' IsConvexMeasureLePred102 _ (abs_ne_zero_lem_140 a) (e ν) (hB ν).2.2.1 h4 (artin_galois_le_lem_2234 _ ((hB ν).2.2.2.2 a).2) _ h2.2.1)) (Nat.sub_le _ _) core_arithmetic_eq_lem_23628
    rcases o.val_iff_lem_404 k E F.fg (Fin P) z D F O hO with h | ⟨u, i, h1, h2⟩
    · rcases M with _ | M
      · rw [pow_zero] at hq ⊢
        exact core_arithmetic_eq_zero_lem_680.2 ((O.valuation_le_one_iff _).2 hq)
      · exact artin_galois_exists_lem_926 h M _
    · obtain ⟨⟨D', F', -⟩, -⟩ := o.matrixLinearDef_1116 k E F.fg (Fin P) u h1.1
      obtain ⟨-, artinGaloisDef_1218, -, -, h3, -⟩ := o.val_abs_ne_zero_lem_4 k E F.fg (Fin P) O u i h1
      have h4 := (h3 D' F' (z₂ ν)).1
      rw [mvpoly_poly_deriv_eq_lem_24 F' D] at e2 matrix_linear_eq_lem_9940
      have ideal_zmod_eventually_lem : 0 < O.valuation (IsDerivExistsPred14 D' (z₂ ν)) := O.valuation.pos_iff.2 (right_ne_zero_of_mul (right_ne_zero_of_mul matrix_linear_eq_lem_9940))
      rw [← map_prod, ← e2, map_mul, map_mul, map_mul, ← mul_assoc, mul_comm, mul_le_mul_iff_left₀ ideal_zmod_eventually_lem] at h4
      refine ⟨u, artinGaloisDef_1218, ?_⟩
      have h5 := (O.valuation_le_one_iff _).2 hq
      rw [map_mul, map_pow] at h5 ⊢
      calc O.valuation g * O.valuation π ^ M ≤ O.valuation g * (O.valuation (IsDerivExistsPred14 (D₂ ν) z) * O.valuation (IsDerivExistsPred14 D u)) ^ M :=
            mul_le_mul' le_rfl (pow_le_pow_left' ((h2.2.2 π hπ.2.1).trans h4) M)
        _ = O.valuation g * O.valuation (IsDerivExistsPred14 (D₂ ν) z) ^ M * O.valuation (IsDerivExistsPred14 D u) ^ M := by rw [mul_pow, mul_assoc]
        _ ≤ 1 * O.valuation (IsDerivExistsPred14 D u) ^ M := mul_le_mul' h5 le_rfl
  intro O hO π hπ
  by_cases hy : ∀ i, y i ∈ O
  · rw [one O π hy]
    obtain ⟨ν, sub⟩ := coreArithmeticDef_2748 O hO.2 (range_subset_iff.2 hy)
    obtain ⟨-, mvpolyPolyDef_1426, F', hz⟩ := hA ν
    have e1 : IsDerivExistsPred14 (D₁ ν) z * IsDerivExistsPred14 D (z₁ ν) = 1 := by
      rw [← mvpoly_poly_deriv_eq_lem_24 F, IsDerivExistsPred14, ← Matrix.det_one (n := Fin P)]
      exact congrArg _ (Matrix.ext fun a b => by rw [Matrix.of_apply, F'.dual, Matrix.one_apply])
    have hq : g * IsDerivExistsPred14 (D₁ ν) z ^ M ∈ O := by
      refine coeffSumDef_2 o.val_iff_lem_404 F (h_step_hyp_36432 ν) (D₁ ν) (fun b => (hz b).2.2) (left_ne_zero_of_mul_eq_one e1) _ (fun O' h' u i h1 h2 => ?_) O
        fun a ha => sub ha
      have h3 := H O' ⟨⟨u, i, h1, h2⟩, Or.inl ⟨ν, h'⟩⟩ (u i) h2
      rw [one O' _ fun j => ((h_step_hyp_36432 ν).IsConvexMeasureLePred102 O' h').2 _ (mvpolyPolyDef_1426 ⟨j, rfl⟩)] at h3
      exact matrixDef_8 F _ O' (fun b => (h_step_hyp_36432 ν).keep _ (hz b).2.2 O' h') h3
    refine ⟨z₁ ν, fun i => sub (hz i).1, ?_⟩
    have e2 : g = g * IsDerivExistsPred14 (D₁ ν) z ^ M * IsDerivExistsPred14 D (z₁ ν) ^ M := by rw [mul_assoc, ← mul_pow, e1, one_pow, mul_one]
    calc O.valuation g = O.valuation (g * IsDerivExistsPred14 (D₁ ν) z ^ M) * O.valuation (IsDerivExistsPred14 D (z₁ ν)) ^ M := by rw [← map_pow, ← map_mul, ← e2]
      _ ≤ _ := mul_le_mul' ((O.valuation_le_one_iff _).2 hq) le_rfl
  · by_cases hμ : μ O = 0
    · have := h_step_hyp_55590 O hO π hπ
      simpa [hμ] using this
    · rcases o.val_iff_lem_404 k E F.fg (Fin P) z D F O hO with h | h
      · rcases M with _ | M
        · simpa using h_step_hyp_55590 O hO π hπ
        · exact artin_galois_exists_lem_926 h M _
      · exact H O ⟨h, Or.inr (Or.inr ⟨hy, hμ⟩)⟩ π hπ

end ProjectiveVarieties.K.CoreArithmeticNs3954
