import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2438
open ArtinGaloisNs1868.V IsLocalRing

theorem core_arithmetic_ne_zero_lem_726 (h : ConvexMeasureNs280) {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]
    {A : Set (CoreArithmeticNs226 k F)} (hA : A.Finite) (M : ℤ) : ∃ (P : CoreArithmeticNs226 k F) (n : ℤ) (y : F), P ∉ A ∧ M ≤ n ∧ 0 < n ∧
      y ∈ matrixDef_200 (n • IsConvexMeasureExistsPred2 P) ∧ P.1 y = WithZero.exp n ∧ ∀ R ∈ A, R.1 y < 1 := by
  classical
  lift A to Finset (CoreArithmeticNs226 k F) using hA
  obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset A
  obtain ⟨n, h1, h2⟩ : ∃ n : ℤ, M ≤ n ∧ 2 * (genus k F : ℤ) + A.card + 1 ≤ n :=
    ⟨max _ _, le_max_left _ _, le_max_right _ _⟩
  set D : CoreArithmeticNs1746 k F := n • IsConvexMeasureExistsPred2 P - ∑ Q ∈ A, IsConvexMeasureExistsPred2 Q with hD
  have d : D.degree = n - A.card := by simp [hD]
  have d' : (D - IsConvexMeasureExistsPred2 P).degree = n - A.card - 1 := by simp [d]
  have e := (h k F).1 D (by omega)
  have e' := (h k F).1 (D - IsConvexMeasureExistsPred2 P) (by omega)
  obtain ⟨y, hy, ny⟩ : ∃ y ∈ matrixDef_200 D, y ∉ matrixDef_200 (D - IsConvexMeasureExistsPred2 P) := by
    by_contra! c
    have : tensorLiouvilleDef_12 D ≤ tensorLiouvilleDef_12 (D - IsConvexMeasureExistsPred2 P) := Submodule.finrank_mono c
    omega
  refine ⟨P, n, y, hP, h1, by omega, artin_galois_le_lem_3462 (sub_le_self _ (Finset.sum_nonneg fun _ _ => by simp)) hy, ?_,
    fun R hR => (artin_galois_iff_lem_392.1 hy R).trans_lt ?_⟩
  · rw [matrix_linear_eq_lem_12646 hy ny]; simp [hD, Finsupp.single_apply, hP]
  · have ne : P ≠ R := fun c => hP (c ▸ hR)
    have : D R = -1 := by simp [hD, Finsupp.single_apply, ne, Finset.mem_coe.1 hR]
    rw [this, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L]
  {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → CoreArithmeticNs226 K L}

open Classical in
theorem matrix_linear_le_lem_1032 (h : CoreArithmeticStruct72) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : ArtinGaloisNs3152 W f Q)
    (P : ∀ V : Comp2 L W, CoreArithmeticNs226 (ResidueField W) V.PolynomialRingsStruct14) (n : Comp2 L W → ℤ) (hn : ∀ V, 0 ≤ n V)
    (hP : ∀ V, (⟨V, P V⟩ : MatrixLinearNs118 L W) ∉ ν.N) (s : Finset (Comp2 L W)) (hs : ∀ V ∈ s, V ∈ tot_deg_sum_prod_exists_lem W f) :
    ∃ c : MatrixLinearNs1722 W f, 0 ≤ c.D ∧ ∀ V, c.E V = if V ∈ s then n V • IsConvexMeasureExistsPred2 (P V) else 0 := by
  obtain ⟨-, ⟨c₀, -⟩, add⟩ := h.sections K L W hW f ν.tr
  obtain ⟨-, -, -, hb, -⟩ := h.basic K L W hW
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨c, -, e, e'⟩ := add c₀ c₀ (-1)
    exact ⟨c, by simp [e], fun V => by simp [e']⟩
  | insert V s h_ne_hyp_412 ih =>
    obtain ⟨c, d, e⟩ := ih fun V' a => hs V' (Finset.mem_insert_of_mem a)
    obtain ⟨R, hR⟩ := (h.val_fld_2490 K L W hW f ν.tr _ (hb ⟨V, P V⟩).1 ((hb ⟨V, P V⟩).2 f).1).2.1
    obtain ⟨⟨c', d', e₁, e₂⟩, -⟩ :=
      (h.combinatorics_graph_eq_lem_462 K L W hW f m Q ν).2 ⟨V, P V⟩ (hs V (Finset.mem_insert_self _ _)) (hP V) R hR
    obtain ⟨c'', -, d'', e''⟩ := add c c' (n V)
    refine ⟨c'', ?_, fun V' => ?_⟩
    · rw [d'', d']; exact add_nonneg d (smul_nonneg (hn V) (by simp))
    · rw [e'', e]
      by_cases a : V' = V
      · subst a
        rw [ite_eq_right h_ne_hyp_412, ite_eq_left (Finset.mem_insert_self _ _), zero_add]; exact congrArg _ e₁
      · simp [e₂ V' a, a]

theorem convex_measure_prop_lem_20 (h : CoreArithmeticStruct72) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : ArtinGaloisNs3152 W f Q) {V₀ : Comp2 L W}
    (h₀ : V₀ ∈ tot_deg_sum_prod_exists_lem W f) (g₀ : V₀.g = 0)
    (self : ∀ b ∈ ν.N, ∀ b' ∈ ν.N, b.1 = V₀ → b'.1 = V₀ → b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f → b = b') :
    ∃ x, ¬ ConvexMeasureNs1152 K V₀.V x ∧ (∀ V ∈ tot_deg_sum_prod_exists_lem W f, V ≠ V₀ → ConvexMeasureNs1152 K V.V x) ∧
      ∀ U, WittSubspaceWeightNs2 W U → x ∈ core_arithmetic_eq_lem_236 W f U ∨ x⁻¹ ∈ core_arithmetic_eq_lem_236 W f U := by
  classical
  obtain ⟨_, _, hV, hb, -⟩ := h.basic K L W hW
  have fn : ∀ V : Comp2 L W, CoreArithmeticNs2252 (ResidueField W) V.PolynomialRingsStruct14 := fun V => (hV V).1
  have fin := (h.closure K L W hW f ν.tr).1.subset (Set.sdiff_subset (t := {V₀}))
  have coreArithmeticDef_1330 : ∀ V : Comp2 L W, {p : CoreArithmeticNs226 (ResidueField W) V.PolynomialRingsStruct14 | (⟨V, p⟩ : MatrixLinearNs118 L W) ∈ ν.N}.Finite := fun V =>
    Set.Finite.preimage (f := fun p : CoreArithmeticNs226 (ResidueField W) V.PolynomialRingsStruct14 => (⟨V, p⟩ : MatrixLinearNs118 L W)) (s := ↑ν.N)
      (fun p _ q _ e => by cases e; rfl) ν.N.finite_toSet
  choose P n y hP h1 h2 hy ex z using fun V : Comp2 L W =>
    core_arithmetic_ne_zero_lem_726 h.IsAbsExistsPred204 (k := ResidueField W) (F := V.PolynomialRingsStruct14) (coreArithmeticDef_1330 V) (2 * V.g - 1 + ν.convexMeasureDef_14 V)
  obtain ⟨c, d, e⟩ :=
    matrix_linear_le_lem_1032 h hW ν P n (fun V => (h2 V).le) hP fin.toFinset fun V a => (fin.mem_toFinset.1 a).1
  have e₀ : c.E V₀ = 0 := by simp [e]
  have e₁ : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, V ≠ V₀ → c.E V = n V • IsConvexMeasureExistsPred2 (P V) := fun V a b => by simp [e, a, b]
  have absMeasurableDef : ∀ b : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f → b.2.1 (b.1.zmodZmodDef (c.t (b.core_arithmetic_eq_lem_236 f))) = WithZero.exp (c.E b.1 b.2) :=
    fun b a => by rw [c.closed b a]; exact b.2.sum_eq_zero_lem_206 (b.1.val_iff_lem_198.2 (c.unit b a))
  have e₂ : ∀ b : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f → b.1 = V₀ ∨ b.2 ≠ P b.1 → c.E b.1 b.2 = 0 := fun ⟨V, p⟩ a o => by
    by_cases a' : V = V₀
    · subst a'; simp [e₀]
    · simp [e₁ V a a', (o.resolve_left a').symm]
  have node : ∀ b ∈ ν.N, b.2.ev ((if b.1 = V₀ then 0 else y b.1) / b.1.zmodZmodDef (c.t (b.core_arithmetic_eq_lem_236 f))) = 0 := fun b a => by
    refine b.2.mvpoly_poly_eq_lem_994 ?_
    rw [map_zero, sub_zero, map_div₀, absMeasurableDef b (ν.on b a), e₂ b (ν.on b a) (.inr fun q => hP b.1 (q ▸ a)),
      WithZero.exp_zero, div_one]
    split_ifs
    · simp
    · exact z b.1 b.2 a
  obtain ⟨x, wittDef_66, hx⟩ := h.lift K L W hW f m Q ν c {V₀} (by simp [g₀, e₀]) self
    (fun V a b => by simpa [e₁ V a b] using h1 V) (fun V => if V = V₀ then 0 else y V) ⟨fun V a => by
      beta_reduce
      split_ifs with b
      · exact zero_mem _
      · exact e₁ V a b ▸ hy V, fun b b' a a' l => by
      by_cases q : b = b'
      · subst q; rfl
      · have two := (h.exact K L W hW f m Q ν).2.1
        exact (node b (two b b' a a' l q).1).trans (node b' (two b' b a' a l.symm (Ne.symm q)).1).symm⟩
  refine ⟨x, fun a => ?_, fun V a b => ((hV V).2.2.1 x).2 ?_, fun U hU => ?_⟩
  · have := ((hV V₀).2.2.1 x).1 a
    rw [(hx V₀ h₀).2, ite_eq_left rfl] at this
    exact this isAlgebraic_zero
  · rw [(hx V a).2, ite_eq_right b]
    refine artin_galois_eq_lem_4078 (P V) (fun q => by simpa [q] using (ex V).symm) ?_
    rw [ex, ← WithZero.exp_zero, Ne, WithZero.exp_inj]; exact (h2 V).ne'
  by_cases mv : ConvexMeasureNs1152 K U f
  · rw [(h.val_fld_5898 K L W hW f ν.tr U hU).2.2.2.2.2.1 mv]; exact U.mem_or_inv_mem x
  obtain ⟨b, coreArithmeticDef_2492, l⟩ := (h.val_fld_2490 K L W hW f ν.tr U hU mv).1
  rw [← l]
  obtain ⟨t0, sec⟩ := (h.sections K L W hW f ν.tr).1 c
  obtain ⟨-, -, le, inv, -⟩ := h.val_fld_5898 K L W hW f ν.tr _ (hb b).1
  have t0 : c.t (b.core_arithmetic_eq_lem_236 f) ≠ 0 := t0 _ (hb b).1 ((hb b).2 f).1
  have a₁ : x / c.t (b.core_arithmetic_eq_lem_236 f) ∈ b.core_arithmetic_eq_lem_236 f := (sec x wittDef_66 fun V a => (hx V a).1).1 _ (hb b).1 ((hb b).2 f).1
  have a₂ : 1 / c.t (b.core_arithmetic_eq_lem_236 f) ∈ b.core_arithmetic_eq_lem_236 f := (sec 1 (artin_galois_le_lem_3462 d (artin_galois_iff_lem_392.2 fun _ => by simp)) fun V _ => one_mem _).1 _
    (hb b).1 ((hb b).2 f).1
  have unit : ∀ w ∈ b.1.V, w / c.t (b.core_arithmetic_eq_lem_236 f) ∈ b.core_arithmetic_eq_lem_236 f → b.2.1 (b.1.zmodZmodDef w) = WithZero.exp (c.E b.1 b.2) →
      (w / c.t (b.core_arithmetic_eq_lem_236 f))⁻¹ ∈ b.core_arithmetic_eq_lem_236 f := fun w a a' q => by
    refine inv _ a' (((b.ring.valuation_le_one_iff _).2 (le a')).antisymm (not_lt.1 fun s => ?_))
    have := (((hb b).2 _).2.2.1 s).2
    rw [b.1.core_arithmetic_eq_lem_23342 a (c.unit b coreArithmeticDef_2492), map_div₀, q, absMeasurableDef b coreArithmeticDef_2492, div_self (by simp)] at this
    exact lt_irrefl _ this
  by_cases o : b.1 = V₀ ∨ b.2 ≠ P b.1
  · have := mul_mem a₁ (unit 1 (one_mem _) a₂ (by rw [e₂ b coreArithmeticDef_2492 o, b.1.ideal_iff_lem_106]; simp))
    exact .inl (by simpa [t0] using this)
  · push Not at o
    have := mul_mem a₂ (unit x (hx _ coreArithmeticDef_2492).1 a₁ (by rw [(hx _ coreArithmeticDef_2492).2, ite_eq_right o.1, e₁ _ coreArithmeticDef_2492 o.1, o.2, ex]; simp))
    exact .inr (by simpa [t0, div_eq_mul_inv] using this)

theorem norm_exists_of_finrank_lem (h : CoreArithmeticStruct72) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : ArtinGaloisNs3152 W f Q) {V₀ V₁ : Comp2 L W}
    (h₀ : V₀ ∈ tot_deg_sum_prod_exists_lem W f) (h₁ : V₁ ∈ tot_deg_sum_prod_exists_lem W f) (ne : V₁ ≠ V₀) (g₀ : V₀.g = 0)
    (self : ∀ b ∈ ν.N, ∀ b' ∈ ν.N, b.1 = V₀ → b'.1 = V₀ → b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f → b = b') :
    ∃ x, Transcendental K x ∧ tot_deg_sum_prod_exists_lem W x = tot_deg_sum_prod_exists_lem W f \ {V₀} ∧
      (∀ b b' : MatrixLinearNs118 L W, b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f → b.core_arithmetic_eq_lem_236 x = b'.core_arithmetic_eq_lem_236 x) ∧
      (∀ j, (ν.core_arithmetic_eq_lem_14220 j).core_arithmetic_eq_lem_236 x = core_arithmetic_eq_lem_236 W x (SchemesCurvesStruct118 W (Q j))) ∧
      ∀ b b' : MatrixLinearNs118 L W, b.1 = V₀ → b'.1 = V₀ → b.core_arithmetic_eq_lem_236 x = b'.core_arithmetic_eq_lem_236 x := by
  obtain ⟨x, n₀, mv, reg⟩ := convex_measure_prop_lem_20 h hW ν h₀ g₀ self
  obtain ⟨_, _, hV, hb, hQ⟩ := h.basic K L W hW
  have tr : Transcendental K x := ((hV V₁).2.2.2 x (mv V₁ h₁ ne)).1
  have keep := fun U hU => ((h.val_fld_5898 K L W hW f ν.tr U hU).2.2.2.2.2.2.2.2 x tr (reg U hU)).2
  have one : ∀ b : MatrixLinearNs118 L W, b.1 = V₀ → core_arithmetic_eq_lem_236 W x V₀.V = b.core_arithmetic_eq_lem_236 x := fun ⟨V, p⟩ a => by
    obtain rfl : V = V₀ := a
    obtain ⟨-, -, le, -, -, -, val, eq, -⟩ := h.val_fld_5898 K L W hW x tr V.V V.above
    refine (eq _ (hb ⟨V, p⟩).1).2 fun z hz => ⟨((hb ⟨V, p⟩).2 z).2.1.2 ⟨le hz, ?_⟩,
      fun s => ((hb ⟨V, p⟩).2 z).2.2.2 ⟨le hz, ?_⟩⟩
    · obtain ⟨a, ha, s⟩ := val n₀ z hz
      have a' := (V.above a).2 ha
      have := (V.coeff_iff_lem_18 (sub_mem (le hz) a')).2 s
      rw [V.core_arithmetic_eq_lem_7778 (le hz) a', sub_eq_zero, V.val_iff_lem_208 ⟨a, ha⟩] at this
      change p.1 (V.zmodZmodDef z) ≤ 1
      rw [this]; exact abs_le_lem_1042 p _
    · change p.1 (V.zmodZmodDef z) < 1
      rw [(V.coeff_iff_lem_18 (le hz)).2 s]; simp
  refine ⟨x, tr, Set.ext fun V => ⟨fun a => ⟨by_contra fun c => ?_, fun e => n₀ (e ▸ a)⟩, fun a => mv V a.1 a.2⟩,
    fun b b' => keep _ (hb b).1 _ (hb b').1, fun j => keep _ (hb _).1 _ (hQ _).1 (ν.centre j),
    fun b b' a a' => (one b a).symm.trans (one b' a')⟩
  have val := (h.val_fld_5898 K L W hW f ν.tr V.V V.above).2.2.2.2.2.2.1 c
  rcases reg V.V V.above with r | r
  · obtain ⟨_, -, s⟩ := val _ r
    exact s.not_ge (a.2 _)
  · obtain ⟨_, -, s⟩ := val _ r
    rw [← (h.closure K L W hW x tr).2.2.1] at a
    exact s.not_ge (a.2 _)

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2438
