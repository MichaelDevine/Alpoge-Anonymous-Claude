import Proofs.MatrixLinear.CoreArithmeticNs1526WittSubspaceNsPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1526CoreArithmeticSumPart2

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522.CoreArithmeticNs1526

variable {s n g k q R H B ν : ℕ} {f : Fin (s + 1) → ℤ} {φ : CoreArithmeticNs2216 f →+* ArtinGaloisStruct462} {K : schemesCurvesDef_174}
    [NumberField K]
  {β : Module.Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ} {δ : Fin n → ℚ} {κ : Fin n →
    CoreArithmeticNs2216 f}
  {ζ : CoreArithmeticNs2216 f}

theorem core_arithmetic_prop_lem_3024 [DecidableEq ArtinGaloisStruct462] {N M t : ℕ} (hL : coreArithmeticDef_1530 g ≤ M) (h₄ : 4 ∣ M)
    (hN : N ∣ M) (ht : M ≤ t)
    {ξ : ArtinGaloisStruct462} {w : CoreArithmeticStruct10 (Fin g) t → CoreArithmeticStruct10 (Fin g) N → ArtinGaloisStruct462} :
      (CoreArithmeticNs2912 ξ (M := M) w → ∃ y : CoreArithmeticStruct10 (Fin g) M → ArtinGaloisStruct462,
      (∀ r, ∃ l b, y r = w l b) ∧ MatrixLinearNs994 ξ y ∧ ∀ l b,
        w l b = wittSubspaceDef_20 ξ y (coreArithmeticDef_2590 l) ((M / N) • coreArithmeticDef_2590 b)) ∧
        ∀ y : CoreArithmeticStruct10 (Fin g) M → ArtinGaloisStruct462, MatrixLinearNs994 ξ y →
          (∀ l b, w l b = wittSubspaceDef_20 ξ y (coreArithmeticDef_2590 l) ((M / N) • coreArithmeticDef_2590 b)) →
          CoreArithmeticNs2912 ξ (M := M) w := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold coreArithmeticDef_1530; positivity) hL).ne'
  have := NeZero.mk hM
  have := NeZero.mk (ne_zero_of_dvd_ne_zero hM hN)
  refine ⟨fun ⟨e, Ω, c, he, h_step_hyp_61992, c₀, h⟩ => ?_, fun y h hw => ?_⟩
  · let y (r : CoreArithmeticStruct10 (Fin g) M) : ArtinGaloisStruct462 :=
      w (fun i => (r.1 i).castLE ht, fun i => (r.2 i).castLE ht) 0
    have hy : matrixMatrixDef_44 M Ω = c • (e ∘ y) := funext fun r => by
      refine Eq.trans ?_ (h _ 0)
      rw [witt_subspace_eq_lem_3402 h_step_hyp_61992, show matrixDef_680 (0 : CoreArithmeticStruct10 (Fin g) N) = 0 by
        ext <;> simp [matrixDef_680], core_arithmetic_eq_lem_23008, matrixMatrixDef_44,
          core_arithmetic_eq_lem_22874]
      rfl
    refine ⟨y, fun r => ⟨_, _, rfl⟩, (matrix_linear_ne_zero_of_inj_lem_2 hL h₄ e.injective he).2 ⟨Ω, h_step_hyp_61992, c, c₀, hy⟩,
      fun l b => e.injective (mul_left_cancel₀ c₀ ?_)⟩
    rw [← h, core_arithmetic_eq_of_matrix_lem_544 hM hN h_step_hyp_61992, hy, matrix_ne_zero_lem_66, core_arithmetic_eq_lem_8834, he]
  · obtain ⟨e, he⟩ := core_arithmetic_eq_lem_68.1 (h.matrix_linear_iff_lem_770 hM)
    obtain ⟨Ω, h_step_hyp_61992, c, c₀, hc⟩ := (matrix_linear_ne_zero_of_inj_lem_2 hL h₄ e.injective he).1 h
    exact ⟨e, Ω, c, he, h_step_hyp_61992, c₀, fun l b => by
      rw [core_arithmetic_eq_of_matrix_lem_544 hM hN h_step_hyp_61992, hc, matrix_ne_zero_lem_66, hw, core_arithmetic_eq_lem_8834, he]⟩

theorem core_arithmetic_exists_of_prime_norm_lem (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (coreArithmeticDef_110 β δ))
    (k₀ : k ≠ 0) (nine : 9 ∣ k) (dvd : q * q * R.factorial ∣ k) (discr_log_prime_le_lem : ∀ z ∈ K,
      IsPrimeLtPred12 ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : ArtinGaloisStruct462 →+* PadicAlgCl p), ν < p → ‖ι (2 * coreArithmeticDef_110 β δ)‖ = 1)
    (real : ArtinGaloisNs766 (witt_subspace_eq_zero_lem f B) φ) (hκ : ∀ i, φ (κ i) = β i)
    (short : ∀ z, CombinatoricsGraphNs1036 H z → ∃ x ∈ sumDef_14 f (MatrixLinearNs28.schemesCurvesDef_644 B), φ x = z) :
    (∀ x ∈ absSumDef_26 g k κ q T δ H B ζ, ∃ c, x.WittSubspaceNs φ β c ∧ c.CoreArithmeticModelNs K ν ∧
      c.AbsStruct18 K (2 * coreArithmeticDef_110 β δ) ∧
      c.AbsStruct46 K (3 * coreArithmeticDef_110 β δ) ∧ c.ConvexMeasureNs1206 (φ ζ) q R) ∧
      ∀ m (c : ArtinGaloisNs2698 g k m), c.CoreArithmeticModelNs K ν → c.AbsStruct18 K (2 * coreArithmeticDef_110 β δ) →
        c.AbsStruct46 K (3 * coreArithmeticDef_110 β δ) →
        c.ConvexMeasureNs1206 (φ ζ) q R → c.ConvexMeasurePermNs H →
          ∃ x ∈ absSumDef_26 g k κ q T δ H B ζ, ∀ A : SchemesCurvesStruct128 K, c.ArtinGaloisNs138 A →
            CoreArithmeticNs3336 (x.2.2.core_arithmetic_eq_lem_110 β) A := by
  classical
  have num (v) : φ (∑ i, v i • κ i) = coreArithmeticDef_110 β v := by
    have (q : ℚ) : φ (algebraMap ℚ _ q) = q := eq_ratCast (φ.comp (algebraMap ℚ _)) q
    simp [coreArithmeticDef_110, Algebra.smul_def, hκ, this]
  have ne : ∑ i, δ i • κ i ≠ 0 :=
    fun e => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ
    (Subtype.ext ((num δ).symm.trans (by rw [e, map_zero]; rfl)))))
  have core_arithmetic_eq_lem_4396 {w} := core_arithmetic_prop_lem_3024 (ξ := φ ζ) (w := w) (N := 16 * k) (t := 16 * k * artinGaloisDef_112 g k)
    (core_arithmetic_le_lem_2724 g (by omega)) (Dvd.dvd.mul_right (by omega) _) (dvd_mul_right _ _)
    (Nat.le_mul_of_pos_left _ (by positivity))
  simp only [absSumDef_26, IsCoreArithmeticPropPred60, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff, Fintype.mem_piFinset, core_arithmetic_iff_lem_74, zero_add]
  refine ⟨?_, fun m c valid two three coreArithmeticDef_826 small => ?_⟩
  · rintro _ ⟨⟨m, j⟩, -, ⟨⟨o, F⟩, v⟩, ⟨-, c, deep, y, -, a⟩, rfl⟩
    have := a.valid real hκ ne (num δ ▸ int) k₀ nine ⟨fun _ => num _ ▸ Subtype.mem _,
      fun _ _ => num _ ▸ Subtype.mem _⟩ discr_log_prime_le_lem (num δ ▸ unit)
    rw [num] at this
    exact ⟨_, ⟨rfl, fun _ => rfl, core_arithmetic_prop_lem_1796 (funext fun _ => num _)
      (congrArg List.ofFn (funext₂ fun _ _ => num _))⟩, this.1, this.2.1, this.2.2, dvd, deep,
      core_arithmetic_eq_lem_4396.2 _ ((matrix_linear_iff_of_inj_lem_2 real.injective).2 a.1.2) fun _ _ => core_arithmetic_eq_lem_8834 ..⟩
  have : NeZero (16 * k * artinGaloisDef_112 g k) := ⟨by simp [artinGaloisDef_112, wittSubspaceDef_174, k₀]⟩
  obtain ⟨y', hy, null, tensor_liouville_eq_lem_910⟩ := core_arithmetic_eq_lem_4396.1 coreArithmeticDef_826.table
  choose y my e₁ using fun r => short (y' r) (small.2 _ (.inl ((hy r).imp fun _ => .imp fun _ =>
    Eq.symm)))
  obtain rfl : φ ∘ y = y' := funext e₁
  choose v mv e₂ using fun i l => short _ (small.2 _ (.inr (.inl ⟨i, l, rfl⟩)))
  have coord {z} (m : z ∈ K) (h : CombinatoricsGraphNs1036 H z) :
    ∃ u ∈ MatrixLinearNs28.matrixSumDef_18 T ((H + 1) ^ (3 * n)), coreArithmeticDef_110 β u = z := by
    have e := congrArg Subtype.val (β.sum_repr ⟨z, m⟩)
    exact ⟨_, artin_galois_mem_of_sum_lem_2 table (by rwa [e]), e⟩
  obtain ⟨z₁, z₂⟩ := valid.zero 0 rfl
  choose o mvpolyPolyDef_182 e₃ using fun i => coord (valid.nat_deg_ne_zero_of_coeff_lem.1 i) (small.2 _ (.inr (.inl ⟨i, 0, z₁ i⟩)))
  choose F mF e₄ using fun i μ => coord (valid.nat_deg_ne_zero_of_coeff_lem.2 _ (c.forms.get_mem i) μ)
    (small.2 _ (.inr (.inr ⟨_, c.forms.get_mem i, μ, rfl⟩)))
  have forms : c.forms = List.ofFn fun i => coreArithmeticDef_110 β ∘ F i :=
    (List.ofFn_get _).symm.trans (congrArg _ (funext fun i => funext fun μ => (e₄ i μ).symm))
  have statement_type_bridge : matrixLinearDef_288 φ ζ y c.classes.toFinset v (fun a => ∑ i, o a i • κ i) (fun a μ => ∑ i,
    F a μ i • κ i) = c := by
    have lt {i : Fin 8} : 2 * k * i < 16 * k := by nlinarith [i.2, k₀.bot_lt]
    refine (ArtinGaloisNs2698.mk.injEq ..).mpr ⟨Set.coe_toFinset _, funext₂ fun l a =>
      (core_arithmetic_eq_lem_8834 ..).trans (tensor_liouville_eq_lem_910 l a).symm,
      funext fun a => ?_, funext₂ e₂, funext fun i => (num _).trans (e₃ i),
      .trans (congrArg _ (funext₂ fun _ _ => num _)) forms.symm⟩
    obtain ⟨a', u⟩ :
      ∃ a' : CoreArithmeticStruct10 (Fin g) (16 * k), coreArithmeticDef_2590 a' = (2 * k) • coreArithmeticDef_2590 a :=
      ⟨(fun i => ⟨_, lt (i := a.1 i)⟩, fun i => ⟨_, lt (i := a.2 i)⟩), by
        simp [coreArithmeticDef_2590, funext_iff]⟩
    rw [← z₂ a a' u, tensor_liouville_eq_lem_910, u, smul_smul, coreArithmeticDef_1916, core_arithmetic_eq_lem_8834,
      show artinGaloisDef_112 g k / 8 = artinGaloisDef_112 g k / (16 * k) * (2 * k) by
      rw [artinGaloisDef_112, Nat.mul_div_cancel_left _ (by positivity)]
      exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)]
    rfl
  have size := small.1
  refine ⟨_, ⟨(m, c.forms.length), ⟨le_add_self.trans (le_self_add.trans size),
    le_add_self.trans size⟩, ((o, F), v),
    ⟨⟨⟨mvpolyPolyDef_182, mF⟩, mv⟩, _, fun a ha => Set.mem_toFinset.2 (coreArithmeticDef_826.exponent a ha), y, my,
      matrix_linear_prop_lem_176 real hκ ne (num δ ▸ int) ((matrix_linear_iff_of_inj_lem_2 real.injective).1 null)
        (statement_type_bridge.symm ▸ valid) ?_ ?_⟩,
    rfl⟩, core_arithmetic_prop_lem_1796 (funext e₃).symm forms⟩
  all_goals rwa [statement_type_bridge, num]

omit [NumberField K] in
theorem core_arithmetic_exists_of_sum_lem_2 (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (k₀ : k ≠ 0)
    (root : 2 * artinGaloisDef_112 g k ^ 2 ≤ H) (field : IsCoreArithmeticExistsPred280 T H B fun _ => True) (d : ℕ) :
    ∃ (s : ℕ) (f : Fin (s + 1) → ℤ) (κ : Fin n → CoreArithmeticNs2216 f) (ζ : CoreArithmeticNs2216 f)
      (φ : CoreArithmeticNs2216 f →+* ArtinGaloisStruct462),
      ArtinGaloisNs766 (witt_subspace_eq_zero_lem f B) φ ∧ (∀ i, φ (κ i) = β i) ∧
        (∀ z, CombinatoricsGraphNs1036 H z → ∃ x ∈ sumDef_14 f (MatrixLinearNs28.schemesCurvesDef_644 B), φ x = z) ∧
        IsPrimitiveRoot (φ ζ) (2 * artinGaloisDef_112 g k ^ 2) ∧
          IsAbsSumLePred22 (IsAbsNePred18 T δ g k q d H B) = IsMatrixAbsLePred2 (witt_subspace_eq_zero_lem f B) κ q d
            (absSumDef_26 g k κ q T δ H B ζ) := by
  have pos : 0 < 2 * artinGaloisDef_112 g k ^ 2 := by
    unfold artinGaloisDef_112 wittSubspaceDef_174
    positivity
  have mem := matrix_linear_mem_lem_40 (S := IsAbsNePred18 T δ g k q d H B) (by
    obtain ⟨s, hs, f, hf, κ, h_eq_hyp_7416, split, -⟩ := field
    obtain ⟨φ, real, -, short⟩ := split.combinatorics_graph_exists_lem_136 table
    have := NeZero.mk pos.ne'
    obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ArtinGaloisStruct462 (2 * artinGaloisDef_112 g k ^ 2)
    obtain ⟨ζ, h_eq_zero_hyp_8, rfl⟩ := short ξ ⟨_, Polynomial.X_pow_sub_C_ne_zero pos 1,
      Polynomial.natDegree_X_pow_sub_C.trans_le root, fun i => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        split_ifs <;> omega, by simp [hξ.pow_eq_one]⟩
    replace hξ := hξ.of_map_of_injective real.injective
    exact ⟨_, Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_biUnion.2 ⟨f, hf,
      Finset.mem_image_of_mem _ (a := (κ, ζ))
      (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h_eq_hyp_7416, h_eq_zero_hyp_8⟩, split, hξ.pow_eq_one, fun j hj =>
        hξ.pow_ne_one_of_pos_of_lt (Finset.mem_Ioo.1 hj).1.ne' (Finset.mem_Ioo.1 hj).2⟩)⟩⟩⟩)
  obtain ⟨s, -, mem⟩ := Finset.mem_biUnion.1 mem
  obtain ⟨f, -, mem⟩ := Finset.mem_biUnion.1 mem
  obtain ⟨⟨κ, ζ⟩, mem, e⟩ := Finset.mem_image.1 mem
  obtain ⟨-, split, one, ne⟩ := Finset.mem_filter.1 mem
  obtain ⟨φ, real, hκ, short⟩ := split.combinatorics_graph_exists_lem_136 table
  exact ⟨s, f, κ, ζ, φ, real, hκ, short, (IsPrimitiveRoot.mk_of_lt ζ pos one fun j h₀ hj =>
    ne j (Finset.mem_Ioo.2 ⟨h₀, hj⟩)).map_of_injective real.injective, e.symm⟩

end CoreArithmeticNs2522.CoreArithmeticNs1526
