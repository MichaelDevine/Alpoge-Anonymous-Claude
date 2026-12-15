import Proofs.MatrixLinear.CoreArithmeticNs1526MatrixLinear288
import Proofs.ArtinGalois.CoreArithmeticNs1526ArtinGaloisEventually
import Proofs.CombinatoricsGraph.CoreArithmeticNs1526NatDegSum
import Proofs.CoreArithmetic.CoreArithmeticNs1526CoreArithmeticIff

namespace CoreArithmeticNs2522.CoreArithmeticNs1526

open SchemesCurvesGaloisNs4 CoreArithmeticNs1168.K

variable {n : ℕ} {K : AlgClosureLoc10} [NumberField K] {β : Module.Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ}
  (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) {δ : Fin n → ℚ} (δ₀ : δ ≠ 0) (int : IsIntegral ℤ (coreArithmeticDef_110 β δ))

omit [NumberField K] in
private theorem core_arithmetic_prop_of_sum_prod_lem_2 {g k m : ℕ} {c : ArtinGaloisNs2698 g k m} {A : SchemesCurvesNs602 K} (h : c.ArtinGaloisNs138 A) {x : ArtinGaloisStruct642}
    (origin : x.1 = List.ofFn c.origin) (nat_deg_ne_zero_of_coeff_lem : (∀ a ∈ x.1, a ∈ K) ∧ ∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K)
    (forms : ∀ y : Fin m → AlgebraicNumbers, (∀ Q ∈ c.forms, ∑ μ, Q μ * ∏ j, y (μ j) = 0) ↔
      ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0) : CoreArithmeticNs3336 x A := by
  obtain rfl : x.1.length = m := by rw [origin, List.length_ofFn]
  obtain ⟨ch, p, q⟩ := h
  rw [← List.ofFn_injective ((List.ofFn_get _).trans origin)] at p
  exact ⟨nat_deg_ne_zero_of_coeff_lem.1, nat_deg_ne_zero_of_coeff_lem.2, ch, p, fun y => (q y).trans (and_congr_right' (forms y))⟩

omit [NumberField K] in
private theorem core_arithmetic_prop_lem_1796 {g k m j : ℕ} {c : ArtinGaloisNs2698 g k m} {o : Fin m → Fin n → ℚ} {F : Fin j → _ → Fin n → ℚ}
    (origin : c.origin = coreArithmeticDef_110 β ∘ o) (forms : c.forms = List.ofFn fun i => coreArithmeticDef_110 β ∘ F i) (A : SchemesCurvesNs602 K)
    (h : c.ArtinGaloisNs138 A) : CoreArithmeticNs3336 ((coreArithmeticDef_1830 o F).core_arithmetic_eq_lem_110 β) A := by
  refine core_arithmetic_prop_of_sum_prod_lem_2 h (origin ▸ List.map_ofFn) ⟨List.forall_mem_map.2 fun _ _ => Subtype.mem _,
    List.forall_mem_map.2 fun _ _ => List.forall_mem_map.2 fun _ _ => Subtype.mem _⟩ fun y => ?_
  simp only [forms, ExplicitConstantsForm.core_arithmetic_eq_lem_110, coreArithmeticDef_1830, List.map_ofFn, List.forall_mem_ofFn_iff, Function.comp_apply, List.sum_ofFn,
    Prod.map_fst, Prod.map_snd, id, List.prod_ofFn]
  exact forall_congr' fun i => Eq.congr_left (Fintype.sum_equiv finFunctionFinEquiv _ _ fun μ => by simp)

include table δ₀ int

theorem core_arithmetic_exists_of_prime_norm_lem_4 {k ν : ℕ} (k₀ : k ≠ 0) (nine : 9 ∣ k) (discr_log_prime_le_lem : ∀ z ∈ K, IsPrimeLtPred12 ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p), ν < p → ‖ι (2 * coreArithmeticDef_110 β δ)‖ = 1) (b : ℕ) {H B : ℕ}
    (field : IsCoreArithmeticExistsPred280 T H B fun _ => True) :
    (∀ x ∈ absDef_402 T δ b k H B, ∃ g ≤ b, ∃ m, ∃ c : ArtinGaloisNs2698 g k m, c.CoreArithmeticModelNs K ν ∧
      c.AbsStruct18 K (2 * coreArithmeticDef_110 β δ) ∧ c.AbsStruct46 K (3 * coreArithmeticDef_110 β δ) ∧
        ∀ A : SchemesCurvesNs602 K, c.ArtinGaloisNs138 A → CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A) ∧
      ∀ g ≤ b, ∀ m (c : ArtinGaloisNs2698 g k m), c.CoreArithmeticModelNs K ν → c.AbsStruct18 K (2 * coreArithmeticDef_110 β δ) →
        c.AbsStruct46 K (3 * coreArithmeticDef_110 β δ) → c.ConvexMeasurePermNs H → 2 * artinGaloisDef_112 g k ^ 2 ≤ H →
          ∃ x ∈ absDef_402 T δ b k H B, ∀ A : SchemesCurvesNs602 K, c.ArtinGaloisNs138 A → CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A := by
  classical
  have num {s} {f : Fin (s + 1) → ℤ} {φ : CoreArithmeticNs2216 f →+* AlgebraicNumbers} {κ : Fin n → CoreArithmeticNs2216 f} (h : ∀ i, φ (κ i) = β i) (v) :
      φ (∑ i, v i • κ i) = coreArithmeticDef_110 β v := by
    have (q : ℚ) : φ (algebraMap ℚ _ q) = q := eq_ratCast (φ.comp (algebraMap ℚ _)) q
    simp [coreArithmeticDef_110, Algebra.smul_def, h, this]
  have ne {s} {f : Fin (s + 1) → ℤ} {φ : CoreArithmeticNs2216 f →+* AlgebraicNumbers} {κ : Fin n → CoreArithmeticNs2216 f} (h : ∀ i, φ (κ i) = β i) :
      ∑ i, δ i • κ i ≠ 0 := fun e => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ
    (Subtype.ext ((num h δ).symm.trans (by rw [e, map_zero]; rfl)))))
  simp only [absDef_402, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff, Fintype.mem_piFinset]
  refine ⟨?_, fun g hg m c valid two three small root => ?_⟩
  · rintro _ ⟨⟨g, m, j⟩, ⟨hg, -⟩, ⟨o, F⟩, ⟨-, s, -, f, -, κ, -, split, ζ, -, y, -, c, v, -, a⟩, rfl⟩
    obtain ⟨φ, real, hκ, -⟩ := split.combinatorics_graph_exists_lem_136 table
    have := a.valid real hκ (ne hκ) (num hκ δ ▸ int) k₀ nine ⟨fun _ => num hκ _ ▸ Subtype.mem _,
      fun _ _ => num hκ _ ▸ Subtype.mem _⟩ discr_log_prime_le_lem (num hκ δ ▸ unit)
    rw [num hκ] at this
    exact ⟨g, hg, m, _, this.1, this.2.1, this.2.2, core_arithmetic_prop_lem_1796 (funext fun _ => num hκ _)
      (congrArg List.ofFn (funext₂ fun _ _ => num hκ _))⟩
  obtain ⟨s, hs, f, hf, κ, h_eq_hyp_7416, split, -⟩ := field
  obtain ⟨φ, real, hκ, short⟩ := split.combinatorics_graph_exists_lem_136 table
  have M₀ : artinGaloisDef_112 g k ≠ 0 := by simp [artinGaloisDef_112, wittSubspaceDef_174, k₀]
  have : NeZero (16 * k * artinGaloisDef_112 g k) := ⟨by simp [M₀, k₀]⟩
  obtain ⟨ζ', y', one, hy, null, tensor_liouville_eq_lem_910⟩ := core_arithmetic_prop_lem_406
    (core_arithmetic_le_lem_2724 g (le_trans (by decide) (Nat.le_of_dvd k₀.bot_lt nine)))
    (.mul_right (.mul_right (by decide) _) _) (dvd_mul_right _ _) (Nat.le_mul_of_pos_left _ (by positivity)) valid.core_arithmetic_prop_of_inj_lem_36
  have pos : 0 < 2 * artinGaloisDef_112 g k ^ 2 := by positivity
  obtain ⟨ζ, h_eq_zero_hyp_8, rfl⟩ := short ζ' ⟨_, Polynomial.X_pow_sub_C_ne_zero pos 1,
    Polynomial.natDegree_X_pow_sub_C.trans_le root, fun i => by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs <;> omega, by simp [one]⟩
  choose y my e₁ using fun r => short (y' r) (small.2 _ (.inl ((hy r).imp fun _ => .imp fun _ => Eq.symm)))
  obtain rfl : φ ∘ y = y' := funext e₁
  choose v mv e₂ using fun i l => short _ (small.2 _ (.inr (.inl ⟨i, l, rfl⟩)))
  have coord {z} (m : z ∈ K) (h : CombinatoricsGraphNs1036 H z) : ∃ u ∈ WittSubspaceNs454.box T ((H + 1) ^ (3 * n)), coreArithmeticDef_110 β u = z := by
    have e := congrArg Subtype.val (β.sum_repr ⟨z, m⟩)
    exact ⟨_, artin_galois_mem_of_sum_lem_2 table (by rwa [e]), e⟩
  obtain ⟨z₁, z₂⟩ := valid.zero 0 rfl
  choose o mvpolyPolyDef_182 e₃ using fun i => coord (valid.nat_deg_ne_zero_of_coeff_lem.1 i) (small.2 _ (.inr (.inl ⟨i, 0, z₁ i⟩)))
  choose F mF e₄ using fun i μ => coord (valid.nat_deg_ne_zero_of_coeff_lem.2 _ (c.forms.get_mem i) μ)
    (small.2 _ (.inr (.inr ⟨_, c.forms.get_mem i, μ, rfl⟩)))
  have forms : c.forms = List.ofFn fun i => coreArithmeticDef_110 β ∘ F i :=
    (List.ofFn_get _).symm.trans (congrArg _ (funext fun i => funext fun μ => (e₄ i μ).symm))
  have statement_type_bridge : matrixLinearDef_288 φ ζ y c.classes.toFinset v (fun a => ∑ i, o a i • κ i) (fun a μ => ∑ i, F a μ i • κ i) = c := by
    have lt {i : Fin 8} : 2 * k * i < 16 * k := by nlinarith [i.2, k₀.bot_lt]
    refine (ArtinGaloisNs2698.mk.injEq ..).mpr ⟨Set.coe_toFinset _, funext₂ fun l a => (core_arithmetic_eq_lem_8834 ..).trans (tensor_liouville_eq_lem_910 l a).symm,
      funext fun a => ?_, funext₂ e₂, funext fun i => (num hκ _).trans (e₃ i),
      .trans (congrArg _ (funext₂ fun _ _ => num hκ _)) forms.symm⟩
    obtain ⟨a', q⟩ : ∃ a' : MatrixLinearNs1568 (Fin g) (16 * k), PolynomialRingsNs1402.up a' = (2 * k) • PolynomialRingsNs1402.up a :=
      ⟨(fun i => ⟨_, lt (i := a.1 i)⟩, fun i => ⟨_, lt (i := a.2 i)⟩), by simp [PolynomialRingsNs1402.up, funext_iff]⟩
    rw [← z₂ a a' q, tensor_liouville_eq_lem_910, q, smul_smul, coreArithmeticDef_1916, core_arithmetic_eq_lem_8834,
      show artinGaloisDef_112 g k / 8 = artinGaloisDef_112 g k / (16 * k) * (2 * k) by
      rw [artinGaloisDef_112, Nat.mul_div_cancel_left _ (by positivity)]
      exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)]
    rfl
  have size := small.1
  refine ⟨_, ⟨(g, m, c.forms.length), ⟨hg, le_add_self.trans (le_self_add.trans size), le_add_self.trans size⟩, (o, F),
    ⟨⟨mvpolyPolyDef_182, mF⟩, s, hs, f, hf, κ, h_eq_hyp_7416, split, ζ, h_eq_zero_hyp_8, y,
    Fintype.mem_piFinset.2 my, _, v, Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 (mv i),
    matrix_linear_prop_lem_1942 real hκ (ne hκ) (num hκ δ ▸ int) ((matrix_linear_iff_of_inj_lem_2 real.injective).1 null) (statement_type_bridge.symm ▸ valid) ?_ ?_⟩,
    rfl⟩, core_arithmetic_prop_lem_1796 (funext e₃).symm forms⟩
  all_goals rwa [statement_type_bridge, num hκ]

theorem core_arithmetic_exists_of_prime_norm_lem_2 {k ν : ℕ} (k₀ : k ≠ 0) (nine : 9 ∣ k) (discr_log_prime_le_lem : ∀ z ∈ K, IsPrimeLtPred12 ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p), ν < p → ‖ι (2 * coreArithmeticDef_110 β δ)‖ = 1) (b H : ℕ) :
    ∃ out ∈ coreArithmeticDef_52 T δ b k H, (∀ x ∈ out, ∃ g ≤ b, ∃ m, ∃ c : ArtinGaloisNs2698 g k m, c.CoreArithmeticModelNs K ν ∧
      c.AbsStruct18 K (2 * coreArithmeticDef_110 β δ) ∧ c.AbsStruct46 K (3 * coreArithmeticDef_110 β δ) ∧
        ∀ A : SchemesCurvesNs602 K, c.ArtinGaloisNs138 A → CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A) ∧
      ∀ g ≤ b, ∀ m (c : ArtinGaloisNs2698 g k m), c.CoreArithmeticModelNs K ν → c.AbsStruct18 K (2 * coreArithmeticDef_110 β δ) →
        c.AbsStruct46 K (3 * coreArithmeticDef_110 β δ) → c.ConvexMeasurePermNs H → 2 * artinGaloisDef_112 g k ^ 2 ≤ H →
          ∃ x ∈ out, ∀ A : SchemesCurvesNs602 K, c.ArtinGaloisNs138 A → CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A := by
  have ex : ∃ B, IsCoreArithmeticExistsPred280 T H B fun _ => True := (artin_galois_exists_lem_452 table H).imp fun B ⟨s, a, f, b, κ, c, d⟩ =>
    ⟨s, a, f, b, κ, c, d, trivial⟩
  exact ⟨_, Part.mem_map _ (Nat.mem_rfind.2 ⟨by simpa using Nat.find_spec ex,
    fun h => by simpa using Nat.find_min ex h⟩),
    core_arithmetic_exists_of_prime_norm_lem_4 table δ₀ int k₀ nine discr_log_prime_le_lem unit b (Nat.find_spec ex)⟩

end CoreArithmeticNs2522.CoreArithmeticNs1526
