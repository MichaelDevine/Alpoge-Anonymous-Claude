module
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq
public import Proofs.ArtinGalois.LogCotangentCombinatoricsGraphNs148

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs996
open MvPolynomial

theorem artin_galois_exists_of_abs_lem_2 {A : Type} [AddCommGroup A] {H H₀ : AddSubgroup A} (h₀ : H₀ ≤ H)
    (hfi : (H₀.addSubgroupOf H).FiniteIndex) (log_height_le_lem_26 : MatrixLinearNs18 H₀) {N : ℕ} (hN : N ≠ 0)
    (hfin : {x : A | N • x = 0}.Finite) : ∃ U : Set A, U.Finite ∧ ∀ x, N • x ∈ H → ∃ u ∈ U, x - u ∈ H := by
  classical
  haveI : Finite (H ⧸ H₀.addSubgroupOf H) := AddSubgroup.finite_quotient_of_finiteIndex
  refine ⟨⋃ r ∈ Set.range fun q : H ⧸ H₀.addSubgroupOf H => ((q.out : H) : A), {x | N • x = r}, ?_, ?_⟩
  · refine (Set.finite_range _).biUnion fun r _ => ?_
    by_cases hr : ∃ x₀, N • x₀ = r
    · obtain ⟨x₀, rfl⟩ := hr
      refine (hfin.image (x₀ + ·)).subset fun x hx => ⟨x - x₀, ?_, by abel⟩
      simp only [Set.mem_setOf_eq] at hx ⊢
      rw [smul_sub, hx, sub_self]
    · exact Set.finite_empty.subset fun x hx => hr ⟨x, hx⟩
  · intro x hx
    have hq : -((QuotientAddGroup.mk (⟨N • x, hx⟩ : H) : H ⧸ H₀.addSubgroupOf H).out) + ⟨N • x, hx⟩ ∈
        H₀.addSubgroupOf H := (QuotientAddGroup.eq).1 (QuotientAddGroup.out_eq' _)
    rw [AddSubgroup.mem_addSubgroupOf] at hq
    obtain ⟨h', hh', hN'⟩ := log_height_le_lem_26 N hN _ hq
    refine ⟨x - h', Set.mem_biUnion
      (Set.mem_range_self (QuotientAddGroup.mk (⟨N • x, hx⟩ : H) : H ⧸ H₀.addSubgroupOf H)) ?_, by simpa using h₀ hh'⟩
    simp only [Set.mem_setOf_eq]
    rw [smul_sub, hN']
    push_cast
    abel

theorem val_eq_lem_284 {E : Type} [Field E] (O : ValuationSubring E) {p m : ℕ} (hp : p.Prime)
    (h_step_hyp_11210 : O.valuation (p : E) < 1) (hm : ¬ p ∣ m) : O.valuation (m : E) = 1 := by
  have hle : ∀ n : ℤ, O.valuation (n : E) ≤ 1 := fun n => (O.valuation_le_one_iff _).2 (intCast_mem O n)
  refine le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O m)) (not_lt.1 fun hlt => ?_)
  have h1 : ((p : ℤ) * Nat.gcdA p m + m * Nat.gcdB p m : ℤ) = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, (hp.coprime_iff_not_dvd.2 hm).gcd_eq_one, Nat.cast_one]
  have h2 : ((p : E) * (Nat.gcdA p m : E) + (m : E) * (Nat.gcdB p m : E)) = 1 := by
    have := congrArg (Int.cast : ℤ → E) h1
    push_cast at this
    exact this
  have : O.valuation (1 : E) < 1 := by
    rw [← h2]
    apply Valuation.map_add_lt
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) h_step_hyp_11210
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hlt
  simp at this

theorem artin_galois_mem_of_prime_lem_68 {A : Type} [AddCommGroup A] (hB : CombinatoricsGraphNs320) (H : AddSubgroup A)
    (τ : Module.End ℤ A) (hτ : ∀ b ∈ H, τ b ∈ H) {p : ℕ} (hp : p.Prime) (h2 : ∀ x, p ^ 2 • x ∈ H → τ x - x ∈ H)
    {t : A} {e : ℕ} (he : p ^ e • (τ t - t) ∈ H) (ht : τ t - t ∉ H) :
    ∃ j : ℕ, (τ ^ j) t - t ∉ H ∧ p • ((τ ^ j) t - t) ∈ H := by
  let τ' : Module.End ℤ (A ⧸ H) := (QuotientAddGroup.map H H τ.toAddMonoidHom fun b hb => hτ b hb).toIntLinearMap
  have artin_galois_eq_lem_782 : ∀ x, τ' (QuotientAddGroup.mk x) = QuotientAddGroup.mk (τ x) := fun x => rfl
  have deriv_coeff_nat_deg_le_lem_6 : ∀ j x, (τ' ^ j) (QuotientAddGroup.mk x) = QuotientAddGroup.mk ((τ ^ j) x) := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih => intro x; rw [pow_succ, Module.End.mul_apply, artin_galois_eq_lem_782, ih, pow_succ, Module.End.mul_apply]
  have hmem : ∀ x y : A, (QuotientAddGroup.mk x : A ⧸ H) = QuotientAddGroup.mk y ↔ x - y ∈ H :=
    fun x y => QuotientAddGroup.eq_iff_sub_mem
  have witt_subspace_eq_zero_lem_174 : ∀ (n : ℕ) (x : A), n • ((QuotientAddGroup.mk x : A ⧸ H)) = 0 ↔ n • x ∈ H := fun n x => by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  have hfix : ∀ w : A ⧸ H, p ^ 2 • w = 0 → τ' w = w := by
    intro w hw
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective w
    rw [artin_galois_eq_lem_782, hmem]
    exact h2 x ((witt_subspace_eq_zero_lem_174 _ x).1 hw)
  have coeff_ne_zero_of_val_lem : τ' (QuotientAddGroup.mk t) ≠ QuotientAddGroup.mk t := by
    rw [artin_galois_eq_lem_782]; exact fun h => ht ((hmem _ _).1 h)
  have h_step_hyp_30152 : p ^ e • (τ' (QuotientAddGroup.mk t) - QuotientAddGroup.mk t) = 0 := by
    rw [artin_galois_eq_lem_782, ← QuotientAddGroup.mk_sub, witt_subspace_eq_zero_lem_174]; exact he
  obtain ⟨j, hj1, hj2⟩ := hB (A ⧸ H) τ' p hp hfix _ e coeff_ne_zero_of_val_lem h_step_hyp_30152
  rw [deriv_coeff_nat_deg_le_lem_6, ← QuotientAddGroup.mk_sub, witt_subspace_eq_zero_lem_174] at hj2
  exact ⟨j, fun h => hj1 (by rw [deriv_coeff_nat_deg_le_lem_6]; exact (hmem _ _).2 h), hj2⟩

variable (S : MatrixLinearNs708)

theorem artin_galois_iff_lem_200 (O : ValuationSubring S.E) (a : S.G.CoreArithmeticNs62 S.E) :
    S.Integral O a ↔ ∃ x, a.ConvexMeasureNs74 x ∧ ∃ o, S.ω.Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O := by
  constructor
  · rintro ⟨x, hx, h_eq_hyp_5250, o, ho, core_arithmetic_eq_lem_15176⟩
    have hxo : x o ≠ 0 := fun h => by simp [h] at core_arithmetic_eq_lem_15176
    refine ⟨x, hx, o, ho, hxo, fun l => (O.valuation_le_one_iff _).1 ?_⟩
    rw [map_div₀, core_arithmetic_eq_lem_15176, div_one]
    exact (O.valuation_le_one_iff _).2 (h_eq_hyp_5250 l)
  · rintro ⟨x, hx, o, ho, hxo, hr⟩
    refine ⟨(x o)⁻¹ • x, hx.smul (inv_ne_zero hxo), fun l => ?_, o, ho, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]; exact hr l
    · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hxo, map_one]

theorem val_eq_lem_220 {O : ValuationSubring S.E} {q : ℕ} {τ : S.E ≃ₐ[S.k] S.E} (hτ : IsNormLePred4 O q τ)
    {a : S.E} (ha : a ∈ O) (core_arithmetic_eq_lem_15176 : O.valuation a = 1) : O.valuation (τ a) = 1 := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at core_arithmetic_eq_lem_15176
  have hinv : a⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, core_arithmetic_eq_lem_15176, inv_one])
  have h1 : τ a ∈ O := (hτ.1 a).1 ha
  have h2 : (τ a)⁻¹ ∈ O := by rw [← map_inv₀]; exact (hτ.1 _).1 hinv
  have coeff_ne_zero_of_val_lem : τ a ≠ 0 := (map_ne_zero τ).2 ha0
  exact (O.valuation_eq_one_iff ⟨τ a, h1⟩).1
    (isUnit_iff_exists_inv.2 ⟨⟨(τ a)⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ coeff_ne_zero_of_val_lem)⟩)

theorem artin_galois_prop_lem_784 {O : ValuationSubring S.E} {q : ℕ} {τ : S.E ≃ₐ[S.k] S.E} (hτ : IsNormLePred4 O q τ)
    {a : S.G.CoreArithmeticNs62 S.E} (h : S.Integral O a) : S.Integral O (S.arithmeticAction τ a) := by
  obtain ⟨x, hx, h_eq_hyp_5250, o, ho, core_arithmetic_eq_lem_15176⟩ := h
  exact ⟨fun l => τ (x l), S.G.polynomial_rings_eq_lem_3870 S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx, fun l => (hτ.1 _).1 (h_eq_hyp_5250 l), o, ho,
    val_eq_lem_220 S hτ (h_eq_hyp_5250 o) core_arithmetic_eq_lem_15176⟩

theorem artin_galois_prop_lem_2280 {O : ValuationSubring S.E} {τ : S.E ≃ₐ[S.k] S.E} (hτ : IsNormLePred4 O 1 τ)
    {a : S.G.CoreArithmeticNs62 S.E} (h : S.Integral O a) : S.CoreArithmeticNs22 O (S.arithmeticAction τ a) a := by
  obtain ⟨x, hx, h_eq_hyp_5250, o, ho, core_arithmetic_eq_lem_15176⟩ := h
  exact ⟨fun l => τ (x l), x, S.G.polynomial_rings_eq_lem_3870 S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx, hx,
    ⟨fun l => (hτ.1 _).1 (h_eq_hyp_5250 l), o, ho, val_eq_lem_220 S hτ (h_eq_hyp_5250 o) core_arithmetic_eq_lem_15176⟩,
    fun l => by simpa using hτ.2 _ (h_eq_hyp_5250 l)⟩

theorem artin_galois_eq_zero_of_prime_val_lem {O : ValuationSubring S.E} {p : ℕ} (hp : p.Prime) (h_step_hyp_11210 : O.valuation (p : S.E) < 1)
    (hL : ∀ (u : S.G.CoreArithmeticNs62 S.E) (m : ℕ), S.CoreArithmeticNs22 O u 0 → O.valuation (m : S.E) = 1 → m • u = 0 → u = 0)
    {H₁ : AddSubgroup (S.G.CoreArithmeticNs62 S.E)} (hH₁ : ∀ u, u ∈ H₁ ↔ S.CoreArithmeticNs22 O u 0) {u : S.G.CoreArithmeticNs62 S.E} (hu : u ∈ H₁)
    {n : ℕ} (hn : n ≠ 0) (h_eq_hyp_2426 : n • u = 0) : ∃ e : ℕ, p ^ e • u = 0 := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  refine ⟨e, hL _ m ((hH₁ _).1 (H₁.nsmul_mem hu _)) (val_eq_lem_284 O hp h_step_hyp_11210 hm) ?_⟩
  rw [← mul_nsmul', mul_comm m]
  exact h_eq_hyp_2426

theorem artin_galois_eq_lem_2082 (F : IntermediateField S.k S.E) {γ : S.G.CoreArithmeticNs62 S.E}
    (hF : ∀ x b, γ.ConvexMeasureNs74 x → x b = 1 → ∀ l, x l ∈ F) {τ : S.E ≃ₐ[S.k] S.E} (hτ : τ ∈ F.fixingSubgroup) :
    S.arithmeticAction τ γ = γ := by
  obtain ⟨o, -, ho⟩ := (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 γ).polynomial_rings_eq_lem_40
  have hx := (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 γ).smul (inv_ne_zero ho)
  have hxo : ((γ.1.rep o)⁻¹ • γ.1.rep) o = 1 := by
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ ho]
  have h1 := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx
  have heq : (fun l => (τ : S.E →ₐ[S.k] S.E) (((γ.1.rep o)⁻¹ • γ.1.rep) l)) = (γ.1.rep o)⁻¹ • γ.1.rep := by
    ext l
    have := (mem_fixingSubgroup_iff _).1 hτ _ (hF _ o hx hxo l)
    rw [AlgEquiv.smul_def] at this
    simpa using this
  rw [heq] at h1
  exact PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext h1 hx

theorem artin_galois_mem_lem_536 {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (P : S.G.CoreArithmeticNs62 K) (Γ : Subgroup (S.E ≃ₐ[S.k] S.E)) (hΓ : ∀ τ ∈ Γ, ∀ p, p ∈ S.abelianHeightsDef_224 P ↔ S.arithmeticAction τ p ∈ S.abelianHeightsDef_224 P)
    {τ : S.E ≃ₐ[S.k] S.E} (hτ : τ ∈ Γ) {b : S.G.CoreArithmeticNs62 S.E} (hb : b ∈ S.artinGaloisDef_1462 P) :
    S.arithmeticAction τ b ∈ S.artinGaloisDef_1462 P := by
  rw [S.artin_galois_iff_lem_514] at hb ⊢
  intro p hp
  have h1 : S.arithmeticAction τ (S.arithmeticAction τ⁻¹ p) = p := by
    rw [← Module.End.mul_apply, ← S.core_arithmetic_eq_lem_24950, mul_inv_cancel, S.core_arithmetic_eq_lem_248, Module.End.one_apply]
  have h2 := hb _ ((hΓ τ⁻¹ (inv_mem hτ) p).1 hp)
  rw [← h1, ← map_add]
  exact (hΓ τ hτ _).1 h2

end ArtinGaloisNs996

theorem artin_galois_eq_lem_8354 : ArtinGaloisNs996 := by
  intro h_mem_hyp_3206 hCE hSC prop_fld_2140 hFG hGE h_eq_hyp_8782 h_finrank_le_hyp_46 h_ne_zero_hyp_1314 h_step_hyp_46990 h_step_hyp_46810 h_step_hyp_29370
  intro S K _ _ _ _ P h_step_hyp_34274 hgen Γ₀ h_step_hyp_38530 h_cont_eq_hyp F₀ hF₀
  classical
  obtain ⟨hclosed, h_step_hyp_24658⟩ := hSC S K P hgen
  obtain ⟨S₀, h_step_hyp_57074, h_step_hyp_49334, h_step_hyp_19584, -⟩ := hCE S (S.artinGaloisDef_1462 P) hclosed
  obtain ⟨F₁, hF₁, h_step_hyp_61658, -⟩ := prop_fld_2140 S K P
  obtain ⟨F₂, T₂, hF₂, h_step_hyp_124⟩ := h_step_hyp_46810 S K P hgen
  obtain ⟨T₃, hT₃⟩ := hGE S
  obtain ⟨h_le_hyp_8124, h_exists_hyp_278⟩ := h_step_hyp_34274
  obtain ⟨g, hg⟩ := h_step_hyp_38530
  have hex : ∀ γ : S.G.CoreArithmeticNs62 S.E, ∃ o, S.ω.Λ o = ∅ ∧ γ.1.rep o ≠ 0 :=
    fun γ => (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 γ).polynomial_rings_eq_lem_40
  choose matrix_linear_mem_lem_2394 h_step_hyp_46588 using hex
  obtain ⟨p, O, hp, h_step_hyp_11210, h_step_hyp_24344, h_lt_hyp_866⟩ := h_ne_zero_hyp_1314 S.k S.E (T₂ ∪ T₃ ∪ h_le_hyp_8124.image (algebraMap S.k S.E) ∪
    g.biUnion fun γ => Finset.univ.image fun l => γ.1.rep l / γ.1.rep (matrix_linear_mem_lem_2394 γ))
  have hT₂ : ∀ t ∈ T₂, t ∈ O := fun t ht =>
    h_step_hyp_24344 t (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ht)))
  have h_mem_hyp_3152 : ∀ t ∈ T₃, t ∈ O := fun t ht =>
    h_step_hyp_24344 t (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ht)))
  have hT₄ : ∀ t ∈ h_le_hyp_8124, algebraMap S.k S.E t ∈ O := fun t ht =>
    h_step_hyp_24344 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)))
  have h_mem_hyp_544 : ∀ γ ∈ g, ∀ l, γ.1.rep l / γ.1.rep (matrix_linear_mem_lem_2394 γ) ∈ O := fun γ hγ l =>
    h_step_hyp_24344 _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨γ, hγ, Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩⟩))
  have h_step_hyp_58940 : S.ArtinGaloisNs3078 O := hT₃ O h_mem_hyp_3152
  obtain ⟨H, H₁, hH, hH₁, h_step_hyp_5942⟩ := h_eq_hyp_8782 S O h_step_hyp_58940
  have h_step_hyp_33354 : ∀ a : S.G.CoreArithmeticNs62 S.E, (∃ n : ℕ, n ≠ 0 ∧ n • a ∈ Γ₀) → S.Integral O a := by
    have h_mem_hyp_1138 : ∀ γ ∈ (g : Set (S.G.CoreArithmeticNs62 S.E)), γ ∈ H := fun γ hγ =>
      (hH γ).2 ((ArtinGaloisNs996.artin_galois_iff_lem_200 S O γ).2
        ⟨_, PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 γ, matrix_linear_mem_lem_2394 γ, (h_step_hyp_46588 γ).1, (h_step_hyp_46588 γ).2, h_mem_hyp_544 γ hγ⟩)
    have h_step_hyp_41592 : Γ₀ ≤ H := by rw [← hg]; exact (AddSubgroup.closure_le H).2 h_mem_hyp_1138
    rintro a ⟨n, hn, hna⟩
    obtain ⟨y, hy, o, ho, hyo, hyr⟩ := (ArtinGaloisNs996.artin_galois_iff_lem_200 S O _).1 ((hH _).1 (h_step_hyp_41592 hna))
    exact (ArtinGaloisNs996.artin_galois_iff_lem_200 S O a).2 ⟨_, PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 a,
      h_exists_hyp_278 S.E O hT₄ n a _ y hn (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 a) hy ⟨o, ho, hyo, hyr⟩⟩
  have h_exists_hyp_262 : ∀ u : S.G.CoreArithmeticNs62 S.E, IsOfFinAddOrder u → S.Integral O u := fun u hu =>
    h_step_hyp_33354 u ⟨addOrderOf u, hu.addOrderOf_pos.ne', by rw [addOrderOf_nsmul_eq_zero]; exact Γ₀.zero_mem⟩
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  obtain ⟨U₀, h_step_hyp_13522, hU₀⟩ := ArtinGaloisNs996.artin_galois_exists_of_abs_lem_2 h_step_hyp_57074 h_step_hyp_49334 h_step_hyp_19584 hp2 (h_mem_hyp_3206 S _ hp2)
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  obtain ⟨F₃, h_step_hyp_11274, h_step_hyp_13246⟩ := hFG S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.E
    (AddSubgroup.closure ((g : Set (S.G.CoreArithmeticNs62 S.E)) ∪ U₀))
    ⟨g ∪ h_step_hyp_13522.toFinset, by rw [Finset.coe_union, Set.Finite.coe_toFinset]⟩
  haveI := hF₀; haveI := hF₁; haveI := hF₂; haveI := h_step_hyp_11274
  let F : IntermediateField S.k S.E := F₀ ⊔ F₁ ⊔ F₂ ⊔ F₃
  have h_finite_hyp_28 : FiniteDimensional S.k F := inferInstance
  have h_step_hyp_11494 : F₀ ≤ F := le_sup_left.trans (le_sup_left.trans le_sup_left)
  have h_step_hyp_52016 : F.fixingSubgroup ≤ F₁.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_right.trans (le_sup_left.trans le_sup_left))
  have h_step_hyp_42250 : F.fixingSubgroup ≤ F₂.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_right.trans le_sup_left)
  have h_le_hyp_4024 : F.fixingSubgroup ≤ F₃.fixingSubgroup := IntermediateField.fixingSubgroup_le le_sup_right
  have h_mem_hyp_1554 : ∀ τ ∈ F.fixingSubgroup, ∀ γ ∈ AddSubgroup.closure ((g : Set (S.G.CoreArithmeticNs62 S.E)) ∪ U₀),
      S.arithmeticAction τ γ = γ := fun τ hτ γ hγ => ArtinGaloisNs996.artin_galois_eq_lem_2082 S F₃ (h_step_hyp_13246 γ hγ) (h_le_hyp_4024 hτ)
  have h_mem_hyp_4384 : ∀ τ ∈ F.fixingSubgroup, ∀ γ ∈ Γ₀, S.arithmeticAction τ γ = γ := fun τ hτ γ hγ =>
    h_mem_hyp_1554 τ hτ γ (by rw [← hg] at hγ; exact AddSubgroup.closure_mono Set.subset_union_left hγ)
  have h_mem_hyp_330 : ∀ τ ∈ F.fixingSubgroup, ∀ u ∈ U₀, S.arithmeticAction τ u = u := fun τ hτ u hu =>
    h_mem_hyp_1554 τ hτ u (AddSubgroup.subset_closure (Set.subset_union_right hu))
  have hloc : ∀ τ ∈ F.fixingSubgroup, ∀ q, q ∈ S.abelianHeightsDef_224 P ↔ S.arithmeticAction τ q ∈ S.abelianHeightsDef_224 P :=
    fun τ hτ => h_step_hyp_61658 τ (h_step_hyp_52016 hτ)
  have hstab : ∀ τ ∈ F.fixingSubgroup, ∀ b ∈ S.artinGaloisDef_1462 P, S.arithmeticAction τ b ∈ S.artinGaloisDef_1462 P :=
    fun τ hτ b hb => ArtinGaloisNs996.artin_galois_mem_lem_536 S P F.fixingSubgroup hloc hτ hb
  have h2 : ∀ τ ∈ F.fixingSubgroup, ∀ x, p ^ 2 • x ∈ S.artinGaloisDef_1462 P → S.arithmeticAction τ x - x ∈ S.artinGaloisDef_1462 P := by
    intro τ hτ x hx
    obtain ⟨u, hu, hxu⟩ := hU₀ x hx
    have e : S.arithmeticAction τ x - x = S.arithmeticAction τ (x - u) - (x - u) := by rw [map_sub, h_mem_hyp_330 τ hτ u hu]; abel
    rw [e]
    exact sub_mem (hstab τ hτ _ hxu) hxu
  let U : Finset (S.G.CoreArithmeticNs62 S.E) := h_step_hyp_13522.toFinset.filter (· ∉ S.artinGaloisDef_1462 P)
  let A : Set (S.G.CoreArithmeticNs62 S.E) :=
    {t ∈ {q ∈ S.abelianHeightsDef_224 P | ∃ n : ℕ, n ≠ 0 ∧ n • q ∈ Γ₀} | ∀ u ∈ U, t + u ∉ S.abelianHeightsDef_224 P}
  have hA : S.IsMvpolyPolyEqZeroPred34 P A := h_step_hyp_24658 _ U ⟨fun q hq => hq.1, h_cont_eq_hyp⟩ fun u hu => (Finset.mem_filter.1 hu).2
  have hAst : ∀ τ ∈ F.fixingSubgroup, ∀ t ∈ A, S.arithmeticAction τ t ∈ A := by
    rintro τ hτ t ⟨⟨core_arithmetic_prop_lem_1342, n, hn, hnt⟩, htu⟩
    refine ⟨⟨(hloc τ hτ t).1 core_arithmetic_prop_lem_1342, n, hn, ?_⟩, fun u hu h => htu u hu ?_⟩
    · rw [← map_nsmul, h_mem_hyp_4384 τ hτ _ hnt]; exact hnt
    · rw [hloc τ hτ, map_add, h_mem_hyp_330 τ hτ u (h_step_hyp_13522.mem_toFinset.1 (Finset.mem_filter.1 hu).1)]; exact h
  have h_step_hyp_53676 : ∀ τ ∈ F.fixingSubgroup, ∀ j : ℕ, ∀ t ∈ A, (S.arithmeticAction τ ^ j) t ∈ A := by
    intro τ hτ j
    induction j with
    | zero => intro t ht; simpa using ht
    | succ j ih => intro t ht; rw [pow_succ, Module.End.mul_apply]; exact ih _ (hAst τ hτ t ht)
  obtain ⟨-, hL⟩ := h_finrank_le_hyp_46 S O h_step_hyp_58940
  have core_arithmetic_prop_lem_2620 : ∀ τ ∈ F.fixingSubgroup, IsNormLePred4 O 1 τ → ∀ t ∈ A, S.arithmeticAction τ t - t ∈ S.artinGaloisDef_1462 P := by
    intro τ hτ h_step_hyp_63080 t ht
    have hti := h_step_hyp_33354 t ht.1.2
    have hd : S.arithmeticAction τ t - t ∈ H₁ :=
      (h_step_hyp_5942 _ ((hH _).2 (ArtinGaloisNs996.artin_galois_prop_lem_784 S h_step_hyp_63080 hti)) t ((hH _).2 hti)).2
        (ArtinGaloisNs996.artin_galois_prop_lem_2280 S h_step_hyp_63080 hti)
    obtain ⟨n, hn, hnt⟩ := ht.1.2
    have hnd : n • (S.arithmeticAction τ t - t) = 0 := by rw [smul_sub, ← map_nsmul, h_mem_hyp_4384 τ hτ _ hnt, sub_self]
    obtain ⟨e, he⟩ := ArtinGaloisNs996.artin_galois_eq_zero_of_prime_val_lem S hp h_step_hyp_11210 hL hH₁ hd hn hnd
    by_contra hns
    obtain ⟨j, hj1, hj2⟩ := ArtinGaloisNs996.artin_galois_mem_of_prime_lem_68 h_step_hyp_29370 (S.artinGaloisDef_1462 P) (S.arithmeticAction τ)
      (hstab τ hτ) hp (h2 τ hτ) (by rw [he]; exact zero_mem _) hns
    obtain ⟨u, hu, hdu⟩ := hU₀ _ (by rw [pow_two, mul_nsmul']; exact (S.artinGaloisDef_1462 P).nsmul_mem hj2 p)
    have hus : u ∉ S.artinGaloisDef_1462 P := fun h => hj1 (by simpa using add_mem hdu h)
    have hmem := (S.artin_galois_iff_lem_514 P _).1 (neg_mem hdu) _ (h_step_hyp_53676 τ hτ j t ht).1.1
    apply ht.2 u (Finset.mem_filter.2 ⟨h_step_hyp_13522.mem_toFinset.2 hu, hus⟩)
    convert hmem using 1
    abel
  obtain ⟨⟨σ, h_le_hyp_18, q, hq, hσ⟩, h_lt_hyp_1852⟩ := h_lt_hyp_866 F h_finite_hyp_28
  obtain ⟨Φ₀, h_step_hyp_60184, h_step_hyp_28076⟩ := h_step_hyp_46990 S O h_step_hyp_58940 h_exists_hyp_262 q σ hq hσ
  obtain ⟨c, hc, hc'⟩ := h_step_hyp_124 O h_step_hyp_58940 hT₂ p hp h_step_hyp_11210 {τ | τ ∈ F.fixingSubgroup ∧ IsNormLePred4 O 1 τ}
    (fun τ hτ => ⟨h_step_hyp_42250 hτ.1, hτ.2⟩) h_lt_hyp_1852
  refine ⟨F, A, c • Φ₀, h_step_hyp_11494, h_finite_hyp_28, hA, fun t ht => ht.1.2, ?_, σ, h_le_hyp_18, fun τ hτ =>
    ⟨h_mem_hyp_4384 τ hτ, fun t ht => ⟨hAst τ hτ t ht, ?_⟩⟩⟩
  · intro j hj
    obtain ⟨a, b, R, hR, hab⟩ := h_step_hyp_60184 j hj
    refine ⟨a, (c : Polynomial ℤ) * b, c * R, mul_ne_zero (by exact_mod_cast hc) hR, ?_⟩
    rw [nsmul_eq_mul, map_mul, ← hab, map_natCast]
    ring
  · obtain ⟨n, hn, hnt⟩ := ht.1.2
    have hy : n • (S.arithmeticAction τ t - t) = 0 := by rw [smul_sub, ← map_nsmul, h_mem_hyp_4384 τ hτ _ hnt, sub_self]
    have polynomial_rings_le_lem_1006 : IsOfFinAddOrder (S.arithmeticAction τ t - t) :=
      isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, hy⟩
    rw [map_nsmul, LinearMap.smul_apply]
    refine hc' _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, by rw [← map_nsmul, hy, map_zero]⟩)
      (h_step_hyp_28076 _ polynomial_rings_le_lem_1006) ?_
    rintro τ' ⟨h_step_hyp_50596, h_step_hyp_9990⟩
    let M : AddSubgroup (S.G.CoreArithmeticNs62 S.E) :=
      (S.artinGaloisDef_1462 P).comap (S.arithmeticAction τ' - 1 : Module.End ℤ (S.G.CoreArithmeticNs62 S.E)).toAddMonoidHom
    have h_iff_hyp_30 : ∀ z, z ∈ M ↔ S.arithmeticAction τ' z - z ∈ S.artinGaloisDef_1462 P := fun z => Iff.rfl
    have h_step_hyp_61512 : ∀ i : ℕ, ((S.arithmeticAction σ) ^ i) (S.arithmeticAction τ t - t) ∈ M := by
      intro i
      rw [h_iff_hyp_30, map_sub]
      have ha := h_step_hyp_53676 σ h_le_hyp_18 i _ (hAst τ hτ t ht)
      have hb := h_step_hyp_53676 σ h_le_hyp_18 i t ht
      rw [map_sub, show ∀ a b : S.G.CoreArithmeticNs62 S.E, S.arithmeticAction τ' a - S.arithmeticAction τ' b - (a - b) = (S.arithmeticAction τ' a - a) - (S.arithmeticAction τ' b - b)
        from fun a b => by abel]
      exact sub_mem (core_arithmetic_prop_lem_2620 τ' h_step_hyp_50596 h_step_hyp_9990 _ ha) (core_arithmetic_prop_lem_2620 τ' h_step_hyp_50596 h_step_hyp_9990 _ hb)
    have core_arithmetic_eq_lem_15176 : Polynomial.aeval (S.arithmeticAction σ) Φ₀ (S.arithmeticAction τ t - t) ∈ M := by
      rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
      exact M.sum_mem fun i _ => by rw [LinearMap.smul_apply]; exact M.zsmul_mem (h_step_hyp_61512 i) _
    exact (h_iff_hyp_30 _).1 core_arithmetic_eq_lem_15176

end Corollaries.LogCotangent
