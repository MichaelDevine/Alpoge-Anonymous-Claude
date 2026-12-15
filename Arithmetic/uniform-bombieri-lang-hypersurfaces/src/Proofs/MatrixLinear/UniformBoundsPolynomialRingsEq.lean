import Proofs.ArtinGalois.UniformBoundsPolynomialRingsNs1928
import Proofs.ArtinGalois.UniformBoundsSubmodule248
import Proofs.CoreArithmetic.MatrixLinearNs2412CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open IntermediateField GT ArtinGaloisNs3042 Submodule Set Filter
open MatrixLinearNs2160.MatrixLinearNs718 (MatrixLinearNs718 MatrixLinearNs240 CombinatoricsGraphNs812 PolynomialRingsNs1156 matrixLinearDef_666 ArtinGaloisNs2824 IsPolynomialRingsExistsPred102)
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6)
open DynamicalSetting (ArtinGaloisStruct462)
theorem ArtinGaloisNs.polynomial_rings_eq_lem_3886 {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] (h : ArtinGaloisNs ArtinGaloisStruct462 K) : PolynomialRingsNs1660 ArtinGaloisStruct462 K :=
  { submoduleDef_248 ArtinGaloisStruct462 K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
theorem ArtinGaloisNs1316.matrix_linear_exists_lem {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (h : ArtinGaloisNs1316 z D) : MatrixLinearNs718 z D :=
  ⟨h.dual, h.tb.1, h.fin, h.sum_exists_lem_6⟩
theorem matrix_linear_eq_lem_6718 {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] [DecidableEq κ] {y : κ → R} {D : κ → Derivation Ω R R} (h : ArtinGaloisNs1316 y D) :
    deriv_dvd_lem (D ·) (Option.elim · 1 y) = 1 := by
  rw [deriv_dvd_lem, ← Matrix.det_submatrix_equiv_self (Equiv.optionEquivSumPUnit.{0} κ).symm]
  refine Eq.trans (congrArg Matrix.det (show _ = Matrix.fromBlocks 1 0 (.of fun _ => y) 1 from ?_)) (by rw [Matrix.det_fromBlocks_zero₁₂]; simp)
  ext (a | a) (b | b) <;> simp [h.dual, Matrix.one_apply]
theorem prod_eq_lem_320 {Ω R L I : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] [DecidableEq I] (ι : I → R →ₐ[Ω] L) {n : ℕ} (g : Fin n → R) :
    span Ω (range fun J : I → Fin n => ∏ i, ι i (g (J i))) = ∏ i, (coreArithmeticDef_62 Ω g).map (ι i).toLinearMap := by
  simp only [coreArithmeticDef_62, Submodule.map_span]
  rw [Submodule.prod_span]
  congr 1
  ext a
  rw [Set.mem_fintype_prod]
  refine ⟨fun ⟨J, e⟩ => ⟨_, fun i => ⟨_, ⟨J i, rfl⟩, rfl⟩, e⟩, fun ⟨f, p, e⟩ => ?_⟩
  choose c q r using p
  choose J s using q
  exact ⟨J, (Finset.prod_congr rfl fun i _ => (congrArg (ι i) (s i)).trans (r i)).trans e⟩

section
variable {Ω R τ κ : Type} [Field Ω] [Field R] [Algebra ArtinGaloisStruct462 Ω] [Algebra Ω R] [Algebra ArtinGaloisStruct462 R] [Fintype τ] [Fintype κ] [DecidableEq τ] [DecidableEq κ]
  (W : CoreArithmeticNs2910 ArtinGaloisStruct462) (t : τ → Ω) (y : κ → R) (m N ρ : ℕ) (E V : Submodule Ω R) (K : ℕ → Submodule Ω R) (p : ℕ)
def MatrixLinearNs1734 [ArtinGaloisNs2824 (W Ω p) (W R p)] (C : PolynomialRingsNs1156 (W R p) →+ PolynomialRingsNs1156 (W R p)) (J : ℕ) (F : ℕ → Submodule (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W R p))) (n : ℕ → ℕ) : Prop :=
  F 0 = IsPolynomialRingsExistsPred102 _ _ E ∧ ∀ a, n a ≤ ρ ∧ IsPolynomialRingsExistsPred102 _ _ E ≤ F a ∧ F a ≤ IsPolynomialRingsExistsPred102 _ _ V ∧ CoreArithmeticEvalNs p (matrixLinearDef_666 _ ∘ y) C (F a ^ (J - n a) * IsPolynomialRingsExistsPred102 _ _ (K (n a))) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def CombinatoricsGraphNs618 (G : Set R) : Prop := ∃ (_ : ArtinGaloisNs2824 (W Ω p) (W R p)) (C : _) (j J : ℕ) (F : _) (n : _), MatrixLinearNs240 p (matrixLinearDef_666 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C ∧ p = m * j + 1 ∧
  J + N = (m - 1) * j + 1 ∧ MatrixLinearNs1734 W y ρ E V K p C J F n ∧ G = matrix_linear_eq_lem_78 W V p (F ρ)
end
theorem matrix_linear_eq_lem_3290 : IsArtinGaloisEqPred1798 := by
  intro matrixLinearDef_1116 _ pow model cert init fin mvpoly_poly_deriv_eq_lem_24 matrix_linear_eq_lem_1168 matrix_linear_le_lem_1930 artin_galois_eq_lem_1022 matrix_linear_eq_lem_262 Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_hyp_28236 tb polynomial_rings_eq_lem_7266 polynomial_rings_eq_lem_2166 gt W hW
  have := submoduleDef_248 ArtinGaloisStruct462 Ω
  obtain ⟨M, x, θ, e, N, finrankDef_12⟩ := model Ω R polynomial_rings_eq_lem_7266.fg κ y D polynomial_rings_eq_lem_7266 gt
  obtain ⟨m, hm⟩ : ∃ m, m = e * (Fintype.card κ + 2) + 1 := ⟨_, rfl⟩
  have m1 : 1 < m := hm ▸ Nat.succ_lt_succ (Nat.mul_pos finrankDef_12.pos (Nat.succ_pos _))
  have matrix_linear_le_lem_368 := (cert Ω R polynomial_rings_eq_lem_7266.fg κ y D polynomial_rings_eq_lem_7266 M x θ e N finrankDef_12).2
  obtain ⟨V, hV⟩ : ∃ V : Submodule Ω R, ∀ g, g ∈ V ↔ ArtinGaloisNs636 D m (fun _ => 1) g := ⟨_, fun _ => submodule_iff_lem_30⟩
  have polynomial_rings_eq_lem_1896 : V.FG := by
    obtain ⟨δ, d0, c, n, μ, h⟩ := fin Ω R polynomial_rings_eq_lem_7266.fg κ y D polynomial_rings_eq_lem_7266 Empty Empty.elim
    refine ((((fg_span ((finite_range y).insert 1)).pow (c * (m + 0 + 1))).mul (artin_galois_eq_lem_3712 μ)).map (LinearMap.mulLeft Ω (δ ^ (m + 0 + 1))⁻¹)).of_le fun g p =>
      ⟨_, h m 0 g (by simpa only [pow_zero] using (hV g).1 p), inv_mul_cancel_left₀ (pow_ne_zero _ d0) g⟩
  have artinGaloisDef_1580 := h_step_hyp_28236.trans polynomial_rings_eq_lem_7266.fg
  obtain ⟨D₀, f₀, -⟩ := (matrixLinearDef_1116 ArtinGaloisStruct462 Ω h_step_hyp_28236 τ t tb).1
  obtain ⟨D', f', -⟩ := (matrixLinearDef_1116 ArtinGaloisStruct462 R artinGaloisDef_1580 _ _ (artin_galois_prop_lem_1352 tb polynomial_rings_eq_lem_7266.tb)).1
  obtain ⟨l, K, hl, ch, hK, d, matrixLinearDef_510, d0, abelianHeightsDef_568⟩ := mvpoly_poly_deriv_eq_lem_24 Ω R polynomial_rings_eq_lem_7266.fg κ y D polynomial_rings_eq_lem_7266 M x θ e N finrankDef_12 τ (fun a => (D' (.inl a)).restrictScalars ℤ) V m (Module.finrank Ω V + 1)
    (fun a c => ⟨_, ((f₀.ArtinGaloisStruct12 f' c).1 a).symm⟩) polynomial_rings_eq_lem_1896 (zero_lt_one.trans m1)
  have ρV := Nat.lt_add_one (Module.finrank Ω V)
  generalize Module.finrank Ω V + 1 = ρ at hl ch hK ρV
  have wt : ∀ i, e * (m * l) + i * m = m * (e * l + i) := fun i => by ring
  have sd : ∀ i ≤ ρ, i * m * (Fintype.card κ + 1) ≤ m * l := fun i h => by
    rw [mul_comm i, mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ h).trans hl)
  have artinGaloisDef_710 : ∀ i ≤ ρ, (K i).FG := fun i h => (artin_galois_eq_lem_2874 _ x θ _ _).of_le (hK i h)
  have tac_step_34 := matrix_linear_le_lem_1930 Ω R τ κ t y D h_step_hyp_28236 tb polynomial_rings_eq_lem_7266 polynomial_rings_eq_lem_2166 gt W hW m m1 (e * l) ρ V K polynomial_rings_eq_lem_1896 hV fun i h => ⟨artinGaloisDef_710 i h, fun g p => wt i ▸ matrix_linear_le_lem_368 _ _ (sd i h) g (hK i h p)⟩
  have ld := matrix_linear_eq_lem_1168 Ω R τ κ t y D h_step_hyp_28236 tb polynomial_rings_eq_lem_7266 polynomial_rings_eq_lem_2166 gt W hW M x θ e N l (K 0) finrankDef_12 m hm d matrixLinearDef_510 d0 abelianHeightsDef_568
  obtain ⟨l₀, b₀, n₀, g₀, s₀, t₀, h₀⟩ := init ArtinGaloisStruct462 Ω R τ κ t y D h_step_hyp_28236 tb polynomial_rings_eq_lem_7266 polynomial_rings_eq_lem_2166 gt M x θ e N finrankDef_12 (Fintype.card κ + 2) 1 (by omega) _ le_rfl
  choose h_step_hyp_62784 wittSumDef_2 h_eq_hyp_4836 convexMeasureDef_680 submoduleMatrixSubmoduleDef _ hK' using fun i : Fin (ρ + 1) =>
    init ArtinGaloisStruct462 Ω R τ κ t y D h_step_hyp_28236 tb polynomial_rings_eq_lem_7266 polynomial_rings_eq_lem_2166 gt M x θ e N finrankDef_12 _ _ (sd i i.is_le) _ (hK i i.is_le)
  have MvpolyPolyStruct214 : IsMultiplicativeSpectrumPoint Ω (D ·) x θ (Fintype.card κ + 2) 1 ≤ V := fun g p => (hV g).2 (hm ▸ matrix_linear_le_lem_368 _ 1 (by omega) g p)
  have h_step_hyp_17430 : ∀ a ∈ range x, θ ^ (Fintype.card κ + 2) * a ∈ IsMultiplicativeSpectrumPoint Ω (D ·) x θ (Fintype.card κ + 2) 1 := fun a h => by
    choose J matrix_eq_zero_lem_168 using fun o : Option κ => finrankDef_12.mem (show o.elim 1 y ∈ insert 1 (range y) by
      cases o
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    rw [IsMultiplicativeSpectrumPoint, show Fintype.card κ + 2 - 1 * (Fintype.card κ + 1) = 1 by omega, pow_one, pow_one]
    have w : (1 : R) ∈ ArtinGaloisNs2734 Ω (D ·) x := Submodule.subset_span ⟨J, (congrArg _ (funext matrix_eq_zero_lem_168)).trans (matrix_linear_eq_lem_6718 polynomial_rings_eq_lem_7266)⟩
    simpa only [mul_one] using Submodule.mul_mem_mul (Submodule.mul_mem_mul (mem_span_singleton_self (θ ^ (Fintype.card κ + 2))) w) (show a ∈ coreArithmeticDef_62 Ω x from Submodule.subset_span h)
  rw [← hm] at h₀
  generalize IsMultiplicativeSpectrumPoint Ω (D ·) x θ (Fintype.card κ + 2) 1 = E at ld s₀ MvpolyPolyStruct214 h_step_hyp_17430
  have ev := artin_galois_eq_lem_1022 Ω R τ κ t y D h_step_hyp_28236 tb polynomial_rings_eq_lem_7266 polynomial_rings_eq_lem_2166 gt W hW m m1 (e * l) ρ E V K D' f' polynomial_rings_eq_lem_1896 ρV MvpolyPolyStruct214 ch tac_step_34 ld
  obtain ⟨lb, b, -, hb⟩ := ((finite_range b₀).union (finite_iUnion fun i => finite_range (wittSumDef_2 i))).fin_param
  have core_arithmetic_exists_lem_50 := pow_ne_zero (Fintype.card κ + 2) finrankDef_12.ne
  have x1 := h_step_hyp_17430 1 (finrankDef_12.mem (.inl rfl))
  have := h_step_hyp_28236.polynomial_rings_eq_lem_3886
  have := artinGaloisDef_1580.polynomial_rings_eq_lem_3886
  have key : ∀ p, ∃ G : Set R, (∀ g, (g ∈ E → g ∈ W R p → g ∈ G) ∧ (g ∈ G → g ∈ V ∧ g ∈ W R p)) ∧
      ((∃ G, CombinatoricsGraphNs618 W t y m (e * l) ρ E V K p G) → CombinatoricsGraphNs618 W t y m (e * l) ρ E V K p G) := fun p => by
    by_cases h : ∃ G, CombinatoricsGraphNs618 W t y m (e * l) ρ E V K p G
    · obtain ⟨G, h⟩ := h
      refine ⟨G, ?_, fun _ => h⟩
      obtain ⟨_, C, j, J, F, n, -, -, -, q, rfl⟩ := h
      exact fun g => ⟨fun a c => ⟨MvpolyPolyStruct214 a, c, (q.2 ρ).2.1 (Submodule.subset_span ⟨g, a, rfl⟩)⟩, fun a => ⟨a.1, a.2.1⟩⟩
    · exact ⟨{g | g ∈ E ∧ g ∈ W R p}, fun g => ⟨And.intro, fun a => ⟨MvpolyPolyStruct214 a.1, a.2⟩⟩, fun a => (h a).elim⟩
  choose G hG absDef_436 using key
  have ex : ∀ᶠ p in CombinatoricsGraphNs812, p % m = 1 → CombinatoricsGraphNs618 W t y m (e * l) ρ E V K p (G p) := by
    filter_upwards [ev, (MatrixLinearNs2160.MatrixLinearNs2412.matrix_linear_eq_lem_7804 W hW Ω R).1, (MatrixLinearNs2160.MatrixLinearNs2412.matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 R).1, (MatrixLinearNs2160.MatrixLinearNs2412.matrix_linear_eq_lem_8648 W hW R R).2 _ _ D' f'.matrix_linear_exists_lem, MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs996.prime_eventually_lem_2,
      (eventually_ge_atTop (m * (e * l) + 1)).filter_mono (inf_le_left : CombinatoricsGraphNs812 ≤ atTop)] with p a ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _, _⟩ c pp matrixLinearDef_900 h
    obtain ⟨D₁, fr, -⟩ := c
    obtain ⟨C, hC⟩ := MatrixLinearNs2160.MatrixLinearNs718.matrix_linear_eq_lem_536 p (PolynomialRingsNs1156 (W ArtinGaloisStruct462 p)) _ _ _ D₁ pp fr
    have e1 : p = m * (p / m) + 1 := h ▸ (Nat.div_add_mod p m).symm
    have e2 : e * l ≤ (m - 1) * (p / m) + 1 := ((Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right (matrixLinearDef_900.trans_eq e1)) (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_succ _)
    obtain ⟨F, n, q⟩ := a C _ _ hC e1 (Nat.sub_add_cancel e2)
    exact absDef_436 p ⟨_, _, C, _, _, F, n, hC, e1, Nat.sub_add_cancel e2, q, rfl⟩
  refine ⟨m, m1, (Fintype.card τ + 1) * m, lb, b, E, V, G, polynomial_rings_eq_lem_1896, fun z => core_arithmetic_exists_lem_50 (by simpa [z] using x1), MvpolyPolyStruct214, top_unique (finrankDef_12.top.ge.trans (IntermediateField.adjoin.mono _ _ _ fun a h =>
    ⟨_, h_step_hyp_17430 a h, _, x1, by rw [mul_one, mul_div_cancel_left₀ _ core_arithmetic_exists_lem_50]⟩)), fun g => (hV g).1, hG, fun I _ _ L _ _ _ _ ι tensorPower => ?_⟩
  have witt_subspace_eq_lem_3180 := matrix_linear_eq_lem_262 Ω R τ κ t y D h_step_hyp_28236 tb polynomial_rings_eq_lem_7266 polynomial_rings_eq_lem_2166 gt W hW I L ι tensorPower V
  have gen : ∀ {n w c l' : ℕ} {b' : Fin l' → Ω} (g : Fin n → R), range b' ⊆ range b → (∀ J : I → Fin n, CoreArithmeticNs3170 ArtinGaloisStruct462 t y ι w c b' (∏ i, ι i (g (J i)))) →
      ∃ U : Submodule ArtinGaloisStruct462 L, U.FG ∧ span Ω U = ∏ i, (coreArithmeticDef_62 Ω g).map (ι i).toLinearMap ∧ ∀ f ∈ U, CoreArithmeticNs3170 ArtinGaloisStruct462 t y ι w c b f := fun g r h =>
    ⟨_, fg_span (finite_range _), (span_span_of_tower _ _ _).trans (prod_eq_lem_320 ι g), fun f q => submodule_iff_lem_52.1
      (Submodule.span_le.2 (range_subset_iff.2 fun J => submodule_iff_lem_52.2 ((h J).mono le_rfl r)) q)⟩
  obtain ⟨c₀, h₀⟩ := h₀ I
  obtain ⟨M₀, a1, a2, a3⟩ := gen g₀ (hb ▸ subset_union_left) (h₀ L ι tensorPower)
  rw [s₀] at a2
  have : ∀ i, ∃ U : Submodule ArtinGaloisStruct462 L, i ≤ ρ → (K i).FG ∧ U.FG ∧ span Ω U = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ U, CoreArithmeticNs3170 ArtinGaloisStruct462 t y ι (m * (e * l + i)) c' b g := fun i => by
    by_cases h : i ≤ ρ
    · obtain ⟨c, q⟩ := hK' ⟨i, Nat.lt_succ_of_le h⟩ I
      obtain ⟨U, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := gen _ (hb ▸ (subset_iUnion (fun i => range (wittSumDef_2 i)) _).trans subset_union_right) (q L ι tensorPower)
      exact ⟨U, fun _ => ⟨artinGaloisDef_710 i h, u1, by rw [core_arithmetic_eq_lem_20322, submoduleMatrixSubmoduleDef], c, wt i ▸ wittMvpolyPolyDef_84⟩⟩
    · exact ⟨⊥, fun a => (h a).elim⟩
  choose 𝒦 h_step_hyp_13302 using this
  have it : ∀ a, ∃ M : Submodule ArtinGaloisStruct462 L, M.FG ∧ (∀ g ∈ M, CoreArithmeticNs3170 ArtinGaloisStruct462 t y ι m (max (c₀ - a) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      PolynomialRingsNs1928 W t y m (e * l) fun p _ C J => ∀ F n, MatrixLinearNs1734 W y ρ E V K p C J F n → MatrixLinearNs1724 W ι p (matrix_linear_eq_lem_78 W V p (F a)) M := fun a => by
    induction a with
    | zero =>
      refine ⟨M₀, a1, fun g q => ⟨(a3 g q).mono (le_max_left _ _) subset_rfl, Finset.prod_le_prod' (fun i _ => Submodule.map_mono MvpolyPolyStruct214) (a2.le (Submodule.subset_span q))⟩, ?_⟩
      filter_upwards [(witt_subspace_eq_lem_3180 M₀ polynomial_rings_eq_lem_1896 a1).1 E MvpolyPolyStruct214 a2] with p h _ C j J _ _ _ F n q
      rw [q.1]
      exact h
    | succ a ih =>
      obtain ⟨M, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := ih
      obtain ⟨M', v1, v2, v3⟩ := (witt_subspace_eq_lem_3180 M polynomial_rings_eq_lem_1896 u1).2 m m1 (e * l) ρ _ lb b K 𝒦 (t₀.trans (hb ▸ subset_union_left)) tac_step_34 h_step_hyp_13302 core_arithmetic_eq_lem_20322
      refine ⟨M', v1, fun g q => ⟨(v2 g q).1.mono (by omega) subset_rfl, (v2 g q).2⟩, ?_⟩
      filter_upwards [wittMvpolyPolyDef_84, v3] with p h h' _ C j J c1 c2 matrix_linear_eq_lem_12938 F n q
      exact h' C j J c1 c2 matrix_linear_eq_lem_12938 _ (q.2 a).1 _ (q.2 a).2.2.1 _ (q.2 (a + 1)).2.2.1 (q.2 a).2.2.2.1 (h C j J c1 c2 matrix_linear_eq_lem_12938 F n q)
  obtain ⟨M, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := it (c₀ + ρ)
  refine ⟨M, u1, fun g q => ⟨(core_arithmetic_eq_lem_20322 g q).1.mono (by omega) subset_rfl, (core_arithmetic_eq_lem_20322 g q).2⟩, ?_⟩
  filter_upwards [wittMvpolyPolyDef_84, ex] with p h h' pm
  obtain ⟨_, C, j, J, F, n, c1, c2, matrix_linear_eq_lem_12938, q, h_le_hyp_10430⟩ := h' pm
  change MatrixLinearNs1724 W ι p (G p) M
  rw [h_le_hyp_10430, ← (q.2 _).2.2.2.2 (Nat.le_add_left ρ c₀)]
  exact h C j J c1 c2 matrix_linear_eq_lem_12938 F n q
end UniformBounds
