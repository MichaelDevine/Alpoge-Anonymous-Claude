import Proofs.ArtinGalois.UniformBoundsArtinGaloisEq
import Proofs.MatrixLinear.UniformBoundsPolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs1160PolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace UniformBounds.ArtinGaloisNs1160
open IntermediateField GT ArtinGaloisNs3042 Submodule Set Filter
open MatrixLinearNs2160.MatrixLinearNs718 (MatrixLinearNs718 MatrixLinearNs240 CombinatoricsGraphNs812 PolynomialRingsNs1156 matrixLinearDef_666 ArtinGaloisNs2824 IsPolynomialRingsExistsPred102)
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6)
open DynamicalSetting (ArtinGaloisStruct462)
theorem artin_galois_eq_lem_6258 : UniformBounds.IsArtinGaloisEqPred834 := by
  intro matrixLinearDef_1116 val_exists_lem_172 fin matrix_linear_eq_lem_10120 matrix_linear_mem_lem_714 artin_galois_eq_lem_6522 artin_galois_eq_lem_2332 artin_galois_eq_lem_8278 matrix_linear_eq_lem_14000 Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ h_step_hyp_28236 tb polynomial_rings_eq_lem_7266 polynomial_rings_eq_lem_2166 sys W hW
  have := submoduleDef_248 ArtinGaloisStruct462 Ω
  obtain ⟨m₀, m0, n, s, s0, hs, subsetLogPrice⟩ := artin_galois_prop_of_mvpoly_poly_lem_186 matrix_linear_eq_lem_10120 polynomial_rings_eq_lem_7266 sys.matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨M, a, c, x, θ, yx, top, core_arithmetic_exists_lem_50, a0, c0, hx, ld⟩ := artin_galois_eq_lem_6522 Ω R τ κ t y D μ h_step_hyp_28236 tb polynomial_rings_eq_lem_7266 polynomial_rings_eq_lem_2166 sys W hW m₀ m0 n s s0 (fun i => (hs i).2) subsetLogPrice
  obtain ⟨h_prime_spectrum_hyp_2, wK⟩ := IsConvexMeasureLtPred44 matrix_linear_eq_lem_10120 polynomial_rings_eq_lem_7266 val_exists_lem_172 m0 hs hx yx
  replace h_prime_spectrum_hyp_2 := h_prime_spectrum_hyp_2 a
  have m1 : 1 < m₀ * (c * a + 1) := (Nat.succ_lt_succ (Nat.mul_pos c0 a0)).trans_le (Nat.le_mul_of_pos_left _ m0)
  generalize m₀ * (c * a + 1) = m at ld h_prime_spectrum_hyp_2 m1
  obtain ⟨IsCombinatoricsGraphLePred60, x', hx'⟩ := sys.fin
  obtain ⟨V, polynomial_rings_eq_lem_1896, hV⟩ := submodule_iff_lem_86 matrix_linear_eq_lem_10120 polynomial_rings_eq_lem_7266 fin hx' m
  have artinGaloisDef_1580 := h_step_hyp_28236.trans polynomial_rings_eq_lem_7266.fg
  obtain ⟨D₀, f₀, -⟩ := (matrixLinearDef_1116 ArtinGaloisStruct462 Ω h_step_hyp_28236 τ t tb).1
  obtain ⟨D', f', -⟩ := (matrixLinearDef_1116 ArtinGaloisStruct462 R artinGaloisDef_1580 _ _ (artin_galois_prop_lem_1352 tb polynomial_rings_eq_lem_7266.tb)).1
  obtain ⟨c', d, d0, hc⟩ := matrix_linear_mem_lem_714 Ω R M x θ core_arithmetic_exists_lem_50 (yx (.inl rfl)) top τ (fun a => (D' (.inl a)).restrictScalars ℤ) V (Module.finrank Ω V + 1) (fun a c => ⟨_, ((f₀.ArtinGaloisStruct12 f' c).1 a).symm⟩) polynomial_rings_eq_lem_1896
  have ρV := Nat.lt_add_one (Module.finrank Ω V)
  generalize Module.finrank Ω V + 1 = ρ at hc ρV
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * Fintype.card κ * ρ + c' + 1 := ⟨_, rfl⟩
  obtain ⟨K, ch, hK, abelianHeightsDef_568⟩ := hc (m * q)
  replace ld := ld q d d0 (K 0) abelianHeightsDef_568
  have polynomial_rings_lt_lem_158 : ∀ i, 0 < m * (m₀ * c * q + i) := fun i => Nat.mul_pos (by omega) ((Nat.mul_pos (Nat.mul_pos m0 c0) (by omega)).trans_le (Nat.le_add_right _ _))
  have h_le_hyp_3260 : ∀ i ≤ ρ, ∀ g ∈ K i, MatrixLinearNs556 D μ.mvpoly_poly_eq_lem (m * (m₀ * c * q + i)) (fun _ => 1) g ∧ IsPolynomialRingsEqPred564 D (m * (m₀ * c * q + i)) g := fun i h g p =>
    wK (m * q) c' (m * i) _ (by
      rw [hq, mul_add, mul_add, mul_left_comm]
      exact (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_add_right _ _)) (by ring) (polynomial_rings_lt_lem_158 i) g (hK i h p)
  generalize m₀ * c * q = N at ld polynomial_rings_lt_lem_158 h_le_hyp_3260
  have artinGaloisDef_710 : ∀ i ≤ ρ, (K i).FG := fun i h => ((fg_span_singleton _).mul ((artin_galois_eq_lem_3712 x).pow _)).of_le (hK i h)
  have tac_step_34 := artin_galois_eq_lem_2332 Ω R τ κ t y D μ h_step_hyp_28236 tb polynomial_rings_eq_lem_7266 polynomial_rings_eq_lem_2166 sys W hW m m1 N ρ V K polynomial_rings_eq_lem_1896 hV fun i h => ⟨artinGaloisDef_710 i h, fun g p => (h_le_hyp_3260 i h g p).1⟩
  have init : ∀ w > 0, ∀ U : Submodule Ω R, U.FG → (∀ g ∈ U, MatrixLinearNs556 D μ.mvpoly_poly_eq_lem w (fun _ => 1) g ∧ IsPolynomialRingsEqPred564 D w g) → ∃ (l : ℕ) (b : Fin l → Ω) (n : ℕ) (g : Fin n → R), coreArithmeticDef_62 Ω g = U ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I], ∃ c, IsMatrixLinearPropPred30 ArtinGaloisStruct462 Ω R I fun _ _ _ _ _ ι => ∀ J : I → Fin n, IsPolynomialRingsEqPred186 ArtinGaloisStruct462 μ t y ι w c b (∏ i, ι i (g (J i))) := fun w h U f p => by
    obtain ⟨n, g, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 f
    obtain ⟨l, b, r⟩ := sys.IsCoeffAbsExistsPred4 w h n g fun i => p _ (e.le (Submodule.subset_span ⟨i, rfl⟩))
    exact ⟨l, b, n, g, e, r⟩
  obtain ⟨l₀, b₀, n₀, g₀, s₀, h₀⟩ := init m (by omega) _ (((fg_span_singleton _).mul (artin_galois_eq_lem_3712 s)).mul ((artin_galois_eq_lem_3712 x).pow _)) h_prime_spectrum_hyp_2
  choose h_step_hyp_62784 wittSumDef_2 h_eq_hyp_4836 convexMeasureDef_680 submoduleMatrixSubmoduleDef hK' using fun i : Fin (ρ + 1) => init _ (polynomial_rings_lt_lem_158 i) _ (artinGaloisDef_710 i i.is_le) (h_le_hyp_3260 i i.is_le)
  have h_step_hyp_17430 : ∀ g ∈ range s, θ ^ a * g ∈ span Ω {θ ^ a} * coreArithmeticDef_62 Ω s * coreArithmeticDef_62 Ω x ^ a := fun g h => by
    simpa only [one_pow, mul_one] using Submodule.mul_mem_mul (Submodule.mul_mem_mul (mem_span_singleton_self (θ ^ a)) (show g ∈ coreArithmeticDef_62 Ω s from Submodule.subset_span h))
      (Submodule.pow_mem_pow _ (show 1 ∈ coreArithmeticDef_62 Ω x from Submodule.subset_span (yx (.inl rfl))) a)
  generalize span Ω {θ ^ a} * coreArithmeticDef_62 Ω s * coreArithmeticDef_62 Ω x ^ a = E at ld s₀ h_prime_spectrum_hyp_2 h_step_hyp_17430
  have MvpolyPolyStruct214 : E ≤ V := fun g p => (hV g).2 (h_prime_spectrum_hyp_2 g p).1
  have PolynomialRingsNs1206 : E ≠ ⊥ := fun z => s0 (funext fun i => (mul_eq_zero.1 ((Submodule.mem_bot Ω).1 (z.le (h_step_hyp_17430 _ ⟨i, rfl⟩)))).resolve_left (pow_ne_zero a core_arithmetic_exists_lem_50))
  have CoreArithmeticNs3744 : IsSubmoduleAbsExistsPred18 Ω (E : Set R) := top_unique (subsetLogPrice.ge.trans (IntermediateField.adjoin.mono _ _ _ fun _ ⟨g, p, g', p', e⟩ =>
    ⟨_, h_step_hyp_17430 g p, _, h_step_hyp_17430 g' p', e.trans (mul_div_mul_left _ _ (pow_ne_zero a core_arithmetic_exists_lem_50)).symm⟩))
  have ev := artin_galois_eq_lem_8278 Ω R τ κ t y D μ h_step_hyp_28236 tb polynomial_rings_eq_lem_7266 polynomial_rings_eq_lem_2166 sys W hW m m1 N ρ E V K D' f' polynomial_rings_eq_lem_1896 ρV MvpolyPolyStruct214 ch tac_step_34 ld
  obtain ⟨lb, b, -, hb⟩ := (((finite_range t).union (finite_range b₀)).union (finite_iUnion fun i => finite_range (wittSumDef_2 i))).fin_param
  have := h_step_hyp_28236.polynomial_rings_eq_lem_3886
  have := artinGaloisDef_1580.polynomial_rings_eq_lem_3886
  have key : ∀ p, ∃ G : Set R, (∀ g, (g ∈ E → g ∈ W R p → g ∈ G) ∧ (g ∈ G → g ∈ V ∧ g ∈ W R p)) ∧
      ((∃ G, CombinatoricsGraphNs618 W t y m N ρ E V K p G) → CombinatoricsGraphNs618 W t y m N ρ E V K p G) := fun p => by
    by_cases h : ∃ G, CombinatoricsGraphNs618 W t y m N ρ E V K p G
    · obtain ⟨G, h⟩ := h
      refine ⟨G, ?_, fun _ => h⟩
      obtain ⟨_, C, j, J, F, n, -, -, -, q, rfl⟩ := h
      exact fun g => ⟨fun a c => ⟨MvpolyPolyStruct214 a, c, (q.2 ρ).2.1 (Submodule.subset_span ⟨g, a, rfl⟩)⟩, fun a => ⟨a.1, a.2.1⟩⟩
    · exact ⟨{g | g ∈ E ∧ g ∈ W R p}, fun g => ⟨And.intro, fun a => ⟨MvpolyPolyStruct214 a.1, a.2⟩⟩, fun a => (h a).elim⟩
  choose G hG absDef_436 using key
  have ex : ∀ᶠ p in CombinatoricsGraphNs812, p % m = 1 → CombinatoricsGraphNs618 W t y m N ρ E V K p (G p) := by
    filter_upwards [ev, (MatrixLinearNs2160.MatrixLinearNs2412.matrix_linear_eq_lem_7804 W hW Ω R).1, (MatrixLinearNs2160.MatrixLinearNs2412.matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 R).1, (MatrixLinearNs2160.MatrixLinearNs2412.matrix_linear_eq_lem_8648 W hW R R).2 _ _ D' f'.matrix_linear_exists_lem, MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs996.prime_eventually_lem_2,
      (eventually_ge_atTop (m * N + 1)).filter_mono (inf_le_left : CombinatoricsGraphNs812 ≤ atTop)] with p a ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _, _⟩ c pp matrixLinearDef_900 h
    obtain ⟨D₁, fr, -⟩ := c
    obtain ⟨C, hC⟩ := MatrixLinearNs2160.MatrixLinearNs718.matrix_linear_eq_lem_536 p (PolynomialRingsNs1156 (W ArtinGaloisStruct462 p)) _ _ _ D₁ pp fr
    have e1 : p = m * (p / m) + 1 := h ▸ (Nat.div_add_mod p m).symm
    have e2 : N ≤ (m - 1) * (p / m) + 1 := ((Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right (matrixLinearDef_900.trans_eq e1)) (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_succ _)
    obtain ⟨F, n, q⟩ := a C _ _ hC e1 (Nat.sub_add_cancel e2)
    exact absDef_436 p ⟨_, _, C, _, _, F, n, hC, e1, Nat.sub_add_cancel e2, q, rfl⟩
  refine ⟨m, m1, (Fintype.card τ + 1) * m, lb, b, E, V, G, polynomial_rings_eq_lem_1896, PolynomialRingsNs1206, MvpolyPolyStruct214, CoreArithmeticNs3744, fun g => (hV g).1, hG, fun I _ _ L _ _ _ _ ι tensorPower => ?_⟩
  have witt_subspace_eq_lem_3180 := matrix_linear_eq_lem_14000 Ω R τ κ t y D μ h_step_hyp_28236 tb polynomial_rings_eq_lem_7266 polynomial_rings_eq_lem_2166 sys W hW I L ι tensorPower V
  have gen : ∀ {n w c l' : ℕ} {b' : Fin l' → Ω} (g : Fin n → R), range b' ⊆ range b → (∀ J : I → Fin n, IsPolynomialRingsEqPred186 ArtinGaloisStruct462 μ t y ι w c b' (∏ i, ι i (g (J i)))) →
      ∃ U : Submodule ArtinGaloisStruct462 L, U.FG ∧ span Ω U = ∏ i, (coreArithmeticDef_62 Ω g).map (ι i).toLinearMap ∧ ∀ f ∈ U, IsPolynomialRingsEqPred186 ArtinGaloisStruct462 μ t y ι w c b f := fun g r h =>
    ⟨_, fg_span (finite_range _), (span_span_of_tower _ _ _).trans (prod_eq_lem_320 ι g), fun f q => artin_galois_eq_lem_10514 matrix_linear_eq_lem_10120 (forall_mem_range.2 fun J => artin_galois_eq_lem_2814 (h J) le_rfl r) q⟩
  obtain ⟨c₀, h₀⟩ := h₀ I
  obtain ⟨M₀, a1, a2, a3⟩ := gen g₀ (hb ▸ subset_union_right.trans subset_union_left) (h₀ L ι tensorPower)
  rw [s₀] at a2
  have : ∀ i, ∃ U : Submodule ArtinGaloisStruct462 L, i ≤ ρ → (K i).FG ∧ U.FG ∧ span Ω U = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ U, IsPolynomialRingsEqPred186 ArtinGaloisStruct462 μ t y ι (m * (N + i)) c' b g := fun i => by
    by_cases h : i ≤ ρ
    · obtain ⟨c, q⟩ := hK' ⟨i, Nat.lt_succ_of_le h⟩ I
      obtain ⟨U, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := gen _ (hb ▸ (subset_iUnion (fun i => range (wittSumDef_2 i)) _).trans subset_union_right) (q L ι tensorPower)
      exact ⟨U, fun _ => ⟨artinGaloisDef_710 i h, u1, by rw [core_arithmetic_eq_lem_20322, submoduleMatrixSubmoduleDef], c, wittMvpolyPolyDef_84⟩⟩
    · exact ⟨⊥, fun a => (h a).elim⟩
  choose 𝒦 h_step_hyp_13302 using this
  have it : ∀ a, ∃ M : Submodule ArtinGaloisStruct462 L, M.FG ∧ (∀ g ∈ M, IsPolynomialRingsEqPred186 ArtinGaloisStruct462 μ t y ι m (max (c₀ - a) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      PolynomialRingsNs1928 W t y m N fun p _ C J => ∀ F n, MatrixLinearNs1734 W y ρ E V K p C J F n → MatrixLinearNs1724 W ι p (matrix_linear_eq_lem_78 W V p (F a)) M := fun a => by
    induction a with
    | zero =>
      refine ⟨M₀, a1, fun g q => ⟨artin_galois_eq_lem_2814 (a3 g q) (le_max_left _ _) subset_rfl, Finset.prod_le_prod' (fun i _ => Submodule.map_mono MvpolyPolyStruct214) (a2.le (Submodule.subset_span q))⟩, ?_⟩
      filter_upwards [(witt_subspace_eq_lem_3180 M₀ polynomial_rings_eq_lem_1896 a1).1 E MvpolyPolyStruct214 a2] with p h _ C j J _ _ _ F n q
      rw [q.1]
      exact h
    | succ a ih =>
      obtain ⟨M, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := ih
      obtain ⟨M', v1, v2, v3⟩ := (witt_subspace_eq_lem_3180 M polynomial_rings_eq_lem_1896 u1).2 m m1 N ρ _ lb b K 𝒦 (hb ▸ subset_union_left.trans subset_union_left) tac_step_34 h_step_hyp_13302 core_arithmetic_eq_lem_20322
      refine ⟨M', v1, fun g q => ⟨artin_galois_eq_lem_2814 (v2 g q).1 (by omega) subset_rfl, (v2 g q).2⟩, ?_⟩
      filter_upwards [wittMvpolyPolyDef_84, v3] with p h h' _ C j J c1 c2 matrix_linear_eq_lem_12938 F n q
      exact h' C j J c1 c2 matrix_linear_eq_lem_12938 _ (q.2 a).1 _ (q.2 a).2.2.1 _ (q.2 (a + 1)).2.2.1 (q.2 a).2.2.2.1 (h C j J c1 c2 matrix_linear_eq_lem_12938 F n q)
  obtain ⟨M, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := it (c₀ + ρ)
  refine ⟨M, u1, fun g q => ⟨artin_galois_eq_lem_2814 (core_arithmetic_eq_lem_20322 g q).1 (by omega) subset_rfl, (core_arithmetic_eq_lem_20322 g q).2⟩, ?_⟩
  filter_upwards [wittMvpolyPolyDef_84, ex] with p h h' pm
  obtain ⟨_, C, j, J, F, n, c1, c2, matrix_linear_eq_lem_12938, q, h_le_hyp_10430⟩ := h' pm
  rw [h_le_hyp_10430, ← (q.2 _).2.2.2.2 (Nat.le_add_left ρ c₀)]
  exact h C j J c1 c2 matrix_linear_eq_lem_12938 F n q
end UniformBounds.ArtinGaloisNs1160
