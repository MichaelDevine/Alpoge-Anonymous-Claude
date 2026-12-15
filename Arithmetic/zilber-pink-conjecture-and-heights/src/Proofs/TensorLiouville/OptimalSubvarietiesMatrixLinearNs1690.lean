import Proofs.TensorLiouville.OptimalSubvarietiesPolynomialRingsMem

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

def MatrixLinearNs1690 (cls : ArtinGaloisNs950) (g r M n : ℕ) : Prop := ∀ 𝔲 (D : TensorLiouvilleNs16 g r M 𝔲) 𝔮 T₀, ConvexMeasureNs1540 𝔮 T₀ → subsetEqualIndicator g 𝔲 ≤ 𝔮 →
  cls g r M 𝔲 (abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔮 T₀)) → finrankDef_12 𝔮 T₀ < n + Module.finrank ℚ 𝔲 →
  ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → ArtinGaloisNs1088 (g + r)) q, (∀ m, p m ∈ absDef_574 g r) →
    (∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔮 T₀)) → D.MatrixLinearNs2860 F.AlgebraicNumbers 𝒰 p q →
    ∀ᶠ m in (𝒰 : Filter ℕ), D.tensorLiouvilleDef_90 (D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers q) ≤ D.tensorLiouvilleDef_90 (D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (p m))

theorem tensor_liouville_mem_lem_50 (l : coreArithmeticDef_1042) {𝔲 : Sub r} {𝔥 : Lie (g + r)} (h : subsetEqualIndicator g 𝔲 ≤ 𝔥) (hp : ∀ A ∈ 𝔥, IsTensorLiouvilleExistsPred10 A) :
    ∀ S ∈ 𝔲, S.IsSymm := fun S hS => by
  obtain ⟨h1, c, hc⟩ := hp _ (h (((l.val_fld_388 g r).2.2.1 𝔲 _).2 ⟨S, hS, rfl⟩))
  obtain ⟨a, v, S', -, hs, e⟩ := ((l.val_fld_388 g r).2.1 ℚ _ (-c)).1 ⟨h1, by simpa using hc⟩
  rw [(((l.val_fld_388 g r).1 ℚ 0 (-c) 0 0 a 0 v S S').2.1.1 e).2.2.2]; exact hs

theorem finrank_eq_lem_272 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) {M : ℕ} {𝔲 : Sub r} {D : TensorLiouvilleNs16 g r M 𝔲} (ha : D.WittSubspaceNs1056) {T : ArtinGaloisNs1088 (g + r)}
    (hT : T ∈ absDef_574 g r) : D.tensorLiouvilleDef_90 (D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers T) = (finrankDef_12 (tensorLiouvilleDef_70 𝔲 T) T : ℤ) - Module.finrank ℚ 𝔲 - D.mvpolyPolyIdealDef_142 T := by
  have e : D.mvpolyPolyIdealDef_142 T = D.matrixLinearDef_510 (D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers T) := rfl
  rw [TensorLiouvilleNs16.artin_galois_eq_of_abs_lem_16 G ha.1 F.AlgebraicNumbers hT, ← TensorLiouvilleNs16.finrank_eq_lem_24 l ha hT, e]; push_cast; ring

theorem matrix_linear_eq_lem_192 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) {cls : ArtinGaloisNs950} (st : CoreArithmeticNs50 cls) {M n : ℕ} (alg : ∀ 𝔲 (D : TensorLiouvilleNs16 g r M 𝔲), D.WittSubspaceNs1056)
    (ih : MatrixLinearNs1690 cls g r M n) {𝔲 val_fld_1400 : Sub r} {D : TensorLiouvilleNs16 g r M 𝔲} {D₁ : TensorLiouvilleNs16 g r M val_fld_1400} {𝔮 h_ideal_hyp_114 𝔟 val_fld_1926 : Lie (g + r)}
    {T₀ q q' : ArtinGaloisNs1088 (g + r)} (h₀ : ConvexMeasureNs1540 𝔮 T₀) (hn : finrankDef_12 𝔮 T₀ < n + 1 + Module.finrank ℚ 𝔲) (le : h_ideal_hyp_114 ≤ 𝔮)
    (s : ConvexMeasureNs80 h_ideal_hyp_114 𝔟 val_fld_1926 val_fld_1400) (hu : subsetEqualIndicator g 𝔲 ≤ 𝔟) (hc : cls g r M val_fld_1400 (abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔮 T₀))) (hq : ConvexMeasureNs1540 h_ideal_hyp_114 q)
    (hb : Module.finrank ℚ 𝔲 < finrankDef_12 𝔟 q) (w : q' ∈ submoduleAbsDef 𝔟 q) (artin_galois_le_lem_2152 : ConvexMeasureNs1540 val_fld_1926 q') {𝒰 : Ultrafilter ℕ} {a a' : ℕ → ArtinGaloisNs1088 (g + r)}
    (lim : D₁.MatrixLinearNs2860 F.AlgebraicNumbers 𝒰 a' q') (ev : ∀ᶠ m in (𝒰 : Filter ℕ), a' m ∈ submoduleAbsDef 𝔟 (a m) ∧ a m ∈ absDef_574 g r ∧ ConvexMeasureNs1540 val_fld_1926 (a' m) ∧
      D₁.mvpolyPolyIdealDef_142 (a' m) = 0 ∧ finrankDef_12 𝔟 q + D₁.mvpolyPolyIdealDef_142 q' + D.mvpolyPolyIdealDef_142 (a m) ≤ finrankDef_12 (𝔟 ⊓ tensorLiouvilleDef_70 𝔲 (a m)) (a m) + D.mvpolyPolyIdealDef_142 q) :
    ∀ᶠ m in (𝒰 : Filter ℕ), D.tensorLiouvilleDef_90 (D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers q) ≤ D.tensorLiouvilleDef_90 (D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (a m)) := by
  obtain ⟨a'', h1, h2⟩ := artin_galois_eventually_lem_126 (P := fun x => ConvexMeasureNs1540 val_fld_1926 x) (Q := fun m x => x = a' m)
    (ev.mono fun m h => ⟨_, h.2.2.1, rfl⟩)
  have lim' : D₁.MatrixLinearNs2860 F.AlgebraicNumbers 𝒰 a'' q' := lim.congr (h2.mono fun m h => by
    rw [← h]; exact ⟨artin_galois_mem_lem_1320 _ _ (h1 m).1, artin_galois_mem_lem_1320 _ _ (h1 m).1⟩)
  obtain ⟨m1, log_sum_prod_exists_lem, -⟩ := l.val_fld_3704 g r _ _ _ 𝔲 val_fld_1400 q q' s hu hq w artin_galois_le_lem_2152
  have e1 := h₀.submodule_mem_lem_382 l (hq.up le h₀.2.1)
  have e2 := finrank_submodule_le_lem_6 le q
  have matrix_linear_eq_lem_9940 := finrank_submodule_le_lem_6 (inf_le_left : 𝔟 ⊓ tensorLiouvilleDef_70 𝔲 q ≤ 𝔟) q
  have := ih val_fld_1400 D₁ val_fld_1926 q' artin_galois_le_lem_2152 (s.le.2.2.2.trans inf_le_left)
    ((st _ _ _ _ _ hc D₁.symm).1 _ (matrix_linear_subset_lem_24 _ fun T h => h₀.artin_galois_iff_lem_678.2
      ((artin_galois_le_lem_2152.artin_galois_iff_lem_678.1 h).up (s.le.2.2.1.trans le) h₀.2.1))) (by omega) 𝒰 a'' q' (fun m => (h1 m).1)
    (Eventually.of_forall fun m => artin_galois_mem_lem_1248 _ (artin_galois_le_lem_2152.artin_galois_iff_lem_678.2 (h1 m))) lim'
  filter_upwards [this, h2, ev] with m hm e h
  obtain ⟨x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306, core_arithmetic_le_lem_2382⟩ := h
  have am : ConvexMeasureNs1540 h_ideal_hyp_114 (a m) := ⟨core_arithmetic_le_lem_5742, hq.2.1, by
    simpa using (core_arithmetic_le_lem h_ideal_hyp_114).sub_mem (linear_recurrence_iff_lem_90 s.le.2.2.1 core_arithmetic_le_lem_5916.2.2) (linear_recurrence_iff_lem_90 s.le.1 x1.2)⟩
  obtain ⟨abelian_heights_eq_lem_2914, -⟩ := l.val_fld_3704 g r _ _ _ 𝔲 val_fld_1400 _ _ s hu am x1 core_arithmetic_le_lem_5916
  rw [e, finrank_eq_lem_272 G l (alg _ _) artin_galois_le_lem_2152.1, finrank_eq_lem_272 G l (alg _ _) core_arithmetic_le_lem_5916.1] at hm
  rw [finrank_eq_lem_272 G l (alg _ _) hq.1, finrank_eq_lem_272 G l (alg _ _) core_arithmetic_le_lem_5742]
  omega

theorem polynomial_rings_eq_of_mvpoly_poly_lem_692 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (k : CoreArithmeticStruct312) (b : IsFinrankExistsPred178) (witt_tendsto_eq_lem : IsMatrixLinearExistsPred488) (wz : IsDisjointCardExistsPred) (IsNormAbsLtPred : IsAbsExistsPred366) : ComplexAnalyticStruct := by
  intro cls st ar g
  refine ConvexMeasureNs412.mono (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (b.val_fld_284 g) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (b.val_fld_5882 g) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (b.val_fld_5582 g) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (wz g) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (IsNormAbsLtPred g)
    (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (b.val_fld_638 g) (ar g))))))) ?_
  rintro M hM ⟨⟨c, 𝒯, hg⟩, mu, al, wz, IsNormAbsLtPred, pr, ar⟩ r
  have alg : ∀ 𝔲 (D : TensorLiouvilleNs16 g r M 𝔲), D.WittSubspaceNs1056 := al r
  have coreArithmeticDef_2492 := b.val_fld_5832 g r M c 𝒯 hg
  have pl := fun (𝒰 : Ultrafilter ℕ) (p : ℕ → ArtinGaloisNs1088 (g + r)) => witt_tendsto_eq_lem g r M c 𝒯 hg F.AlgebraicNumbers 𝒰 p inferInstance le_rfl
  have h_step_hyp_49436 : ∀ 𝔲 (D : TensorLiouvilleNs16 g r M 𝔲), ∀ T ∈ absDef_574 g r, D.mvpolyPolyIdealDef_142 T = artinGaloisDef_56 F.AlgebraicNumbers (D.θ T) := fun 𝔲 D T hT =>
    (((b.val_fld_6416 g r M c 𝒯 hg 𝔲 D).2.1 F.AlgebraicNumbers).2.2 T hT).2.2.1 inferInstance
  have main : ∀ n, MatrixLinearNs1690 cls g r M n := by
    intro n
    induction n with
    | zero =>
      intro 𝔲 D 𝔮 T₀ h₀ hu _ hn
      have := (((l.val_fld_3830 g r).2.2 T₀ h₀.1).2.2.2.2.2 𝔲 D.symm).2.2.1
      have := finrank_submodule_le_lem_6 hu T₀
      omega
    | succ n ih =>
      intro 𝔲 D 𝔮 T₀ h₀ hu hc hn 𝒰
      have hs := (alg 𝔲 D).1
      have sl : ∀ 𝔟 T, ConvexMeasureNs1540 (𝔮 ⊓ 𝔟.normalizer) T → 𝔟 ≤ 𝔮 → subsetEqualIndicator g 𝔲 ≤ 𝔟 → ∃ val_fld_1926 val_fld_1400, ConvexMeasureNs80 (𝔮 ⊓ 𝔟.normalizer) 𝔟 val_fld_1926 val_fld_1400 ∧
          cls g r M val_fld_1400 (abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔮 T₀)) ∧ Nonempty (TensorLiouvilleNs16 g r M val_fld_1400) := fun 𝔟 T hT h1 h2 => by
        have sum_mem_lem_1264 := hT.up inf_le_left h₀.2.1
        obtain ⟨val_fld_1926, val_fld_1400, s, c'⟩ := (st _ _ _ _ _ hc D.symm).2.2.1 𝔮 _ 𝔟 T hT inf_le_left sum_mem_lem_1264 (by rw [h₀.closed_eq_lem_28 sum_mem_lem_1264])
          (le_inf h1 𝔟.le_normalizer) inf_le_right h2
        exact ⟨val_fld_1926, val_fld_1400, s, c', mu r val_fld_1400 (tensor_liouville_mem_lem_50 l ((s.le.2.2.2.trans inf_le_right).trans h1) h₀.2.1)⟩
      have pos : ∀ (p : ℕ → ArtinGaloisNs1088 (g + r)) q, (∀ m, p m ∈ absDef_574 g r) →
          (∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔮 T₀) ∧ 0 < D.mvpolyPolyIdealDef_142 (p m)) → D.MatrixLinearNs2860 F.AlgebraicNumbers 𝒰 p q →
          ∀ᶠ m in (𝒰 : Filter ℕ), D.tensorLiouvilleDef_90 (D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers q) ≤ D.tensorLiouvilleDef_90 (D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (p m)) := by
        intro p q hp ev lim
        have hl := (((pl 𝒰 p hp).2 𝔲 D).2 q lim).1
        obtain ⟨z, -, hz⟩ := (Ultrafilter.eventually_exists_mem_iff (P := fun z m => D.mvpolyPolyIdealDef_142 (p m) = z)
          (Set.finite_Iic (D.mvpolyPolyIdealDef_142 q))).1 (hl.mono fun m h => ⟨_, D.tensor_liouville_le_lem_152 G (abs_eq_lem_836 (core_arithmetic_mem_lem_608 _ _ _ _) h), rfl⟩)
        obtain ⟨a₀, h1, h2⟩ := artin_galois_eventually_lem_126 (P := fun x => ConvexMeasureNs1540 𝔮 x ∧ D.mvpolyPolyIdealDef_142 x = z)
          (Q := fun m x => D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers x = D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (p m)) ((ev.and hz).mono fun m h => by
            obtain ⟨⟨⟨γ, hγ, T, hT, e⟩, -⟩, complexAnalyticDef_58⟩ := h
            have : D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (p m) = D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers T := by rw [e]; exact artin_galois_eq_lem_7520 _ (D.combinatorics_graph_prop_lem_1018 G l hγ hT.1)
            exact ⟨T, ⟨h₀.artin_galois_iff_lem_678.1 hT, by rw [← complexAnalyticDef_58]; unfold TensorLiouvilleNs16.mvpolyPolyIdealDef_142; rw [this]⟩, this.symm⟩)
        have z0 : 0 < z := by
          obtain ⟨m, ⟨-, h⟩, e⟩ := (ev.and hz).exists
          omega
        obtain ⟨𝔟, q₁, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500⟩ := wz r 𝔲 D 𝔮 𝒰 a₀ z hu z0 h1
        obtain ⟨val_fld_1926, val_fld_1400, s, c', ⟨D₁⟩⟩ := sl 𝔟 q₁ polynomial_rings_eq_lem_3516 polynomial_rings_eq_lem_4406 mvpoly_poly_eq_lem_1986
        obtain ⟨a, a', q', w, artin_galois_le_lem_2152, lim', matrix_linear_ne_zero_of_mvpoly_poly_lem_16⟩ := val_fld_2500 val_fld_1926 val_fld_1400 D₁ s
        have tendsto_eq_lem_480 : D.MatrixLinearNs2860 F.AlgebraicNumbers 𝒰 a₀ q := lim.congr (h2.mono fun m h =>
          ⟨by rw [← h]; exact artin_galois_mem_lem_1320 _ _ (h1 m).1.1, by rw [h]; exact artin_galois_mem_lem_1320 _ _ (hp m)⟩)
        have := matrix_linear_eq_lem_192 G l st alg ih (D := D) h₀ hn inf_le_left s mvpoly_poly_eq_lem_1986 c' polynomial_rings_eq_lem_3516 core_arithmetic_le_lem_4402 w artin_galois_le_lem_2152 lim' (a := a) (matrix_linear_ne_zero_of_mvpoly_poly_lem_16.mono fun m h =>
          ⟨h.2.1, h.2.2.1.1, h.2.2.2.1, h.2.2.2.2.1, by
            have : D.mvpolyPolyIdealDef_142 (a m) = z := by rw [← (h1 m).2]; unfold TensorLiouvilleNs16.mvpolyPolyIdealDef_142; rw [h.1]
            rw [this]; exact h.2.2.2.2.2⟩)
        rw [polynomial_rings_exists_lem_690.artin_galois_eq_lem_1960 tendsto_eq_lem_480]
        filter_upwards [this, matrix_linear_ne_zero_of_mvpoly_poly_lem_16, h2] with m x y e
        rwa [y.1, e] at x
      intro p q hp ev lim
      rcases 𝒰.em fun m => 0 < D.mvpolyPolyIdealDef_142 (p m) with h | h
      · exact pos p q hp (ev.and h) lim
      have hl := (((pl 𝒰 p hp).2 𝔲 D).2 q lim).1
      have cS := TensorLiouvilleNs16.tensor_liouville_prop_lem_214 G hs (⟨𝔮, T₀, h₀, hu, rfl⟩ : D.PolynomialRingsNs272 _)
      have integralDef_36 : D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers q ⊆ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔮 T₀) := abs_eq_lem_836 cS (lim.convex_measure_mem_lem_12 cS ev)
      have BinaryPolynomial := G.f.val_fld_3504 _ _ _ D.θ D.𝒯 D.model
      rcases 𝒰.em fun m => D.CoreArithmeticNs78 (D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers q) (p m) with hj | hj
      · obtain ⟨a, h1, h2⟩ := artin_galois_eventually_lem_126 (P := fun x => x ∈ D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers q ∧ 0 < D.mvpolyPolyIdealDef_142 x)
          (Q := fun m x => p m ∈ D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers x ∧ D.tensorLiouvilleDef_90 (D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers x) ≤ D.tensorLiouvilleDef_90 (D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (p m)))
          ((hj.and h).mono fun m hm => by
            obtain ⟨⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66, h_le_hyp_11112⟩, h0⟩ := hm
            obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := BinaryPolynomial.1 W F.AlgebraicNumbers abelianHeightsDef_260 artin_galois_eq_lem_2002
            have e : D.matrixLinearDef_510 W ≤ D.matrixLinearDef_510 (D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers x) := D.tensor_liouville_le_lem_152 G core_arithmetic_le_lem_5742
            have matrix_linear_eq_lem_8308 : D.matrixLinearDef_510 (D.coreArithmeticDef_62 x) ≤ D.matrixLinearDef_510 (D.coreArithmeticDef_62 (p m)) + D.matrixLinearDef_510 W := h_le_hyp_11112 x x1
            have e0 : D.matrixLinearDef_510 (D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (p m)) = 0 := Nat.eq_zero_of_not_pos h0
            refine ⟨x, ⟨complexAnalyticDef_128 x1, lt_of_lt_of_le complexAnalyticDef_66 e⟩, core_arithmetic_le_lem_5742 complexAnalyticDef_38, ?_⟩
            rw [TensorLiouvilleNs16.artin_galois_eq_of_abs_lem_16 G hs F.AlgebraicNumbers (complexAnalyticDef_128 x1).1, TensorLiouvilleNs16.artin_galois_eq_of_abs_lem_16 G hs F.AlgebraicNumbers (hp m)]
            omega)
        have := pos a q (fun m => (h1 m).1.1) (Eventually.of_forall fun m => ⟨integralDef_36 (h1 m).1, (h1 m).2⟩)
          (lim.up (h2.mono fun m y => ⟨(h1 m).1, y.1⟩))
        filter_upwards [this, h2] with m x y using x.trans y.2
      obtain ⟨t, t1, t2, matrix_linear_le_lem_2088⟩ := tensor_liouville_subset_lem_6 (D.polynomial_rings_prop_lem_686 G) (core_arithmetic_mem_lem_608 (absDef_574 g r) D.θ F.AlgebraicNumbers q) F.AlgebraicNumbers.zero_mem
      obtain ⟨E, CoreArithmeticNs3744, E2, PolynomialRingsNs606⟩ := artin_galois_le_lem_1054 (t1.insert _) (Set.insert_subset (artin_galois_mem_lem_34 hM) t2)
      have coreArithmeticDef_800 : F.Closed2 (absDef_574 g r) (F.IsMvpolyPolyCoeffExistsPred32 D.θ E) (D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers q) :=
        polynomial_rings_prop_lem_1004 ((Set.subset_insert _ _).trans E2) matrix_linear_le_lem_2088
      have prop_fld_264 := E2 (Set.mem_insert _ _)
      obtain ⟨c₁, k₁, hA⟩ := ar r 𝔲 D E _ CoreArithmeticNs3744 prop_fld_264 coreArithmeticDef_800 ((st _ _ _ _ _ hc D.symm).1 _ integralDef_36)
      have mvpoly_poly_inj_eq_lem_2 : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ c₀ i, D.θ (p m) i / D.θ (p m) c₀ ∈ F.AlgebraicNumbers := h.mono fun m h0 =>
        (artin_galois_iff_lem_814 k.hRK (D.matrix_linear_ne_zero_of_matrix_lem_2 (hp m))).1 (by rw [← h_step_hyp_49436 _ _ _ (hp m)]; omega)
      have MatrixLinearNs1854 := G.f.val_fld_6206 _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs
      rcases 𝒰.em fun m => ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → ∀ p', F.ArtinGaloisNs4 (absDef_574 g r) D.θ σ (p m) p' →
        ∀ d, F.PolynomialRingsDegreesNs E d (D.θ p') → D.CoreArithmeticNs2664 (D.coreArithmeticDef_62 p') (c₁ * d ^ k₁) with hx | hx
      · have fin := k.val_fld_2140 _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs (IsNormAbsLtPred r 𝔲 D) E (artin_galois_eq_lem_2002.mono PolynomialRingsNs606).to_subtype prop_fld_264 _ coreArithmeticDef_800 c₁ k₁
        obtain ⟨S, -, hS⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun S m => S = D.coreArithmeticDef_62 (p m)) fin).1 (by
          filter_upwards [hl, mvpoly_poly_inj_eq_lem_2, hj, hx] with m x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 core_arithmetic_le_lem_306
          exact ⟨_, ⟨p m, x1, fun c₀ i => artin_galois_le_lem_1196 E (core_arithmetic_le_lem_5742 c₀ i), core_arithmetic_le_lem_5916, rfl, core_arithmetic_le_lem_306⟩, rfl⟩)
        obtain ⟨m₀, e₀⟩ := hS.exists
        have coreArithmeticDef_2286 : D.PolynomialRingsNs272 S := by rw [e₀]; exact (hs.least _ (hp m₀)).1.1
        have convexMeasureDef_518 : q ∈ S := lim.convex_measure_mem_lem_12 (TensorLiouvilleNs16.tensor_liouville_prop_lem_214 G hs coreArithmeticDef_2286) (hS.mono fun m e => by rw [e]; exact (hs.least _ (hp m)).1.2)
        have e1 : D.matrixLinearDef_510 (D.coreArithmeticDef_62 q) ≤ D.matrixLinearDef_510 S := D.tensor_liouville_le_lem_152 G ((hs.least q lim.1).2 ⟨coreArithmeticDef_2286, convexMeasureDef_518⟩)
        filter_upwards [hS, h] with m e h0
        have e0 : D.matrixLinearDef_510 (D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (p m)) = 0 := Nat.eq_zero_of_not_pos h0
        rw [TensorLiouvilleNs16.artin_galois_eq_of_abs_lem_16 G hs F.AlgebraicNumbers lim.1, TensorLiouvilleNs16.artin_galois_eq_of_abs_lem_16 G hs F.AlgebraicNumbers (hp m), ← e]
        omega
      obtain ⟨𝒩, h_step_hyp_2374, h_mem_hyp_2676⟩ := artin_galois_eq_lem_3146 G l hg coreArithmeticDef_2492 h₀ c₁
      have polynomial_rings_eq_of_mvpoly_poly_lem_288 : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ h_step_hyp_35684 ∈ 𝒩, ∃ x, (ConvexMeasureNs1540 𝔮 x ∧ ArtinGaloisNs1668 h_step_hyp_35684 x ∧ subsetEqualIndicator g 𝔲 ≤ h_step_hyp_35684 ∧
          submoduleAbsDef h_step_hyp_35684 x ⊆ submoduleAbsDef (tensorLiouvilleDef_70 𝔲 x) x ∧ Module.finrank ℚ 𝔲 < finrankDef_12 h_step_hyp_35684 x ∧ D.mvpolyPolyIdealDef_142 x = 0 ∧ x ∈ D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers q) ∧
          D.core_arithmetic_eq_lem_236 E x = D.core_arithmetic_eq_lem_236 E (p m) ∧ D.matrixLinearDef_510 (D.coreArithmeticDef_62 x) = D.matrixLinearDef_510 (D.coreArithmeticDef_62 (p m)) := by
        filter_upwards [hl, mvpoly_poly_inj_eq_lem_2, hj, hx] with m x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 core_arithmetic_le_lem_306
        simp only [not_forall] at core_arithmetic_le_lem_306
        obtain ⟨σ, hσ, p', c1, d, hd, core_arithmetic_le_lem_4224⟩ := core_arithmetic_le_lem_306
        obtain ⟨d1, d2⟩ := (MatrixLinearNs1854.2.2 σ (hσ _ prop_fld_264)).2 _ _ c1
        obtain ⟨d3, core_arithmetic_le_lem_3474⟩ := d2 E hσ
        obtain ⟨combinatorics_graph_eq_lem_3330, matrix_eq_zero_lem_198⟩ := core_arithmetic_le_lem_3474 _ coreArithmeticDef_800
        obtain ⟨σ', p'', 𝔫, hσ', c2, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ := (hA d p' (combinatorics_graph_eq_lem_3330.1 x1) hd fun j => core_arithmetic_le_lem_5916 (matrix_eq_zero_lem_198 j)).resolve_left core_arithmetic_le_lem_4224
        obtain ⟨e1, e2⟩ := (MatrixLinearNs1854.2.2 σ' (hσ' _ prop_fld_264)).2 _ _ c2
        obtain ⟨matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := e2 E hσ'
        have v'' := (matrix_linear_eq_lem_662 _ coreArithmeticDef_800).1.1 (combinatorics_graph_eq_lem_3330.1 x1)
        obtain ⟨h_step_hyp_35684, m', γ, hγ, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := h_mem_hyp_2676 p'' (integralDef_36 v'') 𝔫 n1 polynomial_rings_le_lem_1756
        have h_step_hyp_32914 := tensor_liouville_eq_lem_816 l hγ
        have par := D.combinatorics_graph_prop_lem_1018 G l hγ n1.1
        obtain ⟨h_step_hyp_54694, h_step_hyp_42528⟩ := matrix_linear_exists_lem_996 G γ 𝔫
        obtain ⟨t1, -, t2, matrix_linear_le_lem_2088⟩ := (matrix_linear_dvd_lem_14 G l h_step_hyp_32914 h_step_hyp_42528).2.2 _ n1.1
        obtain ⟨-, -, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402⟩ := (matrix_linear_dvd_lem_14 G l h_step_hyp_32914 (tensor_liouville_prop_lem_220 G l h_step_hyp_32914 𝔲 n1.1)).2.2 _ n1.1
        have lq : D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (arithmeticAction γ.1 p'') = D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers p'' := artin_galois_eq_lem_7520 _ par
        refine ⟨h_step_hyp_35684, m', _, ⟨g1, g2, artin_galois_eq_lem_10278 𝔲 polynomial_rings_not_lem_24, by rw [coreArithmeticDef_2204, ← matrix_linear_lt_lem_352]; exact Set.image_mono convexMeasureDef_106, ?_, ?_, ?_⟩, ?_, ?_⟩
        · have := (tensor_liouville_le_lem_246 l (t1 n1) g2 (by rw [coreArithmeticDef_2204, t2])).trans (finrank_submodule_le_lem_6 inf_le_right _)
          omega
        · have : D.mvpolyPolyIdealDef_142 p'' = 0 := by
            rw [h_step_hyp_49436 _ _ _ n1.1]; exact (artin_galois_iff_lem_814 k.hRK (D.matrix_linear_ne_zero_of_matrix_lem_2 n1.1)).2 (tensor_liouville_mem_lem_4 c2 (tensor_liouville_mem_lem_4 c1 core_arithmetic_le_lem_5742))
          rw [← this]; unfold TensorLiouvilleNs16.mvpolyPolyIdealDef_142; rw [lq]
        · have y : arithmeticAction γ.1 p'' ∈ D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers p'' := by rw [← lq]; exact artin_galois_mem_lem_1320 _ _ g1.1
          exact abs_eq_lem_836 (core_arithmetic_mem_lem_608 _ _ _ _) v'' y
        · exact (artin_galois_eq_lem_7520 _ par).trans (matrix_linear_eq_lem_9940.trans d3)
        · have a1 := TensorLiouvilleNs16.finrank_eq_lem_24 l (alg 𝔲 D) g1.1
          have a2 := TensorLiouvilleNs16.finrank_eq_lem_24 l (alg 𝔲 D) n1.1
          have a3 : D.matrixLinearDef_510 (D.coreArithmeticDef_62 p'') = D.matrixLinearDef_510 (D.coreArithmeticDef_62 (p m)) := e1.trans d1
          omega
      obtain ⟨h_step_hyp_35684, -, ideal_lt_lem_4⟩ := (Ultrafilter.eventually_exists_mem_iff h_step_hyp_2374).1 polynomial_rings_eq_of_mvpoly_poly_lem_288
      obtain ⟨a, h1, h2⟩ := artin_galois_eventually_lem_126 ideal_lt_lem_4
      have nb : ∀ m, ArtinGaloisNs1668 (h_step_hyp_35684 ⊓ 𝔮) (a m) := fun m => ((l.val_fld_546 g r h_step_hyp_35684 _ (h1 m).2.1).2.2.2.1 𝔮 ((h1 m).1.matrix_linear_prop_lem_2132 l)).1
      have a1 : ∀ m, ConvexMeasureNs1540 (𝔮 ⊓ (h_step_hyp_35684 ⊓ 𝔮).normalizer) (a m) := fun m => (h1 m).1.tensor_liouville_le_lem_206 l (nb m)
      have ub : subsetEqualIndicator g 𝔲 ≤ h_step_hyp_35684 ⊓ 𝔮 := le_inf (h1 0).2.2.1 hu
      obtain ⟨val_fld_1926, val_fld_1400, s, c', ⟨D₁⟩⟩ := sl _ (a 0) (a1 0) inf_le_right ub
      choose a' w' h_step_hyp_59112 _ using fun m => s.ex (a m) (a1 m)
      obtain ⟨q₁, hq₁, q₁', h_step_hyp_27734, c₀, h_step_hyp_55408, n0, h_ne_zero_hyp_1888, h_step_hyp_59436⟩ := (pl 𝒰 a fun m => (a1 m).1).1 a' fun m => (h_step_hyp_59112 m).1
      obtain ⟨-, 𝒬, CoreArithmeticNs1878, IsValProdExistsPred⟩ := pr r _ _ val_fld_1926 val_fld_1400 _ _ s (a1 0) (w' 0) (h_step_hyp_59112 0)
      obtain ⟨γ, hγ, γ', hγ', r1, r2, matrix_linear_le_lem_238⟩ := (IsValProdExistsPred q₁ hq₁ q₁' h_step_hyp_27734).1 fun P hP => by
        obtain ⟨o, e, he⟩ := CoreArithmeticNs1878 P hP
        have := (tensor_liouville_eq_lem_482 h_step_hyp_59436 P o).2 (Eventually.of_forall fun m => by
          have z := (IsValProdExistsPred _ (a1 m).1 _ (h_step_hyp_59112 m).1).2 ⟨1, one_mem _, 1, one_mem _, by rw [core_arithmetic_eq_lem_248]; exact a1 m,
            by rw [core_arithmetic_eq_lem_248]; exact h_step_hyp_59112 m, by rw [core_arithmetic_eq_lem_248, core_arithmetic_eq_lem_248]; exact w' m⟩ P hP
          exact (tensor_liouville_eq_of_mvpoly_poly_lem_4 he _ _ _ _).trans (by rw [z, mul_zero]))
        exact (mul_eq_zero.1 ((tensor_liouville_eq_of_mvpoly_poly_lem_4 he _ _ _ _).symm.trans this)).resolve_left
          (pow_ne_zero _ (inv_ne_zero (mul_ne_zero n0 h_ne_zero_hyp_1888)))
      have L1 : D.MatrixLinearNs2860 F.AlgebraicNumbers 𝒰 a (arithmeticAction γ.1 q₁) :=
        (((pl 𝒰 a fun m => (a1 m).1).2 𝔲 D).1 q₁ hq₁ c₀ n0 (h_step_hyp_59436.comp Sum.inl)).matrix_linear_eq_of_matrix_lem_4 r1.1 (D.combinatorics_graph_prop_lem_1018 G l hγ hq₁)
      have L2 : D₁.MatrixLinearNs2860 F.AlgebraicNumbers 𝒰 a' (arithmeticAction γ'.1 q₁') :=
        (((pl 𝒰 a' fun m => (h_step_hyp_59112 m).1).2 val_fld_1400 D₁).1 q₁' h_step_hyp_27734 h_step_hyp_55408 h_ne_zero_hyp_1888 (h_step_hyp_59436.comp Sum.inr)).matrix_linear_eq_of_matrix_lem_4 r2.1 (D₁.combinatorics_graph_prop_lem_1018 G l hγ' h_step_hyp_27734)
      have artin_galois_prop_of_mvpoly_poly_lem_374 : ∀ x x', ConvexMeasureNs1540 (𝔮 ⊓ (h_step_hyp_35684 ⊓ 𝔮).normalizer) x → x' ∈ submoduleAbsDef (h_step_hyp_35684 ⊓ 𝔮) x → ConvexMeasureNs1540 val_fld_1926 x' → D₁.mvpolyPolyIdealDef_142 x' ≤ D.mvpolyPolyIdealDef_142 x :=
        fun x x' core_arithmetic_le_lem_1694 y2 h_val_hyp_172 => by
          rw [h_step_hyp_49436 _ _ _ core_arithmetic_le_lem_1694.1, h_step_hyp_49436 _ _ _ h_val_hyp_172.1]
          exact artin_galois_le_lem_2340 k.hRK (D.matrix_linear_ne_zero_of_matrix_lem_2 core_arithmetic_le_lem_1694.1) (D₁.matrix_linear_ne_zero_of_matrix_lem_2 h_val_hyp_172.1) ((pr r _ _ val_fld_1926 val_fld_1400 _ _ s core_arithmetic_le_lem_1694 y2 h_val_hyp_172).1 𝔲 D D₁ ub)
      have artin_galois_eq_lem_2904 : ∀ m, finrankDef_12 (h_step_hyp_35684 ⊓ 𝔮) (arithmeticAction γ.1 q₁) = finrankDef_12 (h_step_hyp_35684 ⊓ 𝔮) (a m) := fun m => by
        have core_arithmetic_le_lem_1694 := (l.val_fld_3704 g r _ _ _ 𝔲 val_fld_1400 _ _ s ub r1 matrix_linear_le_lem_238 r2).2.1
        have y2 := (l.val_fld_3704 g r _ _ _ 𝔲 val_fld_1400 _ _ s ub (a1 m) (w' m) (h_step_hyp_59112 m)).2.1
        have h_val_hyp_172 := r1.submodule_mem_lem_382 l (a1 m)
        have IsWittSubspaceLtPred50 := r2.submodule_mem_lem_382 l (h_step_hyp_59112 m)
        omega
      have h_step_hyp_15952 : ∀ m, finrankDef_12 h_step_hyp_35684 (a m) ≤ finrankDef_12 (h_step_hyp_35684 ⊓ 𝔮 ⊓ tensorLiouvilleDef_70 𝔲 (a m)) (a m) := fun m =>
        (tensor_liouville_le_lem_246 l (h1 m).2.1 ((((l.val_fld_3830 g r).2.2 _ (h1 m).1.1).2.2.2.2.2 𝔲 D.symm).1.matrix_linear_prop_lem_2132 l) (h1 m).2.2.2.1).trans
          (finrank_submodule_le_lem_6 (le_inf (le_inf inf_le_left (inf_le_right.trans (sup_le ((h1 m).1.matrix_linear_le_lem_1848 l) hu))) inf_le_right) _)
      have key := matrix_linear_eq_lem_192 G l st alg ih (D := D) h₀ hn inf_le_left s ub c' r1 (by
          have core_arithmetic_le_lem_1694 := h_step_hyp_15952 0
          have y2 := finrank_submodule_le_lem_6 (inf_le_left : h_step_hyp_35684 ⊓ 𝔮 ⊓ tensorLiouvilleDef_70 𝔲 (a 0) ≤ _) (a 0)
          have h_val_hyp_172 := (h1 0).2.2.2.2.1
          have IsWittSubspaceLtPred50 := artin_galois_eq_lem_2904 0
          omega) matrix_linear_le_lem_238 r2 L2 (a := a) (Eventually.of_forall fun m => ⟨w' m, (a1 m).1, h_step_hyp_59112 m, by
          have core_arithmetic_le_lem_1694 := artin_galois_prop_of_mvpoly_poly_lem_374 _ _ (a1 m) (w' m) (h_step_hyp_59112 m)
          have y2 := (h1 m).2.2.2.2.2.1
          omega, by
          have core_arithmetic_le_lem_1694 := artin_galois_prop_of_mvpoly_poly_lem_374 _ _ r1 matrix_linear_le_lem_238 r2
          have y2 := artin_galois_eq_lem_2904 m
          have h_val_hyp_172 := h_step_hyp_15952 m
          have IsWittSubspaceLtPred50 := finrank_submodule_le_lem_6 (inf_le_left : h_step_hyp_35684 ⊓ 𝔮 ≤ h_step_hyp_35684) (a m)
          have h_eventually_hyp_96 := (h1 m).2.2.2.2.2.1
          omega⟩)
      have sub : D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (arithmeticAction γ.1 q₁) ⊆ D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers q := abs_eq_lem_836 (core_arithmetic_mem_lem_608 _ _ _ _)
        (L1.convex_measure_mem_lem_12 (core_arithmetic_mem_lem_608 _ _ _ _) (Eventually.of_forall fun m => (h1 m).2.2.2.2.2.2))
      have tendstoDef_22 : D.MatrixLinearNs2860 E 𝒰 a q := (lim.ideal_prime_eq_zero_lem PolynomialRingsNs606).congr (h2.mono fun m y =>
        ⟨by rw [← y.1]; exact artin_galois_mem_lem_1320 _ _ (a1 m).1, by rw [y.1]; exact artin_galois_mem_lem_1320 _ _ (hp m)⟩)
      have h_step_hyp_49130 : q ∈ D.core_arithmetic_eq_lem_236 E (arithmeticAction γ.1 q₁) := by rw [tendstoDef_22.artin_galois_eq_lem_1960 (L1.ideal_prime_eq_zero_lem PolynomialRingsNs606)]; exact artin_galois_mem_lem_1320 _ _ lim.1
      have val_fld_864 := artin_galois_le_lem_1860 k.hRK (D.matrix_linear_ne_zero_of_matrix_lem_2 lim.1) h_step_hyp_49130
      have prod_eq_lem_152 : ∀ T ∈ absDef_574 g r, D.mvpolyPolyIdealDef_142 T = artinGaloisDef_56 E (D.θ T) := fun T hT => by
        rw [h_step_hyp_49436 _ _ _ hT]
        exact ((k.hRK _ _ E _ _ (D.matrix_linear_ne_zero_of_matrix_lem_2 hT) (D.matrix_linear_ne_zero_of_matrix_lem_2 hT)).2.2.2 F.AlgebraicNumbers PolynomialRingsNs606).2 fun t ht => artin_galois_le_lem_1196 E ht
      have eq : D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (arithmeticAction γ.1 q₁) = D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers q := by
        by_contra coeff_ne_zero_of_val_lem
        have dq := (b.val_fld_6416 g r M c 𝒯 hg 𝔲 D).1
        have : D.mvpolyPolyIdealDef_142 (arithmeticAction γ.1 q₁) < D.mvpolyPolyIdealDef_142 q := ((G.f.val_fld_2810 _ _ _ (D.polynomial_rings_prop_lem_686 G)).2.2.2.2 _
          (BinaryPolynomial.2 dq F.AlgebraicNumbers inferInstance _ r1.1).1).2 _ (BinaryPolynomial.2 dq F.AlgebraicNumbers inferInstance _ lim.1).1 (sub.ssubset_of_ne coeff_ne_zero_of_val_lem)
        rw [prod_eq_lem_152 _ r1.1, prod_eq_lem_152 _ lim.1] at this
        omega
      rw [← eq]
      filter_upwards [key, h2, h] with m x y h0
      have e0 : D.matrixLinearDef_510 (D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (p m)) = 0 := Nat.eq_zero_of_not_pos h0
      have e1 : D.matrixLinearDef_510 (D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (a m)) = 0 := (h1 m).2.2.2.2.2.1
      have e2 := y.2
      rw [TensorLiouvilleNs16.artin_galois_eq_of_abs_lem_16 G hs F.AlgebraicNumbers (a1 m).1] at x
      rw [TensorLiouvilleNs16.artin_galois_eq_of_abs_lem_16 G hs F.AlgebraicNumbers (hp m)]
      omega
  intro 𝔲 D 𝒰 p q hp lim hc
  obtain ⟨𝔮, T, h1, h2, h3, h4⟩ := (st _ _ _ _ _ hc D.symm).2.1
  exact main (finrankDef_12 𝔮 T + 1) 𝔲 D 𝔮 T h1 h2 h4 (by omega) 𝒰 p q hp
    ((((pl 𝒰 p hp).2 𝔲 D).2 q lim).1.mono fun m h => h3 ⟨h, hp m⟩) lim
end OptimalSubvarieties
