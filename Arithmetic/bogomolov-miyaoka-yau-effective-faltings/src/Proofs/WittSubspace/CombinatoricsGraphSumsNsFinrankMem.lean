import Proofs.WittSubspace.ParshinMvpolyPolyFinrank
import Proofs.WittSubspace.AbelianHeightsNs112SumMem

noncomputable section

namespace Arithmetic2.Parshin.AbelianHeightsNs112.CombinatoricsGraphSumsNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting WittSubspaceNs2 WittSubspaceLawsNs2 WittSubspaceNs316 EffectiveForm
open scoped Classical

theorem finrank_mem_lem (G : WittSubspaceLawsNs2.PolynomialRingsStruct232) (fn : IsWittSubspaceLePred186) (gb : IsLinIndepMatrixDetExistsPred) (pi : IsExpNormExistsPred10) :
    ∃ c₀ : ℕ × ℕ × ℕ → ℝ, ArtinGaloisNs2378 c₀ ∧ ∀ N₀ N m r : ℕ, m * N₀ ^ 2 + N₀ ≤ N → 0 < m → ∃ A : ℝ, A = c₀ (N₀, m, r) ∧
    IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ P => ∀ (X : Frame ArtinGaloisStruct462 K) (s : ℕ) (b : Fin s → ArtinGaloisStruct462) (V : ℝ),
      MatrixLinearStruct222 P X b N₀ → finrank ArtinGaloisStruct462 (X.R m 0) = r → CoreArithmeticNs2422 X b N m V → FinPlaceStruct2 fun E _ _ _ =>
        ∀ (C : SmoothCurve E) (j : C.field →+* K), CoreArithmeticNs2200 C j → (∀ y, P.WittSubspaceNs42 F y → y ∈ Set.range j) →
          IsInfPlaceMatrixLePred E (Set.range j) X m (finrank ℚ E * (V + A)) := by
  obtain ⟨c, pl, ch, dl⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨G.polynomial_rings_mem_of_has_deriv_deriv_lem, G.place, G.val_fld_4736, G.val_fld_2814⟩
  obtain ⟨c₁, t₁, pi⟩ := pi
  refine ⟨fun p => Real.log p.2.2.factorial + p.2.2 * (c₁ (p.1, p.2.1 * 2) +
    (p.1 ^ 2 * p.2.1 + 1 : ℕ) * Real.log p.1.factorial), ArtinGaloisNs2378.polynomial_rings_eq_lem_6698 (ArtinGaloisNs2378.log_eq_lem_178 (by fun_prop))
      (ArtinGaloisNs2378.polynomial_rings_eq_lem_2186 (by fun_prop) (ArtinGaloisNs2378.polynomial_rings_eq_lem_6698 (by fun_prop) (ArtinGaloisNs2378.polynomial_rings_eq_lem_2186 (by fun_prop) (ArtinGaloisNs2378.log_eq_lem_178 (by fun_prop))))),
    fun N₀ N m r hN hm => ?_⟩
  obtain ⟨A, e₁, hA, hinf⟩ := pi N₀ (m * 2) (by omega)
  set k : ℕ := N₀ ^ 2 * m + 1 with hk
  refine ⟨Real.log r.factorial + r * (A + k * Real.log N₀.factorial), by rw [e₁], ?_⟩
  clear e₁
  rintro F K _ _ _ _ _ _ n P X s b V hP hr ⟨r₀, f₀, Z, i₀, s₀, hV⟩ E _ _ _ C j hj log_height_finrank_le_lem_62 r₁ f γ γ' hf
  obtain rfl : r = r₀ := by rw [← hr, ← s₀, finrank_span_eq_card i₀, Fintype.card_fin]
  obtain rfl : r = r₁ := by rw [← hr, ← hf.basis.2, finrank_span_eq_card hf.basis.1, Fintype.card_fin]
  have hmem : ∀ i, f i ∈ X.R m 0 := fun i => hf.basis.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have m₀ : ∀ i, f₀ i ∈ X.R m 0 := fun i => s₀ ▸ Submodule.subset_span ⟨i, rfl⟩
  have hsum : ∀ a : Fin r → ArtinGaloisStruct462, ∑ i, a i • f i ∈ X.R m 0 := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i)
  choose M hM using fun i => (Submodule.mem_span_range_iff_exists_fun ArtinGaloisStruct462).1 (s₀ ▸ hmem i)
  set D := (Matrix.of M).det with h_step_hyp_47186
  have hD : D ≠ 0 := fun e => by
    obtain ⟨a, h0, ha⟩ := Matrix.exists_vecMul_eq_zero_iff.2 e
    refine h0 (funext (Fintype.linearIndependent_iff.1 hf.basis.1 a ?_))
    simp only [← hM, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← Finset.sum_smul, show ∑ i, a i * M i l = 0 from congrFun ha l, zero_smul]
  have pd : ∀ (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (Q : Fin r → Place ArtinGaloisStruct462 K), (∀ j, (Q j).suppSumProdDef 0 X.x) →
      wittSubspaceDef_946 v X b m f Q = v D * wittSubspaceDef_946 v X b m f₀ Q := fun v Q hQ => by
    rw [← det_sum_eq_of_matrix_lem_40 c ch.eq hP.branch v hm m₀ _ hQ]
    exact congrArg (wittSubspaceDef_946 v X b m · Q) (funext fun i => (hM i).symm)
  obtain ⟨Z', hZ'⟩ := gb N₀ N m K X s b hP.branch hP.le hN hm r f₀ i₀ m₀
  obtain ⟨E', _, _, _, hE, IsConvexMeasureExistsPred82⟩ := (pl.plain E).2.1 (insert D (Z ∪ Z'))
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨B⟩ := pl.below E E' T hE
  obtain ⟨g1, g2⟩ := hZ' E' fun a ha => IsConvexMeasureExistsPred82 a (by simp [ha])
  have gp : ∀ (v : AbsoluteValue E' ℝ) (v' : AbsoluteValue ArtinGaloisStruct462 ℝ), (∀ a, v' (up a) = v a) →
      0 < IsWittSubspaceEqPred1374 v' X b N m f₀ := fun v v' h => by
    obtain ⟨δ, hδ⟩ := g2 v
    exact pos_of_mul_pos_right (one_pos.trans_eq (hδ v' h).1.symm) (v.nonneg _)
  have core_arithmetic_le_lem_4728 : ∀ v, Real.log (B.inf v (γ (B.inf v)).det) ≤ Real.log r.factorial + r * A - Real.log (T.inf v D) +
      -Real.log (IsWittSubspaceEqPred1374 (T.inf v) X b N m f₀) := by
    intro v
    obtain ⟨σ, hσ⟩ := hT.inf v
    have h := fun Q hQ => (dl K X s b hP.branch (T.inf v) m r f (Matrix.of fun i j => up (γ (B.inf v) i j)) (Real.exp A)
      hm (Real.exp_pos _).le hmem ?_ Q hQ).1
    · have hp := InfinitePlace.pos_iff (w := B.inf v).2 (hf.inf (B.inf v)).1
      have h' := sum_mem_of_val_lem hp ((T.inf v).pos hD) (gp v.1 _ (T.inf_eq v)) (matrix_linear_le_lem_218 (by positivity) (by positivity)
        fun Q hQ => (h Q hQ).trans_eq' (by rw [matrix_det_eq_lem_270, B.inf_eq, pd _ Q hQ, mul_assoc]))
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at h'
    intro i y hy ρ hρ hb
    simp only [Matrix.of_apply]
    set φ := ∑ j, up (γ (B.inf v) i j) • f j with hφ
    have h1 : φ ∈ Set.range j := by
      choose g hg using hf.mem
      refine ⟨∑ l, algebraMap E _ (γ (B.inf v) i l) * g l, ?_⟩
      simp only [map_sum, map_mul, hj.1, hg, hφ, Algebra.smul_def]
    have h2 := (fn E K C j hj F n P X σ m log_height_finrank_le_lem_62 hP.rat φ h1
      ((hf.inf _).2 i σ fun a => by rw [← hσ, B.inf_eq])).2 hm
    have h3 := hinf F K n P X X s b σ hP _ ((ch.form K X).2.1 m 2 φ (hsum _)) h2 y hy ρ hρ fun l => hσ _ ▸ hb l
    have h4 : y.suppSumProdDef 0 φ := (ch.eq K X s b hP.branch m φ (hsum _) y hy fun ⟨l, hl⟩ => by
      have := hb l
      rw [hl, sub_self, map_zero] at this
      exact absurd hρ this.not_gt).1
    rw [X.hD, one_pow, mul_one, sq, y.artin_galois_mem_lem_24 c.val_eq_lem_308 c.artinGaloisDef_482 c.val_fld_270 c.val_fld_4816 h4 h4, map_mul, norm_mul,
      ← hσ, pow_mul] at h3
    have h5 : 1 ≤ Real.exp A := Real.one_le_exp hA
    have core_arithmetic_eq_lem_23628 : 0 ≤ T.inf v (y.val φ) * ρ ^ m := by positivity
    nlinarith
  have core_arithmetic_le_lem_2850 : ∀ v, B.t v * Real.log (B.fin v (γ' (B.fin v)).det) ≤ -(r * k * Real.log (v (N₀.factorial : ℕ))) -
      Real.log (T.fin v D) + -Real.log (IsWittSubspaceEqPred1374 (T.fin v) X b N m f₀) := by
    intro v
    have h0 : 0 < T.fin v (N₀.factorial : ℕ) := (T.fin v).pos (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
    have core_arithmetic_eq_lem_15176 : T.fin v (N₀.factorial : ℕ) = v (N₀.factorial : ℕ) := by
      rw [← T.mvpoly_poly_exists_lem_152, up, map_natCast (algebraMap E' ArtinGaloisStruct462)]
    obtain ⟨v', h1, h2⟩ := pl.root E (T.fin v) (B.fin v) ⟨hT.fin v, B.t v, one_pos.trans_le (B.pos v), B.mvpoly_poly_exists_lem_152 v⟩
    have h := fun Q hQ => (dl K X s b hP.branch (T.fin v) m r f (Matrix.of fun i j => up (γ' (B.fin v) i j))
      (T.fin v (N₀.factorial : ℕ) ^ k)⁻¹ hm (by positivity) hmem ?_ Q hQ).2 (hT.fin v)
    · have hp := FinitePlace.pos_iff (w := B.fin v).2 (hf.fin (B.fin v)).1
      have h' := sum_mem_of_val_lem (Real.rpow_pos_of_pos hp (B.t v)) ((T.fin v).pos hD) (gp v.1 _ (T.mvpoly_poly_exists_lem_152 v))
        (matrix_linear_le_lem_218 (by positivity) (by positivity)
          fun Q hQ => (h Q hQ).trans_eq' (by rw [matrix_det_eq_lem_270, B.mvpoly_poly_exists_lem_152, pd _ Q hQ, mul_assoc]))
      rwa [Real.log_rpow hp, Real.log_pow, Real.log_inv, Real.log_pow, core_arithmetic_eq_lem_15176, mul_neg, ← mul_assoc] at h'
    intro i y hy ρ hρ hb
    have h3 := ch.fin K X s b hP.branch (T.fin v) N₀ m (hT.fin v) (le_self_add.trans hP.le) _
      (hsum fun l => up (γ' (B.fin v) i l)) (fun V hV => by
        obtain ⟨a, ha, u, -, hu⟩ := (hf.fin _).2 i v' V h1 fun a => (hV a).trans (h2 a).symm
        exact ⟨a, ha, u, hu⟩) y hy ρ hρ hb
    rw [← one_div, le_div_iff₀' (by positivity)]
    exact h3
  obtain ⟨D', hD'⟩ := IsConvexMeasureExistsPred82 D (Finset.mem_insert_self _ _)
  have s1 := (pl.sum E' T Unit (fun _ => D) fun _ => ⟨D', hD'⟩).1 fun e => hD (congrFun e ())
  simp only [ciSup_const] at s1
  have s1' : 0 ≤ finrank ℚ E' * height_2 fun _ : Unit => D := by
    rw [← hD', ← pl.rel E' Unit fun _ => D']
    exact Height.logHeight_nonneg _
  have s2 : (Function.support fun v => -Real.log (IsWittSubspaceEqPred1374 (T.fin v) X b N m f₀)).Finite :=
    (g1 T).subset fun l hl e => hl (by simp only [e, Real.log_one, neg_zero])
  have witt_subspace_eq_lem_2272 := (pl.plain E').2.2.2.2 _ N₀.factorial_ne_zero
  have u1 : (Function.support fun l : FinitePlace E => Real.log (l (γ' l).det)).Finite :=
    hf.unit.subset fun l hl e => hl (by simp only [e, Real.log_one])
  have core_arithmetic_eq_lem_20322 : (Function.support fun v => B.t v * Real.log (B.fin v (γ' (B.fin v)).det)).Finite :=
    (u1.biUnion fun l _ => B.fibre l).subset fun v core_arithmetic_eq_lem_15176 =>
      Set.mem_biUnion (x := B.fin v) (right_ne_zero_of_mul core_arithmetic_eq_lem_15176) rfl
  obtain ⟨S, hS⟩ := (((core_arithmetic_eq_lem_20322.union s1.1).union witt_subspace_eq_lem_2272.1).union s2).exists_finset_coe
  have e1 := B.inf_place_fld_2 fun l => Real.log (l (γ l).det)
  have e2 := B.finrank_sum_eq_of_fin_place_lem _ u1
  have matrix_linear_eq_lem_9940 := s1.2
  have matrix_linear_eq_lem_662 := witt_subspace_eq_lem_2272.2
  have matrix_linear_eq_lem_8308 := hV E' T fun a ha => IsConvexMeasureExistsPred82 a (by simp [ha])
  rw [finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inl (Or.inl (Or.inl h)))] at e2
  rw [Ext.matrix_linear_eq_lem_60, finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inl (Or.inl (Or.inr h)))] at matrix_linear_eq_lem_9940
  rw [finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inl (Or.inr h))] at matrix_linear_eq_lem_662
  rw [Ext.matrix_linear_eq_lem_60, finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inr h)] at matrix_linear_eq_lem_8308
  have mvpolyPolyDef_950 := Finset.sum_le_sum (s := Finset.univ) fun v _ => mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_4728 v) (Nat.cast_nonneg v.mult)
  have core_arithmetic_eq_lem_9840 := Finset.sum_le_sum (s := S) fun v _ => core_arithmetic_le_lem_2850 v
  have prop_fld_1064 : ∑ v : InfinitePlace E', (v.mult : ℝ) = finrank ℚ E' := by exact_mod_cast InfinitePlace.sum_mult_eq
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, prop_fld_1064] at mvpolyPolyDef_950
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, matrix_linear_eq_lem_662] at core_arithmetic_eq_lem_9840
  have p1 : (0 : ℝ) < finrank ℚ E' := Nat.cast_pos.2 finrank_pos
  refine le_of_mul_le_mul_left ?_ p1
  rw [WittSubspaceNs2.convex_measure_eq_lem_7024, mul_add, ← e1, ← e2, ← mul_add, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  linarith

theorem witt_subspace_eq_lem_174 (G : WittSubspaceLawsNs2.PolynomialRingsStruct232) (sp : CoreArithmeticNs48.CoreArithmeticNs134) (pi : IsExpNormExistsPred10) (lo : IsLinIndepSubmoduleExistsPred2) : IsFinrankIffPred8 := by
  have gb := ArtinGaloisNs550 G.polynomial_rings_mem_of_has_deriv_deriv_lem G.val_fld_4736.eq (MatrixLinearOrdNs G.polynomial_rings_mem_of_has_deriv_deriv_lem G.val) artin_galois_eq_lem_2956
  have polynomial_rings_mem_lem_312 := ArtinGaloisNs886 G.scheme_eq_lem_210
  have IsMatrixLinearExistsPred212 := SchemesCurvesNs336 G.polynomial_rings_mem_of_has_deriv_deriv_lem G.place G.scheme_eq_lem_210 G.val_fld_6100 G.galois_finrank_exists_lem_2 G.val_fld_5086 G.val_fld_4454 G.val_fld_5466 G.val_fld_6662 polynomial_rings_mem_lem_312
  have ex := ArtinGaloisNs2360 G.scheme_eq_lem_210 G.place
  obtain ⟨c₁, t₁, lo⟩ := lo
  obtain ⟨c₂, t₂, fl⟩ := finrank_mem_lem G (artin_galois_eq_lem_872 G.polynomial_rings_mem_of_has_deriv_deriv_lem G.scheme_eq_lem_210 G.val_fld_6100 G.val_fld_3984 polynomial_rings_mem_lem_312) gb pi
  obtain ⟨r₀, t₀, e₀⟩ : ∃ r₀ : ℕ × ℕ → ℕ, ArtinGaloisNs2378 r₀ ∧ ∀ w g, r₀ (w, g) = if w = 1 then g else dim g w :=
    ⟨fun p => if p.1 = 1 then p.2 else dim p.2 p.1, ArtinGaloisNs2378.core_arithmetic_le_lem_78 (g := fun p => p.2 + dim p.2 p.1)
      (by unfold dim; fun_prop) fun p => by split_ifs <;> omega, fun _ _ => rfl⟩
  refine ⟨fun p => max (c₁ (p.1, p.2.1, p.2.2.1, r₀ (p.2.2.1, p.2.2.2.1), p.2.2.2.2))
    (c₂ (p.1, p.2.2.1, r₀ (p.2.2.1, p.2.2.2.1))), by fun_prop, fun N₀ N w g ε hε hN hw hg => ?_⟩
  obtain ⟨A, e₁, hA⟩ := lo N₀ N w (if w = 1 then g else dim g w) ε hε hN hw
  obtain ⟨A', e₂, hA'⟩ := fl N₀ N w
    (if w = 1 then g else dim g w) hN hw
  refine ⟨max A A', by rw [e₁, e₂, ← e₀], fun F K _ _ _ _ _ _ C j hj n P X s b V hgen log_height_finrank_le_lem_62 hP hV => ?_⟩
  clear e₁ e₂
  have hr : finrank ArtinGaloisStruct462 (X.R w 0) = if w = 1 then g else dim g w := by
    subst hgen
    split_ifs with h
    exacts [(sp.dim ArtinGaloisStruct462 K X w hg).2.1 h, (sp.dim ArtinGaloisStruct462 K X w hg).2.2 (by omega)]
  have mul : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E], (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F :=
    fun E _ _ _ => by exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm.trans (mul_comm _ _)
  refine ⟨fun E _ _ _ C' p hp => ?_, fun h hh => ?_⟩
  · have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
    let φ : E →ₐ[F] ArtinGaloisStruct462 := IsAlgClosed.lift
    let _ : Algebra E ArtinGaloisStruct462 := φ.toRingHom.toAlgebra
    obtain ⟨j', hj', h_step_hyp_37330⟩ := ex F K C j hj n P log_height_finrank_le_lem_62 E C' p (fun a => φ.commutes a) hp
    have hF : ∀ y, P.WittSubspaceNs42 F y → y ∈ Set.range j' := fun y hy => (h_step_hyp_37330 y).1 fun γ _ => hy γ fun a => γ.commutes a
    refine (IsMatrixLinearExistsPred212 E K C' j' hj' X w _ (hF _ hP.rat) hw).2 fun r f γ γ' hf =>
      (hA' F K n P X s b V hP hr hV E C' j' hj' hF r f γ γ' hf).trans ?_
    rw [← mul_assoc, ← mul E]
    exact mul_le_mul_of_nonneg_left (by linarith [le_max_right A A']) (Nat.cast_nonneg _)
  obtain ⟨r, f, Z, hf, h_mem_hyp_2074, hV⟩ := hV
  obtain rfl : r = if w = 1 then g else dim g w := by rw [← hr, ← h_mem_hyp_2074, finrank_span_eq_card hf, Fintype.card_fin]
  obtain ⟨Z', hZ'⟩ := hA F K n P X s b f hP hf h_mem_hyp_2074
  obtain ⟨E, _, _, _, hFE, h_step_hyp_29334⟩ := (G.place.plain F).2.1 (Z ∪ Z')
  obtain ⟨T, -⟩ := G.place.ext E
  obtain ⟨γ, γ', h_step_hyp_53070, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := hZ' E hFE (fun a ha => h_step_hyp_29334 a (by simp [ha])) T
  let _ : Algebra F E := (ArtinGaloisNs884.IsCoreArithmeticEqPred10 hFE).toAlgebra
  obtain ⟨⟨C', p, hp⟩, -⟩ := G.change F E C
  obtain ⟨j', hj', h_step_hyp_37330⟩ := ex F K C j hj n P log_height_finrank_le_lem_62 E C' p (ArtinGaloisNs884.artin_galois_eq_lem_1394 hFE) hp
  rw [show {y | P.WittSubspaceNs42 E y} = Set.range j' from Set.ext h_step_hyp_37330] at h_step_hyp_53070
  have hle := (IsMatrixLinearExistsPred212 E K C' j' hj' X w _ ((h_step_hyp_37330 _).1 fun γ _ => hP.rat γ fun a => γ.commutes a) hw).1 (hh E C' p hp)
    _ f γ γ' h_step_hyp_53070
  have hm := mul_le_mul_of_nonneg_left (le_max_left A A') (Nat.cast_nonneg (α := ℝ) (finrank ℚ E))
  rw [hV E T fun a ha => h_step_hyp_29334 a (by simp [ha])] at polynomial_rings_le_of_mvpoly_poly_lem_152
  rw [mul E] at polynomial_rings_le_of_mvpoly_poly_lem_152 hm
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < finrank F E by exact_mod_cast Module.finrank_pos)
  linarith

end Arithmetic2.Parshin.AbelianHeightsNs112.CombinatoricsGraphSumsNs2

namespace Arithmetic2.EffectiveForm

open Parshin Parshin.WittSubspaceLawsNs2

theorem witt_subspace_eq_lem_1450 : IsWittSubspaceEqPred82 := AbelianHeightsNs112.CombinatoricsGraphSumsNs2.witt_subspace_eq_lem_174

end Arithmetic2.EffectiveForm
