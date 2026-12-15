module
public import Proofs.MatrixLinear.LogCotangentMatrixLinearMvpoly
public import Proofs.ArtinGalois.LogCotangentArtinGaloisNs2708
public import Proofs.ArtinGalois.LogCotangentArtinGalois2314
public import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace WittSubspaceNs718

theorem witt_subspace_eq_of_fin_place_lem_100 {F n ι' : Type} [Field F] [NumberField F] (e : ℕ) (x : n → F) (t : ι' → F) {c : F}
    (hc : c ≠ 0) (V : Finset (FinitePlace F)) :
    IsFinrankSumExistsPred e (c • x) (fun i => c ^ e * t i) V = IsFinrankSumExistsPred e x t V := by
  have key : ∀ a : AbsoluteValue F ℝ, a c ≠ 0 → Real.log ((⨆ l, a ((c • x) l)) ^ e / ⨆ i, a (c ^ e * t i)) =
      Real.log ((⨆ l, a (x l)) ^ e / ⨆ i, a (t i)) := by
    intro a ha
    have h1 : (⨆ l, a ((c • x) l)) = a c * ⨆ l, a (x l) := by
      rw [Real.mul_iSup_of_nonneg (by positivity)]
      simp [map_mul]
    have h2 : (⨆ i, a (c ^ e * t i)) = a c ^ e * ⨆ i, a (t i) := by
      rw [Real.mul_iSup_of_nonneg (by positivity)]
      simp [map_mul, map_pow]
    rw [h1, h2, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ ha)]
  unfold IsFinrankSumExistsPred
  congr 1
  · exact Finset.sum_congr rfl fun v _ => congrArg (fun s => (v.mult : ℝ) * s) (key v.1 (v.1.pos hc).ne')
  · exact Finset.sum_congr rfl fun w _ => key w.1 (w.1.pos hc).ne'

theorem schemes_curves_eq_zero_lem_146 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : PolynomialRingsNs1216 ρ) (hΛ : ∀ b, ω.Λ b = ∅) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) :
    ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z = 0 := by
  unfold PolynomialRingsNs1216.IsPrimeSpectrumIdealNormIdealExistsPred14
  refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
  rw [finsum_eq_if, if_neg]
  intro core_arithmetic_eq_lem_15176
  obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun l => v.valuation F (z l)) Finset.univ_nonempty
  obtain ⟨j, hj⟩ := core_arithmetic_eq_lem_15176 o (hΛ o)
  exact absurd (ho j (Finset.mem_univ j)) (not_le.2 hj)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (v : τ → A)
    (q : MvPolynomial τ ℤ) : φ (aeval v q) = aeval (fun i => φ (v i)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem mvpoly_poly_mem_lem_304 {K F τ : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) (t : τ → K) (ht : ∀ i, t i ∈ z.A)
    (q : MvPolynomial τ ℤ) : z.val (aeval t q) = aeval (fun i => z.val (t i)) q := by
  set t' : τ → z.A := fun i => ⟨t i, ht i⟩
  have e : ((aeval t' q : z.A) : K) = aeval t q := by
    rw [show ((aeval t' q : z.A) : K) = z.A.subtype (aeval t' q) from rfl, polynomial_rings_eq_of_mvpoly_poly_lem_142]
    rfl
  have hmem : aeval t q ∈ z.A := e ▸ (aeval t' q).2
  rw [Arithmetic2.V.CoreArithmeticNs62.val, dif_pos hmem]
  have h1 : (⟨aeval t q, hmem⟩ : z.A) = aeval t' q := Subtype.ext e.symm
  rw [h1, polynomial_rings_eq_of_mvpoly_poly_lem_142]
  exact congrArg (fun v => aeval v q) (funext fun i => by rw [Arithmetic2.V.CoreArithmeticNs62.val, dif_pos (ht i)])

theorem witt_subspace_le_lem_960 {G G' G'' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') (hJ' : CoreArithmeticNs78 1 G' G'') {g m d : ℕ} (hgm : g ≤ m)
    (hm : G^[50] m ≤ G' g) : g ≤ G^[4] m ∧ G (G^[4] m) ≤ G'' g ∧
      G (G^[4] m) * G^[4] m * G^[30] (m + d) + G (G^[4] m + d) ≤ G'' (g + d) := by
  have hG := matrix_eq_zero_lem_168.1
  have hG' := hJ'.1
  obtain ⟨hlt, -, -, h_step_hyp_28920, hsum, -⟩ := core_arithmetic_eq_lem_4820 G hG
  obtain ⟨hlt', -, -, h_step_hyp_26292, hsum', -, -, -, h_step_hyp_53508, -⟩ := core_arithmetic_eq_lem_4820 G' hG'
  have hGG' : ∀ x, G x ≤ G' x := fun x => (hG.core_arithmetic_le_lem_3312 x).trans (matrix_eq_zero_lem_168.2 x)
  have h_le_hyp_8024 : ∀ x, G' x ≤ G'' x := fun x => (hG'.core_arithmetic_le_lem_3312 x).trans (hJ'.2 x)
  have core_arithmetic_le_of_exp_norm_lem : ∀ n y, G^[n] y ≤ G'^[n] y := by
    intro n
    induction n with
    | zero => intro y; exact le_rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hGG' _).trans (hG'.1 (ih y))
  have h5 : G (G^[4] m) = G^[5] m := (Function.iterate_succ_apply' G 4 m).symm
  set M := m + d with hM
  have hmM : m ≤ M := Nat.le_add_right m d
  have h_dvd_hyp_248 : d ≤ G^[30] M := (Nat.le_add_left d m).trans (h_step_hyp_28920 0 30 M M (by norm_num) le_rfl)
  have u1 : G (G^[4] m) ≤ G^[30] M := h5 ▸ h_step_hyp_28920 5 30 m M (by norm_num) hmM
  have core_arithmetic_eq_lem_20322 : G^[4] m ≤ G^[30] M := h_step_hyp_28920 4 30 m M (by norm_num) hmM
  have wittMvpolyPolyDef_84 : G^[30] M ≤ G^[31] M := h_step_hyp_28920 30 31 M M (by norm_num) le_rfl
  have p1 := (hsum 30 M _ _ u1 core_arithmetic_eq_lem_20322).2.1
  have p2 := (hsum 31 M _ _ p1 wittMvpolyPolyDef_84).2.1
  have s1 := (hsum 30 M _ _ core_arithmetic_eq_lem_20322 h_dvd_hyp_248).1
  have s2 := (hsum 31 M _ _ s1 s1).2.2.2.2.2
  have p2' : G (G^[4] m) * G^[4] m * G^[30] M ≤ G^[32] M := p2
  have tot : G (G^[4] m) * G^[4] m * G^[30] M + G (G^[4] m + d) ≤ G^[33] M := (hsum 32 M _ _ p2' s2).1
  have h_le_hyp_12364 : m ≤ G' g := (h_step_hyp_28920 0 50 m m (by norm_num) le_rfl).trans hm
  have h_step_hyp_61512 : M ≤ G'^[2] (g + d) :=
    (hsum' 1 (g + d) m d (h_le_hyp_12364.trans (hG'.1 (Nat.le_add_right g d)))
      ((Nat.le_add_left d g).trans (hlt' _).le)).1
  have hy : ∀ y, G'^[35] y ≤ G'' y := fun y =>
    ((h_step_hyp_26292 35 99 y y (by norm_num) le_rfl).trans (by simpa using h_step_hyp_53508 1 (by norm_num) y)).trans (hJ'.2 y)
  have h_measurable_hyp_90 : G^[4] m ≤ G^[50] m := h_step_hyp_28920 4 50 m m (by norm_num) le_rfl
  refine ⟨hgm.trans (h_step_hyp_28920 0 4 m m (by norm_num) le_rfl), ?_, ?_⟩
  · rw [h5]
    exact ((h_step_hyp_28920 5 50 m m (by norm_num) le_rfl).trans hm).trans (h_le_hyp_8024 g)
  · refine tot.trans ((core_arithmetic_le_of_exp_norm_lem 33 M).trans (((h_step_hyp_26292 33 33 M _ le_rfl h_step_hyp_61512).trans ?_).trans (hy (g + d))))
    rw [← Function.iterate_add_apply]

theorem artin_galois_prop_lem_2314 {S : MatrixLinearNs708} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.PolynomialRingsNs1340 g θ) : S.PolynomialRingsNs1340 g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, h_step_hyp_38966, h_step_hyp_47262⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, h_step_hyp_38966.mono h, h_step_hyp_47262⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

theorem mvpoly_poly_inj_le_lem_8 {g : ℕ} {σ : Type} (i : σ) (hg : 1 ≤ g) : Bounded2 g (X i : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X]; exact hg, by rw [support_X]; simp [Nat.one_le_two_pow]⟩

theorem mvpoly_poly_eq_lem_34 {g : ℕ} {σ : Type} : Bounded2 g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp [Nat.one_le_two_pow]⟩

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1264 {k L : Type} [Field k] [CommRing L] [Algebra k L] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (y : Fin (r + 1) → L) :
    aeval y (GeneratedCotangent.specialise θ q) = aeval (fun o => o.elim (algebraMap k L θ) y) q := by
  rw [GeneratedCotangent.specialise]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem witt_subspace_eq_of_mvpoly_poly_lem_476 {k k' : Type} [Field k] [Field k'] (f : k →+* k') {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    map f (GeneratedCotangent.specialise θ q) = GeneratedCotangent.specialise (f θ) q := by
  rw [GeneratedCotangent.specialise, GeneratedCotangent.specialise]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem witt_subspace_prop_lem_846 {G G' G'' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') (hJ' : CoreArithmeticNs78 1 G' G'') (hT : PolynomialRingsNs54 G)
    (h_step_hyp_12104 : MvpolyPolyStruct92) (h_eq_hyp_9156 : PolynomialRingsNs788 G G') (h_step_hyp_45194 : PolynomialRingsNs1036 G) (h_le_hyp_5934 : IsPolynomialRingsExistsPred202 G)
    (h_eq_hyp_5894 : IsPolynomialRingsEqPred1072 G) (h_step_hyp_36386 : IsPolynomialRingsLePred200 G) (hDE : IsMvpolyPolyExistsPred276 G) (h_step_hyp_48220 : IsMvpolyPolyEqPred30 G) (S : MatrixLinearNs708)
    (hΛ : ∀ b, S.ω.Λ b = ∅) {g : ℕ} {θ : S.k} (hS : S.PolynomialRingsNs1340 g θ) (K : Type) [Field K] [Algebra S.k K]
    (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K) (hgen : S.ω.IsMvpolyPolyEqZeroPred o₁ ζ) {ι' : Type} [Fintype ι']
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} {e : ℕ} (hσ : ∀ i, (σ i).IsHomogeneous e)
    (hcard : Fintype.card ι' ≤ g) (h_ne_zero_hyp_1246 : ∀ i, Sized2 g θ (σ i)) (F : Type) [Field F] [NumberField F]
    [Algebra S.k F] [Algebra F S.E] [IsScalarTower S.k F S.E] {o : Fin (S.r + 1)} (x : Fin (S.r + 1) → F)
    (hx : S.ω.IsAbelianHeightsEqZeroPred8 o x) (h_step_hyp_43982 : ∃ i, aeval x (σ i) ≠ 0) (V : Finset (FinitePlace F)) :
    IsFinrankSumExistsPred e x (fun i => aeval x (σ i)) V ≤ (1 / (g + 1) : ℝ) * logHeight x +
      G'' g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
        wittSubspaceDef_390 G'' g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  obtain ⟨hlt, -, -, h_step_hyp_28920, hsum, -⟩ := core_arithmetic_eq_lem_4820 G hG
  set h_step_hyp_17430 : Fin (S.r + 1) → S.E := fun l => algebraMap F S.E (x l) with h_step_hyp_53046
  have h_step_hyp_14072 : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k, aeval h_step_hyp_17430 p = algebraMap F S.E (aeval x p) := fun p => by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  have h_step_hyp_20014 : S.ω.IsAbelianHeightsEqZeroPred8 o h_step_hyp_17430 := ⟨hx.1, by simp [h_step_hyp_17430, hx.2.1], fun i => by rw [h_step_hyp_14072, hx.2.2 i, map_zero]⟩
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, h_le_hyp_12364, hξ, -, hbasis, h_step_hyp_21436, hspec, h_eq_hyp_1274⟩ :=
    PolynomialRingsNs1982.IdealPrimeStruct24 hG h_eq_hyp_9156 S hS
      (σ := (Empty.elim : Empty → MvPolynomial (Fin (S.r + 1)) S.k)) (fun i => Empty.elim i) h_step_hyp_20014
      (fun i => Empty.elim i) le_rfl
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  obtain ⟨ArtinGaloisNs444, h_step_hyp_54972⟩ : ∃ ArtinGaloisNs444 : S.G.CoreArithmeticNs62 Ω, ArtinGaloisNs444.ConvexMeasureNs74 ξ :=
    PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := S.ω) S.homogeneous hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have h_step_hyp_57186 : S.PolynomialRingsNs1340 m θ := artin_galois_prop_lem_2314 hgm hS
  obtain ⟨C, ⟨Γ⟩⟩ := h_le_hyp_5934 S m θ h_step_hyp_57186 Ω ArtinGaloisNs444 o ξ T ⟨hξ, h_step_hyp_54972, hbasis.1, h_step_hyp_21436⟩ hbasis
  obtain ⟨γ, _, k', K', _, _, _, _, _, f, c, j₀, val_fld_48, φ, Φ, U, T', zmodDef_244, prop_fld_236, h_eq_hyp_5538, h_ne_zero_hyp_570, h_eq_hyp_5684, h_step_hyp_5988, hcases⟩ :=
    ArtinGaloisNs2708 hG hT h_step_hyp_12104 S hΛ (artin_galois_prop_lem_2314 (hlt m).le h_step_hyp_57186) K o₁ ζ hgen Γ
  set g₁ := G^[3] (G m) with hg₁
  have h_step_hyp_13134 : g₁ = G^[4] m := (Function.iterate_succ_apply G 3 m).symm
  obtain ⟨h_le_hyp_9780, h_step_hyp_39806, hchain⟩ := witt_subspace_le_lem_960 matrix_eq_zero_lem_168 hJ' hgm (d := finrank ℚ F) h_le_hyp_12364
  rw [← h_step_hyp_13134] at h_le_hyp_9780 h_step_hyp_39806 hchain
  have hm1 : 1 ≤ G m := (Nat.zero_le m).trans_lt (hlt m)
  have h_le_hyp_4232 : G m ≤ g₁ := by rw [h_step_hyp_13134]; exact h_step_hyp_28920 1 4 m m (by norm_num) le_rfl
  set W : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ with h_eq_hyp_5796
  set polynomial_rings_eq_lem_7034 : Option (Fin (S.r + 1)) → F := fun i => i.elim (algebraMap S.k F θ) x with h_step_hyp_15864
  set h_step_hyp_13760 : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) h_step_hyp_17430 with h_step_hyp_8190
  have h_step_hyp_12960 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aeval h_step_hyp_13760 h = algebraMap F S.E (aeval polynomial_rings_eq_lem_7034 h) := by
    intro h
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_142]
    refine congrArg (fun v => aeval v h) (funext fun i => ?_)
    cases i with
    | none => exact IsScalarTower.algebraMap_apply S.k F S.E θ
    | some l => rfl
  have hWx : PolynomialRingsNs808 S.E W h_step_hyp_13760 := by
    have h := PolynomialRingsNs1982.polynomial_rings_eq_lem_1634 (algebraMap S.k S.E θ) hspec
    have e : W = fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.E Ω (algebraMap S.k S.E θ)) ξ := by
      funext i
      cases i with
      | none => exact IsScalarTower.algebraMap_apply S.k S.E Ω θ
      | some l => rfl
    rw [e]
    exact h
  have h_step_hyp_50018 : Specialises W polynomial_rings_eq_lem_7034 := by
    intro h h0
    have h1 := hWx (map (algebraMap ℤ S.E) h) (by rw [aeval_map_algebraMap]; exact h0)
    rw [aeval_map_algebraMap, h_step_hyp_12960] at h1
    exact (map_eq_zero_iff _ (algebraMap F S.E).injective).1 h1
  have h_step_hyp_52354 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded2 (G^[50] m) h → aeval W h ≠ 0 →
      aeval polynomial_rings_eq_lem_7034 h ≠ 0 := fun h hb hW h0 => h_eq_hyp_1274 h hb hW (by rw [h_step_hyp_12960, h0, map_zero])
  set w : γ ⊕ Fin (S.r + 1) → K' := Sum.elim (fun j => algebraMap k' K' (c j)) val_fld_48 with h_step_hyp_24272
  have hquot : ∀ q, ∃ a b : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded2 (G m) a ∧ Bounded2 (G m) b ∧
      aeval W b ≠ 0 ∧ aeval W b * φ (w q) = aeval W a := by
    rintro (j | l)
    · rcases hcases j with h | ⟨i, h⟩ | ⟨i, b, h⟩
      · exact ⟨X none, 1, mvpoly_poly_inj_le_lem_8 _ hm1, mvpoly_poly_eq_lem_34, by simp, by simp [w, h, W]⟩
      · rw [show φ (w (Sum.inl j)) = _ from h]
        exact Γ.quot i
      · rw [show φ (w (Sum.inl j)) = _ from h]
        exact (Γ.prop_fld_114 i b).2
    · exact ⟨X (some l), 1, mvpoly_poly_inj_le_lem_8 _ hm1, mvpoly_poly_eq_lem_34, by simp, by simp [w, h_eq_hyp_5538, W]⟩
  choose matrix_linear_prop_lem_860 artin_galois_exists_lem_488 hqa hqb h_ne_zero_hyp_142 h_step_hyp_33384 using hquot
  set IsPolynomialRingsLtPred96 : γ ⊕ Fin (S.r + 1) → F := fun q => aeval polynomial_rings_eq_lem_7034 (matrix_linear_prop_lem_860 q) / aeval polynomial_rings_eq_lem_7034 (artin_galois_exists_lem_488 q) with h_step_hyp_58616
  have h_step_hyp_46734 : ∀ q, aeval polynomial_rings_eq_lem_7034 (artin_galois_exists_lem_488 q) ≠ 0 := fun q =>
    h_step_hyp_52354 _ ((hqb q).mono (h_step_hyp_28920 1 50 m m (by norm_num) le_rfl)) (h_ne_zero_hyp_142 q)
  have hcons : ∀ q (t : MvPolynomial (Option (Fin (S.r + 1))) ℤ), φ (w q) = aeval W t → IsPolynomialRingsLtPred96 q = aeval polynomial_rings_eq_lem_7034 t := by
    intro q t ht
    have h0 := h_step_hyp_50018 (artin_galois_exists_lem_488 q * t - matrix_linear_prop_lem_860 q) (by rw [map_sub, map_mul, ← ht, h_step_hyp_33384, sub_self])
    rw [map_sub, map_mul, sub_eq_zero] at h0
    show aeval polynomial_rings_eq_lem_7034 (matrix_linear_prop_lem_860 q) / aeval polynomial_rings_eq_lem_7034 (artin_galois_exists_lem_488 q) = aeval polynomial_rings_eq_lem_7034 t
    rw [← h0, mul_div_cancel_left₀ _ (h_step_hyp_46734 q)]
  have h_le_hyp_10960 : Homogeneous2 fun i => map f (S.ρ i) := fun i => by
    obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := S.homogeneous i
    exact ⟨e', matrix_linear_eq_zero_lem_1192.map f⟩
  have h_eq_hyp_8132 : ∀ b, (S.ω.injDef f).Λ b = ∅ := hΛ
  have h_step_hyp_11468 : Fintype.card γ + S.r + 1 ≤ g₁ := by
    have := zmodDef_244.2.1
    omega
  let E' : ArtinGaloisNs758 := { K := K', τ := U ⊕ T', y := polynomialRingsDef_1208 c U val_fld_48 T', indep := zmodDef_244.2.2.2.2.1 }
  have matrix_linear_le_lem_2438 : E'.ConvexMeasureNs1988 (G g₁) w := by
    refine ⟨?_, ?_, ?_⟩
    · show Fintype.card (U ⊕ T') ≤ G g₁
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
      have h1 : U.card ≤ Fintype.card γ := Finset.card_le_univ U
      have h2 : T'.card ≤ S.r + 1 := by simpa using Finset.card_le_univ T'
      have := hlt g₁
      omega
    · rw [Fintype.card_sum, Fintype.card_fin]
      have := hlt g₁
      omega
    · rintro (j | l)
      · exact (h_eq_hyp_5684 j).mono (hlt g₁).le
      · exact (zmodDef_244.2.2.2.2.2.2 l).1.mono (hlt g₁).le
  obtain ⟨h, h_step_hyp_32836, h_weighted_homog_hyp_4, hz⟩ := hDE E' (G g₁) (γ ⊕ Fin (S.r + 1)) w matrix_linear_le_lem_2438 h_step_hyp_5988
  have hφw : aeval (fun q => φ (w q)) h ≠ 0 := by
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_142 φ w h]
    exact (map_ne_zero φ).2 h_weighted_homog_hyp_4
  have hM : G (G m + G (G g₁) + Fintype.card (γ ⊕ Fin (S.r + 1))) ≤ G^[50] m := by
    have core_arithmetic_eq_lem_18972 : G (G g₁) = G^[6] m := by rw [h_step_hyp_13134]; simp only [Function.iterate_succ_apply']
    have a1 : G m ≤ G^[6] m := h_step_hyp_28920 1 6 m m (by norm_num) le_rfl
    have a3 : Fintype.card (γ ⊕ Fin (S.r + 1)) ≤ G^[7] m := by
      rw [Fintype.card_sum, Fintype.card_fin]
      exact (show Fintype.card γ + (S.r + 1) ≤ G^[4] m by rw [← h_step_hyp_13134]; omega).trans
        (h_step_hyp_28920 4 7 m m (by norm_num) le_rfl)
    have mvpoly_poly_eq_lem_1986 := (hsum 6 m _ _ a1 (core_arithmetic_eq_lem_18972 ▸ le_rfl : G (G g₁) ≤ G^[6] m)).1
    have polynomial_rings_eq_lem_4406 := (hsum 7 m _ _ mvpoly_poly_eq_lem_1986 a3).1
    exact (hsum 8 m _ _ polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_4406).2.2.2.2.2.trans (h_step_hyp_28920 9 50 m m (by norm_num) le_rfl)
  have h_ne_zero_hyp_1152 : aeval IsPolynomialRingsLtPred96 h ≠ 0 := by
    have h1 := PolynomialRingsNs1982.polynomial_rings_prop_of_mvpoly_poly_lem_796 hG hM W h_step_hyp_13760 h_eq_hyp_1274 matrix_linear_prop_lem_860 artin_galois_exists_lem_488 (fun j => ⟨hqa j, hqb j⟩)
      (fun q => φ (w q)) h_ne_zero_hyp_142 h_step_hyp_33384 h h_step_hyp_32836 hφw
    have e : (fun j => aeval h_step_hyp_13760 (matrix_linear_prop_lem_860 j) / aeval h_step_hyp_13760 (artin_galois_exists_lem_488 j)) = fun j => algebraMap F S.E (IsPolynomialRingsLtPred96 j) := by
      funext j
      simp only [IsPolynomialRingsLtPred96, h_step_hyp_12960, map_div₀]
    rw [e, ← polynomial_rings_eq_of_mvpoly_poly_lem_142 (algebraMap F S.E) IsPolynomialRingsLtPred96 h] at h1
    exact fun h0 => h1 (by rw [h0, map_zero])
  obtain ⟨A, ψ, -, h_step_hyp_3576, -, -, h_step_hyp_44190, -⟩ := PolynomialRingsNs1982.coeff_eq_of_witt_lem_94 W h_step_hyp_13760 hWx matrix_linear_prop_lem_860 artin_galois_exists_lem_488
    (fun q => φ (w q)) (fun q => by rw [h_step_hyp_12960]; exact (map_ne_zero _).2 (h_step_hyp_46734 q)) h_step_hyp_33384 (Empty.elim : Empty → Ω)
    (Empty.elim : Empty → Polynomial (MvPolynomial (γ ⊕ Fin (S.r + 1)) ℤ)) (fun l => l.elim) (fun l => l.elim)
  have h_step_hyp_38236 : Specialises w IsPolynomialRingsLtPred96 := by
    have h1 := PolynomialRingsNs1982.artin_galois_prop_of_inj_lem_4 A ψ (fun q => φ (w q)) h_step_hyp_3576 IsPolynomialRingsLtPred96 fun q => by
      rw [h_step_hyp_44190 q, h_step_hyp_12960, h_step_hyp_12960, ← map_div₀]
    intro p hp
    exact h1 p (by rw [← polynomial_rings_eq_of_mvpoly_poly_lem_142 φ w p, hp, map_zero])
  obtain ⟨z', h_step_hyp_50860, zmodDef_48⟩ := hz F IsPolynomialRingsLtPred96 h_step_hyp_38236 h_ne_zero_hyp_1152
  have h_step_hyp_36898 : ∀ l, z'.val (val_fld_48 l) = x l := fun l => by
    rw [show val_fld_48 l = w (Sum.inr l) from rfl, zmodDef_48, hcons (Sum.inr l) (X (some l)) (by simp [w, h_eq_hyp_5538, W])]
    simp [polynomial_rings_eq_lem_7034]
  have h_step_hyp_25660 : z'.val (algebraMap k' K' (f θ)) = algebraMap S.k F θ := by
    rw [← prop_fld_236, show algebraMap k' K' (c j₀) = w (Sum.inl j₀) from rfl, zmodDef_48,
      hcons (Sum.inl j₀) (X none) (by simp [w, prop_fld_236, h_ne_zero_hyp_570, W])]
    simp [polynomial_rings_eq_lem_7034]
  have h_mem_hyp_2926 : ∀ q, w q ∈ z'.A := fun q => (h_step_hyp_50860 _ (matrix_linear_le_lem_2438.2.2 q)).1
  have h_step_hyp_21166 : ∀ i, z'.val (aeval val_fld_48 (map f (σ i))) = aeval x (σ i) := by
    intro i
    obtain ⟨q, -, hq⟩ := h_ne_zero_hyp_1246 i
    rw [← hq, witt_subspace_eq_of_mvpoly_poly_lem_476, polynomial_rings_eq_of_mvpoly_poly_lem_1264, polynomial_rings_eq_of_mvpoly_poly_lem_1264]
    have e : (fun o : Option (Fin (S.r + 1)) => o.elim (algebraMap k' K' (f θ)) val_fld_48) =
        fun o => o.elim (w (Sum.inl j₀)) fun l => w (Sum.inr l) := by
      funext o
      cases o <;> simp [w, prop_fld_236]
    rw [e, mvpoly_poly_mem_lem_304 z' _ (fun o => by
      cases o with
      | none => exact h_mem_hyp_2926 (Sum.inl j₀)
      | some l => exact h_mem_hyp_2926 (Sum.inr l))]
    refine congrArg (fun v => aeval v q) (funext fun o => ?_)
    cases o with
    | none => exact (congrArg z'.val (by simp [w, prop_fld_236])).trans h_step_hyp_25660
    | some l => exact h_step_hyp_36898 l
  have h_step_hyp_8690 : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k, φ (aeval val_fld_48 (map f p)) = aeval ξ p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [h_ne_zero_hyp_570]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp [hp, h_eq_hyp_5538]
  have h_exists_hyp_378 : ∃ i, aeval val_fld_48 (map f (σ i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := h_step_hyp_43982
    refine ⟨i, fun h0 => hi ?_⟩
    have h1 : aeval ξ (σ i) = 0 := by rw [← h_step_hyp_8690, h0, map_zero]
    have h2 := hspec (map (algebraMap S.k S.E) (σ i)) (by rw [aeval_map_algebraMap]; exact h1)
    rw [aeval_map_algebraMap, h_step_hyp_14072] at h2
    exact (map_eq_zero_iff _ (algebraMap F S.E).injective).1 h2
  have h_eq_hyp_6796 : ∀ i, IsMvpolyPolyMvpolyExistsPred8 g₁ c (map f (σ i)) := by
    intro i
    obtain ⟨q, h_eq_hyp_2706, hq⟩ := h_ne_zero_hyp_1246 i
    refine ⟨rename (fun o : Option (Fin (S.r + 1)) => o.elim (Sum.inl j₀) Sum.inr) q, (h_eq_hyp_2706.rename _).mono h_le_hyp_9780, ?_⟩
    rw [← hq, witt_subspace_eq_of_mvpoly_poly_lem_476, aeval_rename, GeneratedCotangent.specialise]
    exact congrArg (fun v => aeval v q) (funext fun o => by cases o <;> simp [prop_fld_236])
  have h_zmod_eq_hyp_14 := PolynomialRingsNs1216.PolynomialRingsNs1710 h_step_hyp_12104 S.homogeneous S.ω S.G S.spanning S.closed K o₁ ζ hgen hΛ f o val_fld_48
    Φ.mvpolyPolyCardDef_18
  have h_step_hyp_12358 := PolynomialRingsNs1216.matrix_linear_prop_of_mvpoly_poly_lem_70 h_le_hyp_10960 Φ h_eq_hyp_8132 (fun i => ⟨e, (hσ i).map f⟩) h_exists_hyp_378
  have key := h_step_hyp_48220 g₁ γ k' c S.r S.ι (fun i => map f (S.ρ i)) h_le_hyp_10960 (S.ω.injDef f) K' o val_fld_48 Φ U T' zmodDef_244 h_zmod_eq_hyp_14 ι'
    (fun i => map f (σ i)) e (fun i => (hσ i).map f) (hcard.trans h_le_hyp_9780) h_eq_hyp_6796 h_step_hyp_12358 F z' h_step_hyp_50860 V
  have hxv : (fun l => z'.val (val_fld_48 l)) = x := funext h_step_hyp_36898
  have h_step_hyp_22064 : (fun i => z'.val (aeval val_fld_48 (map f (σ i)))) = fun i => aeval x (σ i) := funext h_step_hyp_21166
  rw [hxv, h_step_hyp_22064] at key
  unfold PolynomialRingsNs1216.mvpolyPolyDef_786 at key
  rw [schemes_curves_eq_zero_lem_146 _ h_eq_hyp_8132, zero_add] at key
  have val_fld_3692 : G m ≤ G^[5] m := h_step_hyp_28920 1 5 m m (by norm_num) le_rfl
  have hB : ∀ j, logHeight₁ (z'.val (algebraMap k' K' (c j))) ≤
      (G^[30] (m + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    intro j
    rw [show algebraMap k' K' (c j) = w (Sum.inl j) from rfl, zmodDef_48]
    exact artin_galois_prop_lem_2292 hG hT h_step_hyp_45194 h_eq_hyp_5894 h_step_hyp_36386 S hΛ h_step_hyp_57186 K o₁ ζ hgen Γ F x h_step_hyp_50018 h_step_hyp_52354 (φ (w (Sum.inl j))) (hcases j)
      (matrix_linear_prop_lem_860 _) (artin_galois_exists_lem_488 _) ((hqa _).mono val_fld_3692) ((hqb _).mono val_fld_3692) (h_ne_zero_hyp_142 _) (h_step_hyp_33384 _)
  set d := finrank ℚ F with hd
  set MatrixLinearNs1324 := 1 + Real.log |(discr F : ℝ)| with h_step_hyp_54720
  set B := (G^[30] (m + d) : ℝ) with h_step_hyp_21066
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have val_fld_5668 : 0 ≤ MatrixLinearNs1324 := by linarith
  have h_le_hyp_9800 : 0 ≤ ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have infPlaceFinPlaceDiscrDef : 0 ≤ logHeight x := logHeight_nonneg x
  have h_card_le_hyp_260 : (Fintype.card γ : ℝ) ≤ g₁ := by exact_mod_cast (by omega : Fintype.card γ ≤ g₁)
  have h_step_hyp_30772 : 0 ≤ B * MatrixLinearNs1324 := mul_nonneg (Nat.cast_nonneg _) val_fld_5668
  have h_sum_hyp_226 : ∑ j, logHeight₁ (z'.val (algebraMap k' K' (c j))) ≤ (g₁ : ℝ) * (B * MatrixLinearNs1324) := by
    calc _ ≤ ∑ _j : γ, B * MatrixLinearNs1324 := Finset.sum_le_sum fun j _ => hB j
      _ = (Fintype.card γ : ℝ) * (B * MatrixLinearNs1324) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h_card_le_hyp_260 h_step_hyp_30772
  have h_eq_hyp_9244 : 1 / ((g₁ : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h_le_hyp_9780 1)
  have t1 := mul_le_mul_of_nonneg_right h_eq_hyp_9244 infPlaceFinPlaceDiscrDef
  have t2 := mul_le_mul_of_nonneg_right (show (G g₁ : ℝ) ≤ G'' g by exact_mod_cast h_step_hyp_39806) h_le_hyp_9800
  have matrix_linear_le_lem_2088 : (G g₁ : ℝ) * ∑ j, logHeight₁ (z'.val (algebraMap k' K' (c j))) ≤ G g₁ * ((g₁ : ℝ) * (B * MatrixLinearNs1324)) :=
    mul_le_mul_of_nonneg_left h_sum_hyp_226 (Nat.cast_nonneg _)
  have h_le_hyp_5068 : (G g₁ : ℝ) * g₁ * B + G (g₁ + d) ≤ G'' (g + d) := by
    simp only [h_step_hyp_21066]
    exact_mod_cast hchain
  have matrix_linear_lt_lem_352 := mul_le_mul_of_nonneg_right h_le_hyp_5068 val_fld_5668
  have matrix_linear_eq_lem_662 : ((G g₁ : ℝ) * g₁ * B + G (g₁ + d)) * MatrixLinearNs1324 = (G g₁ : ℝ) * ((g₁ : ℝ) * (B * MatrixLinearNs1324)) + G (g₁ + d) * MatrixLinearNs1324 := by ring
  unfold wittSubspaceDef_390
  linarith [key, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_662]

end WittSubspaceNs718

open WittSubspaceNs718 in
theorem witt_subspace_eq_lem_1850 : WittSubspaceNs718 := by
  intro h_step_hyp_12104 G G' G'' matrix_eq_zero_lem_168 hJ' hT h_eq_hyp_9156 h_step_hyp_45194 h_le_hyp_5934 h_eq_hyp_5894 h_step_hyp_36386 hDE h_step_hyp_48220 g k _ _ θ r ι _ ρ hρ ω G₀ mvpoly_poly_submodule_exists_lem_6 polynomial_rings_eq_lem_148 hΛ hsize h_step_hyp_28838 K _ _ o
    ζ hgen ι' _ σ e hσ hcard h_ne_zero_hyp_1246 F _ _ _ z h_step_hyp_21172 hzρ h_step_hyp_19298 V
  haveI : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
  haveI : IsAlgClosure k (AlgebraicClosure F) := IsAlgClosure.ofAlgebraic k F (AlgebraicClosure F)
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra h
    push_neg at h
    exact h_step_hyp_21172 (funext h)
  set x : Fin (r + 1) → F := (z b)⁻¹ • z with h_step_hyp_6264
  have hxs : ∀ {e' : ℕ} {p : MvPolynomial (Fin (r + 1)) k}, p.IsHomogeneous e' → aeval x p = (z b)⁻¹ ^ e' * aeval z p :=
    fun hp => MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 hp _ _
  have h_eventually_hyp_130 : IsFinrankSumExistsPred e z (fun i => aeval z (σ i)) V = IsFinrankSumExistsPred e x (fun i => aeval x (σ i)) V := by
    have h := witt_subspace_eq_of_fin_place_lem_100 e x (fun i => aeval x (σ i)) hb V
    simp only [h_step_hyp_6264, smul_smul, mul_inv_cancel₀ hb, one_smul] at h
    rw [← h]
    congr 1
    funext i
    rw [hxs (hσ i), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb, one_pow, one_mul]
  have hh : logHeight x = logHeight z := logHeight_smul_eq_logHeight z (inv_ne_zero hb)
  rw [h_eventually_hyp_130, ← hh]
  have hx : ω.IsAbelianHeightsEqZeroPred8 b x := ⟨hΛ b, by simp [x, hb], fun i => by
    obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := hρ i
    rw [hxs matrix_linear_eq_zero_lem_1192, hzρ i, mul_zero]⟩
  have h_step_hyp_43982 : ∃ i, aeval x (σ i) ≠ 0 := by
    obtain ⟨i, hi⟩ := h_step_hyp_19298
    exact ⟨i, by rw [hxs (hσ i)]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb)) hi⟩
  exact witt_subspace_prop_lem_846 matrix_eq_zero_lem_168 hJ' hT h_step_hyp_12104 h_eq_hyp_9156 h_step_hyp_45194 h_le_hyp_5934 h_eq_hyp_5894 h_step_hyp_36386 hDE h_step_hyp_48220
    ⟨k, r, ι, ρ, hρ, ω, G₀, mvpoly_poly_submodule_exists_lem_6, polynomial_rings_eq_lem_148, AlgebraicClosure F⟩ hΛ ⟨inferInstance, hsize, h_step_hyp_28838⟩ K o ζ hgen hσ hcard h_ne_zero_hyp_1246 F
    x hx h_step_hyp_43982 V

end Corollaries.LogCotangent
