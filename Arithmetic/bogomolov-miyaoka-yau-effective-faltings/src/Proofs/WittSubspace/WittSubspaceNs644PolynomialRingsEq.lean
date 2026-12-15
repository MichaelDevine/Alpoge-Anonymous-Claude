module
public import Proofs.PolynomialRings.WittSubspaceNs644CoreArithmeticExists
public import Proofs.PolynomialRings.ArtinGaloisNs2802Value2
public import Proofs.ArtinGalois.Frames2WittSubspaceNs16
public import Proofs.ArtinGalois.Frames2ArtinGalois1890
public import Proofs.WittSubspace.Frames2IdealNormIdeal
public import Proofs.AbelianHeights.Frames2MvpolyPolyLe
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsMvpoly
public import Proofs.WittSubspace.WittSubspaceNs988FinPlaceNe
public import Proofs.PolynomialRings.WittSubspaceNs988PolynomialRingsEq
public import Proofs.WittSubspace.WittSubspaceNs988FinPlaceIdeal
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs644
open NumberField Height Module MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {A B σ : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : σ → A)
    (Q : MvPolynomial σ ℤ) : φ (aeval x Q) = aeval (φ ∘ x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem artin_galois_eq_lem_8608 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {e : ℕ} {w : τ → A}
    {x : A} (h : AlgOfSize e w x) : AlgOfSize e (φ ∘ w) (φ x) := by
  obtain ⟨H, h0, hb, he⟩ := h
  refine ⟨H, h0, hb, ?_⟩
  have hc : (fun o : Option τ => o.elim (φ x) (φ ∘ w)) = φ ∘ fun o => o.elim x w := by
    funext o
    cases o <;> rfl
  rw [hc, ← polynomial_rings_eq_of_mvpoly_poly_lem_142, he, map_zero]

private theorem matrix_linear_le_lem_1434 {τ R : Type} [CommRing R] (v : τ → R) : AlgOfSize 1 v 0 :=
  ⟨X none, X_ne_zero _, (combinatorics_graph_eq_lem_6106 (Option τ) τ 1 1 0 0).2.2.1 none, by simp⟩

private theorem artin_galois_prop_of_mvpoly_poly_lem_342 {τ R : Type} [CommRing R] (v : τ → R) {e : ℕ} (he : 1 ≤ e)
    {H : MvPolynomial τ ℤ} (hH : Bounded2 e H) : AlgOfSize (e + 1) v (aeval v H) := by
  have hX : Bounded2 e (X none : MvPolynomial (Option τ) ℤ) :=
    (combinatorics_graph_eq_lem_6106 (Option τ) τ 1 e (X none) 0).1 he ((combinatorics_graph_eq_lem_6106 (Option τ) τ 1 e 0 0).2.2.1 none)
  have hR : Bounded2 e (-(rename some H)) :=
    (combinatorics_graph_eq_lem_6106 (Option τ) τ e e (rename some H) 0).2.2.2.2.1
      ((combinatorics_graph_eq_lem_6106 τ (Option τ) e e H 0).2.2.2.2.2.2.2.2.2.1 hH some)
  refine ⟨X none + -(rename some H), ?_, (combinatorics_graph_eq_lem_6106 (Option τ) τ e e _ _).2.2.2.2.2.1 hX hR, ?_⟩
  · intro h0
    have e1 : eval (fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) (rename some H) =
        eval (fun _ => (0 : ℤ)) H := by rw [eval_rename]; rfl
    have e0 : eval (fun o : Option τ => o.elim (0 : ℤ) fun _ => 0) (rename some H) =
        eval (fun _ => (0 : ℤ)) H := by rw [eval_rename]; rfl
    have h1 := congrArg (eval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h0
    have h2 := congrArg (eval fun o : Option τ => o.elim (0 : ℤ) fun _ => 0) h0
    rw [map_add, map_neg, eval_X, e1, map_zero] at h1
    rw [map_add, map_neg, eval_X, e0, map_zero] at h2
    simp only [Option.elim] at h1 h2
    omega
  · have hc : (fun o : Option τ => o.elim (aeval v H) v) ∘ some = v := rfl
    rw [map_add, map_neg, aeval_X, aeval_rename, hc]
    simp

private theorem artin_galois_prop_lem_1126 {τ R : Type} [CommRing R] {e e' : ℕ} {w : τ → R} {x : R} (h : e ≤ e')
    (hx : QuotOfSize e w x) : QuotOfSize e' w x := by
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hab⟩ := hx
  exact ⟨a, b, (combinatorics_graph_eq_lem_6106 _ ℤ _ _ a a).1 h ha, (combinatorics_graph_eq_lem_6106 _ ℤ _ _ b b).1 h hb, polynomial_rings_eq_lem_496, hab⟩

private theorem artin_galois_mem_of_mvpoly_poly_lem_66 {K F σ : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) (x : σ → K)
    (hx : ∀ i, x i ∈ z.A) (Q : MvPolynomial σ ℤ) :
    aeval x Q ∈ z.A ∧ z.val (aeval x Q) = aeval (fun i => z.val (x i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have ha : ((a : K) : K) ∈ z.A := intCast_mem z.A a
    refine ⟨by simpa using ha, ?_⟩
    rw [aeval_C, aeval_C, eq_intCast (algebraMap ℤ K) a, eq_intCast (algebraMap ℤ F) a,
      WittSubspaceNs988.polynomial_rings_eq_lem_4206 z ha]
    have : (⟨(a : K), ha⟩ : z.A) = (a : z.A) := Subtype.ext (by simp)
    rw [this, map_intCast]
  | add p p' hp hp' =>
    rw [map_add, map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [WittSubspaceNs988.artin_galois_mem_lem_22 z hp.1 hp'.1, hp.2, hp'.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨mul_mem hp.1 (hx i), by rw [WittSubspaceNs988.artin_galois_mem_lem_24 z hp.1 (hx i), hp.2]⟩

private def schemesCurvesDef_730 {L K F : Type} [Field L] [Field K] [Field F] (φ : L →+* K) (z : CoreArithmeticNs62 K F) : CoreArithmeticNs62 L F where
  A := z.A.comap φ
  φ := z.φ.comp (φ.restrict (z.A.comap φ) z.A fun _ h => h)

private theorem schemes_curves_eq_lem_2748 {L K F : Type} [Field L] [Field K] [Field F] (φ : L →+* K) (z : CoreArithmeticNs62 K F) (x : L) :
    (schemesCurvesDef_730 φ z).val x = z.val (φ x) := by
  unfold CoreArithmeticNs62.val
  by_cases h : φ x ∈ z.A
  · rw [dif_pos (show x ∈ (schemesCurvesDef_730 φ z).A from h), dif_pos h]
    rfl
  · rw [dif_neg (show x ∉ (schemesCurvesDef_730 φ z).A from h), dif_neg h]

private theorem fin_place_log_eq_zero_of_inf_place_lem_2 {F : Type} [Field F] [NumberField F] {q : F} (hq : q ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v q) + ∑ᶠ w : FinitePlace F, Real.log (w q) = 0 := by
  classical
  have core_arithmetic_eq_lem_15176 : ∀ v : InfinitePlace F, 0 < v q := fun v => v.1.pos hq
  have hw : ∀ w : FinitePlace F, 0 < w q := fun w => w.1.pos hq
  have hfin : (Function.mulSupport fun w : FinitePlace F => w q).Finite := FinitePlace.hasFiniteMulSupport hq
  set S := hfin.toFinset
  have hS : ∀ w, w ∉ S → w q = 1 := fun w hw => by
    simpa [S, Function.mem_mulSupport] using hw
  have h_mem_hyp_110 : ∏ᶠ w : FinitePlace F, w q = ∏ w ∈ S, w q :=
    finprod_eq_prod_of_mulSupport_subset _ fun w hw => by simpa [S] using hw
  have h_eq_hyp_2060 : ∑ᶠ w : FinitePlace F, Real.log (w q) = ∑ w ∈ S, Real.log (w q) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by
      by_contra h
      exact hw (show Real.log (w q) = 0 by rw [hS w h, Real.log_one])
  have mvpoly_poly_tot_deg_le_lem_206 := NumberField.prod_abs_eq_one hq
  rw [h_mem_hyp_110] at mvpoly_poly_tot_deg_le_lem_206
  have h := congrArg Real.log mvpoly_poly_tot_deg_le_lem_206
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (core_arithmetic_eq_lem_15176 v) _).ne'
    (Finset.prod_pos fun w _ => hw w).ne', Real.log_prod, Real.log_prod] at h
  · rw [h_eq_hyp_2060]
    simpa only [Real.log_pow] using h
  · intro w _
    exact (hw w).ne'
  · intro v _
    exact (pow_pos (core_arithmetic_eq_lem_15176 v) _).ne'

theorem witt_subspace_prop_of_mvpoly_poly_lem_326 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') (hT : PolynomialRingsNs54 G) {g : ℕ} {γ k : Type}
    [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : PolynomialRingsNs1216 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    {Φ : ω.SchemesCurvesNs168 o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))} (hΦ : Φ.PolynomialRingsNs1340 g c U T) {Y : Type}
    [Fintype Y] (y : Y → Fin Φ.n → K) (hY : Fintype.card Y ≤ G^[20] g)
    (hy : ∀ f m, AlgOfSize (G^[20] g) (polynomialRingsDef_1208 c U ξ T) (y f m)) (h_exists_hyp_344 : ∀ f, matrixDetDef_46 Φ (y f) ≠ 0)
    {F : Type} [Field F] [NumberField F] (z : CoreArithmeticNs62 K F) (hz : IsTendstoExistsPred6 (G' g) (polynomialRingsDef_1208 c U ξ T) z)
    (a : InfinitePlace F → Y) (b : FinitePlace F → Y) :
    infPlaceFinPlaceDef_4 (fun f => z.val (matrixDetDef_46 Φ (y f))) (fun f m => z.val (y f m)) a b ≤
      (1 / (g + 1) : ℝ) * logHeight (fun l => z.val (ξ l)) +
        (G' g / 4 : ℝ) * ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) +
        (G' (g + finrank ℚ F) / 4 : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  haveI := WittSubspaceNs988.lin_indep_sum_exists_lem_12 (k := k) (K := K)
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  have MatrixLinearStruct158 := core_arithmetic_eq_lem_4820 G hG
  have h_step_hyp_58680 : ∀ b, G^[99] b ≤ G' b := ((MatrixLinearStruct158.2.2.2.2.2.2.2.2.2.2 0 G' matrix_eq_zero_lem_168).1).2
  have hmono : ∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b' := MatrixLinearStruct158.2.2.2.1
  have core_arithmetic_exists_lem_630 : ∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b :=
    fun i b x y hx hy => ⟨(MatrixLinearStruct158.2.2.2.2.1 i b x y hx hy).1, (MatrixLinearStruct158.2.2.2.2.1 i b x y hx hy).2.1⟩
  have ideal_mem_lem_130 : ∀ i b, b ≤ G^[i] b := fun i b => hmono 0 i b b (Nat.zero_le _) le_rfl
  have h_eq_hyp_6070 : ∀ i b, 3 ≤ i → 10 ^ 9 ≤ G^[i] b := fun i b hi => (MatrixLinearStruct158.2.2.2.2.2.1 b).trans (hmono 3 i b b hi le_rfl)
  have hG' : ∀ i ≤ 99, ∀ b, G^[i] b ≤ G' b := fun i hi b => (hmono i 99 b b hi le_rfl).trans (h_step_hyp_58680 b)
  have hsucc : ∀ i b, G (G^[i] b) = G^[i + 1] b := fun i b => (Function.iterate_succ_apply' G i b).symm
  have hL : PolynomialRingsNs10.CoreArithmeticNs134 G := hT.1
  have hind : AlgebraicIndependent ℚ (polynomialRingsDef_1208 c U ξ T) := hΦ.2.2.2.2.1
  have hn : Φ.n = T.card := Frames2.card_eq_lem_302 hΦ
  have hcard : Fintype.card γ + r + 1 ≤ g := by have := hΦ.2.1; omega
  have h_le_hyp_5486 : T.card ≤ r + 1 := by simpa using T.card_le_univ
  have hng : Φ.n ≤ g := by omega
  have hUg : Fintype.card U ≤ g := by
    rw [Fintype.card_coe]
    exact U.card_le_univ.trans (by omega)
  have hy0 : ∀ f m, y f m ≠ 0 := by
    intro f m h0
    apply h_exists_hyp_344 f
    unfold matrixDetDef_46
    exact Matrix.det_eq_zero_of_row_eq_zero m fun t => by simp [h0]
  have h_step_hyp_29258 : ∀ j, AlgOfSize g (polynomialRingsDef_1208 c U ξ T) (algebraMap k K (c j)) := CoreArithmeticNs2600.polynomial_rings_prop_lem_688 hΦ
  have h_step_hyp_17318 : ∀ i l, AlgOfSize g (polynomialRingsDef_1208 c U ξ T) (Φ.D i (ξ l)) := fun i l => (hΦ.2.2.2.2.2.2 l).2 i
  have log_height_finrank_log_le_lem_8 : ∀ i, AlgOfSize (G^[27] g) (polynomialRingsDef_1208 c U ξ T) (Frames2.mvpolyPolyCoeffDef c ξ y i) := by
    rintro ((j | l) | ⟨f, m⟩)
    · exact CoreArithmeticNs2600.artin_galois_prop_lem_3028 (ideal_mem_lem_130 27 g) (h_step_hyp_29258 j)
    · exact CoreArithmeticNs2600.artin_galois_prop_lem_3028 (ideal_mem_lem_130 27 g) (hΦ.2.2.2.2.2.2 l).1
    · exact CoreArithmeticNs2600.artin_galois_prop_lem_3028 (hmono 20 27 g g (by omega) le_rfl) (hy f m)
  have hm : Fintype.card (Frames2.WittSubspaceNs16 γ r Y Φ.n) + 2 ≤ G^[27] g := by
    have h1 : Fintype.card Y * Φ.n ≤ G^[21] g :=
      (core_arithmetic_exists_lem_630 20 g _ _ hY ((hng.trans (ideal_mem_lem_130 20 g)))).2
    have h2 : Fintype.card γ + (r + 1) + 2 ≤ G^[21] g :=
      (core_arithmetic_exists_lem_630 20 g _ _ ((by omega : Fintype.card γ + (r + 1) ≤ g).trans (ideal_mem_lem_130 20 g))
        ((by norm_num : 2 ≤ 10 ^ 9).trans (h_eq_hyp_6070 20 g (by omega)))).1
    have h3 : Fintype.card Y * Φ.n + (Fintype.card γ + (r + 1) + 2) ≤ G^[22] g := (core_arithmetic_exists_lem_630 21 g _ _ h1 h2).1
    have h4 := hmono 22 27 g g (by omega) le_rfl
    have hc : Fintype.card (Frames2.WittSubspaceNs16 γ r Y Φ.n) = Fintype.card γ + (r + 1) + Fintype.card Y * Φ.n := by
      simp [Frames2.WittSubspaceNs16]
    omega
  obtain ⟨P, IsPrimeLePred116, emb, e, u, σ, h_eq_hyp_2418, h_le_hyp_15198, h_sum_hyp_218, h_step_hyp_51326, h_le_hyp_3772, hquot, hframe, h_step_hyp_5298⟩ :=
    Frames2.core_arithmetic_le_lem_1182 hL hG hn hind y hy0 hm log_height_finrank_log_le_lem_8
  set g₀ := G (G^[27] g) with hg₀
  have h_step_hyp_1024 : g₀ = G^[28] g := hsucc 27 g
  have h_le_hyp_11966 : G g₀ = G^[29] g := by rw [h_step_hyp_1024, hsucc]
  have h_le_hyp_10144 : 1 ≤ g₀ := h_step_hyp_1024 ▸ (by norm_num : 1 ≤ 10 ^ 9).trans (h_eq_hyp_6070 28 g (by omega))
  have val_fld_2938 : G g₀ + 1 ≤ G^[30] g := h_le_hyp_11966 ▸ (core_arithmetic_exists_lem_630 29 g _ _ le_rfl
    ((by norm_num : 1 ≤ 10 ^ 9).trans (h_eq_hyp_6070 29 g (by omega)))).1
  have h_step_hyp_50860 : ∀ x, AlgOfSize (G^[30] g) (polynomialRingsDef_1208 c U ξ T) x → x ∈ z.A ∧ (x ≠ 0 → z.val x ≠ 0) :=
    fun x hx => hz x (CoreArithmeticNs2600.artin_galois_prop_lem_3028 (hG' 30 (by omega) g) hx)
  have h_det_lt_hyp_2 : ∀ a, polynomialRingsDef_1208 c U ξ T a ∈ z.A := by
    intro a
    have h := artin_galois_prop_of_mvpoly_poly_lem_342 (polynomialRingsDef_1208 c U ξ T) le_rfl ((combinatorics_graph_eq_lem_6106 (U ⊕ T) ℤ 1 1 0 0).2.2.1 a)
    rw [aeval_X] at h
    exact (h_step_hyp_50860 _ (CoreArithmeticNs2600.artin_galois_prop_lem_3028 ((by norm_num : 2 ≤ 10 ^ 9).trans (h_eq_hyp_6070 30 g (by omega))) h)).1
  have h_card_le_hyp_232 : Fintype.card Y ≤ g₀ := hY.trans ((hmono 20 28 g g (by omega) le_rfl).trans h_step_hyp_1024.ge)
  have h_mem_hyp_182 : ∀ f s, QuotOfSize g₀ P.x (u f s) := fun f s => artin_galois_prop_lem_1126 h_le_hyp_10144 (hquot f s)
  have h_log_le_hyp_1168 : ∀ f, P.matrixDetDef_90 (u f) ≠ 0 := fun f h0 => h_exists_hyp_344 f (by rw [h_step_hyp_5298 f, h0, map_zero, mul_zero])
  obtain ⟨𝒢, h_step_hyp_61476, h𝒢⟩ := hT.2.2.2.2.2.2.2.2 g₀ P IsPrimeLePred116 Y u h_le_hyp_15198 h_sum_hyp_218 h_card_le_hyp_232 h_mem_hyp_182 h_log_le_hyp_1168
  have h_mvpoly_poly_hyp_94 : ∀ x, (schemesCurvesDef_730 emb z).val x = z.val (emb x) := schemes_curves_eq_lem_2748 emb z
  have h_mem_hyp_260 : ∀ f ∈ 𝒢, f ∈ (schemesCurvesDef_730 emb z).A := by
    intro f hf
    have h1 := artin_galois_eq_lem_8608 emb (h_step_hyp_61476.2 f hf)
    have h2 : emb ∘ (P.x ∘ IsPrimeLePred116) = polynomialRingsDef_1208 c U ξ T ∘ e := funext h_step_hyp_51326
    rw [h2] at h1
    have h3 := Frames2.matrix_linear_iff_lem_602 e.symm h1
    have h4 : (polynomialRingsDef_1208 c U ξ T ∘ e) ∘ e.symm = polynomialRingsDef_1208 c U ξ T := by
      funext a
      simp
    rw [h4] at h3
    exact (h_step_hyp_50860 _ (CoreArithmeticNs2600.artin_galois_prop_lem_3028 (h_le_hyp_11966 ▸ hmono 29 30 g g (by omega) le_rfl) h3)).1
  rcases h𝒢 F (schemesCurvesDef_730 emb z) h_mem_hyp_260 with hex | hsum
  · exfalso
    obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩ := hex
    have prop_fld_520 : rename e H ≠ 0 := fun h => h_ne_zero_hyp_280 (rename_injective e e.injective (by rw [h, map_zero]))
    have h_step_hyp_38632 : Bounded2 (G g₀) (rename e H) := (combinatorics_graph_eq_lem_6106 _ (U ⊕ T) (G g₀) (G g₀) H 0).2.2.2.2.2.2.2.2.2.1 h_step_hyp_60686 e
    have h_eq_hyp_9734 : (fun a => z.val (polynomialRingsDef_1208 c U ξ T a)) ∘ e = fun i => (schemesCurvesDef_730 emb z).val (P.x (IsPrimeLePred116 i)) := by
      funext i
      simp only [Function.comp_apply, h_mvpoly_poly_hyp_94, h_step_hyp_51326]
    have witt_subspace_eq_zero_lem_174 : aeval (fun a => z.val (polynomialRingsDef_1208 c U ξ T a)) (rename e H) = 0 := by
      rw [aeval_rename, h_eq_hyp_9734, h_step_hyp_24646]
    have coeff_ne_zero_of_val_lem : aeval (polynomialRingsDef_1208 c U ξ T) (rename e H) ≠ 0 := by
      intro h0
      apply prop_fld_520
      refine MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_
      rw [map_zero]
      refine algebraicIndependent_iff.1 hind _ ?_
      rw [MvPolynomial.aeval_map_algebraMap]
      exact h0
    have hsz' := artin_galois_prop_of_mvpoly_poly_lem_342 (polynomialRingsDef_1208 c U ξ T) (h_le_hyp_10144.trans (ideal_mem_lem_130 1 g₀)) h_step_hyp_38632
    have hd := h_step_hyp_50860 _ (CoreArithmeticNs2600.artin_galois_prop_lem_3028 val_fld_2938 hsz')
    apply hd.2 coeff_ne_zero_of_val_lem
    rw [(artin_galois_mem_of_mvpoly_poly_lem_66 z _ h_det_lt_hyp_2 _).2]
    exact witt_subspace_eq_zero_lem_174
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hR : Lang.AbelianHeightsNs158 G := hT.2.2.2.2.2.2.1
  set δ := (Matrix.of fun i' i => Φ.D i (ξ (σ.symm i'))).det with hδ
  set CoreArithmeticNs3006 := ∏ j : U, algebraMap k K (c j) with hPc
  have h_ne_zero_hyp_1026 : δ * CoreArithmeticNs3006 ≠ 0 := by
    intro h0
    apply h_exists_hyp_344 (a v₀)
    rw [h_step_hyp_5298, h0, zero_mul]
  have h_eq_hyp_7698 : 1 ≤ g := by omega
  have h_step_hyp_56674 := hL.2.1 (CoreArithmeticNs2600.polynomialRingsDef_336 hΦ)
  have h_mem_hyp_2498 := hL.1 (CoreArithmeticNs2600.polynomialRingsDef_336 hΦ)
  have h_step_hyp_2154 : AlgOfSize (G g) (polynomialRingsDef_1208 c U ξ T) δ :=
    (h_step_hyp_56674 g (Fin Φ.n)).2 _ (by simpa using hng) fun i' i => h_step_hyp_17318 i _
  have h_step_hyp_8910 : AlgOfSize (G g) (polynomialRingsDef_1208 c U ξ T) CoreArithmeticNs3006 := by
    have h : AlgOfSize (G g) (polynomialRingsDef_1208 c U ξ T) (Matrix.diagonal fun j : U => algebraMap k K (c j)).det :=
      (h_step_hyp_56674 g U).2 (Matrix.diagonal fun j : U => algebraMap k K (c j)) hUg fun i j => by
        show AlgOfSize g (polynomialRingsDef_1208 c U ξ T) (Matrix.diagonal (fun j : U => algebraMap k K (c j)) i j)
        by_cases hij : i = j
        · subst hij
          rw [Matrix.diagonal_apply_eq]
          exact h_step_hyp_29258 i
        · rw [Matrix.diagonal_apply_ne _ hij]
          exact CoreArithmeticNs2600.artin_galois_prop_lem_3028 h_eq_hyp_7698 (matrix_linear_le_lem_1434 (polynomialRingsDef_1208 c U ξ T))
    rwa [Matrix.det_diagonal] at h
  have hτ : Fintype.card (U ⊕ T) ≤ G^[20] g := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h1 := U.card_le_univ
    have h2 := ideal_mem_lem_130 20 g
    omega
  have h_step_hyp_28836 : ∀ f, AlgOfSize (G^[24] g) (polynomialRingsDef_1208 c U ξ T) (matrixDetDef_46 Φ (y f)) := by
    intro f
    have hentry : ∀ m t, AlgOfSize (G^[23] g) (polynomialRingsDef_1208 c U ξ T) (Φ.D t (y f m) / y f m) := by
      intro m t
      have sumDef_588 : (CoreArithmeticNs2600.polynomialRingsDef_336 hΦ).ConvexMeasureNs1988 (G^[20] g)
          fun i => ((Φ.D t).restrictScalars ℚ) ((CoreArithmeticNs2600.polynomialRingsDef_336 hΦ).y i) := by
        refine ⟨show Fintype.card (U ⊕ T) ≤ _ from hτ, show Fintype.card (U ⊕ T) ≤ _ from hτ, ?_⟩
        rintro (j | t')
        · show AlgOfSize (G^[20] g) (polynomialRingsDef_1208 c U ξ T) (Φ.D t (algebraMap k K (c j)))
          rw [Derivation.map_algebraMap]
          exact CoreArithmeticNs2600.artin_galois_prop_lem_3028 (h_eq_hyp_7698.trans (ideal_mem_lem_130 20 g)) (matrix_linear_le_lem_1434 _)
        · exact CoreArithmeticNs2600.artin_galois_prop_lem_3028 (ideal_mem_lem_130 20 g) (h_step_hyp_17318 t t')
      have hD := hL.2.2.2.2.2.2.2.1 (CoreArithmeticNs2600.polynomialRingsDef_336 hΦ) (G^[20] g) ((Φ.D t).restrictScalars ℚ) (y f m) sumDef_588
        (hy f m)
      have hinv := (h_mem_hyp_2498 (G^[20] g) (y f m) (y f m) (hy f m) (hy f m)).2.2.2.1
      have hq := (h_mem_hyp_2498 (G (G^[20] g)) _ _ hD hinv).2.1
      rw [div_eq_mul_inv]
      exact CoreArithmeticNs2600.artin_galois_prop_lem_3028 (by rw [hsucc, hsucc]; exact hmono 22 23 g g (by omega) le_rfl) hq
    have diff_det_eq_of_matrix_lem_6 := (h_step_hyp_56674 (G^[23] g) (Fin Φ.n)).2 (Matrix.of fun m t => Φ.D t (y f m) / y f m)
      (by simpa using hng.trans (ideal_mem_lem_130 23 g)) fun m t => hentry m t
    rw [hsucc] at diff_det_eq_of_matrix_lem_6
    exact diff_det_eq_of_matrix_lem_6
  have h_scheme_hyp_4 : ∀ f, emb (P.matrixDetDef_90 (u f)) = matrixDetDef_46 Φ (y f) * (δ * CoreArithmeticNs3006)⁻¹ := fun f => by
    rw [h_step_hyp_5298 f, mul_comm (δ * CoreArithmeticNs3006), mul_assoc, mul_inv_cancel₀ h_ne_zero_hyp_1026, mul_one]
  have h_step_hyp_13962 : ∀ f, AlgOfSize (G^[25] g) (polynomialRingsDef_1208 c U ξ T) (emb (P.matrixDetDef_90 (u f))) := by
    intro f
    rw [h_scheme_hyp_4 f]
    have h1 := (h_mem_hyp_2498 (G g) δ CoreArithmeticNs3006 h_step_hyp_2154 h_step_hyp_8910).2.1
    have h2 := (h_mem_hyp_2498 (G (G g)) _ _ h1 h1).2.2.2.1
    have h3 := (h_mem_hyp_2498 (G^[24] g) _ _ (h_step_hyp_28836 f) (CoreArithmeticNs2600.artin_galois_prop_lem_3028 (hmono 3 24 g g (by omega) le_rfl) h2)).2.1
    rw [hsucc] at h3
    exact h3
  have h_le_hyp_10984 : ∀ i ≤ 30, ∀ x, AlgOfSize (G^[i] g) (polynomialRingsDef_1208 c U ξ T) x → x ∈ z.A ∧ (x ≠ 0 → z.val x ≠ 0) :=
    fun i hi x hx => h_step_hyp_50860 x (CoreArithmeticNs2600.artin_galois_prop_lem_3028 (hmono i 30 g g hi le_rfl) hx)
  have hyA : ∀ f m, y f m ∈ z.A ∧ z.val (y f m) ≠ 0 := fun f m =>
    ⟨(h_le_hyp_10984 20 (by omega) _ (hy f m)).1, (h_le_hyp_10984 20 (by omega) _ (hy f m)).2 (hy0 f m)⟩
  have hcU : ∀ j : U, z.val (algebraMap k K (c j)) ≠ 0 := fun j =>
    (h_le_hyp_10984 0 (by omega) _ (h_step_hyp_29258 j)).2 (hind.ne_zero (.inl j))
  have h_mvpoly_poly_ne_zero_hyp_20 := h_le_hyp_10984 1 (by omega) δ h_step_hyp_2154
  have h_eq_hyp_180 := h_le_hyp_10984 1 (by omega) CoreArithmeticNs3006 h_step_hyp_8910
  have h_mem_hyp_18 : δ * CoreArithmeticNs3006 ∈ z.A := mul_mem h_mvpoly_poly_ne_zero_hyp_20.1 h_eq_hyp_180.1
  have polynomial_rings_eq_lem_1442 : z.val (δ * CoreArithmeticNs3006) ≠ 0 := by
    rw [WittSubspaceNs988.artin_galois_mem_lem_24 z h_mvpoly_poly_ne_zero_hyp_20.1 h_eq_hyp_180.1]
    exact mul_ne_zero (h_mvpoly_poly_ne_zero_hyp_20.2 (left_ne_zero_of_mul h_ne_zero_hyp_1026)) (h_eq_hyp_180.2 (right_ne_zero_of_mul h_ne_zero_hyp_1026))
  have h_step_hyp_36432 : ∀ f, emb (P.matrixDetDef_90 (u f)) ∈ z.A ∧ z.val (emb (P.matrixDetDef_90 (u f))) ≠ 0 := fun f =>
    ⟨(h_le_hyp_10984 25 (by omega) _ (h_step_hyp_13962 f)).1, (h_le_hyp_10984 25 (by omega) _ (h_step_hyp_13962 f)).2
      fun h0 => h_log_le_hyp_1168 f (h_eq_hyp_2418 (h0.trans (map_zero emb).symm))⟩
  have h_mem_hyp_2638 : ∀ f, z.val (matrixDetDef_46 Φ (y f)) =
      z.val (δ * CoreArithmeticNs3006) * (schemesCurvesDef_730 emb z).val (P.matrixDetDef_90 (u f)) := by
    intro f
    rw [h_mvpoly_poly_hyp_94, h_step_hyp_5298 f, WittSubspaceNs988.artin_galois_mem_lem_24 z h_mem_hyp_18 (h_step_hyp_36432 f).1]
  have hu' : ∀ f s, (schemesCurvesDef_730 emb z).val (u f s) ≠ 0 := by
    intro f s
    rw [h_mvpoly_poly_hyp_94]
    rcases hframe f s with ⟨j, hj⟩ | ⟨m, hm⟩
    · rw [hj]
      exact hcU j
    · rw [hm]
      exact (hyA f m).2
  have h_eq_zero_hyp_4 := Frames2.fin_place_log_height_exists_of_abs_lem (fun j : U => z.val (algebraMap k K (c j))) hcU
  have h_finite_hyp_54 : (Function.support fun w : FinitePlace F => Real.log (w (z.val (δ * CoreArithmeticNs3006)))).Finite :=
    (FinitePlace.hasFiniteMulSupport polynomial_rings_eq_lem_1442).subset fun w hw h1 => hw (by simp [h1])
  have hcomp := WittSubspaceNs988.witt_subspace_prop_of_inf_place_fin_place_lem_8
    (fun f => z.val (matrixDetDef_46 Φ (y f))) (fun f m => z.val (y f m)) a b
    (fun f => (schemesCurvesDef_730 emb z).val (P.matrixDetDef_90 (u f))) (fun f s => (schemesCurvesDef_730 emb z).val (u f s)) a b
    (fun f m => (hyA f m).2) hu' (fun v => Real.log (v (z.val (δ * CoreArithmeticNs3006))))
    (fun w => Real.log (w (z.val (δ * CoreArithmeticNs3006)))) h_finite_hyp_54
    (fun w => ∃ j : U, w (z.val (algebraMap k K (c j))) ≠ 1) h_eq_zero_hyp_4.1
    (fun v => by
      beta_reduce
      rw [h_mem_hyp_2638, map_mul, Real.log_mul (InfinitePlace.pos_iff.2 polynomial_rings_eq_lem_1442).ne'
        (InfinitePlace.pos_iff.2 (by rw [h_mvpoly_poly_hyp_94]; exact (h_step_hyp_36432 _).2)).ne'])
    (fun w => by
      beta_reduce
      have hN : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := Real.log_natCast_nonneg _
      rw [h_mem_hyp_2638, map_mul, Real.log_mul (FinitePlace.pos_iff.2 polynomial_rings_eq_lem_1442).ne'
        (FinitePlace.pos_iff.2 (by rw [h_mvpoly_poly_hyp_94]; exact (h_step_hyp_36432 _).2)).ne']
      by_cases hA : ∃ t, w (z.val (y (b w) t)) ≠ 1 <;>
      by_cases hB : ∃ s, w ((schemesCurvesDef_730 emb z).val (u (b w) s)) ≠ 1 <;>
      by_cases hC : ∃ j : U, w (z.val (algebraMap k K (c j))) ≠ 1 <;>
      simp only [hA, hB, hC, if_true, if_false] <;> first
        | linarith
        | (exfalso
           obtain ⟨s, hs⟩ := hB
           rcases hframe (b w) s with ⟨j, hj⟩ | ⟨m, hm⟩
           · exact hC ⟨j, by rwa [h_mvpoly_poly_hyp_94, hj] at hs⟩
           · exact hA ⟨m, by rwa [h_mvpoly_poly_hyp_94, hm] at hs⟩))
  have mvpoly_poly_tot_deg_le_lem_206 := fin_place_log_eq_zero_of_inf_place_lem_2 polynomial_rings_eq_lem_1442
  have h_step_hyp_182 : 0 ≤ logHeight (fun l => z.val (ξ l)) := logHeight_nonneg _
  have h_ne_zero_hyp_124 : 0 ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have h_sum_hyp_198 : ∑ j : U, logHeight₁ (z.val (algebraMap k K (c j))) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := by
    rw [Finset.sum_coe_sort U (fun j => logHeight₁ (z.val (algebraMap k K (c j))))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun j _ _ => zero_le_logHeight₁ _
  have h_eq_hyp_1326 : infPlaceFinPlaceDef_4 (fun f => z.val (matrixDetDef_46 Φ (y f))) (fun f m => z.val (y f m)) a b ≤
      infPlaceFinPlaceDef_4 (fun f => (schemesCurvesDef_730 emb z).val (P.matrixDetDef_90 (u f))) (fun f s => (schemesCurvesDef_730 emb z).val (u f s)) a b
        + 2 * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := by
    have h := hcomp
    have h2 := h_eq_zero_hyp_4.2
    beta_reduce at h h2
    have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (z.val (δ * CoreArithmeticNs3006))) +
        ∑ᶠ w : FinitePlace F, Real.log (w (z.val (δ * CoreArithmeticNs3006))) = 0 := mvpoly_poly_tot_deg_le_lem_206
    refine h.trans ?_
    rw [add_assoc (infPlaceFinPlaceDef_4 (fun f => (schemesCurvesDef_730 emb z).val (P.matrixDetDef_90 (u f)))
      (fun f s => (schemesCurvesDef_730 emb z).val (u f s)) a b), e, add_zero]
    have h4 := h2.trans (by linarith [h_sum_hyp_198] : 2 * ∑ j : U, logHeight₁ (z.val (algebraMap k K (c j))) ≤
      2 * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))))
    convert add_le_add (le_refl (infPlaceFinPlaceDef_4 (fun f => (schemesCurvesDef_730 emb z).val (P.matrixDetDef_90 (u f)))
      (fun f s => (schemesCurvesDef_730 emb z).val (u f s)) a b)) h4 using 3
    congr 1
    funext w
    by_cases hc : ∃ j : U, w (z.val (algebraMap k K (c j))) ≠ 1
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]
  have h_step_hyp_59752 : z.val (ξ o) = 1 := by
    rw [Φ.mvpolyPolyCardDef_18.2.1]
    exact WittSubspaceNs988.tensor_liouville_eq_zero_lem_2 z
  have h_log_height_hyp_36 : ∀ l, logHeight₁ (z.val (ξ l)) ≤ logHeight (fun l => z.val (ξ l)) := by
    intro l
    rw [logHeight₁_eq_logHeight]
    have h : ![z.val (ξ l), 1] = (fun l => z.val (ξ l)) ∘ ![l, o] := by
      ext i
      fin_cases i
      · rfl
      · exact h_step_hyp_59752.symm
    rw [h]
    exact logHeight_comp_le _ _
  have h_log_height_sum_hyp_4 : ∑ a', logHeight₁ (z.val (polynomialRingsDef_1208 c U ξ T a')) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) := by
    rw [Fintype.sum_sum_type]
    have h2 : ∑ t : T, logHeight₁ (z.val (ξ t)) ≤ (r + 1) * logHeight (fun l => z.val (ξ l)) := by
      calc _ ≤ ∑ _t : T, logHeight (fun l => z.val (ξ l)) := Finset.sum_le_sum fun t _ => h_log_height_hyp_36 t
        _ = (T.card : ℝ) * logHeight (fun l => z.val (ξ l)) := by simp
        _ ≤ (r + 1) * logHeight (fun l => z.val (ξ l)) := mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_5486) h_step_hyp_182
    exact add_le_add h_sum_hyp_198 h2
  have h_le_hyp_11598 : G^[20] g + 1 ≤ G' g := by
    have h1 : G^[20] g < G^[21] g := by
      have h := MatrixLinearStruct158.1 (G^[20] g)
      rw [hsucc] at h
      exact h
    have h2 := hG' 21 (by omega) g
    omega
  have h_mem_hyp_1420 : ∀ f m, logHeight₁ (z.val (y f m)) ≤
      (G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)))) := by
    intro f m
    have h := Frames2.log_height_finrank_le_of_mvpoly_poly_lem_26 hR hind h_le_hyp_11598 (hy f m) z hz
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    linarith
  have hW : ∑ i, logHeight₁ (z.val (Frames2.mvpolyPolyCoeffDef c ξ y i)) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) +
      ((Fintype.card Y : ℝ) * Φ.n) * ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Frames2.mvpolyPolyCoeffDef, Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ l, logHeight₁ (z.val (ξ l)) ≤ (r + 1) * logHeight (fun l => z.val (ξ l)) := by
      calc _ ≤ ∑ _l : Fin (r + 1), logHeight (fun l => z.val (ξ l)) := Finset.sum_le_sum fun l _ => h_log_height_hyp_36 l
        _ = (r + 1) * logHeight (fun l => z.val (ξ l)) := by simp
    have h2 : ∑ f, ∑ m, logHeight₁ (z.val (y f m)) ≤ ((Fintype.card Y : ℝ) * Φ.n) *
        ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) := by
      calc _ ≤ ∑ _f : Y, ∑ _m : Fin Φ.n,
            ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) :=
            Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun m _ => h_mem_hyp_1420 f m
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    linarith
  have h_log_hyp_368 : logHeight (fun i => (schemesCurvesDef_730 emb z).val (P.x i)) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) +
      ((Fintype.card Y : ℝ) * Φ.n) * ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) := by
    have h : (fun i => (schemesCurvesDef_730 emb z).val (P.x i)) = fun i => z.val (emb (P.x i)) := funext fun i => h_mvpoly_poly_hyp_94 _
    rw [h]
    exact (h_le_hyp_3772 F z).trans hW
  have h_le_hyp_2142 : 1 ≤ G^[22] g := (by norm_num : 1 ≤ 10 ^ 9).trans (h_eq_hyp_6070 22 g (by omega))
  have n1 : Fintype.card Y * Φ.n ≤ G^[21] g := (core_arithmetic_exists_lem_630 20 g _ _ hY (hng.trans (ideal_mem_lem_130 20 g))).2
  have polynomial_rings_not_lem_24 : Fintype.card Y * Φ.n * G (G^[20] g) ≤ G^[22] g := by
    rw [hsucc]
    exact (core_arithmetic_exists_lem_630 21 g _ _ n1 le_rfl).2
  have convexMeasureDef_106 : 1 + Fintype.card Y * Φ.n * G (G^[20] g) ≤ G^[23] g := (core_arithmetic_exists_lem_630 22 g _ _ h_le_hyp_2142 polynomial_rings_not_lem_24).1
  have polynomial_rings_le_lem_1608 : (r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) ≤ G^[24] g :=
    (core_arithmetic_exists_lem_630 23 g _ _ ((by omega : r + 1 ≤ g).trans (ideal_mem_lem_130 23 g)) convexMeasureDef_106).2
  have hg1 : g + 1 ≤ G^[24] g := (MatrixLinearStruct158.1 g).trans_le (hmono 1 24 g g (by omega) le_rfl)
  have polynomial_rings_le_lem_1756 : (r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) * (g + 1) ≤ G^[25] g :=
    (core_arithmetic_exists_lem_630 24 g _ _ polynomial_rings_le_lem_1608 hg1).2
  have polynomial_rings_le_lem_1080 : G^[25] g ≤ g₀ := (hmono 25 28 g g (by omega) le_rfl).trans h_step_hyp_1024.ge
  have val_fld_6070 : G^[23] g ≤ g₀ := (hmono 23 28 g g (by omega) le_rfl).trans h_step_hyp_1024.ge
  have hB : 12 ≤ G' g := (by norm_num : 12 ≤ 10 ^ 9).trans ((h_eq_hyp_6070 3 g le_rfl).trans (hG' 3 (by omega) g))
  have hC : 4 * (finrank ℚ F + G (g₀ + finrank ℚ F)) ≤ G' (g + finrank ℚ F) := by
    have c1 : g₀ ≤ G^[28] (g + finrank ℚ F) := h_step_hyp_1024.le.trans (hmono 28 28 _ _ le_rfl (by omega))
    have c2 : finrank ℚ F ≤ G^[28] (g + finrank ℚ F) := (by omega : finrank ℚ F ≤ g + finrank ℚ F).trans (ideal_mem_lem_130 28 _)
    have matrix_linear_eq_lem_12938 := (core_arithmetic_exists_lem_630 28 _ _ _ c1 c2).1
    have combinatoricsGraphDef_634 : G (g₀ + finrank ℚ F) ≤ G^[30] (g + finrank ℚ F) := by
      have h : G (g₀ + finrank ℚ F) ≤ G (G^[29] (g + finrank ℚ F)) := hmono 1 1 _ _ le_rfl matrix_linear_eq_lem_12938
      rw [hsucc] at h
      exact h
    have combinatoricsGraphDef_290 : finrank ℚ F ≤ G^[30] (g + finrank ℚ F) := (by omega : finrank ℚ F ≤ g + finrank ℚ F).trans (ideal_mem_lem_130 30 _)
    have polynomial_rings_prop_lem_1164 := (core_arithmetic_exists_lem_630 30 _ _ _ combinatoricsGraphDef_290 combinatoricsGraphDef_634).1
    have matrix_linear_prop_lem_1382 := (core_arithmetic_exists_lem_630 31 _ _ _ ((by norm_num : 4 ≤ 10 ^ 9).trans (h_eq_hyp_6070 31 _ (by omega))) polynomial_rings_prop_lem_1164).2
    exact (matrix_linear_prop_lem_1382 : 4 * (finrank ℚ F + G (g₀ + finrank ℚ F)) ≤ G^[32] (g + finrank ℚ F)).trans
      (hG' 32 (by omega) _)
  have h_eq_hyp_5348 : 1 ≤ 1 + Real.log |(discr F : ℝ)| := WittSubspaceNs988.discr_log_abs_le_lem_26 F
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ (finrank ℚ F : ℝ) := Nat.cast_nonneg _
  have val_fld_4070 : 0 ≤ ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)) := by positivity
  have h_lt_hyp_1018 : (0 : ℝ) < (g₀ : ℝ) + 1 := by positivity
  have hα1 : (1 / ((g₀ : ℝ) + 1)) * ((r + 1) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)))) ≤ 1 / ((g : ℝ) + 1) := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ h_lt_hyp_1018 (by positivity)]
    have hc : ((((r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) * (g + 1) : ℕ) : ℝ)) ≤ ((g₀ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) * (g + 1) ≤ g₀ + 1)
    push_cast at hc
    linarith
  have hα2 : (1 / ((g₀ : ℝ) + 1)) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ))) ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one h_lt_hyp_1018]
    have hc : (((1 + Fintype.card Y * Φ.n * G (G^[20] g) : ℕ) : ℝ)) ≤ ((g₀ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 + Fintype.card Y * Φ.n * G (G^[20] g) ≤ g₀ + 1)
    push_cast at hc
    linarith
  have hα0 : (0 : ℝ) ≤ 1 / ((g₀ : ℝ) + 1) := by positivity
  have hα3 : (1 / ((g₀ : ℝ) + 1)) * ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)) ≤ 1 := by nlinarith
  have hs := hsum a b
  have h_eq_hyp_2354 := mul_le_mul_of_nonneg_left h_log_hyp_368 hα0
  have matrix_linear_eq_lem_5150 : (1 / ((g₀ : ℝ) + 1)) * ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) +
      ((Fintype.card Y : ℝ) * Φ.n) * ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)))))) =
      ((1 / ((g₀ : ℝ) + 1)) * ((r + 1) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ))))) * logHeight (fun l => z.val (ξ l)) +
        ((1 / ((g₀ : ℝ) + 1)) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)))) * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + ((1 / ((g₀ : ℝ) + 1)) * ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ))) * (finrank ℚ F : ℝ) := by
    ring
  have t1 := mul_le_mul_of_nonneg_right hα1 h_step_hyp_182
  have t2 := mul_le_mul_of_nonneg_right hα2 h_ne_zero_hyp_124
  have matrix_linear_le_lem_2088 := mul_le_mul_of_nonneg_right hα3 core_arithmetic_exists_lem_828
  have hB' : (12 : ℝ) ≤ G' g := by exact_mod_cast hB
  have matrix_linear_lt_lem_352 : 3 * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) ≤ (G' g / 4 : ℝ) * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_hyp_124
  have hC' : (4 : ℝ) * ((finrank ℚ F : ℝ) + (G (g₀ + finrank ℚ F) : ℝ)) ≤ (G' (g + finrank ℚ F) : ℝ) := by
    exact_mod_cast hC
  have matrix_linear_eq_lem_12402 : (finrank ℚ F : ℝ) + (G (g₀ + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      (G' (g + finrank ℚ F) / 4 : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    have h_diff_on_diff_hyp_6 : (finrank ℚ F : ℝ) ≤ (finrank ℚ F : ℝ) * (1 + Real.log |(discr F : ℝ)|) := le_mul_of_one_le_right core_arithmetic_exists_lem_828 h_eq_hyp_5348
    have hle : (finrank ℚ F : ℝ) + (G (g₀ + finrank ℚ F) : ℝ) ≤ (G' (g + finrank ℚ F) / 4 : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_right hle (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    rw [add_mul] at this
    linarith
  linarith

end Corollaries.LogCotangent.WittSubspaceNs644
