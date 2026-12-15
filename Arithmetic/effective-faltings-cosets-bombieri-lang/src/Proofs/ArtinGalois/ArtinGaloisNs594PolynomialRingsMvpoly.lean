module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs594
open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_220 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

private theorem artin_galois_prop_of_mvpoly_poly_lem_126 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (f : σ → τ) :
    Bounded2 g (rename f P) :=
  (combinatorics_graph_eq_lem_6106 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_45232⟩ := hx
  exact ⟨H, h_ne_zero_hyp_280, polynomial_rings_prop_of_mvpoly_poly_lem_220 h h_step_hyp_60686, h_step_hyp_45232⟩

private theorem artin_galois_eq_of_mvpoly_poly_lem_202 {σ K₁ K₂ : Type} [CommRing K₁] [CommRing K₂] (f : K₁ →+* K₂)
    (u : σ → K₁) (H : MvPolynomial σ ℤ) : aeval (f ∘ u) H = f (aeval u H) := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem artin_galois_eq_lem_8608 {σ τ K₁ K₂ : Type} [CommRing K₁] [CommRing K₂] (f : K₁ →+* K₂)
    (e : σ → τ) (he : Function.Injective e) {g : ℕ} {v : σ → K₁} {w : τ → K₂}
    (hw : ∀ i, w (e i) = f (v i)) {x : K₁}
    (h : AlgOfSize g v x) : AlgOfSize g w (f x) := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_45232⟩ := h
  refine ⟨rename (Option.map e) H, ?_, artin_galois_prop_of_mvpoly_poly_lem_126 h_step_hyp_60686 _, ?_⟩
  · exact (rename_injective _ (Option.map_injective he)).ne_iff.2 h_ne_zero_hyp_280
  · rw [aeval_rename]
    have : (fun o : Option τ => o.elim (f x) w) ∘ Option.map e = f ∘ fun o : Option σ => o.elim x v := by
      funext o; cases o <;> simp [hw]
    rw [this, artin_galois_eq_of_mvpoly_poly_lem_202, h_step_hyp_45232, map_zero]

private theorem mvpoly_poly_ne_lem_8 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) : AlgOfSize 2 y (y i) := by
  refine ⟨X none - X (some i), sub_ne_zero.2 ((X_injective (R := ℤ)).ne (by simp)), ?_, by simp⟩
  have h1 := (combinatorics_graph_eq_lem_6106 (Option τ) (Option τ) 1 1 (X none) (X none)).2.2.1 none
  have h2 := (combinatorics_graph_eq_lem_6106 (Option τ) (Option τ) 1 1 (X none) (X none)).2.2.1 (some i)
  have h3 := (combinatorics_graph_eq_lem_6106 (Option τ) (Option τ) 1 1 (X (some i)) (X none)).2.2.2.2.1 h2
  simpa [sub_eq_add_neg] using (combinatorics_graph_eq_lem_6106 (Option τ) (Option τ) 1 1 (X none) (-X (some i))).2.2.2.2.2.1 h1 h3

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1048 {σ A : Type} [CommRing A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim a v) P = (optionEquivLeft ℤ σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem tot_deg_le_of_mvpoly_poly_lem_126 {R S σ τ : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* MvPolynomial τ S) (hf : ∀ r, (f r).totalDegree = 0) (v : σ → MvPolynomial τ S)
    (core_arithmetic_eq_lem_15176 : ∀ i, (v i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (eval₂Hom f v p).totalDegree ≤ p.totalDegree := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  calc _ ≤ (f (p.coeff a)).totalDegree + (∏ i ∈ a.support, v i ^ a i).totalDegree := totalDegree_mul _ _
    _ ≤ 0 + ∑ i ∈ a.support, a i := by
        rw [hf]
        refine Nat.add_le_add_left ((totalDegree_finset_prod _ _).trans (Finset.sum_le_sum fun i _ => ?_)) _
        exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (a i) (core_arithmetic_eq_lem_15176 i))
    _ ≤ p.totalDegree := by simpa [Finsupp.sum] using le_totalDegree ha

private theorem artin_galois_ne_zero_of_mvpoly_poly_lem_18 {E K n : Type} [Field E] [Field K] [Algebra E K] (ζ : n → K) (T : Finset n)
    (P : MvPolynomial n E) (L : MvPolynomial T E) (W : Polynomial (MvPolynomial T E))
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : W.eval₂ (aeval fun t : T => ζ t).toRingHom (aeval (fun t : T => ζ t) L * aeval ζ P) = 0)
    (hx : aeval (fun t : T => ζ t) L * aeval ζ P ≠ 0) (L' : Type) [Field L'] [Algebra E L'] (y : n → L')
    (hy : PolynomialRingsNs808 E ζ y) (hH : aeval (fun t : T => y t) W.trailingCoeff ≠ 0) : aeval y P ≠ 0 := by
  intro hP
  obtain ⟨m, hm⟩ : ∃ m, m = W.natTrailingDegree := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : Polynomial.X ^ m ∣ W :=
    Polynomial.X_pow_dvd_iff.2 fun _ hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hm ▸ hd)
  have polynomial_rings_eq_lem_1442 : q.coeff 0 = W.trailingCoeff := by
    rw [Polynomial.trailingCoeff, ← hm, hq]
    simp [Polynomial.coeff_X_pow_mul']
  have h_ideal_hyp_46 : q.eval₂ (aeval fun t : T => ζ t).toRingHom (aeval (fun t : T => ζ t) L * aeval ζ P) = 0 := by
    rw [hq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at witt_subspace_prop_of_mvpoly_poly_lem_138
    exact (mul_eq_zero.1 witt_subspace_prop_of_mvpoly_poly_lem_138).resolve_left (pow_ne_zero _ hx)
  have key : ∀ {A : Type} [CommRing A] [Algebra E A] (v : n → A),
      aeval v ((q.map (rename (Subtype.val : T → n)).toRingHom).eval (rename Subtype.val L * P)) =
        q.eval₂ (aeval fun t : T => v t).toRingHom (aeval v (rename Subtype.val L * P)) := by
    intro A _ _ v
    rw [Polynomial.eval, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    congr 1
    exact MvPolynomial.ringHom_ext (fun r => by simp) fun i => by simp
  have h1 := key ζ
  rw [map_mul, aeval_rename] at h1
  have h2 := hy _ (h1.trans h_ideal_hyp_46)
  rw [key, map_mul, hP, mul_zero, Polynomial.eval₂_at_zero, polynomial_rings_eq_lem_1442] at h2
  exact hH h2

private theorem polynomial_rings_eq_zero_lem_248 {n : Type} (s : n →₀ ℕ) (l : n) : s l ≤ s.sum fun _ e => e := by
  by_cases h : l ∈ s.support
  · exact Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _) h
  · simp [Finsupp.notMem_support_iff.1 h]

private theorem card_supp_le_of_mvpoly_poly_lem_30 {E n : Type} [CommSemiring E] [Fintype n] (P : MvPolynomial n E) {g d : ℕ}
    (hn : Fintype.card n ≤ g) (hd : P.totalDegree ≤ d) : Fintype.card P.support ≤ (d + 1) ^ g := by
  classical
  have hle : ∀ (s : P.support) (l : n), (s : n →₀ ℕ) l < d + 1 := fun s l =>
    Nat.lt_succ_of_le (((polynomial_rings_eq_zero_lem_248 _ l).trans (le_totalDegree s.2)).trans hd)
  have hinj : Function.Injective fun s : P.support => fun l : n =>
      (⟨(s : n →₀ ℕ) l, hle s l⟩ : Fin (d + 1)) :=
    fun s s' h => Subtype.ext (Finsupp.ext fun l => by simpa using congrArg Fin.val (congrFun h l))
  calc Fintype.card P.support ≤ Fintype.card (n → Fin (d + 1)) := Fintype.card_le_of_injective _ hinj
    _ = (d + 1) ^ Fintype.card n := by simp
    _ ≤ (d + 1) ^ g := Nat.pow_le_pow_right (by omega) hn

private theorem mvpoly_poly_supp_exists_lem_6 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) {E K n : Type} [Field E]
    [CharZero E] [Field K] [Algebra E K] [Fintype n] (ζ : n → K) (T : Finset n) {g d : ℕ}
    (hn : Fintype.card n ≤ g) (hind : AlgebraicIndependent E fun t : T => ζ t)
    (hsize : ∀ l, AlgOfSize g (fun t : T => ζ t) (ζ l)) (P : MvPolynomial n E) (hd : P.totalDegree ≤ d)
    [CharZero K] :
    ∃ (W : Polynomial (MvPolynomial (P.support ⊕ T) ℚ)) (L : MvPolynomial T ℤ), W.Monic ∧
      (∀ k, (W.coeff k).totalDegree ≤ G^[5] (g + d + 1)) ∧ aeval (fun t : T => ζ t) L ≠ 0 ∧
      W.eval₂ (eval₂Hom ((C : K →+* MvPolynomial P.support K).comp (algebraMap ℚ K))
          (Sum.elim X fun t : T => C (ζ t)))
        (C (aeval (fun t : T => ζ t) L) *
          ∑ s : P.support, X s * C (aeval ζ (monomial (s : n →₀ ℕ) (1 : E)))) = 0 := by
  classical
  set b := g + d + 1
  have hgb : g ≤ b := by omega
  have h_eq_hyp_6332 : AlgebraicIndependent ℚ fun t : T => ζ t := hind.restrictScalars (algebraMap ℚ E).injective
  have h_step_hyp_38352 : AlgebraicIndependent ℤ fun t : T => ζ t := hind.restrictScalars (algebraMap ℤ E).injective_int
  have hrel : ∀ l, ∃ R : MvPolynomial (Option T) ℤ, R ≠ 0 ∧ Bounded2 g R ∧
      aeval (fun o : Option T => o.elim (ζ l) fun t : T => ζ t) R = 0 := hsize
  choose R h_step_hyp_14068 hRb h_step_hyp_37832 using hrel
  set c : n → MvPolynomial T ℤ := fun l => (optionEquivLeft ℤ T (R l)).leadingCoeff with hc
  have hc0 : ∀ l, aeval (fun t : T => ζ t) (c l) ≠ 0 := by
    intro l h
    have coeff_ne_zero_of_val_lem : c l ≠ 0 := by
      simp only [hc, ne_eq, Polynomial.leadingCoeff_eq_zero]
      exact fun h => h_step_hyp_14068 l ((optionEquivLeft ℤ T).injective (h.trans (map_zero _).symm))
    exact coeff_ne_zero_of_val_lem ((injective_iff_map_eq_zero _).1 h_step_hyp_38352 _ h)
  have hcb : ∀ l, Bounded2 g (c l) := fun l =>
    ((combinatorics_graph_eq_lem_6106 T T g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (R l) (hRb l)).2 _
  set abelianHeightsDef_72 : MvPolynomial T ℤ := (∏ l, c l) ^ d with h_step_hyp_58444
  have h_step_hyp_2382 : aeval (fun t : T => ζ t) abelianHeightsDef_72 ≠ 0 := by
    simp only [h_step_hyp_58444, map_pow, map_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hc0 l)
  let A := MvPolynomial P.support K
  obtain ⟨K', _, ι, hι⟩ : ∃ (K' : Type) (_ : Field K'), ∃ ι : A →+* K', Function.Injective ι :=
    ⟨FractionRing A, inferInstance, algebraMap A (FractionRing A), IsFractionRing.injective _ _⟩
  haveI : CharZero K' := (RingHom.charZero_iff hι).1 inferInstance
  let y : P.support ⊕ T → K' := Sum.elim (fun s => ι (X s)) fun t => ι (C (ζ t))
  have hy : AlgebraicIndependent ℚ y := by
    have h1 := AlgebraicIndependent.sumElim_comp h_eq_hyp_6332 (MvPolynomial.algebraicIndependent_X P.support K)
    have key : ∀ p : MvPolynomial (P.support ⊕ T) ℚ,
        aeval y p = ι (aeval (Sum.elim X (algebraMap K A ∘ fun t : T => ζ t)) p) := by
      intro p
      rw [aeval_def, aeval_def, eval₂_comp_left]
      congr 1
      · exact RingHom.ext_rat _ _
      · funext i
        cases i <;> rfl
    show Function.Injective (aeval y)
    intro p q hpq
    exact h1 (hι (by rw [← key, ← key]; exact hpq))
  let MatrixLinearNs2122 : ArtinGaloisNs758 := { K := K', τ := P.support ⊕ T, y := y, indep := hy }
  let w : n ⊕ P.support → K' := Sum.elim (fun l => ι (C (ζ l))) fun s => ι (X s)
  have h_le_hyp_5046 : 2 ≤ G^[3] b := le_trans (by norm_num) ((hG.core_arithmetic_le_lem_2840 b).trans (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl))
  have hw : ∀ i, AlgOfSize (G^[3] b) MatrixLinearNs2122.y (w i) := by
    rintro (l | s)
    · exact artin_galois_prop_lem_3028 (hgb.trans (hG.core_arithmetic_le_lem_262 3 b))
        (artin_galois_eq_lem_8608 (ι.comp C) Sum.inr Sum.inr_injective (fun _ => rfl) (hsize l))
    · exact artin_galois_prop_lem_3028 h_le_hyp_5046 (mvpoly_poly_ne_lem_8 y (Sum.inl s))
  set xA : A := C (aeval (fun t : T => ζ t) abelianHeightsDef_72) *
    ∑ s : P.support, X s * C (aeval ζ (monomial (s : n →₀ ℕ) (1 : E)))
    with hxA
  let a : MvPolynomial (n ⊕ P.support) ℤ := rename (fun t : T => (Sum.inl t.1 : n ⊕ P.support)) abelianHeightsDef_72 *
    ∑ s : P.support, X (Sum.inr s) * rename Sum.inl (monomial (s : n →₀ ℕ) (1 : ℤ))
  have haw : aeval w a = ι xA := by
    have e1 : aeval w (rename (fun t : T => (Sum.inl t.1 : n ⊕ P.support)) abelianHeightsDef_72) =
        ι (C (aeval (fun t : T => ζ t) abelianHeightsDef_72)) := by
      rw [aeval_rename]
      exact artin_galois_eq_of_mvpoly_poly_lem_202 (ι.comp C) (fun t : T => ζ t) abelianHeightsDef_72
    have e2 : ∀ s : P.support, aeval w (X (Sum.inr s) * rename Sum.inl (monomial (s : n →₀ ℕ) (1 : ℤ))) =
        ι (X s * C (aeval ζ (monomial (s : n →₀ ℕ) (1 : E)))) := by
      intro s
      rw [map_mul, aeval_X, aeval_rename, map_mul]
      congr 1
      rw [show w ∘ Sum.inl = (ι.comp C) ∘ ζ from rfl, artin_galois_eq_of_mvpoly_poly_lem_202]
      simp [aeval_monomial]
    simp only [a, hxA, map_mul, map_sum, e1, e2]
  have hS := card_supp_le_of_mvpoly_poly_lem_30 P hn hd
  have hab : Bounded2 (G^[3] b) a := by
    have mvpoly_poly_tot_deg_le_lem_206 := ((combinatorics_graph_eq_lem_6106 T n g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ c fun l _ => hcb l).2
    have deriv_coeff_nat_deg_le_lem_6 := (combinatorics_graph_eq_lem_6106 T T (Finset.univ.card * g) 0 (∏ l, c l) 0).2.2.2.2.2.2.2.1 mvpoly_poly_tot_deg_le_lem_206 d
    have h_eq_hyp_9790 := artin_galois_prop_of_mvpoly_poly_lem_126 deriv_coeff_nat_deg_le_lem_6 fun t : T => (Sum.inl t.1 : n ⊕ P.support)
    have h_abs_hyp_36 : ∀ s : P.support, Bounded2 (1 + d)
        (X (Sum.inr s) * rename Sum.inl (monomial (s : n →₀ ℕ) (1 : ℤ)) :
          MvPolynomial (n ⊕ P.support) ℤ) := by
      intro s
      have hm : Bounded2 d (monomial (s : n →₀ ℕ) (1 : ℤ)) :=
        ⟨by rw [totalDegree_monomial _ one_ne_zero]; exact (le_totalDegree s.2).trans hd,
          by simp [support_monomial, Nat.one_le_two_pow]⟩
      exact (combinatorics_graph_eq_lem_6106 (n ⊕ P.support) n 1 d _ _).2.2.2.2.2.2.1
        ((combinatorics_graph_eq_lem_6106 (n ⊕ P.support) n 1 1 0 0).2.2.1 _) (artin_galois_prop_of_mvpoly_poly_lem_126 hm Sum.inl)
    have hsum := ((combinatorics_graph_eq_lem_6106 (n ⊕ P.support) P.support (1 + d) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _
      fun s _ => h_abs_hyp_36 s).1
    have hmul := (combinatorics_graph_eq_lem_6106 (n ⊕ P.support) n _ _ _ _).2.2.2.2.2.2.1 h_eq_hyp_9790 hsum
    refine polynomial_rings_prop_of_mvpoly_poly_lem_220 ?_ hmul
    simp only [Finset.card_univ]
    have h1 : Fintype.card n * g ≤ G^[1] b := hG.tensor_liouville_le_lem_8 (i := 0) (hn.trans hgb) hgb
    have h2 : d * (Fintype.card n * g) ≤ G^[2] b := hG.tensor_liouville_le_lem_8 (hG.up (i := 0) (by omega : d ≤ b) (by norm_num)) h1
    have h3 : Fintype.card P.support ≤ G^[1] b := hS.trans (hG.artin_galois_le_of_nat_deg_lem (i := 0) (by omega : d + 1 ≤ b) hgb)
    have h4 : 1 + d + Fintype.card P.support ≤ G^[2] b :=
      hG.log_le_lem_14 (hG.up (i := 0) (by omega : 1 + d ≤ b) (by norm_num)) h3
    exact hG.log_le_lem_14 h2 h4
  have hq : QuotOfSize (G^[3] b) w (ι xA) :=
    ⟨a, 1, hab, ⟨by simp, by simp [Nat.one_le_two_pow]⟩, by simp, by simp [haw]⟩
  have hx := (hL.2.1 MatrixLinearNs2122 (G^[3] b) (n ⊕ P.support)).1 w (ι xA) hw hq
  rw [← Function.iterate_succ_apply' G 3 b] at hx
  let c₀ : Empty → K' := fun i => i.elim
  have hcard : Fintype.card (P.support ⊕ T) ≤ G^[4] b := by
    rw [Fintype.card_sum]
    have hT : Fintype.card T ≤ G^[1] b :=
      ((Fintype.card_subtype_le _).trans (hn.trans hgb)).trans (hG.core_arithmetic_le_lem_262 1 b)
    exact hG.up (hG.log_le_lem_14 (hS.trans (hG.artin_galois_le_of_nat_deg_lem (i := 0) (by omega : d + 1 ≤ b) hgb)) hT) (by norm_num)
  have sumDef_588 : MatrixLinearNs2122.ConvexMeasureNs1988 (G^[4] b) y :=
    ⟨hcard, hcard, fun i => artin_galois_prop_lem_3028 (h_le_hyp_5046.trans (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)) (mvpoly_poly_ne_lem_8 y i)⟩
  have h_step_hyp_16982 : MatrixLinearNs2122.ConvexMeasureNs1988 (G^[4] b) c₀ := ⟨hcard, by simp, fun i => i.elim⟩
  have hint : IsIntegral (Algebra.adjoin (gen c₀) (Set.range y)) (ι xA) := by
    set PolynomialRingsNs1156 := Algebra.adjoin (gen c₀) (Set.range y)
    let θ : MvPolynomial T ℤ →+* PolynomialRingsNs1156 :=
      eval₂Hom (Int.castRingHom PolynomialRingsNs1156) fun t => ⟨y (Sum.inr t), Algebra.subset_adjoin ⟨_, rfl⟩⟩
    have hθ : ∀ p, ((θ p : PolynomialRingsNs1156) : K') = ι (C (aeval (fun t : T => ζ t) p)) := by
      intro p
      have e : (PolynomialRingsNs1156.val.toRingHom.comp θ) = (ι.comp C).comp (aeval fun t : T => ζ t).toRingHom :=
        MvPolynomial.ringHom_ext (fun r => by simp [θ]) fun t => by simp [θ, y]
      exact RingHom.congr_fun e p
    have hζ : ∀ l, IsIntegral PolynomialRingsNs1156 ((θ (c l) : K') * ι (C (ζ l))) := by
      intro l
      have coeff_ne_zero_of_val_lem : θ (c l) ≠ 0 := fun h => hc0 l (C_injective P.support K (hι
        (show ι (C (aeval (fun t : T => ζ t) (c l))) = ι (C 0) by rw [← hθ, h]; simp)))
      have matrix_linear_eq_of_mvpoly_poly_lem_12 : ((optionEquivLeft ℤ T (R l)).map θ).eval₂ (algebraMap PolynomialRingsNs1156 K') (ι (C (ζ l))) = 0 := by
        rw [Polynomial.eval₂_map]
        have e : (algebraMap PolynomialRingsNs1156 K').comp θ = (ι.comp C).comp (aeval fun t : T => ζ t).toRingHom :=
          RingHom.ext hθ
        rw [e, show ι (C (ζ l)) = (ι.comp C) (ζ l) from rfl, ← Polynomial.hom_eval₂, ← polynomial_rings_eq_of_mvpoly_poly_lem_1048,
          h_step_hyp_37832 l, map_zero]
      have h := (algebraMap PolynomialRingsNs1156 K').isIntegralElem_leadingCoeff_mul _ _ matrix_linear_eq_of_mvpoly_poly_lem_12
      rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero θ (p := optionEquivLeft ℤ T (R l)) coeff_ne_zero_of_val_lem] at h
      exact h
    have hℓ : ∀ l, IsIntegral PolynomialRingsNs1156 ((∏ l', (θ (c l') : K')) * ι (C (ζ l))) := by
      intro l
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), mul_comm (θ (c l) : K'), mul_assoc]
      exact (IsIntegral.prod _ fun l' _ => isIntegral_algebraMap (R := PolynomialRingsNs1156) (x := θ (c l'))).mul (hζ l)
    have h_mem_hyp_3418 : ι xA = ∑ s : P.support, ι (X s) *
        ((∏ l, (θ (c l) : K')) ^ (d - (s : n →₀ ℕ).sum fun _ e => e) *
        ∏ l ∈ (s : n →₀ ℕ).support, ((∏ l', (θ (c l') : K')) * ι (C (ζ l))) ^ (s : n →₀ ℕ) l) := by
      have h_step_hyp_54234 : ι (C (aeval (fun t : T => ζ t) abelianHeightsDef_72)) = (∏ l, (θ (c l) : K')) ^ d := by
        simp only [h_step_hyp_58444, map_pow, map_prod, hθ]
      rw [hxA, map_mul, h_step_hyp_54234, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, mul_left_comm]
      congr 1
      have hs : ((s : n →₀ ℕ).sum fun _ e => e) ≤ d := (le_totalDegree s.2).trans hd
      rw [Finset.prod_congr rfl fun l _ => mul_pow _ _ _, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        ← mul_assoc, ← pow_add]
      have hs' : d - ((s : n →₀ ℕ).sum fun _ e => e) +
          ∑ l ∈ (s : n →₀ ℕ).support, (s : n →₀ ℕ) l = d := by
        rw [show (∑ l ∈ (s : n →₀ ℕ).support, (s : n →₀ ℕ) l) = (s : n →₀ ℕ).sum fun _ e => e
          from rfl]
        omega
      rw [hs']
      congr 1
      simp [aeval_monomial, Finsupp.prod, map_prod]
    rw [h_mem_hyp_3418]
    refine IsIntegral.sum _ fun s _ => ?_
    refine (isIntegral_algebraMap (R := PolynomialRingsNs1156)
      (x := (⟨ι (X s), Algebra.subset_adjoin ⟨Sum.inl s, rfl⟩⟩ : PolynomialRingsNs1156))).mul ?_
    exact ((IsIntegral.prod _ fun l _ => isIntegral_algebraMap (R := PolynomialRingsNs1156) (x := θ (c l))).pow _).mul
      (IsIntegral.prod _ fun l _ => (hℓ l).pow _)
  obtain ⟨W₀, h_step_hyp_13984, -, h_step_hyp_35924, h_step_hyp_55216⟩ :=
    hL.2.2.2.2.2.2.2.2.2.2.1 MatrixLinearNs2122 (G^[4] b) Empty (P.support ⊕ T) c₀ y (ι xA) h_step_hyp_16982 sumDef_588 hx hint
  have hbot : gen c₀ ≤ ⊥ := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, _⟩; exact i.elim)
  let ρ : gen c₀ →+* ℚ :=
    (IntermediateField.botEquiv ℚ K').toRingHom.comp (IntermediateField.inclusion hbot).toRingHom
  have hρ : ∀ r : gen c₀, (r : K') = algebraMap ℚ K' (ρ r) := by
    intro r
    have e := (IntermediateField.botEquiv ℚ K').symm_apply_apply (IntermediateField.inclusion hbot r)
    rw [IntermediateField.botEquiv_symm] at e
    have e' := congrArg (fun z : (⊥ : IntermediateField ℚ K') => (z : K')) e
    simpa [ρ] using e'.symm
  refine ⟨W₀.map (MvPolynomial.map ρ), abelianHeightsDef_72, h_step_hyp_13984.map _, fun k => ?_, h_step_hyp_2382, ?_⟩
  · have mvpoly_poly_coeff_eq_lem_106 : (MvPolynomial.map ρ : MvPolynomial (P.support ⊕ T) (gen c₀) →+* _) =
        eval₂Hom (C.comp ρ) X := MvPolynomial.ringHom_ext (fun r => by simp) fun i => by simp
    rw [Polynomial.coeff_map, mvpoly_poly_coeff_eq_lem_106]
    have h5 : G (G^[4] b) = G^[5] b := (Function.iterate_succ_apply' G 4 b).symm
    exact (tot_deg_le_of_mvpoly_poly_lem_126 (C.comp ρ) (fun r => by simp) X (fun i => by simp) _).trans
      (h5 ▸ (h_step_hyp_35924 k).1)
  · apply hι
    rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    convert h_step_hyp_55216 using 2
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · simp only [RingHom.comp_apply, MvPolynomial.map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_C]
      rw [IntermediateField.algebraMap_apply, hρ r]
      exact RingHom.congr_fun (RingHom.ext_rat ((ι.comp C).comp (algebraMap ℚ K)) (algebraMap ℚ K')) (ρ r)
    · cases i <;> simp [y, MatrixLinearNs2122]

theorem mvpoly_poly_tot_deg_ne_zero_lem_22 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) {E K n : Type} [Field E] [CharZero E]
    [Field K] [Algebra E K] [Fintype n] (ζ : n → K) (T : Finset n) {g d : ℕ} (hn : Fintype.card n ≤ g)
    (hind : AlgebraicIndependent E fun t : T => ζ t) (hsize : ∀ l, AlgOfSize g (fun t : T => ζ t) (ζ l))
    (P : MvPolynomial n E) (hd : P.totalDegree ≤ d) (hP : aeval ζ P ≠ 0) :
    ∃ H : MvPolynomial T E, H ≠ 0 ∧ H.totalDegree ≤ G^[20] (g + d + 1) ∧
      ∀ (L : Type) [Field L] [Algebra E L] (y : n → L), PolynomialRingsNs808 E ζ y →
        aeval (fun t : T => y t) H ≠ 0 → aeval y P ≠ 0 := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  obtain ⟨W, L, hW, h_tot_deg_le_hyp, h_le_hyp_4022, hWx⟩ := mvpoly_poly_supp_exists_lem_6 hG hL ζ T hn hind hsize P hd
  let φ : MvPolynomial (P.support ⊕ T) ℚ →+* MvPolynomial T E :=
    eval₂Hom ((C : E →+* MvPolynomial T E).comp (algebraMap ℚ E)) (Sum.elim (fun s => C (P.coeff s)) X)
  let L₁ : MvPolynomial T E := MvPolynomial.map (algebraMap ℤ E) L
  have hL₁ : aeval (fun t : T => ζ t) L₁ = aeval (fun t : T => ζ t) L := aeval_map_algebraMap E _ L
  refine ⟨(W.map φ).trailingCoeff, mt Polynomial.trailingCoeff_eq_zero.1 (hW.map φ).ne_zero, ?_, ?_⟩
  · rw [Polynomial.trailingCoeff, Polynomial.coeff_map]
    refine (tot_deg_le_of_mvpoly_poly_lem_126 _ (fun r => by simp) _ (by rintro (_ | _) <;> simp) _).trans ?_
    exact (h_tot_deg_le_hyp _).trans (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
  · intro L' _ _ y hy hH
    refine artin_galois_ne_zero_of_mvpoly_poly_lem_18 ζ T P L₁ (W.map φ) ?_ (by rw [hL₁]; exact mul_ne_zero h_le_hyp_4022 hP) L' y hy hH
    let ev : MvPolynomial P.support K →+* K := (aeval fun s : P.support => algebraMap E K (P.coeff s)).toRingHom
    have matrix_linear_eq_of_mvpoly_poly_lem_12 := congrArg ev hWx
    rw [map_zero, Polynomial.hom_eval₂] at matrix_linear_eq_of_mvpoly_poly_lem_12
    have hcomp : ev.comp (eval₂Hom ((C : K →+* MvPolynomial P.support K).comp (algebraMap ℚ K))
        (Sum.elim X fun t : T => C (ζ t))) = (aeval fun t : T => ζ t).toRingHom.comp φ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [ev, φ]
      · cases i <;> simp [ev, φ]
    have zmodDef_48 : ev (C (aeval (fun t : T => ζ t) L) *
        ∑ s : P.support, X s * C (aeval ζ (monomial (s : n →₀ ℕ) (1 : E)))) =
          aeval (fun t : T => ζ t) L₁ * aeval ζ P := by
      simp only [ev, hL₁, map_mul, map_sum, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_X]
      congr 1
      conv_rhs => rw [P.as_sum, map_sum, ← Finset.sum_coe_sort P.support]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [aeval_monomial, mul_comm]
    rw [Polynomial.eval₂_map, ← hcomp, ← zmodDef_48]
    exact matrix_linear_eq_of_mvpoly_poly_lem_12

end Corollaries.LogCotangent.ArtinGaloisNs594
