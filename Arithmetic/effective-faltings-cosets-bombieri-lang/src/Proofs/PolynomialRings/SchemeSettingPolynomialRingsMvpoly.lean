module

public import Proofs.ArtinGalois.SchemeSettingMvpolyPoly54

@[expose] public section

noncomputable section

namespace Arithmetic2.V.SchemeSetting

open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_240 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem core_arithmetic_prop_lem_1010 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, h0⟩ := h
  exact ⟨H, hH, polynomial_rings_prop_of_mvpoly_poly_lem_240 hb hg, h0⟩

private theorem polynomial_rings_prop_lem_1108 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K}
    (h : QuotOfSize g w x) (hg : g ≤ g') : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, h0, h1⟩ := h
  exact ⟨a, b, polynomial_rings_prop_of_mvpoly_poly_lem_240 ha hg, polynomial_rings_prop_of_mvpoly_poly_lem_240 hb hg, h0, h1⟩

private theorem mvpoly_poly_ne_lem_8 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) :
    AlgOfSize 1 y (y i) := by
  classical
  refine ⟨X (some i) - X none, sub_ne_zero.mpr fun h => Option.some_ne_none i (X_injective h),
    ⟨?_, ?_⟩, ?_⟩
  · exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  · have hsub : (X (some i) - X none : MvPolynomial (Option τ) ℤ).support ⊆
        {Finsupp.single (some i) 1, Finsupp.single none 1} := by
      refine (support_sub _ _ _).trans ?_
      rw [support_X, support_X]
      intro m hm
      simp only [Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp
    have hcoeff : ∀ m, ((X (some i) - X none : MvPolynomial (Option τ) ℤ).coeff m).natAbs ≤ 1 := by
      intro m
      rw [coeff_sub, coeff_X, coeff_X]
      split_ifs <;> simp
    calc ∑ m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, _
        ≤ ∑ _m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, 1 :=
          Finset.sum_le_sum fun m _ => hcoeff m
      _ ≤ 2 ^ 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · simp

private theorem artin_galois_prop_lem_1890 {τ K : Type} [Field K] [CharZero K] {e : ℕ} {y : τ → K}
    {x : K} (hy : AlgebraicIndependent ℚ y) (h : AlgOfSize e y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  by_contra hx
  have hind : AlgebraicIndependent ℚ fun o : Option τ => o.elim x y :=
    (hy.option_iff_transcendental x).mpr hx
  have IsConvexMeasureExistsPred82 : AlgebraicIndependent ℤ fun o : Option τ => o.elim x y :=
    hind.restrictScalars (K := ℚ) (algebraMap ℤ ℚ).injective_int
  obtain ⟨H, hH, -, h0⟩ := h
  exact hH (IsConvexMeasureExistsPred82 (h0.trans (map_zero _).symm))

private theorem eval₂_mem {σ K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K)
    (v : σ → K) (core_arithmetic_eq_lem_15176 : ∀ i, v i ∈ L) (q : MvPolynomial σ ℤ) :
    eval₂Hom (Int.castRingHom K) v q ∈ L := by
  induction q using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, eval₂Hom_X']; exact mul_mem hp (core_arithmetic_eq_lem_15176 i)

private theorem polynomial_rings_eq_lem_862 {R : Type} [CommRing R] (x : ℕ → R) (m : Bool × List ℕ) (p : SearchProcedure) :
    SearchProcedure.val x (m :: p) = (if m.1 then -1 else 1) * (m.2.map x).prod + SearchProcedure.val x p := by
  simp [SearchProcedure.val]

private theorem matrix_linear_eq_lem_12576 {R : Type} [CommRing R] (x : ℕ → R) (p q : SearchProcedure) :
    SearchProcedure.val x (p ++ q) = SearchProcedure.val x p + SearchProcedure.val x q := by
  simp [SearchProcedure.val]

private theorem matrix_linear_eq_lem_8476 {R α : Type} [CommRing R] (x : ℕ → R) (l : List α) (f : α → SearchProcedure) :
    SearchProcedure.val x (l.flatMap f) = (l.map fun a => SearchProcedure.val x (f a)).sum := by
  induction l with
  | nil => simp [SearchProcedure.val]
  | cons a l ih => rw [List.flatMap_cons, matrix_linear_eq_lem_12576, ih, List.map_cons, List.sum_cons]

private theorem polynomial_rings_lt_lem_128 {R : Type} [CommRing R] (x : ℕ → R) (N k : ℕ) (p : SearchProcedure)
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, i < N) :
    SearchProcedure.val x (p.map fun m => (m.1, m.2.filter (· < N) ++ List.replicate k N)) =
      SearchProcedure.val x p * x N ^ k := by
  induction p with
  | nil => simp [SearchProcedure.val]
  | cons m p ih =>
    rw [List.map_cons, polynomial_rings_eq_lem_862, polynomial_rings_eq_lem_862, ih fun m' hm' => hp m' (List.mem_cons_of_mem _ hm'),
      add_mul]
    have hf : m.2.filter (· < N) = m.2 :=
      List.filter_eq_self.2 fun i hi => by simpa using hp m (List.mem_cons_self ..) i hi
    simp only [hf, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
    ring

private theorem polynomial_rings_eq_lem_2364 {R : Type} [CommRing R] (x : ℕ → R) (N : ℕ) (w : List SearchProcedure)
    (hw : ∀ p ∈ w, ∀ m ∈ p, ∀ i ∈ m.2, i < N) :
    SearchProcedure.val x (SearchProcedure.coeff_le_lem_2 N w) =
      x N ^ w.length + (w.zipIdx.map fun c => SearchProcedure.val x c.1 * x N ^ c.2).sum := by
  rw [SearchProcedure.coeff_le_lem_2, polynomial_rings_eq_lem_862, matrix_linear_eq_lem_8476]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, List.map_replicate, List.prod_replicate]
  congr 2
  refine List.map_congr_left fun c hc => ?_
  exact polynomial_rings_lt_lem_128 x N c.2 c.1 (hw c.1 (List.fst_mem_of_mem_zipIdx hc))

private theorem sum_mem_lem_964 {M : Type} [AddCommMonoid M] (r : ℕ → SearchProcedure) (F : SearchProcedure → ℕ → M)
    (d : ℕ) : ((((List.range d).map r).zipIdx).map fun c => F c.1 c.2).sum =
      ∑ k ∈ Finset.range d, F (r k) k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.zipIdx_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    simp

private theorem supp_coeff_mem_of_mvpoly_poly_lem_4 {σ τ : Type} (f : σ → τ) (hf : Function.Injective f)
    (p : MvPolynomial σ ℤ) :
    ∑ m ∈ (rename f p).support, ((rename f p).coeff m).natAbs =
      ∑ m ∈ p.support, (p.coeff m).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

private theorem combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  have mvpoly_poly_ideal_exists_lem_42 : ∀ m c, c ≤ G^[m] c := by
    intro m
    induction m with
    | zero => intro c; rfl
    | succ m ih =>
      intro c
      rw [Function.iterate_succ_apply']
      exact (ih c).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 _) |>.trans' (by omega))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (mvpoly_poly_ideal_exists_lem_42 k b)

theorem polynomial_rings_eq_lem_1504 : IsArtinGaloisLePred186 := by
  intro dual witt_subspace_eq_of_mvpoly_poly_lem_350 h G G' hL hsize hS hmonic h_step_hyp_16682 h_step_hyp_30646 g K ι _ _ _ a n Y w hcard hY hw htop
  classical
  obtain ⟨hG, hGG'⟩ := hL
  let c : Empty → K := fun k => k.elim
  let e : Fin (a + n) ≃ Fin a ⊕ Fin n := finSumFinEquiv.symm
  let T : Fin (a + n) → K := Y ∘ e
  have hT : AlgebraicIndependent ℚ T := hY.comp e e.injective
  have hTY : Set.range T = Set.range Y := e.surjective.range_comp Y
  let w' : (Fin a ⊕ Fin n) ⊕ ι → K := Sum.elim Y w
  have hmem : ∀ z : K, z ∈ gen w' := fun z => by
    change z ∈ gen (Sum.elim Y w)
    rw [htop]
    exact IntermediateField.mem_top
  have h_step_hyp_47936 : ∀ l, AlgOfSize g Y (w' l) := by
    rintro (j | l)
    · exact core_arithmetic_prop_lem_1010 (mvpoly_poly_ne_lem_8 Y j) (by rcases j with j | j <;> (have := j.pos; omega))
    · exact hw l
  have halg : ∀ z : K, IsAlgebraic (Algebra.adjoin ℚ (Set.range T)) z := by
    intro z
    have hz := hmem z
    rw [hTY]
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact artin_galois_prop_lem_1890 hY (h_step_hyp_47936 l)
    | algebraMap q =>
      exact isAlgebraic_algebraMap (R := Algebra.adjoin ℚ (Set.range Y))
        (⟨algebraMap ℚ K q, Subalgebra.algebraMap_mem _ q⟩ : Algebra.adjoin ℚ (Set.range Y))
    | add x y _ _ hx hy => exact hx.add hy
    | inv x _ hx => exact IsAlgebraic.inv_iff.mpr hx
    | mul x y _ _ hx hy => exact hx.mul hy
  have h_step_hyp_19384 : IsTranscendenceBasis ℚ T := by
    rw [hT.isTranscendenceBasis_iff_isAlgebraic]
    exact ⟨halg⟩
  have hbot : gen c = ⊥ := by
    change IntermediateField.adjoin ℚ (Set.range c) = ⊥
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  have : Algebra.IsIntegral ℚ (gen c) := by rw [hbot]; infer_instance
  have hbasis : IsTranscendenceBasis (gen c) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (gen c)).1 h_step_hyp_19384
  obtain ⟨D, h_step_hyp_23160, h_sum_hyp_218⟩ := dual K (gen c) (a + n) T hbasis
  have hfg : (⊤ : IntermediateField (gen c) K).FG := by
    refine ⟨(Set.finite_range w').toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    intro z _
    have h1 : IntermediateField.adjoin ℚ (Set.range w') ≤
        (IntermediateField.adjoin (gen c) (Set.range w')).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin (gen c) (Set.range w'))
    exact h1 (hmem z)
  let absDef_552 : Arithmetic2.V.PolynomialRingsNs44 :=
    { K := K
      κ := gen c
      val_fld_5326 := ⟨(Set.finite_range c).toFinset, by rw [Set.Finite.coe_toFinset]⟩
      fg := hfg
      s := a + n
      T := T
      basis := hbasis
      D := D
      vertical := h_step_hyp_23160
      dual := h_sum_hyp_218 }
  have h_eq_hyp_6796 : Field.Sized2 (3 * g + 1) absDef_552 Y c w' := by
    refine ⟨hY, rfl, ?_, ?_, fun k => k.elim, fun l => core_arithmetic_prop_lem_1010 (h_step_hyp_47936 l) (by omega),
      fun i => core_arithmetic_prop_lem_1010 (mvpoly_poly_ne_lem_8 Y (e i)) (by omega)⟩
    · change IntermediateField.adjoin ℚ (Set.range (Sum.elim c w')) = ⊤
      rw [Set.Sum.elim_range, Set.range_eq_empty, Set.empty_union]
      exact htop
    · change Fintype.card (Fin a ⊕ Fin n) + Fintype.card Empty +
        Fintype.card ((Fin a ⊕ Fin n) ⊕ ι) + (a + n) ≤ 3 * g + 1
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty]
      omega
  obtain ⟨ϑ, W, val_fld_2606, h_step_hyp_44912, h_step_hyp_59764, witt_subspace_prop_of_mvpoly_poly_lem_138, -, -, hrep⟩ := hmonic (3 * g + 1) absDef_552 _ _ _ Y c w' h_eq_hyp_6796
  let x : ℕ → K := fun k => if hk : k < a + n then T ⟨k, hk⟩ else if k = a + n then ϑ else 0
  have h_step_hyp_16180 : ∀ i : Fin (a + n), x i = T i := fun i => by simp [x, i.isLt]
  have h_step_hyp_16150 : x (a + n) = ϑ := by simp [x]
  let φ : Empty ⊕ Fin (a + n) → ℕ := Sum.elim (fun k => k.elim) fun i => (i : ℕ)
  have hφ : Function.Injective φ := by
    rintro (k | i) (k' | i') hii
    · exact k.elim
    · exact k.elim
    · exact k'.elim
    · exact congrArg Sum.inr (Fin.ext hii)
  have hxφ : x ∘ φ = Sum.elim c T := by
    funext k
    rcases k with k | i
    · exact k.elim
    · exact h_step_hyp_16180 i
  have h_coeff_eq_hyp_38 := fun k => (witt_subspace_eq_of_mvpoly_poly_lem_350 [] []).2.2.2.2.2.2 (rename φ (W.coeff k))
  choose r hr using h_coeff_eq_hyp_38
  let cont_eq_lem_72 : List SearchProcedure := (List.range W.natDegree).map r
  have h_ne_zero_hyp_400 : ∀ p ∈ cont_eq_lem_72, ∀ m ∈ p, ∀ i ∈ m.2, i < a + n := by
    intro p hp m hm i hi
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
    have hsupp := (hr k).2.2 m hm
    have core_arithmetic_eq_lem_15176 : i ∈ (rename φ (W.coeff k)).vars := by
      rw [mem_vars_iff_mem_support]
      exact ⟨_, hsupp, by rw [Multiset.toFinsupp_support]; simpa using hi⟩
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (vars_rename φ _ core_arithmetic_eq_lem_15176)
    rcases v with v | v
    · exact v.elim
    · exact v.isLt
  have zmodDef_48 : ∀ k, SearchProcedure.val x (r k) = abelianHeightsDef_36 c T (W.coeff k) := by
    intro k
    rw [(witt_subspace_eq_of_mvpoly_poly_lem_350 (r k) []).2.2.2.2.2.1 K x, (hr k).1, aeval_rename, hxφ]
    rfl
  have hW : (SearchProcedure.coeff_le_lem_2 (a + n) cont_eq_lem_72).val x = 0 := by
    rw [polynomial_rings_eq_lem_2364 x (a + n) cont_eq_lem_72 h_ne_zero_hyp_400, sum_mem_lem_964 r (fun p k => SearchProcedure.val x p * x (a + n) ^ k)]
    simp only [cont_eq_lem_72, List.length_map, List.length_range, zmodDef_48, h_step_hyp_16150]
    have h1 : mvpolyPolyDef_1352 c T ϑ W = 0 := witt_subspace_prop_of_mvpoly_poly_lem_138
    rw [mvpolyPolyDef_1352, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, h_step_hyp_59764.coeff_natDegree,
      map_one, one_mul] at h1
    rw [← h1, add_comm]
  have hind : AlgebraicIndependent ℚ fun i : Fin (a + n) => x i := by
    have : (fun i : Fin (a + n) => x i) = T := funext h_step_hyp_16180
    rw [this]
    exact hT
  let L : IntermediateField ℚ K := gen fun i : Fin (a + n + 1) => x i
  have h_mem_hyp_3310 : ∀ i, T i ∈ L := fun i => by
    have h1 := IntermediateField.subset_adjoin ℚ (Set.range fun i : Fin (a + n + 1) => x i)
      ⟨Fin.castSucc i, rfl⟩
    simpa [h_step_hyp_16180] using h1
  have h_le_hyp_12176 : ϑ ∈ L := by
    have h1 := IntermediateField.subset_adjoin ℚ (Set.range fun i : Fin (a + n + 1) => x i)
      ⟨Fin.last _, rfl⟩
    simpa [h_step_hyp_16150] using h1
  have h_mem_hyp_1834 : ∀ k, Sum.elim c T k ∈ L := by
    rintro (k | i)
    · exact k.elim
    · exact h_mem_hyp_3310 i
  have h_poly_hyp_10 : ∀ p : Polynomial (MvPolynomial (Empty ⊕ Fin (a + n)) ℤ), mvpolyPolyDef_1352 c T ϑ p ∈ L := by
    intro p
    rw [mvpolyPolyDef_1352, Polynomial.eval₂_eq_sum_range]
    exact sum_mem fun k _ => mul_mem (eval₂_mem L _ h_mem_hyp_1834 _) (pow_mem h_le_hyp_12176 _)
  have hgen : (gen fun i : Fin (a + n + 1) => x i) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    refine IntermediateField.adjoin_le_iff.mpr ?_ (hmem z)
    rintro _ ⟨j | l, rfl⟩
    · change Y j ∈ L
      have := h_mem_hyp_3310 (e.symm j)
      simpa [T] using this
    · obtain ⟨q, p, -, -, polynomial_rings_eq_lem_1442, h_step_hyp_14030⟩ := hrep (3 * g + 1) le_rfl (w l)
        (core_arithmetic_prop_lem_1010 (hw l) (by omega))
      have hwl : w l = mvpolyPolyDef_1352 c T ϑ p / abelianHeightsDef_36 c T q :=
        eq_div_of_mul_eq polynomial_rings_eq_lem_1442 (by rw [mul_comm]; exact h_step_hyp_14030)
      change w l ∈ L
      rw [hwl]
      exact div_mem (h_poly_hyp_10 p) (eval₂_mem L _ h_mem_hyp_1834 q)
  have h_tot_deg_le_hyp : W.natDegree ≤ G (3 * g + 1) := h_step_hyp_44912.1
  have h_step_hyp_18904 : Encodable.encode (a, n, cont_eq_lem_72) ≤ G (g + G (3 * g + 1)) := by
    refine h_step_hyp_16682 _ a n cont_eq_lem_72 ?_ ?_
    · simp only [cont_eq_lem_72, List.length_map, List.length_range]
      omega
    · intro p hp
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
      refine ⟨?_, fun m hm => ⟨?_, fun i hi => ?_⟩⟩
      · rw [(hr k).2.1, supp_coeff_mem_of_mvpoly_poly_lem_4 φ hφ]
        exact (h_step_hyp_44912.2 k).2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      · have hsupp := (hr k).2.2 m hm
        have h1 := le_totalDegree hsupp
        have h2 := (totalDegree_rename_le φ (W.coeff k)).trans (h_step_hyp_44912.2 k).1
        have h3 : (Multiset.toFinsupp (m.2 : Multiset ℕ)).sum (fun _ e => e) = m.2.length := by
          exact (Multiset.toFinsupp_sum_eq _).trans (by simp)
        omega
      · have := h_ne_zero_hyp_400 _ hp m hm i hi
        omega
  set i₀ := Encodable.encode (a, n, cont_eq_lem_72) with hi₀
  have h_step_hyp_7870 : Nat.find (h i₀) ≤ G i₀ := by
    refine le_trans ?_ (hsize i₀)
    exact Finset.single_le_sum (f := fun i => Nat.find (h i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_self i₀))
  have hspec : polynomialRingsDef_86 i₀ (Nat.find (h i₀)) = true := Nat.find_spec (h i₀)
  generalize Nat.find (h i₀) = cn at hspec h_step_hyp_7870
  simp only [polynomialRingsDef_86, hi₀, Encodable.encodek, Option.all_some] at hspec
  obtain ⟨cl, polynomial_rings_eq_lem_148, h_eq_hyp_7828⟩ := (Option.any_eq_true _ _).1 hspec
  have h_step_hyp_48136 : Encodable.encode cl = cn := Encodable.mem_decode₂.1 (Option.mem_def.2 polynomial_rings_eq_lem_148)
  have key := h_step_hyp_30646 a n cont_eq_lem_72 cl h_eq_hyp_7828 K x hind hW hgen
  have hxa : (fun i : Fin a => x i) = Y ∘ Sum.inl := by
    funext i
    have h1 : ((i : ℕ)) < a + n := by omega
    have h2 : (⟨i, h1⟩ : Fin (a + n)) = Fin.castAdd n i := rfl
    simp only [x, h1, dite_true, T, Function.comp_apply, e, h2, finSumFinEquiv_symm_apply_castAdd]
  rw [hxa] at key
  obtain ⟨J, matrix_eq_zero_lem_168, A, hcomp, hA⟩ := key
  have mvpoly_poly_ideal_exists_lem_42 : ∀ m b, b ≤ G^[m] b := fun m b => by
    simpa using combinatorics_graph_le_lem_1586 hG (Nat.zero_le m) b
  have h_le_hyp_15274 : ∀ b, 3 * b + 1 ≤ G b := fun b => by
    have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 3 * b + 1 ≤ (b + 2) ^ 2 := by nlinarith
    exact (h2.trans h1).trans (hG.2 b)
  set g₂ := g + G (3 * g + 1) with hg₂
  have h_le_hyp_1336 : g₂ ≤ G^[3] g := by
    have h1 : G (3 * g + 1) ≤ G (G g) := hG.1 (h_le_hyp_15274 g)
    have h2 : g ≤ G (G g) := mvpoly_poly_ideal_exists_lem_42 2 g
    have h3 := h_le_hyp_15274 (G (G g))
    change g + G (3 * g + 1) ≤ G (G (G g))
    omega
  set B := G (G (G g₂)) with hB
  have h_supp_finite_hyp_4 : ∀ z, z ≤ G B → z ≤ G' g := by
    intro z hz
    have h1 : G B ≤ G^[4] (G^[3] g) := (hG.1.iterate 4) h_le_hyp_1336
    have h2 : G^[4] (G^[3] g) ≤ G^[99] g := by
      rw [← Function.iterate_add_apply]
      exact combinatorics_graph_le_lem_1586 hG (by norm_num) g
    exact hz.trans (h1.trans (h2.trans (hGG' g)))
  have h_eq_hyp_5226 : G (Encodable.encode cl) ≤ B := by
    rw [h_step_hyp_48136]
    exact hG.1 (h_step_hyp_7870.trans (hG.1 h_step_hyp_18904))
  have h_le_hyp_7698 : ∀ z, z ≤ B → z ≤ G' g := fun z hz => h_supp_finite_hyp_4 z (hz.trans (mvpoly_poly_ideal_exists_lem_42 1 B))
  have h_step_hyp_50758 : G (3 * g + 1) ≤ B := by
    have h1 : G (3 * g + 1) ≤ g₂ := by omega
    exact h1.trans (mvpoly_poly_ideal_exists_lem_42 3 g₂)
  let E : ArtinGaloisNs758 := ⟨K, Fin a ⊕ Fin n, Y, hY⟩
  have hxB : ∀ i : Fin (a + n + 1), AlgOfSize B Y (x i) := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · rw [Fin.val_castSucc, h_step_hyp_16180]
      exact core_arithmetic_prop_lem_1010 (mvpoly_poly_ne_lem_8 Y (e i)) (by have := h_le_hyp_15274 (3 * g + 1); omega)
    · rw [Fin.val_last, h_step_hyp_16150]
      exact core_arithmetic_prop_lem_1010 val_fld_2606 h_step_hyp_50758
  refine ⟨J, matrix_eq_zero_lem_168.trans (h_le_hyp_7698 _ h_eq_hyp_5226), A, hcomp, fun j => ⟨h_le_hyp_7698 _ ((hA j).1.trans h_eq_hyp_5226),
    fun i => ?_, fun i => polynomial_rings_prop_of_mvpoly_poly_lem_240 ((hA j).2.2.1 i) (h_le_hyp_7698 _ h_eq_hyp_5226),
    polynomial_rings_prop_of_mvpoly_poly_lem_240 (hA j).2.2.2 (h_le_hyp_7698 _ h_eq_hyp_5226)⟩⟩
  have hq : QuotOfSize B (fun i : Fin (a + n + 1) => x i) ((A j).x i) :=
    polynomial_rings_prop_lem_1108 ((hA j).2.1 i) h_eq_hyp_5226
  exact core_arithmetic_prop_lem_1010 ((hS.2.1 E B (Fin (a + n + 1))).1 (fun i => x i) _ hxB hq) (h_supp_finite_hyp_4 _ le_rfl)

end Arithmetic2.V.SchemeSetting
