module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler3

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.aux_sym_956

open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem aux_lem_6966 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P)
    (hg : g ≤ g') : aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem aux_lem_8610 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : aux_sym_9536 g y x) (hg : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, h0⟩ := h
  exact ⟨H, hH, aux_lem_6966 hb hg, h0⟩

private theorem aux_lem_17897 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K}
    (h : AuxNs6360 g w x) (hg : g ≤ g') : AuxNs6360 g' w x := by
  obtain ⟨a, b, ha, hb, h0, h1⟩ := h
  exact ⟨a, b, aux_lem_6966 ha hg, aux_lem_6966 hb hg, h0, h1⟩

private theorem aux_lem_13324 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) :
    aux_sym_9536 1 y (y i) := by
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

private theorem aux_sym_6781 {τ K : Type} [Field K] [CharZero K] {e : ℕ} {y : τ → K}
    {x : K} (hy : AlgebraicIndependent ℚ y) (h : aux_sym_9536 e y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  by_contra hx
  have hind : AlgebraicIndependent ℚ fun o : Option τ => o.elim x y :=
    (hy.option_iff_transcendental x).mpr hx
  have aux_sym_5944 : AlgebraicIndependent ℤ fun o : Option τ => o.elim x y :=
    hind.restrictScalars (K := ℚ) (algebraMap ℤ ℚ).injective_int
  obtain ⟨H, hH, -, h0⟩ := h
  exact hH (aux_sym_5944 (h0.trans (map_zero _).symm))

private theorem eval₂_mem {σ K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K)
    (v : σ → K) (aux_sym_6589 : ∀ i, v i ∈ L) (q : MvPolynomial σ ℤ) :
    eval₂Hom (Int.castRingHom K) v q ∈ L := by
  induction q using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, eval₂Hom_X']; exact mul_mem hp (aux_sym_6589 i)

private theorem prod_eq_of_list_lem_2 {R : Type} [CommRing R] (x : ℕ → R) (m : Bool × List ℕ) (p : AuxNs44) :
    AuxNs44.val x (m :: p) = (if m.1 then -1 else 1) * (m.2.map x).prod + AuxNs44.val x p := by
  simp [AuxNs44.val]

private theorem aux_eq_lem_14841 {R : Type} [CommRing R] (x : ℕ → R) (p q : AuxNs44) :
    AuxNs44.val x (p ++ q) = AuxNs44.val x p + AuxNs44.val x q := by
  simp [AuxNs44.val]

private theorem sum_eq_of_list_lem_13 {R α : Type} [CommRing R] (x : ℕ → R) (l : List α) (f : α → AuxNs44) :
    AuxNs44.val x (l.flatMap f) = (l.map fun a => AuxNs44.val x (f a)).sum := by
  induction l with
  | nil => simp [AuxNs44.val]
  | cons a l ih => rw [List.flatMap_cons, aux_eq_lem_14841, ih, List.map_cons, List.sum_cons]

private theorem aux_sym_5165 {R : Type} [CommRing R] (x : ℕ → R) (N k : ℕ) (p : AuxNs44)
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, i < N) :
    AuxNs44.val x (p.map fun m => (m.1, m.2.filter (· < N) ++ List.replicate k N)) =
      AuxNs44.val x p * x N ^ k := by
  induction p with
  | nil => simp [AuxNs44.val]
  | cons m p ih =>
    rw [List.map_cons, prod_eq_of_list_lem_2, prod_eq_of_list_lem_2, ih fun m' hm' => hp m' (List.mem_cons_of_mem _ hm'),
      add_mul]
    have hf : m.2.filter (· < N) = m.2 :=
      List.filter_eq_self.2 fun i hi => by simpa using hp m (List.mem_cons_self ..) i hi
    simp only [hf, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
    ring

private theorem sum_of_list_lem_5 {R : Type} [CommRing R] (x : ℕ → R) (N : ℕ) (w : List AuxNs44)
    (hw : ∀ p ∈ w, ∀ m ∈ p, ∀ i ∈ m.2, i < N) :
    AuxNs44.val x (AuxNs44.aux_decl_332 N w) =
      x N ^ w.length + (w.zipIdx.map fun c => AuxNs44.val x c.1 * x N ^ c.2).sum := by
  rw [AuxNs44.aux_decl_332, prod_eq_of_list_lem_2, sum_eq_of_list_lem_13]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, List.map_replicate, List.prod_replicate]
  congr 2
  refine List.map_congr_left fun c hc => ?_
  exact aux_sym_5165 x N c.2 c.1 (hw c.1 (List.fst_mem_of_mem_zipIdx hc))

private theorem finset_list_mem_lem_3 {M : Type} [AddCommMonoid M] (r : ℕ → AuxNs44) (F : AuxNs44 → ℕ → M)
    (d : ℕ) : ((((List.range d).map r).zipIdx).map fun c => F c.1 c.2).sum =
      ∑ k ∈ Finset.range d, F (r k) k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.zipIdx_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    simp

private theorem coeff_sum_mem_of_mvpoly_lem_2 {σ τ : Type} (f : σ → τ) (hf : Function.Injective f)
    (p : MvPolynomial σ ℤ) :
    ∑ m ∈ (rename f p).support, ((rename f p).coeff m).natAbs =
      ∑ m ∈ p.support, (p.coeff m).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

private theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  have aux_sym_10764 : ∀ m c, c ≤ G^[m] c := by
    intro m
    induction m with
    | zero => intro c; rfl
    | succ m ih =>
      intro c
      rw [Function.iterate_succ_apply']
      exact (ih c).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 _) |>.trans' (by omega))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (aux_sym_10764 k b)

theorem aux_lem_7065 : auxDef_13920 := by
  intro dual aux_sym_8186 h G G' hL hsize hS hmonic h_step_14687 h_step_27060 g K ι _ _ _ a n Y w hcard hY hw htop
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
  have h_step_42401 : ∀ l, aux_sym_9536 g Y (w' l) := by
    rintro (j | l)
    · exact aux_lem_8610 (aux_lem_13324 Y j) (by rcases j with j | j <;> (have := j.pos; omega))
    · exact hw l
  have halg : ∀ z : K, IsAlgebraic (Algebra.adjoin ℚ (Set.range T)) z := by
    intro z
    have hz := hmem z
    rw [hTY]
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact aux_sym_6781 hY (h_step_42401 l)
    | algebraMap q =>
      exact isAlgebraic_algebraMap (R := Algebra.adjoin ℚ (Set.range Y))
        (⟨algebraMap ℚ K q, Subalgebra.algebraMap_mem _ q⟩ : Algebra.adjoin ℚ (Set.range Y))
    | add x y _ _ hx hy => exact hx.add hy
    | inv x _ hx => exact IsAlgebraic.inv_iff.mpr hx
    | mul x y _ _ hx hy => exact hx.mul hy
  have h_step_17151 : IsTranscendenceBasis ℚ T := by
    rw [hT.isTranscendenceBasis_iff_isAlgebraic]
    exact ⟨halg⟩
  have hbot : gen c = ⊥ := by
    change IntermediateField.adjoin ℚ (Set.range c) = ⊥
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  have : Algebra.IsIntegral ℚ (gen c) := by rw [hbot]; infer_instance
  have hbasis : IsTranscendenceBasis (gen c) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (gen c)).1 h_step_17151
  obtain ⟨D, h_step_20501, h_step_35907⟩ := dual K (gen c) (a + n) T hbasis
  have hfg : (⊤ : IntermediateField (gen c) K).FG := by
    refine ⟨(Set.finite_range w').toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    intro z _
    have h1 : IntermediateField.adjoin ℚ (Set.range w') ≤
        (IntermediateField.adjoin (gen c) (Set.range w')).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin (gen c) (Set.range w'))
    exact h1 (hmem z)
  let aux_sym_10491 : aux_sym_5167.V.AuxStruct16 :=
    { K := K
      κ := gen c
      fld_2344 := ⟨(Set.finite_range c).toFinset, by rw [Set.Finite.coe_toFinset]⟩
      fg := hfg
      s := a + n
      T := T
      basis := hbasis
      D := D
      vertical := h_step_20501
      dual := h_step_35907 }
  have h_step_39017 : Field.AuxNs302 (3 * g + 1) aux_sym_10491 Y c w' := by
    refine ⟨hY, rfl, ?_, ?_, fun k => k.elim, fun l => aux_lem_8610 (h_step_42401 l) (by omega),
      fun i => aux_lem_8610 (aux_lem_13324 Y (e i)) (by omega)⟩
    · change IntermediateField.adjoin ℚ (Set.range (Sum.elim c w')) = ⊤
      rw [Set.Sum.elim_range, Set.range_eq_empty, Set.empty_union]
      exact htop
    · change Fintype.card (Fin a ⊕ Fin n) + Fintype.card Empty +
        Fintype.card ((Fin a ⊕ Fin n) ⊕ ι) + (a + n) ≤ 3 * g + 1
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty]
      omega
  obtain ⟨ϑ, W, aux_sym_4395, h_step_39649, h_step_52881, aux_sym_5102, -, -, hrep⟩ := hmonic (3 * g + 1) aux_sym_10491 _ _ _ Y c w' h_step_39017
  let x : ℕ → K := fun k => if hk : k < a + n then T ⟨k, hk⟩ else if k = a + n then ϑ else 0
  have h_step_14262 : ∀ i : Fin (a + n), x i = T i := fun i => by simp [x, i.isLt]
  have h_step_14239 : x (a + n) = ϑ := by simp [x]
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
    · exact h_step_14262 i
  have h_step_36275 := fun k => (aux_sym_8186 [] []).2.2.2.2.2.2 (rename φ (W.coeff k))
  choose r hr using h_step_36275
  let aux_sym_1733 : List AuxNs44 := (List.range W.natDegree).map r
  have h_step_11800 : ∀ p ∈ aux_sym_1733, ∀ m ∈ p, ∀ i ∈ m.2, i < a + n := by
    intro p hp m hm i hi
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
    have hsupp := (hr k).2.2 m hm
    have aux_sym_6589 : i ∈ (rename φ (W.coeff k)).vars := by
      rw [mem_vars_iff_mem_support]
      exact ⟨_, hsupp, by rw [Multiset.toFinsupp_support]; simpa using hi⟩
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (vars_rename φ _ aux_sym_6589)
    rcases v with v | v
    · exact v.elim
    · exact v.isLt
  have aux_sym_1515 : ∀ k, AuxNs44.val x (r k) = aux_sym_636 c T (W.coeff k) := by
    intro k
    rw [(aux_sym_8186 (r k) []).2.2.2.2.2.1 K x, (hr k).1, aeval_rename, hxφ]
    rfl
  have hW : (AuxNs44.aux_decl_332 (a + n) aux_sym_1733).val x = 0 := by
    rw [sum_of_list_lem_5 x (a + n) aux_sym_1733 h_step_11800, finset_list_mem_lem_3 r (fun p k => AuxNs44.val x p * x (a + n) ^ k)]
    simp only [aux_sym_1733, List.length_map, List.length_range, aux_sym_1515, h_step_14239]
    have h1 : mvpolyPolyEvalDef_14 c T ϑ W = 0 := aux_sym_5102
    rw [mvpolyPolyEvalDef_14, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, h_step_52881.coeff_natDegree,
      map_one, one_mul] at h1
    rw [← h1, add_comm]
  have hind : AlgebraicIndependent ℚ fun i : Fin (a + n) => x i := by
    have : (fun i : Fin (a + n) => x i) = T := funext h_step_14262
    rw [this]
    exact hT
  let L : IntermediateField ℚ K := gen fun i : Fin (a + n + 1) => x i
  have h_step_43054 : ∀ i, T i ∈ L := fun i => by
    have h1 := IntermediateField.subset_adjoin ℚ (Set.range fun i : Fin (a + n + 1) => x i)
      ⟨Fin.castSucc i, rfl⟩
    simpa [h_step_14262] using h1
  have h_step_43734 : ϑ ∈ L := by
    have h1 := IntermediateField.subset_adjoin ℚ (Set.range fun i : Fin (a + n + 1) => x i)
      ⟨Fin.last _, rfl⟩
    simpa [h_step_14239] using h1
  have h_step_23126 : ∀ k, Sum.elim c T k ∈ L := by
    rintro (k | i)
    · exact k.elim
    · exact h_step_43054 i
  have h_step_6557 : ∀ p : Polynomial (MvPolynomial (Empty ⊕ Fin (a + n)) ℤ), mvpolyPolyEvalDef_14 c T ϑ p ∈ L := by
    intro p
    rw [mvpolyPolyEvalDef_14, Polynomial.eval₂_eq_sum_range]
    exact sum_mem fun k _ => mul_mem (eval₂_mem L _ h_step_23126 _) (pow_mem h_step_43734 _)
  have hgen : (gen fun i : Fin (a + n + 1) => x i) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    refine IntermediateField.adjoin_le_iff.mpr ?_ (hmem z)
    rintro _ ⟨j | l, rfl⟩
    · change Y j ∈ L
      have := h_step_43054 (e.symm j)
      simpa [T] using this
    · obtain ⟨q, p, -, -, aux_sym_2439, h_step_12378⟩ := hrep (3 * g + 1) le_rfl (w l)
        (aux_lem_8610 (hw l) (by omega))
      have hwl : w l = mvpolyPolyEvalDef_14 c T ϑ p / aux_sym_636 c T q :=
        eq_div_of_mul_eq aux_sym_2439 (by rw [mul_comm]; exact h_step_12378)
      change w l ∈ L
      rw [hwl]
      exact div_mem (h_step_6557 p) (eval₂_mem L _ h_step_23126 q)
  have h_step_16 : W.natDegree ≤ G (3 * g + 1) := h_step_39649.1
  have h_step_16698 : Encodable.encode (a, n, aux_sym_1733) ≤ G (g + G (3 * g + 1)) := by
    refine h_step_14687 _ a n aux_sym_1733 ?_ ?_
    · simp only [aux_sym_1733, List.length_map, List.length_range]
      omega
    · intro p hp
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
      refine ⟨?_, fun m hm => ⟨?_, fun i hi => ?_⟩⟩
      · rw [(hr k).2.1, coeff_sum_mem_of_mvpoly_lem_2 φ hφ]
        exact (h_step_39649.2 k).2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      · have hsupp := (hr k).2.2 m hm
        have h1 := le_totalDegree hsupp
        have h2 := (totalDegree_rename_le φ (W.coeff k)).trans (h_step_39649.2 k).1
        have h3 : (Multiset.toFinsupp (m.2 : Multiset ℕ)).sum (fun _ e => e) = m.2.length := by
          exact (Multiset.toFinsupp_sum_eq _).trans (by simp)
        omega
      · have := h_step_11800 _ hp m hm i hi
        omega
  set i₀ := Encodable.encode (a, n, aux_sym_1733) with hi₀
  have h_step_6929 : Nat.find (h i₀) ≤ G i₀ := by
    refine le_trans ?_ (hsize i₀)
    exact Finset.single_le_sum (f := fun i => Nat.find (h i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_self i₀))
  have hspec : listOptionDef i₀ (Nat.find (h i₀)) = true := Nat.find_spec (h i₀)
  generalize Nat.find (h i₀) = cn at hspec h_step_6929
  simp only [listOptionDef, hi₀, Encodable.encodek, Option.all_some] at hspec
  obtain ⟨cl, aux_sym_446, h_step_45082⟩ := (Option.any_eq_true _ _).1 hspec
  have h_step_42591 : Encodable.encode cl = cn := Encodable.mem_decode₂.1 (Option.mem_def.2 aux_sym_446)
  have key := h_step_27060 a n aux_sym_1733 cl h_step_45082 K x hind hW hgen
  have hxa : (fun i : Fin a => x i) = Y ∘ Sum.inl := by
    funext i
    have h1 : ((i : ℕ)) < a + n := by omega
    have h2 : (⟨i, h1⟩ : Fin (a + n)) = Fin.castAdd n i := rfl
    simp only [x, h1, dite_true, T, Function.comp_apply, e, h2, finSumFinEquiv_symm_apply_castAdd]
  rw [hxa] at key
  obtain ⟨J, aux_sym_5952, A, hcomp, hA⟩ := key
  have aux_sym_10764 : ∀ m b, b ≤ G^[m] b := fun m b => by
    simpa using aux_le_lem_5421 hG (Nat.zero_le m) b
  have h_step_55511 : ∀ b, 3 * b + 1 ≤ G b := fun b => by
    have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 3 * b + 1 ≤ (b + 2) ^ 2 := by nlinarith
    exact (h2.trans h1).trans (hG.2 b)
  set g₂ := g + G (3 * g + 1) with hg₂
  have h_step_4928 : g₂ ≤ G^[3] g := by
    have h1 : G (3 * g + 1) ≤ G (G g) := hG.1 (h_step_55511 g)
    have h2 : g ≤ G (G g) := aux_sym_10764 2 g
    have h3 := h_step_55511 (G (G g))
    change g + G (3 * g + 1) ≤ G (G (G g))
    omega
  set B := G (G (G g₂)) with hB
  have h_step_19817 : ∀ z, z ≤ G B → z ≤ G' g := by
    intro z hz
    have h1 : G B ≤ G^[4] (G^[3] g) := (hG.1.iterate 4) h_step_4928
    have h2 : G^[4] (G^[3] g) ≤ G^[99] g := by
      rw [← Function.iterate_add_apply]
      exact aux_le_lem_5421 hG (by norm_num) g
    exact hz.trans (h1.trans (h2.trans (hGG' g)))
  have h_step_30259 : G (Encodable.encode cl) ≤ B := by
    rw [h_step_42591]
    exact hG.1 (h_step_6929.trans (hG.1 h_step_16698))
  have h_step_27561 : ∀ z, z ≤ B → z ≤ G' g := fun z hz => h_step_19817 z (hz.trans (aux_sym_10764 1 B))
  have h_step_44941 : G (3 * g + 1) ≤ B := by
    have h1 : G (3 * g + 1) ≤ g₂ := by omega
    exact h1.trans (aux_sym_10764 3 g₂)
  let E : AuxNs1828 := ⟨K, Fin a ⊕ Fin n, Y, hY⟩
  have hxB : ∀ i : Fin (a + n + 1), aux_sym_9536 B Y (x i) := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · rw [Fin.val_castSucc, h_step_14262]
      exact aux_lem_8610 (aux_lem_13324 Y (e i)) (by have := h_step_55511 (3 * g + 1); omega)
    · rw [Fin.val_last, h_step_14239]
      exact aux_lem_8610 aux_sym_4395 h_step_44941
  refine ⟨J, aux_sym_5952.trans (h_step_27561 _ h_step_30259), A, hcomp, fun j => ⟨h_step_27561 _ ((hA j).1.trans h_step_30259),
    fun i => ?_, fun i => aux_lem_6966 ((hA j).2.2.1 i) (h_step_27561 _ h_step_30259),
    aux_lem_6966 (hA j).2.2.2 (h_step_27561 _ h_step_30259)⟩⟩
  have hq : AuxNs6360 B (fun i : Fin (a + n + 1) => x i) ((A j).x i) :=
    aux_lem_17897 ((hA j).2.1 i) h_step_30259
  exact aux_lem_8610 ((hS.2.1 E B (Fin (a + n + 1))).1 (fun i => x i) _ hxB hq) (h_step_19817 _ le_rfl)

end aux_sym_5167.V.aux_sym_956
