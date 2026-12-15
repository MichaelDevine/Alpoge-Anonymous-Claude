module
public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe
public import Proofs.WittSubspace.CoreArithmeticNs190ProdExistsFin
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart3

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
open AbcStatement NumberField MvPolynomial Arithmetic2.V.WittSubspaceNs1084 Arithmetic2.V.WittSubspaceNs1084.CoreArithmeticNs190 Arithmetic2.V.EffectiveForm.Field
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (mvpolyPolySuppDef_48 mvpoly_poly_supp_le_lem_46 mvpoly_poly_supp_le_lem_90 mvpoly_poly_supp_eq_zero_lem_6 sum_le_of_mvpoly_poly_lem_54 prod_le_of_mvpoly_poly_lem_6
  mvpoly_poly_le_lem_272 mvpoly_poly_le_lem_182 mvpoly_poly_prod_le_lem_10)

section WittSubspaceNs138
variable {G : ℕ → ℕ}

private theorem combinatorics_graph_le_lem_1332 (hG : CoreArithmeticNs3170 G) (b : ℕ) : 4 * b + 4 ≤ G b ∧ 2 ^ b ≤ G b ∧ 3 ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ b ≤ (b + 2) ^ (b + 2) :=
    (Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h4 : 4 * b + 4 ≤ G b := le_trans (by nlinarith) (h2.trans (hG.2 b))
  exact ⟨h4, h3.trans (hG.2 b), by omega⟩

private theorem witt_subspace_le_lem_132 (hG : CoreArithmeticNs3170 G) : id ≤ G := fun b => by
  have := (combinatorics_graph_le_lem_1332 hG b).1
  simp only [id]
  omega

private theorem combinatorics_graph_le_lem_1586 (hG : CoreArithmeticNs3170 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (witt_subspace_le_lem_132 hG) hij b

private theorem combinatorics_graph_le_lem_2402 (hG : CoreArithmeticNs3170 G) {b : ℕ} (hb : 1 ≤ b) : 100 * G b ^ 5 ≤ G (G b) := by
  set a := G b
  have ha : 27 ≤ a := le_trans (by norm_num)
    ((Nat.pow_le_pow_left (show 3 ≤ b + 2 by omega) 3).trans
      ((Nat.pow_le_pow_right (by omega) (show 3 ≤ b + 2 by omega)).trans (hG.2 b)))
  have h7 : (a + 2) ^ 7 ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : a ^ 5 ≤ (a + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have h2 : 100 ≤ (a + 2) ^ 2 := by nlinarith
  calc 100 * a ^ 5 ≤ (a + 2) ^ 2 * (a + 2) ^ 5 := Nat.mul_le_mul h2 h5
    _ = (a + 2) ^ 7 := by ring
    _ ≤ G a := h7.trans (hG.2 a)

end WittSubspaceNs138

section ConvexMeasureNs2232

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g h : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded2 g p)
    (hgh : g ≤ h) : Bounded2 h p :=
  ⟨hp.1.trans hgh, hp.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ}
    (hx : AlgOfSize g y x) (hgh : g ≤ h) : AlgOfSize h y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, witt_subspace_prop_of_mvpoly_poly_lem_190 hb hgh, he⟩

private theorem combinatorics_graph_prop_lem_1144 {τ K : Type} [CommRing K] [Nontrivial K] (y : τ → K) {x : K}
    {c : ℤ} (hc : c.natAbs ≤ 1) (hx : x = c) : AlgOfSize 1 y x := by
  refine ⟨X none - C c, fun h => ?_, ⟨?_, ?_⟩, by simp [hx]⟩
  · have := congrArg totalDegree (sub_eq_zero.1 h)
    rw [totalDegree_X, totalDegree_C] at this
    exact one_ne_zero this
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_X _).le
    · rw [totalDegree_C]; exact Nat.zero_le _
  · change mvpolyPolySuppDef_48 (X none - C c) ≤ 2 ^ 1
    rw [sub_eq_add_neg]
    refine (mvpoly_poly_supp_le_lem_46 _ _).trans ?_
    rw [mvpoly_poly_supp_le_lem_90, X, C_apply, mvpoly_poly_supp_eq_zero_lem_6, mvpoly_poly_supp_eq_zero_lem_6]
    simp only [Int.natAbs_one]
    omega

private theorem mvpoly_poly_supp_le_lem_30 {σ τ : Type} (e : σ → τ) (p : MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_48 (rename e p) ≤ mvpolyPolySuppDef_48 p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (sum_le_of_mvpoly_poly_lem_54 _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rename_monomial, mvpoly_poly_supp_eq_zero_lem_6]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {σ τ : Type} (e : σ → τ) {g : ℕ} {p : MvPolynomial σ ℤ}
    (hp : Bounded2 g p) : Bounded2 g (rename e p) :=
  ⟨(totalDegree_rename_le e p).trans hp.1, (mvpoly_poly_supp_le_lem_30 e p).trans hp.2⟩

private theorem witt_subspace_le_of_mvpoly_poly_lem_30 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    {σ : Type} (ξ : σ → F) (hξ : ∀ i, w (ξ i) ≤ 1) (p : MvPolynomial σ ℤ) :
    w (aeval ξ p) ≤ mvpolyPolySuppDef_48 p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (w.1.sum_le _ _).trans ?_
  rw [mvpolyPolySuppDef_48, Nat.cast_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  change w (aeval ξ (monomial s (p.coeff s))) ≤ _
  rw [aeval_monomial, map_mul, algebraMap_int_eq, eq_intCast, inf_place_abs_eq_lem_2,
    Nat.cast_natAbs, Int.cast_abs]
  have mvpoly_poly_tot_deg_le_lem_206 : w (s.prod fun i k => ξ i ^ k) ≤ 1 := by
    rw [Finsupp.prod, map_prod]
    exact Finset.prod_le_one₀ (fun i _ => apply_nonneg _ _) fun i _ => by
      rw [map_pow]; exact pow_le_one₀ (apply_nonneg _ _) (hξ i)
  exact (mul_le_mul_of_nonneg_left mvpoly_poly_tot_deg_le_lem_206 (abs_nonneg _)).trans (mul_one _).le

end ConvexMeasureNs2232

section Laws
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private def wittSubspaceDef_270 (P : Pair) (T : Fin P.n → Fin (P.M + 1))
    (hT : AlgebraicIndependent ℚ (P.x ∘ T)) : ArtinGaloisNs758 where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := hT

private theorem witt_subspace_prop_lem_806 (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hT : AlgebraicIndependent ℚ (P.x ∘ T)) {h : ℕ}
    {a : P.K} (ha : AlgOfSize h (P.x ∘ T) a) : AlgOfSize (G h) (P.x ∘ T) a⁻¹ :=
  (hL.1 (wittSubspaceDef_270 P T hT) h a a ha ha).2.2.2.1

private theorem witt_subspace_prop_lem_130 (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hT : AlgebraicIndependent ℚ (P.x ∘ T)) {h : ℕ}
    {a b : P.K} (ha : AlgOfSize h (P.x ∘ T) a) (hb : AlgOfSize h (P.x ∘ T) b) :
    AlgOfSize (G h) (P.x ∘ T) (a * b) :=
  (hL.1 (wittSubspaceDef_270 P T hT) h a b ha hb).2.1

private theorem polynomial_rings_prop_lem_852 (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hT : AlgebraicIndependent ℚ (P.x ∘ T))
    {h : ℕ} {ι : Type} {w : ι → P.K} {x : P.K} (hw : ∀ l, AlgOfSize h (P.x ∘ T) (w l))
    (hx : QuotOfSize h w x) : AlgOfSize (G h) (P.x ∘ T) x :=
  (hL.2.1 (wittSubspaceDef_270 P T hT) h ι).1 w x hw hx

private theorem abs_le_lem_20 {g : ℕ} (hP : IsWittSubspaceLePred70 g P T) : P.n ≤ g + 1 := by
  have h := Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  simp only [Fintype.card_fin] at h
  have := hP.1
  omega

private theorem witt_subspace_prop_lem_544 (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) {g : ℕ}
    (hP : IsWittSubspaceLePred70 g P T) (hD : IsWittSubspaceEqPred632 P T) (v : Fin P.n → P.K)
    (core_arithmetic_eq_lem_15176 : ∀ i, AlgOfSize (G g) (P.x ∘ T) (v i)) :
    AlgOfSize (G^[4] g) (P.x ∘ T) (P.matrixDetDef_90 v) := by
  have hn : P.n ≤ G g := (abs_le_lem_20 hP).trans (by have := (combinatorics_graph_le_lem_1332 hG g).1; omega)
  have diff_deriv_eq_lem_12 : ∀ i j, AlgOfSize (G (G g)) (P.x ∘ T) (P.deriv_sum_eq_of_coeff_lem j (v i)) := fun i j => by
    refine hL.2.2.2.2.2.2.2.1 (wittSubspaceDef_270 P T hP.2.1) (G g) (P.deriv_sum_eq_of_coeff_lem j) (v i)
      ⟨(Fintype.card_fin P.n).trans_le hn, (Fintype.card_fin P.n).trans_le hn, fun l => ?_⟩ (core_arithmetic_eq_lem_15176 i)
    refine artin_galois_prop_lem_3028 (combinatorics_graph_prop_lem_1144 _ (c := if (show Fin P.n from l) = j then 1 else 0)
      (by split_ifs <;> simp) ?_) (by have := (combinatorics_graph_le_lem_1332 hG g).2.2; omega)
    change P.deriv_sum_eq_of_coeff_lem j (P.x (T l)) = _
    rw [hD l j]
    split_ifs <;> simp <;> rfl
  have h_step_hyp_1538 : ∀ i j, AlgOfSize (G (G (G g))) (P.x ∘ T)
      (Matrix.of (fun i j => P.deriv_sum_eq_of_coeff_lem j (v i) / v i) i j) := fun i j => by
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact witt_subspace_prop_lem_130 hL hP.2.1 (diff_deriv_eq_lem_12 i j) (witt_subspace_prop_lem_806 hL hP.2.1 (core_arithmetic_eq_lem_15176 i))
  exact (hL.2.1 (wittSubspaceDef_270 P T hP.2.1) (G (G (G g))) (Fin P.n)).2 _
    (by simpa using hn.trans (combinatorics_graph_le_lem_1586 hG (show 1 ≤ 3 by norm_num) g)) h_step_hyp_1538

private theorem witt_subspace_prop_lem_756 (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) {g : ℕ}
    (hP : IsWittSubspaceLePred70 g P T) (hD : IsWittSubspaceEqPred632 P T) {m k N : ℕ} {f : Fin N → P.K}
    (C : WittSubspaceNs1084.CombinatoricsGraphNs30 P m k f) (hC : IsWittSubspaceLePred178 g C) (i : Fin N) :
    AlgOfSize (G^[5] g) (P.x ∘ T) (f i) := by
  classical
  have hT := hP.2.1
  obtain ⟨t, ht, hst⟩ : ∃ t ∈ Finset.univ.filter (fun t => C.artin_galois_eq_lem_7100 t = 0),
      mvpolyPolyDef_1186 P 0 (C.r t * C.s t) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [C.partition 0]; exact Nat.cast_ne_zero.2 C.den_pos.ne')
  have hs : mvpolyPolyDef_1186 P (C.artin_galois_eq_lem_7100 t) (C.s t) ≠ 0 := by
    rw [(Finset.mem_filter.1 ht).2]
    unfold mvpolyPolyDef_1186 at hst ⊢
    rw [map_mul] at hst
    exact right_ne_zero_of_mul hst
  have val_fld_2790 : G g ≤ G^[4] g := combinatorics_graph_le_lem_1586 hG (show 1 ≤ 4 by norm_num) g
  have h_le_hyp_7930 : g ≤ G^[4] g := (witt_subspace_le_lem_132 hG g).trans val_fld_2790
  have h_le_hyp_3072 : 4 * g ≤ G^[4] g := (by have := (combinatorics_graph_le_lem_1332 hG g).1; omega : 4 * g ≤ G g).trans val_fld_2790
  let W : Option (Fin (P.M + 1)) ⊕ (Fin C.sum_eq_lem_2612 × Fin m) → P.K :=
    Sum.elim (fun o => o.elim (P.x (C.artin_galois_eq_lem_7100 t)) fun j => P.x j / P.x (C.artin_galois_eq_lem_7100 t))
      fun q => P.matrixDetDef_90 (C.u t q.1 q.2)
  have hW : ∀ l, AlgOfSize (G^[4] g) (P.x ∘ T) (W l) := by
    rintro ((_ | j) | ⟨a, l⟩)
    · exact artin_galois_prop_lem_3028 (hP.2.2.1 (C.artin_galois_eq_lem_7100 t)) h_le_hyp_7930
    · change AlgOfSize _ _ (P.x j / P.x (C.artin_galois_eq_lem_7100 t))
      rw [div_eq_mul_inv]
      exact artin_galois_prop_lem_3028 (witt_subspace_prop_lem_130 hL hT (artin_galois_prop_lem_3028 (hP.2.2.1 j) (witt_subspace_le_lem_132 hG g))
        (witt_subspace_prop_lem_806 hL hT (hP.2.2.1 (C.artin_galois_eq_lem_7100 t))))
        (combinatorics_graph_le_lem_1586 hG (show 2 ≤ 4 by norm_num) g)
    · exact witt_subspace_prop_lem_544 hG hL hP hD _ fun i =>
        polynomial_rings_prop_lem_852 hL hT hP.2.2.1 (hC.2.2.2 t a l i)
  have hX : ∀ q,
      mvpolyPolySuppDef_48 (X q : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.sum_eq_lem_2612 × Fin m)) ℤ) = 1 :=
    fun q => by rw [X, mvpoly_poly_supp_eq_zero_lem_6, Int.natAbs_one]
  have IsPolyCoeffNatDegLePred6 : (X (Sum.inl none) ^ k * ∑ a, rename (Sum.inl ∘ some) (C.c t i a) *
      ∏ l, (X (Sum.inr (a, l)) : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.sum_eq_lem_2612 × Fin m)) ℤ)
        ).totalDegree ≤ k + (g + m) := by
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
    · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
      refine (totalDegree_mul _ _).trans (add_le_add
        ((totalDegree_rename_le _ _).trans (hC.2.2.1 t i a).1) ?_)
      refine (totalDegree_finsetProd _ _).trans ?_
      simp [totalDegree_X]
  have val_fld_1682 : mvpolyPolySuppDef_48 (X (Sum.inl none) ^ k * ∑ a, rename (Sum.inl ∘ some) (C.c t i a) *
      ∏ l, (X (Sum.inr (a, l)) : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.sum_eq_lem_2612 × Fin m)) ℤ))
        ≤ C.sum_eq_lem_2612 * 2 ^ g := by
    refine (mvpoly_poly_le_lem_272 _ _).trans ?_
    refine (Nat.mul_le_mul ((mvpoly_poly_le_lem_182 _ _).trans (by rw [hX, one_pow]))
      ((sum_le_of_mvpoly_poly_lem_54 _ _).trans (Finset.sum_le_sum (g := fun _ => 2 ^ g) fun a _ => ?_))).trans
      (by simp)
    refine (mvpoly_poly_le_lem_272 _ _).trans ?_
    refine (Nat.mul_le_mul ((mvpoly_poly_supp_le_lem_30 _ _).trans (hC.2.2.1 t i a).2)
      ((prod_le_of_mvpoly_poly_lem_6 _ _).trans (Finset.prod_le_one fun l _ => (hX _).le))).trans (mul_one _).le
  have h_le_hyp_2206 : C.sum_eq_lem_2612 ≤ 2 ^ g :=
    (show C.sum_eq_lem_2612 ≤ g by have := hC.1; omega).trans Nat.lt_two_pow_self.le
  refine Function.iterate_succ_apply' G 4 g ▸ polynomial_rings_prop_lem_852 hL hT hW ⟨_, _,
    witt_subspace_prop_of_mvpoly_poly_lem_190 (⟨IsPolyCoeffNatDegLePred6.trans (by have := hC.1; omega), val_fld_1682.trans ?_⟩ : Bounded2 (4 * g) _) h_le_hyp_3072,
    witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (Sum.inl ∘ some) (hC.2.1 t).1) h_le_hyp_7930, ?_, ?_⟩
  · calc C.sum_eq_lem_2612 * 2 ^ g ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ h_le_hyp_2206
      _ = 2 ^ (2 * g) := by ring
      _ ≤ 2 ^ (4 * g) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rwa [aeval_rename]
  · have he := C.expand t i
    unfold mvpolyPolyDef_1186 at he
    simp only [map_mul, map_pow, map_sum, map_prod, aeval_X, aeval_rename]
    change aeval (fun j => P.x j / P.x (C.artin_galois_eq_lem_7100 t)) (C.s t) * f i =
      P.x (C.artin_galois_eq_lem_7100 t) ^ k * ∑ a, aeval (fun j => P.x j / P.x (C.artin_galois_eq_lem_7100 t)) (C.c t i a) *
        ∏ l, P.matrixDetDef_90 (C.u t a l)
    rw [← he]
    have := pow_ne_zero k (P.x_ne (C.artin_galois_eq_lem_7100 t))
    field_simp

end Laws

theorem witt_subspace_eq_lem_1942 : IsWittSubspaceEqPred1298 := by
  classical
  intro G G' h_step_hyp_58680 hL g P T m k N f C hf hP hD hC
  have hG := h_step_hyp_58680.1
  have hT := hP.2.1
  have h_step_hyp_24042 : ∀ {i x}, i ≤ 99 → AlgOfSize (G^[i] g) (P.x ∘ T) x → AlgOfSize (G' g) (P.x ∘ T) x :=
    fun hi hx => artin_galois_prop_lem_3028 hx ((combinatorics_graph_le_lem_1586 hG hi g).trans (h_step_hyp_58680.2 g))
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by simpa using Function.ne_iff.1 hf
  obtain ⟨j₀, prop_fld_236⟩ := P.proper
  have hu : ∀ t a l i, AlgOfSize (G g) (P.x ∘ T) (C.u t a l i) :=
    fun t a l i => polynomial_rings_prop_lem_852 hL hT hP.2.2.1 (hC.2.2.2 t a l i)
  have matrix_eq_zero_lem_168 : ∀ t a l, AlgOfSize (G^[4] g) (P.x ∘ T) (P.matrixDetDef_90 (C.u t a l)) :=
    fun t a l => witt_subspace_prop_lem_544 hG hL hP hD _ (hu t a l)
  set a := G g with ha
  have hga : 4 * g + 4 ≤ a := (combinatorics_graph_le_lem_1332 hG g).1
  have h_step_hyp_34306 : 2 ^ g ≤ a := (combinatorics_graph_le_lem_1332 hG g).2.1
  have polynomial_rings_lt_lem_106 : 1 ≤ a := by omega
  have hcb := hC.1
  have hpb := hP.1
  have hna : P.n ≤ a := (abs_le_lem_20 hP).trans (by omega)
  have hgg : 100 * a ^ 5 ≤ G' g :=
    (combinatorics_graph_le_lem_2402 hG (by have := C.den_pos; omega)).trans
      ((combinatorics_graph_le_lem_1586 hG (show 2 ≤ 99 by norm_num) g).trans (h_step_hyp_58680.2 g))
  have h_norm_lt_hyp_10 : a ≤ a ^ 5 := le_self_pow₀ polynomial_rings_lt_lem_106 (by norm_num)
  have h_step_hyp_20874 : a ^ 3 ≤ a ^ 5 := Nat.pow_le_pow_right polynomial_rings_lt_lem_106 (by norm_num)
  have h_le_hyp_3688 : a ^ 4 ≤ a ^ 5 := Nat.pow_le_pow_right polynomial_rings_lt_lem_106 (by norm_num)
  let e := (Fintype.equivFin
    {q : Fin C.convexMeasureDef_460 × Fin C.sum_eq_lem_2612 × Fin m // P.matrixDetDef_90 (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  let gen : (Fin (P.M + 1) ⊕ Fin (P.M + 1)) ⊕ (Fin N ⊕ Bool) ⊕
      ((Fin C.convexMeasureDef_460 × Fin C.sum_eq_lem_2612 × Fin m) ⊕ (Fin C.convexMeasureDef_460 × Fin C.sum_eq_lem_2612 × Fin m)) ⊕
      ((Fin C.convexMeasureDef_460 × Fin C.sum_eq_lem_2612 × Fin m × Fin P.n) ⊕
        (Fin C.convexMeasureDef_460 × Fin C.sum_eq_lem_2612 × Fin m × Fin P.n)) → P.K :=
    Sum.elim (Sum.elim P.x fun b => (P.x b)⁻¹) <|
      Sum.elim (Sum.elim f fun c => bif c then (f i₀)⁻¹ else (aeval P.x (P.g j₀))⁻¹) <|
        Sum.elim
          (Sum.elim (fun q => P.matrixDetDef_90 (C.u q.1 q.2.1 q.2.2))
            fun q => (P.matrixDetDef_90 (C.u q.1 q.2.1 q.2.2))⁻¹)
          (Sum.elim (fun q => C.u q.1 q.2.1 q.2.2.1 q.2.2.2)
            fun q => (C.u q.1 q.2.1 q.2.2.1 q.2.2.2)⁻¹)
  refine ⟨_, C.den * (C.convexMeasureDef_460 * C.sum_eq_lem_2612 * 2 ^ g * 2 ^ g + 1),
    fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2, Finset.univ.image gen, ?_, ⟨?_, ?_⟩,
    fun i => Finset.mem_image.2 ⟨.inr (.inl (.inl i)), Finset.mem_univ _, rfl⟩,
    Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => hC.2.2.2 _ _ _ i, fun a => (e a).2, ?_⟩
  ·
    have hn : Fintype.card {q : Fin C.convexMeasureDef_460 × Fin C.sum_eq_lem_2612 × Fin m //
        P.matrixDetDef_90 (C.u q.1 q.2.1 q.2.2) ≠ 0} ≤ a * (a * a) := by
      refine (Fintype.card_subtype_le _).trans ?_
      simp only [Fintype.card_prod, Fintype.card_fin]
      gcongr <;> omega
    have hR : C.den * (C.convexMeasureDef_460 * C.sum_eq_lem_2612 * 2 ^ g * 2 ^ g + 1) ≤ a * (a * a * a * a + 1) := by
      gcongr <;> omega
    have : a * (a * a) = a ^ 3 := by ring
    have : a * (a * a * a * a + 1) = a ^ 5 + a := by ring
    linarith
  ·
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    calc _ ≤ (a + a) + ((a + 2) + ((a * (a * a) + a * (a * a)) +
          (a * (a * (a * a)) + a * (a * (a * a))))) := by gcongr <;> omega
      _ ≤ 100 * a ^ 5 := by
        have : a * (a * a) = a ^ 3 := by ring
        have : a * (a * (a * a)) = a ^ 4 := by ring
        nlinarith
      _ ≤ G' g := hgg
  ·
    intro x hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    rcases q with ((b | b) | ((i | (_ | _)) | ((q | q) | (q | q))))
    · exact h_step_hyp_24042 (i := 0) (by norm_num) (hP.2.2.1 b)
    · exact h_step_hyp_24042 (i := 1) (by norm_num) (witt_subspace_prop_lem_806 hL hT (hP.2.2.1 b))
    · exact h_step_hyp_24042 (by norm_num) (witt_subspace_prop_lem_756 hG hL hP hD C hC i)
    · refine h_step_hyp_24042 (i := 2) (by norm_num) (witt_subspace_prop_lem_806 hL hT (polynomial_rings_prop_lem_852 hL hT hP.2.2.1
        ⟨P.g j₀, 1, hP.2.2.2 j₀, ⟨by simp, ?_⟩, by simp, by simp⟩))
      change mvpolyPolySuppDef_48 (1 : MvPolynomial (Fin (P.M + 1)) ℤ) ≤ 2 ^ g
      rw [mvpoly_poly_prod_le_lem_10]
      exact Nat.one_le_two_pow
    · exact h_step_hyp_24042 (i := 6) (by norm_num)
        (witt_subspace_prop_lem_806 hL hT (witt_subspace_prop_lem_756 hG hL hP hD C hC i₀))
    · exact h_step_hyp_24042 (by norm_num) (matrix_eq_zero_lem_168 _ _ _)
    · exact h_step_hyp_24042 (i := 5) (by norm_num) (witt_subspace_prop_lem_806 hL hT (matrix_eq_zero_lem_168 _ _ _))
    · exact h_step_hyp_24042 (i := 1) (by norm_num) (hu _ _ _ _)
    · exact h_step_hyp_24042 (i := 2) (by norm_num) (witt_subspace_prop_lem_806 hL hT (hu _ _ _ _))
  ·
    intro F _ _ z h_step_hyp_57716
    have mem : ∀ q, gen q ∈ z.A := fun q => h_step_hyp_57716 _ (Finset.mem_image_of_mem gen (Finset.mem_univ q))
    have hx : ∀ b, P.x b ∈ z.A := fun b => mem (.inl (.inl b))
    have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => mem (.inl (.inr b))
    have hf : ∀ i, f i ∈ z.A := fun i => mem (.inr (.inl (.inl i)))
    have hfi : (f i₀)⁻¹ ∈ z.A := mem (.inr (.inl (.inr true)))
    have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A := mem (.inr (.inl (.inr false)))
    have h_step_hyp_51740 : ∀ t a l, P.matrixDetDef_90 (C.u t a l) ∈ z.A :=
      fun t a l => mem (.inr (.inr (.inl (.inl (t, a, l)))))
    have hJi : ∀ t a l, (P.matrixDetDef_90 (C.u t a l))⁻¹ ∈ z.A :=
      fun t a l => mem (.inr (.inr (.inl (.inr (t, a, l)))))
    have hum : ∀ t a l i, C.u t a l i ∈ z.A :=
      fun t a l i => mem (.inr (.inr (.inr (.inl (t, a, l, i)))))
    have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A :=
      fun t a l i => mem (.inr (.inr (.inr (.inr (t, a, l, i)))))
    have hy : z.val (f i₀) ≠ 0 := (abs_ne_zero_lem z (hf i₀) hfi hi₀).2
    choose artinGaloisDef_74 polynomial_rings_le_lem_80 constantH hbF huF using fun w : FinitePlace F =>
      prod_exists_of_fin_place_lem P C z hx hxi hf h_step_hyp_51740 hum hui hy
        (R := C.den * (C.convexMeasureDef_460 * C.sum_eq_lem_2612 * 2 ^ g * 2 ^ g + 1)) (Dvd.intro _ rfl) w
    choose core_arithmetic_eq_lem_5630 aI h_exists_hyp_126 h_eq_hyp_5670 using fun w : InfinitePlace F =>
      witt_subspace_exists_of_inf_place_lem P C z hx hxi hf h_step_hyp_51740 hy
        (R := C.den * (C.convexMeasureDef_460 * C.sum_eq_lem_2612 * 2 ^ g * 2 ^ g + 1))
        (Lr := 2 ^ g) (PolynomialRingsNs2010 := 2 ^ g) w
        (fun t ξ hξ => (witt_subspace_le_of_mvpoly_poly_lem_30 w ξ hξ _).trans (Nat.cast_le.2 (hC.2.1 t).2.2))
        (fun t i a ξ hξ =>
          (witt_subspace_le_of_mvpoly_poly_lem_30 w ξ hξ _).trans (Nat.cast_le.2 (hC.2.2.1 t i a).2))
        (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ C.den_pos))
    refine ⟨fun h => hy (congrFun h i₀), fun a => (abs_ne_zero_lem z (h_step_hyp_51740 _ _ _) (hJi _ _ _) (e a).2).2,
      fun a i => (abs_ne_zero_lem z (hum _ _ _ _) (hui _ _ _ _) (C.unit _ _ _ i).1).2, ⟨j₀, ?_⟩,
      fun l w => e.symm ⟨(core_arithmetic_eq_lem_5630 w, aI w, l), h_exists_hyp_126 w l⟩, fun l w => e.symm ⟨(artinGaloisDef_74 w, polynomial_rings_le_lem_80 w, l), constantH w l⟩,
      ?_, ?_, ?_⟩
    · rw [← (mvpoly_poly_mem_lem_304 z P.x hx (P.g j₀)).2]
      exact (abs_ne_zero_lem z (mvpoly_poly_mem_lem_304 z P.x hx (P.g j₀)).1 hgi prop_fld_236).2
    · intro w i
      simpa only [Equiv.apply_symm_apply] using h_eq_hyp_5670 w i
    · intro w i
      simpa only [Equiv.apply_symm_apply] using hbF w i
    · intro w hR hM l i
      simpa only [Equiv.apply_symm_apply] using huF w hR hM l i

end Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
