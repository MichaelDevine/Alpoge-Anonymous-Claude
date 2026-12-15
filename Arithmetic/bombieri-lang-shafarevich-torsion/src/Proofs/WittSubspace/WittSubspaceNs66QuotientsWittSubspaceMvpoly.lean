module
public import Proofs.WittSubspace.WittSubspaceNs66MvpolyPolyLog
public import Proofs.WittSubspace.CoreArithmeticNs190ProdExistsFin
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart3

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open AbcStatement NumberField MvPolynomial Arithmetic2.V.WittSubspaceNs1084 Arithmetic2.V.WittSubspaceNs1084.CoreArithmeticNs190 Arithmetic2.V.EffectiveForm
  Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (mvpolyPolySuppDef_48 mvpoly_poly_supp_le_lem_46 mvpoly_poly_supp_le_lem_90 mvpoly_poly_supp_eq_zero_lem_6 sum_le_of_mvpoly_poly_lem_54 prod_le_of_mvpoly_poly_lem_6
  mvpoly_poly_le_lem_272 mvpoly_poly_le_lem_182 mvpoly_poly_prod_le_lem_10 polynomial_rings_le_lem_1352)

section ConvexMeasureNs2232

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g h : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded2 g p)
    (hgh : g ≤ h) : Bounded2 h p :=
  ⟨hp.1.trans hgh, hp.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem mvpoly_poly_le_lem_90 {σ : Type} (h : ℕ) : Bounded2 h (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem mvpoly_poly_eq_lem_34 {σ : Type} (h : ℕ) : Bounded2 h (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change mvpolyPolySuppDef_48 (1 : MvPolynomial σ ℤ) ≤ 2 ^ h
  rw [mvpoly_poly_prod_le_lem_10]
  exact Nat.one_le_two_pow

private theorem mvpoly_poly_inj_le_lem_8 {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X _).le, ?_⟩
  change mvpolyPolySuppDef_48 (X i : MvPolynomial σ ℤ) ≤ 2 ^ 1
  rw [X, mvpoly_poly_supp_eq_zero_lem_6, Int.natAbs_one]
  norm_num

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

section Quotients
variable {K τ : Type} [Field K] {y : τ → K}

private theorem artin_galois_prop_lem_1126 {x : K} {g h : ℕ} (hx : QuotOfSize g y x) (hgh : g ≤ h) :
    QuotOfSize h y x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, witt_subspace_prop_of_mvpoly_poly_lem_190 ha hgh, witt_subspace_prop_of_mvpoly_poly_lem_190 hb hgh, h0, he⟩

private theorem witt_subspace_prop_of_mvpoly_poly_lem_352 {h : ℕ} {p : MvPolynomial τ ℤ} (hp : Bounded2 h p) :
    QuotOfSize h y (aeval y p) :=
  ⟨p, 1, hp, mvpoly_poly_eq_lem_34 h, by simp, by simp⟩

private theorem witt_subspace_eq_lem_1704 {h : ℕ} {x : K} (hx : QuotOfSize h y x) : QuotOfSize h y x⁻¹ := by
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hab⟩ := hx
  by_cases h0 : x = 0
  · exact ⟨0, 1, mvpoly_poly_le_lem_90 h, mvpoly_poly_eq_lem_34 h, by simp, by simp [h0]⟩
  · refine ⟨b, a, hb, ha, ?_, ?_⟩
    · rw [← hab]; exact mul_ne_zero polynomial_rings_eq_lem_496 h0
    · rw [← hab, mul_assoc, mul_inv_cancel₀ h0, mul_one]

private theorem witt_subspace_exists_lem_80 {ι : Type} [Fintype ι] {h' : ℕ} (a b : ι → MvPolynomial τ ℤ)
    (ha : ∀ l, Bounded2 h' (a l)) (hb : ∀ l, Bounded2 h' (b l)) {w : ι → K}
    (hw : ∀ l, aeval y (b l) * w l = aeval y (a l)) {h : ℕ} (p : MvPolynomial ι ℤ)
    (hp : Bounded2 h p) : ∃ q : MvPolynomial τ ℤ, Bounded2 (h + Fintype.card ι * h * h') q ∧
      aeval y q = aeval w p * aeval y (∏ l, b l ^ h) := by
  classical
  have hs : ∀ s ∈ p.support, ∀ l, s l ≤ h := fun s hs l =>
    (polynomial_rings_le_lem_1352 s l).trans ((le_totalDegree hs).trans hp.1)
  have hfac : ∀ s ∈ p.support, ∀ l, Bounded2 (h * h') (a l ^ s l * b l ^ (h - s l)) := by
    intro s mvpoly_poly_submodule_exists_lem_6 l
    have polynomial_rings_eq_lem_5442 : s l + (h - s l) = h := by have := hs s mvpoly_poly_submodule_exists_lem_6 l; omega
    refine ⟨(totalDegree_mul _ _).trans ?_, ?_⟩
    · calc (a l ^ s l).totalDegree + (b l ^ (h - s l)).totalDegree
          ≤ s l * h' + (h - s l) * h' :=
            add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (ha l).1))
              ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hb l).1))
        _ = h * h' := by rw [← add_mul, polynomial_rings_eq_lem_5442]
    · change mvpolyPolySuppDef_48 _ ≤ _
      refine (mvpoly_poly_le_lem_272 _ _).trans ?_
      calc mvpolyPolySuppDef_48 (a l ^ s l) * mvpolyPolySuppDef_48 (b l ^ (h - s l))
          ≤ (2 ^ h') ^ s l * (2 ^ h') ^ (h - s l) :=
            Nat.mul_le_mul ((mvpoly_poly_le_lem_182 _ _).trans (Nat.pow_le_pow_left (ha l).2 _))
              ((mvpoly_poly_le_lem_182 _ _).trans (Nat.pow_le_pow_left (hb l).2 _))
        _ = 2 ^ (h * h') := by rw [← pow_add, ← pow_mul, polynomial_rings_eq_lem_5442, mul_comm]
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ s ∈ p.support,
      Bounded2 (Fintype.card ι * (h * h')) (∏ l, (a l ^ s l * b l ^ (h - s l))) := by
    intro s mvpoly_poly_submodule_exists_lem_6
    refine ⟨(totalDegree_finsetProd _ _).trans ?_, ?_⟩
    · refine (Finset.sum_le_sum fun l _ => (hfac s mvpoly_poly_submodule_exists_lem_6 l).1).trans ?_
      simp
    · change mvpolyPolySuppDef_48 _ ≤ _
      refine (prod_le_of_mvpoly_poly_lem_6 _ _).trans ?_
      refine (Finset.prod_le_prod fun l _ => (hfac s mvpoly_poly_submodule_exists_lem_6 l).2).trans ?_
      rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
  refine ⟨∑ s ∈ p.support, C (p.coeff s) * ∏ l, (a l ^ s l * b l ^ (h - s l)), ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s mvpoly_poly_submodule_exists_lem_6 => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (mvpoly_poly_tot_deg_le_lem_206 s mvpoly_poly_submodule_exists_lem_6).1.trans (by rw [mul_assoc]; omega)
  · change mvpolyPolySuppDef_48 _ ≤ _
    refine (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_
    calc ∑ s ∈ p.support, mvpolyPolySuppDef_48 (C (p.coeff s) * ∏ l, (a l ^ s l * b l ^ (h - s l)))
        ≤ ∑ s ∈ p.support, (p.coeff s).natAbs * 2 ^ (Fintype.card ι * (h * h')) := by
          refine Finset.sum_le_sum fun s mvpoly_poly_submodule_exists_lem_6 => (mvpoly_poly_le_lem_272 _ _).trans ?_
          rw [C_apply, mvpoly_poly_supp_eq_zero_lem_6]
          exact Nat.mul_le_mul_left _ (mvpoly_poly_tot_deg_le_lem_206 s mvpoly_poly_submodule_exists_lem_6).2
      _ = (∑ s ∈ p.support, (p.coeff s).natAbs) * 2 ^ (Fintype.card ι * (h * h')) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ h * 2 ^ (Fintype.card ι * (h * h')) := Nat.mul_le_mul_right _ hp.2
      _ = 2 ^ (h + Fintype.card ι * h * h') := by rw [← pow_add, mul_assoc]
  · have matrix_linear_eq_of_mvpoly_poly_lem_12 : aeval w p = ∑ s ∈ p.support, algebraMap ℤ K (p.coeff s) * ∏ l, w l ^ s l := by
      rw [aeval_def]
      exact eval₂_eq' _ _ _
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun s mvpoly_poly_submodule_exists_lem_6 => ?_
    simp only [map_mul, aeval_C, map_prod, map_pow]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    have polynomial_rings_eq_lem_5442 : s l + (h - s l) = h := by have := hs s mvpoly_poly_submodule_exists_lem_6 l; omega
    rw [← hw l, show aeval y (b l) ^ h = aeval y (b l) ^ s l * aeval y (b l) ^ (h - s l) by
      rw [← pow_add, polynomial_rings_eq_lem_5442]]
    ring

private theorem card_prop_lem_90 {ι : Type} [Fintype ι] {w : ι → K} {h h' : ℕ}
    (hw : ∀ l, QuotOfSize h' y (w l)) {x : K} (hx : QuotOfSize h w x) :
    QuotOfSize (h + Fintype.card ι * h * h') y x := by
  choose a b ha hb polynomial_rings_eq_lem_496 hab using hw
  obtain ⟨p, q, hp, hq, polynomial_rings_eq_lem_1442, hpq⟩ := hx
  obtain ⟨p', hp', hpe⟩ := witt_subspace_exists_lem_80 a b ha hb hab p hp
  obtain ⟨q', hq', h_step_hyp_14030⟩ := witt_subspace_exists_lem_80 a b ha hb hab q hq
  have hB : aeval y (∏ l, b l ^ h) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => by rw [map_pow]; exact pow_ne_zero _ (polynomial_rings_eq_lem_496 l)
  refine ⟨p', q', hp', hq', by rw [h_step_hyp_14030]; exact mul_ne_zero polynomial_rings_eq_lem_1442 hB, ?_⟩
  rw [h_step_hyp_14030, hpe, ← hpq]
  ring

end Quotients

section Pair
variable (P : Pair)

private theorem witt_subspace_eq_lem_1918 (b : Fin (P.M + 1)) : QuotOfSize 1 P.x (P.x b) :=
  ⟨X b, 1, mvpoly_poly_inj_le_lem_8 b, mvpoly_poly_eq_lem_34 1, by simp, by simp⟩

private theorem witt_subspace_prop_lem_524 (j b : Fin (P.M + 1)) :
    QuotOfSize 1 P.x (P.x j / P.x b) := by
  refine ⟨X j, X b, mvpoly_poly_inj_le_lem_8 j, mvpoly_poly_inj_le_lem_8 b, by simpa using P.x_ne b, ?_⟩
  have := P.x_ne b
  rw [aeval_X, aeval_X]
  field_simp

end Pair

section WittSubspaceNs138
variable {G : ℕ → ℕ}

private theorem witt_subspace_le_lem_1080 (a b : ℕ) : (b + 2) ^ 100 ≤ coreArithmeticDef_1626 a b := by
  unfold coreArithmeticDef_1626
  have h : 100 ≤ (a + 10) ^ 2 :=
    calc 100 = 10 ^ 2 := by norm_num
      _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact (Nat.pow_le_pow_left (by omega) 100).trans (Nat.pow_le_pow_right (by omega) h)

private theorem witt_subspace_le_lem_134 (h_eq_hyp_6070 : ∀ b, (b + 2) ^ 100 ≤ G b) (b : ℕ) :
    b * b + 4 * b + 4 ≤ G b := by
  have h := (Nat.pow_le_pow_right (show 0 < b + 2 by omega) (show 2 ≤ 100 by norm_num)).trans
    (h_eq_hyp_6070 b)
  have : (b + 2) ^ 2 = b * b + 4 * b + 4 := by ring
  omega

end WittSubspaceNs138

section Sections
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem witt_subspace_prop_lem_400 (h_eq_hyp_6070 : ∀ b, (b + 2) ^ 100 ≤ G b) {g : ℕ}
    (hP : IsWittSubspaceLePred70 g P T) {m k N : ℕ} {f : Fin N → P.K} (C : WittSubspaceNs1084.CombinatoricsGraphNs30 P m k f)
    (hC : IsWittSubspaceLePred178 g C) (matrix_eq_zero_lem_168 : ∀ t a l, QuotOfSize (G g) P.x (P.matrixDetDef_90 (C.u t a l)))
    (i : Fin N) : QuotOfSize (G (G g)) P.x (f i) := by
  classical
  obtain ⟨t, ht, hst⟩ : ∃ t ∈ Finset.univ.filter (fun t => C.artin_galois_eq_lem_7100 t = 0),
      mvpolyPolyDef_1186 P 0 (C.r t * C.s t) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [C.partition 0]; exact Nat.cast_ne_zero.2 C.den_pos.ne')
  have hs : mvpolyPolyDef_1186 P (C.artin_galois_eq_lem_7100 t) (C.s t) ≠ 0 := by
    rw [(Finset.mem_filter.1 ht).2]
    unfold mvpolyPolyDef_1186 at hst ⊢
    rw [map_mul] at hst
    exact right_ne_zero_of_mul hst
  have hsq := witt_subspace_le_lem_134 h_eq_hyp_6070 g
  have hgg := Nat.zero_le (g * g)
  have h1 : 1 ≤ G g := by linarith
  have h_le_hyp_3072 : 4 * g ≤ G g := by linarith
  let W : Option (Fin (P.M + 1)) ⊕ (Fin C.sum_eq_lem_2612 × Fin m) → P.K :=
    Sum.elim (fun o => o.elim (P.x (C.artin_galois_eq_lem_7100 t)) fun j => P.x j / P.x (C.artin_galois_eq_lem_7100 t))
      fun q => P.matrixDetDef_90 (C.u t q.1 q.2)
  have hW : ∀ l, QuotOfSize (G g) P.x (W l) := by
    rintro ((_ | j) | ⟨a, l⟩)
    · exact artin_galois_prop_lem_1126 (witt_subspace_eq_lem_1918 P (C.artin_galois_eq_lem_7100 t)) h1
    · change QuotOfSize _ _ (P.x j / P.x (C.artin_galois_eq_lem_7100 t))
      exact artin_galois_prop_lem_1126 (witt_subspace_prop_lem_524 P j (C.artin_galois_eq_lem_7100 t)) h1
    · exact matrix_eq_zero_lem_168 t a l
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
  have hquot : QuotOfSize (G g) W (f i) := by
    refine ⟨_, _,
      witt_subspace_prop_of_mvpoly_poly_lem_190 (⟨IsPolyCoeffNatDegLePred6.trans (by have := hC.1; omega), val_fld_1682.trans ?_⟩ : Bounded2 (4 * g) _) h_le_hyp_3072,
      witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (Sum.inl ∘ some) (hC.2.1 t).1) (by linarith), ?_, ?_⟩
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
  have hcard : Fintype.card (Option (Fin (P.M + 1)) ⊕ (Fin C.sum_eq_lem_2612 × Fin m)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have hM := hP.1
    have hc := hC.1
    have htm : C.sum_eq_lem_2612 * m ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    linarith
  refine artin_galois_prop_lem_1126 (card_prop_lem_90 hW hquot) ?_
  have hh := h_eq_hyp_6070 (G g)
  calc G g + Fintype.card (Option (Fin (P.M + 1)) ⊕ (Fin C.sum_eq_lem_2612 × Fin m)) * G g * G g
      ≤ G g + G g * G g * G g := by gcongr
    _ ≤ (G g + 2) ^ 3 := by nlinarith
    _ ≤ (G g + 2) ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ G (G g) := hh

end Sections

theorem witt_subspace_eq_lem_1628 : IsWittSubspaceEqPred1510 := by
  classical
  intro a₀ G G' h_step_hyp_55878 h_step_hyp_10860 g P T m k N f C hf hP hD hC
  obtain ⟨⟨-, h_le_hyp_5482⟩, hG'⟩ := h_step_hyp_55878
  have h_eq_hyp_6070 : ∀ b, (b + 2) ^ 100 ≤ G b := fun b => (witt_subspace_le_lem_1080 a₀ b).trans (h_le_hyp_5482 b)
  have coreArithmeticDef_2274 : id ≤ G := fun b => by
    have := witt_subspace_le_lem_134 h_eq_hyp_6070 b
    have := Nat.zero_le (b * b)
    simp only [id]
    linarith
  have h_step_hyp_24042 : ∀ {i : ℕ}, i ≤ 9 → G^[i] g ≤ G' g := fun hi =>
    (Function.monotone_iterate_of_id_le coreArithmeticDef_2274 hi g).trans (hG' g)
  have hsq := witt_subspace_le_lem_134 h_eq_hyp_6070 g
  have hgg := Nat.le_mul_self g
  have h_step_hyp_40434 : G (G g) ≤ G' g := h_step_hyp_24042 (i := 2) (by norm_num)
  have val_fld_2938 : G g ≤ G' g := h_step_hyp_24042 (i := 1) (by norm_num)
  have h_le_hyp_13138 : g ≤ G' g := le_trans (by linarith) val_fld_2938
  have matrix_linear_le_lem_796 : 1 ≤ G' g := le_trans (by linarith) val_fld_2938
  have matrix_eq_zero_lem_168 : ∀ t a l, QuotOfSize (G g) P.x (P.matrixDetDef_90 (C.u t a l)) :=
    fun t a l => ((h_step_hyp_10860 g P T hP).2 hD).2 _ fun i => hC.2.2.2 t a l i
  have h_step_hyp_7254 : ∀ i, QuotOfSize (G (G g)) P.x (f i) := witt_subspace_prop_lem_400 h_eq_hyp_6070 hP C hC matrix_eq_zero_lem_168
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by simpa using Function.ne_iff.1 hf
  obtain ⟨j₀, prop_fld_236⟩ := P.proper
  have hcb := hC.1
  let e := (Fintype.equivFin
    {q : Fin C.convexMeasureDef_460 × Fin C.sum_eq_lem_2612 × Fin m // P.matrixDetDef_90 (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  refine ⟨_, C.den * (C.convexMeasureDef_460 * C.sum_eq_lem_2612 * 2 ^ g * 2 ^ g + 1),
    fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2, ?_, ?_, fun i => artin_galois_prop_lem_1126 (h_step_hyp_7254 i) h_step_hyp_40434,
    Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => hC.2.2.2 _ _ _ i, fun a => (e a).2, ?_⟩
  ·
    refine (Fintype.card_subtype_le _).trans ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc C.convexMeasureDef_460 * (C.sum_eq_lem_2612 * m) ≤ g * (g * g) := by gcongr <;> omega
      _ = g ^ 3 := by ring
  ·
    have hlt : g < 2 ^ g := Nat.lt_two_pow_self
    have hX1 : 1 ≤ 2 ^ g * 2 ^ g * 2 ^ g * 2 ^ g := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h5 : 5 * g + 1 ≤ G' g := le_trans (by linarith) val_fld_2938
    calc C.den * (C.convexMeasureDef_460 * C.sum_eq_lem_2612 * 2 ^ g * 2 ^ g + 1)
        ≤ 2 ^ g * (2 ^ g * 2 ^ g * 2 ^ g * 2 ^ g + 2 ^ g * 2 ^ g * 2 ^ g * 2 ^ g) := by
          gcongr <;> omega
      _ = 2 ^ (5 * g + 1) := by ring
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) h5
  ·
    intro F _ _ z hz
    have hmem : ∀ {s : ℕ} {y : P.K}, QuotOfSize s P.x y → s ≤ G' g → y ∈ z.A :=
      fun hy hs => hz _ (artin_galois_prop_lem_1126 hy hs)
    have hx : ∀ b, P.x b ∈ z.A := fun b => hmem (witt_subspace_eq_lem_1918 P b) matrix_linear_le_lem_796
    have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => hmem (witt_subspace_eq_lem_1704 (witt_subspace_eq_lem_1918 P b)) matrix_linear_le_lem_796
    have hf : ∀ i, f i ∈ z.A := fun i => hmem (h_step_hyp_7254 i) h_step_hyp_40434
    have hfi : (f i₀)⁻¹ ∈ z.A := hmem (witt_subspace_eq_lem_1704 (h_step_hyp_7254 i₀)) h_step_hyp_40434
    have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A :=
      hmem (witt_subspace_eq_lem_1704 (witt_subspace_prop_of_mvpoly_poly_lem_352 (hP.2.2.2 j₀))) h_le_hyp_13138
    have h_step_hyp_51740 : ∀ t a l, P.matrixDetDef_90 (C.u t a l) ∈ z.A := fun t a l => hmem (matrix_eq_zero_lem_168 t a l) val_fld_2938
    have hJi : ∀ t a l, (P.matrixDetDef_90 (C.u t a l))⁻¹ ∈ z.A :=
      fun t a l => hmem (witt_subspace_eq_lem_1704 (matrix_eq_zero_lem_168 t a l)) val_fld_2938
    have hum : ∀ t a l i, C.u t a l i ∈ z.A := fun t a l i => hmem (hC.2.2.2 t a l i) h_le_hyp_13138
    have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A :=
      fun t a l i => hmem (witt_subspace_eq_lem_1704 (hC.2.2.2 t a l i)) h_le_hyp_13138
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

end Arithmetic2.V.WittSubspaceNs66
