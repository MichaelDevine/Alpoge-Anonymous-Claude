module
public import Proofs.NumberField.NumberFieldPlaceMvpoly12
public import Proofs.NumberField.NumberFieldPlaceMvpolyNeZero
public import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V.AuxNs6103 aux_sym_5167.V.AuxNs6103.AuxNs377 aux_sym_5167.V.aux_sym_7037
  aux_sym_5167.V.aux_sym_7037.aux_sym_8946
open aux_sym_5167.aux_sym_10678.AuxNs6472 (mvpolyCoeffSumDef_18 le_of_mvpoly_lem_32 eq_of_mvpoly_lem_133 aux_lem_10125 sum_le_of_mvpoly_finset_lem_16 prod_le_of_mvpoly_finset_lem_3
  le_of_mvpoly_lem_131 le_of_mvpoly_lem_84 mvpoly_eq_lem_190 sum_le_lem_311)

section AuxNs6858

private theorem aux_sym_6714 {σ : Type} {g h : ℕ} {p : MvPolynomial σ ℤ} (hp : aux_sym_388 g p)
    (hgh : g ≤ h) : aux_sym_388 h p :=
  ⟨hp.1.trans hgh, hp.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem mvpoly_lem_83 {σ : Type} (h : ℕ) : aux_sym_388 h (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem aux_sym_413 {σ : Type} (h : ℕ) : aux_sym_388 h (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change mvpolyCoeffSumDef_18 (1 : MvPolynomial σ ℤ) ≤ 2 ^ h
  rw [mvpoly_eq_lem_190]
  exact Nat.one_le_two_pow

private theorem mvpoly_lem_226 {σ : Type} (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X _).le, ?_⟩
  change mvpolyCoeffSumDef_18 (X i : MvPolynomial σ ℤ) ≤ 2 ^ 1
  rw [X, aux_lem_10125, Int.natAbs_one]
  norm_num

private theorem le_of_mvpoly_lem_15 {σ τ : Type} (e : σ → τ) (p : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_18 (rename e p) ≤ mvpolyCoeffSumDef_18 p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (sum_le_of_mvpoly_finset_lem_16 _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rename_monomial, aux_lem_10125]

private theorem aux_sym_10023 {σ τ : Type} (e : σ → τ) {g : ℕ} {p : MvPolynomial σ ℤ}
    (hp : aux_sym_388 g p) : aux_sym_388 g (rename e p) :=
  ⟨(totalDegree_rename_le e p).trans hp.1, (le_of_mvpoly_lem_15 e p).trans hp.2⟩

private theorem aeval_le_of_place_mvpoly_lem_2 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    {σ : Type} (ξ : σ → F) (hξ : ∀ i, w (ξ i) ≤ 1) (p : MvPolynomial σ ℤ) :
    w (aeval ξ p) ≤ mvpolyCoeffSumDef_18 p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (w.1.sum_le _ _).trans ?_
  rw [mvpolyCoeffSumDef_18, Nat.cast_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  change w (aeval ξ (monomial s (p.coeff s))) ≤ _
  rw [aeval_monomial, map_mul, algebraMap_int_eq, eq_intCast, eq_of_place_lem_89,
    Nat.cast_natAbs, Int.cast_abs]
  have aux_sym_8200 : w (s.prod fun i k => ξ i ^ k) ≤ 1 := by
    rw [Finsupp.prod, map_prod]
    exact Finset.prod_le_one₀ (fun i _ => apply_nonneg _ _) fun i _ => by
      rw [map_pow]; exact pow_le_one₀ (apply_nonneg _ _) (hξ i)
  exact (mul_le_mul_of_nonneg_left aux_sym_8200 (abs_nonneg _)).trans (mul_one _).le

end AuxNs6858

section Quotients
variable {K τ : Type} [Field K] {y : τ → K}

private theorem aux_sym_3880 {x : K} {g h : ℕ} (hx : AuxNs6360 g y x) (hgh : g ≤ h) :
    AuxNs6360 h y x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, aux_sym_6714 ha hgh, aux_sym_6714 hb hgh, h0, he⟩

private theorem aeval_lem_77 {h : ℕ} {p : MvPolynomial τ ℤ} (hp : aux_sym_388 h p) :
    AuxNs6360 h y (aeval y p) :=
  ⟨p, 1, hp, aux_sym_413 h, by simp, by simp⟩

private theorem aux_sym_5401 {h : ℕ} {x : K} (hx : AuxNs6360 h y x) : AuxNs6360 h y x⁻¹ := by
  obtain ⟨a, b, ha, hb, aux_sym_989, hab⟩ := hx
  by_cases h0 : x = 0
  · exact ⟨0, 1, mvpoly_lem_83 h, aux_sym_413 h, by simp, by simp [h0]⟩
  · refine ⟨b, a, hb, ha, ?_, ?_⟩
    · rw [← hab]; exact mul_ne_zero aux_sym_989 h0
    · rw [← hab, mul_assoc, mul_inv_cancel₀ h0, mul_one]

private theorem aux_lem_12963 {ι : Type} [Fintype ι] {h' : ℕ} (a b : ι → MvPolynomial τ ℤ)
    (ha : ∀ l, aux_sym_388 h' (a l)) (hb : ∀ l, aux_sym_388 h' (b l)) {w : ι → K}
    (hw : ∀ l, aeval y (b l) * w l = aeval y (a l)) {h : ℕ} (p : MvPolynomial ι ℤ)
    (hp : aux_sym_388 h p) : ∃ q : MvPolynomial τ ℤ, aux_sym_388 (h + Fintype.card ι * h * h') q ∧
      aeval y q = aeval w p * aeval y (∏ l, b l ^ h) := by
  classical
  have hs : ∀ s ∈ p.support, ∀ l, s l ≤ h := fun s hs l =>
    (sum_le_lem_311 s l).trans ((le_totalDegree hs).trans hp.1)
  have hfac : ∀ s ∈ p.support, ∀ l, aux_sym_388 (h * h') (a l ^ s l * b l ^ (h - s l)) := by
    intro s aux_sym_2720 l
    have aux_sym_8119 : s l + (h - s l) = h := by have := hs s aux_sym_2720 l; omega
    refine ⟨(totalDegree_mul _ _).trans ?_, ?_⟩
    · calc (a l ^ s l).totalDegree + (b l ^ (h - s l)).totalDegree
          ≤ s l * h' + (h - s l) * h' :=
            add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (ha l).1))
              ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hb l).1))
        _ = h * h' := by rw [← add_mul, aux_sym_8119]
    · change mvpolyCoeffSumDef_18 _ ≤ _
      refine (le_of_mvpoly_lem_131 _ _).trans ?_
      calc mvpolyCoeffSumDef_18 (a l ^ s l) * mvpolyCoeffSumDef_18 (b l ^ (h - s l))
          ≤ (2 ^ h') ^ s l * (2 ^ h') ^ (h - s l) :=
            Nat.mul_le_mul ((le_of_mvpoly_lem_84 _ _).trans (Nat.pow_le_pow_left (ha l).2 _))
              ((le_of_mvpoly_lem_84 _ _).trans (Nat.pow_le_pow_left (hb l).2 _))
        _ = 2 ^ (h * h') := by rw [← pow_add, ← pow_mul, aux_sym_8119, mul_comm]
  have aux_sym_8200 : ∀ s ∈ p.support,
      aux_sym_388 (Fintype.card ι * (h * h')) (∏ l, (a l ^ s l * b l ^ (h - s l))) := by
    intro s aux_sym_2720
    refine ⟨(totalDegree_finsetProd _ _).trans ?_, ?_⟩
    · refine (Finset.sum_le_sum fun l _ => (hfac s aux_sym_2720 l).1).trans ?_
      simp
    · change mvpolyCoeffSumDef_18 _ ≤ _
      refine (prod_le_of_mvpoly_finset_lem_3 _ _).trans ?_
      refine (Finset.prod_le_prod fun l _ => (hfac s aux_sym_2720 l).2).trans ?_
      rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
  refine ⟨∑ s ∈ p.support, C (p.coeff s) * ∏ l, (a l ^ s l * b l ^ (h - s l)), ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s aux_sym_2720 => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (aux_sym_8200 s aux_sym_2720).1.trans (by rw [mul_assoc]; omega)
  · change mvpolyCoeffSumDef_18 _ ≤ _
    refine (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_
    calc ∑ s ∈ p.support, mvpolyCoeffSumDef_18 (C (p.coeff s) * ∏ l, (a l ^ s l * b l ^ (h - s l)))
        ≤ ∑ s ∈ p.support, (p.coeff s).natAbs * 2 ^ (Fintype.card ι * (h * h')) := by
          refine Finset.sum_le_sum fun s aux_sym_2720 => (le_of_mvpoly_lem_131 _ _).trans ?_
          rw [C_apply, aux_lem_10125]
          exact Nat.mul_le_mul_left _ (aux_sym_8200 s aux_sym_2720).2
      _ = (∑ s ∈ p.support, (p.coeff s).natAbs) * 2 ^ (Fintype.card ι * (h * h')) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ h * 2 ^ (Fintype.card ι * (h * h')) := Nat.mul_le_mul_right _ hp.2
      _ = 2 ^ (h + Fintype.card ι * h * h') := by rw [← pow_add, mul_assoc]
  · have aux_sym_398 : aeval w p = ∑ s ∈ p.support, algebraMap ℤ K (p.coeff s) * ∏ l, w l ^ s l := by
      rw [aeval_def]
      exact eval₂_eq' _ _ _
    rw [aux_sym_398, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun s aux_sym_2720 => ?_
    simp only [map_mul, aeval_C, map_prod, map_pow]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    have aux_sym_8119 : s l + (h - s l) = h := by have := hs s aux_sym_2720 l; omega
    rw [← hw l, show aeval y (b l) ^ h = aeval y (b l) ^ s l * aeval y (b l) ^ (h - s l) by
      rw [← pow_add, aux_sym_8119]]
    ring

private theorem aux_lem_31054 {ι : Type} [Fintype ι] {w : ι → K} {h h' : ℕ}
    (hw : ∀ l, AuxNs6360 h' y (w l)) {x : K} (hx : AuxNs6360 h w x) :
    AuxNs6360 (h + Fintype.card ι * h * h') y x := by
  choose a b ha hb aux_sym_989 hab using hw
  obtain ⟨p, q, hp, hq, aux_sym_2439, hpq⟩ := hx
  obtain ⟨p', hp', hpe⟩ := aux_lem_12963 a b ha hb hab p hp
  obtain ⟨q', hq', h_step_12378⟩ := aux_lem_12963 a b ha hb hab q hq
  have hB : aeval y (∏ l, b l ^ h) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => by rw [map_pow]; exact pow_ne_zero _ (aux_sym_989 l)
  refine ⟨p', q', hp', hq', by rw [h_step_12378]; exact mul_ne_zero aux_sym_2439 hB, ?_⟩
  rw [h_step_12378, hpe, ← hpq]
  ring

end Quotients

section Pair
variable (P : Pair)

private theorem aux_lem_17901 (b : Fin (P.M + 1)) : AuxNs6360 1 P.x (P.x b) :=
  ⟨X b, 1, mvpoly_lem_226 b, aux_sym_413 1, by simp, by simp⟩

private theorem aux_lem_17348 (j b : Fin (P.M + 1)) :
    AuxNs6360 1 P.x (P.x j / P.x b) := by
  refine ⟨X j, X b, mvpoly_lem_226 j, mvpoly_lem_226 b, by simpa using P.x_ne b, ?_⟩
  have := P.x_ne b
  rw [aeval_X, aeval_X]
  field_simp

end Pair

section AuxNs896
variable {G : ℕ → ℕ}

private theorem aux_le_lem_8688 (a b : ℕ) : (b + 2) ^ 100 ≤ aux_sym_6031 a b := by
  unfold aux_sym_6031
  have h : 100 ≤ (a + 10) ^ 2 :=
    calc 100 = 10 ^ 2 := by norm_num
      _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact (Nat.pow_le_pow_left (by omega) 100).trans (Nat.pow_le_pow_right (by omega) h)

private theorem aux_le_lem_1183 (h_step_34892 : ∀ b, (b + 2) ^ 100 ≤ G b) (b : ℕ) :
    b * b + 4 * b + 4 ≤ G b := by
  have h := (Nat.pow_le_pow_right (show 0 < b + 2 by omega) (show 2 ≤ 100 by norm_num)).trans
    (h_step_34892 b)
  have : (b + 2) ^ 2 = b * b + 4 * b + 4 := by ring
  omega

end AuxNs896

section Sections
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem aux_lem_13413 (h_step_34892 : ∀ b, (b + 2) ^ 100 ≤ G b) {g : ℕ}
    (hP : auxDef_4018 g P T) {m k N : ℕ} {f : Fin N → P.K} (C : AuxNs6103.aux_sym_280 P m k f)
    (hC : auxDef_12278 g C) (aux_sym_5952 : ∀ t a l, AuxNs6360 (G g) P.x (P.aux_sym_10671 (C.u t a l)))
    (i : Fin N) : AuxNs6360 (G (G g)) P.x (f i) := by
  classical
  obtain ⟨t, ht, hst⟩ : ∃ t ∈ Finset.univ.filter (fun t => C.aux_sym_7565 t = 0),
      aux_decl_909 P 0 (C.r t * C.s t) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [C.partition 0]; exact Nat.cast_ne_zero.2 C.den_pos.ne')
  have hs : aux_decl_909 P (C.aux_sym_7565 t) (C.s t) ≠ 0 := by
    rw [(Finset.mem_filter.1 ht).2]
    unfold aux_decl_909 at hst ⊢
    rw [map_mul] at hst
    exact right_ne_zero_of_mul hst
  have hsq := aux_le_lem_1183 h_step_34892 g
  have hgg := Nat.zero_le (g * g)
  have h1 : 1 ≤ G g := by linarith
  have h_step_11332 : 4 * g ≤ G g := by linarith
  let W : Option (Fin (P.M + 1)) ⊕ (Fin C.aux_sym_10853 × Fin m) → P.K :=
    Sum.elim (fun o => o.elim (P.x (C.aux_sym_7565 t)) fun j => P.x j / P.x (C.aux_sym_7565 t))
      fun q => P.aux_sym_10671 (C.u t q.1 q.2)
  have hW : ∀ l, AuxNs6360 (G g) P.x (W l) := by
    rintro ((_ | j) | ⟨a, l⟩)
    · exact aux_sym_3880 (aux_lem_17901 P (C.aux_sym_7565 t)) h1
    · change AuxNs6360 _ _ (P.x j / P.x (C.aux_sym_7565 t))
      exact aux_sym_3880 (aux_lem_17348 P j (C.aux_sym_7565 t)) h1
    · exact aux_sym_5952 t a l
  have hX : ∀ q,
      mvpolyCoeffSumDef_18 (X q : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.aux_sym_10853 × Fin m)) ℤ) = 1 :=
    fun q => by rw [X, aux_lem_10125, Int.natAbs_one]
  have aux_sym_8921 : (X (Sum.inl none) ^ k * ∑ a, rename (Sum.inl ∘ some) (C.c t i a) *
      ∏ l, (X (Sum.inr (a, l)) : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.aux_sym_10853 × Fin m)) ℤ)
        ).totalDegree ≤ k + (g + m) := by
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
    · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
      refine (totalDegree_mul _ _).trans (add_le_add
        ((totalDegree_rename_le _ _).trans (hC.2.2.1 t i a).1) ?_)
      refine (totalDegree_finsetProd _ _).trans ?_
      simp [totalDegree_X]
  have aux_sym_2961 : mvpolyCoeffSumDef_18 (X (Sum.inl none) ^ k * ∑ a, rename (Sum.inl ∘ some) (C.c t i a) *
      ∏ l, (X (Sum.inr (a, l)) : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.aux_sym_10853 × Fin m)) ℤ))
        ≤ C.aux_sym_10853 * 2 ^ g := by
    refine (le_of_mvpoly_lem_131 _ _).trans ?_
    refine (Nat.mul_le_mul ((le_of_mvpoly_lem_84 _ _).trans (by rw [hX, one_pow]))
      ((sum_le_of_mvpoly_finset_lem_16 _ _).trans (Finset.sum_le_sum (g := fun _ => 2 ^ g) fun a _ => ?_))).trans
      (by simp)
    refine (le_of_mvpoly_lem_131 _ _).trans ?_
    refine (Nat.mul_le_mul ((le_of_mvpoly_lem_15 _ _).trans (hC.2.2.1 t i a).2)
      ((prod_le_of_mvpoly_finset_lem_3 _ _).trans (Finset.prod_le_one fun l _ => (hX _).le))).trans (mul_one _).le
  have h_step_8076 : C.aux_sym_10853 ≤ 2 ^ g :=
    (show C.aux_sym_10853 ≤ g by have := hC.1; omega).trans Nat.lt_two_pow_self.le
  have hquot : AuxNs6360 (G g) W (f i) := by
    refine ⟨_, _,
      aux_sym_6714 (⟨aux_sym_8921.trans (by have := hC.1; omega), aux_sym_2961.trans ?_⟩ : aux_sym_388 (4 * g) _) h_step_11332,
      aux_sym_6714 (aux_sym_10023 (Sum.inl ∘ some) (hC.2.1 t).1) (by linarith), ?_, ?_⟩
    · calc C.aux_sym_10853 * 2 ^ g ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ h_step_8076
        _ = 2 ^ (2 * g) := by ring
        _ ≤ 2 ^ (4 * g) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · rwa [aeval_rename]
    · have he := C.expand t i
      unfold aux_decl_909 at he
      simp only [map_mul, map_pow, map_sum, map_prod, aeval_X, aeval_rename]
      change aeval (fun j => P.x j / P.x (C.aux_sym_7565 t)) (C.s t) * f i =
        P.x (C.aux_sym_7565 t) ^ k * ∑ a, aeval (fun j => P.x j / P.x (C.aux_sym_7565 t)) (C.c t i a) *
          ∏ l, P.aux_sym_10671 (C.u t a l)
      rw [← he]
      have := pow_ne_zero k (P.x_ne (C.aux_sym_7565 t))
      field_simp
  have hcard : Fintype.card (Option (Fin (P.M + 1)) ⊕ (Fin C.aux_sym_10853 × Fin m)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have hM := hP.1
    have hc := hC.1
    have htm : C.aux_sym_10853 * m ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    linarith
  refine aux_sym_3880 (aux_lem_31054 hW hquot) ?_
  have hh := h_step_34892 (G g)
  calc G g + Fintype.card (Option (Fin (P.M + 1)) ⊕ (Fin C.aux_sym_10853 × Fin m)) * G g * G g
      ≤ G g + G g * G g * G g := by gcongr
    _ ≤ (G g + 2) ^ 3 := by nlinarith
    _ ≤ (G g + 2) ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ G (G g) := hh

end Sections

theorem aux_lem_15262 : auxDef_13379 := by
  classical
  intro a₀ G G' h_step_49494 h_step_9538 g P T m k N f C hf hP hD hC
  obtain ⟨⟨-, h_step_19720⟩, hG'⟩ := h_step_49494
  have h_step_34892 : ∀ b, (b + 2) ^ 100 ≤ G b := fun b => (aux_le_lem_8688 a₀ b).trans (h_step_19720 b)
  have aux_sym_8526 : id ≤ G := fun b => by
    have := aux_le_lem_1183 h_step_34892 b
    have := Nat.zero_le (b * b)
    simp only [id]
    linarith
  have h_step_21305 : ∀ {i : ℕ}, i ≤ 9 → G^[i] g ≤ G' g := fun hi =>
    (Function.monotone_iterate_of_id_le aux_sym_8526 hi g).trans (hG' g)
  have hsq := aux_le_lem_1183 h_step_34892 g
  have hgg := Nat.le_mul_self g
  have h_step_35702 : G (G g) ≤ G' g := h_step_21305 (i := 2) (by norm_num)
  have aux_sym_4939 : G g ≤ G' g := h_step_21305 (i := 1) (by norm_num)
  have h_step_47354 : g ≤ G' g := le_trans (by linarith) aux_sym_4939
  have aux_sym_3753 : 1 ≤ G' g := le_trans (by linarith) aux_sym_4939
  have aux_sym_5952 : ∀ t a l, AuxNs6360 (G g) P.x (P.aux_sym_10671 (C.u t a l)) :=
    fun t a l => ((h_step_9538 g P T hP).2 hD).2 _ fun i => hC.2.2.2 t a l i
  have h_step_6366 : ∀ i, AuxNs6360 (G (G g)) P.x (f i) := aux_lem_13413 h_step_34892 hP C hC aux_sym_5952
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by simpa using Function.ne_iff.1 hf
  obtain ⟨j₀, aux_sym_1391⟩ := P.proper
  have hcb := hC.1
  let e := (Fintype.equivFin
    {q : Fin C.aux_sym_5798 × Fin C.aux_sym_10853 × Fin m // P.aux_sym_10671 (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  refine ⟨_, C.den * (C.aux_sym_5798 * C.aux_sym_10853 * 2 ^ g * 2 ^ g + 1),
    fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2, ?_, ?_, fun i => aux_sym_3880 (h_step_6366 i) h_step_35702,
    Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => hC.2.2.2 _ _ _ i, fun a => (e a).2, ?_⟩
  ·
    refine (Fintype.card_subtype_le _).trans ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc C.aux_sym_5798 * (C.aux_sym_10853 * m) ≤ g * (g * g) := by gcongr <;> omega
      _ = g ^ 3 := by ring
  ·
    have hlt : g < 2 ^ g := Nat.lt_two_pow_self
    have hX1 : 1 ≤ 2 ^ g * 2 ^ g * 2 ^ g * 2 ^ g := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h5 : 5 * g + 1 ≤ G' g := le_trans (by linarith) aux_sym_4939
    calc C.den * (C.aux_sym_5798 * C.aux_sym_10853 * 2 ^ g * 2 ^ g + 1)
        ≤ 2 ^ g * (2 ^ g * 2 ^ g * 2 ^ g * 2 ^ g + 2 ^ g * 2 ^ g * 2 ^ g * 2 ^ g) := by
          gcongr <;> omega
      _ = 2 ^ (5 * g + 1) := by ring
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) h5
  ·
    intro F _ _ z hz
    have hmem : ∀ {s : ℕ} {y : P.K}, AuxNs6360 s P.x y → s ≤ G' g → y ∈ z.A :=
      fun hy hs => hz _ (aux_sym_3880 hy hs)
    have hx : ∀ b, P.x b ∈ z.A := fun b => hmem (aux_lem_17901 P b) aux_sym_3753
    have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => hmem (aux_sym_5401 (aux_lem_17901 P b)) aux_sym_3753
    have hf : ∀ i, f i ∈ z.A := fun i => hmem (h_step_6366 i) h_step_35702
    have hfi : (f i₀)⁻¹ ∈ z.A := hmem (aux_sym_5401 (h_step_6366 i₀)) h_step_35702
    have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A :=
      hmem (aux_sym_5401 (aeval_lem_77 (hP.2.2.2 j₀))) h_step_47354
    have h_step_45809 : ∀ t a l, P.aux_sym_10671 (C.u t a l) ∈ z.A := fun t a l => hmem (aux_sym_5952 t a l) aux_sym_4939
    have hJi : ∀ t a l, (P.aux_sym_10671 (C.u t a l))⁻¹ ∈ z.A :=
      fun t a l => hmem (aux_sym_5401 (aux_sym_5952 t a l)) aux_sym_4939
    have hum : ∀ t a l i, C.u t a l i ∈ z.A := fun t a l i => hmem (hC.2.2.2 t a l i) h_step_47354
    have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A :=
      fun t a l i => hmem (aux_sym_5401 (hC.2.2.2 t a l i)) h_step_47354
    have hy : z.val (f i₀) ≠ 0 := (aux_sym_63 z (hf i₀) hfi hi₀).2
    choose aux_sym_410 aux_sym_624 aux_sym_3576 hbF huF using fun w : FinitePlace F =>
      i_sup_prod_ne_zero_of_place_lem_2 P C z hx hxi hf h_step_45809 hum hui hy
        (R := C.den * (C.aux_sym_5798 * C.aux_sym_10853 * 2 ^ g * 2 ^ g + 1)) (Dvd.intro _ rfl) w
    choose aux_sym_2576 aI h_step_13974 h_step_32617 using fun w : InfinitePlace F =>
      i_sup_prod_ne_zero_of_place_lem P C z hx hxi hf h_step_45809 hy
        (R := C.den * (C.aux_sym_5798 * C.aux_sym_10853 * 2 ^ g * 2 ^ g + 1))
        (Lr := 2 ^ g) (aux_sym_9593 := 2 ^ g) w
        (fun t ξ hξ => (aeval_le_of_place_mvpoly_lem_2 w ξ hξ _).trans (Nat.cast_le.2 (hC.2.1 t).2.2))
        (fun t i a ξ hξ =>
          (aeval_le_of_place_mvpoly_lem_2 w ξ hξ _).trans (Nat.cast_le.2 (hC.2.2.1 t i a).2))
        (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ C.den_pos))
    refine ⟨fun h => hy (congrFun h i₀), fun a => (aux_sym_63 z (h_step_45809 _ _ _) (hJi _ _ _) (e a).2).2,
      fun a i => (aux_sym_63 z (hum _ _ _ _) (hui _ _ _ _) (C.unit _ _ _ i).1).2, ⟨j₀, ?_⟩,
      fun l w => e.symm ⟨(aux_sym_2576 w, aI w, l), h_step_13974 w l⟩, fun l w => e.symm ⟨(aux_sym_410 w, aux_sym_624 w, l), aux_sym_3576 w l⟩,
      ?_, ?_, ?_⟩
    · rw [← (aux_sym_10227 z P.x hx (P.g j₀)).2]
      exact (aux_sym_63 z (aux_sym_10227 z P.x hx (P.g j₀)).1 hgi aux_sym_1391).2
    · intro w i
      simpa only [Equiv.apply_symm_apply] using h_step_32617 w i
    · intro w i
      simpa only [Equiv.apply_symm_apply] using hbF w i
    · intro w hR hM l i
      simpa only [Equiv.apply_symm_apply] using huF w hR hM l i

end aux_sym_5167.V.AuxNs391
