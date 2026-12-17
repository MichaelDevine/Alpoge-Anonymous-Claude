module
public import Proofs.NumberField.NumberFieldPlaceMvpoly14
public import Proofs.NumberField.NumberFieldPlaceMvpolyNeZero
public import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.aux_sym_8946
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V.AuxNs6103 aux_sym_5167.V.AuxNs6103.AuxNs377 aux_sym_5167.V.aux_sym_7037.Field
open aux_sym_5167.aux_sym_10678.AuxNs6472 (mvpolyCoeffSumDef_18 le_of_mvpoly_lem_32 eq_of_mvpoly_lem_133 aux_lem_10125 sum_le_of_mvpoly_finset_lem_16 prod_le_of_mvpoly_finset_lem_3
  le_of_mvpoly_lem_131 le_of_mvpoly_lem_84 mvpoly_eq_lem_190)

section AuxNs896
variable {G : ℕ → ℕ}

private theorem aux_sym_5016 (hG : aux_sym_8606 G) (b : ℕ) : 4 * b + 4 ≤ G b ∧ 2 ^ b ≤ G b ∧ 3 ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ b ≤ (b + 2) ^ (b + 2) :=
    (Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h4 : 4 * b + 4 ≤ G b := le_trans (by nlinarith) (h2.trans (hG.2 b))
  exact ⟨h4, h3.trans (hG.2 b), by omega⟩

private theorem aux_le_lem_1179 (hG : aux_sym_8606 G) : id ≤ G := fun b => by
  have := (aux_sym_5016 hG b).1
  simp only [id]
  omega

private theorem aux_le_lem_5421 (hG : aux_sym_8606 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (aux_le_lem_1179 hG) hij b

private theorem aux_le_lem_8229 (hG : aux_sym_8606 G) {b : ℕ} (hb : 1 ≤ b) : 100 * G b ^ 5 ≤ G (G b) := by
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

end AuxNs896

section AuxNs6858

private theorem aux_sym_6714 {σ : Type} {g h : ℕ} {p : MvPolynomial σ ℤ} (hp : aux_sym_388 g p)
    (hgh : g ≤ h) : aux_sym_388 h p :=
  ⟨hp.1.trans hgh, hp.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ}
    (hx : aux_sym_9536 g y x) (hgh : g ≤ h) : aux_sym_9536 h y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, aux_sym_6714 hb hgh, he⟩

private theorem aux_lem_23777 {τ K : Type} [CommRing K] [Nontrivial K] (y : τ → K) {x : K}
    {c : ℤ} (hc : c.natAbs ≤ 1) (hx : x = c) : aux_sym_9536 1 y x := by
  refine ⟨X none - C c, fun h => ?_, ⟨?_, ?_⟩, by simp [hx]⟩
  · have := congrArg totalDegree (sub_eq_zero.1 h)
    rw [totalDegree_X, totalDegree_C] at this
    exact one_ne_zero this
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_X _).le
    · rw [totalDegree_C]; exact Nat.zero_le _
  · change mvpolyCoeffSumDef_18 (X none - C c) ≤ 2 ^ 1
    rw [sub_eq_add_neg]
    refine (le_of_mvpoly_lem_32 _ _).trans ?_
    rw [eq_of_mvpoly_lem_133, X, C_apply, aux_lem_10125, aux_lem_10125]
    simp only [Int.natAbs_one]
    omega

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

section Laws
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private def auxDef_3148 (P : Pair) (T : Fin P.n → Fin (P.M + 1))
    (hT : AlgebraicIndependent ℚ (P.x ∘ T)) : AuxNs1828 where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := hT

private theorem aux_lem_26811 (hL : AuxNs32.AuxNs263 G) (hT : AlgebraicIndependent ℚ (P.x ∘ T)) {h : ℕ}
    {a : P.K} (ha : aux_sym_9536 h (P.x ∘ T) a) : aux_sym_9536 (G h) (P.x ∘ T) a⁻¹ :=
  (hL.1 (auxDef_3148 P T hT) h a a ha ha).2.2.2.1

private theorem aux_lem_4335 (hL : AuxNs32.AuxNs263 G) (hT : AlgebraicIndependent ℚ (P.x ∘ T)) {h : ℕ}
    {a b : P.K} (ha : aux_sym_9536 h (P.x ∘ T) a) (hb : aux_sym_9536 h (P.x ∘ T) b) :
    aux_sym_9536 (G h) (P.x ∘ T) (a * b) :=
  (hL.1 (auxDef_3148 P T hT) h a b ha hb).2.1

private theorem aux_lem_13479 (hL : AuxNs32.AuxNs263 G) (hT : AlgebraicIndependent ℚ (P.x ∘ T))
    {h : ℕ} {ι : Type} {w : ι → P.K} {x : P.K} (hw : ∀ l, aux_sym_9536 h (P.x ∘ T) (w l))
    (hx : AuxNs6360 h w x) : aux_sym_9536 (G h) (P.x ∘ T) x :=
  (hL.2.1 (auxDef_3148 P T hT) h ι).1 w x hw hx

private theorem aux_le_lem_110 {g : ℕ} (hP : auxDef_4018 g P T) : P.n ≤ g + 1 := by
  have h := Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  simp only [Fintype.card_fin] at h
  have := hP.1
  omega

private theorem aux_lem_18224 (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) {g : ℕ}
    (hP : auxDef_4018 g P T) (hD : auxDef_5423 P T) (v : Fin P.n → P.K)
    (aux_sym_6589 : ∀ i, aux_sym_9536 (G g) (P.x ∘ T) (v i)) :
    aux_sym_9536 (G^[4] g) (P.x ∘ T) (P.aux_sym_10671 v) := by
  have hn : P.n ≤ G g := (aux_le_lem_110 hP).trans (by have := (aux_sym_5016 hG g).1; omega)
  have aux_sym_2511 : ∀ i j, aux_sym_9536 (G (G g)) (P.x ∘ T) (P.aux_sym_1508 j (v i)) := fun i j => by
    refine hL.2.2.2.2.2.2.2.1 (auxDef_3148 P T hP.2.1) (G g) (P.aux_sym_1508 j) (v i)
      ⟨(Fintype.card_fin P.n).trans_le hn, (Fintype.card_fin P.n).trans_le hn, fun l => ?_⟩ (aux_sym_6589 i)
    refine aux_sym_10705 (aux_lem_23777 _ (c := if (show Fin P.n from l) = j then 1 else 0)
      (by split_ifs <;> simp) ?_) (by have := (aux_sym_5016 hG g).2.2; omega)
    change P.aux_sym_1508 j (P.x (T l)) = _
    rw [hD l j]
    split_ifs <;> simp <;> rfl
  have h_step_1308 : ∀ i j, aux_sym_9536 (G (G (G g))) (P.x ∘ T)
      (Matrix.of (fun i j => P.aux_sym_1508 j (v i) / v i) i j) := fun i j => by
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact aux_lem_4335 hL hP.2.1 (aux_sym_2511 i j) (aux_lem_26811 hL hP.2.1 (aux_sym_6589 i))
  exact (hL.2.1 (auxDef_3148 P T hP.2.1) (G (G (G g))) (Fin P.n)).2 _
    (by simpa using hn.trans (aux_le_lem_5421 hG (show 1 ≤ 3 by norm_num) g)) h_step_1308

private theorem aux_lem_25087 (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) {g : ℕ}
    (hP : auxDef_4018 g P T) (hD : auxDef_5423 P T) {m k N : ℕ} {f : Fin N → P.K}
    (C : AuxNs6103.aux_sym_280 P m k f) (hC : auxDef_12278 g C) (i : Fin N) :
    aux_sym_9536 (G^[5] g) (P.x ∘ T) (f i) := by
  classical
  have hT := hP.2.1
  obtain ⟨t, ht, hst⟩ : ∃ t ∈ Finset.univ.filter (fun t => C.aux_sym_7565 t = 0),
      aux_decl_909 P 0 (C.r t * C.s t) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [C.partition 0]; exact Nat.cast_ne_zero.2 C.den_pos.ne')
  have hs : aux_decl_909 P (C.aux_sym_7565 t) (C.s t) ≠ 0 := by
    rw [(Finset.mem_filter.1 ht).2]
    unfold aux_decl_909 at hst ⊢
    rw [map_mul] at hst
    exact right_ne_zero_of_mul hst
  have aux_sym_4670 : G g ≤ G^[4] g := aux_le_lem_5421 hG (show 1 ≤ 4 by norm_num) g
  have h_step_28395 : g ≤ G^[4] g := (aux_le_lem_1179 hG g).trans aux_sym_4670
  have h_step_11332 : 4 * g ≤ G^[4] g := (by have := (aux_sym_5016 hG g).1; omega : 4 * g ≤ G g).trans aux_sym_4670
  let W : Option (Fin (P.M + 1)) ⊕ (Fin C.aux_sym_10853 × Fin m) → P.K :=
    Sum.elim (fun o => o.elim (P.x (C.aux_sym_7565 t)) fun j => P.x j / P.x (C.aux_sym_7565 t))
      fun q => P.aux_sym_10671 (C.u t q.1 q.2)
  have hW : ∀ l, aux_sym_9536 (G^[4] g) (P.x ∘ T) (W l) := by
    rintro ((_ | j) | ⟨a, l⟩)
    · exact aux_sym_10705 (hP.2.2.1 (C.aux_sym_7565 t)) h_step_28395
    · change aux_sym_9536 _ _ (P.x j / P.x (C.aux_sym_7565 t))
      rw [div_eq_mul_inv]
      exact aux_sym_10705 (aux_lem_4335 hL hT (aux_sym_10705 (hP.2.2.1 j) (aux_le_lem_1179 hG g))
        (aux_lem_26811 hL hT (hP.2.2.1 (C.aux_sym_7565 t))))
        (aux_le_lem_5421 hG (show 2 ≤ 4 by norm_num) g)
    · exact aux_lem_18224 hG hL hP hD _ fun i =>
        aux_lem_13479 hL hT hP.2.2.1 (hC.2.2.2 t a l i)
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
  refine Function.iterate_succ_apply' G 4 g ▸ aux_lem_13479 hL hT hW ⟨_, _,
    aux_sym_6714 (⟨aux_sym_8921.trans (by have := hC.1; omega), aux_sym_2961.trans ?_⟩ : aux_sym_388 (4 * g) _) h_step_11332,
    aux_sym_6714 (aux_sym_10023 (Sum.inl ∘ some) (hC.2.1 t).1) h_step_28395, ?_, ?_⟩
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

end Laws

theorem aux_lem_18079 : auxDef_11587 := by
  classical
  intro G G' h_step_51950 hL g P T m k N f C hf hP hD hC
  have hG := h_step_51950.1
  have hT := hP.2.1
  have h_step_21305 : ∀ {i x}, i ≤ 99 → aux_sym_9536 (G^[i] g) (P.x ∘ T) x → aux_sym_9536 (G' g) (P.x ∘ T) x :=
    fun hi hx => aux_sym_10705 hx ((aux_le_lem_5421 hG hi g).trans (h_step_51950.2 g))
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by simpa using Function.ne_iff.1 hf
  obtain ⟨j₀, aux_sym_1391⟩ := P.proper
  have hu : ∀ t a l i, aux_sym_9536 (G g) (P.x ∘ T) (C.u t a l i) :=
    fun t a l i => aux_lem_13479 hL hT hP.2.2.1 (hC.2.2.2 t a l i)
  have aux_sym_5952 : ∀ t a l, aux_sym_9536 (G^[4] g) (P.x ∘ T) (P.aux_sym_10671 (C.u t a l)) :=
    fun t a l => aux_lem_18224 hG hL hP hD _ (hu t a l)
  set a := G g with ha
  have hga : 4 * g + 4 ≤ a := (aux_sym_5016 hG g).1
  have h_step_30231 : 2 ^ g ≤ a := (aux_sym_5016 hG g).2.1
  have aux_sym_4153 : 1 ≤ a := by omega
  have hcb := hC.1
  have hpb := hP.1
  have hna : P.n ≤ a := (aux_le_lem_110 hP).trans (by omega)
  have hgg : 100 * a ^ 5 ≤ G' g :=
    (aux_le_lem_8229 hG (by have := C.den_pos; omega)).trans
      ((aux_le_lem_5421 hG (show 2 ≤ 99 by norm_num) g).trans (h_step_51950.2 g))
  have h_step_8262 : a ≤ a ^ 5 := le_self_pow₀ aux_sym_4153 (by norm_num)
  have h_step_18467 : a ^ 3 ≤ a ^ 5 := Nat.pow_le_pow_right aux_sym_4153 (by norm_num)
  have h_step_13364 : a ^ 4 ≤ a ^ 5 := Nat.pow_le_pow_right aux_sym_4153 (by norm_num)
  let e := (Fintype.equivFin
    {q : Fin C.aux_sym_5798 × Fin C.aux_sym_10853 × Fin m // P.aux_sym_10671 (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  let gen : (Fin (P.M + 1) ⊕ Fin (P.M + 1)) ⊕ (Fin N ⊕ Bool) ⊕
      ((Fin C.aux_sym_5798 × Fin C.aux_sym_10853 × Fin m) ⊕ (Fin C.aux_sym_5798 × Fin C.aux_sym_10853 × Fin m)) ⊕
      ((Fin C.aux_sym_5798 × Fin C.aux_sym_10853 × Fin m × Fin P.n) ⊕
        (Fin C.aux_sym_5798 × Fin C.aux_sym_10853 × Fin m × Fin P.n)) → P.K :=
    Sum.elim (Sum.elim P.x fun b => (P.x b)⁻¹) <|
      Sum.elim (Sum.elim f fun c => bif c then (f i₀)⁻¹ else (aeval P.x (P.g j₀))⁻¹) <|
        Sum.elim
          (Sum.elim (fun q => P.aux_sym_10671 (C.u q.1 q.2.1 q.2.2))
            fun q => (P.aux_sym_10671 (C.u q.1 q.2.1 q.2.2))⁻¹)
          (Sum.elim (fun q => C.u q.1 q.2.1 q.2.2.1 q.2.2.2)
            fun q => (C.u q.1 q.2.1 q.2.2.1 q.2.2.2)⁻¹)
  refine ⟨_, C.den * (C.aux_sym_5798 * C.aux_sym_10853 * 2 ^ g * 2 ^ g + 1),
    fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2, Finset.univ.image gen, ?_, ⟨?_, ?_⟩,
    fun i => Finset.mem_image.2 ⟨.inr (.inl (.inl i)), Finset.mem_univ _, rfl⟩,
    Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => hC.2.2.2 _ _ _ i, fun a => (e a).2, ?_⟩
  ·
    have hn : Fintype.card {q : Fin C.aux_sym_5798 × Fin C.aux_sym_10853 × Fin m //
        P.aux_sym_10671 (C.u q.1 q.2.1 q.2.2) ≠ 0} ≤ a * (a * a) := by
      refine (Fintype.card_subtype_le _).trans ?_
      simp only [Fintype.card_prod, Fintype.card_fin]
      gcongr <;> omega
    have hR : C.den * (C.aux_sym_5798 * C.aux_sym_10853 * 2 ^ g * 2 ^ g + 1) ≤ a * (a * a * a * a + 1) := by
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
    · exact h_step_21305 (i := 0) (by norm_num) (hP.2.2.1 b)
    · exact h_step_21305 (i := 1) (by norm_num) (aux_lem_26811 hL hT (hP.2.2.1 b))
    · exact h_step_21305 (by norm_num) (aux_lem_25087 hG hL hP hD C hC i)
    · refine h_step_21305 (i := 2) (by norm_num) (aux_lem_26811 hL hT (aux_lem_13479 hL hT hP.2.2.1
        ⟨P.g j₀, 1, hP.2.2.2 j₀, ⟨by simp, ?_⟩, by simp, by simp⟩))
      change mvpolyCoeffSumDef_18 (1 : MvPolynomial (Fin (P.M + 1)) ℤ) ≤ 2 ^ g
      rw [mvpoly_eq_lem_190]
      exact Nat.one_le_two_pow
    · exact h_step_21305 (i := 6) (by norm_num)
        (aux_lem_26811 hL hT (aux_lem_25087 hG hL hP hD C hC i₀))
    · exact h_step_21305 (by norm_num) (aux_sym_5952 _ _ _)
    · exact h_step_21305 (i := 5) (by norm_num) (aux_lem_26811 hL hT (aux_sym_5952 _ _ _))
    · exact h_step_21305 (i := 1) (by norm_num) (hu _ _ _ _)
    · exact h_step_21305 (i := 2) (by norm_num) (aux_lem_26811 hL hT (hu _ _ _ _))
  ·
    intro F _ _ z h_step_51082
    have mem : ∀ q, gen q ∈ z.A := fun q => h_step_51082 _ (Finset.mem_image_of_mem gen (Finset.mem_univ q))
    have hx : ∀ b, P.x b ∈ z.A := fun b => mem (.inl (.inl b))
    have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => mem (.inl (.inr b))
    have hf : ∀ i, f i ∈ z.A := fun i => mem (.inr (.inl (.inl i)))
    have hfi : (f i₀)⁻¹ ∈ z.A := mem (.inr (.inl (.inr true)))
    have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A := mem (.inr (.inl (.inr false)))
    have h_step_45809 : ∀ t a l, P.aux_sym_10671 (C.u t a l) ∈ z.A :=
      fun t a l => mem (.inr (.inr (.inl (.inl (t, a, l)))))
    have hJi : ∀ t a l, (P.aux_sym_10671 (C.u t a l))⁻¹ ∈ z.A :=
      fun t a l => mem (.inr (.inr (.inl (.inr (t, a, l)))))
    have hum : ∀ t a l i, C.u t a l i ∈ z.A :=
      fun t a l i => mem (.inr (.inr (.inr (.inl (t, a, l, i)))))
    have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A :=
      fun t a l i => mem (.inr (.inr (.inr (.inr (t, a, l, i)))))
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

end aux_sym_5167.V.aux_sym_7037.aux_sym_8946
