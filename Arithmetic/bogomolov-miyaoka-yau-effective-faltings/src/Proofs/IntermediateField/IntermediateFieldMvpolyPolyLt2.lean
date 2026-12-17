module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace35
public import Proofs.MvPolynomial.MvpolyPolyFinsetLe

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open Finset MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs1261

section Bounds
variable {G G' : ℕ → ℕ}

theorem aux_sym_3933 (hG : aux_sym_8606 G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem aux_le_lem_5421 (hG : aux_sym_8606 G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (aux_sym_3933 hG _).le

theorem aux_le_lem_9459 (hG : aux_sym_8606 G) (b n : ℕ) : b + n ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := aux_sym_3933 hG (G^[n] b)
    omega

theorem aux_le_lem_10398 (aux_sym_5952 : AuxNs156 1 G G') (g : ℕ) {n : ℕ} (hn : n ≤ 99) : G^[n] g ≤ G' g := by
  have h2 : G^[n] g ≤ G^[G^[99] g] g :=
    aux_le_lem_5421 aux_sym_5952.1 g (by have := aux_le_lem_9459 aux_sym_5952.1 g 99; omega)
  have h3 : aux_sym_1727 G g ≤ G' g := by simpa using aux_sym_5952.2 g
  exact h2.trans h3

theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : aux_sym_9536 g y x) (hg : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨aux_sym_8921, hsum⟩, aux_sym_398⟩ := h
  exact ⟨H, hH, ⟨aux_sym_8921.trans hg, hsum.trans (Nat.pow_le_pow_right two_pos hg)⟩, aux_sym_398⟩

theorem aux_sym_3880 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ}
    (h : AuxNs6360 g w x) (hg : g ≤ g') : AuxNs6360 g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := h
  exact ⟨a, b, ⟨ha.1.trans hg, ha.2.trans (Nat.pow_le_pow_right two_pos hg)⟩,
    ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, h0, he⟩

theorem aux_le_lem_7643 (hG : aux_sym_8606 G) {g n D m : ℕ} (hn : n ≤ G g) (hD : D ≤ G g) (hm : m ≤ g) :
    n * (D + 1) ^ m + 1 ≤ G (G g) := by
  have hg : g ≤ G g := (aux_sym_3933 hG g).le
  have hpos : 1 ≤ (G g + 1) ^ g := Nat.one_le_pow _ _ (Nat.succ_pos _)
  calc n * (D + 1) ^ m + 1 ≤ G g * (G g + 1) ^ g + 1 := by
        gcongr
        omega
    _ ≤ (G g + 1) ^ (g + 1) := by rw [pow_succ]; nlinarith
    _ ≤ (G g + 2) ^ (G g + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G (G g) := hG.2 _

end Bounds

theorem aux_sym_9947 {R ι : Type} [CommSemiring R] [Fintype ι]
    {P : MvPolynomial ι R} {D : ℕ} (h : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  calc P.support.card ≤ (Fintype.piFinset fun _ : ι => range (D + 1)).card := by
        refine card_le_card_of_injOn (fun d i => d i) (fun d hd => ?_) fun d _ d' _ h_step_12493 => ?_
        · simp only [mem_coe, Fintype.mem_piFinset, mem_range]
          exact fun i => Nat.lt_succ_of_le ((le_degreeOf_of_mem_support i (mem_coe.mp hd)).trans
            ((degreeOf_le_totalDegree P i).trans h))
        · exact DFunLike.ext d d' (congrFun h_step_12493)
    _ = (D + 1) ^ Fintype.card ι := by simp

section Relation
variable {K ι : Type} [Field K] [CharZero K] {κ : IntermediateField ℚ K}

open Classical in
def mvpolyPolyFinsetDef_13 (W : Polynomial (MvPolynomial ι κ)) : Finset K :=
  (range W.natDegree).biUnion fun k => (W.coeff k).support.image fun d => ((W.coeff k).coeff d : K)

theorem coeff_mem_of_mvpoly_poly_lem_2 {W : Polynomial (MvPolynomial ι κ)} {k : ℕ}
    {d : ι →₀ ℕ} (hk : k < W.natDegree) (hd : d ∈ (W.coeff k).support) :
    ((W.coeff k).coeff d : K) ∈ mvpolyPolyFinsetDef_13 W := by
  classical
  unfold mvpolyPolyFinsetDef_13
  exact mem_biUnion.mpr ⟨k, mem_range.mpr hk, mem_image_of_mem _ hd⟩

theorem poly_coeff_lt_of_mvpoly_lem {W : Polynomial (MvPolynomial ι κ)} {a : K}
    (ha : a ∈ mvpolyPolyFinsetDef_13 W) :
    ∃ k < W.natDegree, ∃ d, ((W.coeff k).coeff d : K) = a := by
  classical
  unfold mvpolyPolyFinsetDef_13 at ha
  simp only [mem_biUnion, mem_range, mem_image] at ha
  obtain ⟨k, hk, d, -, rfl⟩ := ha
  exact ⟨k, hk, d, rfl⟩

theorem poly_card_le_of_mvpoly_lem_2 {F : Type} [Field F] {y : ι → K} {ρ : K}
    {W : Polynomial (MvPolynomial ι κ)} (hW : W.Monic)
    (hρ : W.eval₂ (aeval y).toRingHom ρ = 0) (z : aux_sym_5167.V.AuxStruct13 K F)
    (hSA : ∀ a ∈ mvpolyPolyFinsetDef_13 W, a ∈ z.A) (hy : ∀ i, y i ∈ z.A) (h_step_32397 : ρ ∈ z.A)
    (w : AbsoluteValue F ℝ) {μ ν : ℝ} {D : ℕ} (hμ : 1 ≤ μ) (hν : 1 ≤ ν) (hD : ∀ k, (W.coeff k).totalDegree ≤ D)
    (h_step_53232 : ∀ a ∈ mvpolyPolyFinsetDef_13 W, w (z.val a) ≤ ν) (hwy : ∀ i, w (z.val (y i)) ≤ μ) :
    w (z.val ρ) ≤ ((∑ k ∈ range W.natDegree, (W.coeff k).support.card + 1 : ℕ) : ℝ) * (ν * μ ^ D) ∧
      (IsNonarchimedean w → w (z.val ρ) ≤ ν * μ ^ D) := by
  classical
  set n := W.natDegree
  have aux_sym_1515 : ∀ (x : K) (hx : x ∈ z.A), z.val x = z.φ ⟨x, hx⟩ := fun x hx => by
    simp [aux_sym_5167.V.AuxStruct13.val, hx]
  have h_step_54585 : ∀ k d, ((W.coeff k).coeff d : K) ∈ z.A := by
    intro k d
    by_cases hd : d ∈ (W.coeff k).support
    · rcases lt_or_ge k n with hk | hk
      · exact hSA _ (coeff_mem_of_mvpoly_poly_lem_2 hk hd)
      rcases hk.eq_or_lt with h | h
      · rw [← h, hW.coeff_natDegree, coeff_one]
        split_ifs
        exacts [z.A.one_mem, z.A.zero_mem]
      · rw [W.coeff_eq_zero_of_natDegree_lt h]
        simp [z.A.zero_mem]
    · rw [notMem_support_iff.mp hd]
      exact z.A.zero_mem
  have hB : 1 ≤ ν * μ ^ D := one_le_mul_of_one_le_of_one_le hν (one_le_pow₀ hμ)
  have aux_sym_8200 : ∀ k, ∀ d ∈ (W.coeff k).support,
      w (∏ i ∈ d.support, z.φ ((⟨y i, hy i⟩ : z.A) ^ d i)) ≤ μ ^ D := by
    intro k d hd
    rw [map_prod w]
    calc ∏ i ∈ d.support, w (z.φ ((⟨y i, hy i⟩ : z.A) ^ d i)) ≤ ∏ i ∈ d.support, μ ^ d i := by
          refine Finset.prod_le_prod₀ (fun i _ => w.nonneg _) fun i _ => ?_
          rw [map_pow, w.map_pow, ← aux_sym_1515]
          exact pow_le_pow_left₀ (w.nonneg _) (hwy i) _
      _ = μ ^ (∑ i ∈ d.support, d i) := prod_pow_eq_pow_sum _ _ _
      _ ≤ μ ^ D := pow_le_pow_right₀ hμ ((le_totalDegree hd).trans (hD k))
  have h_step_12338 : ∀ k < n, ∀ d ∈ (W.coeff k).support,
      w (z.φ ((⟨_, h_step_54585 k d⟩ : z.A) * ∏ i ∈ d.support, (⟨y i, hy i⟩ : z.A) ^ d i)) ≤ ν * μ ^ D := by
    intro k hk d hd
    rw [map_mul, w.map_mul, map_prod, ← aux_sym_1515]
    exact mul_le_mul (h_step_53232 _ (coeff_mem_of_mvpoly_poly_lem_2 hk hd)) (aux_sym_8200 k d hd) (w.nonneg _) (by linarith)
  let b : ℕ → z.A := fun k => ∑ d ∈ (W.coeff k).support,
    (⟨_, h_step_54585 k d⟩ : z.A) * ∏ i ∈ d.support, (⟨y i, hy i⟩ : z.A) ^ d i
  have hb : ∀ k, (b k : K) = aeval y (W.coeff k) := by
    intro k
    rw [aeval_def, eval₂_eq]
    push_cast [b]
    rfl
  have hbw : ∀ k < n, w (z.φ (b k)) ≤ (W.coeff k).support.card * (ν * μ ^ D) := by
    intro k hk
    rw [map_sum]
    refine (w.sum_le _ _).trans ((sum_le_sum fun d hd => h_step_12338 k hk d hd).trans_eq ?_)
    rw [sum_const, nsmul_eq_mul]
  have h_step_32504 : ρ ^ n + ∑ k ∈ range n, aeval y (W.coeff k) * ρ ^ k = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, sum_range_succ, hW.coeff_natDegree, map_one, one_mul,
      add_comm] at hρ
    exact hρ
  have h_step_6339 : (⟨ρ, h_step_32397⟩ : z.A) ^ n + ∑ k ∈ range n, b k * (⟨ρ, h_step_32397⟩ : z.A) ^ k = 0 := by
    apply Subtype.val_injective
    push_cast
    rw [← h_step_32504]
    simp only [hb]
  have h_step_47668 : z.val ρ ^ n + ∑ k ∈ range n, z.φ (b k) * z.val ρ ^ k = 0 := by
    rw [aux_sym_1515 ρ h_step_32397]
    simpa only [map_add, map_pow, map_sum, map_mul, map_zero] using congrArg z.φ h_step_6339
  have hs : (0 : ℝ) ≤ ∑ k ∈ range n, ((W.coeff k).support.card : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨(aux_sym_5167.V.AuxNs5957.sum_le_lem_357 w n _ _ h_step_47668).trans (max_le ?_ ?_), fun hw =>
    aux_sym_5167.V.AuxNs5957.le_of_sum_lem_29 w hw n _ _ hB (fun k hk => ?_) h_step_47668⟩
  · push_cast
    nlinarith
  · push_cast
    rw [add_mul, one_mul, sum_mul]
    have := sum_le_sum fun k hk => hbw k (mem_range.mp hk)
    linarith
  · rw [map_sum]
    exact aux_sym_5167.V.AuxNs5957.sum_le_of_finset_lem_100 hw _ _ (by linarith)
      (h_step_12338 k (mem_range.mp hk))

end Relation

end AuxNs1261

open AuxNs1261 in
theorem aux_lem_17944 : AuxNs1261 := by
  classical
  intro G G' aux_sym_5952 hT E g γ ι _ _ c y f hc hy hf hO F _ z hz w μ ν hμ hν hwy hwc
  have hG := aux_sym_5952.1
  have h_step_53332 : AuxNs32.AuxNs263 G := hT.1
  have hg1 : G g ≤ G' g := by simpa using aux_le_lem_10398 aux_sym_5952 g (n := 1) (by norm_num)
  have hg0 : g ≤ G' g := (aux_sym_3933 hG g).le.trans hg1
  have hg2 : G (G g) ≤ G' g := by simpa using aux_le_lem_10398 aux_sym_5952 g (n := 2) (by norm_num)
  set A := Algebra.adjoin (gen c) (Set.range y) with hA
  have hmem : f ∈ (⨅ V : {V : ValuationSubring E.K // (A : Set E.K) ⊆ V.toSubring}, V.1.toSubring) := by
    refine Subring.mem_iInf.2 fun V => ?_
    refine hO V.1 (fun a ha => V.2 ?_) fun i => V.2 (Algebra.subset_adjoin ⟨i, rfl⟩)
    exact A.algebraMap_mem (⟨a, ha⟩ : gen c)
  rw [iInf_valuationSubring_superset] at hmem
  have aux_sym_446 : IsIntegral (Subring.closure (A : Set E.K)) f := (mem_integralClosure_iff _ _).1 hmem
  have hint : IsIntegral A f := by
    have hle : Subring.closure (A : Set E.K) ≤ A.toSubring := Subring.closure_le.2 fun x hx => hx
    exact IsIntegral.map_of_comp_eq (Subring.inclusion hle) (RingHom.id E.K) (by ext; rfl) aux_sym_446
  obtain ⟨W, hW, aux_sym_8921, hcoeff, h_step_40416⟩ := h_step_53332.2.2.2.2.2.2.2.2.2.2.1 E g γ ι c y f hc hy hf hint
  have h_step_47354 : g ≤ G g := (aux_sym_3933 hG g).le
  have aux_sym_4071 : E.AuxStruct302 (G g) c := ⟨hc.1.trans h_step_47354, hc.2.1.trans h_step_47354, fun l => aux_sym_10705 (hc.2.2 l) h_step_47354⟩
  have h_step_20014 : ∀ x, aux_sym_9536 (G' g) E.y x → x ∈ z.A := fun x hx => (hz x hx).1
  have hSA : ∀ a ∈ mvpolyPolyFinsetDef_13 W, a ∈ z.A := by
    intro a ha
    obtain ⟨k, -, d, rfl⟩ := poly_coeff_lt_of_mvpoly_lem ha
    exact h_step_20014 _ (aux_sym_10705 ((hcoeff k).2 d) hg1)
  have h_step_53232 : ∀ a ∈ mvpolyPolyFinsetDef_13 W, w (z.val a) ≤ ν := by
    intro a ha
    obtain ⟨k, -, d, rfl⟩ := poly_coeff_lt_of_mvpoly_lem ha
    exact hwc _ (aux_sym_3880 (h_step_53332.2.2.2.2.1 E (G g) γ c _ aux_sym_4071 ((hcoeff k).2 d) ((W.coeff k).coeff d).2) hg2)
      (h_step_20014 _ (aux_sym_10705 ((hcoeff k).2 d) hg1))
  have hyA : ∀ i, y i ∈ z.A := fun i => h_step_20014 _ (aux_sym_10705 (hy.2.2 i) hg0)
  have hfA : f ∈ z.A := h_step_20014 _ (aux_sym_10705 hf hg0)
  obtain ⟨h1, h2⟩ := poly_card_le_of_mvpoly_lem_2 hW h_step_40416 z hSA hyA hfA w hμ hν (fun k => (hcoeff k).1) h_step_53232 hwy
  have h_step_8076 : ∑ k ∈ range W.natDegree, (W.coeff k).support.card + 1 ≤ G' g := by
    refine le_trans ?_ ((aux_le_lem_7643 hG aux_sym_8921 le_rfl hy.2.1).trans hg2)
    gcongr
    refine (sum_le_sum fun k _ => aux_sym_9947 (hcoeff k).1).trans ?_
    rw [sum_const, card_range, smul_eq_mul]
  have aux_sym_5406 : μ ^ G g ≤ μ ^ G' g := pow_le_pow_right₀ hμ hg1
  have h_step_12390 : 0 ≤ ν := by linarith
  have hB : 0 ≤ ν * μ ^ G g := mul_nonneg h_step_12390 (pow_nonneg (by linarith) _)
  refine ⟨h1.trans (le_trans (mul_le_mul (Nat.cast_le.2 h_step_8076) (mul_le_mul_of_nonneg_left aux_sym_5406 h_step_12390) hB
    (Nat.cast_nonneg _)) (le_of_eq (by ring))), fun hw => (h2 hw).trans (mul_le_mul_of_nonneg_left aux_sym_5406 h_step_12390)⟩

end AuxNs3019.AuxNs3294
