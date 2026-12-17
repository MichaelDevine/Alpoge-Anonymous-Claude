module
public import Foundations.MvPolynomial.MvpolyPolyRingHom2
public import Foundations.Scheme.SchemeEventuallyFilterEq2
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
namespace aux_sym_360
open Finset aux_sym_6343 Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
lemma aux_le_lem_9316 (n m l k : ℕ) (aux_sym_5270 : 0 < k) (hk : m ≤ k * k) : (#(aux_sym_205 n m l) : ℝ) ≤ 2 ^ (6 * k) := by
  have aux_sym_4428 : (0:ℝ) < k := by exact_mod_cast aux_sym_5270
  set P : ℕ → ℝ := fun r => (r + 1 + k : ℝ) ^ 2 / ((r + 1) * (r + 1 + 2 * k)) with hP
  have aux_sym_3364 : ∀ N : ℕ, (∏ r ∈ range N, P r) * (N + 2 * k).choose k =
      ((N + k).choose k * (2 * k).choose k : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have c1 := Nat.choose_mul_succ_eq (N + k) k; have c2 := Nat.choose_mul_succ_eq (N + 2 * k) k
      rw [show N + k + 1 - k = N + 1 by omega, Nat.add_right_comm] at c1
      rw [show N + 2 * k + 1 - k = N + 1 + k by omega, Nat.add_right_comm] at c2
      rify at c1 c2
      rw [prod_range_succ, hP]
      generalize Finset.prod (M := ℝ) (range N) _ = Q at *
      field_simp
      linear_combination (N + 1 + k) * (N + 1 + 2 * k) * ih - Q * (N + 1 + k) * c2 +
        ((2 * k).choose k) * (N + 1 + 2 * k) * c1
  have aux_sym_5800 : (∏ r ∈ range n, P r) ≤ 2 ^ (2 * k) := le_of_mul_le_mul_right ((aux_sym_3364 n).trans_le (by
      rw [mul_comm]
      exact_mod_cast Nat.mul_le_mul (Nat.choose_le_two_pow ..) (Nat.choose_le_choose k (by omega))))
    (by exact_mod_cast Nat.choose_pos (by omega))
  obtain ⟨x, hx⟩ : ∃ x, x = Real.exp (1 / k) := ⟨_, rfl⟩
  have x1 : 1 < x := hx ▸ Real.one_lt_exp_iff.2 (by positivity)
  have gen : #(aux_sym_205 n m l) • x⁻¹ ^ m ≤
      ∏ r : Fin n, ∑ i ∈ range (m + 1), (x⁻¹ ^ (2 * r.1 + 1)) ^ i := by
    rw [prod_univ_sum]
    refine (card_nsmul_le_sum _ _ _ fun S hS => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => by positivity)
    simp only [← pow_mul, prod_pow_eq_pow_sum, ← (mem_filter.1 hS).2.1, wt, mul_comm, le_refl]
  have fac := gen.trans (prod_le_prod₀ (fun _ _ => by positivity) (g := fun r : Fin n => P r ^ 2)
      fun r _ => by
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u * k = r + 1 := ⟨_, div_mul_cancel₀ _ aux_sym_4428.ne'⟩
    have u0 : 0 < u := by by_contra q; nlinarith [r.1.cast_nonneg (α := ℝ)]
    have ex : 1 + u + u ^ 2 / 2 ≤ x ^ (2 * r.1 + 1) :=
      (Real.quadratic_le_exp_of_nonneg u0.le).trans (by
      rw [hx, ← Real.exp_nat_mul]; gcongr; rw [mul_one_div, le_div_iff₀ aux_sym_4428]; push_cast
      linarith [r.1.cast_nonneg (α := ℝ)])
    simp only [hP]
    rw [inv_pow, ← hu, show (u * k + k) ^ 2 / (u * k * (u * k + 2 * k)) = (u + 1) ^ 2 / (u *
        (u + 2))
      by field_simp, div_pow, le_div_iff₀ (by positivity)]
    generalize x ^ _ = y at *
    have aux_sym_3129 : 0 < y := by nlinarith
    have aux_sym_3431 := congrArg (y * ·) (mul_neg_geom_sum y⁻¹ (m + 1))
    simp only [← mul_assoc, mul_sub, mul_inv_cancel₀ aux_sym_3129.ne'] at aux_sym_3431
    have s1 : 1 ≤ ∑ i ∈ range (m + 1), y⁻¹ ^ i := by rw [sum_range_succ']; simp; positivity
    generalize ∑ i ∈ range (m + 1), y⁻¹ ^ i = σ at *
    have : (σ - 1) * (u * (u + 2)) ≤ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left ex (sub_nonneg.2 s1),
        (by positivity : 0 < y * y⁻¹ ^ (m + 1))]
    nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ u * (u + 2))])
  rw [prod_pow, ← prod_range P, nsmul_eq_mul, inv_pow, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)] at fac
  refine fac.trans ((mul_le_mul (pow_le_pow_left₀ (by positivity) aux_sym_5800 2) (?_ : _ ≤ (2 ^ 2 : ℝ) ^ k)
    (by positivity) (by positivity)).trans_eq (by rw [← pow_mul 2 2 k]; ring))
  refine (pow_le_pow_right₀ x1.le hk).trans ?_
  rw [pow_mul, hx, ← Real.exp_nat_mul, mul_one_div_cancel aux_sym_4428.ne']; gcongr
  have h1 := Real.add_one_le_exp (-(1/2)); have h2 := Real.exp_pos (1/2)
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) h2] at h1
  rw [← add_halves 1, Real.exp_add]; nlinarith
lemma aux_lem_21293 (n m l k : ℕ) : #(aux_sym_205 n m l) ^ k ≤ #(aux_sym_205 (n * k) (k * k * m) (k * l)) := by
  have odd : ∀ k : ℕ, ∑ i : Fin k, (2 * (i : ℕ) + 1) = k * k := fun k => by
    induction k <;> simp [Fin.sum_univ_castSucc, *] <;> ring
  calc #(aux_sym_205 n m l) ^ k = #(Fintype.piFinset fun _ : Fin k => aux_sym_205 n m l) := by simp
    _ ≤ _ := card_le_card_of_injOn
        (fun f r => f (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm r).1) ?_
        fun f _ g _ h => funext fun i => funext fun r => by
          simpa using congr_fun h (finProdFinEquiv (r, i))
  intro f hf
  simp only [mem_coe, Fintype.mem_piFinset, aux_sym_205, mem_filter] at hf
  have e : ∀ i, ∑ r, f i r * (2 * (i + k * r : ℕ) + 1) + k * l = (2 * i + 1) * l + k * m :=
      fun i => by
    rw [← (hf i).2.1, ← (hf i).2.2, wt]; simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun r _ => by ring
  have := Fintype.sum_congr _ _ e
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, odd] at this
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  have aux_sym_8790 : wt (fun r => f (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm r).1) = k * k * m := by
    rw [wt, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right]
    simp only [Equiv.symm_apply_apply, finProdFinEquiv_apply_val]
    linarith
  exact mem_filter.2 ⟨aux_sym_3611 aux_sym_8790.le, aux_sym_8790, by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right]; simp [fun i => (hf i).2.2]⟩

lemma aux_sym_1741 : ∃ c : ℝ, 0 < c ∧ (∀ n m l, (#(aux_sym_205 n m l) : ℝ) ≤ 2 ^ (c * √m)) ∧
    (∀ n j, (#(aux_sym_9687 n j) : ℝ) ≤ (j + 1) ^ 4 * 2 ^ (c * √(2 * j))) ∧
    ∀ c' < c, 0 < c' → ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, ∃ n l, 2 ^ (c' * √m * k) ≤ (#(aux_sym_205 n
        (k * k * m) l) : ℝ) := by
  let F : ℕ × ℕ × ℕ → ℝ := fun p => Real.logb 2 #(aux_sym_205 p.1 p.2.1 p.2.2) / √p.2.1
  have aux_sym_6360 : ∀ (N : ℕ) (r : ℝ), 0 ≤ r → (Real.logb 2 N ≤ r ↔ (N:ℝ) ≤ 2 ^ r) := fun N r aux_sym_6612 => by
    rcases N with _ | N
    · simp [aux_sym_6612]; positivity
    · exact Real.logb_le_iff_le_rpow one_lt_two (by positivity)
  have aux_sym_2926 : BddAbove (Set.range F) := ⟨12, by
    rintro _ ⟨⟨n, m, l⟩, rfl⟩
    rcases m.eq_zero_or_pos with rfl | m0
    · simp [F]
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ((aux_sym_6360 _ _ (by positivity)).2
      ((aux_le_lem_9316 n m l _ m.sqrt.succ_pos m.lt_succ_sqrt.le).trans ?_))
    rw [← Real.rpow_natCast]; gcongr; · norm_num
    have := Real.nat_sqrt_le_real_sqrt (a := m)
    have := Real.one_le_sqrt.2 (show (1:ℝ) ≤ m by exact_mod_cast m0)
    push_cast; linarith⟩
  have c0 : 0 < iSup F := lt_of_lt_of_le (div_pos (Real.logb_pos one_lt_two (by
    exact_mod_cast one_lt_card.2 ⟨![1, 0, 1], by simp [aux_sym_205, aux_sym_3409, wt, Fin.sum_univ_succ,
        Fin.forall_fin_succ],
      ![0, 2, 0], by simp [aux_sym_205, aux_sym_3409, wt, Fin.sum_univ_succ,
          Fin.forall_fin_succ], by simp⟩)) (by simp))
    (le_ciSup aux_sym_2926 (3, 6, 2))
  have up : ∀ n m l, (#(aux_sym_205 n m l) : ℝ) ≤ 2 ^ (iSup F * √m) := fun n m l => by
    rcases m.eq_zero_or_pos with rfl | m0
    · simpa using (show #(aux_sym_205 n 0 l) ≤ _ from card_filter_le ..).trans (by simp [aux_sym_3409] : #(aux_sym_3409
        (n := n) 0) ≤ 1)
    exact (aux_sym_6360 _ _ (by positivity)).1 ((div_le_iff₀ (by positivity)).1 (le_ciSup aux_sym_2926 (n, m, l)))
  refine ⟨_, c0, up, fun n j => ?_, fun c' hc c1 => ?_⟩
  · have aux_sym_2220 : ∀ S : Fin n → ℕ, ∑ r, S r ≤ wt S := fun S => sum_le_sum fun r _ => by nlinarith
    refine (Nat.cast_le.2 ((card_le_card (t := ({p ∈ (range (j + 1) ×ˢ range (j + 1))     ×ˢ range
        (j + 1) ×ˢ
      range (j + 1) | p.1.1 + p.2.1 ≤ j}).biUnion fun p => aux_sym_205 n p.1.1 p.1.2 ×ˢ aux_sym_205 n p.2.1 p.2.2)
      fun p hp => ?_).trans card_biUnion_le)).trans ?_
    · have := (mem_filter.1 hp).2; have := aux_sym_2220 p.1; have := aux_sym_2220 p.2
      exact mem_biUnion.2 ⟨((wt p.1, ∑ r, p.1 r), wt p.2, ∑ r, p.2 r), by simp; omega,
          by simp [aux_sym_205, aux_sym_3611]⟩
    rw [Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ (2 ^ (iSup F * √(2 * j))) fun p hp => ?_).trans ?_
    · have : (p.1.1 + p.2.1 : ℝ) ≤ j := by exact_mod_cast (mem_filter.1 hp).2
      rw [card_product, Nat.cast_mul]
      refine (mul_le_mul (up ..) (up ..) (by positivity) (by positivity)).trans ?_
      rw [← Real.rpow_add two_pos, ← mul_add]; gcongr; · norm_num
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [Real.sq_sqrt p.1.1.cast_nonneg, Real.sq_sqrt p.2.1.cast_nonneg,
          sq_nonneg (√p.1.1 - √p.2.1)]
    · rw [nsmul_eq_mul]; gcongr
      exact_mod_cast (card_filter_le ..).trans_eq (by simp; ring)
  obtain ⟨⟨n, m, l⟩, hm⟩ := exists_lt_of_lt_ciSup hc
  have m0 : 0 < m := m.eq_zero_or_pos.resolve_left (by rintro rfl; simp [F] at hm; linarith)
  refine ⟨m, m0, fun k => ⟨_, _, le_trans ?_ (Nat.cast_le.2 (aux_lem_21293 n m l k))⟩⟩
  rw [Real.rpow_mul_natCast two_pos.le, Nat.cast_pow]; gcongr
  exact le_of_not_ge fun e => hm.not_ge (div_le_of_le_mul₀ (by positivity) c1.le ((aux_sym_6360 _ _
      (by positivity)).2 e))

variable {K V X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V]
  {φ : aux_decl_822 K V → ℝ} [Fintype X]
  [Fintype Y] [Fintype ι]
lemma sum_le_of_card_lem_8 (h : aux_sym_5458 φ) {l m r : ℝ} (hl : (Fintype.card X : ℝ) ≤ 2 ^ l) (hm :
    (Fintype.card Y : ℝ) ≤ 2 ^ m)
    (hr : (Fintype.card ι : ℝ) ≤ 2 ^ r) (a b c e p q : V) (α β : X × Y → ι → K) :
    φ (aux_sym_5630 (aux_sym_9620 a b c e fun x y z w => ∑ i, α (x, y) i * β (z, w) i)) ≤
      2 ^ (l * d φ a p + m * d φ b p + l * d φ c q + m * d φ e q + r * d φ p q) := by
  simp only [Real.rpow_add two_pos, mul_assoc]
  refine (h.fourSiteTensor_value_le_of_move_first hl a b c e p _).trans ?_; gcongr
  refine (h.fourSiteTensor_value_le_of_move_first hm _ _ _ _ p _).trans ?_; gcongr
  refine (h.fourSiteTensor_value_le_of_move_first hl _ _ _ _ q _).trans ?_; gcongr
  refine (h.fourSiteTensor_value_le_of_move_first hm _ _ _ _ q _).trans ?_; gcongr
  exact h.aux_decl_128 hr p q (fun s : X × Y × X × Y => α (s.1, s.2.1)) fun s => β s.2.2

def AuxNs1603 {Y : Type} (d : Y → Y → ℝ) (x y θ : ℝ) (a b c e p p' q q' : Y) : Prop :=
  θ * (2 * (x * d a c + y * d e b)) ≤ θ * (x * (d a p + d c p' + d a q + d c q') + y *
      (d b p + d e p' + d e q + d b q'))
    + x ^ 2 + y ^ 2 + θ ^ 2 * (d p p' ^ 2 + d q q' ^ 2) / 2
set_option maxHeartbeats 600000 in
lemma aux_lem_9846 (h : aux_sym_5458 φ) (x y : ℕ) {θ : ℝ} (aux_sym_517 : 0 < θ) (a b c e p p' q q') :
    AuxNs1603 (d φ) x y θ a b c e p p' q q' := by
  obtain ⟨κ, h_step_15108, aux_sym_10825, G2, aux_sym_8878⟩ := aux_sym_1741
  refine le_of_mul_le_mul_left (le_of_tendsto (x := 𝓝[<] κ)
      ((tendsto_id.mul_const _).mono_left nhdsWithin_le_nhds)
    (mem_of_superset (Ioo_mem_nhdsLT h_step_15108) fun κ' hκ => ?_)) h_step_15108
  obtain ⟨m, m0, aux_sym_8878⟩ := aux_sym_8878 κ' hκ.2 hκ.1
  have s0 : 0 < √m := by positivity
  refine le_of_mul_le_mul_left (aux_lem_30150 (aux_le_lem_2390 (C := (4 *
      ((x * x + y * y) * m) + 1) ^ 12) 24 (by positivity)
    fun t => ?_)) (by positivity : 0 < 2 * √m / θ)
  obtain ⟨n, l, A1⟩ := aux_sym_8878 (t * x); obtain ⟨n', l', A2⟩ := aux_sym_8878 (t * y)
  obtain ⟨Ψ, H1, H2⟩ := aux_sym_243 K n (t * x * (t * x) * m) l n' (t * y * (t * y) * m) l'
  have cd : ∀ {n l} {k : ℕ}, 2 ^ (κ' * √m * k) ≤ (#(aux_sym_205 n (k * k * m) l) : ℝ) →
      2 ^ (κ' * √m * k * 2) ≤ (Fintype.card (aux_sym_205 n (k * k * m) l × aux_sym_205 n (k * k * m) l) : ℝ) ∧
      (Fintype.card (aux_sym_205 n (k * k * m) l × aux_sym_205 n (k * k * m) l) : ℝ) ≤ 2 ^ (κ *
          (k * √m) * 2) := fun {n l k} hb => by
    have := aux_sym_10825 n (k * k * m) l
    rw [Nat.cast_mul, Real.sqrt_mul (by positivity), Nat.cast_mul,
        Real.sqrt_mul_self k.cast_nonneg] at this
    simp only [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, mul_two, Real.rpow_add two_pos]
    constructor <;> gcongr
  have hD : ((4 * (t * x * (t * x) * m + t * y *
      (t * y) * m) : ℕ) : ℝ) = 4 * ((x * x + y * y) * m) * t ^ 2 := by
    push_cast; ring
  generalize 4 * (_ + _) = D at *
  obtain ⟨L, hL⟩ : ∃ L : ℝ, (D + 1 : ℝ) = 2 ^ L := ⟨_,
      (Real.rpow_logb two_pos (by norm_num) (by positivity)).symm⟩
  have h_step_43083 : 0 ≤ L := aux_lem_30150 (by rw [← hL]; simp)
  have cr : ∀ n, ∀ j ≤ D, (Fintype.card (aux_sym_9687 n j × Fin (j + 1)) : ℝ) ≤ 2 ^ (L *
      (5:ℕ) + κ * √(2 * j)) :=
    fun n j hj => by
      rw [Real.rpow_add two_pos, Real.rpow_mul_natCast two_pos.le, ← hL, Fintype.card_prod,
          Fintype.card_coe,
        Fintype.card_fin, pow_succ, mul_right_comm]
      push_cast; gcongr; refine (G2 n j).trans ?_; gcongr
  obtain ⟨j, aux_sym_4537⟩ := Finite.exists_max fun j : Fin (D + 1) => φ (aux_sym_5630 (aux_sym_9620 a e c b fun x y z w => Ψ j
      (x, y) (z, w)))
  have lo := mul_le_mul (h.le_tripleEqualityIndicator_value_of_two_rpow_le_card (cd A1).1 a c c) (h.le_tripleEqualityIndicator_value_of_two_rpow_le_card
      (cd A2).1 e b b) (by positivity) (h.aux_sym_189 _)
  rw [← h.mul', ← Real.rpow_add two_pos] at lo
  have lo := lo.trans (le_trans (h.aux_sym_60 (fun _ s => (s.1, s.2, s.1, s.2)) fun z => by
    simp [aux_sym_6806, aux_sym_3790, aux_sym_9620, aux_sym_294, ← ite_and, and_comm]) (h.aux_lem_504 (G := aux_sym_9620 a e c b
    fun x y z w => if (x, y) = (z, w) then 1 else 0) _ (fun z => by simp only [aux_sym_9620, ← H1,
        sum_range]) aux_sym_4537))
  obtain ⟨⟨aux_sym_5336, α, β, aux_sym_10280⟩, aux_sym_5555, α', β', E2⟩ := H2 j j.is_le
  have aux_sym_4540 := sum_le_of_card_lem_8 h (cd A1).2 (cd A2).2 (cr aux_sym_5336 j j.is_le) a e c b q q' α β
  have aux_sym_9513 := le_trans (h.aux_sym_60 (S := aux_sym_9620 a e c b fun x y z w => Ψ j (x, y) (z, w)) (fun _ s => (s.1,
      s.2.2.2, s.2.2.1,
    s.2.1)) fun z => by exact E2 (_, _) (_, _))
    (sum_le_of_card_lem_8 h (cd A1).2 (cd A2).2 (cr aux_sym_5555 _ (D.sub_le j)) a b c e p p' α' β')
  simp only [← aux_sym_10280] at aux_sym_4540
  rw [Fintype.card_fin, Nat.cast_succ, hL] at lo
  have aux_sym_4540 := lo.trans (mul_le_mul_of_nonneg_left aux_sym_4540 (by positivity))
  have aux_sym_9513 := lo.trans (mul_le_mul_of_nonneg_left aux_sym_9513 (by positivity))
  rw [← Real.rpow_add two_pos] at aux_sym_4540 aux_sym_9513
  have U := add_le_add (aux_lem_30150 aux_sym_4540) (aux_lem_30150 aux_sym_9513)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (?_ : (2:ℝ) ^ (L * (12:ℕ)) ≤ _) (by positivity))
  swap
  · rw [Real.rpow_mul_natCast two_pos.le, ← hL, hD, pow_mul _ 2 12, ← mul_pow]; gcongr
    nlinarith [(by positivity : (0:ℝ) ≤ (x * x + y * y) * m * (2 * t + 1)), t.cast_nonneg (α := ℝ)]
  rw [← Real.rpow_mul_natCast two_pos.le, ← Real.rpow_mul_natCast two_pos.le,
      ← Real.rpow_add two_pos]
  gcongr; · norm_num
  rcases t.eq_zero_or_pos with rfl | t0
  · simpa
  have R := add_le_add (Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 * j)).le
    (Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 * (D - j : ℕ))).le
  rw [← mul_add, ← Nat.cast_add, Nat.add_sub_cancel' j.is_le, hD,
      ← Real.mul_self_sqrt m.cast_nonneg] at R
  have aux_sym_10729 := mul_le_mul_of_nonneg_left (h.d_le_one p p') h_step_43083
  have aux_sym_7296 := mul_le_mul_of_nonneg_left (h.d_le_one q q') h_step_43083
  change _ * d φ a c + _ * d φ e b + (_ * d φ a c + _ * d φ e b) ≤ _ at U
  generalize √(2 * j : ℝ) = r1, √(2 * (D - j : ℕ) : ℝ) = r2, √m = s at *
  have : r1 * d φ q q' + r2 * d φ p p' ≤ 2 * s / θ * t * (x ^ 2 + y ^ 2 + θ ^ 2 *
      (d φ p p' ^ 2 + d φ q q' ^ 2) / 2) := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 4 * s * t * θ)
    rw [← mul_assoc, show 4 * s * t * θ * (2 * s / θ * t) = 8 * s ^ 2 * t ^ 2 by field_simp; ring]
    linarith [sq_nonneg (r1 - 2 * s * t * θ * d φ q q'), sq_nonneg (r2 - 2 * s * t * θ * d φ p p')]
  have := mul_le_mul_of_nonneg_left this h_step_15108.le
  have E : ∀ u v, 2 * s / θ * (u * (θ * v)) = 2 * s * u * v := fun u v => by field_simp
  simp only [id, mul_add κ, mul_add (2 * s / θ), E]; push_cast at U ⊢
  linarith
theorem aux_sym_2761 {Y D} (h : Spec K Y D) {x y : ℝ} (x0 : 0 ≤ x) (aux_sym_3129 : 0 ≤ y) (a b c e p p' q q') :
    AuxNs1603 D x y 1 a b c e p p' q q' := by
  have key : ∀ t : ℝ, 0 < t →
      AuxNs1603 D (⌊x * t⌋₊ / t) (⌊y * t⌋₊ / t) 1 a b c e p p' q q' := fun t t0 => by
    refine closure_minimal (t := {D | AuxNs1603 D (⌊x * t⌋₊ / t) (⌊y * t⌋₊ / t) 1 a b c e p p' q q'})
      (fun D hD => ?_) (by unfold AuxNs1603; exact isClosed_le (by fun_prop) (by fun_prop)) h
    obtain ⟨V, _, _, _, φ, s, f, hφ, s0, rfl⟩ := hD
    have := aux_lem_9846 hφ ⌊x * t⌋₊ ⌊y * t⌋₊ (mul_pos t0 s0) (f a) (f b) (f c) (f e)
      (f p) (f p') (f q) (f q')
    unfold AuxNs1603 at this ⊢
    refine le_of_mul_le_mul_right ?_ (pow_pos t0 2)
    convert this using 1 <;> field_simp <;> ring
  have hc : IsClosed {z : ℝ × ℝ | AuxNs1603 D z.1 z.2 1 a b c e p p' q q'} := by
    unfold AuxNs1603; exact isClosed_le (by fun_prop) (by fun_prop)
  exact hc.mem_of_tendsto ((tendsto_nat_floor_mul_div_atTop x0).prodMk_nhds
    (tendsto_nat_floor_mul_div_atTop aux_sym_3129)) ((eventually_gt_atTop 0).mono key)

variable {N : ℝ × ℝ → ℝ} (n : M.AuxStruct196 (Spec K) N)
include n
theorem aux_lem_62 (u v) : N (u + v) ^ 2 + N (u - v) ^ 2 = 2 * N u ^ 2 + 2 * N v ^ 2 := by
  have I := scheme_lem_56 K
  have n0 : ∀ u, 0 ≤ N u := fun u => by simpa using I.aux_sym_6 n.1 u 0
  have aux_sym_3228 : ∀ u, N (u + u) = 2 * N u := fun u => by rw [← two_smul ℝ, n.2.1 _ two_pos.le]
  have aux_sym_10448 : ∀ s δ (k : ℕ), 0 < k → ∃ z, k * (N (z + δ) + N (z - δ) + 2 * N s) ≤ k * (2 * N
      (z + s)) + 6 * N δ :=
    fun s δ k aux_sym_5270 => by
      let g : ℕ → ℝ × ℝ := fun j => (k * k : ℝ) • s + (j:ℝ) • δ
      have g1 : ∀ j, g (j + 1) = g j + δ := fun j => by simp only [g]; push_cast; module
      obtain ⟨j, hj, aux_sym_5952⟩ := exists_le_of_sum_le (s := range k) (g := fun _ => 2 * N δ)
        (f := fun j =>
        k * ((N (g (j + 1 + 1)) - N (g (j + 1))) - (N (g (j + 1)) - N
            (g j)))) (by simp [aux_sym_5270.ne']) (by
          rw [← mul_sum, sum_range_sub fun j => N (g (j + 1)) - N (g j), sum_const, card_range,
              nsmul_eq_mul, g1, g1]
          have := n.add I (g 0 + δ) (-δ); rw [n.aux_sym_191 I, add_neg_cancel_right] at this
          gcongr; linarith [n.add I (g k) δ])
      refine ⟨g (j + 1), ?_⟩
      rw [← g1, sub_eq_of_eq_add (g1 j)]
      have h1 := n.add I ((k * k : ℝ) • (g (j + 1) + s)) ((j + 1 : ℝ) • δ)
      have h2 := n.add I (g (j + 1)) (-((j + 1 : ℝ) • δ))
      rw [show _ + _ = (k * k + 1 : ℝ) • g (j + 1) by simp only [g]; push_cast; module] at h1
      rw [n.aux_sym_191 I, show _ + _ = (k * k : ℝ) • s by simp only [g]; push_cast; module] at h2
      simp (disch := positivity) only [n.2.1] at h1 h2
      have h3 := mul_le_mul_of_nonneg_right (show
          (j + 1 : ℝ) ≤ k by exact_mod_cast mem_range.1 hj) (n0 δ)
      have : k * (N (g (j + 1)) + N s) ≤ k * N (g (j + 1) + s) + 2 * N δ :=
        le_of_mul_le_mul_left (by linarith) (by positivity : (0:ℝ) < k)
      linarith
  have key : ∀ s δ, 2 * N s ^ 2 + 2 * N δ ^ 2 ≤ N (s + δ) ^ 2 + N (s - δ) ^ 2 := fun s δ => by
    by_contra hq
    have hq := sub_pos.2 (not_le.1 hq)
    obtain ⟨k, hk⟩ := exists_nat_gt (24 * N s * N δ / _)
    have aux_sym_5270 : 0 < k := by exact_mod_cast (div_nonneg
        (by have := n0 s; have  := n0 δ; positivity) hq.le).trans_lt hk
    rw [div_lt_iff₀ hq] at hk
    obtain ⟨z, hz⟩ := aux_sym_10448 s δ k aux_sym_5270; obtain ⟨w, hw⟩ := aux_sym_10448 δ s k aux_sym_5270
    have := aux_sym_2761 n.1 (n0 (s + s)) (n0
        (δ + δ)) (z + s) (w + δ) (-(z + s)) (-(w + δ)) (s + δ) (-(s + δ)) (s - δ)
      (-(s - δ))
    have e1 : ∀ a b, N (-a - b) = N (a + b) := fun a b => by rw [← n.aux_sym_191 I]; congr 1; abel
    have e2 : ∀ a b, N (-a - -b) = N (a - b) := fun a b => by rw [← n.aux_sym_191 I]; congr 1; abel
    simp only [AuxNs1603, e2] at this
    simp only [e1, sub_neg_eq_add, aux_sym_3228] at this
    rw [show z + s - (s + δ) = z - δ by abel, show z + s - (s - δ) = z + δ by abel,
      show w + δ - (s + δ) = w - s by abel, show w + δ + (s - δ) = w + s by abel] at this
    linarith [mul_le_mul_of_nonneg_left this k.cast_nonneg, mul_le_mul_of_nonneg_left hz (n0 s),
      mul_le_mul_of_nonneg_left hw (n0 δ)]
  have := key (u + v) (u - v)
  rw [show u + v + (u - v) = u + u by abel, show u + v - (u - v) = v + v by abel, aux_sym_3228, aux_sym_3228] at this
  linarith [key u v]
omit n
end
end aux_sym_360
