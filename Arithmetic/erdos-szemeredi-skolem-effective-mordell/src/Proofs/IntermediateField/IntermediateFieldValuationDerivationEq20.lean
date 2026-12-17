module
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyEq3
public import Proofs.IntermediateField.IntermediateFieldValuationPolyLe16

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [aux_sym_6047 k K] {σ : AuxNs38} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.aux_sym_4509 → k[X][Y]}

section Helpers

variable {x y : K} {H : k[X][Y]} {n : ℕ}

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem eq_of_poly_lem_213 (hH : aevalAeval x y H = 0) {w : ℕ} {u v : k[X][Y]} (h : H ∣ u - v) :
    aux_sym_10157 x y H n w u = aux_sym_10157 x y H n w v := by
  obtain ⟨c, hc⟩ := h
  have e := congrArg (aevalAeval x y) hc
  rw [map_sub, map_mul, hH, zero_mul, sub_eq_zero] at e
  rw [aux_sym_10157, aux_sym_10157, e]

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem eq_of_poly_lem_310 (u : k[X][Y]) : aux_sym_10157 x y H n 0 u = aevalAeval x y u := by
  simp [aux_sym_10157]

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem eq_of_poly_lem_175 (w : ℕ) (u v : k[X][Y]) :
    aux_sym_10157 x y H n w (u + v) = aux_sym_10157 x y H n w u + aux_sym_10157 x y H n w v := by
  simp [aux_sym_10157, add_div]

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem sum_eq_of_poly_finset_lem_10 {α : Type} (s : Finset α) (w : ℕ) (u : α → k[X][Y]) :
    aux_sym_10157 x y H n w (∑ a ∈ s, u a) = ∑ a ∈ s, aux_sym_10157 x y H n w (u a) := by
  simp [aux_sym_10157, map_sum, Finset.sum_div]

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem aux_lem_108 (P : aux_sym_360 k K) (f : K) (m : ℕ) : P.aux_sym_61 (f ^ m) = m * P.aux_sym_61 f := by
  rw [← zpow_natCast, P.aux_eq_lem_11419]

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem aux_le_lem_434 {P : aux_sym_360 k K} {D : aux_sym_4569 k K} {f : K} (hf : f ≠ 0) (h : f ∈ aux_sym_2217 D) :
    -D P ≤ P.aux_sym_61 f := by
  have h' : P.1 f ≤ WithZero.exp (D P) := h P
  rw [P.aux_eq_lem_12141 hf, WithZero.exp_le_exp] at h'
  omega

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem aux_iff_lem_659 {P : aux_sym_360 k K} {D : aux_sym_4569 k K} {f : K} (hf : f ≠ 0) :
    AuxNs2323 D f P ↔ P.aux_sym_61 f = -D P := by
  rw [AuxNs2323, P.aux_eq_lem_12141 hf]
  constructor
  · intro h
    have := WithZero.exp_injective h
    omega
  · intro h
    rw [h, neg_neg]

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem aux_ne_zero_lem_122 {P : aux_sym_360 k K} {D : aux_sym_4569 k K} {f : K} (h : AuxNs2323 D f P) : f ≠ 0 := by
  rintro rfl
  rw [AuxNs2323, map_zero] at h
  exact WithZero.exp_ne_zero h.symm

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem aux_lem_1355 {P : aux_sym_360 k K} {a b : K} (hb : b ≠ 0) (h : a ≠ 0 → P.aux_sym_61 b < P.aux_sym_61 a) : P.1 a < P.1 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero]
    exact zero_lt_iff.2 ((_root_.map_ne_zero _).2 hb)
  · rw [P.aux_eq_lem_12141 ha, P.aux_eq_lem_12141 hb, WithZero.exp_lt_exp]
    have := h ha
    omega

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem aeval_le_lem (P : aux_sym_360 k K) {x : K} (hx : P.1 x ≤ 1) (q : k[X]) :
    P.1 (aeval x q) ≤ 1 := by
  induction q using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact (P.aux_lem_29087 _).1 (by rw [P.alg_hom_eq_zero_lem_20])
  | add p q hp hq => rw [map_add]; exact P.1.map_add_le hp hq
  | monomial j a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, map_mul]
    exact mul_le_one' h hx

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem alg_hom_le_lem_15 (P : aux_sym_360 k K) (a : k) : P.1 (algebraMap k K a) ≤ 1 :=
  (P.aux_lem_29087 _).1 (by rw [P.alg_hom_eq_zero_lem_20])

end Helpers

theorem AuxNs4401.AuxNs145.aux_lem_14109 {β : AuxNs4401 σ} {π : k[X]} {a : Fin β.r → k}
    (h : β.AuxNs145 (G σ.aux_decl_918) N π a) (hA : σ.AuxStruct20 ξ υ G N) (hd : π.natDegree = β.d)
    (ha : Function.Injective a) : β.AuxNs4128 ξ (σ.auxDef_284 ξ υ G N) π a := by
  obtain ⟨h_step_46747, hsep, hΔ⟩ := hA.aux_lem_30649.aux_ne_zero_lem_912
  have h_step_41509 : aevalAeval ξ υ (G σ.aux_decl_918) = 0 := h_step_46747.aeval_eq_zero
  have aux_sym_5293 : 0 < π.natDegree := hd ▸ β.d_pos
  set n := σ.auxDef_1669
  set t := aeval ξ π with ht
  set f := σ.auxDef_284 ξ υ G N
  set s0 := σ.s σ.aux_decl_918 0
  set τ : Fin β.r → K := fun i => t - algebraMap k K (a i) with hτ
  have h_step_49876 : Transcendental k t := (poly_finrank_eq_lem_3 hsep.1 aux_sym_5293).1
  have h_step_31128 : ∀ i, τ i ≠ 0 := fun i e => h_step_49876 (by
    rw [hτ, sub_eq_zero] at e
    rw [e]
    exact isAlgebraic_algebraMap _)
  have h_step_6366 : ∀ s, f s = aux_sym_10157 ξ υ (G σ.aux_decl_918) n (σ.wt s) (N s) := fun s => rfl
  have h_step_9448 : σ.wt s0 = 4 := σ.aux_sym_8720 _ _
  have h_step_35424 : σ.auxDef_6814 ξ υ G N σ.aux_decl_918 0 = f s0 := by
    rw [h_step_6366, h_step_9448]
    rfl
  have h_step_26379 : f s0 ≠ 0 := h_step_35424 ▸ hA.aux_lem_30649.ne_zero σ.aux_decl_918
  have e1 : (∏ i, τ i) * f s0 ^ β.m = f β.eta * aeval ξ (derivative π) := by
    have e := eq_of_poly_lem_213 (n := n) (w := 4 * β.m) h_step_41509 h.eta
    have L : aux_sym_10157 ξ υ (G σ.aux_decl_918) n (4 * β.m)
        ((∏ i, C (π - C (a i))) * N s0 ^ β.m) = (∏ i, τ i) * f s0 ^ β.m := by
      rw [show 4 * β.m = 0 + β.m * 4 by ring, eq_of_poly_lem_179, eq_of_poly_lem_119, eq_of_poly_lem_310, map_prod, h_step_6366,
        h_step_9448]
      simp [hτ, ht]
    have R : aux_sym_10157 ξ υ (G σ.aux_decl_918) n (4 * β.m)
        (N β.eta * (C (derivative π) * derivative (G σ.aux_decl_918) ^ σ.auxDef_1669)) =
        f β.eta * aeval ξ (derivative π) := by
      rw [← β.fld_2286, eq_of_poly_lem_179, h_step_6366]
      congr 1
      rw [aux_sym_10157, map_mul, map_pow, aevalAeval_C, one_mul, mul_div_assoc, div_self (pow_ne_zero _ hΔ),
        mul_one]
    rw [← L, ← R]
    exact e
  have e2 : ∀ i e, τ i * f (β.bot i e) = f (β.top i e) * f β.eta ^ (e.val + 1) := by
    intro i e
    have e' := eq_of_poly_lem_213 (n := n) (w := σ.wt (β.bot i e)) h_step_41509 (h.factor i e)
    have L : aux_sym_10157 ξ υ (G σ.aux_decl_918) n (σ.wt (β.bot i e)) (C (π - C (a i)) * N (β.bot i e)) =
        τ i * f (β.bot i e) := by
      rw [← zero_add (σ.wt (β.bot i e)), eq_of_poly_lem_179, eq_of_poly_lem_310]
      simp [hτ, ht, h_step_6366]
    have R : aux_sym_10157 ξ υ (G σ.aux_decl_918) n (σ.wt (β.bot i e)) (N (β.top i e) * N β.eta ^ (e.val + 1)) =
        f (β.top i e) * f β.eta ^ (e.val + 1) := by
      rw [β.aux_sym_10379, eq_of_poly_lem_179, eq_of_poly_lem_119]
    rw [← L, ← R]
    exact e'
  have aux_sym_7858 : ∀ i, f s0 ^ β.M = τ i * f (β.fld_1839 i) +
      ∑ e, f (β.fld_410 i e) * (f (β.top i e) * f (β.bot i e)) := by
    intro i
    have e' := eq_of_poly_lem_213 (n := n) (w := 4 * β.M) h_step_41509 (h.aux_sym_1393 i)
    have L : aux_sym_10157 ξ υ (G σ.aux_decl_918) n (4 * β.M) (N s0 ^ β.M) = f s0 ^ β.M := by
      rw [show 4 * β.M = β.M * 4 by ring, eq_of_poly_lem_119, h_step_6366, h_step_9448]
    have R : aux_sym_10157 ξ υ (G σ.aux_decl_918) n (4 * β.M) (C (π - C (a i)) * N (β.fld_1839 i) +
        ∑ e, N (β.fld_410 i e) * (N (β.top i e) * N (β.bot i e))) =
        τ i * f (β.fld_1839 i) + ∑ e, f (β.fld_410 i e) * (f (β.top i e) * f (β.bot i e)) := by
      rw [eq_of_poly_lem_175, sum_eq_of_poly_finset_lem_10]
      congr 1
      · rw [← β.fld_136 i, ← zero_add (σ.wt (β.fld_1839 i)), eq_of_poly_lem_179, eq_of_poly_lem_310]
        simp [hτ, ht, h_step_6366]
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [← β.fld_21 i e, ← mul_assoc, eq_of_poly_lem_179, eq_of_poly_lem_179, mul_assoc]
    rw [← L, ← R]
    exact e'
  have h_step_1915 : (∏ i, τ i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h_step_31128 i
  have h_step_7264 : (∏ i, τ i) * f s0 ^ β.m ≠ 0 := mul_ne_zero h_step_1915 (pow_ne_zero _ h_step_26379)
  rw [e1] at h_step_7264
  have h_step_39883 : f β.eta ≠ 0 := left_ne_zero_of_mul h_step_7264
  have h_step_14861 : aeval ξ (derivative π) ≠ 0 := right_ne_zero_of_mul h_step_7264
  have hdt : aux_sym_1376 k ξ t = aeval ξ (derivative π) := by
    rw [ht, Derivation.map_aeval, aux_eq_lem_14274 hsep, smul_eq_mul, mul_one]
  have aux_sym_1270 : auxDef_12956 k t := (aux_iff_lem_1412 hsep).2 (hdt ▸ h_step_14861)
  have h_step_35886 : ∀ P, auxDef_1521 k t P = aux_sym_10661 k ξ P + P.aux_sym_61 (aeval ξ (derivative π)) := by
    intro P
    rw [← aux_eq_lem_946 aux_sym_1270, aux_eq_lem_2051 hsep aux_sym_1270, Finsupp.add_apply, aux_eq_lem_1001, hdt]
  have aux_sym_8976 : ∀ (P : aux_sym_360 k K) s, f s ≠ 0 → -(σ.wt s * aux_sym_10661 k ξ P) ≤ P.aux_sym_61 (f s) := by
    intro P s hs
    have := aux_le_lem_434 (P := P) hs (hA.mem s)
    simpa [Finsupp.smul_apply, smul_eq_mul] using this
  have h_step_3624 : ∀ P : aux_sym_360 k K, P.aux_sym_61 (∏ i, τ i) + β.m * P.aux_sym_61 (f s0) =
      P.aux_sym_61 (f β.eta) + P.aux_sym_61 (aeval ξ (derivative π)) := by
    intro P
    have := congrArg P.aux_sym_61 e1
    rwa [P.aux_lem_136 h_step_1915 (pow_ne_zero _ h_step_26379), P.aux_lem_136 h_step_39883 h_step_14861, aux_lem_108] at this
  have h_step_4809 : ∀ P : aux_sym_360 k K, P.1 ξ ≤ 1 → P.aux_sym_61 (f s0) = -(4 * aux_sym_10661 k ξ P) := by
    intro P hP
    have hc := ((hA.aux_sym_7565 σ.aux_decl_918).toAuxStruct170.aux_iff_lem_1540 P).1
      (by rw [← AuxNs38.aux_sym_10431, hA.fld_1807]; exact hP)
    rw [h_step_35424] at hc
    rw [(aux_iff_lem_659 h_step_26379).1 hc]
    simp [Finsupp.smul_apply]
  have hinf : ∀ P : aux_sym_360 k K, ¬P.1 ξ ≤ 1 → P.aux_sym_61 ξ = -1 ∧ P.aux_sym_61 t = -β.d := by
    intro P hP
    have h1 := hA.aux_sym_6812 P
    have h2 : P.aux_sym_61 ξ < 0 := lt_of_not_ge fun c => hP ((P.aux_lem_29087 _).1 c)
    have hξ : P.aux_sym_61 ξ = -1 := by omega
    refine ⟨hξ, ?_⟩
    have e := congrArg (· P) (poly_aeval_eq_lem_24 ξ aux_sym_5293)
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply,
      Finsupp.smul_apply, smul_eq_mul, aux_eq_lem_1001, hξ] at e
    rw [hd] at e
    have aux_sym_6653 : (0 : ℤ) < β.d := by exact_mod_cast β.d_pos
    rw [← ht, show max (- -1 : ℤ) 0 = 1 by norm_num, mul_one] at e
    omega
  have hreg : ∀ P : aux_sym_360 k K, P.1 ξ ≤ 1 → P.1 t ≤ 1 := fun P hP => aeval_le_lem P hP π
  have h_step_2476 : ∀ (P : aux_sym_360 k K) i, P.1 ξ ≤ 1 → P.1 (τ i) ≤ 1 := fun P i hP =>
    P.1.map_sub_le (hreg P hP) (alg_hom_le_lem_15 P _)
  have h_step_32378 : ∀ P : aux_sym_360 k K, P.1 ξ ≤ 1 → 0 ≤ auxDef_1521 k t P := fun P hP =>
    (P.aux_lem_29087 _).2 (aux_le_lem_2068 P (hreg P hP))
  refine ⟨ha, aux_sym_1270, ?_, ?_, hinf⟩
  ·
    intro P hP h_step_27790
    have hu : ∀ i, P.1 (τ i) = 1 := fun i => le_antisymm (h_step_2476 P i hP) (not_lt.1 (h_step_27790 i))
    have hpr : P.aux_sym_61 (∏ i, τ i) = 0 := by
      rw [aux_sym_360.aux_sym_61, map_prod, Finset.prod_eq_one fun i _ => hu i]
      simp
    have h1 := h_step_3624 P
    have h2 := h_step_4809 P hP
    have h3 := aux_sym_8976 P β.eta h_step_39883
    have h4 := h_step_35886 P
    have h5 := h_step_32378 P hP
    have hw := β.fld_2286
    have hw' : ((σ.wt β.eta : ℕ) : ℤ) + 1 = 4 * β.m := by exact_mod_cast hw
    rw [hpr, h2] at h1
    show auxDef_1521 k t P = 0
    have key : auxDef_1521 k t P = -(P.aux_sym_61 (f β.eta) + σ.wt β.eta * aux_sym_10661 k ξ P) := by
      linear_combination h4 - h1 + (aux_sym_10661 k ξ P) * hw'
    linarith
  ·
    intro P i hPi
    have h_step_40212 : P.1 (τ i) < 1 := hPi
    have hP : P.1 ξ ≤ 1 := by
      by_contra hP
      have h1 := (hinf P hP).2
      have hti : t = τ i + algebraMap k K (a i) := by simp [hτ]
      have h2 : P.1 t ≤ 1 := by
        rw [hti]
        exact P.1.map_add_le h_step_40212.le (alg_hom_le_lem_15 P _)
      have := (P.aux_lem_29087 t).2 h2
      have := β.d_pos
      omega
    have hu : ∀ j, j ≠ i → P.1 (τ j) = 1 := by
      intro j hj
      have hij : a i - a j ≠ 0 := sub_ne_zero.2 fun e => hj (ha e).symm
      have hji : τ j = algebraMap k K (a i - a j) + τ i := by
        simp only [hτ, map_sub]
        ring
      rw [hji, Valuation.map_add_eq_of_lt_left, P.2.2 _ hij]
      rw [P.2.2 _ hij]
      exact h_step_40212
    have hpr : P.aux_sym_61 (∏ j, τ j) = P.aux_sym_61 (τ i) := by
      unfold aux_sym_360.aux_sym_61
      rw [map_prod, Finset.prod_eq_single i (fun j _ hj => hu j hj) (fun h => absurd (Finset.mem_univ i) h)]
    have h_step_11745 : 1 ≤ P.aux_sym_61 (τ i) := by
      have := (P.aux_lem_281 (h_step_31128 i)).2 h_step_40212
      omega
    have h0 := h_step_4809 P hP
    have hg0 : f s0 ^ β.M ≠ 0 := pow_ne_zero _ h_step_26379
    have h_step_3196 : P.aux_sym_61 (f s0 ^ β.M) = -(4 * β.M * aux_sym_10661 k ξ P) := by
      rw [aux_lem_108, h0]
      ring
    obtain ⟨e, he0, he⟩ : ∃ e, f (β.fld_410 i e) * (f (β.top i e) * f (β.bot i e)) ≠ 0 ∧
        P.aux_sym_61 (f (β.fld_410 i e) * (f (β.top i e) * f (β.bot i e))) ≤ P.aux_sym_61 (f s0 ^ β.M) := by
      by_contra aux_sym_8036
      push Not at aux_sym_8036
      have hlt : P.1 (τ i * f (β.fld_1839 i) + ∑ e, f (β.fld_410 i e) * (f (β.top i e) * f (β.bot i e))) <
          P.1 (f s0 ^ β.M) := by
        refine Valuation.map_add_lt _ (aux_lem_1355 hg0 fun hc => ?_)
          (Valuation.map_sum_lt _ ((_root_.map_ne_zero _).2 hg0) fun e _ => aux_lem_1355 hg0 (aux_sym_8036 e))
        have hc' := right_ne_zero_of_mul hc
        rw [P.aux_lem_136 (h_step_31128 i) hc', h_step_3196]
        have hl := aux_sym_8976 P (β.fld_1839 i) hc'
        have hw : ((σ.wt (β.fld_1839 i) : ℕ) : ℤ) = 4 * β.M := by exact_mod_cast β.fld_136 i
        rw [hw] at hl
        linarith
      rw [← aux_sym_7858 i] at hlt
      exact lt_irrefl _ hlt
    have hc0 := left_ne_zero_of_mul he0
    have aux_sym_8993 := right_ne_zero_of_mul he0
    have aux_sym_9449 := left_ne_zero_of_mul aux_sym_8993
    have aux_sym_989 := right_ne_zero_of_mul aux_sym_8993
    rw [P.aux_lem_136 hc0 aux_sym_8993, P.aux_lem_136 aux_sym_9449 aux_sym_989, h_step_3196] at he
    have lc := aux_sym_8976 P _ hc0
    have lt := aux_sym_8976 P _ aux_sym_9449
    have lb := aux_sym_8976 P _ aux_sym_989
    have hW : ((σ.wt (β.fld_410 i e) : ℕ) : ℤ) + σ.wt (β.top i e) + σ.wt (β.bot i e) = 4 * β.M := by
      exact_mod_cast β.fld_21 i e
    have h_step_15989 : (σ.wt (β.fld_410 i e) : ℤ) * aux_sym_10661 k ξ P + σ.wt (β.top i e) * aux_sym_10661 k ξ P +
        σ.wt (β.bot i e) * aux_sym_10661 k ξ P = 4 * β.M * aux_sym_10661 k ξ P := by
      rw [← hW]
      ring
    have h_step_4227 : P.aux_sym_61 (f (β.top i e)) = -(σ.wt (β.top i e) * aux_sym_10661 k ξ P) := by linarith
    have h_step_26805 : P.aux_sym_61 (f (β.bot i e)) = -(σ.wt (β.bot i e) * aux_sym_10661 k ξ P) := by linarith
    have hf2 := congrArg P.aux_sym_61 (e2 i e)
    rw [P.aux_lem_136 (h_step_31128 i) aux_sym_989, P.aux_lem_136 aux_sym_9449 (pow_ne_zero _ h_step_39883), aux_lem_108, h_step_4227, h_step_26805] at hf2
    push_cast at hf2
    have hwb : ((σ.wt (β.bot i e) : ℕ) : ℤ) = σ.wt (β.top i e) + (e.val + 1) * σ.wt β.eta := by
      exact_mod_cast β.aux_sym_10379 i e
    have hfac : P.aux_sym_61 (τ i) = (e.val + 1) * (P.aux_sym_61 (f β.eta) + σ.wt β.eta * aux_sym_10661 k ξ P) := by
      linear_combination hf2 + aux_sym_10661 k ξ P * hwb
    have h1 := h_step_3624 P
    rw [hpr, h0] at h1
    have h4 := h_step_35886 P
    have hw' : ((σ.wt β.eta : ℕ) : ℤ) + 1 = 4 * β.m := by exact_mod_cast β.fld_2286
    have key : auxDef_1521 k t P = P.aux_sym_61 (τ i) - (P.aux_sym_61 (f β.eta) + σ.wt β.eta * aux_sym_10661 k ξ P) := by
      linear_combination h4 - h1 + aux_sym_10661 k ξ P * hw'
    have aux_sym_2511 : aux_sym_1376 k P.u (τ i) = aux_sym_1376 k P.u t := by simp [hτ]
    have h_step_27959 : aux_sym_1376 k P.u t ≠ 0 := (aux_iff_lem_1412 (aux_lem_28459 P)).1 aux_sym_1270
    have hb := exp_le_lem_306 P (h_step_31128 i)
    rw [aux_sym_2511, P.aux_eq_lem_12141 h_step_27959, WithZero.exp_le_exp] at hb
    have hq : P.aux_sym_61 (τ i) - 1 ≤ auxDef_1521 k t P := by
      show _ ≤ P.aux_sym_61 (aux_sym_1376 k P.u t)
      linarith
    have h_step_6791 : P.aux_sym_61 (f β.eta) + σ.wt β.eta * aux_sym_10661 k ξ P = 1 := by
      have hle : P.aux_sym_61 (f β.eta) + σ.wt β.eta * aux_sym_10661 k ξ P ≤ 1 := by linarith
      rcases le_or_gt (P.aux_sym_61 (f β.eta) + σ.wt β.eta * aux_sym_10661 k ξ P) 0 with hn | hn
      · have : ((e.val : ℤ) + 1) * (P.aux_sym_61 (f β.eta) + σ.wt β.eta * aux_sym_10661 k ξ P) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
        linarith
      · omega
    refine ⟨e, ?_, ?_, h_step_39883, h_step_6791, ?_, ?_⟩
    · show P.aux_sym_61 (τ i) = _
      rw [hfac, h_step_6791, mul_one]
    · show auxDef_1521 k t P = _
      rw [key, hfac, h_step_6791]
      ring
    · rw [aux_iff_lem_659 aux_sym_9449, h_step_4227]
      simp [Finsupp.smul_apply]
    · rw [aux_iff_lem_659 aux_sym_989, h_step_26805]
      simp [Finsupp.smul_apply]

theorem AuxNs4401.AuxNs364.aux_lem_14109 {β : AuxNs4401 σ} {x : σ.AuxInd2 → k} {y : β.CoeffInd → k}
    (h : AuxNs4401.AuxNs364 y x) (hA : AuxNs38.AuxNs5939 x ξ υ) :
    β.AuxNs4128 ξ (σ.auxDef_284 ξ υ (AuxNs38.aux_sym_4716 x) (AuxNs38.polyDef_198 x)) (AuxNs4401.polyCoeffSumDef_2 y)
      (AuxNs4401.auxDef_7728 y) := by
  have aux_sym_8921 : (∑ j : Fin β.d, monomial j.val (y (.coeff j))).degree < β.d := by
    simpa only [← C_mul_X_pow_eq_monomial] using degree_sum_fin_lt fun j : Fin β.d => y (.coeff j)
  refine h.identities.aux_lem_14109 hA.toAuxStruct20 ?_ fun i j hij => ?_
  · rw [AuxNs4401.polyCoeffSumDef_2, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  · by_contra aux_sym_8036
    have := h.inverse i j aux_sym_8036
    rw [hij, sub_self, zero_mul] at this
    exact zero_ne_one this

end aux_sym_5167.aux_sym_3096
