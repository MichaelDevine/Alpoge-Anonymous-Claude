module
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyEq3
public import Proofs.IntermediateField.IntermediateFieldPolyRingHomLt
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem11
public import Proofs.IntermediateField.IntermediateFieldValuationPolyLe16

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [aux_sym_6047 k K] {σ : AuxNs38} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.aux_sym_4509 → k[X][Y]}

private theorem aux_eq_lem_1765 (x : K) (P : aux_sym_360 k K) : (aux_sym_3308 k x)⁻ P = max (-P.aux_sym_61 x) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, aux_eq_lem_1001]

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem aux_le_lem_5258 {D : aux_sym_4569 k K} (h : 0 ≤ D) (P : aux_sym_360 k K) : D P ≤ D.degree := by
  rw [Finsupp.degree_apply]
  by_cases hP : P ∈ D.support
  · exact Finset.single_le_sum (fun Q _ => by simpa using Finsupp.le_def.1 h Q) hP
  · rw [Finsupp.notMem_support_iff.1 hP]
    exact Finset.sum_nonneg fun Q _ => by simpa using Finsupp.le_def.1 h Q

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem aux_ne_zero_lem_769 {n : ℕ} (hk : AuxNs2901 k n) {e : ℤ} (h0 : 0 < e) (hn : e ≤ n) :
    (e : k) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0.le
  rw [Int.cast_natCast]
  exact hk m (by omega) (by omega)

private theorem AuxNs2547.poly_alg_hom_le_lem_4 {x y : K} {G : k[X][Y]} (h : AuxNs2547 x y G)
    (hk : AuxNs2901 k G.natDegree) {P : aux_sym_360 k K} (hx : P.1 x ≤ 1) :
    0 < P.aux_sym_61 (x - algebraMap k K (P.ev x)) ∧ P.aux_sym_61 (x - algebraMap k K (P.ev x)) ≤ G.natDegree ∧
      auxDef_1521 k x P = P.aux_sym_61 (x - algebraMap k K (P.ev x)) - 1 := by
  set t := x - algebraMap k K (P.ev x)
  have aux_sym_9449 : t ≠ 0 := fun e => h.transcendental (by
    rw [show x = algebraMap k K (P.ev x) by rw [← sub_eq_zero]; exact e]; exact isAlgebraic_algebraMap _)
  have hpos : 0 < P.aux_sym_61 t := (P.aux_lem_281 aux_sym_9449).2 (aux_sym_360.aux_lem_12156 P hx)
  have hle : P.aux_sym_61 t ≤ G.natDegree := by
    rw [h.natDegree_eq]; exact finrank_alg_hom_le_lem_2 h.transcendental P _
  refine ⟨hpos, hle, ?_⟩
  have hd : aux_sym_1376 k P.u x = aux_sym_1376 k P.u t := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
  rw [auxDef_1521, hd, (aux_ne_zero_lem_743 P aux_sym_9449 (aux_ne_zero_lem_769 hk hpos hle)).2]

private theorem AuxNs2547.poly_le_lem_154 {x y : K} {G : k[X][Y]} (h : AuxNs2547 x y G)
    (hk : AuxNs2901 k G.natDegree) {P : aux_sym_360 k K} (hx : ¬P.1 x ≤ 1) :
    0 < -P.aux_sym_61 x ∧ -P.aux_sym_61 x ≤ G.natDegree ∧ auxDef_1521 k x P = P.aux_sym_61 x - 1 := by
  have hx0 : x ≠ 0 := fun e => hx (by simp [e])
  have hpos : 0 < -P.aux_sym_61 x := by
    have := (P.aux_lem_29087 x).not.2 hx; omega
  have hle : -P.aux_sym_61 x ≤ G.natDegree := by
    have := aux_le_lem_5258 (negPart_nonneg (aux_sym_3308 k x)) P
    rw [finrank_eq_lem_58 h.transcendental, aux_eq_lem_1765, ← h.natDegree_eq] at this
    omega
  refine ⟨hpos, hle, ?_⟩
  rw [auxDef_1521, (aux_ne_zero_lem_743 P hx0 (by
    rw [show P.aux_sym_61 x = -(-P.aux_sym_61 x) by ring, Int.cast_neg, neg_ne_zero]
    exact aux_ne_zero_lem_769 hk hpos hle)).2]

private theorem AuxNs2547.poly_mem_lem_11 {x y : K} {G : k[X][Y]} (h : AuxNs2547 x y G)
    (hd : AuxNs5989 G.natDegree G) (hk : AuxNs2901 k G.natDegree) (hsep : auxDef_12956 k x) {w : ℕ} (hw : 0 < w)
    {s : K} (hs : s ∈ submoduleDef_147 k x w) :
    s * aevalAeval x y (derivative G) ^ (w * G.natDegree - 1) ∈
      aux_sym_2217 ((((w * G.natDegree - 1) * (G.natDegree - 1) : ℕ) : ℤ) • (aux_sym_3308 k x)⁻) := by
  set n := G.natDegree
  set g := aevalAeval x y (derivative G)
  have hg : g ≠ 0 := h.aux_iff_lem_940.2 hsep
  have hx0 : x ≠ 0 := fun e => h.transcendental (e ▸ isAlgebraic_zero)
  have h_step_54951 : g ∈ aux_sym_2217 (((n - 1 : ℕ) : ℤ) • (aux_sym_3308 k x)⁻) :=
    mem_of_poly_lem_23 hx0 (mem_of_poly_lem_17 hx0 h.monic hd h.aeval_eq_zero) hd.aux_lem_224
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  refine (aux_iff_lem_1910 (mul_ne_zero hs0 (pow_ne_zero _ hg))).2 fun P => ?_
  have h1 := (aux_iff_lem_1910 hs0).1 hs P
  have h2 := (aux_iff_lem_1910 hg).1 h_step_54951 P
  have aux_sym_1930 : 0 < n := h.poly_lt_lem
  set W := w * n - 1 with hW
  simp only [Finsupp.smul_apply, smul_eq_mul, aux_eq_lem_946 hsep, aux_eq_lem_1765] at h1 h2 ⊢
  rw [P.aux_lem_136 hs0 (pow_ne_zero _ hg), ← zpow_natCast, P.aux_eq_lem_11419]
  have hn1 : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  have h_step_30850 : (0 : ℤ) ≤ W := by positivity
  rw [hn1] at h2
  push_cast [hn1]
  by_cases hx : P.1 x ≤ 1
  · have hxo : 0 ≤ P.aux_sym_61 x := (P.aux_lem_29087 x).2 hx
    rw [max_eq_right (by omega)]
    have hy := le_of_poly_lem_2 P h.monic h.aeval_eq_zero hx
    have hg1 : 0 ≤ P.aux_sym_61 g := (P.aux_lem_29087 _).2 (le_of_poly_lem_13 P hx hy _)
    obtain ⟨he0, aux_sym_9403, hdx⟩ := h.poly_alg_hom_le_lem_4 hk hx
    rcases hg1.eq_or_lt with hg0 | hg0
    · have h_step_52168 : AuxNs6688 x y G P := ⟨hx, by rw [P.aux_eq_lem_12141 hg, ← hg0, neg_zero, WithZero.exp_zero]⟩
      have := h_step_52168.eq_zero_of_poly_lem_6 h.monic h.aeval_eq_zero h.aux_sym_5582
      rw [this] at h1
      rw [← hg0]
      simp only [mul_zero, neg_zero, add_zero] at h1 ⊢
      exact h1
    · have h_step_2295 : (W : ℤ) = w * n - 1 := by
        have : 1 ≤ w * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hw.ne' aux_sym_1930.ne')
        omega
      rw [hdx] at h1
      nlinarith [mul_nonneg h_step_30850 (show (0:ℤ) ≤ P.aux_sym_61 g - 1 by omega),
        mul_nonneg (show (0:ℤ) ≤ w by positivity) (show (0:ℤ) ≤ n - P.aux_sym_61 (x - algebraMap k K (P.ev x)) by omega)]
  · obtain ⟨he0, aux_sym_9403, hdx⟩ := h.poly_le_lem_154 hk hx
    rw [max_eq_left (by omega)] at h2 ⊢
    rw [hdx] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 h_step_30850, show (0:ℤ) ≤ w by positivity]

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem aux_mem_lem_1635 {A : aux_sym_4569 k K} {u : K} (hu : u ∈ aux_sym_2217 A) (j : ℕ) : u ^ j ∈ aux_sym_2217 ((j : ℤ) • A) := by
  induction j with
  | zero => simp [exp_iff_lem_10]
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    exact aux_mem_lem_1376 ih hu

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem sum_eq_of_poly_finset_lem_10 {α : Type} (s : Finset α) (x y : K) (G : k[X][Y]) (n w : ℕ) (u : α → k[X][Y]) :
    aux_sym_10157 x y G n w (∑ a ∈ s, u a) = ∑ a ∈ s, aux_sym_10157 x y G n w (u a) := by
  simp only [aux_sym_10157, map_sum, Finset.sum_div]

private theorem aux_mem_lem_2221 {ξ t : K} (hξ : auxDef_12956 k ξ) (ht : auxDef_12956 k t) {w : ℕ} {s : K}
    (hs : s ∈ submoduleDef_147 k ξ w) : s / aux_sym_1376 k ξ t ^ w ∈ submoduleDef_147 k t w := by
  have hD : aux_sym_1376 k ξ t ≠ 0 := (aux_iff_lem_1412 hξ).1 ht
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  rw [submoduleDef_147, aux_iff_lem_1617 hs0] at hs
  rw [submoduleDef_147, aux_iff_lem_1617 (div_ne_zero hs0 (pow_ne_zero _ hD)), aux_eq_lem_2051 hξ ht, div_eq_mul_inv,
    aux_lem_28156 hs0 (inv_ne_zero (pow_ne_zero _ hD)), ← zpow_natCast, ← zpow_neg, aux_eq_lem_4976]
  convert hs using 1
  rw [smul_add, neg_smul]
  abel

private theorem aux_le_lem_6614 {x : K} (hx : auxDef_12956 k x) (P : aux_sym_360 k K) : -(2 * (aux_sym_3308 k x)⁻ P) ≤ auxDef_1521 k x P := by
  rw [aux_eq_lem_1765]
  by_cases h1 : P.1 x ≤ 1
  · have := (P.aux_lem_29087 x).2 h1
    have h0 : 0 ≤ auxDef_1521 k x P := (P.aux_lem_29087 _).2 (aux_le_lem_2068 P h1)
    rw [max_eq_right (by omega)]
    omega
  · have hneg : P.aux_sym_61 x < 0 := by have := (P.aux_lem_29087 x).not.2 h1; omega
    have hx0 : x ≠ 0 := fun e => h1    (by simp [e])
    have hd : aux_sym_1376 k P.u x ≠ 0 :=   (aux_iff_lem_1412 (aux_lem_28459 P)).1 hx
    have aux_sym_6589 := exp_le_lem_306            P hx0
    rw [P.aux_eq_lem_12141 hd, WithZero.exp_le_exp] at aux_sym_6589
    rw [max_eq_left (by omega), auxDef_1521]
    omega

theorem AuxNs2547.poly_lt_lem_13 {x y : K} {G : k[X][Y]} {n : ℕ} (h : AuxNs2547 x y G)
    (hn : G.natDegree = n) (hd : AuxNs5989 n G) (hk : AuxNs2901 k n) {w : ℕ} (hw : 0 < w) {s : K}
    (hs : s ∈ submoduleDef_147 k x w) : ∃ u : k[X][Y], u.degree < n ∧ AuxNs5989 (w * n ^ 2) u ∧ s = aux_sym_10157 x y G n w u := by
  subst hn
  have aux_sym_1930 := h.poly_lt_lem
  have hsep : auxDef_12956 k x := of_finrank_lem_13 h.transcendental h.aux_sym_5582
    (by rw [← h.natDegree_eq]; exact hk _ aux_sym_1930 le_rfl)
  have hg := h.aux_iff_lem_940.2 hsep
  obtain ⟨q, h_step_8192, hqt, hq⟩ := h.poly_lt_lem_7 hd hsep (h.poly_mem_lem_11 hd hk hsep hw hs)
  have hwn : 1 ≤ w * G.natDegree := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hw.ne' aux_sym_1930.ne')
  refine ⟨q, h_step_8192, hqt.mono ?_, ?_⟩
  · obtain ⟨b, hb⟩ : ∃ b, G.natDegree = b + 1 := ⟨_, (Nat.sub_add_cancel aux_sym_1930).symm⟩
    rw [hb] at hwn ⊢
    obtain ⟨a, ha⟩ : ∃ a, w * (b + 1) = a + 1 := ⟨_, (Nat.sub_add_cancel hwn).symm⟩
    rw [ha]
    simp only [Nat.add_sub_cancel]
    have e : a * b + (b + 1) - 1 = a * b + b := by omega
    rw [e, sq, ← mul_assoc, ha]
    nlinarith
  · rw [aux_sym_10157, ← hq, eq_div_iff (pow_ne_zero _ hg), mul_assoc, ← pow_succ, Nat.sub_add_cancel hwn]

namespace AuxNs38

theorem AuxNs1586.poly_eq_lem_171 (h : σ.AuxNs1586 ξ υ G N) (hk : AuxNs2901 k σ.auxDef_1669) (c : σ.Γ) {w : ℕ}
    (hw : 0 < w) {s : K} (hs : s ∈ submoduleDef_147 k ξ w) :
    ∃ u : k[X][Y], AuxNs5989 (w * σ.auxDef_1669 ^ 2) u ∧ s = σ.polyDef_134 ξ υ G N c w u := by
  obtain ⟨-, hξ, -⟩ := h.aux_ne_zero_lem_912
  have hxc := h.aux_sym_4098 c
  have hD : aux_sym_1376 k ξ (σ.aux_sym_10431 ξ υ G N c) ≠ 0 := (aux_iff_lem_1412 hξ).1 hxc
  obtain ⟨u, -, hu, e⟩ := (h.aux_sym_3472 c).poly_lt_lem_13 (h.natDegree_eq c) (h.fld_1937 c) hk hw
    (aux_mem_lem_2221 hξ hxc hs)
  refine ⟨u, hu, ?_⟩
  rw [polyDef_134, ← e, div_mul_cancel₀ _ (pow_ne_zero _ hD)]

private theorem AuxStruct20.aux_lem_22324 (h : σ.AuxStruct20 ξ υ G N) (c : σ.Γ) :
    aux_sym_1376 k ξ (σ.aux_sym_10431 ξ υ G N c) ^ 4 / σ.auxDef_6814 ξ υ G N c 0 ∈
      aux_sym_2217 (((9 : ℕ) : ℤ) • (aux_sym_3308 k (σ.aux_sym_10431 ξ υ G N c))⁻) := by
  obtain ⟨-, hξ, -⟩ := h.aux_lem_30649.aux_ne_zero_lem_912
  have hc := h.aux_sym_7565 c
  have hxc : auxDef_12956 k (σ.aux_sym_10431 ξ υ G N c) := hc.aux_sym_4098
  have hD : aux_sym_1376 k ξ (σ.aux_sym_10431 ξ υ G N c) ≠ 0 := (aux_iff_lem_1412 hξ).1 hxc
  have hs0 := hc.aux_sym_356.1
  refine (aux_iff_lem_1910 (div_ne_zero (pow_ne_zero _ hD) hs0)).2 fun P => ?_
  have e1 := congrArg (· P) hc.aux_sym_8112
  have e2 := congrArg (· P) (aux_eq_lem_2051 hξ hxc)
  have aux_sym_7858 := aux_le_lem_6614 hxc P
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, aux_eq_lem_1001, aux_eq_lem_946 hxc] at e1 e2 ⊢
  rw [div_eq_mul_inv, P.aux_lem_136 (pow_ne_zero _ hD) (inv_ne_zero hs0), ← zpow_natCast, P.aux_eq_lem_11419,
    ← zpow_neg_one, P.aux_eq_lem_11419]
  push_cast at e1 ⊢
  linarith

theorem AuxStruct20.poly_exists_lem_2 (h : σ.AuxStruct20 ξ υ G N) (c : σ.Γ) {u : k[X][Y]}
    (hu : σ.auxDef_6814 ξ υ G N c 0 = σ.polyDef_134 ξ υ G N c 4 u) :
    ∃ V : k[X][Y], AuxNs5989 (σ.auxDef_1669 + 8) V ∧ G c ∣ derivative (G c) ^ (4 * σ.auxDef_1669 + 1) - u * V := by
  obtain ⟨-, hξ, -⟩ := h.aux_lem_30649.aux_ne_zero_lem_912
  have hc := h.aux_sym_7565 c
  have hp := hc.aux_sym_3472
  have hD : aux_sym_1376 k ξ (σ.aux_sym_10431 ξ υ G N c) ≠ 0 := (aux_iff_lem_1412 hξ).1 hc.aux_sym_4098
  have hs0 := hc.aux_sym_356.1
  have hg := hp.aux_iff_lem_940.2 hc.aux_sym_4098
  obtain ⟨q, -, hq, e⟩ := hp.poly_lt_lem_7 hc.fld_1937 hc.aux_sym_4098 (h.aux_lem_22324 c)
  rw [h.natDegree_eq c] at hq
  refine ⟨q, hq.mono (by omega), ?_⟩
  rw [polyDef_134, aux_sym_10157, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hg)] at hu
  rw [← hp.aux_iff_lem_739, map_sub, map_mul, map_pow, ← e, sub_eq_zero, div_mul_eq_mul_div,
    mul_div_assoc', eq_div_iff hs0]
  linear_combination aevalAeval (σ.aux_sym_10431 ξ υ G N c) (σ.aux_sym_2797 ξ υ G N c) (derivative (G c)) * hu

theorem AuxStruct20.poly_sum_exists_lem (h : σ.AuxStruct20 ξ υ G N) (c : σ.Γ) (j : Fin 3) :
    ∃ A : Fin 2 → k[X][Y], (∀ b, AuxNs5989 (3 * σ.auxDef_1669 + 1) (A b)) ∧
      G σ.aux_decl_918 ∣ N (σ.s c j) ^ (4 * σ.auxDef_1669 + 1) -
        ∑ b, σ.auxDef_9070 N (σ.base b) (3 * σ.auxDef_1669 + 1) (A b) *
          (N (σ.s (σ.base b) 0) * σ.polyDef_147 G N (σ.base b)) := by
  have hpc := h.aux_lem_30649
  obtain ⟨hp, hξ, -⟩ := hpc.aux_ne_zero_lem_912
  have hA : (((4 : ℕ) : ℤ) • aux_sym_10661 k ξ).degree = σ.auxDef_1669 := by
    have := (h.aux_sym_7565 c).poly_eq_lem_2
    rw [h.natDegree_eq c] at this
    exact this.symm
  have hg : 2 * aux_sym_2928 k K + 1 ≤ σ.auxDef_1669 := by
    rw [h.aux_sym_9579, auxDef_1669]
    have := σ.two_le
    omega
  obtain ⟨q, q', hq, hq', e⟩ := aux_lem_3018 (h.aux_sym_7565 (σ.base 0)) (h.aux_sym_7565 (σ.base 1)) hA hg h.cover
    le_rfl (aux_mem_lem_1635 ((h.aux_sym_7565 c).mem j) (4 * σ.auxDef_1669 + 1))
  have hm : 4 * σ.auxDef_1669 + 1 - σ.auxDef_1669 = 3 * σ.auxDef_1669 + 1 := by omega
  rw [hm] at hq hq' e
  refine ⟨![q, q'], fun b => by fin_cases b <;> assumption, ?_⟩
  rw [← hp.iff_of_poly_lem_8 hξ σ.auxDef_1669 ((4 * σ.auxDef_1669 + 1) * 4), eq_of_poly_lem_119, sum_eq_of_poly_finset_lem_10,
    Fin.sum_univ_two]
  have e0 := hpc.of_poly_lem_289 (σ.base 0) (3 * σ.auxDef_1669 + 1) q
  have e1 := hpc.of_poly_lem_289 (σ.base 1) (3 * σ.auxDef_1669 + 1) q'
  have p0 := hpc.aux_lem_8403 (σ.base 0)
  have p1 := hpc.aux_lem_8403 (σ.base 1)
  unfold polyDef_167 at e0 e1 p0 p1
  have hw : (4 * σ.auxDef_1669 + 1) * 4 = 4 * (3 * σ.auxDef_1669 + 1) + 4 * σ.auxDef_1669 := by ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hw, eq_of_poly_lem_179, e0, e1, p0, p1]
  exact e

theorem AuxStruct20.aux_sym_1234 (h : σ.AuxStruct20 ξ υ G N) :
    ∃ α ∈ submoduleDef_147 k ξ 40, ∃ γ ∈ submoduleDef_147 k ξ 40, σ.auxDef_6814 ξ υ G N (σ.base 1) 0 ^ 19 =
      α * σ.auxDef_6814 ξ υ G N σ.aux_decl_918 0 ^ 9 + γ * σ.auxDef_6814 ξ υ G N σ.aux_decl_918 0 ^ 8 := by
  obtain ⟨-, hξ, -⟩ := h.aux_lem_30649.aux_ne_zero_lem_912
  have hc0 := h.aux_sym_7565 σ.aux_decl_918
  have hs0 := hc0.aux_sym_356.1
  have h_step_12109 := hc0.aux_sym_8112
  have hx : auxDef_2065 (σ.auxDef_6814 ξ υ G N σ.aux_decl_918) = ξ := h.fld_1807
  rw [hx] at h_step_12109
  set W := aux_sym_10661 k ξ with h_step_33335
  set s0 := σ.auxDef_6814 ξ υ G N σ.aux_decl_918 0 with h_step_33431
  have hloc : ∀ P : aux_sym_360 k K, (P.1 ξ ≤ 1 → 0 ≤ W P ∧ P.aux_sym_61 s0 = -(4 * W P)) ∧
      (¬P.1 ξ ≤ 1 → W P = -2 ∧ P.aux_sym_61 s0 = 1 - 4 * W P) := by
    intro P
    have e := congrArg (· P) h_step_12109
    have hW : W P = auxDef_1521 k ξ P := aux_eq_lem_946 hξ P
    simp only [aux_eq_lem_1765, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, aux_eq_lem_1001] at e
    push_cast at e
    constructor
    · intro hx1
      have := (P.aux_lem_29087 ξ).2 hx1
      have h0 : 0 ≤ auxDef_1521 k ξ P := (P.aux_lem_29087 _).2 (aux_le_lem_2068 P hx1)
      rw [max_eq_right (by omega)] at e
      omega
    · intro hx1
      have hneg : P.aux_sym_61 ξ < 0 := by have := (P.aux_lem_29087 ξ).not.2 hx1; omega
      have h1 : P.aux_sym_61 ξ = -1 := by have := h.aux_sym_6812 P; omega
      have h_step_12211 : ξ ≠ 0 := fun e0 => hx1 (by simp [e0])
      have hd := (aux_ne_zero_lem_743 P h_step_12211 (by rw [h1]; simp)).2
      rw [max_eq_left (by omega)] at e
      have aux_sym_4620 : W P = -2 := by rw [hW, auxDef_1521, hd, h1]; norm_num
      exact ⟨aux_sym_4620, by omega⟩
  have ord_pow : ∀ (P : aux_sym_360 k K) (m : ℕ), P.aux_sym_61 (s0 ^ m) = m * P.aux_sym_61 s0 := fun P m => by
    rw [← zpow_natCast, P.aux_eq_lem_11419]
  have hmem : ∀ m : ℕ, 8 ≤ m → m ≤ 9 → s0 ^ m ∈ aux_sym_2217 ((36 : ℤ) • W) := fun m hm hm' =>
    (aux_iff_lem_1910 (pow_ne_zero _ hs0)).2 fun P => by
      rw [ord_pow, Finsupp.smul_apply, smul_eq_mul]
      by_cases hx1 : P.1 ξ ≤ 1
      · obtain ⟨h0, h1⟩ := (hloc P).1 hx1
        rw [h1]
        have : (m : ℤ) ≤ 9 := by exact_mod_cast hm'
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ 9 - m by omega) h0]
      · obtain ⟨h0, h1⟩ := (hloc P).2 hx1
        rw [h1, h0]
        have : (8 : ℤ) ≤ m := by exact_mod_cast hm
        nlinarith
  have h_step_31574 : ∀ P, AuxNs2323 ((36 : ℤ) • W) (s0 ^ 9) P ∨ AuxNs2323 ((36 : ℤ) • W) (s0 ^ 8) P := fun P => by
    rw [aux_iff_lem_1670 (pow_ne_zero _ hs0), aux_iff_lem_1670 (pow_ne_zero _ hs0), ord_pow, ord_pow,
      Finsupp.smul_apply, smul_eq_mul]
    by_cases hx1 : P.1 ξ ≤ 1
    · left
      rw [((hloc P).1 hx1).2]
      push_cast
      ring
    · right
      obtain ⟨h0, h1⟩ := (hloc P).2 hx1
      rw [h1, h0]
      norm_num
  have hA : (((4 : ℕ) : ℤ) • W).degree = σ.auxDef_1669 := by
    have := hc0.poly_eq_lem_2
    rw [h.natDegree_eq] at this
    exact this.symm
  have aux_sym_8921 : 2 * (aux_sym_2928 k K : ℤ) - 1 ≤ ((76 : ℤ) • W - (36 : ℤ) • W - (36 : ℤ) • W).degree := by
    have e : (76 : ℤ) • W - (36 : ℤ) • W - (36 : ℤ) • W = ((4 : ℕ) : ℤ) • W := by
      rw [← sub_smul, ← sub_smul]
      norm_num
    rw [e, hA, h.aux_sym_9579, auxDef_1669]
    have := σ.two_le
    omega
  have hw : σ.auxDef_6814 ξ υ G N (σ.base 1) 0 ^ 19 ∈ aux_sym_2217 ((76 : ℤ) • W) := by
    have := aux_mem_lem_1635 ((h.aux_sym_7565 (σ.base 1)).mem 0) 19
    rwa [smul_smul] at this
  obtain ⟨_, ⟨f, hf, rfl⟩, _, ⟨f', hf', rfl⟩, e⟩ := Submodule.mem_sup.1
    ((linear_map_eq_lem_52 (hmem 9 (by norm_num) le_rfl) (hmem 8 le_rfl (by norm_num)) (pow_ne_zero _ hs0) (pow_ne_zero _ hs0)
      h_step_31574 aux_sym_8921).le hw)
  have h_step_31637 : (76 : ℤ) • W - (36 : ℤ) • W = ((40 : ℕ) : ℤ) • W := by
    rw [← sub_smul]
    norm_num
  rw [h_step_31637] at hf hf'
  refine ⟨f, hf, f', hf', ?_⟩
  rw [← e]
  simp only [LinearMap.mulLeft_apply]
  ring

end AuxNs38

end aux_sym_5167.aux_sym_3096
