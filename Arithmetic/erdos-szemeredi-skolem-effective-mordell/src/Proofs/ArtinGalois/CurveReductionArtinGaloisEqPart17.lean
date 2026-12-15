module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart2
public import Proofs.ArtinGalois.CurveReductionDerivDegNat
public import Proofs.ArtinGalois.CurveReductionDegAbsMem
public import Proofs.ArtinGalois.CurveReductionLeMvpolyPolyPart2

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [CoreArithmeticNs2252 k K] {σ : WittSubspaceNs8} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.CoreArithmeticStepNs2 → k[X][Y]}

private theorem artin_galois_eq_lem_1014 (x : K) (P : CoreArithmeticNs226 k K) : (val_iff_lem_160 k x)⁻ P = max (-P.nat_deg_exists_lem x) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, supp_eq_lem_4]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem supp_deg_ne_zero_lem {D : CoreArithmeticNs1746 k K} (h : 0 ≤ D) (P : CoreArithmeticNs226 k K) : D P ≤ D.degree := by
  rw [Finsupp.degree_apply]
  by_cases hP : P ∈ D.support
  · exact Finset.single_le_sum (fun Q _ => by simpa using Finsupp.le_def.1 h Q) hP
  · rw [Finsupp.notMem_support_iff.1 hP]
    exact Finset.sum_nonneg fun Q _ => by simpa using Finsupp.le_def.1 h Q

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem artin_galois_ne_zero_lem_572 {n : ℕ} (hk : ArtinGaloisNs1268 k n) {e : ℤ} (h0 : 0 < e) (hn : e ≤ n) :
    (e : k) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0.le
  rw [Int.cast_natCast]
  exact hk m (by omega) (by omega)

private theorem ArtinGaloisNs1122.nat_deg_le_lem_142 {x y : K} {G : k[X][Y]} (h : ArtinGaloisNs1122 x y G)
    (hk : ArtinGaloisNs1268 k G.natDegree) {P : CoreArithmeticNs226 k K} (hx : P.1 x ≤ 1) :
    0 < P.nat_deg_exists_lem (x - algebraMap k K (P.ev x)) ∧ P.nat_deg_exists_lem (x - algebraMap k K (P.ev x)) ≤ G.natDegree ∧
      artinGaloisDef_216 k x P = P.nat_deg_exists_lem (x - algebraMap k K (P.ev x)) - 1 := by
  set t := x - algebraMap k K (P.ev x)
  have matrix_linear_exists_lem_1318 : t ≠ 0 := fun e => h.transcendental (by
    rw [show x = algebraMap k K (P.ev x) by rw [← sub_eq_zero]; exact e]; exact isAlgebraic_algebraMap _)
  have hpos : 0 < P.nat_deg_exists_lem t := (P.val_lt_lem_2 matrix_linear_exists_lem_1318).2 (CoreArithmeticNs226.schemes_curves_le_lem_178 P hx)
  have hle : P.nat_deg_exists_lem t ≤ G.natDegree := by
    rw [h.natDegree_eq]; exact finrank_le_lem_216 h.transcendental P _
  refine ⟨hpos, hle, ?_⟩
  have hd : matrixLinearDef_196 k P.u x = matrixLinearDef_196 k P.u t := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
  rw [artinGaloisDef_216, hd, (artin_galois_ne_zero_lem_544 P matrix_linear_exists_lem_1318 (artin_galois_ne_zero_lem_572 hk hpos hle)).2]

private theorem ArtinGaloisNs1122.nat_deg_le_lem_238 {x y : K} {G : k[X][Y]} (h : ArtinGaloisNs1122 x y G)
    (hk : ArtinGaloisNs1268 k G.natDegree) {P : CoreArithmeticNs226 k K} (hx : ¬P.1 x ≤ 1) :
    0 < -P.nat_deg_exists_lem x ∧ -P.nat_deg_exists_lem x ≤ G.natDegree ∧ artinGaloisDef_216 k x P = P.nat_deg_exists_lem x - 1 := by
  have hx0 : x ≠ 0 := fun e => hx (by simp [e])
  have hpos : 0 < -P.nat_deg_exists_lem x := by
    have := (P.val_eq_zero_lem_16 x).not.2 hx; omega
  have hle : -P.nat_deg_exists_lem x ≤ G.natDegree := by
    have := supp_deg_ne_zero_lem (negPart_nonneg (val_iff_lem_160 k x)) P
    rw [finrank_deg_eq_lem_2 h.transcendental, artin_galois_eq_lem_1014, ← h.natDegree_eq] at this
    omega
  refine ⟨hpos, hle, ?_⟩
  rw [artinGaloisDef_216, (artin_galois_ne_zero_lem_544 P hx0 (by
    rw [show P.nat_deg_exists_lem x = -(-P.nat_deg_exists_lem x) by ring, Int.cast_neg, neg_ne_zero]
    exact artin_galois_ne_zero_lem_572 hk hpos hle)).2]

private theorem ArtinGaloisNs1122.deriv_nat_deg_mem_lem {x y : K} {G : k[X][Y]} (h : ArtinGaloisNs1122 x y G)
    (hd : ArtinGaloisNs2758 G.natDegree G) (hk : ArtinGaloisNs1268 k G.natDegree) (hsep : IsDerivCoeffExistsPred2 k x) {w : ℕ} (hw : 0 < w)
    {s : K} (hs : s ∈ submoduleDef_316 k x w) :
    s * aevalAeval x y (derivative G) ^ (w * G.natDegree - 1) ∈
      matrixDef_200 ((((w * G.natDegree - 1) * (G.natDegree - 1) : ℕ) : ℤ) • (val_iff_lem_160 k x)⁻) := by
  set n := G.natDegree
  set g := aevalAeval x y (derivative G)
  have hg : g ≠ 0 := h.deriv_iff_lem_8.2 hsep
  have hx0 : x ≠ 0 := fun e => h.transcendental (e ▸ isAlgebraic_zero)
  have h_ideal_mem_hyp_64 : g ∈ matrixDef_200 (((n - 1 : ℕ) : ℤ) • (val_iff_lem_160 k x)⁻) :=
    artin_galois_mem_lem_1054 hx0 (artin_galois_mem_of_nat_deg_lem_2 hx0 h.monic hd h.aeval_eq_zero) hd.mvpoly_poly_deriv_mem_lem
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  refine (artin_galois_iff_lem_798 (mul_ne_zero hs0 (pow_ne_zero _ hg))).2 fun P => ?_
  have h1 := (artin_galois_iff_lem_798 hs0).1 hs P
  have h2 := (artin_galois_iff_lem_798 hg).1 h_ideal_mem_hyp_64 P
  have core_arithmetic_le_lem_1142 : 0 < n := h.nat_deg_lt_lem
  set W := w * n - 1 with hW
  simp only [Finsupp.smul_apply, smul_eq_mul, artin_galois_ne_zero_lem_34 hsep, artin_galois_eq_lem_1014] at h1 h2 ⊢
  rw [P.artin_galois_ne_zero_lem_4 hs0 (pow_ne_zero _ hg), ← zpow_natCast, P.artin_galois_eq_zero_lem_668]
  have hn1 : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  have h_prod_ne_zero_hyp_6 : (0 : ℤ) ≤ W := by positivity
  rw [hn1] at h2
  push_cast [hn1]
  by_cases hx : P.1 x ≤ 1
  · have hxo : 0 ≤ P.nat_deg_exists_lem x := (P.val_eq_zero_lem_16 x).2 hx
    rw [max_eq_right (by omega)]
    have hy := artin_galois_le_lem_34 P h.monic h.aeval_eq_zero hx
    have hg1 : 0 ≤ P.nat_deg_exists_lem g := (P.val_eq_zero_lem_16 _).2 (artin_galois_le_lem_358 P hx hy _)
    obtain ⟨he0, abs_exists_lem_488, hdx⟩ := h.nat_deg_le_lem_142 hk hx
    rcases hg1.eq_or_lt with hg0 | hg0
    · have h_step_hyp_58940 : ArtinGaloisNs3078 x y G P := ⟨hx, by rw [P.sum_eq_zero_lem_206 hg, ← hg0, neg_zero, WithZero.exp_zero]⟩
      have := h_step_hyp_58940.artin_galois_eq_zero_lem_84 h.monic h.aeval_eq_zero h.artin_galois_eq_lem_5068
      rw [this] at h1
      rw [← hg0]
      simp only [mul_zero, neg_zero, add_zero] at h1 ⊢
      exact h1
    · have h_mem_hyp_204 : (W : ℤ) = w * n - 1 := by
        have : 1 ≤ w * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hw.ne' core_arithmetic_le_lem_1142.ne')
        omega
      rw [hdx] at h1
      nlinarith [mul_nonneg h_prod_ne_zero_hyp_6 (show (0:ℤ) ≤ P.nat_deg_exists_lem g - 1 by omega),
        mul_nonneg (show (0:ℤ) ≤ w by positivity) (show (0:ℤ) ≤ n - P.nat_deg_exists_lem (x - algebraMap k K (P.ev x)) by omega)]
  · obtain ⟨he0, abs_exists_lem_488, hdx⟩ := h.nat_deg_le_lem_238 hk hx
    rw [max_eq_left (by omega)] at h2 ⊢
    rw [hdx] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 h_prod_ne_zero_hyp_6, show (0:ℤ) ≤ w by positivity]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem abs_sum_mem_lem_26 {A : CoreArithmeticNs1746 k K} {u : K} (hu : u ∈ matrixDef_200 A) (j : ℕ) : u ^ j ∈ matrixDef_200 ((j : ℤ) • A) := by
  induction j with
  | zero => simp [artin_galois_iff_lem_392]
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    exact artin_galois_mem_lem_690 ih hu

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem sum_mem_lem_894 {α : Type} (s : Finset α) (x y : K) (G : k[X][Y]) (n w : ℕ) (u : α → k[X][Y]) :
    derivDef_126 x y G n w (∑ a ∈ s, u a) = ∑ a ∈ s, derivDef_126 x y G n w (u a) := by
  simp only [derivDef_126, map_sum, Finset.sum_div]

private theorem artin_galois_mem_lem_1128 {ξ t : K} (hξ : IsDerivCoeffExistsPred2 k ξ) (ht : IsDerivCoeffExistsPred2 k t) {w : ℕ} {s : K}
    (hs : s ∈ submoduleDef_316 k ξ w) : s / matrixLinearDef_196 k ξ t ^ w ∈ submoduleDef_316 k t w := by
  have hD : matrixLinearDef_196 k ξ t ≠ 0 := (artin_galois_iff_lem_552 hξ).1 ht
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  rw [submoduleDef_316, artin_galois_iff_lem_658 hs0] at hs
  rw [submoduleDef_316, artin_galois_iff_lem_658 (div_ne_zero hs0 (pow_ne_zero _ hD)), artin_galois_eq_lem_1198 hξ ht, div_eq_mul_inv,
    witt_subspace_ne_zero_lem_262 hs0 (inv_ne_zero (pow_ne_zero _ hD)), ← zpow_natCast, ← zpow_neg, artin_galois_iff_lem_230]
  convert hs using 1
  rw [smul_add, neg_smul]
  abel

private theorem artin_galois_le_lem_2356 {x : K} (hx : IsDerivCoeffExistsPred2 k x) (P : CoreArithmeticNs226 k K) : -(2 * (val_iff_lem_160 k x)⁻ P) ≤ artinGaloisDef_216 k x P := by
  rw [artin_galois_eq_lem_1014]
  by_cases h1 : P.1 x ≤ 1
  · have := (P.val_eq_zero_lem_16 x).2 h1
    have h0 : 0 ≤ artinGaloisDef_216 k x P := (P.val_eq_zero_lem_16 _).2 (artin_galois_le_lem_686 P h1)
    rw [max_eq_right (by omega)]
    omega
  · have hneg : P.nat_deg_exists_lem x < 0 := by have := (P.val_eq_zero_lem_16 x).not.2 h1; omega
    have hx0 : x ≠ 0 := fun e => h1    (by simp [e])
    have hd : matrixLinearDef_196 k P.u x ≠ 0 :=   (artin_galois_iff_lem_552 (artin_galois_exists_lem_894 P)).1 hx
    have core_arithmetic_eq_lem_15176 := artin_galois_le_lem_3214            P hx0
    rw [P.sum_eq_zero_lem_206 hd, WithZero.exp_le_exp] at core_arithmetic_eq_lem_15176
    rw [max_eq_left (by omega), artinGaloisDef_216]
    omega

theorem ArtinGaloisNs1122.deg_lt_of_nat_deg_lem_2 {x y : K} {G : k[X][Y]} {n : ℕ} (h : ArtinGaloisNs1122 x y G)
    (hn : G.natDegree = n) (hd : ArtinGaloisNs2758 n G) (hk : ArtinGaloisNs1268 k n) {w : ℕ} (hw : 0 < w) {s : K}
    (hs : s ∈ submoduleDef_316 k x w) : ∃ u : k[X][Y], u.degree < n ∧ ArtinGaloisNs2758 (w * n ^ 2) u ∧ s = derivDef_126 x y G n w u := by
  subst hn
  have core_arithmetic_le_lem_1142 := h.nat_deg_lt_lem
  have hsep : IsDerivCoeffExistsPred2 k x := artin_galois_prop_of_finrank_lem_14 h.transcendental h.artin_galois_eq_lem_5068
    (by rw [← h.natDegree_eq]; exact hk _ core_arithmetic_le_lem_1142 le_rfl)
  have hg := h.deriv_iff_lem_8.2 hsep
  obtain ⟨q, h_step_hyp_9328, hqt, hq⟩ := h.deriv_deg_nat_deg_lt_lem_2 hd hsep (h.deriv_nat_deg_mem_lem hd hk hsep hw hs)
  have hwn : 1 ≤ w * G.natDegree := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hw.ne' core_arithmetic_le_lem_1142.ne')
  refine ⟨q, h_step_hyp_9328, hqt.mono ?_, ?_⟩
  · obtain ⟨b, hb⟩ : ∃ b, G.natDegree = b + 1 := ⟨_, (Nat.sub_add_cancel core_arithmetic_le_lem_1142).symm⟩
    rw [hb] at hwn ⊢
    obtain ⟨a, ha⟩ : ∃ a, w * (b + 1) = a + 1 := ⟨_, (Nat.sub_add_cancel hwn).symm⟩
    rw [ha]
    simp only [Nat.add_sub_cancel]
    have e : a * b + (b + 1) - 1 = a * b + b := by omega
    rw [e, sq, ← mul_assoc, ha]
    nlinarith
  · rw [derivDef_126, ← hq, eq_div_iff (pow_ne_zero _ hg), mul_assoc, ← pow_succ, Nat.sub_add_cancel hwn]

namespace WittSubspaceNs8

theorem ArtinGaloisNs640.artin_galois_eq_lem_8896 (h : σ.ArtinGaloisNs640 ξ υ G N) (hk : ArtinGaloisNs1268 k σ.coreArithmeticDef_362) (c : σ.Γ) {w : ℕ}
    (hw : 0 < w) {s : K} (hs : s ∈ submoduleDef_316 k ξ w) :
    ∃ u : k[X][Y], ArtinGaloisNs2758 (w * σ.coreArithmeticDef_362 ^ 2) u ∧ s = σ.artinGaloisDef_1016 ξ υ G N c w u := by
  obtain ⟨-, hξ, -⟩ := h.deriv_ne_zero_lem_48
  have hxc := h.IsMvpolyPolyExistsPred114 c
  have hD : matrixLinearDef_196 k ξ (σ.artinGaloisDef_1550 ξ υ G N c) ≠ 0 := (artin_galois_iff_lem_552 hξ).1 hxc
  obtain ⟨u, -, hu, e⟩ := (h.CombinatoricsGraphNs350 c).deg_lt_of_nat_deg_lem_2 (h.natDegree_eq c) (h.nat_deg_fld_2 c) hk hw
    (artin_galois_mem_lem_1128 hξ hxc hs)
  refine ⟨u, hu, ?_⟩
  rw [artinGaloisDef_1016, ← e, div_mul_cancel₀ _ (pow_ne_zero _ hD)]

private theorem MatrixLinearNs52.polynomial_rings_eq_zero_of_val_lem (h : σ.MatrixLinearNs52 ξ υ G N) (c : σ.Γ) :
    matrixLinearDef_196 k ξ (σ.artinGaloisDef_1550 ξ υ G N c) ^ 4 / σ.artinGaloisDef_798 ξ υ G N c 0 ∈
      matrixDef_200 (((9 : ℕ) : ℤ) • (val_iff_lem_160 k (σ.artinGaloisDef_1550 ξ υ G N c))⁻) := by
  obtain ⟨-, hξ, -⟩ := h.nat_deg_eq_lem_198.deriv_ne_zero_lem_48
  have hc := h.artin_galois_eq_lem_7100 c
  have hxc : IsDerivCoeffExistsPred2 k (σ.artinGaloisDef_1550 ξ υ G N c) := hc.IsMvpolyPolyExistsPred114
  have hD : matrixLinearDef_196 k ξ (σ.artinGaloisDef_1550 ξ υ G N c) ≠ 0 := (artin_galois_iff_lem_552 hξ).1 hxc
  have hs0 := hc.matrix_linear_ne_zero_lem_18.1
  refine (artin_galois_iff_lem_798 (div_ne_zero (pow_ne_zero _ hD) hs0)).2 fun P => ?_
  have e1 := congrArg (· P) hc.combinatorics_graph_eq_lem_4602
  have e2 := congrArg (· P) (artin_galois_eq_lem_1198 hξ hxc)
  have matrix_linear_eq_lem_9940 := artin_galois_le_lem_2356 hxc P
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, supp_eq_lem_4, artin_galois_ne_zero_lem_34 hxc] at e1 e2 ⊢
  rw [div_eq_mul_inv, P.artin_galois_ne_zero_lem_4 (pow_ne_zero _ hD) (inv_ne_zero hs0), ← zpow_natCast, P.artin_galois_eq_zero_lem_668,
    ← zpow_neg_one, P.artin_galois_eq_zero_lem_668]
  push_cast at e1 ⊢
  linarith

theorem MatrixLinearNs52.deriv_dvd_lem_4 (h : σ.MatrixLinearNs52 ξ υ G N) (c : σ.Γ) {u : k[X][Y]}
    (hu : σ.artinGaloisDef_798 ξ υ G N c 0 = σ.artinGaloisDef_1016 ξ υ G N c 4 u) :
    ∃ V : k[X][Y], ArtinGaloisNs2758 (σ.coreArithmeticDef_362 + 8) V ∧ G c ∣ derivative (G c) ^ (4 * σ.coreArithmeticDef_362 + 1) - u * V := by
  obtain ⟨-, hξ, -⟩ := h.nat_deg_eq_lem_198.deriv_ne_zero_lem_48
  have hc := h.artin_galois_eq_lem_7100 c
  have hp := hc.CombinatoricsGraphNs350
  have hD : matrixLinearDef_196 k ξ (σ.artinGaloisDef_1550 ξ υ G N c) ≠ 0 := (artin_galois_iff_lem_552 hξ).1 hc.IsMvpolyPolyExistsPred114
  have hs0 := hc.matrix_linear_ne_zero_lem_18.1
  have hg := hp.deriv_iff_lem_8.2 hc.IsMvpolyPolyExistsPred114
  obtain ⟨q, -, hq, e⟩ := hp.deriv_deg_nat_deg_lt_lem_2 hc.nat_deg_fld_2 hc.IsMvpolyPolyExistsPred114 (h.polynomial_rings_eq_zero_of_val_lem c)
  rw [h.natDegree_eq c] at hq
  refine ⟨q, hq.mono (by omega), ?_⟩
  rw [artinGaloisDef_1016, derivDef_126, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hg)] at hu
  rw [← hp.polynomial_rings_iff_lem_186, map_sub, map_mul, map_pow, ← e, sub_eq_zero, div_mul_eq_mul_div,
    mul_div_assoc', eq_div_iff hs0]
  linear_combination aevalAeval (σ.artinGaloisDef_1550 ξ υ G N c) (σ.artinGaloisDef_428 ξ υ G N c) (derivative (G c)) * hu

theorem MatrixLinearNs52.sum_dvd_lem_8 (h : σ.MatrixLinearNs52 ξ υ G N) (c : σ.Γ) (j : Fin 3) :
    ∃ A : Fin 2 → k[X][Y], (∀ b, ArtinGaloisNs2758 (3 * σ.coreArithmeticDef_362 + 1) (A b)) ∧
      G σ.polynomial_rings_eq_lem_6236 ∣ N (σ.s c j) ^ (4 * σ.coreArithmeticDef_362 + 1) -
        ∑ b, σ.coreArithmeticDef_1896 N (σ.base b) (3 * σ.coreArithmeticDef_362 + 1) (A b) *
          (N (σ.s (σ.base b) 0) * σ.derivDef_90 G N (σ.base b)) := by
  have hpc := h.nat_deg_eq_lem_198
  obtain ⟨hp, hξ, -⟩ := hpc.deriv_ne_zero_lem_48
  have hA : (((4 : ℕ) : ℤ) • submoduleSuppDef k ξ).degree = σ.coreArithmeticDef_362 := by
    have := (h.artin_galois_eq_lem_7100 c).coeff_nat_deg_eq_lem
    rw [h.natDegree_eq c] at this
    exact this.symm
  have hg : 2 * genus k K + 1 ≤ σ.coreArithmeticDef_362 := by
    rw [h.finrank_mem_lem_8, coreArithmeticDef_362]
    have := σ.two_le
    omega
  obtain ⟨q, q', hq, hq', e⟩ := artin_galois_eq_of_deg_lem (h.artin_galois_eq_lem_7100 (σ.base 0)) (h.artin_galois_eq_lem_7100 (σ.base 1)) hA hg h.cover
    le_rfl (abs_sum_mem_lem_26 ((h.artin_galois_eq_lem_7100 c).mem j) (4 * σ.coreArithmeticDef_362 + 1))
  have hm : 4 * σ.coreArithmeticDef_362 + 1 - σ.coreArithmeticDef_362 = 3 * σ.coreArithmeticDef_362 + 1 := by omega
  rw [hm] at hq hq' e
  refine ⟨![q, q'], fun b => by fin_cases b <;> assumption, ?_⟩
  rw [← hp.artin_galois_iff_lem_128 hξ σ.coreArithmeticDef_362 ((4 * σ.coreArithmeticDef_362 + 1) * 4), artin_galois_eq_lem_4288, sum_mem_lem_894,
    Fin.sum_univ_two]
  have e0 := hpc.artin_galois_eq_lem_10310 (σ.base 0) (3 * σ.coreArithmeticDef_362 + 1) q
  have e1 := hpc.artin_galois_eq_lem_10310 (σ.base 1) (3 * σ.coreArithmeticDef_362 + 1) q'
  have p0 := hpc.artin_galois_eq_lem_2582 (σ.base 0)
  have p1 := hpc.artin_galois_eq_lem_2582 (σ.base 1)
  unfold artinGaloisDef_1272 at e0 e1 p0 p1
  have hw : (4 * σ.coreArithmeticDef_362 + 1) * 4 = 4 * (3 * σ.coreArithmeticDef_362 + 1) + 4 * σ.coreArithmeticDef_362 := by ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hw, artin_galois_eq_lem_6374, e0, e1, p0, p1]
  exact e

theorem MatrixLinearNs52.convex_measure_exists_lem_48 (h : σ.MatrixLinearNs52 ξ υ G N) :
    ∃ α ∈ submoduleDef_316 k ξ 40, ∃ γ ∈ submoduleDef_316 k ξ 40, σ.artinGaloisDef_798 ξ υ G N (σ.base 1) 0 ^ 19 =
      α * σ.artinGaloisDef_798 ξ υ G N σ.polynomial_rings_eq_lem_6236 0 ^ 9 + γ * σ.artinGaloisDef_798 ξ υ G N σ.polynomial_rings_eq_lem_6236 0 ^ 8 := by
  obtain ⟨-, hξ, -⟩ := h.nat_deg_eq_lem_198.deriv_ne_zero_lem_48
  have hc0 := h.artin_galois_eq_lem_7100 σ.polynomial_rings_eq_lem_6236
  have hs0 := hc0.matrix_linear_ne_zero_lem_18.1
  have h_norm_mem_hyp_2 := hc0.combinatorics_graph_eq_lem_4602
  have hx : artinGaloisDef_278 (σ.artinGaloisDef_798 ξ υ G N σ.polynomial_rings_eq_lem_6236) = ξ := h.prop_fld_1428
  rw [hx] at h_norm_mem_hyp_2
  set W := submoduleSuppDef k ξ with h_eq_hyp_5796
  set s0 := σ.artinGaloisDef_798 ξ υ G N σ.polynomial_rings_eq_lem_6236 0 with h_step_hyp_37852
  have hloc : ∀ P : CoreArithmeticNs226 k K, (P.1 ξ ≤ 1 → 0 ≤ W P ∧ P.nat_deg_exists_lem s0 = -(4 * W P)) ∧
      (¬P.1 ξ ≤ 1 → W P = -2 ∧ P.nat_deg_exists_lem s0 = 1 - 4 * W P) := by
    intro P
    have e := congrArg (· P) h_norm_mem_hyp_2
    have hW : W P = artinGaloisDef_216 k ξ P := artin_galois_ne_zero_lem_34 hξ P
    simp only [artin_galois_eq_lem_1014, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, supp_eq_lem_4] at e
    push_cast at e
    constructor
    · intro hx1
      have := (P.val_eq_zero_lem_16 ξ).2 hx1
      have h0 : 0 ≤ artinGaloisDef_216 k ξ P := (P.val_eq_zero_lem_16 _).2 (artin_galois_le_lem_686 P hx1)
      rw [max_eq_right (by omega)] at e
      omega
    · intro hx1
      have hneg : P.nat_deg_exists_lem ξ < 0 := by have := (P.val_eq_zero_lem_16 ξ).not.2 hx1; omega
      have h1 : P.nat_deg_exists_lem ξ = -1 := by have := h.discr_log_prime_le_lem P; omega
      have h_ne_zero_hyp_416 : ξ ≠ 0 := fun e0 => hx1 (by simp [e0])
      have hd := (artin_galois_ne_zero_lem_544 P h_ne_zero_hyp_416 (by rw [h1]; simp)).2
      rw [max_eq_left (by omega)] at e
      have val_fld_2744 : W P = -2 := by rw [hW, artinGaloisDef_216, hd, h1]; norm_num
      exact ⟨val_fld_2744, by omega⟩
  have ord_pow : ∀ (P : CoreArithmeticNs226 k K) (m : ℕ), P.nat_deg_exists_lem (s0 ^ m) = m * P.nat_deg_exists_lem s0 := fun P m => by
    rw [← zpow_natCast, P.artin_galois_eq_zero_lem_668]
  have hmem : ∀ m : ℕ, 8 ≤ m → m ≤ 9 → s0 ^ m ∈ matrixDef_200 ((36 : ℤ) • W) := fun m hm hm' =>
    (artin_galois_iff_lem_798 (pow_ne_zero _ hs0)).2 fun P => by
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
  have h_supp_mem_hyp_54 : ∀ P, ArtinGaloisNs998 ((36 : ℤ) • W) (s0 ^ 9) P ∨ ArtinGaloisNs998 ((36 : ℤ) • W) (s0 ^ 8) P := fun P => by
    rw [artin_galois_iff_lem_682 (pow_ne_zero _ hs0), artin_galois_iff_lem_682 (pow_ne_zero _ hs0), ord_pow, ord_pow,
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
  have hA : (((4 : ℕ) : ℤ) • W).degree = σ.coreArithmeticDef_362 := by
    have := hc0.coeff_nat_deg_eq_lem
    rw [h.natDegree_eq] at this
    exact this.symm
  have IsPolyCoeffNatDegLePred6 : 2 * (genus k K : ℤ) - 1 ≤ ((76 : ℤ) • W - (36 : ℤ) • W - (36 : ℤ) • W).degree := by
    have e : (76 : ℤ) • W - (36 : ℤ) • W - (36 : ℤ) • W = ((4 : ℕ) : ℤ) • W := by
      rw [← sub_smul, ← sub_smul]
      norm_num
    rw [e, hA, h.finrank_mem_lem_8, coreArithmeticDef_362]
    have := σ.two_le
    omega
  have hw : σ.artinGaloisDef_798 ξ υ G N (σ.base 1) 0 ^ 19 ∈ matrixDef_200 ((76 : ℤ) • W) := by
    have := abs_sum_mem_lem_26 ((h.artin_galois_eq_lem_7100 (σ.base 1)).mem 0) 19
    rwa [smul_smul] at this
  obtain ⟨_, ⟨f, hf, rfl⟩, _, ⟨f', hf', rfl⟩, e⟩ := Submodule.mem_sup.1
    ((artin_galois_eq_of_deg_lem_14 (hmem 9 (by norm_num) le_rfl) (hmem 8 le_rfl (by norm_num)) (pow_ne_zero _ hs0) (pow_ne_zero _ hs0)
      h_supp_mem_hyp_54 IsPolyCoeffNatDegLePred6).le hw)
  have h_eq_hyp_5498 : (76 : ℤ) • W - (36 : ℤ) • W = ((40 : ℕ) : ℤ) • W := by
    rw [← sub_smul]
    norm_num
  rw [h_eq_hyp_5498] at hf hf'
  refine ⟨f, hf, f', hf', ?_⟩
  rw [← e]
  simp only [LinearMap.mulLeft_apply]
  ring

end WittSubspaceNs8

end Arithmetic2.CurveReduction
