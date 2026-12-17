module
public import Proofs.Polynomial.PolyEqZero
public import Proofs.IntermediateField.IntermediateFieldPolyAlgHom14
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankNeZero2
public import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq17

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [aux_sym_6047 k K] {σ : AuxNs38} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.aux_sym_4509 → k[X][Y]}

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem eq_of_poly_lem_244 (d : ℕ) (q : k[X][Y]) (a b c t : K) (ht : t ≠ 0) :
    aux_decl_932 d q (a / t) (b / t) (c / t) = aux_decl_932 d q a b c / t ^ d := by
  simp only [aux_decl_932, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
  have e : t ^ d = t ^ i * t ^ j * t ^ (d - i - j) := by
    rw [← pow_add, ← pow_add]
    congr 1
    have := Finset.mem_range.1 hj
    have := Finset.mem_range.1 hi
    omega
  rw [e, div_pow, div_pow, div_pow]
  field_simp

namespace AuxNs38

omit [IsAlgClosed k] [aux_sym_6047 k K] in
theorem AuxStruct20.aux_lem_30649 (h : σ.AuxStruct20 ξ υ G N) : σ.AuxNs1586 ξ υ G N := by
  refine ⟨fun c => (h.aux_sym_7565 c).aux_sym_3472.monic, h.natDegree_eq, fun c => ?_, fun c => (h.aux_sym_7565 c).aux_sym_356.1,
    fun c => (h.aux_sym_7565 c).aux_sym_3472, fun c => (h.aux_sym_7565 c).aux_sym_4098, h.fld_1807, h.fld_2242⟩
  have := (h.aux_sym_7565 c).fld_1937
  rwa [h.natDegree_eq c] at this

omit [IsAlgClosed k] [aux_sym_6047 k K] in
theorem AuxNs1586.aux_ne_zero_lem_912 (h : σ.AuxNs1586 ξ υ G N) :
    AuxNs2547 ξ υ (G σ.aux_decl_918) ∧ auxDef_12956 k ξ ∧ aevalAeval ξ υ (derivative (G σ.aux_decl_918)) ≠ 0 := by
  have hp := h.aux_sym_3472 σ.aux_decl_918
  have hs := h.aux_sym_4098 σ.aux_decl_918
  rw [h.fld_1807, h.fld_2242] at hp
  rw [h.fld_1807] at hs
  exact ⟨hp, hs, hp.aux_iff_lem_940.2 hs⟩

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem AuxNs1586.aux_ne_zero_lem_89 (h : σ.AuxNs1586 ξ υ G N) (c : σ.Γ) :
    aevalAeval ξ υ (N (σ.s c 0)) ≠ 0 := by
  intro e
  apply h.ne_zero c
  simp only [auxDef_6814, polyDef_167, aux_sym_10157, e, zero_div]

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem AuxNs1586.aux_lem_206 (h : σ.AuxNs1586 ξ υ G N) (c : σ.Γ) (j : Fin 3) :
    σ.auxDef_6814 ξ υ G N c j / σ.auxDef_6814 ξ υ G N c 0 * aevalAeval ξ υ (N (σ.s c 0)) =
      aevalAeval ξ υ (N (σ.s c j)) := by
  have h1 := h.aux_ne_zero_lem_912.2.2
  have h2 := h.aux_ne_zero_lem_89 c
  simp only [auxDef_6814, polyDef_167, aux_sym_10157]
  field_simp

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem AuxNs1586.aux_eq_lem_14964 (h : σ.AuxNs1586 ξ υ G N) (c : σ.Γ) :
    σ.aux_sym_10431 ξ υ G N c * aevalAeval ξ υ (N (σ.s c 0)) = aevalAeval ξ υ (N (σ.s c 1)) :=
  h.aux_lem_206 c 1

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem AuxNs1586.aux_eq_lem_11684 (h : σ.AuxNs1586 ξ υ G N) (c : σ.Γ) :
    σ.aux_sym_2797 ξ υ G N c * aevalAeval ξ υ (N (σ.s c 0)) = aevalAeval ξ υ (N (σ.s c 2)) :=
  h.aux_lem_206 c 2

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem AuxNs1586.aux_eq_lem_5560 (h : σ.AuxNs1586 ξ υ G N) (c : σ.Γ) :
    aevalAeval ξ υ (σ.polyDef_147 G N c) = aevalAeval ξ υ (N (σ.s c 0)) ^ (σ.auxDef_1669 - 1) *
      aevalAeval (σ.aux_sym_10431 ξ υ G N c) (σ.aux_sym_2797 ξ υ G N c) (derivative (G c)) :=
  eq_of_poly_lem_171 (h.aux_eq_lem_14964 c) (h.aux_eq_lem_11684 c) (h.fld_1937 c).aux_lem_224

private theorem AuxNs1586.aux_eq_lem_14379 (h : σ.AuxNs1586 ξ υ G N) (c : σ.Γ) :
    aevalAeval ξ υ (σ.polyDef_168 G N c) = aevalAeval ξ υ (derivative (G σ.aux_decl_918)) *
      aevalAeval ξ υ (N (σ.s c 0)) ^ 2 * aux_sym_1376 k ξ (σ.aux_sym_10431 ξ υ G N c) := by
  obtain ⟨hp, hξ, -⟩ := h.aux_ne_zero_lem_912
  have hD : ∀ u, aevalAeval ξ υ (aux_decl_499 (G σ.aux_decl_918) u) =
      aevalAeval ξ υ (derivative (G σ.aux_decl_918)) * aux_sym_1376 k ξ (aevalAeval ξ υ u) := fun u => by
    have := eq_of_derivation_poly_lem_8 (aux_sym_1376 k ξ) hp.aeval_eq_zero u
    rwa [aux_eq_lem_14274 hξ, mul_one] at this
  have ha := h.aux_eq_lem_14964 c
  have hx := congrArg (aux_sym_1376 k ξ) ha
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hx
  simp only [polyDef_168, aux_decl_533, map_sub, map_mul, hD]
  linear_combination (-(aevalAeval ξ υ (derivative (G σ.aux_decl_918)) * aevalAeval ξ υ (N (σ.s c 0)))) * hx +
    (aevalAeval ξ υ (derivative (G σ.aux_decl_918)) * aux_sym_1376 k ξ (aevalAeval ξ υ (N (σ.s c 0)))) * ha

private theorem aux_eq_lem_15437 (σ : AuxNs38) : σ.auxDef_1669 = (σ.auxDef_1669 - 1) + 1 := by
  have := σ.two_le
  unfold auxDef_1669
  omega

theorem AuxNs1586.iff_of_poly_lem_16 (h : σ.AuxNs1586 ξ υ G N) (c : σ.Γ) {w : ℕ} (u : k[X][Y]) {u' : k[X][Y]}
    (hu' : AuxNs5989 (w * σ.auxDef_1669 ^ 2) u') :
    σ.AuxNs260 G N c w u u' ↔ σ.polyDef_167 ξ υ G w u = σ.polyDef_134 ξ υ G N c w u' := by
  obtain ⟨hp, -, hy0⟩ := h.aux_ne_zero_lem_912
  have hd := h.aux_ne_zero_lem_89 c
  have hgy : aevalAeval (σ.aux_sym_10431 ξ υ G N c) (σ.aux_sym_2797 ξ υ G N c) (derivative (G c)) ≠ 0 :=
    (h.aux_sym_3472 c).aux_iff_lem_940.2 (h.aux_sym_4098 c)
  rw [AuxNs260, ← hp.aux_iff_lem_739, map_sub, sub_eq_zero]
  simp only [map_mul, map_pow, h.aux_eq_lem_5560 c, h.aux_eq_lem_14379 c,
    eq_of_poly_lem_171 (h.aux_eq_lem_14964 c) (h.aux_eq_lem_11684 c) hu', polyDef_167, polyDef_134, aux_sym_10157]
  obtain ⟨m, hm⟩ : ∃ m, σ.auxDef_1669 = m + 1 := ⟨_, σ.aux_eq_lem_15437⟩
  rw [hm, Nat.add_sub_cancel, div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero _ hy0) (pow_ne_zero _ hgy)]
  refine Iff.trans ?_ (mul_right_inj' (pow_ne_zero (w * ((m + 1) ^ 2 + 2)) hd))
  constructor <;> intro H <;> linear_combination H

theorem AuxNs1586.eq_of_poly_lem_304 (h : σ.AuxNs1586 ξ υ G N) (w : ℕ) (u : k[X][Y]) :
    σ.polyDef_134 ξ υ G N σ.aux_decl_918 w u = σ.polyDef_167 ξ υ G w u := by
  rw [polyDef_134, h.fld_1807, h.fld_2242, aux_eq_lem_14274 h.aux_ne_zero_lem_912.2.1, one_pow, mul_one]

theorem AuxNs1586.exp_of_poly_lem (h : σ.AuxNs1586 ξ υ G N) {c : σ.Γ} {P : aux_sym_360 k K}
    (hP : σ.auxDef_920 ξ υ G N c P) (w : ℕ) (u : k[X][Y]) :
    P.1 (σ.polyDef_134 ξ υ G N c w u) =
      P.1 (aevalAeval (σ.aux_sym_10431 ξ υ G N c) (σ.aux_sym_2797 ξ υ G N c) u) * WithZero.exp (((w : ℤ) • aux_sym_10661 k ξ) P) := by
  obtain ⟨-, hξ, -⟩ := h.aux_ne_zero_lem_912
  have hxc := h.aux_sym_4098 c
  have hD : aux_sym_1376 k ξ (σ.aux_sym_10431 ξ υ G N c) ≠ 0 := (aux_iff_lem_1412 hξ).1 hxc
  have h0 : auxDef_1521 k (σ.aux_sym_10431 ξ υ G N c) P = 0 :=
    AuxNs6688.eq_zero_of_poly_lem_6 hP (h.monic c) (h.aux_sym_3472 c).aeval_eq_zero (h.aux_sym_3472 c).aux_sym_5582
  have aux_sym_2075 := congrArg (fun D : aux_sym_4569 k K => D P) (aux_eq_lem_2051 hξ hxc)
  simp only [Finsupp.add_apply, aux_eq_lem_1001, aux_eq_lem_946 hxc, h0] at aux_sym_2075
  have aux_sym_6589 : P.1 (aux_sym_1376 k ξ (σ.aux_sym_10431 ξ υ G N c)) = WithZero.exp (aux_sym_10661 k ξ P) := by
    rw [aux_sym_360.aux_eq_lem_12141 P hD]
    congr 1
    omega
  obtain ⟨-, hP2⟩ := id hP
  rw [polyDef_134, aux_sym_10157, map_mul, map_div₀, map_pow, map_pow, hP2, one_pow, div_one, aux_sym_6589,
    Finsupp.smul_apply, WithZero.exp_zsmul, zpow_natCast]

theorem AuxNs1586.mem_of_poly_lem_27 (h : σ.AuxNs1586 ξ υ G N)
    (hcov : ∀ P : aux_sym_360 k K, σ.auxDef_920 ξ υ G N (σ.base 0) P ∨ σ.auxDef_920 ξ υ G N (σ.base 1) P) {w : ℕ}
    {u u' : k[X][Y]} (hu : σ.polyDef_167 ξ υ G w u = σ.polyDef_134 ξ υ G N (σ.base 1) w u') :
    σ.polyDef_167 ξ υ G w u ∈ submoduleDef_147 k ξ w := by
  rw [submoduleDef_147, exp_iff_lem_10]
  intro P
  have key : ∀ c, σ.auxDef_920 ξ υ G N c P → ∀ v,
      P.1 (σ.polyDef_134 ξ υ G N c w v) ≤ WithZero.exp (((w : ℤ) • aux_sym_10661 k ξ) P) := by
    intro c hc v
    rw [h.exp_of_poly_lem hc]
    obtain ⟨hx1, -⟩ := id hc
    have hy1 := le_of_poly_lem_2 P (h.monic c) (h.aux_sym_3472 c).aeval_eq_zero hx1
    exact mul_le_of_le_one_left' (le_of_poly_lem_13 P hx1 hy1 v)
  rcases hcov P with hc | hc
  · rw [← h.eq_of_poly_lem_304]
    exact key _ hc u
  · rw [hu]
    exact key _ hc u'

omit [IsAlgClosed k] [aux_sym_6047 k K] in
theorem AuxNs1586.aux_lem_8403 (h : σ.AuxNs1586 ξ υ G N) (c : σ.Γ) :
    σ.polyDef_167 ξ υ G (4 * σ.auxDef_1669) (N (σ.s c 0) * σ.polyDef_147 G N c) =
      polyDef_216 (σ.auxDef_6814 ξ υ G N c) (G c) := by
  have hy0 := h.aux_ne_zero_lem_912.2.2
  rw [polyDef_216, h.natDegree_eq c, polyDef_167, aux_sym_10157, map_mul, h.aux_eq_lem_5560 c]
  simp only [auxDef_6814, polyDef_167, aux_sym_10157]
  obtain ⟨m, hm⟩ : ∃ m, σ.auxDef_1669 = m + 1 := ⟨_, σ.aux_eq_lem_15437⟩
  rw [hm, Nat.add_sub_cancel, div_pow, ← pow_mul]
  ring

omit [IsAlgClosed k] [aux_sym_6047 k K] in
theorem AuxNs1586.of_poly_lem_289 (h : σ.AuxNs1586 ξ υ G N) (c : σ.Γ) (d : ℕ) (q : k[X][Y]) :
    σ.polyDef_167 ξ υ G (4 * d) (σ.auxDef_9070 N c d q) =
      aux_decl_932 d q (σ.auxDef_6814 ξ υ G N c 0) (σ.auxDef_6814 ξ υ G N c 1) (σ.auxDef_6814 ξ υ G N c 2) := by
  have hy0 := h.aux_ne_zero_lem_912.2.2
  simp only [auxDef_6814, polyDef_167, aux_sym_10157, auxDef_9070, eq_of_alg_hom_lem_80]
  rw [eq_of_poly_lem_244 _ _ _ _ _ _ (pow_ne_zero _ hy0), ← pow_mul]
  congr 2
  ring

omit [IsAlgClosed k] [aux_sym_6047 k K] in
theorem eq_of_poly_lem_250 {N' : σ.aux_sym_4509 → k[X][Y]} (hN : ∀ c j, N' (σ.s c j) = N (σ.s c j)) :
    σ.auxDef_6814 ξ υ G N' = σ.auxDef_6814 ξ υ G N := by
  funext c j
  simp only [auxDef_6814, hN]

omit [IsAlgClosed k] [aux_sym_6047 k K] in
theorem AuxStruct20.congr (h : σ.AuxStruct20 ξ υ G N) {N' : σ.aux_sym_4509 → k[X][Y]} (hN : ∀ c j, N' (σ.s c j) = N (σ.s c j))
    (hmem : ∀ s, σ.auxDef_284 ξ υ G N' s ∈ submoduleDef_147 k ξ (σ.wt s)) : σ.AuxStruct20 ξ υ G N' := by
  have e : σ.auxDef_6814 ξ υ G N' = σ.auxDef_6814 ξ υ G N := eq_of_poly_lem_250 hN
  refine ⟨h.aux_sym_9579, h.natDegree_eq, fun c => ?_, ?_, ?_, hmem, fun P => ?_, h.aux_sym_6812⟩
  · rw [e]
    exact h.aux_sym_7565 c
  · simp only [aux_sym_10431, e]
    exact h.fld_1807
  · simp only [aux_sym_2797, e]
    exact h.fld_2242
  · simp only [auxDef_920, aux_sym_10431, aux_sym_2797, e]
    exact h.cover P

end AuxNs38

omit [IsAlgClosed k] [aux_sym_6047 k K] in
theorem eq_of_poly_lem_179 (x y : K) (G : k[X][Y]) (n w w' : ℕ) (u u' : k[X][Y]) :
    aux_sym_10157 x y G n (w + w') (u * u') = aux_sym_10157 x y G n w u * aux_sym_10157 x y G n w' u' := by
  rw [aux_sym_10157, aux_sym_10157, aux_sym_10157, map_mul, add_mul, pow_add, mul_div_mul_comm]

omit [IsAlgClosed k] [aux_sym_6047 k K] in
theorem eq_of_poly_lem_119 (x y : K) (G : k[X][Y]) (n w m : ℕ) (u : k[X][Y]) :
    aux_sym_10157 x y G n (m * w) (u ^ m) = aux_sym_10157 x y G n w u ^ m := by
  rw [aux_sym_10157, aux_sym_10157, map_pow, div_pow, ← pow_mul]
  congr 2
  ring

omit [IsAlgClosed k] [aux_sym_6047 k K] in
theorem sum_eq_of_poly_finset_lem_5 {α : Type} (s : Finset α) (x y : K) (G : k[X][Y]) (n w : ℕ) (t : α → k)
    (u : α → k[X][Y]) : aux_sym_10157 x y G n w (∑ a ∈ s, t a • u a) = ∑ a ∈ s, t a • aux_sym_10157 x y G n w (u a) := by
  simp only [aux_sym_10157, map_sum, map_smul, Finset.sum_div, smul_div_assoc]

omit [IsAlgClosed k] [aux_sym_6047 k K] in
theorem AuxNs2547.iff_of_poly_lem_8 {x y : K} {G : k[X][Y]} (h : AuxNs2547 x y G) (hx : auxDef_12956 k x)
    (n w : ℕ) (u u' : k[X][Y]) : aux_sym_10157 x y G n w u = aux_sym_10157 x y G n w u' ↔ G ∣ u - u' := by
  have hy := h.aux_iff_lem_940.2 hx
  rw [aux_sym_10157, aux_sym_10157, div_left_inj' (pow_ne_zero _ hy), ← sub_eq_zero, ← map_sub, h.aux_iff_lem_739]

end aux_sym_5167.aux_sym_3096
