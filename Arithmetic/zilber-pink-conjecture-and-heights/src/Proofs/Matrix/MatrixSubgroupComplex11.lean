import Proofs.MvPolynomial.MvpolyPolyMatrix232
import Proofs.Measure.MeasurableMeasureIntegrable162
import Proofs.Matrix.MatrixSubgroupComplex13
set_option autoImplicit false
noncomputable section

namespace aux_sym_6671.aux_sym_6966.Q
open Matrix Complex Filter Topology aux_sym_6671.aux_sym_10278
open aux_sym_6671.aux_sym_10665 (aux_sym_364 aux_sym_6806 aux_decl_156 auxDef_10560)
open aux_sym_6671.aux_sym_10665.P (aux_sym_10662 aux_sym_9938 aux_sym_8275 aux_sym_1428 mem_of_complex_lem_2 aux_sym_4150 aux_sym_95)
open Z.aux_sym_9554 (aux_decl_416)
variable {D : AuxStruct54} {x y z : aux_sym_3583 D.n ℝ} {c k : ℕ} {γ : aux_sym_5527 D.n} {ι : Type}

def AuxStruct196 (c : ℕ) (D : AuxStruct54) : Prop := ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < aux_sym_7793 D x y ∧ aux_sym_7793 D x y * (1 + aux_decl_452 D y x / c) ≤ 1 ∧
  1 ≤ aux_sym_7793 D x y * (1 + aux_decl_452 D y x) ^ c ∧ aux_decl_452 D y x = aux_decl_452 D x y ∧ ∀ v, aux_sym_8639 D x v ≤ (1 + √(aux_decl_452 D y x)) ^ c * aux_sym_8639 D y v
def aux_sym_5232 (c : ℕ) (D : AuxStruct54) : Prop := ∀ (ι : Type) (q : ι → aux_sym_3583 D.n ℝ) (δ R : ℝ) (k : ℕ) (s : Finset ι), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 →
  0 ≤ R → c ≤ k → (∀ i, q i ∈ D.X ∧ ∀ j, i ≠ j → δ ≤ aux_decl_452 D (q i) (q j)) → (∀ i ∈ s, R ≤ aux_decl_452 D x (q i)) →
    ∑ i ∈ s, √(aux_sym_7793 D x (q i) ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
theorem aux_eq_zero_lem_2058 : aux_decl_452 D x x = 0 := by simp [aux_decl_452, aux_sym_8639]
theorem aux_sym_4070 (h : auxDef_7120) : auxDef_10688 aux_sym_5232 := fun n => (h n).imp fun c a => ⟨a.1, fun D l ι q δ R k s x hx d0 d1 aux_sym_6612 aux_sym_5653 sep aux_sym_3399 => by
  classical
  rw [← Finset.sum_image (f := fun y => √(aux_sym_7793 D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, aux_eq_zero_lem_2058]))]
  refine a.2 D l δ R k _ x hx d0 d1 aux_sym_6612 aux_sym_5653 fun y m => ?_
  obtain ⟨i, aux_sym_3, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, aux_sym_3399 i aux_sym_3, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
theorem aux_lem_24119 (h : x ∈ D.X) : (D.aux_sym_6532 x).PosDef := (connectedComponentIn_subset _ _ h).2
theorem aux_le_lem_9115 (h : x ∈ D.X) (v : aux_sym_3583 D.n ℝ) : 0 ≤ aux_sym_8639 D x v := (aux_lem_24119 h).posSemidef.dotProduct_mulVec_nonneg v
theorem aux_le_lem_8057 (h : x ∈ D.X) : 0 ≤ aux_decl_452 D x y := aux_le_lem_9115 h _
theorem AuxStruct196.aux_sym_9805 (N : AuxStruct196 c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : aux_decl_452 D x z ≤ 2 * aux_decl_452 D x y + 2 * ((1 + √(aux_decl_452 D x y)) ^ c * aux_decl_452 D y z) := by
  have a := aux_le_lem_9115 hx ((y - x) - (z - y))
  have b := (N x hx y hy).2.2.2.2 (z - y)
  rw [(N x hx y hy).2.2.2.1] at b
  rw [aux_decl_452.eq_1 D x z, ← sub_add_sub_cancel' y x z]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left b zero_le_two))
  rw [aux_decl_452]
  generalize y - x = u at a ⊢
  generalize z - y = v at a ⊢
  simp only [aux_sym_8639, mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at a ⊢
  linarith
theorem aux_eq_lem_15947 : aux_decl_452 D x y = (y - x) ⬝ᵥ D.aux_sym_6532 x *ᵥ (y - x) := rfl
theorem aux_le_lem_5502 (u : aux_sym_3583 D.n ℝ) : 0 ≤ aux_decl_156 D u := norm_nonneg _
attribute [local irreducible] aux_sym_7793 aux_decl_452 aux_sym_10665.aux_decl_156 AuxStruct54.aux_sym_9256
theorem AuxStruct196.aux_sym_7890 (N : AuxStruct196 c D) (hx : x ∈ D.X) (hy : y ∈ D.X) (l : aux_decl_452 D x y ≤ 1) : aux_decl_452 D x z ≤ 2 * aux_decl_452 D x y + 2 * (2 ^ c * aux_decl_452 D y z) :=
  (N.aux_sym_9805 hx hy).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith [Real.sqrt_le_one.2 l]) c) (aux_le_lem_8057 hy)) zero_le_two))
theorem AuxStruct196.aux_lem_507 (N : AuxStruct196 c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : aux_sym_7793 D x y ≤ 1 := (le_mul_of_one_le_right (N x hx y hy).1.le
  (le_add_of_nonneg_right (div_nonneg (aux_le_lem_8057 hy) c.cast_nonneg))).trans (N x hx y hy).2.1
theorem AuxStruct196.aux_sym_158 (N : AuxStruct196 c D) (c0 : 0 < c) (hx : x ∈ D.X) (hy : y ∈ D.X) (hz : z ∈ D.X) :
    aux_sym_7793 D x z ^ c ≤ (2 * (1 + √(aux_decl_452 D y x)) ^ (c + 2) * c) ^ c * aux_sym_7793 D y z := by
  obtain ⟨a0, a1, -, a2, -⟩ := N x hx z hz
  obtain ⟨aux_sym_3389, -, aux_sym_8407, aux_sym_6691, -⟩ := N y hy z hz
  have t := N.aux_sym_9805 (z := z) hy hx
  have d0 := aux_le_lem_8057 (y := z) hx
  have d1 := aux_le_lem_8057 (y := z) hy
  have c1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 c0
  rw [a2, one_add_div (by positivity), ← mul_div_assoc, div_le_one (by positivity)] at a1
  rw [aux_sym_6691] at aux_sym_8407
  nth_rw 1 [← Real.sq_sqrt (aux_le_lem_8057 (y := x) hy)] at t
  have s0 := Real.sqrt_nonneg (aux_decl_452 D y x)
  generalize √(aux_decl_452 D y x) = s at t s0 ⊢
  have aux_sym_3055 := one_le_pow₀ (n := c) (le_add_of_nonneg_right s0 : 1 ≤ 1 + s)
  have e : 1 + aux_decl_452 D y z ≤ 2 * (1 + s) ^ (c + 2) * (c + aux_decl_452 D x z) := by
    rw [pow_add]
    generalize (1 + s) ^ c = w at t aux_sym_3055 ⊢
    calc _ ≤ 2 * (1 * (1 + s) ^ 2) * 1 + 2 * (w * 1) * aux_decl_452 D x z := by nlinarith
      _ ≤ 2 * (w * (1 + s) ^ 2) * c + 2 * (w * (1 + s) ^ 2) * aux_decl_452 D x z := by gcongr; nlinarith
      _ = _ := by ring
  calc _ ≤ aux_sym_7793 D x z ^ c * (aux_sym_7793 D y z * (2 * (1 + s) ^ (c + 2) * (c + aux_decl_452 D x z)) ^ c) := le_mul_of_one_le_right (by positivity)
        (aux_sym_8407.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e c) aux_sym_3389.le))
    _ = (2 * (1 + s) ^ (c + 2) * (aux_sym_7793 D x z * (c + aux_decl_452 D x z))) ^ c * aux_sym_7793 D y z := by
        generalize 2 * (1 + s) ^ (c + 2) = A
        generalize c + aux_decl_452 D x z = B
        ring
    _ ≤ _ := by gcongr
theorem aux_sym_5 {t : ι → ℂ} {a : ℂ} {B : ℝ} (h : HasSum t a) (b : ∀ s : Finset ι, ∑ i ∈ s, ‖t i‖ ≤ B) : ‖a‖ ≤ B :=
  (h.norm_le_of_bounded (summable_of_sum_le (fun _ => norm_nonneg _) b).hasSum fun _ => le_rfl).trans
    (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) b)
theorem aux_le_lem_1472 {g : ℝ} (aux_sym_6713 : 0 ≤ g) (g1 : g ≤ 1) : g ^ k ≤ √(g ^ k) :=
  Real.le_sqrt_of_sq_le (pow_le_of_le_one (by positivity) (pow_le_one₀ aux_sym_6713 g1) two_ne_zero)

variable (cn : auxDef_10560) (aux_sym_2468 : aux_sym_8323)
include cn
theorem aux_eq_lem_4767 (h : auxDef_4889 D.L D.y₀ γ) : aux_decl_452 D (aux_sym_47 γ x) (aux_sym_47 γ y) = aux_decl_452 D x y := by
  have a := ((cn D).2.2.1 γ h).1
  rw [aux_eq_lem_15947, aux_eq_lem_15947, aux_sym_47, aux_sym_47, ← mulVec_sub, aux_sym_10665.P.aux_eq_lem_12043 a, mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_right _ _ a.1,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, nonsing_inv_mul _ a.1, one_mulVec]
def aux_decl_176 (k : ℕ) (p : aux_sym_3583 D.n ℝ) (γ : aux_sym_5527 D.n) (x : aux_sym_3583 D.n ℝ) : ℂ := √(aux_decl_156 D p ^ k) / D.aux_sym_9256 (aux_sym_6806 D p * aux_sym_364 D γ) x ^ k
include aux_sym_2468
theorem norm_ne_zero_lem_16 (h : γ ∈ D.aux_sym_5807 3) (hx : x ∈ D.X) (hy : y ∈ D.X) : D.aux_sym_9256 (aux_sym_6806 D y * aux_sym_364 D γ) x ≠ 0 ∧
    ‖aux_decl_176 k y γ x‖ * √(aux_decl_156 D x ^ k) = √(aux_sym_7793 D x (aux_sym_47 γ⁻¹ y) ^ k) := by
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ D.X, aux_sym_47 γ z = y := ⟨_, aux_sym_9938 (aux_decl_416 (inv_mem h)) hy, aux_sym_2902.aux_sym_3653 γ⁻¹ y⟩
  obtain ⟨-, n, -, e⟩ := (aux_sym_2468 D z hz).2.2.1 x hx
  replace e := e _ ((cn D).2.2.1 γ (aux_decl_416 h))
  rw [aux_sym_10170, aux_sym_10170, show (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = aux_sym_364 D γ from Matrix.ext fun _ _ => ofReal_intCast _] at e
  replace e := (congrArg (· * _) ((aux_sym_8275 cn (aux_decl_416 h) hx).2.1 (aux_sym_6806 D (aux_sym_47 γ z)))).trans e
  have n' := left_ne_zero_of_mul (e.trans_ne n)
  have g := @aux_le_lem_5502 D
  have := norm_ne_zero_iff.2 n'
  have := norm_ne_zero_iff.2 (aux_sym_8275 cn (aux_decl_416 h) hz).1
  refine ⟨n', (Real.sqrt_sq (by positivity)).symm.trans (congrArg _ ?_)⟩
  rw [aux_sym_2902.aux_sym_3653, aux_sym_7793, ← e, ← (aux_sym_8275 cn (aux_decl_416 h) hz).2.2, aux_decl_176, norm_div, norm_mul, norm_star, norm_pow, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, Real.sq_sqrt (pow_nonneg (g _) k), Real.sq_sqrt (pow_nonneg (g _) k),
    pow_right_comm, ← div_pow, ← mul_pow]
  congr 1
  field_simp

theorem aux_sym_5695 (aux_sym_1771 : aux_sym_298.auxDef_11976) (N : AuxStruct196 c D) (c0 : 0 < c) {Γ : Subgroup (aux_sym_5527 D.n)} (le : Γ ≤ D.aux_sym_5807 3) (hy : y ∈ D.X) {e : ℕ}
    (aux_sym_5653 : c * e * 2 ≤ k) (aux_sym_10448 : Summable fun γ : Γ => √(aux_sym_7793 D D.y₀ (aux_sym_47 γ.1⁻¹ y) ^ (e * 2))) :
    aux_sym_2639.complexDef_150 D Γ k fun x => ∑' γ : Γ, aux_decl_176 k y γ.1 x := by
  obtain ⟨ch, -⟩ := aux_sym_1771 D
  obtain ⟨C, n, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨A, aux_sym_2105, hA⟩ := aux_sym_298.aux_sym_3719.aux_sym_8406 (toBilin' (D.aux_sym_6532 D.y₀))
  refine ⟨(aux_sym_10665.P.sum_mem_of_complex_norm_lem_2 ch (q := (c + 2) * c * e + n * k) (fun γ => aux_sym_10665.P.aux_lem_2751 ((aux_sym_10665.P.aux_sym_10006 D).algebraMap_mem _).1 (mem_of_complex_lem_2 cn _).1
    (fun x q => (norm_ne_zero_lem_16 (k := 0) cn aux_sym_2468 (le γ.2) q hy).1) k) (aux_sym_10448.mul_right
      (((2 * (1 + √A * (1 + ‖D.y₀‖)) ^ (c + 2) * c) ^ c) ^ e * |C| ^ k)) fun γ => ⟨by positivity, fun x q => ?_⟩).1,
    fun δ d x q => ?_⟩
  · have m := aux_sym_9938 (aux_decl_416 (inv_mem (le γ.2))) hy
    obtain ⟨aux_sym_6713, g1, -, g2, -⟩ := g x q
    have aux_sym_6612 := (N x q _ m).1
    have r1 := (N _ aux_sym_4150 _ m).1
    have s : 1 + √(aux_decl_452 D D.y₀ x) ≤ (1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖) := by
      rw [add_mul, one_mul, mul_assoc]
      refine add_le_add (aux_sym_95 x) ((Real.sqrt_le_sqrt (((aux_eq_lem_15947.trans (toBilin'_apply' _ _ _).symm).trans_le (le_abs_self _)).trans
        (hA _ _))).trans ?_)
      rw [mul_assoc, Real.sqrt_mul aux_sym_2105.le, Real.sqrt_mul_self (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_le x D.y₀, mul_nonneg (norm_nonneg x) (norm_nonneg D.y₀)])
        (Real.sqrt_nonneg _)
    calc ‖aux_decl_176 k y γ.1 x‖ ≤ ‖aux_decl_176 k y γ.1 x‖ * (√(aux_decl_156 D x ^ k) * (|C| * (1 + ‖x‖) ^ n) ^ k) := le_mul_of_one_le_right (norm_nonneg _)
          ((one_le_pow₀ (g2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
            aux_sym_6713.le))).trans (((mul_pow _ _ k).trans (mul_comm _ _)).trans_le
              (mul_le_mul_of_nonneg_right (aux_le_lem_1472 aux_sym_6713.le g1) (by positivity))))
      _ ≤ ((2 * ((1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖)) ^ (c + 2) * c) ^ c * aux_sym_7793 D D.y₀ (aux_sym_47 γ.1⁻¹ y)) ^ e *
            (|C| * (1 + ‖x‖) ^ n) ^ k := by
          rw [← mul_assoc, (norm_ne_zero_lem_16 cn aux_sym_2468 (le γ.2) q hy).2]
          refine mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (pow_le_pow_of_le_one aux_sym_6612.le (N.aux_lem_507 q m) aux_sym_5653)).trans ?_)
            (by positivity)
          rw [pow_mul, Real.sqrt_sq (by positivity), pow_mul]
          exact pow_le_pow_left₀ (by positivity) ((N.aux_sym_158 c0 q aux_sym_4150 m).trans (by gcongr)) e
      _ = _ := by
          rw [pow_mul _ e, Real.sqrt_sq (by positivity)]
          generalize 1 + √A * (1 + ‖D.y₀‖) = u
          generalize 1 + ‖x‖ = w
          ring
  · rw [← tsum_mul_left, ← (Equiv.mulRight (⟨δ, d⟩ : Γ)).tsum_eq]
    refine tsum_congr fun γ => ?_
    show aux_decl_176 k y γ.1 _ = D.aux_sym_9256 (aux_sym_364 D δ) x ^ k * aux_decl_176 k y (γ.1 * δ) x
    rw [aux_decl_176, aux_decl_176, aux_sym_1428, ← mul_assoc, (aux_sym_8275 cn (aux_decl_416 (le d)) q).2.1, mul_pow, ← div_div,
      mul_div_cancel₀ _ (pow_ne_zero _ (aux_sym_8275 cn (aux_decl_416 (le d)) q).1)]

end aux_sym_6671.aux_sym_6966.Q
