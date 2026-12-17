import Mathlib
import Proofs.Measure.MeasurableMeasureIntegrable162
import Proofs.MvPolynomial.MvpolyPolyMatrix232
import Proofs.Matrix.MatrixSubgroupComplex13
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278
open Matrix Complex Filter Topology
open W hiding AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806 auxDef_10560)
open aux_sym_10665.P (aux_sym_10662 aux_sym_9938 aux_sym_8275 aux_sym_1428 mem_of_complex_lem_2 aux_sym_4150 aux_sym_95 aux_sym_324)
open Z.aux_sym_9554 (aux_decl_416)

section h_step_244
variable {D : AuxStruct54} {x y z : aux_sym_3583 D.n ℝ} {c k : ℕ} {γ : aux_sym_5527 D.n} {ι : Type}

def AuxNs5942 (c : ℕ) (D : AuxStruct54) : Prop := ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < aux_sym_7793 D x y ∧ aux_sym_7793 D x y * (1 + aux_decl_452 D y x / c) ≤ 1 ∧
  1 ≤ aux_sym_7793 D x y * (1 + aux_decl_452 D y x) ^ c ∧ aux_decl_452 D y x = aux_decl_452 D x y ∧ ∀ v, aux_sym_8639 D x v ≤ (1 + √(aux_decl_452 D y x)) ^ c * aux_sym_8639 D y v
def finsetSumDef_92 (c : ℕ) (D : AuxStruct54) : Prop := ∀ (ι : Type) (q : ι → aux_sym_3583 D.n ℝ) (δ R : ℝ) (k : ℕ) (s : Finset ι), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 →
  0 ≤ R → c ≤ k → (∀ i, q i ∈ D.X ∧ ∀ j, i ≠ j → δ ≤ aux_decl_452 D (q i) (q j)) → (∀ i ∈ s, R ≤ aux_decl_452 D x (q i)) →
    ∑ i ∈ s, √(aux_sym_7793 D x (q i) ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
theorem aux_eq_zero_lem_551 : aux_decl_452 D x x = 0 := by simp [aux_decl_452, aux_sym_8639]
theorem aux_lem_2445 (h : auxDef_7120) : auxDef_10688 finsetSumDef_92 := fun n => (h n).imp fun c a => ⟨a.1, fun D l ι q δ R k s x hx d0 d1 aux_sym_6612 aux_sym_5653 sep aux_sym_3399 => by
  classical
  rw [← Finset.sum_image (f := fun y => √(aux_sym_7793 D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, aux_eq_zero_lem_551]))]
  refine a.2 D l δ R k _ x hx d0 d1 aux_sym_6612 aux_sym_5653 fun y m => ?_
  obtain ⟨i, aux_sym_3, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, aux_sym_3399 i aux_sym_3, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
theorem aux_lem_2486 (h : x ∈ D.X) : (D.aux_sym_6532 x).PosDef := (connectedComponentIn_subset _ _ h).2
theorem aux_le_lem_3502 (h : x ∈ D.X) (v : aux_sym_3583 D.n ℝ) : 0 ≤ aux_sym_8639 D x v := (aux_lem_2486 h).posSemidef.dotProduct_mulVec_nonneg v
theorem aux_le_lem_1818 (h : x ∈ D.X) : 0 ≤ aux_decl_452 D x y := aux_le_lem_3502 h _
theorem AuxNs5942.aux_sym_9805 (N : AuxNs5942 c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : aux_decl_452 D x z ≤ 2 * aux_decl_452 D x y + 2 * ((1 + √(aux_decl_452 D x y)) ^ c * aux_decl_452 D y z) := by
  have a := aux_le_lem_3502 hx ((y - x) - (z - y))
  have b := (N x hx y hy).2.2.2.2 (z - y)
  rw [(N x hx y hy).2.2.2.1] at b
  rw [aux_decl_452.eq_1 D x z, ← sub_add_sub_cancel' y x z]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left b zero_le_two))
  rw [aux_decl_452]
  generalize y - x = u at a ⊢
  generalize z - y = v at a ⊢
  simp only [aux_sym_8639, mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at a ⊢
  linarith
theorem aux_eq_lem_3174 : aux_decl_452 D x y = (y - x) ⬝ᵥ D.aux_sym_6532 x *ᵥ (y - x) := rfl
theorem aux_le_lem_1288 (u : aux_sym_3583 D.n ℝ) : 0 ≤ aux_decl_156 D u := norm_nonneg _
attribute [local irreducible] aux_sym_7793 aux_decl_452 aux_sym_10665.aux_decl_156 AuxStruct54.aux_sym_9256
theorem AuxNs5942.aux_sym_7890 (N : AuxNs5942 c D) (hx : x ∈ D.X) (hy : y ∈ D.X) (l : aux_decl_452 D x y ≤ 1) : aux_decl_452 D x z ≤ 2 * aux_decl_452 D x y + 2 * (2 ^ c * aux_decl_452 D y z) :=
  (N.aux_sym_9805 hx hy).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith [Real.sqrt_le_one.2 l]) c) (aux_le_lem_1818 hy)) zero_le_two))
theorem AuxNs5942.aux_lem_507 (N : AuxNs5942 c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : aux_sym_7793 D x y ≤ 1 := (le_mul_of_one_le_right (N x hx y hy).1.le
  (le_add_of_nonneg_right (div_nonneg (aux_le_lem_1818 hy) c.cast_nonneg))).trans (N x hx y hy).2.1
theorem AuxNs5942.aux_sym_158 (N : AuxNs5942 c D) (c0 : 0 < c) (hx : x ∈ D.X) (hy : y ∈ D.X) (hz : z ∈ D.X) :
    aux_sym_7793 D x z ^ c ≤ (2 * (1 + √(aux_decl_452 D y x)) ^ (c + 2) * c) ^ c * aux_sym_7793 D y z := by
  obtain ⟨a0, a1, -, a2, -⟩ := N x hx z hz
  obtain ⟨aux_sym_3389, -, aux_sym_8407, aux_sym_6691, -⟩ := N y hy z hz
  have t := N.aux_sym_9805 (z := z) hy hx
  have d0 := aux_le_lem_1818 (y := z) hx
  have d1 := aux_le_lem_1818 (y := z) hy
  have c1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 c0
  rw [a2, one_add_div (by positivity), ← mul_div_assoc, div_le_one (by positivity)] at a1
  rw [aux_sym_6691] at aux_sym_8407
  nth_rw 1 [← Real.sq_sqrt (aux_le_lem_1818 (y := x) hy)] at t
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
theorem norm_le_of_complex_finset_lem_5 {t : ι → ℂ} {a : ℂ} {B : ℝ} (h : HasSum t a) (b : ∀ s : Finset ι, ∑ i ∈ s, ‖t i‖ ≤ B) : ‖a‖ ≤ B :=
  (h.norm_le_of_bounded (summable_of_sum_le (fun _ => norm_nonneg _) b).hasSum fun _ => le_rfl).trans
    (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) b)
theorem aux_le_lem_3832 {g : ℝ} (aux_sym_6713 : 0 ≤ g) (g1 : g ≤ 1) : g ^ k ≤ √(g ^ k) :=
  Real.le_sqrt_of_sq_le (pow_le_of_le_one (by positivity) (pow_le_one₀ aux_sym_6713 g1) two_ne_zero)

variable (cn : auxDef_10560) (aux_sym_2468 : aux_sym_8323)
include cn
theorem aux_eq_lem_7766 (h : auxDef_4889 D.L D.y₀ γ) : aux_decl_452 D (aux_sym_47 γ x) (aux_sym_47 γ y) = aux_decl_452 D x y := by
  have a := ((cn D).2.2.1 γ h).1
  rw [aux_eq_lem_3174, aux_eq_lem_3174, aux_sym_47, aux_sym_47, ← mulVec_sub, aux_sym_10665.P.aux_eq_lem_12043 a, mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_right _ _ a.1,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, nonsing_inv_mul _ a.1, one_mulVec]
def complexDef_516 (k : ℕ) (p : aux_sym_3583 D.n ℝ) (γ : aux_sym_5527 D.n) (x : aux_sym_3583 D.n ℝ) : ℂ := √(aux_decl_156 D p ^ k) / D.aux_sym_9256 (aux_sym_6806 D p * aux_sym_364 D γ) x ^ k
include aux_sym_2468
theorem norm_ne_zero_lem (h : γ ∈ D.aux_sym_5807 3) (hx : x ∈ D.X) (hy : y ∈ D.X) : D.aux_sym_9256 (aux_sym_6806 D y * aux_sym_364 D γ) x ≠ 0 ∧
    ‖complexDef_516 k y γ x‖ * √(aux_decl_156 D x ^ k) = √(aux_sym_7793 D x (aux_sym_47 γ⁻¹ y) ^ k) := by
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ D.X, aux_sym_47 γ z = y := ⟨_, aux_sym_9938 (aux_decl_416 (inv_mem h)) hy, aux_sym_2902.aux_sym_3653 γ⁻¹ y⟩
  obtain ⟨-, n, -, e⟩ := (aux_sym_2468 D z hz).2.2.1 x hx
  replace e := e _ ((cn D).2.2.1 γ (aux_decl_416 h))
  rw [aux_sym_10170, aux_sym_10170, show (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = aux_sym_364 D γ from Matrix.ext fun _ _ => ofReal_intCast _] at e
  replace e := (congrArg (· * _) ((aux_sym_8275 cn (aux_decl_416 h) hx).2.1 (aux_sym_6806 D (aux_sym_47 γ z)))).trans e
  have n' := left_ne_zero_of_mul (e.trans_ne n)
  have g := @aux_le_lem_1288 D
  have := norm_ne_zero_iff.2 n'
  have := norm_ne_zero_iff.2 (aux_sym_8275 cn (aux_decl_416 h) hz).1
  refine ⟨n', (Real.sqrt_sq (by positivity)).symm.trans (congrArg _ ?_)⟩
  rw [aux_sym_2902.aux_sym_3653, aux_sym_7793, ← e, ← (aux_sym_8275 cn (aux_decl_416 h) hz).2.2, complexDef_516, norm_div, norm_mul, norm_star, norm_pow, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, Real.sq_sqrt (pow_nonneg (g _) k), Real.sq_sqrt (pow_nonneg (g _) k),
    pow_right_comm, ← div_pow, ← mul_pow]
  congr 1
  field_simp


omit cn aux_sym_2468 in
theorem of_complex_lem_800 {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : D.aux_sym_8435 f) (hg : D.aux_sym_8435 g) : D.aux_sym_8435 fun x => f x * g x := by
  obtain ⟨φ, a, b⟩ := hf
  obtain ⟨φ', a', b'⟩ := hg
  exact ⟨fun v => φ v * φ' v, a.mul a', fun y hy => congrArg₂ (· * ·) (b y hy) (b' y hy)⟩

theorem sum_of_subgroup_complex_lem (aux_sym_1771 : aux_sym_298.auxDef_11976) (N : AuxNs5942 c D) (c0 : 0 < c) {Γ : Subgroup (aux_sym_5527 D.n)} (le : Γ ≤ D.aux_sym_5807 3) (hy : y ∈ D.X)
    {e : ℕ} (aux_sym_5653 : c * e * 2 ≤ k) (aux_sym_10448 : Summable fun γ : Γ => √(aux_sym_7793 D D.y₀ (aux_sym_47 γ.1⁻¹ y) ^ (e * 2)))
    {ψ : aux_sym_3583 D.n ℝ → ℂ} (hψ : ψ ∈ D.aux_sym_4913) {B : ℝ} (h_step_15697 : ∀ x ∈ D.X, ‖ψ x‖ ≤ B) :
    aux_sym_2639.complexDef_150 D Γ k fun x => ∑' γ : Γ, ψ (aux_sym_47 γ.1 x) * complexDef_516 k y γ.1 x := by
  obtain ⟨ch, -⟩ := aux_sym_1771 D
  obtain ⟨C, n, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨A, aux_sym_2105, hA⟩ := aux_sym_298.aux_sym_3719.aux_sym_8406 (toBilin' (D.aux_sym_6532 D.y₀))
  have aux_sym_9577 : 0 ≤ B := (norm_nonneg _).trans (h_step_15697 _ aux_sym_4150)
  have tb : ∀ (γ : Γ), ∀ x ∈ D.X, ‖complexDef_516 k y γ.1 x‖ ≤ √(aux_sym_7793 D D.y₀ (aux_sym_47 γ.1⁻¹ y) ^ (e * 2)) *
      (((2 * (1 + √A * (1 + ‖D.y₀‖)) ^ (c + 2) * c) ^ c) ^ e * |C| ^ k) * (1 + ‖x‖) ^ ((c + 2) * c * e + n * k) := by
    intro γ x q
    have m := aux_sym_9938 (aux_decl_416 (inv_mem (le γ.2))) hy
    obtain ⟨aux_sym_6713, g1, -, g2, -⟩ := g x q
    have aux_sym_6612 := (N x q _ m).1
    have r1 := (N _ aux_sym_4150 _ m).1
    have s : 1 + √(aux_decl_452 D D.y₀ x) ≤ (1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖) := by
      rw [add_mul, one_mul, mul_assoc]
      refine add_le_add (aux_sym_95 x) ((Real.sqrt_le_sqrt (((aux_eq_lem_3174.trans (toBilin'_apply' _ _ _).symm).trans_le (le_abs_self _)).trans
        (hA _ _))).trans ?_)
      rw [mul_assoc, Real.sqrt_mul aux_sym_2105.le, Real.sqrt_mul_self (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_le x D.y₀, mul_nonneg (norm_nonneg x) (norm_nonneg D.y₀)])
        (Real.sqrt_nonneg _)
    calc ‖complexDef_516 k y γ.1 x‖ ≤ ‖complexDef_516 k y γ.1 x‖ * (√(aux_decl_156 D x ^ k) * (|C| * (1 + ‖x‖) ^ n) ^ k) := le_mul_of_one_le_right (norm_nonneg _)
          ((one_le_pow₀ (g2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
            aux_sym_6713.le))).trans (((mul_pow _ _ k).trans (mul_comm _ _)).trans_le
              (mul_le_mul_of_nonneg_right (aux_le_lem_3832 aux_sym_6713.le g1) (by positivity))))
      _ ≤ ((2 * ((1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖)) ^ (c + 2) * c) ^ c * aux_sym_7793 D D.y₀ (aux_sym_47 γ.1⁻¹ y)) ^ e *
            (|C| * (1 + ‖x‖) ^ n) ^ k := by
          rw [← mul_assoc, (norm_ne_zero_lem cn aux_sym_2468 (le γ.2) q hy).2]
          refine mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (pow_le_pow_of_le_one aux_sym_6612.le (N.aux_lem_507 q m) aux_sym_5653)).trans ?_)
            (by positivity)
          rw [pow_mul, Real.sqrt_sq (by positivity), pow_mul]
          exact pow_le_pow_left₀ (by positivity) ((N.aux_sym_158 c0 q aux_sym_4150 m).trans (by gcongr)) e
      _ = _ := by
          rw [pow_mul _ e, Real.sqrt_sq (by positivity)]
          generalize 1 + √A * (1 + ‖D.y₀‖) = u
          generalize 1 + ‖x‖ = w
          ring
  refine ⟨(aux_sym_10665.P.sum_mem_of_complex_norm_lem_2 ch (F := fun (γ : Γ) x => ψ (aux_sym_47 γ.1 x) * complexDef_516 k y γ.1 x) (q := (c + 2) * c * e + n * k)
    (fun γ => of_complex_lem_800 (aux_sym_10665.P.aux_mem_lem_2071 ch (aux_decl_416 (le γ.2)) hψ).1 (aux_sym_10665.P.aux_lem_2751 ((aux_sym_10665.P.aux_sym_10006 D).algebraMap_mem _).1
      (mem_of_complex_lem_2 cn _).1 (fun x q => (norm_ne_zero_lem (k := 0) cn aux_sym_2468 (le γ.2) q hy).1) k))
    ((aux_sym_10448.mul_right (((2 * (1 + √A * (1 + ‖D.y₀‖)) ^ (c + 2) * c) ^ c) ^ e * |C| ^ k)).mul_left B)
    fun γ => ⟨mul_nonneg aux_sym_9577 (by positivity), fun x q => ?_⟩).1, fun δ d x q => ?_⟩
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul (h_step_15697 _ (aux_sym_9938 (aux_decl_416 (le γ.2)) q)) (tb γ x q) (norm_nonneg _) aux_sym_9577
  · rw [← tsum_mul_left, ← (Equiv.mulRight (⟨δ, d⟩ : Γ)).tsum_eq]
    refine tsum_congr fun γ => ?_
    show ψ (aux_sym_47 γ.1 (aux_sym_47 δ x)) * complexDef_516 k y γ.1 (aux_sym_47 δ x) =
      D.aux_sym_9256 (aux_sym_364 D δ) x ^ k * (ψ (aux_sym_47 (γ.1 * δ) x) * complexDef_516 k y (γ.1 * δ) x)
    rw [aux_sym_10662, complexDef_516, complexDef_516, aux_sym_1428, ← mul_assoc (aux_sym_6806 D y), (aux_sym_8275 cn (aux_decl_416 (le d)) q).2.1, mul_pow, ← div_div,
      mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero _ (aux_sym_8275 cn (aux_decl_416 (le d)) q).1)]

end h_step_244

theorem aux_le_lem_3283 (K V k : ℕ) (K1 : 1 ≤ K) (aux_sym_9435 : 1 ≤ V) (hk : 16 * 32 ^ 3 * K * V ^ 4 ≤ k) :
    (K : ℝ) * k ^ 3 ≤ (1 + 1 / (V : ℝ)) ^ (k / 4) := by
  obtain ⟨j, hj⟩ : ∃ j, j = k / 16 := ⟨_, rfl⟩
  have a1 : 32 ^ 3 * K * V ^ 4 * 16 ≤ k := le_of_eq_of_le (by ring) hk
  have aux_sym_7167 : 32 ^ 3 * K * V ^ 4 ≤ j := hj ▸ (Nat.le_div_iff_mul_le (by norm_num)).2 a1
  have p1 : 1 ≤ 32 ^ 3 * K * V ^ 4 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have aux_sym_8598 : k ≤ 32 * j := by omega
  have h4 : 4 * j ≤ k / 4 := by omega
  have nat : K * k ^ 3 * V ^ 4 ≤ j ^ 4 := calc
    K * k ^ 3 * V ^ 4 ≤ K * (32 * j) ^ 3 * V ^ 4 := by gcongr
    _ = (32 ^ 3 * K * V ^ 4) * j ^ 3 := by ring
    _ ≤ j * j ^ 3 := by gcongr
    _ = j ^ 4 := by ring
  have aux_sym_1489 : (0 : ℝ) < V := by exact_mod_cast aux_sym_9435
  have h1 : (K : ℝ) * k ^ 3 ≤ ((j : ℝ) / V) ^ 4 := by
    rw [div_pow, le_div_iff₀ (by positivity)]; exact_mod_cast nat
  have aux_sym_1850 : (0 : ℝ) ≤ 1 / V := div_nonneg zero_le_one aux_sym_1489.le
  have h2 : (j : ℝ) / V ≤ (1 + 1 / (V : ℝ)) ^ j := by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 1 / V) j
    rw [mul_one_div] at this
    linarith
  calc (K : ℝ) * k ^ 3 ≤ ((j : ℝ) / V) ^ 4 := h1
    _ ≤ ((1 + 1 / (V : ℝ)) ^ j) ^ 4 := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) aux_sym_1489.le) h2 4
    _ = (1 + 1 / (V : ℝ)) ^ (4 * j) := by rw [← pow_mul, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ (by linarith) h4

theorem aux_le_lem_4600 {a g s S B : ℝ} (a0 : 0 ≤ a) (aux_sym_6713 : 0 ≤ g) (s1 : 1 / 2 ≤ s) (e : a * (g * s) ≤ B * S) :
    a * g ≤ 2 * B * S := by
  nlinarith [mul_nonneg (mul_nonneg a0 aux_sym_6713) (sub_nonneg.2 s1)]

theorem aux_le_lem_8354 {t : ℝ} {m : ℕ} (t0 : 0 ≤ t) (h : m * t ≤ 1) : (1 + t) ^ m ≤ 3 := by
  calc (1 + t) ^ m ≤ Real.exp t ^ m := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) m
    _ = Real.exp (m * t) := (Real.exp_nat_mul t m).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 h
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

theorem aux_eq_lem_8342 (aux_sym_1065 : ℝ) (T c₀ c₂ : ℕ) (aux_sym_4230 : (T : ℝ) = aux_sym_1065) (aux_sym_4952 : 0 < aux_sym_1065) (c2 : 0 < c₂) :
    aux_sym_1065⁻¹ / 2 ^ (c₀ + 2) / c₂ = 1 / ((T * 2 ^ (c₀ + 2) * c₂ : ℕ) : ℝ) := by
  subst aux_sym_4230
  have : (0 : ℝ) < c₂ := by exact_mod_cast c2
  push_cast
  field_simp

theorem aux_le_lem_2715 (K V k c₀ c₂ : ℕ) (R : ℝ) (h_step_23143 : R / c₂ = 1 / (V : ℝ)) (aux_sym_10459 : (K : ℝ) = 2 * (1 + c₀) * c₂ * 2 ^ c₂)
    (ar : (K : ℝ) * k ^ 3 ≤ (1 + 1 / (V : ℝ)) ^ (k / 4)) (aux_sym_5336 : 1 ≤ k) :
    2 * (1 + (c₀ : ℝ)) * (c₂ * 2 ^ c₂ / (1 + R / c₂) ^ (k / 4)) ≤ 1 / (k : ℝ) ^ 3 := by
  have aux_sym_1489 : (0 : ℝ) ≤ 1 / (V : ℝ) := by positivity
  have aux_sym_5270 : (0 : ℝ) < k := by exact_mod_cast aux_sym_5336
  rw [h_step_23143, ← mul_div_assoc, ← mul_assoc, ← aux_sym_10459, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact ar

set_option maxHeartbeats 1000000 in
theorem aux_lem_31589 (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) : auxDef_3163 := fun aux_sym_2468 nu ta aux_sym_4711 n => by
  classical
  obtain ⟨c₀, p0, nu⟩ := nu n
  obtain ⟨c₂, p2, ta⟩ := aux_lem_2445 ta n
  obtain ⟨aux_sym_10316, aux_sym_4711⟩ := aux_sym_4711 n
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 16 * 32 ^ 3 * K * (2 ^ (c₀ + 2) * c₂) ^ 4 := ⟨_, rfl⟩
  refine ⟨4 * aux_sym_10316 + A + K, fun D X hn hs hX Z k y b ℓ aux_sym_5344 hk hb hl => ?_⟩
  have hy : y ∈ D.X := aux_sym_5344.1
  have N : AuxNs5942 c₀ D := fun x a y b => let ⟨u1, aux_sym_8753, aux_sym_10939, u4, _⟩ := nu D hn x a y b
    ⟨u1, aux_sym_8753, aux_sym_10939, ((aux_sym_2468 D y b).2.2.1 x a).2.2.1, u4⟩
  obtain ⟨_, _, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨W, hW⟩ : ∃ W, W = X + Z + 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = W ^ aux_sym_10316 := ⟨_, rfl⟩
  rw [← hW] at hk
  have aux_sym_10278 : 2 ≤ W := by omega
  have T1 : 1 ≤ T := hT ▸ Nat.one_le_pow _ _ (by omega)
  have K1 : 1 ≤ K := hK ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have aux_sym_2312 : c₀ * c₂ * 2 ≤ K ∧ c₂ ≤ K ∧ c₀ ≤ K := by
    have e : 1 ≤ 2 ^ c₂ := Nat.one_le_two_pow
    refine ⟨?_, ?_, ?_⟩ <;> rw [hK]
    · calc c₀ * c₂ * 2 ≤ 2 * (1 + c₀) * c₂ * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ e
    · calc c₂ ≤ 2 * (1 + c₀) * c₂ * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ e
    · calc c₀ ≤ 2 * (1 + c₀) * 1 * 1 := by omega
        _ ≤ 2 * (1 + c₀) * c₂ * 1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p2)
        _ ≤ _ := Nat.mul_le_mul_left _ e
  have aux_sym_8795 : K ≤ A := hA ▸ le_trans (Nat.le_mul_of_pos_left K (by norm_num : 0 < 16 * 32 ^ 3))
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by positivity) p2) 4))
  have aux_sym_5822 : A * T ^ 4 ≤ k := calc
    A * T ^ 4 ≤ W ^ A * W ^ (4 * aux_sym_10316) := Nat.mul_le_mul ((Nat.lt_two_pow_self (n := A)).le.trans (Nat.pow_le_pow_left aux_sym_10278 A))
        (by rw [hT, ← pow_mul, mul_comm])
    _ ≤ W ^ A * W ^ (4 * aux_sym_10316) * W ^ K := Nat.le_mul_of_pos_right _ (by positivity)
    _ = W ^ (4 * aux_sym_10316 + A + K) := by rw [pow_add, pow_add]; ring
    _ ≤ k := hk
  have h_step_25320 : A ≤ A * T ^ 4 := Nat.le_mul_of_pos_right _ (by positivity)
  have h_step_36013 : c₂ ≤ k := by omega
  have h_step_13474 : c₀ * c₂ * 2 ≤ k := by omega
  have h_step_49976 : c₀ ≤ k := by omega
  have aux_sym_5336 : 1 ≤ k := by omega
  have aux_sym_1691 : 4 * T ≤ k := by
    have : 4 * T ≤ A * T ^ 4 := by
      have : T ≤ T ^ 4 := Nat.le_self_pow (by norm_num) T
      have : 4 ≤ A := by
        have : 4 ≤ 16 * 32 ^ 3 * K := by nlinarith
        exact this.trans (hA ▸ Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by positivity) p2) 4))
      nlinarith
    omega
  obtain ⟨aux_sym_1065, h_step_19766⟩ : ∃ aux_sym_1065 : ℝ, aux_sym_1065 = ((X : ℝ) + Z + 2) ^ aux_sym_10316 := ⟨_, rfl⟩
  have h_step_31555 : (T : ℝ) = aux_sym_1065 := by rw [h_step_19766, hT, hW]; push_cast; ring
  have aux_sym_4952 : 0 < aux_sym_1065 := h_step_31555 ▸ (by exact_mod_cast T1 : (0 : ℝ) < T)
  have h_step_29211 : 1 ≤ aux_sym_1065 := h_step_31555 ▸ (by exact_mod_cast T1 : (1 : ℝ) ≤ T)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = aux_sym_1065⁻¹ := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ inv_pos.2 aux_sym_4952
  have d1 : δ ≤ 1 := hδ ▸ inv_le_one_of_one_le₀ h_step_29211
  have aux_sym_4474 : (1 : ℝ) ≤ k := by exact_mod_cast aux_sym_5336
  have aux_sym_5284 : 1 ≤ (k : ℝ) * δ := by
    have : aux_sym_1065 ≤ k := h_step_31555 ▸ (by exact_mod_cast (show T ≤ k by omega) : (T : ℝ) ≤ k)
    rw [hδ, ← div_eq_mul_inv, le_div_iff₀ aux_sym_4952, one_mul]; exact this
  have fac : (1 + 1 / (k * δ)) ^ c₂ ≤ (2 : ℝ) ^ c₂ :=
    pow_le_pow_left₀ (by positivity) (by linarith [div_le_one_of_le₀ aux_sym_5284 (by positivity)]) _
  have aux_sym_10937 : ∀ γ : aux_sym_5527 D.n, γ ∈ D.aux_sym_5807 3 → γ ≠ 1 → δ ≤ aux_decl_452 D y (aux_sym_47 γ y) := fun γ m ne => by
    have := ((aux_sym_4711 D X hn hs hX 3 Z y aux_sym_5344).2 γ m ne (dvd_refl 3)).1
    rw [← h_step_19766] at this
    refine le_of_mul_le_mul_left ?_ aux_sym_4952
    rw [hδ, mul_inv_cancel₀ aux_sym_4952.ne']
    exact this
  have aux_sym_8831 : ∀ γ γ' : D.aux_sym_5807 3, γ ≠ γ' → δ ≤ aux_decl_452 D (aux_sym_47 γ.1⁻¹ y) (aux_sym_47 γ'.1⁻¹ y) := fun γ γ' ne => by
    rw [← aux_eq_lem_7766 cn (aux_decl_416 γ.2), ← aux_sym_10662, ← aux_sym_10662, mul_inv_cancel, aux_sym_324]
    exact aux_sym_10937 _ (mul_mem γ.2 (inv_mem γ'.2)) fun e => ne (Subtype.ext (mul_inv_eq_one.1 e))
  have aux_sym_4230 : ∀ (R : ℝ) (k' : ℕ) (s : Finset (D.aux_sym_5807 3)) (x : aux_sym_3583 D.n ℝ), x ∈ D.X → 0 ≤ R → c₂ ≤ k' →
      (∀ γ ∈ s, R ≤ aux_decl_452 D x (aux_sym_47 γ.1⁻¹ y)) →
      ∑ γ ∈ s, √(aux_sym_7793 D x (aux_sym_47 γ.1⁻¹ y) ^ k') ≤ c₂ * (1 + 1 / (k' * δ)) ^ c₂ / (1 + R / c₂) ^ (k' / 4) :=
    fun R k' s x hx aux_sym_6612 aux_sym_5653 aux_sym_3399 => ta D hn (D.aux_sym_5807 3) (fun γ => aux_sym_47 γ.1⁻¹ y) δ R k' s x hx d0 d1 aux_sym_6612 aux_sym_5653
      (fun γ => ⟨aux_sym_9938 (aux_decl_416 (inv_mem γ.2)) hy, fun γ' ne => aux_sym_8831 γ γ' ne⟩) aux_sym_3399
  have c1 : (1 : ℝ) ≤ c₀ := Nat.one_le_cast.2 p0
  have lb : ∀ x ∈ D.X, ‖ℓ (D.co y x)‖ ≤ c₀ := fun x hx => by
    obtain ⟨-, -, -, -, -, aux_sym_10106, -⟩ := nu D hn x hx y hy
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((hl _).trans (aux_sym_10106.trans ?_))
    calc (c₀ : ℝ) * min 1 (aux_decl_452 D y x) ≤ c₀ * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ (c₀ : ℝ) ^ 2 := by nlinarith
  let ψ : aux_sym_3583 D.n ℝ → ℂ := fun x => b + ℓ (D.co y x)
  have h_step_15697 : ∀ x ∈ D.X, ‖ψ x‖ ≤ 1 + c₀ := fun x hx => (norm_add_le _ _).trans (add_le_add hb (lb x hx))
  have hψ : ψ ∈ D.aux_sym_4913 := ⟨((aux_sym_2468 D y hy).1 ψ).2 ⟨fun v => b + ℓ v,
    (differentiableOn_const b).add ℓ.differentiable.differentiableOn, fun x _ => rfl⟩,
    1 + c₀, 0, fun x hx => by rw [pow_zero, mul_one]; exact h_step_15697 x hx⟩
  have aux_sym_10448 : Summable fun γ : D.aux_sym_5807 3 => √(aux_sym_7793 D D.y₀ (aux_sym_47 γ.1⁻¹ y) ^ (c₂ * 2)) :=
    summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
      aux_sym_4230 0 (c₂ * 2) s _ aux_sym_4150 le_rfl (by omega) fun _ _ => aux_le_lem_1818 aux_sym_4150
  have aux_sym_5889 : ∀ x ∈ D.X, 0 < √(aux_decl_156 D x ^ k) := fun x hx => Real.sqrt_pos.2 (pow_pos (g x hx).1 _)
  have aux_sym_5630 : ∀ x ∈ D.X, ∀ γ : D.aux_sym_5807 3, ‖ψ (aux_sym_47 γ.1 x) * complexDef_516 k y γ.1 x‖ * √(aux_decl_156 D x ^ k) ≤
      (1 + c₀) * √(aux_sym_7793 D x (aux_sym_47 γ.1⁻¹ y) ^ k) := fun x hx γ => by
    rw [norm_mul, mul_assoc, (norm_ne_zero_lem cn aux_sym_2468 γ.2 hx hy).2]
    exact mul_le_mul_of_nonneg_right (h_step_15697 _ (aux_sym_9938 (aux_decl_416 γ.2) hx)) (Real.sqrt_nonneg _)
  have aux_sym_10903 : ∀ x ∈ D.X, Summable fun γ : D.aux_sym_5807 3 => ψ (aux_sym_47 γ.1 x) * complexDef_516 k y γ.1 x := fun x hx =>
    Summable.of_norm_bounded (((summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
      aux_sym_4230 0 k s x hx le_rfl h_step_36013 fun _ _ => aux_le_lem_1818 hx).mul_left (1 + (c₀ : ℝ))).div_const (√(aux_decl_156 D x ^ k)))
      fun γ => (le_div_iff₀ (aux_sym_5889 x hx)).2 (aux_sym_5630 x hx γ)
  refine ⟨fun x => ∑' γ : D.aux_sym_5807 3, ψ (aux_sym_47 γ.1 x) * complexDef_516 k y γ.1 x,
    sum_of_subgroup_complex_lem cn aux_sym_2468 aux_sym_1771 N p0 le_rfl hy (e := c₂) h_step_13474 aux_sym_10448 hψ h_step_15697, fun x hx => ?_, fun x hc => ?_⟩
  · have hs := (aux_sym_10903 x hx).hasSum.mul_right (√(aux_decl_156 D x ^ k) : ℂ)
    have := norm_le_of_complex_finset_lem_5 hs fun s => (Finset.sum_le_sum fun γ _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact aux_sym_5630 x hx γ).trans
      ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left
        (aux_sym_4230 0 k s x hx le_rfl h_step_36013 fun _ _ => aux_le_lem_1818 hx) (by positivity)))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this
    refine this.trans ?_
    rw [zero_div, add_zero, one_pow, div_one]
    have : ((1 + c₀) * c₂ * 2 ^ c₂ : ℝ) ≤ (4 * aux_sym_10316 + A + K : ℕ) := by
      have : (1 + c₀) * c₂ * 2 ^ c₂ ≤ 4 * aux_sym_10316 + A + K := by rw [hK]; nlinarith [Nat.one_le_two_pow (n := c₂)]
      exact_mod_cast this
    calc (1 + c₀) * (c₂ * (1 + 1 / (k * δ)) ^ c₂) ≤ (1 + c₀) * (c₂ * 2 ^ c₂ : ℝ) := by gcongr
      _ ≤ _ := by linarith
  · obtain ⟨hx, hd⟩ := hc
    have h_step_46504 : aux_decl_452 D y x ≤ 1 / k ^ 2 := aux_eq_lem_3174.trans_le (hd.trans_eq (by rw [div_pow, one_pow]))
    have aux_sym_2730 : (1 : ℝ) / k ^ 2 ≤ δ / 4 := by
      have aux_sym_9236 : 4 * aux_sym_1065 ≤ (k : ℝ) := by rw [← h_step_31555]; exact_mod_cast aux_sym_1691
      rw [hδ, show aux_sym_1065⁻¹ / 4 = 1 / (4 * aux_sym_1065) by field_simp]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h_step_50284 : aux_decl_452 D y x ≤ 1 := h_step_46504.trans (aux_sym_2730.trans (by linarith))
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = δ / 2 ^ (c₀ + 2) := ⟨_, rfl⟩
    have aux_sym_7579 : 0 ≤ R := hR ▸ by positivity
    have aux_sym_3399 : ∀ γ : D.aux_sym_5807 3, γ ≠ 1 → R ≤ aux_decl_452 D x (aux_sym_47 γ.1⁻¹ y) := fun γ ne => by
      have a := aux_sym_10937 _ (inv_mem γ.2) fun e => ne (Subtype.ext (inv_eq_one.1 e))
      have t : aux_decl_452 D y (aux_sym_47 γ.1⁻¹ y) ≤ 2 * aux_decl_452 D y x + 2 * (2 ^ c₀ * aux_decl_452 D x (aux_sym_47 γ.1⁻¹ y)) := N.aux_sym_7890 hy hx h_step_50284
      have p : (2 : ℝ) ^ (c₀ + 2) = 2 ^ c₀ * 4 := by rw [pow_add]; norm_num
      rw [hR, p, div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨G, hG⟩ : ∃ G : ℂ, G = D.aux_sym_9256 (aux_sym_6806 D y) x ^ k / (√(aux_decl_156 D y ^ k) : ℂ) := ⟨_, rfl⟩
    have aux_sym_9461 := ((aux_sym_2468 D y hy).2.2.1 x hx).2.1
    have s0 : (√(aux_decl_156 D y ^ k) : ℂ) ≠ 0 := ofReal_ne_zero.2 (aux_sym_5889 y hy).ne'
    have h1 : complexDef_516 k y 1 x * G = 1 := by
      rw [hG, complexDef_516, show aux_sym_364 D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, mul_one]
      field_simp
    have aux_sym_10007 : ‖G‖ * √(aux_sym_7793 D x y ^ k) = √(aux_decl_156 D x ^ k) := by
      have t1 := (norm_ne_zero_lem (k := k) cn aux_sym_2468 (one_mem (D.aux_sym_5807 3)) hx hy).2
      rw [inv_one, aux_sym_10665.P.aux_sym_324] at t1
      rw [← t1, ← mul_assoc, mul_comm ‖G‖, ← norm_mul, h1, norm_one, one_mul]
    have rk : 1 / 3 ≤ aux_sym_7793 D x y ^ k := by
      have e := (N x hx y hy).2.2.1
      have aux_sym_1323 : 0 ≤ aux_decl_452 D y x := aux_le_lem_1818 hy
      have aux_sym_1492 : (1 + aux_decl_452 D y x) ^ (c₀ * k) ≤ (1 + 1 / (k : ℝ) ^ 2) ^ (c₀ * k) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      have aux_sym_4257 : ((c₀ * k : ℕ) : ℝ) * (1 / (k : ℝ) ^ 2) ≤ 1 := by
        rw [Nat.cast_mul, mul_one_div, div_le_one (by positivity), sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_49976) (by positivity)
      have e1 : (1 + aux_decl_452 D y x) ^ (c₀ * k) ≤ 3 := aux_sym_1492.trans (aux_le_lem_8354 (by positivity) aux_sym_4257)
      have aux_sym_6612 : 0 ≤ aux_sym_7793 D x y ^ k := pow_nonneg (N x hx y hy).1.le k
      have e2 : (1 : ℝ) ≤ aux_sym_7793 D x y ^ k * (1 + aux_decl_452 D y x) ^ (c₀ * k) := by
        have := one_le_pow₀ (n := k) e
        rwa [mul_pow, ← pow_mul] at this
      have aux_sym_7858 : aux_sym_7793 D x y ^ k * (1 + aux_decl_452 D y x) ^ (c₀ * k) ≤ aux_sym_7793 D x y ^ k * 3 := mul_le_mul_of_nonneg_left e1 aux_sym_6612
      linarith
    have sr : 1 / 2 ≤ √(aux_sym_7793 D x y ^ k) := Real.le_sqrt_of_sq_le (by linarith)
    have tγ : ∀ γ : D.aux_sym_5807 3, ‖ψ (aux_sym_47 γ.1 x) * complexDef_516 k y γ.1 x * G‖ ≤ 2 * (1 + c₀) * √(aux_sym_7793 D x (aux_sym_47 γ.1⁻¹ y) ^ k) :=
      fun γ => by
      rw [norm_mul]
      exact aux_le_lem_4600 (norm_nonneg _) (norm_nonneg _) sr (by rw [aux_sym_10007]; exact aux_sym_5630 x hx γ)
    have h := (aux_sym_10903 x hx).hasSum.mul_right G
    have t1 : ψ (aux_sym_47 (1 : D.aux_sym_5807 3).1 x) * complexDef_516 k y (1 : D.aux_sym_5807 3).1 x * G = ψ x := by
      rw [OneMemClass.coe_one, aux_sym_324, mul_assoc, h1, mul_one]
    have key := norm_le_of_complex_finset_lem_5 (B := 2 * (1 + c₀) * (c₂ * 2 ^ c₂ / (1 + R / c₂) ^ (k / 4))) (hasSum_ite_sub_hasSum h 1) fun s => by
      rw [← Finset.sum_erase (a := (1 : D.aux_sym_5807 3)) _ (by simp),
        Finset.sum_congr rfl fun q m => congrArg norm (if_neg (Finset.ne_of_mem_erase m))]
      refine (Finset.sum_le_sum fun γ _ => tγ γ).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((aux_sym_4230 R k (s.erase 1) x hx aux_sym_7579 h_step_36013 fun γ m => aux_sym_3399 γ (Finset.ne_of_mem_erase m)).trans ?_)
        (by positivity)
      gcongr
    rw [t1] at key
    rw [sub_sub, mul_div_assoc, ← hG]
    refine key.trans ?_
    obtain ⟨V, hV⟩ : ∃ V : ℕ, V = T * 2 ^ (c₀ + 2) * c₂ := ⟨_, rfl⟩
    have aux_sym_9435 : 1 ≤ V := hV ▸ Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) p2.ne')
    have ar := aux_le_lem_3283 K V k K1 aux_sym_9435 (le_of_eq_of_le (by rw [hA, hV]; ring) aux_sym_5822)
    have h_step_41705 : R / c₂ = 1 / (V : ℝ) := by rw [hR, hδ, hV]; exact aux_eq_lem_8342 aux_sym_1065 T c₀ c₂ h_step_31555 aux_sym_4952 p2
    have aux_sym_10459 : (K : ℝ) = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := by rw [hK]; push_cast; ring
    exact aux_le_lem_2715 K V k c₀ c₂ R h_step_41705 aux_sym_10459 ar aux_sym_5336

end aux_sym_6671.aux_sym_10278
