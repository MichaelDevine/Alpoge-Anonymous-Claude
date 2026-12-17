module
public import Proofs.Measure.MeasureZmodPrime136
public import Proofs.Measure.MeasureFilterDist32
import Proofs.Measure.MeasureIntegralFilterMem
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasureZmodEventuallyLe9
public import Proofs.Measure.MeasureEventuallyFilterIff2
public import Proofs.Measure.MeasureEventuallyFilterLe45

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ}
private theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_52 (k : ℝ) (c : ℕ)
    (hT : k ≤ aux_sym_5167.aux_sym_2357.AuxNs34.T) :
    ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, 0 < s.aux_sym_1530 (c + 1) ∧ k * s.aux_sym_1530 (c + 1) ≤ s.aux_sym_1530 c ∧ s.aux_sym_1530 c ≤ 1 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_50 k 0 c hT,
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7] with s hk ⟨_, _, pos, anti⟩
  exact ⟨pos _, by simpa using hk, by simpa [Sc.aux_sym_1530] using anti (Nat.zero_le c)⟩
private theorem _root_.aux_sym_5167.aux_sym_2357.eventually_log_le_lem_8 {C₀ : ℕ} (h₀ : 10 ≤ C₀) (b c : ℕ)
    (h_step_16647 : b + 2 * c + 1 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ f : Nat.Primes → ℝ, (∀ P, 0 ≤ f P) →
    (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ s.J ^ 6) →
    AuxNs6603 (s.aux_sym_1530 c) fun p : aux_sym_4191 C₀ s.J => s.lam ^ b * f p.1 ≤ s.aux_sym_1530 c ^ 2 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_9 h₀,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 1 c (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 1 (b + 2 * c) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s aux_sym_8061 hc hb aux_sym_5952 hl f h0 sum
  clear h_step_16647
  rw [one_mul] at hc hb
  have h_step_35628 : 0 < s.J := by linarith
  have aux_sym_1530 : s.aux_sym_1530 c = (s.lam ^ c)⁻¹ := inv_pow _ _
  refine (AuxNs6603.le_of_log_finset_lem_3 f h0 (inv_pos.2 h_step_35628) sum ?_).mono le_rfl fun p hp => ?_
  · calc 2 * s.J ^ 6 ≤ s.J * s.J ^ 6 := by gcongr
      _ = s.J⁻¹ * s.J⁻¹ * s.J ^ 9 := by field
      _ ≤ s.aux_sym_1530 c * s.J⁻¹ * aux_sym_1256.aux_sym_8061 C₀ s.J := by rw [aux_sym_1530]; gcongr
  · calc s.lam ^ b * f p.1 ≤ s.lam ^ b * (s.lam ^ (b + 2 * c))⁻¹ := by
          gcongr
          exact hp.trans (by gcongr)
      _ = s.aux_sym_1530 c ^ 2 := by rw [aux_sym_1530]; field
variable (hA : aux_decl_646 d C) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include hA
private theorem _root_.aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_16 (c : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_16647 : 4 * c + 5 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ x : aux_sym_1917 aux_sym_247, x.AuxNs392 → aux_sym_2804 (A.F x) ^ 2 ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 →
    ∃ w, IsRat d w ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2) (s.lam ^ 1) ∧ dist w (A.F x) ≤ s.aux_sym_1530 c := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_2 (c + 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_52 2 c (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.aux_lem_1510 121 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.aux_lem_28924 1 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.aux_lem_28924 (2 * C) 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_4433 C) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))]
    with s clip ⟨δ₀, δ₁, δ₂⟩ ht hl hC hl₁ x hx norm
  clear h_step_16647
  have hn : aux_sym_2804 (A.F x) ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := (pow_le_pow_iff_left₀ (aux_sym_6881 _) (by linarith) two_ne_zero).1 norm
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 - 1 := ⟨⟨_, by nlinarith⟩, rfl⟩
  have aux_sym_3399 : 10 * √(aux_sym_5167.aux_sym_2357.aux_decl_268 s) * aux_sym_2804 (A.F x) ≤ a := by
    have root : 11 ≤ √(aux_sym_5167.aux_sym_2357.aux_decl_268 s) := Real.le_sqrt_of_sq_le (by linarith)
    have sq : √(aux_sym_5167.aux_sym_2357.aux_decl_268 s) * √(aux_sym_5167.aux_sym_2357.aux_decl_268 s) = (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := Real.mul_self_sqrt (by linarith)
    calc 10 * √(aux_sym_5167.aux_sym_2357.aux_decl_268 s) * aux_sym_2804 (A.F x) ≤ 10 * √(aux_sym_5167.aux_sym_2357.aux_decl_268 s) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := by gcongr
      _ ≤ ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) - 1) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := by gcongr; nlinarith
      _ ≤ a := by nlinarith
  have tail := clip (A.F x) a (aux_lem_14043 hx) (by linarith [le_self_pow₀ hl₁ (c.add_one_ne_zero)]) aux_sym_3399
  obtain ⟨fin, height⟩ := hA.aux_sym_8746 x _ 0 δ₀ a hx
  have aux_sym_3679 : dist (((A.F x).aux_decl_82 _ 0 δ₀).aux_decl_133 a) (A.F x) ≤ s.aux_sym_1530 c := by
    have aux_sym_10973 := (aux_sym_6440.of_nnreal_lem_366 a).dist_le_mul (A.F x) ((A.F x).aux_decl_82 _ 0 δ₀)
    have round := aux_sym_6440.dist_le_lem_299 (θ := 0) δ₀ (A.F x)
    rw [aux_eq_lem_4943 A, Real.sqrt_one, mul_one] at round
    rw [NNReal.coe_one, one_mul] at aux_sym_10973
    rw [dist_comm] at tail
    linarith [dist_triangle_left (((A.F x).aux_decl_82 _ 0 δ₀).aux_decl_133 a) (A.F x) ((A.F x).aux_decl_133 a)]
  obtain ⟨aux_sym_2728, mean⟩ := dist_le_lem_184 (aux_eq_lem_4943 A) (((A.F x).aux_decl_82 _ 0 δ₀).aux_decl_133 a) (A.toAuxStruct53.aux_eq_zero_lem_665 hx).1
  refine ⟨_, (IsRat.aux_sym_2728 hA fin (of_nnreal_lem_88 a _)).mono (by linarith) (height.trans ?_), aux_sym_2728.trans aux_sym_3679⟩
  have := mul_le_mul_of_nonneg_left (show aux_sym_2804 (A.F x) + s.aux_sym_1530 (c + 1) ≤ 2 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) by linarith) hA.nonneg
  rw [pow_one] at hC ⊢
  linarith
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_3 (c : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_16647 : 4 * c + 5 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∃ C' : ℕ, C' = 1 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ {Γ : Type} (Z : aux_sym_1797 → Γ), Loc Z → H Z ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 →
    ∃ w, IsRat d w ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2) (s.lam ^ C') ∧ dist w (aux_sym_9505 A.toAuxStruct53 Z) ≤ s.aux_sym_1530 c) :=
  ⟨1, rfl, (aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_16 hA c (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))).mono fun _ h _ _ aux_sym_5944 hH => h _ (aux_lem_15041 aux_sym_5944) ((aux_eq_lem_12804 aux_sym_5944).trans_le hH)⟩
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_10 (c : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_16647 : 4 * c + 5 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∃ C' : ℕ, C' = 1 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ I : Finset aux_sym_247, H (aux_sym_9859 I) ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 →
    ∃ w, IsRat d w ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2) (s.lam ^ C') ∧ dist w (finsetDef_215 A.toAuxStruct53 I) ≤ s.aux_sym_1530 c) :=
  ⟨1, rfl, (aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_16 hA c (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))).mono fun _ h I hH => h _ (of_finset_lem_193 I) ((eq_of_finset_lem_109 I).2.trans_le hH)⟩
include h₀
private theorem _root_.aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_15 (c : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_16647 : 3 * c + 4 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 → ∃ y' z' : A.M.F,
      dist y' y ≤ 2 * s.aux_sym_1530 (c + 1) ∧ dist z' z ≤ 2 * s.aux_sym_1530 (c + 1) ∧ A.AuxNs1526 (y' ⊞₂ z') ∧
      aux_sym_740 (y' ⊞₂ z') (R + R' + 4 * s.aux_sym_1530 (c + 1)) ∧ d.D (y' ⊞₂ z') ≤ B + B' + s.lam ^ (3 * c + 2) ∧
      AuxNs6603 (s.aux_sym_1530 (c + 1)) fun p : aux_sym_4191 C₀ s.J =>
        dist (A.auxDef_6224 p.1 (y' ⊞₂ z')) (A.auxDef_6224 p.1 y' ⊞₂ A.auxDef_6224 p.1 z') ≤ s.aux_sym_1530 (c + 1) ∧
        dist y' z' ≤ dist (A.auxDef_6224 p.1 y') (A.auxDef_6224 p.1 z') + s.aux_sym_1530 (c + 1) := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_log_le_lem_8 h₀ (c + 1) (c + 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_52 2 c (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 16 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 (8 * C) (aux_sym_5167.aux_sym_2357.aux_le_lem_3900 C),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 1 (3 * c + 2) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 3 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s aux_sym_1167 ⟨δ₀, δ₁, δ₂⟩ hl hC h_step_17263 aux_sym_5952 y z R R' B B' hy hz hR hR' hB hB'
  clear h_step_16647
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  obtain ⟨y', z', f, ny, nz, fin, range, height, f₀, sum, loc⟩ :=
    dist_log_le_lem_22 (S := 2 * s.lam ^ c) hA hy hz δ₀ (by linarith) (by linarith)
  have aux_sym_2476 : C * (2 * s.lam ^ c) * (2 * (2 * s.lam ^ c) / s.aux_sym_1530 (c + 1)) ≤ s.lam ^ (3 * c + 2) :=
    calc _ = 8 * C * s.lam ^ (3 * c + 1) := by rw [Sc.aux_sym_1530, inv_pow, div_inv_eq_mul]; ring
      _ ≤ s.lam * s.lam ^ (3 * c + 1) := by gcongr
      _ = _ := by ring
  have total : B + B' + s.lam ^ (3 * c + 2) ≤ s.J ^ 6 :=
    calc B + B' + s.lam ^ (3 * c + 2) ≤ 3 * s.J ^ 3 := by linarith [le_self_pow₀ (by linarith : 1 ≤ s.J) three_ne_zero]
      _ ≤ s.J ^ 3 * s.J ^ 3 := by gcongr; exact aux_sym_5952.trans (le_self_pow₀ (by linarith) three_ne_zero)
      _ = s.J ^ 6 := by ring
  refine ⟨y', z', ny, nz, fin, range, by linarith,
    (aux_sym_1167 f f₀ fun T => by linarith [sum T]).mono le_rfl fun p hp => ?_⟩
  have small : 8 * (2 * s.lam ^ c) * f p.1 ≤ s.aux_sym_1530 (c + 1) ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (by rw [pow_succ]; nlinarith) (f₀ _)) hp
  obtain ⟨sum, prod⟩ := loc p.1
  have := mul_nonneg (dist_nonneg (x := A.auxDef_6224 p.1 y') (y := A.auxDef_6224 p.1 z')) δ₀.le
  exact ⟨(pow_le_pow_iff_left₀ dist_nonneg δ₀.le two_ne_zero).1 (sum.trans small),
    (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (by nlinarith)⟩
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_9 (c : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_16647 : 3 * c + 4 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∃ C' : ℕ, C' = 3 * c + 2 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 →
    ∃ w, IsRat d w (R + R' + 1) (B + B' + s.lam ^ C') ∧ dist w (y ⊞₂ z) ≤ s.aux_sym_1530 c ∧
      AuxNs6603 (s.aux_sym_1530 c) fun p : aux_sym_4191 C₀ s.J => dist (A.auxDef_6224 p.1 w) (A.auxDef_6224 p.1 y ⊞₂ A.auxDef_6224 p.1 z) ≤ s.aux_sym_1530 c) := by
  refine ⟨3 * c + 2, by omega, ?_⟩
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_15 hA h₀ c (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_52 9 c (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s pair ⟨δ₀, δ₁, δ₂⟩ y z R R' B B' hy hz hR hR' hB hB'
  clear h_step_16647
  obtain ⟨y', z', ny, nz, fin, range, height, aux_sym_1167⟩ := pair y z R R' B B' hy hz hR hR' hB hB'
  have aux_sym_3679 := dist_lem_19 y' z' y z
  obtain ⟨aux_sym_2728, mean⟩ := dist_le_lem_184 (aux_eq_lem_4943 A) (y' ⊞₂ z') (x := y ⊞₂ z)
    (by rw [aux_sym_6440.aux_eq_lem_2289, hy.mean, hz.mean, add_zero])
  refine ⟨_, (IsRat.aux_sym_2728 hA fin range).mono (by linarith) height, by linarith,
    aux_sym_1167.mono (by linarith) fun p hp => ?_⟩
  have shift := aux_lem_20003 p.1 (y' ⊞₂ z').aux_sym_2728 (y' ⊞₂ z')
  rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.dist_eq_lem_42 (aux_eq_lem_4943 A), abs_neg, ← aux_sym_6440.aux_sym_2728] at shift
  linarith [hp.1, aux_lem_20003 p.1 y' y, aux_lem_20003 p.1 z' z,
    dist_lem_19 (A.auxDef_6224 p.1 y') (A.auxDef_6224 p.1 z') (A.auxDef_6224 p.1 y) (A.auxDef_6224 p.1 z),
    dist_triangle4 (A.auxDef_6224 p.1 (y' ⊞₂ z').aux_sym_2728) (A.auxDef_6224 p.1 (y' ⊞₂ z')) (A.auxDef_6224 p.1 y' ⊞₂ A.auxDef_6224 p.1 z')
      (A.auxDef_6224 p.1 y ⊞₂ A.auxDef_6224 p.1 z)]
private theorem _root_.aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_26 (c : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_16647 : 6 * c + 7 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∃ C' : ℕ, C' = 6 * c + 5 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ),
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (N * (R + 1)) (N * (B + s.lam ^ C')) ∧ dist w (aux_sym_5842 u N) ≤ N * s.aux_sym_1530 (2 * c + 1) ∧
      AuxNs6603 (N * s.aux_sym_1530 (2 * c + 1)) fun p : aux_sym_4191 C₀ s.J =>
        dist (A.auxDef_6224 p.1 w) (aux_sym_5842 (fun i => A.auxDef_6224 p.1 (u i)) N) ≤ N * s.aux_sym_1530 (2 * c + 1)) := by
  obtain ⟨C', h_step_21568, box⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_9 hA h₀ (2 * c + 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [box,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 3 c (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 1 C' (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s box hl hc hC aux_sym_5952 u N R B hu hN hR hB
  clear h_step_16647 h_step_21568
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have range : s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ (2 * c + 1) :=
    calc s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ c * (s.lam ^ c * s.lam) := by gcongr; nlinarith
      _ = _ := by ring
  have height : s.lam ^ c * (3 * s.J ^ 2) ≤ s.J ^ 3 :=
    calc s.lam ^ c * (3 * s.J ^ 2) = 3 * s.lam ^ c * s.J ^ 2 := by ring
      _ ≤ s.J * s.J ^ 2 := by gcongr
      _ = _ := by ring
  induction N with
  | zero =>
    refine ⟨0, by simpa using IsRat.aux_sym_256 hA, by simp [aux_sym_5842], .aux_lem_362 (by simp) fun p => ?_⟩
    simpa [aux_sym_5842] using aux_iff_lem_479.1 ((aux_eq_lem_3563 (A := A) p.1 0).2.trans aux_eq_zero_lem_2150)
  | succ N ih =>
    have hN' : (N : ℝ) ≤ s.lam ^ c := le_trans (by simp) hN
    obtain ⟨w, rat, aux_sym_3679, aux_sym_1167⟩ := ih (fun i hi => hu i (hi.trans N.lt_succ_self)) hN'
    have hw : N * (R + 1) ≤ s.lam ^ (2 * c + 1) :=
      calc N * (R + 1) ≤ N * (s.lam ^ c + 1) := by gcongr
        _ ≤ _ := le_trans (by gcongr) range
    have hw' : N * (B + s.lam ^ C') ≤ s.J ^ 3 :=
      calc N * (B + s.lam ^ C') ≤ N * (3 * s.J ^ 2) := by gcongr; nlinarith
        _ ≤ _ := le_trans (by gcongr) height
    obtain ⟨w', aux_sym_7017, aux_sym_827, h_step_42631⟩ := box w (u N) _ _ _ _ rat (hu N N.lt_succ_self) hw (by nlinarith) hw'
      (by nlinarith)
    simp only [aux_sym_5842, Nat.cast_succ]
    refine ⟨w', aux_sym_7017.mono (by linarith) (by linarith), ?_, (aux_sym_1167.aux_decl_400 h_step_42631).mono (by linarith) fun p hp => ?_⟩
    · have := dist_lem_19 w (u N) (aux_sym_5842 u N) (u N)
      rw [dist_self] at this
      linarith [dist_triangle w' (w ⊞₂ u N) (aux_sym_5842 u N ⊞₂ u N)]
    · have := dist_lem_19 (A.auxDef_6224 p.1 w) (A.auxDef_6224 p.1 (u N)) (aux_sym_5842 (fun i => A.auxDef_6224 p.1 (u i)) N) (A.auxDef_6224 p.1 (u N))
      rw [dist_self] at this
      linarith [hp.1, hp.2, dist_triangle (A.auxDef_6224 p.1 w') (A.auxDef_6224 p.1 w ⊞₂ A.auxDef_6224 p.1 (u N))
        (aux_sym_5842 (fun i => A.auxDef_6224 p.1 (u i)) N ⊞₂ A.auxDef_6224 p.1 (u N))]
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_5 (c : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_16647 : 6 * c + 7 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∃ C' : ℕ, C' = 6 * c + 5 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ), 0 < N →
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (aux_sym_1581 u N) ≤ s.aux_sym_1530 c ∧
      AuxNs6603 (s.aux_sym_1530 c) fun p : aux_sym_4191 C₀ s.J => dist (A.auxDef_6224 p.1 w) (aux_sym_1581 (fun i => A.auxDef_6224 p.1 (u i)) N) ≤ s.aux_sym_1530 c) := by
  obtain ⟨C', h_step_21568, aux_sym_10018⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_26 hA h₀ c (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [aux_sym_10018,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_50 1 c c (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7] with s aux_sym_10018 small ⟨_, _, pos, anti⟩ u N R B N₀ hu hN hR hB
  clear h_step_16647 h_step_21568
  obtain ⟨w, rat, aux_sym_3679, aux_sym_1167⟩ := aux_sym_10018 u N R B hu hN hR hB
  have cancel : ∀ r : ℝ, (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * r) = r := fun r => by
    rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 N₀.ne')]
  have mean : ∀ r : ℝ, r ≤ N * s.aux_sym_1530 (2 * c + 1) → (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * r ≤ s.aux_sym_1530 c := fun r hr =>
    (mul_le_mul_of_nonneg_left hr (NNReal.coe_nonneg _)).trans ((cancel _).trans_le (anti (by omega)))
  refine ⟨(N : ℝ≥0)⁻¹ • w, by simpa only [cancel] using rat.smul hA (N : ℝ≥0)⁻¹,
    (aux_sym_10020.dist_eq_of_nnreal_lem _ _ _).trans_le (mean _ aux_sym_3679), aux_sym_1167.mono ?_ fun p hp => ?_⟩
  · rw [one_mul, ← two_mul] at small
    exact (mul_le_mul_of_nonneg_right hN (pos _).le).trans small
  · rw [aux_sym_279.eq_of_nnreal_lem_449]
    exact (aux_sym_10020.dist_eq_of_nnreal_lem _ _ _).trans_le (mean _ hp)
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_dist_le_lem (c : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_16647 : 3 * c + 4 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (y z : A.M.F) (R B : ℝ), IsRat d y R B → IsRat d z R B →
    R ≤ s.lam ^ c → B ≤ s.J ^ 3 →
    AuxNs6603 (s.aux_sym_1530 c) fun p : aux_sym_4191 C₀ s.J => dist y z ≤ dist (A.auxDef_6224 p.1 y) (A.auxDef_6224 p.1 z) + s.aux_sym_1530 c := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_15 hA h₀ c (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_52 9 c (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s pair ⟨δ₀, δ₁, _⟩ y z R B hy hz hR hB
  clear h_step_16647
  obtain ⟨y', z', ny, nz, -, -, -, aux_sym_1167⟩ := pair y z R R B B hy hz hR hR hB hB
  refine aux_sym_1167.mono (by linarith) fun p hp => ?_
  linarith [hp.2, aux_lem_20003 p.1 y' y, aux_lem_20003 p.1 z' z, dist_triangle4_left y' z' y z,
    dist_triangle4_right (A.auxDef_6224 p.1 y') (A.auxDef_6224 p.1 z') (A.auxDef_6224 p.1 y) (A.auxDef_6224 p.1 z)]
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_6 (c : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_16647 : 3 * c + 2 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ {k : ℕ} (E : aux_sym_279.AuxNs3693 A k), (E.aux_sym_5734 : ℝ) ≤ s.lam ^ c →
    Real.log (2 * E.H * E.aux_sym_5734) ≤ s.lam ^ c → ∑ v, d.D (E.z v) ≤ s.J ^ 4 →
    AuxNs6603 (s.aux_sym_1530 c) fun p : aux_sym_4191 C₀ s.J => ∀ E' : aux_sym_10033.AuxStruct29 (A.res p.1).M k, E.AuxNs3959 p.1 E' →
      ∀ x : ℤ × ℤ, E'.aux_sym_10349 (x.1, x.2) →
      dist (A.auxDef_6224 p.1 (E.aux_sym_347 (aux_sym_154 x))) (E'.aux_sym_347 (x.1, x.2)) ≤ s.aux_sym_1530 c := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_log_le_lem_8 h₀ (c + 1) c (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 4 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 4 c (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 C (3 * c) (aux_sym_5167.aux_sym_2357.aux_le_lem_3223 C) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7]
    with s aux_sym_1167 hl hc hC aux_sym_5952 ⟨_, _, pos, _⟩ k E hR aux_sym_5417 hD
  clear h_step_16647
  obtain ⟨aux_sym_3986, h_step_45052, sum, loc⟩ := hA.goodReduction E
  have C₀' := hA.nonneg
  have aux_sym_2476 : C * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) ≤ s.J ^ 4 :=
    calc C * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) ≤ C * E.aux_sym_5734 ^ 2 * s.lam ^ c := by gcongr
      _ ≤ C * (s.lam ^ c) ^ 2 * s.lam ^ c := by gcongr
      _ = C * s.lam ^ (3 * c) := by ring
      _ ≤ s.J ^ 4 := hC.trans (le_self_pow₀ aux_sym_5952 four_ne_zero)
  refine (aux_sym_1167 aux_sym_3986 h_step_45052 fun T => (sum T).trans ?_).mono le_rfl fun p hp E' red x off => ?_
  · calc 2 * E.aux_sym_5734 * (∑ v, d.D (E.z v) + C * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734))
        ≤ 2 * E.aux_sym_5734 * (2 * s.J ^ 4) := by gcongr; linarith
      _ = 4 * E.aux_sym_5734 * s.J ^ 4 := by ring
      _ ≤ s.J * s.J ^ 4 := by gcongr; linarith
      _ = s.J ^ 5 := by ring
      _ ≤ s.J ^ 6 := pow_le_pow_right₀ aux_sym_5952 (by norm_num)
  · refine (pow_le_pow_iff_left₀ dist_nonneg (pos c).le two_ne_zero).1 (((loc p.1 E' red).2 x off).trans ?_)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (h_step_45052 _)) hp
    rw [pow_succ, mul_comm]
    gcongr
end aux_sym_4249.aux_sym_1256
