import Proofs.Measure.MeasurePrimeEventually2
import Proofs.General.AuxModule58
import Proofs.ZMod.ZmodFinsetCardLe
import Proofs.Measure.MeasurePrimeEventuallyDefs4
import Proofs.Measure.MeasureZmodPrime48

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
variable {Γ Δ : Type}
private theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_38 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, s.J ^ 20 ≤ s.aux_sym_363 n C₀ ∧
    ∀ p : aux_sym_4191 C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.aux_sym_363 n C₀ := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_39 n h,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s hs aux_sym_5952
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by linarith [one_le_pow₀ (n := C₀) aux_sym_5952]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2, fun p =>
      le_trans ?_ hs.2.2⟩
  push_cast
  gcongr
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
private theorem aux_lem_12409 {J a q : ℝ} (aux_sym_5952 : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q)
    (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have h_step_42554 : (64 : ℝ) ≤ J ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two aux_sym_5952 10)
  refine ⟨(le_mul_of_one_le_right ha (one_le_pow₀ (by linarith))).trans h, ?_⟩
  rw [inv_pow, ← mul_div_assoc, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
  calc 64 * a * J ^ 5 ≤ J ^ 10 * a * J ^ 5 := by gcongr
    _ = a * J ^ 15 := by ring
    _ ≤ q := h
private theorem _root_.aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_8 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (q : ℕ) [NeZero q] (X : aux_sym_1797 → ZMod q)
    (c : ℤ), s.aux_sym_363 n C₀ ≤ q → AuxNs2909 X → ∀ p : aux_sym_4191 C₀ s.J, ∃ E : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n), AuxNs2909 E ∧
      aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ (fun ω => aux_sym_1850 X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_38 n h,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s hs aux_sym_5952 q _ X c hq hX p
  have hq' : (s.aux_sym_363 n C₀ : ℝ) ≤ q := by exact_mod_cast hq
  have h_step_8262 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨hm, hτ⟩ := aux_lem_12409 aux_sym_5952 (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (q := q)
    (le_trans (by gcongr) ((hs.2 p).trans hq')) (by exact_mod_cast NeZero.pos q)
  obtain ⟨E, hE, -, h_step_42058⟩ := AuxNs325.aux_lem_8555 (Nat.cast_le.1 hm) hX (AuxNs325.aux_lem_29309 hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (aux_lem_18682 (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (AuxNs325.aux_le_lem_3536 h_step_42058 fun ω e => by simp [aux_sym_4713, aux_sym_1850, e]).trans ?_⟩
  linarith [(by positivity : 0 ≤ (((p.1 : ℕ) ^ n : ℕ) : ℝ) / q)]
theorem _root_.aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_11 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (q : ℕ) [NeZero q] (X : aux_sym_1797 → ZMod q),
    s.aux_sym_363 n C₀ ≤ q → AuxNs2909 X → AuxNs2627 s n C₀ (aux_sym_1850 X) := by
  filter_upwards [aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_8 n h,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 0 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s hs aux_sym_5952 q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩
theorem _root_.aux_sym_5167.aux_sym_2357.zmod_eventually_exists_lem : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ {n C₀ : ℕ} {V : aux_sym_1797 → ℤ},
    AuxNs2627 s n C₀ V → ∀ p : aux_sym_4191 C₀ s.J,
    ∃ E : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n), aux_sym_7357 s E V := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_14 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s aux_sym_5952 n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  refine ⟨E, hE, hτ.trans ?_⟩
  calc 2 * s.J⁻¹ ^ 5 ≤ s.J * s.J⁻¹ ^ 5 := by gcongr
    _ = s.J⁻¹ ^ 4 := by field_simp
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_22 (c : ℕ)
    (h_step_16647 : 4 * c + 1 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ τ N : ℝ, 0 ≤ τ → τ ≤
        s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.aux_sym_1530 c := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_51 3 (4 * c) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))
      (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s hc aux_sym_5952 hl τ N h0 hτ hN
  clear h_step_16647
  have h_step_35628 : 0 < s.J := by linarith
  have hi : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ aux_sym_5952
  have h32 : s.J⁻¹ ^ 3 ≤ s.J⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hi (by norm_num)
  have hH : Real.binEntropy τ ≤ 2 * s.J⁻¹ :=
    (AuxNs325.aux_le_lem_9512 h0 (hτ.trans (pow_le_one₀ (by positivity) hi))).trans
      (by gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, hτ.trans h32⟩)
  have h_step_42157 : τ * N ≤ s.J⁻¹ :=
    calc τ * N ≤ τ * s.J := by gcongr
      _ ≤ s.J⁻¹ ^ 2 * s.J := by gcongr; exact hτ.trans h32
      _ = s.J⁻¹ := by field_simp
  have hsq : √(Real.binEntropy τ + τ * N) ≤ s.lam⁻¹ ^ (2 * c) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans (show _ ≤ 3 * s.J⁻¹ by linarith) ?_⟩
    rw [← pow_mul, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ h_step_35628 (by positivity),
        one_mul,
      show 2 * c * 2 = 4 * c by ring]
    exact hc
  calc s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.lam ^ c * s.lam⁻¹ ^ (2 * c) := by gcongr
    _ = s.aux_sym_1530 c := by rw [Sc.aux_sym_1530, two_mul, pow_add, ← mul_assoc, ← mul_pow,
                                 mul_inv_cancel₀ (by positivity)]; simp
open Classical in
private theorem aux_iff_lem_2029 {J z : ℝ} {L : aux_sym_1797 → ℤ} : AuxNs131 J z L ↔ Loc L ∧ ∀ A :
    Set ℤ, |aux_sym_297 (fun ω => L ω ∈ A) -
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤
        J⁻¹ ^ 5 := by
  have box : ∀ A : Set ℤ, (𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊,
      if a ∈ A then (1 : ℝ) else 0) =
      (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) /
          (2 * ⌊Real.exp z⌋ + 1) := fun A => by
    have c : (Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊).card = 2 * ⌊Real.exp z⌋₊ + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, c,
        ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    push_cast
    rfl
  have count : ∀ {I : Finset aux_sym_247}, DependsOn L (I : Set aux_sym_247) → ∀ A : Set ℤ,
      aux_sym_297 (fun ω => L ω ∈ A) = finsetDef_295 I fun ω => L ω ∈ A := fun hI A => eq_of_finset_lem_196 fun _ _ e => by
        rw [hI e]
  simp only [box]
  exact ⟨fun ⟨I, hI, h⟩ => ⟨⟨I, iff_of_finset_lem_54.2 hI⟩, fun A =>
      count (iff_of_finset_lem_54.2 hI) A ▸ h A⟩,
    fun ⟨⟨I, hI⟩, h⟩ => ⟨I, iff_of_finset_lem_54.1 hI, fun A => count hI A ▸ h A⟩⟩
private theorem aux_le_lem_3984 {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using hz)
  omega
open Classical in
private theorem exp_finset_mem_lem_3 {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : aux_sym_297 (fun ω => aux_decl_140 z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := AuxNs325.aux_lem_11655 (aux_le_lem_3984 hz) l
  refine (AuxNs325.aux_eq_lem_7618 hX fun x => (x.val : ℤ) + -⌊Real.exp z⌋₊ ∈ A).trans
    ((AuxNs325.zmod_finset_eq_lem_7 _ _ fun a => if a ∈ A then (1 : ℝ) else 0).trans
        (Finset.expect_congr ?_ fun _ _ => rfl))
  ext a
  rw [Finset.mem_Ico, Finset.mem_Icc]
  omega
private theorem aux_lem_12930 (z : ℝ) (l : ℕ) : Loc (aux_decl_140 z l) :=
  Loc.comp ⟨_, finset_lem_55 _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) =>
      (x.val : ℤ) - ⌊Real.exp z⌋₊
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_62 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (z : ℝ) (L : aux_sym_1797 → ℤ),
    s.AuxNs4597 n C₀ ≤ z → AuxNs131 s.J z L → AuxNs2627 s n C₀ L := by
  filter_upwards [aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_8 n h,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_39 n h,
    aux_sym_5167.aux_sym_2357.aux_lem_1510 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s hs hD ht z L hz hL
  have h_step_18726 : 0 ≤ z := by linarith [hD.1]
  refine ⟨hL.aux_decl_367, fun p => ?_⟩
  have hq : s.aux_sym_363 n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have : s.aux_sym_363 n C₀ ≤ ⌊Real.exp z⌋₊ :=
      Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  obtain ⟨E, hE, hτ⟩ := hs _ _ ⌊Real.exp z⌋₊ hq (AuxNs325.aux_lem_11655 (aux_le_lem_3984 h_step_18726) 0) p
  obtain ⟨I, hI, hI'⟩ := AuxNs325.aux_lem_6477 (aux_lem_12930 z 0) hL.aux_decl_367
  obtain ⟨g, -, hg⟩ := le_of_finset_lem_128 hI hI' (ε := s.J⁻¹ ^ 5) fun A => by
    rw [exp_finset_mem_lem_3 h_step_18726]
    exact (abs_sub_le_iff.1 ((aux_iff_lem_2029.1 hL).2 A)).2
  replace hτ := (aux_eq_lem_7317 g (AuxNs325.aux_sym_9630 hE.1 (aux_lem_12930 z 0) fun e v => e ≠ (v : ZMod _))).trans_le hτ
  refine ⟨aux_decl_574 g E, hE.aux_decl_574 g, le_trans (AuxNs325.aux_le_lem_2945 fun ω h₁ h₂ => ?_)
      ((add_le_add hτ hg).trans_eq (by ring))⟩
  rw [aux_sym_4713, ← not_not.1 h₂]
  exact h₁
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_log_le_lem (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (z : ℝ) (l l' : ℕ),
        30 * s.AuxNs4597 n C₀ ≤ z →
    expDef_77 (z / 2 + s.AuxNs4597 n C₀) l ≠ expDef_77 (z - Real.log (expDef_26 z)) l' →
    let X := aux_decl_140 (z / 2 + s.AuxNs4597 n C₀) l
    let Y := aux_decl_140 (z - Real.log (expDef_26 z)) l'
    let L := fun ω => X ω + expDef_26 z * Y ω
    AuxNs131 s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : auxDef_4947,
      aux_sym_297 (fun ω => aux_decl_574 g (aux_sym_352 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : aux_sym_4191 C₀ s.J, ∃ E : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n), AuxNs2909 E ∧ Indep E L ∧
      aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_38 n h,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_lem_13] with s hs aux_sym_5952 hpos z l l' hz ne X Y L
  set D : ℝ := (s.aux_sym_363 n C₀ : ℝ)
  have h_step_8262 : ∀ a : ℝ, a ≤ s.J ^ 5 → a * s.J ^ 15 ≤ D := fun a ha =>
    le_trans (by rw [show 20 = 5 + 15 from rfl, pow_add]; gcongr) hs.1
  have h_step_39318 : s.J ≤ s.J ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have hD : 2 ≤ D := (aux_sym_5952.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hs.1
  have hD0 : 0 < D := by linarith
  have aux_sym_1682 : Real.exp (s.AuxNs4597 n C₀) = D := Real.exp_log hD0
  have hΔ : 0 ≤ s.AuxNs4597 n C₀ := Real.log_nonneg (by linarith)
  have hx : D ^ 2 ≤ Real.exp (z / 2) := by
    rw [← aux_sym_1682, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hQ : 0 < expDef_26 z := Nat.floor_pos.2 (Real.one_le_exp (by linarith))
  have aux_sym_3994 : Real.exp z = Real.exp (z / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨⟨hA, hB, hM₁, hM₂⟩, hk, e₁, e₂, e₃, e₄⟩ :=
      AuxNs325.aux_le_lem_9528 hD hx (A := ⌊Real.exp (z / 2 + s.AuxNs4597 n C₀)⌋₊)
    (B := ⌊Real.exp (z - Real.log (expDef_26 z))⌋₊) (Q := expDef_26 z) (M := ⌊Real.exp z⌋₊)
        (by rw [Real.exp_add, aux_sym_1682]) rfl
    (by rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hQ), aux_sym_3994]) (by rw [aux_sym_3994]) rfl
  have : NeZero (expDef_26 z) := ⟨hQ.ne'⟩
  have : NeZero ((2 * ⌊Real.exp (z / 2 + s.AuxNs4597 n C₀)⌋₊ + 1) / expDef_26 z) := ⟨fun e => by
    rw [e, Nat.cast_zero] at hk
    linarith⟩
  have hXY := aux_sym_3104.2 ⟨AuxNs325.aux_lem_11655 (l := l) (by omega),
      AuxNs325.aux_lem_11655 (l := l') (by omega),
    AuxNs325.aux_lem_18645 ne⟩
  have small := (aux_lem_12409 aux_sym_5952 zero_le_one (h_step_8262 1 (by linarith)) hD0).2
  have aux_sym_8197 : 6 / D = 6 * (1 / D) := by ring
  have h0 : 0 ≤ 1 / D := by positivity
  refine ⟨aux_iff_lem_2029.2 ⟨AuxNs325.aux_sym_9630 (aux_lem_12930 _ l) (aux_lem_12930 _ l') fun a b => a + expDef_26 z * b,
      fun A =>
    (AuxNs325.finset_le_lem_34 rfl hXY hM₁ hM₂ A).trans (by linarith)⟩, fun v aux_sym_6589 => ?_, fun p => ?_⟩
  · obtain ⟨g, hg⟩ := AuxNs325.aux_le_lem_6932 hXY v
    refine ⟨g, hg.trans ?_⟩
    have hv' := (aux_lem_12409 aux_sym_5952 (abs_nonneg (v : ℝ)) (h_step_8262 _ (by linarith [hpos.2.2])) hD0).2
    calc _ ≤ |(v : ℝ)| * (2 / D) := by rw [mul_div_assoc]; gcongr
      _ = 2 * (|(v : ℝ)| / D) := by ring
      _ ≤ _ := by linarith [(by positivity : 0 ≤ |(v : ℝ)| / D)]
  ·
    have hm : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * 4 * s.J ^ 15 ≤ D := by
      refine le_trans ?_ (hs.2 p)
      rw [mul_assoc, show 20 = 5 + 15 from rfl, pow_add]
      gcongr
      exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two aux_sym_5952 5)
    obtain ⟨hm₁, hm₂⟩ := aux_lem_12409 aux_sym_5952 (Nat.cast_nonneg ((p.1 : ℕ) ^ n))
        (le_trans (by linarith) hk) (by linarith)
    obtain ⟨E, hE, hi, hτ⟩ := AuxNs325.zmod_le_lem_5 rfl (Nat.cast_le.1 hm₁) hXY
    have h_step_35628 : 0 ≤ s.J⁻¹ ^ 5 := by positivity
    exact ⟨E, hE, hi, hτ.trans (by linarith)⟩
end aux_sym_4249.aux_sym_1256
