module
public import Proofs.CoreArithmetic.FieldZmod370

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field.CombinatoricsGraphNs976
open PlacedTensorLiouville MatrixLinearNs370 AnalyticZeroFree.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace CombinatoricsGraphNs1038

theorem artin_galois_eq_lem_6138 (b : Module.Basis D ℤ O) {q : ℕ} (y : convexMeasureDef_696 D q) (j : D) :
    b.repr (core_arithmetic_iff_lem_206 b y) j = ((y j).val : ℤ) := by
  unfold core_arithmetic_iff_lem_206
  rw [b.repr_sum_self]

theorem core_arithmetic_eq_lem_782 (b : Module.Basis D ℤ O) (q : ℕ) (t : O) (j : D) :
    b.repr ((q : O) * t) j = (q : ℤ) * b.repr t j := by
  have h : (q : O) * t = (q : ℤ) • t := by rw [zsmul_eq_mul]; push_cast; rfl
  rw [h, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem combinatorics_graph_eq_lem_3650 (b : Module.Basis D ℤ O) (q : ℕ) (t t' : O) :
    zmodDef_370 b q (t + t') = zmodDef_370 b q t + zmodDef_370 b q t' := by
  funext j; simp [zmodDef_370]

theorem core_arithmetic_eq_lem_5924 (b : Module.Basis D ℤ O) (q : ℕ) (t t' : O) :
    zmodDef_370 b q (t - t') = zmodDef_370 b q t - zmodDef_370 b q t' := by
  funext j; simp [zmodDef_370]

theorem combinatorics_graph_iff_lem_168 (b : Module.Basis D ℤ O) (q : ℕ) (t : O) : zmodDef_370 b q ((q : O) * t) = 0 := by
  funext j; simp [zmodDef_370, core_arithmetic_eq_lem_782]

theorem combinatorics_graph_eq_lem_5302 (b : Module.Basis D ℤ O) (q : ℕ) (t : O) :
    zmodDef_370 b q t = 0 ↔ ∃ e : O, t = (q : O) * e := by
  constructor
  · intro h
    have hd : ∀ j, (q : ℤ) ∣ b.repr t j := fun j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa [zmodDef_370] using congrFun h j)
    refine ⟨∑ j, (b.repr t j / q) • b j, ?_⟩
    apply b.repr.injective
    ext j
    rw [core_arithmetic_eq_lem_782, b.repr_sum_self, Int.mul_ediv_cancel' (hd j)]
  · rintro ⟨e, rfl⟩
    exact combinatorics_graph_iff_lem_168 b q e

theorem combinatorics_graph_eq_lem_5852 (b : Module.Basis D ℤ O) (q : ℕ) (t t' : O) :
    zmodDef_370 b q t = zmodDef_370 b q t' ↔ ∃ e : O, t - t' = (q : O) * e := by
  rw [← combinatorics_graph_eq_lem_5302 b q (t - t'), core_arithmetic_eq_lem_5924, sub_eq_zero]

theorem combinatorics_graph_eq_lem_3872 (b : Module.Basis D ℤ O) {q : ℕ} (π : O) {t t' : O}
    (h : zmodDef_370 b q t = zmodDef_370 b q t') : zmodDef_370 b q (π * t) = zmodDef_370 b q (π * t') := by
  obtain ⟨e, he⟩ := (combinatorics_graph_eq_lem_5852 b q t t').1 h
  rw [combinatorics_graph_eq_lem_5852]
  exact ⟨π * e, by rw [← mul_sub, he]; ring⟩

theorem zmod_eq_lem_198 (b : Module.Basis D ℤ O) {q s : ℕ} [NeZero q] (h : s ∣ q) (y : convexMeasureDef_696 D q) :
    zmodDef_370 b s (core_arithmetic_iff_lem_206 b y) = fun j => ZMod.castHom h (ZMod s) (y j) := by
  funext j
  show ((b.repr (core_arithmetic_iff_lem_206 b y) j : ℤ) : ZMod s) = _
  rw [artin_galois_eq_lem_6138, ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]

theorem combinatorics_graph_eq_lem_5626 (b : Module.Basis D ℤ O) {q s : ℕ} [NeZero q] (h : s ∣ q) (x : convexMeasureDef_696 D q) (t : O) :
    zmodDef_370 b s (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b x t)) = zmodDef_370 b s (core_arithmetic_iff_lem_206 b x + t) := by
  rw [zmod_eq_lem_198 b h, combinatorics_graph_eq_lem_3650, zmod_eq_lem_198 b h]
  funext j
  simp only [coreArithmeticDef_818, zmodDef_370, Pi.add_apply, map_add, map_intCast]

theorem combinatorics_graph_eq_lem_528 (b : Module.Basis D ℤ O) {q s : ℕ} [NeZero q] (h : s ∣ q) (r : convexMeasureDef_696 D q) (a : O) :
    zmodDef_370 b s (core_arithmetic_iff_lem_206 b (r - zmodDef_370 b q a)) = zmodDef_370 b s (core_arithmetic_iff_lem_206 b r - a) := by
  rw [zmod_eq_lem_198 b h, core_arithmetic_eq_lem_5924, zmod_eq_lem_198 b h]
  funext j
  simp only [zmodDef_370, Pi.sub_apply, map_sub, map_intCast]

theorem card_eq_lem_382 (b : Module.Basis D ℤ O) {s M N : ℕ} [NeZero N] [NeZero M]
    (hNM : N = s * M) (u : O) (c : convexMeasureDef_696 D N) :
    (Finset.univ.filter fun z : convexMeasureDef_696 D M => zmodDef_370 b N (u + (s : O) * core_arithmetic_iff_lem_206 b z) = c).card =
      if zmodDef_370 b s u = zmodDef_370 b s (core_arithmetic_iff_lem_206 b c) then 1 else 0 := by
  have hs : (s : ℤ) ≠ 0 := by
    intro h0
    apply NeZero.ne N
    rw [hNM, show s = 0 by exact_mod_cast h0, zero_mul]
  have h_step_hyp_62912 : (N : ℤ) = s * M := by rw [hNM]; push_cast; ring
  have key : ∀ z : convexMeasureDef_696 D M, zmodDef_370 b N (u + (s : O) * core_arithmetic_iff_lem_206 b z) = c ↔
      ∀ j, (N : ℤ) ∣ ((c j).val : ℤ) - (b.repr u j + s * (z j).val) := by
    intro z
    rw [funext_iff]
    refine forall_congr' fun j => ?_
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp [zmodDef_370, core_arithmetic_eq_lem_782, artin_galois_eq_lem_6138, map_add]
  have h_step_hyp_12822 : zmodDef_370 b s u = zmodDef_370 b s (core_arithmetic_iff_lem_206 b c) ↔ ∀ j, (s : ℤ) ∣ ((c j).val : ℤ) - b.repr u j := by
    rw [funext_iff]
    refine forall_congr' fun j => ?_
    simp only [zmodDef_370, artin_galois_eq_lem_6138]
    exact ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _
  have inj : ∀ z z' : convexMeasureDef_696 D M, zmodDef_370 b N (u + (s : O) * core_arithmetic_iff_lem_206 b z) = c →
      zmodDef_370 b N (u + (s : O) * core_arithmetic_iff_lem_206 b z') = c → z = z' := by
    intro z z' hz hz'
    rw [key] at hz hz'
    funext j
    have h1 := dvd_sub (hz' j) (hz j)
    have e : (s : ℤ) * (((z j).val : ℤ) - (z' j).val) =
        (((c j).val : ℤ) - (b.repr u j + s * (z' j).val)) -
          (((c j).val : ℤ) - (b.repr u j + s * (z j).val)) := by ring
    have h2 : (s : ℤ) * M ∣ s * (((z j).val : ℤ) - (z' j).val) := by rw [← h_step_hyp_62912, e]; exact h1
    have h3 := Int.dvd_of_mul_dvd_mul_left hs h2
    have h4 : (((z' j).val : ℤ) : ZMod M) = (((z j).val : ℤ) : ZMod M) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 h3
    simpa using h4.symm
  split_ifs with hc
  · have hd := h_step_hyp_12822.1 hc
    obtain ⟨k, hk⟩ : ∃ k : D → ℤ, ∀ j, (s : ℤ) * k j = ((c j).val : ℤ) - b.repr u j :=
      ⟨fun j => (((c j).val : ℤ) - b.repr u j) / s, fun j => Int.mul_ediv_cancel' (hd j)⟩
    have h0 : zmodDef_370 b N (u + (s : O) * core_arithmetic_iff_lem_206 b (fun j => (k j : ZMod M))) = c := by
      rw [key]
      intro j
      have hm : (M : ℤ) ∣ k j - (((k j : ZMod M)).val : ℤ) := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
        simp
      have e : ((c j).val : ℤ) - (b.repr u j + s * ((k j : ZMod M).val : ℤ)) =
          s * (k j - ((k j : ZMod M).val : ℤ)) := by rw [mul_sub, hk]; ring
      rw [h_step_hyp_62912, e]
      exact mul_dvd_mul_left _ hm
    rw [Finset.card_eq_one]
    refine ⟨fun j => (k j : ZMod M), ?_⟩
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hz => inj _ _ hz h0, fun hz => hz ▸ h0⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ hz
    apply hc
    rw [h_step_hyp_12822]
    intro j
    have h1 := (key z).1 hz j
    have h2 : (s : ℤ) ∣ ((c j).val : ℤ) - (b.repr u j + s * (z j).val) := dvd_trans ⟨M, h_step_hyp_62912⟩ h1
    have e : ((c j).val : ℤ) - b.repr u j =
        (((c j).val : ℤ) - (b.repr u j + s * (z j).val)) + s * (z j).val := by ring
    rw [e]
    exact dvd_add h2 (dvd_mul_right _ _)

open Classical in
theorem card_eq_zero_of_ideal_lem {K : Type} [CommRing K] (b : Module.Basis D ℤ O) (ι : O →+* K) {π : O}
    {s ρ : ℕ} [NeZero ρ] (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (h_lt_hyp_108 : s ∣ ρ) (w : O) :
    (Finset.univ.filter fun r : convexMeasureDef_696 D ρ => zmodDef_370 b s (π * core_arithmetic_iff_lem_206 b r) = zmodDef_370 b s w).card =
      if ι w = 0 then (Finset.univ.filter fun r : convexMeasureDef_696 D ρ => zmodDef_370 b s (π * core_arithmetic_iff_lem_206 b r) = 0).card
      else 0 := by
  split_ifs with hw
  · have hmem : w ∈ Ideal.span {π, (s : O)} := by rw [hπ]; exact hw
    obtain ⟨a, e, hae⟩ := Ideal.mem_span_pair.1 hmem
    have hwa : zmodDef_370 b s w = zmodDef_370 b s (π * a) := by
      rw [← hae, combinatorics_graph_eq_lem_3650, mul_comm e, combinatorics_graph_iff_lem_168,     add_zero, mul_comm a π]
    refine Finset.card_equiv (Equiv.subRight (zmodDef_370 b ρ a)) fun r => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.subRight_apply]
    rw [combinatorics_graph_eq_lem_3872 b π (combinatorics_graph_eq_lem_528 b h_lt_hyp_108 r a),       mul_sub, core_arithmetic_eq_lem_5924, sub_eq_zero, hwa]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ hr
    apply hw
    obtain ⟨f, hf⟩ := (combinatorics_graph_eq_lem_5852 b s _ _).1 hr.symm
    have hmem : w ∈ Ideal.span {π, (s : O)} :=
      Ideal.mem_span_pair.2 ⟨core_arithmetic_iff_lem_206 b r, f, by linear_combination -hf⟩
    rw [hπ] at hmem
    exact (RingHom.mem_ker).1 hmem

end CombinatoricsGraphNs1038

open CombinatoricsGraphNs1038

open Classical in
theorem card_eq_of_ideal_lem_4 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π : O}
    {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero ρ] [NeZero M]
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (h_dvd_hyp_234 : s ∣ N₁) (h_lt_hyp_108 : s ∣ ρ) :
    ∃ K₀ : ℕ, ∀ (x : convexMeasureDef_696 D N₁) (c : convexMeasureDef_696 D N),
      (Finset.univ.filter fun separable_eq_lem_16 : convexMeasureDef_696 D ρ × convexMeasureDef_696 D M =>
        zmodDef_370 b N (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b x (π * core_arithmetic_iff_lem_206 b separable_eq_lem_16.1)) + (s : O) * core_arithmetic_iff_lem_206 b separable_eq_lem_16.2) = c).card =
        if ι (core_arithmetic_iff_lem_206 b c) = ι (core_arithmetic_iff_lem_206 b x) then K₀ else 0 := by
  refine ⟨(Finset.univ.filter fun r : convexMeasureDef_696 D ρ => zmodDef_370 b s (π * core_arithmetic_iff_lem_206 b r) = 0).card, fun x c => ?_⟩
  have e1 : ∀ r : convexMeasureDef_696 D ρ,
      (∑ z : convexMeasureDef_696 D M, if zmodDef_370 b N (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b x (π * core_arithmetic_iff_lem_206 b r)) + (s : O) * core_arithmetic_iff_lem_206 b z) = c then 1 else 0) =
        if zmodDef_370 b s (π * core_arithmetic_iff_lem_206 b r) = zmodDef_370 b s (core_arithmetic_iff_lem_206 b c - core_arithmetic_iff_lem_206 b x) then 1 else 0 := by
    intro r
    have h_diff_on_diff_eventually_hyp : zmodDef_370 b s (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b x (π * core_arithmetic_iff_lem_206 b r))) = zmodDef_370 b s (core_arithmetic_iff_lem_206 b c) ↔
        zmodDef_370 b s (π * core_arithmetic_iff_lem_206 b r) = zmodDef_370 b s (core_arithmetic_iff_lem_206 b c - core_arithmetic_iff_lem_206 b x) := by
      rw [combinatorics_graph_eq_lem_5626 b h_dvd_hyp_234, combinatorics_graph_eq_lem_3650, core_arithmetic_eq_lem_5924, eq_sub_iff_add_eq, add_comm]
    rw [← Finset.card_filter, card_eq_lem_382 b hNM]
    exact if_congr h_diff_on_diff_eventually_hyp rfl rfl
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_congr rfl fun r _ => e1 r,
    ← Finset.card_filter, card_eq_zero_of_ideal_lem b ι hπ h_lt_hyp_108, map_sub, sub_eq_zero]

end AnalyticZeroFree.Field.CombinatoricsGraphNs976
