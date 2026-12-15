module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart77
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart7

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.ConvexMeasureNs2088
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

private theorem artin_galois_eq_of_zmod_lem_10 {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℤ O) {q : ℕ} (x : convexMeasureDef_696 D q) (j : D) (z : ZMod q) :
    core_arithmetic_iff_lem_206 b (x + Pi.single j z) = core_arithmetic_iff_lem_206 b x + (((x j + z).val : ℤ) - ((x j).val : ℤ)) • b j := by
  unfold core_arithmetic_iff_lem_206
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp [sub_smul]
  · intro c _ hc
    simp [Pi.single_eq_of_ne hc]
  · intro h
    exact absurd (Finset.mem_univ j) h

private theorem artin_galois_dvd_of_zmod_lem {q Y : ℕ} [NeZero q] (h_step_hyp_10548 : Y ∣ q) (a z : ZMod q) (hz : Y ∣ z.val) :
    (Y : ℤ) ∣ ((a + z).val : ℤ) - (a.val : ℤ) := by
  rw [ZMod.val_add]
  have h := Nat.mod_add_div (a.val + z.val) q
  have h' : (((a.val + z.val) % q : ℕ) : ℤ) + (q : ℤ) * ((a.val + z.val) / q : ℕ) = a.val + z.val := by
    exact_mod_cast h
  have e : (((a.val + z.val) % q : ℕ) : ℤ) - (a.val : ℤ) =
      (z.val : ℤ) - (q : ℤ) * ((a.val + z.val) / q : ℕ) := by
    linarith
  rw [e]
  exact dvd_sub (Int.natCast_dvd_natCast.2 hz) (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 h_step_hyp_10548) _)

private theorem artin_galois_eq_lem_684 {Y N' r s : ℕ} (hr : r < Y) (hN : 0 < N') :
    (r + Y * s) % (Y * N') = r + Y * (s % N') := by
  have h := Nat.mod_add_div s N'
  have e : r + Y * s = (r + Y * (s % N')) + (Y * N') * (s / N') := by
    conv_lhs => rw [← h]
    ring
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have hk : s % N' + 1 ≤ N' := Nat.mod_lt s hN
  calc r + Y * (s % N') < Y + Y * (s % N') := Nat.add_lt_add_right hr _
    _ = Y * (s % N' + 1) := by ring
    _ ≤ Y * N' := Nat.mul_le_mul_left Y hk

private theorem card_zmod_le_lem_10 {m N' : ℕ} [NeZero m] [NeZero N'] (c v : ZMod m) (core_arithmetic_eq_lem_15176 : IsUnit v)
    (S : Finset (ZMod m)) :
    ((Finset.univ.filter fun t : ZMod N' => c + ((t.val : ℕ) : ZMod m) * v ∈ S).card : ℝ) ≤
      S.card * ((N' : ℝ) / m + 1) := by
  classical
  have hsub : (Finset.univ.filter fun t : ZMod N' => c + ((t.val : ℕ) : ZMod m) * v ∈ S) ⊆
      S.biUnion fun z => Finset.univ.filter fun t : ZMod N' => ((t.val : ℕ) : ZMod m) = (z - c) * ↑core_arithmetic_eq_lem_15176.unit⁻¹ := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨_, ht, ?_⟩
    rw [add_sub_cancel_left]
    rw [mul_assoc, core_arithmetic_eq_lem_15176.mul_val_inv, mul_one]
  have matrix_linear_le_lem_796 : ∀ z : ZMod m,
      ((Finset.univ.filter fun t : ZMod N' => ((t.val : ℕ) : ZMod m) = z).card : ℝ) ≤ (N' : ℝ) / m + 1 := by
    intro z
    have hle : (Finset.univ.filter fun t : ZMod N' => ((t.val : ℕ) : ZMod m) = z).card ≤
        (Finset.range (N' / m + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun t => t.val / m) ?_ ?_
      · intro t _
        simp only [Finset.coe_range, Set.mem_Iio]
        have := Nat.div_le_div_right (c := m) (ZMod.val_lt t).le
        omega
      · intro x hx y hy hxy
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
        have hxy' : x.val / m = y.val / m := hxy
        have absDef_164 : x.val % m = y.val % m := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hx.trans hy.symm)
        have h1 := Nat.div_add_mod x.val m
        have h2 := Nat.div_add_mod y.val m
        exact ZMod.val_injective _ (by rw [← h1, ← h2, hxy', absDef_164])
    rw [Finset.card_range] at hle
    have h3 : ((N' / m : ℕ) : ℝ) ≤ (N' : ℝ) / m := Nat.cast_div_le
    calc _ ≤ ((N' / m + 1 : ℕ) : ℝ) := by exact_mod_cast hle
      _ ≤ _ := by push_cast; linarith
  calc _ ≤ ((S.biUnion fun z => Finset.univ.filter fun t : ZMod N' =>
          ((t.val : ℕ) : ZMod m) = (z - c) * ↑core_arithmetic_eq_lem_15176.unit⁻¹).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ z ∈ S, ((Finset.univ.filter fun t : ZMod N' =>
          ((t.val : ℕ) : ZMod m) = (z - c) * ↑core_arithmetic_eq_lem_15176.unit⁻¹).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ S, ((N' : ℝ) / m + 1) := Finset.sum_le_sum fun z _ => matrix_linear_le_lem_796 _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem card_eq_lem_266 {G : Type} [AddGroup G] [Fintype G] [DecidableEq G] (R : G → Prop)
    [DecidablePred R] (g : G) :
    (Finset.univ.filter fun t => R (t + g)).card = (Finset.univ.filter R).card := by
  refine Finset.card_bij (fun t _ => t + g) ?_ ?_ ?_
  · intro t ht
    simpa using ht
  · intro a _ b _ h
    exact add_right_cancel h
  · intro y hy
    exact ⟨y - g, by simpa using hy, by simp⟩

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {Y : ℕ} {ζ : ℝ}

theorem card_zmod_le_of_prime_lem_2 (T : w.ArtinGaloisNs2816 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N']
    [NeZero (w.cardDef_12 Y N')] (hY : 2 ≤ Y) (hN : 2 ≤ N') {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (h_step_hyp_31808 : Y < (P : ℕ))
    {n : ℕ} [NeZero ((P : ℕ) ^ n)] (a : ZMod Y) (s : ZMod ((P : ℕ) ^ n)) (S : Finset (ZMod ((P : ℕ) ^ n))) :
    ((Finset.univ.filter fun t : ZMod (w.cardDef_12 Y N') =>
        w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (T.IsSuppAbsLePred β N' (a, t))) - s ∈ S).card : ℝ) / Fintype.card (ZMod (w.cardDef_12 Y N')) ≤
      (S.card : ℝ) / Fintype.card (ZMod ((P : ℕ) ^ n)) + ((P : ℕ) ^ n : ℝ) / N' := by
  classical
  haveI : NeZero (Y * N') := ⟨Nat.mul_ne_zero (NeZero.ne Y) (NeZero.ne N')⟩
  have hψ : ∀ a a' x x', core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (T.IsSuppAbsLePred β N' (a, x)) - core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (T.IsSuppAbsLePred β N' (a', x')) ∈ T.𝔞 ↔
      a = a' := (T.mvpoly_poly_prop_of_scheme_lem_2 β N').choose_spec
  obtain ⟨j, hj⟩ := w.artin_galois_exists_of_prime_zmod_lem hP β n
  obtain ⟨C, hC⟩ : ∃ C : Finset (convexMeasureDef_696 w.D (Y * N')),
      C = Finset.univ.filter fun x => ((T.IsSuppAbsLePred β N').symm x).1 = a := ⟨_, rfl⟩
  have h_poly_hyp_52 : ∀ x, x ∈ C ↔ ((T.IsSuppAbsLePred β N').symm x).1 = a := by
    intro x
    rw [hC]
    simp
  have h_step_hyp_25626 : ∀ x, x ∈ C ↔ core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) x - core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (T.IsSuppAbsLePred β N' (a, 0)) ∈ T.𝔞 := by
    intro x
    have h := hψ ((T.IsSuppAbsLePred β N').symm x).1 a ((T.IsSuppAbsLePred β N').symm x).2 0
    rw [Prod.mk.eta, Equiv.apply_symm_apply] at h
    rw [h_poly_hyp_52]
    exact h.symm
  have h_not_hyp_46 : ∀ (R : convexMeasureDef_696 w.D (Y * N') → Prop) [DecidablePred R],
      (Finset.univ.filter fun t : ZMod (w.cardDef_12 Y N') => R (T.IsSuppAbsLePred β N' (a, t))).card = (C.filter R).card := by
    intro R _
    refine Finset.card_bij (fun t _ => T.IsSuppAbsLePred β N' (a, t)) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨(h_poly_hyp_52 _).2 (by simp), ht⟩
    · intro t₁ _ t₂ _ h
      exact (Prod.mk.inj ((T.IsSuppAbsLePred β N').injective h)).2
    · intro x hx
      simp only [Finset.mem_filter] at hx
      have hx1 := (h_poly_hyp_52 x).1 hx.1
      have hxe : T.IsSuppAbsLePred β N' (a, ((T.IsSuppAbsLePred β N').symm x).2) = x := by
        rw [← hx1, Prod.mk.eta, Equiv.apply_symm_apply]
      refine ⟨((T.IsSuppAbsLePred β N').symm x).2, ?_, hxe⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hxe]
      exact hx.2
  have h_card_eq_hyp_16 : (C.card : ℝ) = w.cardDef_12 Y N' := by
    have h := h_not_hyp_46 (fun _ => True)
    rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.filter_true_of_mem (fun _ _ => trivial),
      Finset.card_univ, ZMod.card] at h
    exact_mod_cast h.symm
  have h_step_hyp_44930 : ((Y : ℕ) : 𝓞 L) ∈ T.𝔞 := by
    have h := Ideal.absNorm_mem T.𝔞
    rwa [T.absNorm_eq] at h
  obtain ⟨e, he⟩ : ∃ e : ZMod N' → convexMeasureDef_696 w.D (Y * N'),
      e = fun t => Pi.single j ((t.val * Y : ℕ) : ZMod (Y * N')) := ⟨_, rfl⟩
  have het : ∀ t, e t = Pi.single j ((t.val * Y : ℕ) : ZMod (Y * N')) := fun t => by rw [he]
  have hinv : ∀ x t, core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (x + e t) - core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) x ∈ T.𝔞 := by
    intro x t
    rw [het, artin_galois_eq_of_zmod_lem_10, add_sub_cancel_left]
    have hd : (Y : ℤ) ∣ (((x j + ((t.val * Y : ℕ) : ZMod (Y * N'))).val : ℤ) - ((x j).val : ℤ)) := by
      apply artin_galois_dvd_of_zmod_lem (dvd_mul_right Y N')
      rw [ZMod.val_natCast]
      exact (Nat.dvd_mod_iff (dvd_mul_right Y N')).2 (dvd_mul_left Y t.val)
    obtain ⟨k, hk⟩ := hd
    rw [hk, zsmul_eq_mul]
    push_cast
    exact T.𝔞.mul_mem_right _ (T.𝔞.mul_mem_right _ h_step_hyp_44930)
  have h_step_hyp_21268 : ∀ x t, x + e t ∈ C ↔ x ∈ C := by
    intro x t
    rw [h_step_hyp_25626, h_step_hyp_25626]
    constructor
    · intro h
      have h' := T.𝔞.sub_mem h (hinv x t)
      rwa [sub_sub_sub_cancel_left] at h'
    · intro h
      have h' := T.𝔞.add_mem (hinv x t) h
      rwa [sub_add_sub_cancel] at h'
  have hshift : ∀ t, (C.filter fun x => w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (x + e t)) - s ∈ S).card =
      (C.filter fun x => w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) x) - s ∈ S).card := by
    intro t
    refine Finset.card_bij (fun x _ => x + e t) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨(h_step_hyp_21268 x t).2 hx.1, hx.2⟩
    · intro x₁ _ x₂ _ h
      exact add_right_cancel h
    · intro y hy
      simp only [Finset.mem_filter] at hy
      refine ⟨y - e t, ?_, sub_add_cancel y (e t)⟩
      simp only [Finset.mem_filter, sub_add_cancel]
      exact ⟨(h_step_hyp_21268 (y - e t) t).1 (by rw [sub_add_cancel]; exact hy.1), hy.2⟩
  have hsum : (N' : ℝ) * (C.filter fun x => w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) x) - s ∈ S).card =
      ∑ x ∈ C, ((Finset.univ.filter fun t : ZMod N' => w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (x + e t)) - s ∈ S).card : ℝ) := by
    have h : ∑ t : ZMod N', ((C.filter fun x => w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (x + e t)) - s ∈ S).card : ℝ) =
        (N' : ℝ) * (C.filter fun x => w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) x) - s ∈ S).card := by
      simp only [hshift, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [← h]
    simp only [Finset.card_filter]
    push_cast
    exact Finset.sum_comm
  have hcop : Nat.Coprime Y (P : ℕ) :=
    Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd P.2).2 (Nat.not_dvd_of_pos_of_lt (NeZero.pos Y) h_step_hyp_31808))
  have h_det_hyp_58 : IsUnit ((Y : ℕ) : ZMod ((P : ℕ) ^ n)) :=
    (ZMod.isUnit_iff_coprime Y ((P : ℕ) ^ n)).2 (Nat.Coprime.pow_right n hcop)
  obtain ⟨u, hu⟩ : ∃ u, u = w.matrix_linear_exists_lem_470 P n (w.matrix_linear_eq_of_mvpoly_poly_lem β j) := ⟨_, rfl⟩
  obtain ⟨v, abs_sum_le_lem_246⟩ : ∃ v : ZMod ((P : ℕ) ^ n), v = (Y : ZMod ((P : ℕ) ^ n)) * u := ⟨_, rfl⟩
  have core_arithmetic_eq_lem_15176 : IsUnit v := by
    rw [abs_sum_le_lem_246, hu]
    exact h_det_hyp_58.mul hj
  have matrix_linear_exists_lem_288 : ∀ x, ((Finset.univ.filter fun t : ZMod N' => w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (x + e t)) - s ∈ S).card : ℝ) ≤
      S.card * ((N' : ℝ) / ((P : ℕ) ^ n : ℕ) + 1) := by
    intro x
    obtain ⟨r, h_step_hyp_7974⟩ : ∃ r, r = (x j).val % Y := ⟨_, rfl⟩
    obtain ⟨s0, h_step_hyp_21154⟩ : ∃ s0, s0 = (x j).val / Y := ⟨_, rfl⟩
    have h_step_hyp_28524 : (x j).val = r + Y * s0 := by
      rw [h_step_hyp_7974, h_step_hyp_21154]
      exact (Nat.mod_add_div _ _).symm
    have hr : r < Y := h_step_hyp_7974 ▸ Nat.mod_lt _ (NeZero.pos Y)
    have hs0 : s0 < N' := h_step_hyp_21154 ▸ Nat.div_lt_of_lt_mul (ZMod.val_lt _)
    obtain ⟨c0, hc0⟩ : ∃ c0 : ZMod ((P : ℕ) ^ n),
        c0 = w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) x) - s - ((Y * s0 : ℕ) : ZMod ((P : ℕ) ^ n)) * u := ⟨_, rfl⟩
    have key : ∀ t : ZMod N', w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (x + e t)) - s ∈ S ↔
        c0 + (((t + (s0 : ZMod N')).val : ℕ) : ZMod ((P : ℕ) ^ n)) * v ∈ S := by
      intro t
      have zmodDef_48 : (x j + ((t.val * Y : ℕ) : ZMod (Y * N'))).val = r + Y * (t + (s0 : ZMod N')).val := by
        rw [ZMod.val_add (x j), ZMod.val_natCast, Nat.add_mod_mod, ZMod.val_add t, ZMod.val_cast_of_lt hs0, h_step_hyp_28524,
          show r + Y * s0 + t.val * Y = r + Y * (t.val + s0) by ring]
        exact artin_galois_eq_lem_684 hr (NeZero.pos N')
      have hrd : w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (x + e t)) - s =
          c0 + (((t + (s0 : ZMod N')).val : ℕ) : ZMod ((P : ℕ) ^ n)) * v := by
        rw [het, artin_galois_eq_of_zmod_lem_10, map_add, map_zsmul, zmodDef_48, h_step_hyp_28524, zsmul_eq_mul, hc0, abs_sum_le_lem_246, hu]
        push_cast
        ring
      rw [hrd]
    rw [Finset.filter_congr (fun t _ => key t)]
    have h := card_eq_lem_266 (fun t : ZMod N' => c0 + ((t.val : ℕ) : ZMod ((P : ℕ) ^ n)) * v ∈ S)
      (s0 : ZMod N')
    rw [h]
    exact card_zmod_le_lem_10 c0 v core_arithmetic_eq_lem_15176 S
  have hM : (0 : ℝ) < w.cardDef_12 Y N' := by exact_mod_cast NeZero.pos _
  have val_fld_4070 : (0 : ℝ) < N' := by exact_mod_cast NeZero.pos _
  have hm0 : (0 : ℝ) < ((P : ℕ) ^ n : ℕ) := by exact_mod_cast NeZero.pos _
  have h_step_hyp_57186 : (S.card : ℝ) ≤ ((P : ℕ) ^ n : ℕ) := by
    have h := Finset.card_le_univ S
    rw [ZMod.card] at h
    exact_mod_cast h
  have hbound : (N' : ℝ) * (C.filter fun x => w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) x) - s ∈ S).card ≤
      (w.cardDef_12 Y N' : ℝ) * (S.card * ((N' : ℝ) / ((P : ℕ) ^ n : ℕ) + 1)) := by
    rw [hsum]
    calc _ ≤ ∑ _x ∈ C, ((S.card : ℝ) * ((N' : ℝ) / ((P : ℕ) ^ n : ℕ) + 1)) := Finset.sum_le_sum fun x _ => matrix_linear_exists_lem_288 x
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, h_card_eq_hyp_16]
  have hF : ((Finset.univ.filter fun t : ZMod (w.cardDef_12 Y N') =>
      w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (T.IsSuppAbsLePred β N' (a, t))) - s ∈ S).card : ℝ) =
      (C.filter fun x => w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) x) - s ∈ S).card := by
    exact_mod_cast h_not_hyp_46 (fun x => w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) x) - s ∈ S)
  rw [hF, ZMod.card, ZMod.card, div_le_iff₀ hM]
  have h_step_hyp_53228 : (((P : ℕ) : ℝ) ^ n) = (((P : ℕ) ^ n : ℕ) : ℝ) := by push_cast; rfl
  rw [h_step_hyp_53228]
  generalize ((C.filter fun x => w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) x) - s ∈ S).card : ℝ) = K at hbound ⊢
  generalize (((P : ℕ) ^ n : ℕ) : ℝ) = m at hbound h_step_hyp_57186 hm0 ⊢
  generalize (S.card : ℝ) = c at hbound h_step_hyp_57186 ⊢
  generalize (w.cardDef_12 Y N' : ℝ) = M at hbound hM ⊢
  have coreArithmeticDef_2274 : M * (c * ((N' : ℝ) / m + 1)) = (M * (c / m + c / N')) * N' := by
    field_simp
  rw [coreArithmeticDef_2274] at hbound
  have h2 : K ≤ M * (c / m + c / N') := by
    rw [mul_comm] at hbound
    exact le_of_mul_le_mul_right hbound val_fld_4070
  have h3 : c / N' ≤ m / N' := div_le_div_of_nonneg_right h_step_hyp_57186 val_fld_4070.le
  calc K ≤ M * (c / m + c / N') := h2
    _ ≤ M * (c / m + m / N') := mul_le_mul_of_nonneg_left (by linarith) hM.le
    _ = (c / m + m / N') * M := by ring

end AnalyticZeroFree.Field.Quantitative.ConvexMeasureNs2088
