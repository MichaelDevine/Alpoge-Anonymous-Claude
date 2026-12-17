module

public import Proofs.Measure.MeasureAlgHomZmod
public import Proofs.Measure.MeasureIntegrableIntegral104
public import Proofs.Measure.MeasureZmodPrime136
public import Proofs.Measure.MeasurableMeasureZmodLe11
public import Proofs.Metric.DistLogNnrealLe16
import Proofs.Measure.MeasurableMeasureFilterEq15

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs5013
open aux_sym_10020

theorem aux_lem_12930 (z : ℝ) : Loc (aux_sym_1256.aux_decl_140 z 0) := by
  exact ⟨_, aux_sym_1256.finset_lem_14 z 0⟩
theorem aux_le_lem_8693 {z : ℝ} (hz : 0 ≤ z) : aux_sym_5955 (aux_sym_7730.map (aux_sym_1256.aux_decl_140 z 0)) (aux_decl_805 z) ≤ 0 := by
  classical
  obtain ⟨I, hI, h⟩ := aux_sym_1256.aux_lem_12322 (J := 0) le_rfl hz 0
  have hm := measurable_lem_45 (aux_lem_12930 z)
  refine le_of_measure_lem_7 fun A => ?_
  have e := h A
  have c : (↑(AuxNs4295.box z) ∩ A : Set ℤ) = ↑((AuxNs4295.box z).filter (· ∈ A)) :=
    by ext; simp
  rw [inv_zero, zero_pow (by norm_num), abs_nonpos_iff, sub_eq_zero,
    ← aux_sym_1256.eq_of_finset_lem_196 (I := I) (A := fun ω => aux_sym_1256.aux_decl_140 z 0 ω ∈ A)
      fun x y hxy => by beta_reduce; rw [aux_sym_1256.iff_of_finset_lem_54.2 hI hxy]] at e
  rw [map_measureReal_apply hm (.of_discrete), add_zero, AuxNs4295.aux_eq_lem_935,
    aux_eq_lem_7170 (Finset.finite_toSet _), c, Set.ncard_coe_finset, Set.ncard_coe_finset]
  refine e.le.trans_eq ?_
  congr 1
  have := Int.floor_nonneg.2 (Real.exp_pos z).le
  rw [AuxNs4295.box, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast; ring
theorem zmod_exp_le_lem_7 (z : ℝ) (q : ℕ) [NeZero q] : ∃ E : Unit → aux_sym_1797 → ZMod q,
    (AuxNs2909 fun ω α => E α ω) ∧
    (0 ≤ z → (aux_sym_297 fun ω => ∃ α, E α ω ≠ (aux_sym_1256.aux_decl_140 z 0 ω : ZMod q)) ≤ 2 * q / Real.exp z) := by
  obtain ⟨E, hE, hpr⟩ := AuxNs594.measure_zmod_le_lem_2 (σ := Unit) (q := q) fun _ => aux_lem_12930 z
  refine ⟨E, hE, fun hz => hpr.trans ?_⟩
  have hq : 1 ≤ q := NeZero.one_le
  have := aux_lem_26072 (u := q) (by exact_mod_cast hq)
  have hm := measurable_lem_45 (aux_lem_12930 z)
  have e : (aux_sym_7730.map fun ω (_ : Unit) => aux_sym_1256.aux_decl_140 z 0 ω) =
      (aux_sym_7730.map (aux_sym_1256.aux_decl_140 z 0)).map fun x (_ : Unit) => x :=
    (Measure.map_map (Measurable.of_eval fun _ => measurable_id) hm).symm
  have law : aux_sym_5955 (aux_sym_7730.map fun ω (_ : Unit) => aux_sym_1256.aux_decl_140 z 0 ω)
      (Measure.pi fun _ => aux_decl_805 z) ≤ 0 := by
    rw [e, ← AuxNs4295.measure_eq_lem_16]
    exact (aux_le_lem_1140 _ _ _).trans (aux_le_lem_8693 hz)
  have := measure_sum_le_lem (fun _ : Unit => z) (fun _ => q) fun _ => hq
  simp only [Fintype.sum_unique] at this
  linarith [AuxNs594.measure_le_lem_12 (σ := Unit) (fun _ => aux_lem_12930 z) (fun _ => (q : ℤ))
    (fun _ => by exact_mod_cast hq)
    (Measure.pi fun _ => aux_decl_805 z), exp_le_lem_286 z hq]

abbrev aux_sym_36 (J : ℝ) : ℝ := (Real.log J)⁻¹ ^ 2
theorem aux_lem_23256 {J : ℝ} (h : 3 ≤ Real.log J) : 0 < aux_sym_36 J ∧ aux_sym_36 J < 1 / 4 := by
  have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 3) h
  have h0 := inv_pos.2 (by linarith : (0 : ℝ) < Real.log J)
  exact ⟨pow_pos h0 2, by nlinarith⟩
abbrev aux_sym_5528 (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).card
abbrev finsetDef_294 (A : aux_sym_279) (n : ℕ) (J : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 → aux_sym_1256.AuxNs1114 (p := p) (A.res p) n
    (aux_sym_36 J) Λ

variable {A : aux_sym_279} (d : AuxNs273 A) {n : ℕ} {J : ℝ} {Λ : Finset ℝ} (𝒥 : finsetDef_294 A n J Λ)

open Classical in
def AuxNs1031 (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : aux_sym_1797 → ℤ) (y : A.M.F) (aux_sym_8494 : Finset ℕ) : Prop :=
  A.AuxNs1526 y ∧ y.aux_sym_181 = 0 ∧ y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * aux_sym_1256.lo (aux_sym_36 J) l * aux_sym_1256.aux_sym_197 (aux_sym_36 J) * z +
      Real.log J ^ C ∧
    (aux_sym_8494.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 * aux_sym_5528 J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ aux_sym_8494 → ∀ (E : aux_sym_1797 → ZMod ((p : ℕ) ^ n)) (I : Finset aux_sym_247), AuxNs2909 E →
      aux_sym_384.aux_sym_7508 (Setoid.ker E) I → aux_sym_384.aux_sym_7508 (Setoid.ker L) I → aux_sym_1256.finsetDef_295 I (fun ω => E ω ≠ L ω) ≤
        J⁻¹ ^ 4 →
      dist (A.auxDef_6224 p y) ((𝒥 p h h').comb (fun _ : Unit => E)
          fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * (Real.log J)⁻¹ ^ 5

abbrev aux_sym_10288 (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, aux_sym_1256.lo (aux_sym_36 J) l ^ 2 * aux_sym_1256.aux_sym_197 (aux_sym_36 J)
abbrev aux_sym_4666 (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, aux_sym_1256.lo (aux_sym_36 J) l * aux_sym_1256.aux_sym_197 (aux_sym_36 J)

structure AuxNs4072 (b C : ℕ) (J : ℝ) (Λ : Finset ℝ)
    (ζ : ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n) : Prop where
  aux_sym_9646 : 3 ≤ Real.log J
  mem : ∀ l ∈ Λ, 0 < l ∧ aux_sym_1256.aux_sym_231 (aux_sym_36 J) l ≤ Real.log J ^ b
  card : (Λ.card : ℝ) ≤ 2 * Real.log J ^ 2
  aux_sym_5969 : ∃ 𝒥 : finsetDef_294 A n J Λ, (∀ P h h', (𝒥 P h h').zmodDistNnrealDef_4 ∧ @ζ P = @aux_sym_2084 _ _ _ _ _ _ _
    (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : aux_sym_1797 → ℤ),
      C * Real.log J ≤ z → z ≤ 2 * J → aux_sym_1256.AuxNs131 J z L →
      ∃ y aux_sym_8494, AuxNs1031 d 𝒥 C l j z L y aux_sym_8494

structure ZmodDistLogStruct (c : ℝ) (b C : ℕ) (J κ : ℝ) (ζ : ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n)
    (j : Fin n) (z : ℝ)
    (L : aux_sym_1797 → ℤ) (y : A.M.F) (aux_sym_8494 : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.aux_sym_181| ≤ 4 * Real.log J ^ 2
  aux_sym_4207 : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √(Real.log J)) * (j + 1) * κ * z +
      2 * Real.log J ^ 2 * (Real.log J ^ b * Real.log J ^ C + 2 * c * (Real.log J ^ (b + 5)) ^ 2)
  card_fld_2 : (aux_sym_8494.card : ℝ) ≤ 2 * (Real.log J)⁻¹ ^ 3 * aux_sym_5528 J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ aux_sym_8494 →
    ∀ E : Unit → aux_sym_1797 → ZMod ((P : ℕ) ^ n), (AuxNs2909 fun ω α => E α ω) →
    (aux_sym_297 fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 → dist (A.auxDef_6224 P y)
      (ζ P E (Pi.single ((), j) 1)) ≤
      2 * Real.log J ^ 2 * (2 + Real.log J ^ b * (2 * (Real.log J)⁻¹ ^ 5) +
        √(8 * Real.log J ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : aux_sym_1797 → ℤ} {y : A.M.F} {aux_sym_8494 : Finset ℕ}

theorem AuxNs1031.aux_sym_7862 (h : AuxNs1031 d 𝒥 C l j z L y aux_sym_8494) : y.AuxNs381 (Real.log J + 2) := by
  refine ⟨fun a ha => top_unique ?_, fun a ha => le_bot_iff.1 ?_⟩
  · rw [← h.2.2.2.1]; exact y.anti ha
  · rw [← h.2.2.1]; exact y.anti ha.le
open Classical in
theorem AuxNs1031.aux_sym_27 (h : AuxNs1031 d 𝒥 C l j z L y aux_sym_8494) (hL : Loc L) {P : Nat.Primes} (h₁ h₂)
    (hP : P.1 ∉ aux_sym_8494)
    {E : Unit → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun ω α => E α ω)
    (hat : (aux_sym_297 fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.auxDef_6224 P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤
      2 * (Real.log J)⁻¹ ^ 5 := by
  have aux_sym_4735 : AuxNs2909 (E ()) := aux_sym_1256.aux_sym_1069.aux_lem_17925 hE (Equiv.funUnique Unit _)
  obtain ⟨I, hI, hI'⟩ := aux_sym_1256.aux_sym_1069.finset_exists_lem_9 aux_sym_4735.1 hL
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I aux_sym_4735 (aux_sym_1256.iff_of_finset_lem_54.1 hI)
    (aux_sym_1256.iff_of_finset_lem_54.1 hI') ?_
  rw [← aux_sym_1256.eq_of_finset_lem_196 (A := fun ω => E () ω ≠ (L ω : ZMod _))
    (I := I) fun x y hxy => by beta_reduce; rw [hI hxy, hI' hxy]]
  exact (AuxNs594.aux_le_lem_3747 fun ω hω => ⟨(), hω⟩).trans hat
open Classical in
theorem nnreal_sum_eq_lem_2 (η : ℝ) (j : Fin n) :
    (fun q : Unit × Λ × Fin n => (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) (q.1, q.2.2) *
      (aux_sym_1256.lo η q.2.1).toNNReal) =
      ∑ l : Λ, (aux_sym_1256.lo η l).toNNReal • fun q : Unit × Λ × Fin n => if q.2 = (l, j) then
        (1 : ℝ≥0) else 0 := by
  funext ⟨u, l, i⟩
  simp [Pi.single_apply, Finset.sum_apply, ite_and]
theorem aux_le_lem_46 {t : ℝ} (ht : 3 ≤ t) (b : ℕ) {N : ℕ} (hN : (N : ℝ) ≤ 2 * t ^ 2) :
    N * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ ⌊t ^ (b + 5)⌋₊ := by
  have aux_sym_9449 : (0 : ℝ) ≤ t := by linarith
  have hb : 1 ≤ t ^ b := one_le_pow₀ (by linarith)
  have h3 : 2 * t + 8 ≤ t ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 ht)) aux_sym_9449]
  apply Nat.le_floor
  push_cast
  rw [pow_add]
  nlinarith [mul_le_mul hN (add_le_add_right (Nat.ceil_lt_add_one
      (mul_nonneg (pow_nonneg aux_sym_9449 b) (by linarith : (0 : ℝ) ≤ t + 2))).le 1) (by positivity)
        (by positivity),
    mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg t) (zero_le_one.trans hb)),
    mul_nonneg (sq_nonneg t) (sub_nonneg.2 hb)]
theorem AuxNs4072.aux_exists_lem_80 {c : ℝ} (hA : d.aux_decl_646 c) {b : ℕ} {ζ} (h : AuxNs4072 d b C J Λ ζ)
    (j : Fin n)
    (hz : C * Real.log J ≤ z) (hz' : z ≤ 2 * J) (size : aux_sym_1256.AuxNs131 J z L) : ∃ y aux_sym_8494 err,
      (A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y ⌊Real.log J ^ (b + 5)⌋₊) ∧ ZmodDistLogStruct d c b C J (aux_sym_10288 J Λ) ζ j z L y
        aux_sym_8494 err := by
  obtain ⟨𝒥, h_step_6528, lifts⟩ := h.aux_sym_5969
  choose y aux_sym_8494 hy using fun l : Λ => lifts l j z L hz hz' size
  have t0 : (0 : ℝ) < Real.log J := by linarith [h.aux_sym_9646]
  have hη := aux_lem_23256 h.aux_sym_9646
  have c0 := mul_nonneg zero_le_two hA.nonneg
  have aux_sym_4065 : 0 ≤ 2 * (Real.log J)⁻¹ ^ 5 := mul_nonneg zero_le_two (pow_nonneg (inv_nonneg.2 t0.le) 5)
  have lam : ∀ l : Λ, 0 ≤ aux_sym_1256.lo (aux_sym_36 J) l ∧ aux_sym_1256.lo (aux_sym_36 J) l ≤ Real.log J ^ b :=
    fun l =>
    ⟨mul_nonneg (h.mem l l.2).1.le (by linarith [hη.2]),
      le_trans (mul_le_mul_of_nonneg_left (by linarith [hη.1]) (h.mem l l.2).1.le) (h.mem l l.2).2⟩
  set t : Λ → ℝ≥0 := fun l => (aux_sym_1256.lo (aux_sym_36 J) l).toNNReal
  have ht : ∀ l, (t l : ℝ) = aux_sym_1256.lo (aux_sym_36 J) l := fun l => Real.coe_toNNReal _ (lam l).1
  choose y' h_step_11047 h_step_46300 h_step_25515 h_step_55258 using fun l => dist_le_of_nnreal_lem_53 d (hy l).1 (hy l).aux_sym_7862 (t l)
  have hcard : ((Finset.univ : Finset Λ).card : ℝ) ≤ 2 * Real.log J ^ 2 := by simpa using h.card
  have hs := aux_le_lem_46 h.aux_sym_9646 b hcard
  have hρ := Nat.floor_le (pow_nonneg t0.le (b + 5))
  obtain ⟨Y, err, aux_sym_4378, hY⟩ := card_exists_of_finset_lem d y' hA
    (Nat.le_floor (by push_cast; exact one_le_pow₀ (by linarith [h.aux_sym_9646]))) h_step_11047
      (fun l => (h_step_46300 l).mono
      (Nat.add_le_add_right (Nat.ceil_mono (by
        rw [ht]; exact mul_le_mul_of_nonneg_right (lam l).2 (by linarith))) 1)) Finset.univ hs
  refine ⟨Y, Finset.univ.biUnion aux_sym_8494, err, ⟨hY.fin, aux_sym_4378.mono hs⟩, ?_, hY.aux_sym_4207, fun T => ?_,
    ?_, ?_⟩
  ·
    have e : ∀ l, |(y' l).aux_sym_181| ≤ 2 := fun l => by
      simpa [aux_sym_6440.aux_sym_1080, (hy l).2.1] using
        (aux_sym_6440.dist_le_lem_339 (AuxNs2793.aux_sym_1852 A) (y' l) (t l • y l)).trans (h_step_55258 l)
    have := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => e l)
    rw [Finset.sum_const, nsmul_eq_mul] at this
    rw [hY.mean]; linarith
  ·
    have hD : ∀ l : Λ, d.D (y' l) ≤ (1 + 3 / √(Real.log J)) * (j + 1) *
        (aux_sym_1256.lo (aux_sym_36 J) l ^ 2 * aux_sym_1256.aux_sym_197 (aux_sym_36 J)) * z + Real.log J ^ b * Real.log J ^ C :=
      fun l => by
        have := (h_step_25515 l).trans (mul_le_mul_of_nonneg_left (hy l).2.2.2.2.1 (t l).2)
        rw [ht] at this
        linarith [mul_le_mul_of_nonneg_right (lam l).2 (pow_nonneg t0.le C)]
    have s := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hD l
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => aux_sym_1256.lo (aux_sym_36 J) l ^ 2 * aux_sym_1256.aux_sym_197 (aux_sym_36 J)] at s
    rw [aux_sym_10288]
    linarith [hY.height T, mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (pow_nonneg t0.le b) (pow_nonneg t0.le C)),
      mul_le_mul hcard (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hρ 2) c0)
        (mul_nonneg c0 (sq_nonneg _)) (by positivity)]
  ·
    have e : Real.log J ^ 2 * ((Real.log J)⁻¹ ^ 5 * aux_sym_5528 J) = (Real.log J)⁻¹ ^ 3 * aux_sym_5528 J := by
      rw [← mul_assoc, show 5 = 2 + 3 from rfl, pow_add, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ t0.ne',
        one_pow, one_mul]
    have s := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => (hy l).2.2.2.2.2.1
    rw [Finset.sum_const, nsmul_eq_mul] at s
    have := (Nat.cast_le (α := ℝ)).2 (Finset.card_biUnion_le (s := Finset.univ) (t := aux_sym_8494))
    push_cast at this
    linarith [mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (pow_nonneg (inv_nonneg.2 t0.le) 5) (Nat.cast_nonneg (aux_sym_5528 J)))]
  ·
    intro P h₁ h₂ hP E hE hat
    have hl : ∀ l : Λ, dist (A.auxDef_6224 P (y' l)) ((𝒥 P h₁ h₂).comb E (t l • fun q : Unit × Λ × Fin n =>
        if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤ 2 + Real.log J ^ b * (2 * (Real.log J)⁻¹ ^ 5) :=
          fun l => by
      have e := mul_le_mul_of_nonneg_left ((hy l).aux_sym_27 size.aux_decl_367 h₁ h₂
        (fun h => hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, h⟩)) hE hat) (t l).coe_nonneg
      rw [← aux_sym_10020.dist_eq_of_nnreal_lem] at e
      have e' : dist (A.auxDef_6224 P (y' l)) (t l • A.auxDef_6224 P (y l)) ≤ 2 := by
        rw [← aux_sym_279.eq_of_nnreal_lem_449]
        exact ((aux_sym_279.aux_lem_20003 (P := P)).dist_le_mul _ _).trans (by simpa using h_step_55258 l)
      rw [(𝒥 P h₁ h₂).aux_sym_9718 E _ _ hE]
      have := (dist_triangle _ _ _).trans (add_le_add e' e)
      rw [ht] at this
      linarith [mul_le_mul_of_nonneg_right (lam l).2 aux_sym_4065]
    rw [(h_step_6528 P h₁ h₂).2]; unfold aux_sym_2084; rw [nnreal_sum_eq_lem_2]
    refine (hY.red P ((𝒥 P h₁ h₂).comb E) _ (by simpa using (𝒥 P h₁ h₂).aux_sym_9718 E 0 0 hE)
      fun u v => (𝒥 P h₁ h₂).aux_sym_10549 E u v hE).trans ((add_le_add
        (Finset.sum_le_sum fun l _ => hl l)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hρ (by norm_num : (0 : ℝ) ≤ 8)) (hY.aux_sym_4207 P)))
            (Nat.cast_nonneg _))).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_right hcard (add_nonneg (add_nonneg zero_le_two
      (mul_nonneg (pow_nonneg t0.le b) aux_sym_4065)) (Real.sqrt_nonneg _))
end aux_sym_4249.AuxNs1028.AuxNs5013
