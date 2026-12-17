module

public import Proofs.Measure.MeasureAlgHomZmod
public import Proofs.Measure.MeasureIntegrableIntegral46
public import Proofs.Measure.MeasureZmodPrime48
public import Proofs.Measure.MeasurableMeasureZmodLe
public import Proofs.Metric.DistLogNnrealLe5
import Proofs.Measure.MeasurableMeasureFilterEq6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs5013
open aux_sym_10020

theorem aux_lem_12930 (z : ℝ) : Loc (aux_sym_1256.aux_decl_140 z 0) := ⟨_, aux_sym_1256.finset_lem_14 z 0⟩

theorem aux_le_lem_8693 {z : ℝ} (hz : 0 ≤ z) : aux_sym_5955 (aux_sym_7730.map (aux_sym_1256.aux_decl_140 z 0)) (aux_decl_805 z) ≤ 0 := by
  classical
  obtain ⟨I, hI, h⟩ := aux_sym_1256.aux_lem_12322 (J := 0) le_rfl hz 0
  refine ciSup_le fun S => ?_
  have dep : DependsOn (fun ω => aux_sym_1256.aux_decl_140 z 0 ω ∈ S) (I : Set aux_sym_247) := fun ω ω' e => by
    simp only [aux_sym_1256.iff_of_finset_lem_54.2 hI e]
  have card : ((AuxNs4295.box z).card : ℝ) = 2 * ⌊Real.exp z⌋ + 1 := by
    have := Int.card_Icc_of_le (a := -⌊Real.exp z⌋) (b := ⌊Real.exp z⌋)
      (by linarith [Int.floor_nonneg.2 (Real.exp_pos z).le])
    rw [AuxNs4295.box, ← Int.cast_natCast, this]
    push_cast
    ring
  have inter : (AuxNs4295.box z : Set ℤ) ∩ S = ((AuxNs4295.box z).filter (· ∈ S) : Finset ℤ) := by
    ext x
    simp
  rw [map_measureReal_apply (measurable_lem_45 (aux_lem_12930 z)) MeasurableSet.of_discrete, AuxNs4295.aux_eq_lem_935,
    aux_eq_lem_7170 (Finset.finite_toSet _), inter, Set.ncard_coe_finset, Set.ncard_coe_finset, card]
  have := h S
  rw [← aux_sym_1256.eq_of_finset_lem_196 dep] at this
  simpa [aux_sym_297, AuxNs4295.box, Set.preimage] using this

theorem zmod_exp_le_lem_7 (z : ℝ) (q : ℕ) [NeZero q] : ∃ E : Unit → aux_sym_1797 → ZMod q, (AuxNs2909 fun ω α => E α ω) ∧
    (0 ≤ z → (aux_sym_297 fun ω => ∃ α, E α ω ≠ (aux_sym_1256.aux_decl_140 z 0 ω : ZMod q)) ≤ 2 * q / Real.exp z) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := aux_lem_26072 (u := q) (by exact_mod_cast hq)
  obtain ⟨E, hE, h⟩ := AuxNs594.measure_zmod_le_lem_2 (q := q) (Z := fun _ : Unit => aux_sym_1256.aux_decl_140 z 0) fun _ => aux_lem_12930 z
  refine ⟨E, hE, fun hz => h.trans ?_⟩
  rw [AuxNs594.measure_eq_lem_11 (Z := fun ω => aux_sym_1256.aux_decl_140 z 0 ω % (q : ℤ)) ((aux_lem_12930 z).comp (· % (q : ℤ)))]
  refine (aux_le_lem_5041 _ ((aux_decl_805 z).map (· % (q : ℤ))) _).trans ?_
  linarith [AuxNs594.le_of_measurable_measure_lem_6 (aux_lem_12930 z) (· % (q : ℤ)) (aux_decl_805 z), aux_le_lem_8693 hz, exp_le_lem_286 z hq]

abbrev aux_sym_36 (J : ℝ) : ℝ := (Real.log J)⁻¹ ^ 2
theorem aux_lem_23256 {J : ℝ} (h : 3 ≤ Real.log J) : 0 < aux_sym_36 J ∧ aux_sym_36 J < 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [aux_sym_36, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith
abbrev aux_sym_5528 (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).card
abbrev finsetDef_294 (A : aux_sym_279) (n : ℕ) (J : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 → aux_sym_1256.AuxNs1114 (p := p) (A.res p) n (aux_sym_36 J) Λ

variable {A : aux_sym_279} (d : AuxNs273 A) {n : ℕ} {J : ℝ} {Λ : Finset ℝ} (𝒥 : finsetDef_294 A n J Λ)

open Classical in
def AuxNs1031 (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : aux_sym_1797 → ℤ) (y : A.M.F) (aux_sym_8494 : Finset ℕ) : Prop :=
  A.AuxNs1526 y ∧ y.aux_sym_181 = 0 ∧ y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * aux_sym_1256.lo (aux_sym_36 J) l * aux_sym_1256.aux_sym_197 (aux_sym_36 J) * z + Real.log J ^ C ∧
    (aux_sym_8494.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 * aux_sym_5528 J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ aux_sym_8494 → ∀ (E : aux_sym_1797 → ZMod ((p : ℕ) ^ n)) (I : Finset aux_sym_247), AuxNs2909 E →
      aux_sym_384.aux_sym_7508 (Setoid.ker E) I → aux_sym_384.aux_sym_7508 (Setoid.ker L) I → aux_sym_1256.finsetDef_295 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
      dist (A.auxDef_6224 p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * (Real.log J)⁻¹ ^ 5

abbrev aux_sym_10288 (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, aux_sym_1256.lo (aux_sym_36 J) l ^ 2 * aux_sym_1256.aux_sym_197 (aux_sym_36 J)
abbrev aux_sym_4666 (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, aux_sym_1256.lo (aux_sym_36 J) l * aux_sym_1256.aux_sym_197 (aux_sym_36 J)

structure AuxNs4072 (b C : ℕ) (J : ℝ) (Λ : Finset ℝ) (ζ : ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n) : Prop where
  aux_sym_9646 : 3 ≤ Real.log J
  mem : ∀ l ∈ Λ, 0 < l ∧ aux_sym_1256.aux_sym_231 (aux_sym_36 J) l ≤ Real.log J ^ b
  card : (Λ.card : ℝ) ≤ 2 * Real.log J ^ 2
  aux_sym_5969 : ∃ 𝒥 : finsetDef_294 A n J Λ, (∀ P h h', (𝒥 P h h').zmodDistNnrealDef_4 ∧ @ζ P = @aux_sym_2084 _ _ _ _ _ _ _ (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : aux_sym_1797 → ℤ), C * Real.log J ≤ z → z ≤ 2 * J → aux_sym_1256.AuxNs131 J z L →
      ∃ y aux_sym_8494, AuxNs1031 d 𝒥 C l j z L y aux_sym_8494

structure ZmodDistLogStruct (c : ℝ) (b C : ℕ) (J κ : ℝ) (ζ : ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n) (j : Fin n) (z : ℝ)
    (L : aux_sym_1797 → ℤ) (y : A.M.F) (aux_sym_8494 : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.aux_sym_181| ≤ 4 * Real.log J ^ 2
  aux_sym_4207 : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √(Real.log J)) * (j + 1) * κ * z +
      2 * Real.log J ^ 2 * (Real.log J ^ b * Real.log J ^ C + 2 * c * (Real.log J ^ (b + 5)) ^ 2)
  card_fld_2 : (aux_sym_8494.card : ℝ) ≤ 2 * (Real.log J)⁻¹ ^ 3 * aux_sym_5528 J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ aux_sym_8494 →
    ∀ E : Unit → aux_sym_1797 → ZMod ((P : ℕ) ^ n), (AuxNs2909 fun ω α => E α ω) →
    (aux_sym_297 fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 → dist (A.auxDef_6224 P y) (ζ P E (Pi.single ((), j) 1)) ≤
      2 * Real.log J ^ 2 * (2 + Real.log J ^ b * (2 * (Real.log J)⁻¹ ^ 5) + √(8 * Real.log J ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : aux_sym_1797 → ℤ} {y : A.M.F} {aux_sym_8494 : Finset ℕ}

theorem AuxNs1031.aux_sym_7862 (h : AuxNs1031 d 𝒥 C l j z L y aux_sym_8494) : y.AuxNs381 (Real.log J + 2) :=
  ⟨fun _ ha => top_le_iff.1 (h.2.2.2.1.ge.trans (y.anti ha)),
    fun _ ha => le_bot_iff.1 ((y.anti ha.le).trans h.2.2.1.le)⟩

open Classical in
theorem AuxNs1031.aux_sym_27 (h : AuxNs1031 d 𝒥 C l j z L y aux_sym_8494) (hL : Loc L) {P : Nat.Primes} (h₁ h₂) (hP : P.1 ∉ aux_sym_8494)
    {E : Unit → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun ω α => E α ω)
    (hat : (aux_sym_297 fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.auxDef_6224 P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤ 2 * (Real.log J)⁻¹ ^ 5 := by
  have h_step_42058 : AuxNs2909 (E ()) := (aux_sym_1256.aux_iff_lem_1763.1 hE).1 ()
  obtain ⟨I, hI⟩ := h_step_42058.1.aux_sym_352 hL
  have aux_sym_6275 : DependsOn (E ()) (I : Set aux_sym_247) := fun _ _ e => congrArg Prod.fst (hI e)
  have aux_sym_5214 : DependsOn L (I : Set aux_sym_247) := fun _ _ e => congrArg Prod.snd (hI e)
  have dep : DependsOn (fun ω => E () ω ≠ L ω) (I : Set aux_sym_247) := fun _ _ e => by simp only [aux_sym_6275 e, aux_sym_5214 e]
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I h_step_42058 (aux_sym_1256.iff_of_finset_lem_54.1 aux_sym_6275) (aux_sym_1256.iff_of_finset_lem_54.1 aux_sym_5214) ?_
  rw [← aux_sym_1256.eq_of_finset_lem_196 dep]
  exact (AuxNs594.aux_le_lem_3747 fun ω hω => ⟨(), hω⟩).trans hat

open Classical in
theorem nnreal_sum_eq_lem_2 (η : ℝ) (j : Fin n) :
    (fun q : Unit × Λ × Fin n => (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) (q.1, q.2.2) * (aux_sym_1256.lo η q.2.1).toNNReal) =
      ∑ l : Λ, (aux_sym_1256.lo η l).toNNReal • fun q : Unit × Λ × Fin n => if q.2 = (l, j) then (1 : ℝ≥0) else 0 := by
  funext ⟨u, l, j'⟩
  rw [Finset.sum_apply, Finset.sum_eq_single l (fun l' _ ne => by simp [ne.symm]) (by simp)]
  by_cases e : j' = j <;> simp [e]

theorem aux_le_lem_46 {t : ℝ} (ht : 3 ≤ t) (b : ℕ) {N : ℕ} (hN : (N : ℝ) ≤ 2 * t ^ 2) :
    N * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ ⌊t ^ (b + 5)⌋₊ := by
  have u : 1 ≤ t ^ b := one_le_pow₀ (by linarith)
  have ceil := (Nat.ceil_lt_add_one (show 0 ≤ t ^ b * (t + 2) by positivity)).le
  have aux_sym_8728 : 2 * (t + 4) ≤ t ^ 3 := by nlinarith [mul_le_mul ht ht (by norm_num) (by linarith)]
  refine Nat.le_floor ?_
  push_cast
  calc (N : ℝ) * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ 2 * t ^ 2 * (t ^ b * (t + 4)) := by
        gcongr
        linarith
    _ = t ^ b * t ^ 2 * (2 * (t + 4)) := by ring
    _ ≤ t ^ b * t ^ 2 * t ^ 3 := by gcongr
    _ = t ^ (b + 5) := by ring

theorem AuxNs4072.aux_exists_lem_80 {c : ℝ} (hA : d.aux_decl_646 c) {b : ℕ} {ζ} (h : AuxNs4072 d b C J Λ ζ) (j : Fin n)
    (hz : C * Real.log J ≤ z) (hz' : z ≤ 2 * J) (size : aux_sym_1256.AuxNs131 J z L) : ∃ y aux_sym_8494 err,
      (A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y ⌊Real.log J ^ (b + 5)⌋₊) ∧ ZmodDistLogStruct d c b C J (aux_sym_10288 J Λ) ζ j z L y aux_sym_8494 err := by
  classical
  obtain ⟨ht, mem, card, 𝒥, hζ, h⟩ := h
  obtain ⟨hη, aux_sym_600⟩ := aux_lem_23256 ht
  have hΛ : ∀ l ∈ Λ, 0 ≤ aux_sym_1256.lo (aux_sym_36 J) l ∧ aux_sym_1256.lo (aux_sym_36 J) l ≤ Real.log J ^ b := fun l hl =>
    ⟨mul_nonneg (mem l hl).1.le (by linarith),
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (mem l hl).1.le) (mem l hl).2⟩
  have hL := size.aux_decl_367
  choose y₀ h_step_47588 lift using fun l => h l j z L hz hz' size
  choose y₁ fin aux_sym_5829 ht₁ aux_sym_3679 using fun l : Λ =>
    dist_le_of_nnreal_lem_53 d (lift l).1 (lift l).aux_sym_7862 (aux_sym_1256.lo (aux_sym_36 J) l).toNNReal
  have coe : ∀ l : Λ, ((aux_sym_1256.lo (aux_sym_36 J) l).toNNReal : ℝ) = aux_sym_1256.lo (aux_sym_36 J) l := fun l => Real.coe_toNNReal _ (hΛ l l.2).1
  simp only [coe] at aux_sym_5829 ht₁
  set t := Real.log J
  have t₀ : 0 < t := by linarith
  have h_step_49928 : ((Finset.univ : Finset Λ).card : ℝ) ≤ 2 * t ^ 2 := by simpa using card
  have aux_sym_10853 : ∀ {f : Λ → ℝ} {m : ℝ}, 0 ≤ m → (∀ l, f l ≤ m) → ∑ l, f l ≤ 2 * t ^ 2 * m := fun hm hf =>
    (Finset.sum_le_card_nsmul _ _ _ fun l _ => hf l).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right h_step_49928 hm))
  have range := aux_le_lem_46 ht b h_step_49928
  have floor : (⌊t ^ (b + 5)⌋₊ : ℝ) ≤ t ^ (b + 5) := Nat.floor_le (by positivity)
  obtain ⟨y, err, aux_sym_1053, sum⟩ := card_exists_of_finset_lem d y₁ hA (r := ⌈t ^ b * (t + 2)⌉₊ + 1)
    (Nat.le_floor (by exact_mod_cast one_le_pow₀ (by linarith : 1 ≤ t))) fin
    (fun l => (aux_sym_5829 l).aux_sym_224 (by gcongr; exact (hΛ l l.2).2)) Finset.univ range
  refine ⟨y, Finset.univ.biUnion h_step_47588, err, ⟨sum.fin, aux_sym_1053.aux_sym_224 range⟩, ?_, sum.aux_sym_4207, fun T => ?_, ?_,
    fun P h₁ h₂ hP E hE hat => ?_⟩
  ·
    have one : ∀ l, |(y₁ l).aux_sym_181| ≤ 2 := fun l => by
      have := (aux_sym_6440.dist_le_lem_339 (AuxNs2793.aux_sym_1852 A) _ _).trans (aux_sym_3679 l)
      rwa [aux_sym_6440.aux_sym_1080, (lift l).2.1, mul_zero, sub_zero] at this
    rw [sum.mean]
    linarith [Finset.abs_sum_le_sum_abs (fun l => (y₁ l).aux_sym_181) Finset.univ, aux_sym_10853 zero_le_two one]
  ·
    have one : ∀ l : Λ, d.D (y₁ l) - (1 + 3 / √t) * (j + 1) * (aux_sym_1256.lo (aux_sym_36 J) l ^ 2 * aux_sym_1256.aux_sym_197 (aux_sym_36 J)) * z ≤
        t ^ b * t ^ C := fun l => by
      linarith [ht₁ l, mul_le_mul_of_nonneg_left (lift l).2.2.2.2.1 (hΛ l l.2).1,
        mul_le_mul_of_nonneg_right (hΛ l l.2).2 (pow_pos t₀ C).le]
    have all := aux_sym_10853 (by positivity) one
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => aux_sym_1256.lo (aux_sym_36 J) l ^ 2 * aux_sym_1256.aux_sym_197 (aux_sym_36 J)] at all
    have aux_sym_2476 : (Finset.univ : Finset Λ).card * (2 * c * (⌊t ^ (b + 5)⌋₊ : ℝ) ^ 2) ≤
        2 * t ^ 2 * (2 * c * (t ^ (b + 5)) ^ 2) := by
      have := hA.nonneg
      gcongr
    linarith [sum.height T]
  ·
    have union : ((Finset.univ.biUnion h_step_47588).card : ℝ) ≤ ∑ l, ((h_step_47588 l).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine union.trans ((aux_sym_10853 (by positivity) fun l => (lift l).2.2.2.2.2.1).trans_eq ?_)
    change 2 * t ^ 2 * (t⁻¹ ^ 5 * _) = 2 * t⁻¹ ^ 3 * _
    field_simp
  ·
    have zero : (𝒥 P h₁ h₂).comb E 0 = 0 := by simpa using (𝒥 P h₁ h₂).aux_sym_9718 E 0 0 hE
    have main := sum.red P ((𝒥 P h₁ h₂).comb E)
      (fun l => (aux_sym_1256.lo (aux_sym_36 J) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0) zero
      fun u v => (𝒥 P h₁ h₂).aux_sym_10549 E u v hE
    have one : ∀ l : Λ, dist (A.auxDef_6224 P (y₁ l)) ((𝒥 P h₁ h₂).comb E
        ((aux_sym_1256.lo (aux_sym_36 J) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤
        2 + t ^ b * (2 * t⁻¹ ^ 5) := fun l => by
      have round := ((aux_sym_279.aux_lem_20003 P).dist_le_mul _ _).trans ((one_mul _).trans_le (aux_sym_3679 l))
      have red := (lift l).aux_sym_27 hL h₁ h₂ (fun hb => hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hb⟩)) hE hat
      rw [(𝒥 P h₁ h₂).aux_sym_9718 E _ _ hE]
      rw [aux_sym_279.eq_of_nnreal_lem_449] at round
      refine (dist_triangle _ _ _).trans (add_le_add round ?_)
      rw [aux_sym_10020.dist_eq_of_nnreal_lem, coe]
      exact mul_le_mul (hΛ l l.2).2 red dist_nonneg (by positivity)
    have aux_sym_3781 : (Finset.univ : Finset Λ).card * √(8 * (⌊t ^ (b + 5)⌋₊ : ℝ) * err P) ≤
        2 * t ^ 2 * √(8 * t ^ (b + 5) * err P) := by
      have := sum.aux_sym_4207 P
      gcongr
    rw [(hζ P h₁ h₂).2, aux_sym_2084, nnreal_sum_eq_lem_2]
    linarith [aux_sym_10853 (by positivity) one]

end aux_sym_4249.AuxNs1028.AuxNs5013
