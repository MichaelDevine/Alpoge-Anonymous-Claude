module

public import Proofs.Measure.MeasureGaloisNumberFieldEq115
public import Proofs.Measure.MeasureGaloisNumberFieldEq18
public import Proofs.Measure.MeasureGaloisNumberFieldEq54
public import Proofs.Measure.MeasureGaloisNumberFieldEq27
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero43
public import Proofs.Measure.MeasureGaloisNumberFieldExists2
public import Proofs.Measure.MeasureGaloisNumberFieldLe298
public import Proofs.Measure.MeasureGaloisNumberField158

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs56
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs205 aux_sym_9833.Field.AuxNs305 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256.aux_sym_1069
  aux_sym_4249.aux_sym_1256.AuxNs325

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c : ℕ} {B : ℝ}
  (R : AuxNs205 w sc c B)

theorem aux_le_lem_8075 {m Q : ℕ} [NeZero Q] {a : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a) (hq : aux_sym_7570 w sc m Q) (P : Nat.Primes)
    (hP : P ∈ sc.ω.S) :
    (Fintype.card w.D : ℝ) * (((P : ℕ) ^ m : ℕ) : ℝ) / Q ≤ sc.τ / 4 ∧ (P : ℕ) ^ m ≤ Q := by
  obtain ⟨h_step_14040, hIn, -⟩ := MeasureGaloisNs173.aux_lem_53 ha
  obtain ⟨-, -, g, ⟨⟨⟨-, h_step_37521⟩, ⟨-, -, h_step_49283, hlo, -⟩⟩, -, -, aux_sym_10160⟩, -, -⟩ := ha
  have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hT := sc.aux_sym_5686
  have hτ := sc.aux_sym_3445
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_10953 : (1 : ℝ) ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_49283
  have h_step_45884 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have h_step_36733 : g.β * sc.T ≤ sc.lo := (le_self_pow₀ h_step_45884 (by omega)).trans hlo
  have h_step_54627 : 0 < sc.lo := by linarith
  have h_step_33655 : 0 ≤ sc.Y := hP0.trans h_step_43370
  have h_step_1237 : (P : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0 h_step_43370 m
  have h_step_8840 : ((P : ℕ) ^ m : ℕ) ≤ Q := by
    have h1 : (P : ℝ) ^ m ≤ Q := by
      have : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := by
        have h_step_11548 : 1 ≤ sc.lo := by linarith
        nlinarith [pow_nonneg h_step_33655 m]
      linarith [hq.1]
    exact_mod_cast h1
  refine ⟨?_, h_step_8840⟩
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have h_step_6280 : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    rcases le_or_gt w.aux_sym_9065 25 with h | h
    · linarith
    · have h2 : w.aux_sym_9065 ^ 2 ≤ w.aux_sym_9065 ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have aux_sym_2439 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_step_5671 : sc.Y ^ m * sc.lo ≤ Q := hq.1
  push_cast
  rw [div_le_iff₀ aux_sym_2439]
  have h_step_248 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right h_step_37521 (by linarith : (0 : ℝ) ≤ g.β)
    rwa [inv_mul_cancel₀ (by linarith)] at this
  have h_step_2030 : 4 * (Fintype.card w.D : ℝ) ≤ sc.τ * sc.lo := by
    have : sc.T ≤ sc.τ * (g.β * sc.T) := by nlinarith
    nlinarith
  have h_step_48348 : 0 ≤ sc.Y ^ m := pow_nonneg h_step_33655 m
  calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
        mul_le_mul_of_nonneg_left h_step_1237 (by linarith)
    _ ≤ sc.τ / 4 * (sc.Y ^ m * sc.lo) := by nlinarith
    _ ≤ sc.τ / 4 * Q := mul_le_mul_of_nonneg_left h_step_5671 (by linarith)

theorem aux_le_lem_7872 {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (hc : 1 ≤ c) (aux_sym_514 : 2 ≤ c) (ha : AuxNs5212 w sc c B m a)
    (hq : aux_sym_7570 w sc m q) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) :
    |aux_sym_6129 (R.aux_sym_3555 a q X) (aux_sym_9505 w.W X) - sumDef_210 m a| ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨h_step_14040, hIn, hn⟩ := MeasureGaloisNs173.aux_lem_53 ha
  obtain ⟨h_step_30031, hsupp, -⟩ := MeasureGaloisNs193.card_ne_zero_lem_7 aux_sym_514 ha
  have h_step_6280 := MeasureGaloisNs193.card_le_lem_209 ha
  have h_step_24270 := MeasureGaloisNs193.card_le_lem_167 R hc aux_sym_514 ha hq hX
  obtain ⟨-, h_step_26233, aux_sym_6804⟩ := MeasureGaloisNs173.alg_hom_lem_168 R ha hq hX
  set x := R.aux_sym_3555 a q X with h_step_5469
  have h_step_6214 : w.aux_sym_49 x sc.G sc.G sc.e := h_step_26233
  have hN : sc.ω.AuxNs6603 (1 / 10) fun P => ∀ E : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ (AuxStruct286.depth sc m).n),
      w.algHomZmodDef_5 P (AuxStruct286.depth sc m).n sc.τ E (fun _ => w.algHomDef_175 1 X) →
        dist (w.aux_sym_27 P x) (w.aux_sym_345.aux_decl_413 P (AuxStruct286.depth sc m).n (fun i => a i.2) E) ≤ sc.e := aux_sym_6804
  have hA : ∀ i : Unit × (L ≃ₐ[ℚ] L), AuxNs5949 (AuxStruct286.depth sc m).n (a i.2) := fun i => by
    rw [hn]; exact h_step_30031 i.2
  have h_step_47316 : ∀ P ∈ sc.ω.S, ∀ [Fact (P : ℕ).Prime],
      ∑ i : Unit × (L ≃ₐ[ℚ] L), aux_sym_9833.Cone.aux_sym_127 (P : ℕ) (AuxStruct286.depth sc m).n (a i.2) = sumDef_210 m a := by
    intro P hP _
    rw [MeasureGaloisNs193.alg_hom_sum_eq_lem_2 (fun τ => aux_sym_9833.Cone.aux_sym_127 (P : ℕ) (AuxStruct286.depth sc m).n (a τ))]
    unfold sumDef_210
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hn]
    exact eq_of_measurable_prime_lem w.aux_sym_545 P (h_step_30031 τ).1 (hsupp τ) (sc.aux_sym_7862 P hP).1
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have he := sc.aux_sym_1729
  have he1 := sc.aux_sym_2272
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_14050 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ aux_sym_4786] at he1
  have h_step_27575 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ aux_sym_4786 (by norm_num)]; linarith)
  have h_step_38886 : sc.e ≤ 1 := by linarith
  have hτ := sc.aux_sym_3445
  have h_step_13443 := sc.fld_2523
  have h_step_14999 : sc.e / sc.T ≤ 1 / 100 := by rw [div_le_iff₀ aux_sym_4786]; linarith
  have h_step_45546 : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ (by positivity) h_step_14999 4
  have h_step_7959 : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T := hq.2
  have hcard : Real.log (Fintype.card (aux_sym_8728 w.D q)) ≤ sc.T := by
    rw [w.card_eq_lem_11]; push_cast; rw [Real.log_pow]; exact h_step_7959
  have h_step_51691 : ∀ P ∈ sc.ω.S, (∀ E : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ (AuxStruct286.depth sc m).n),
      w.algHomZmodDef_5 P (AuxStruct286.depth sc m).n sc.τ E (fun _ => w.algHomDef_175 1 X) →
        dist (w.aux_sym_27 P x) (w.aux_sym_345.aux_decl_413 P (AuxStruct286.depth sc m).n (fun i => a i.2) E) ≤ sc.e) →
      ∃ E : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ (AuxStruct286.depth sc m).n),
        dist (w.aux_sym_27 P x) (w.aux_sym_345.aux_decl_413 P (AuxStruct286.depth sc m).n (fun i => a i.2) E) ≤ sc.e ∧
        |aux_sym_6129 (aux_sym_9505 (w.A.res P) X) (w.aux_sym_345.aux_decl_413 P (AuxStruct286.depth sc m).n (fun i => a i.2) E) - sumDef_210 m a| ≤
          (aux_sym_2804 x + sc.e) * (4 * sc.e / sc.T) := by
    intro P hP hQ
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    haveI : NeZero ((P : ℕ) ^ (AuxStruct286.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hSp : P ∈ w.aux_sym_5458 := hIn hP
    have h_step_45126 := aux_le_lem_8075 hc ha hq P hP
    have hm' : (P : ℕ) ^ (AuxStruct286.depth sc m).n ≤ q := by rw [hn]; exact h_step_45126.2
    have hε : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (AuxStruct286.depth sc m).n : ℕ) : ℝ) / q ≤ sc.τ / 4 := by
      rw [hn]; exact h_step_45126.1
    obtain ⟨Θ, _, _, E, aux_sym_4709, dec, hinj, h_step_4984, h_step_29080, h_step_33117⟩ := MeasureGaloisNs212.alg_hom_zmod_le_lem w hSp hX hm'
    have h1 := hQ E (aux_sym_9833.Field.AuxNs305.AuxNs4125.of_alg_hom_zmod_lem_7 w h_step_29080 (hε.trans (by linarith)))
    refine ⟨E, h1, ?_⟩
    classical
    have h_step_7890 := MeasureGaloisNs105.sum_eq_of_zmod_prime_lem w P (sc.ω.aux_sym_9979 P hP) hA h_step_4984
    rw [h_step_47316 P hP, ← aux_eq_lem_16071 (w.A.res P) dec hinj (fun o i => E i o) aux_sym_4709] at h_step_7890
    have h_step_16090 : Loc (fun o => dec ((fun i => E i o), aux_sym_4709 o)) := h_step_4984.1.comp dec
    have hε0 : 0 ≤ (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (AuxStruct286.depth sc m).n : ℕ) : ℝ) / q := by positivity
    have h_step_45584 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (AuxStruct286.depth sc m).n : ℕ) : ℝ) / q ≤ (sc.e / sc.T) ^ 4 := by
      linarith
    have hε2 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (AuxStruct286.depth sc m).n : ℕ) : ℝ) / q ≤ 1 / 2 := by
      have : ((1 : ℝ) / 100) ^ 4 ≤ 1 / 2 := by norm_num
      linarith
    have h_step_35405 := dist_le_of_log_card_lem_3 (w.A.res P) hX.1 h_step_16090 h_step_33117 hε2 hcard
    have aux_sym_6822 := aux_le_lem_6175 hT he he1 hε0 h_step_45584
    obtain ⟨cc, hcc⟩ : ∃ cc : (w.A.res P).M.F, cc = w.aux_sym_345.aux_decl_413 P (AuxStruct286.depth sc m).n (fun i => a i.2) E :=
      ⟨_, rfl⟩
    rw [← hcc]
    rw [← hcc] at h_step_7890 h1
    have hnc : aux_sym_2804 cc ≤ aux_sym_2804 x + sc.e := by
      have h_step_35581 := dist_triangle cc (w.aux_sym_27 P x) 0
      have h_step_48525 : dist cc (w.aux_sym_27 P x) ≤ sc.e := (dist_comm _ _).le.trans h1
      have hr : dist (w.aux_sym_27 P x) 0 = aux_sym_2804 x := (w.aux_eq_lem_16468 hSp x).2
      calc aux_sym_2804 cc = dist cc 0 := rfl
        _ ≤ dist cc (w.aux_sym_27 P x) + dist (w.aux_sym_27 P x) 0 := h_step_35581
        _ ≤ sc.e + aux_sym_2804 x := add_le_add h_step_48525 hr.le
        _ = aux_sym_2804 x + sc.e := add_comm _ _
    have habs := aux_sym_4249.aux_sym_10020.aux_le_lem_3977 cc (aux_sym_9505 (w.A.res P) X) (aux_sym_9505 (w.A.res P) fun o => dec ((fun i => E i o), aux_sym_4709 o))
    rw [aux_sym_876 cc, aux_sym_876 cc, h_step_7890] at habs
    have hdist : dist (aux_sym_9505 (w.A.res P) X) (aux_sym_9505 (w.A.res P) fun o => dec ((fun i => E i o), aux_sym_4709 o)) ≤
        4 * sc.e / sc.T := by
      calc _ ≤ _ := h_step_35405
        _ ≤ 2 * (2 * sc.e / sc.T) := by linarith
        _ = 4 * sc.e / sc.T := by ring
    have h_step_10671 : 0 ≤ aux_sym_2804 x + sc.e := by have := aux_sym_6881 x; linarith
    calc _ ≤ aux_sym_2804 cc * dist (aux_sym_9505 (w.A.res P) X) (aux_sym_9505 (w.A.res P) fun o => dec ((fun i => E i o), aux_sym_4709 o)) := habs
      _ ≤ (aux_sym_2804 x + sc.e) * (4 * sc.e / sc.T) := mul_le_mul hnc hdist dist_nonneg h_step_10671
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt aux_sym_4786.le
  have h_step_37202 : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have h_step_53037 : 1 ≤ √sc.T := by linarith
  have h_step_41071 : √sc.T ≤ sc.T / 10 := by nlinarith only [hsq, h_step_37202]
  have hH : H X = (Fintype.card w.D : ℝ) * Real.log q := by
    rw [AuxNs2909.H hX, w.card_eq_lem_11, Nat.cast_pow, Real.log_pow]
  have aux_sym_4641 : aux_sym_2804 (aux_sym_9505 w.W X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [aux_eq_lem_12804 hX.1, hH]
  have h_step_31768 : 0 ≤ (Fintype.card w.D : ℝ) * Real.log q := by rw [← aux_sym_4641]; positivity
  have h_step_37854 : 0 ≤ aux_sym_2804 x := aux_sym_6881 _
  have hA : aux_sym_2804 x ≤ sc.T := by
    by_contra hlt
    push_neg at hlt
    nlinarith only [h_step_24270, mul_le_mul_of_nonneg_right h_step_6280 aux_sym_4786.le, mul_self_lt_mul_self aux_sym_4786.le hlt]
  have aux_sym_7333 : 0 ≤ sumDef_210 m a := by
    unfold sumDef_210 integralNnrealFinsetDef_3
    refine Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun k _ =>
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    have : (0 : ℝ) < μ := hμ
    positivity
  have h_step_40053 : (aux_sym_2804 x + sc.e) * (4 * sc.e / sc.T) ≤ 5 * sc.e := by
    have h1 : (aux_sym_2804 x + sc.e) * (4 * sc.e / sc.T) ≤ (sc.T + 1) * (4 * sc.e / sc.T) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (sc.T + 1) * (4 * sc.e / sc.T) ≤ 5 * sc.e := by
      rw [mul_div_assoc', div_le_iff₀ aux_sym_4786]; nlinarith only [he, hT]
    linarith
  obtain ⟨P, hP, hQ⟩ := AuxNs26.AuxNs6603.exists _ hN (by norm_num)
  have hSp : P ∈ w.aux_sym_5458 := hIn hP
  obtain ⟨E, h1, hE⟩ := h_step_51691 P hP hQ
  have h_step_46358 : aux_sym_2804 (aux_sym_9505 (w.A.res P) X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [aux_eq_lem_12804 hX.1, hH]
  have h_step_20682 : aux_sym_2804 (aux_sym_9505 (w.A.res P) X) ≤ √sc.T :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [h_step_46358]; exact h_step_7959))
  have h_step_23599 : aux_sym_6129 x (aux_sym_9505 w.W X) ≤ aux_sym_6129 (w.aux_sym_27 P x) (w.aux_sym_27 P (aux_sym_9505 w.W X)) := by
    rw [w.aux_sym_4429 hSp, w.aux_sym_4429 hSp]; exact aux_sym_9833.Field.aux_sym_5890.aux_le_lem_2150 _ _ _
  rw [w.aux_eq_lem_15641 hSp hX.1, aux_sym_876 (w.aux_sym_27 P x)] at h_step_23599
  have aux_sym_4717 := aux_sym_4249.aux_sym_10020.dist_le_lem_5 (aux_sym_9505 (w.A.res P) X) (w.aux_sym_27 P x)
    (w.aux_sym_345.aux_decl_413 P (AuxStruct286.depth sc m).n (fun i => a i.2) E)
  have aux_sym_8200 : aux_sym_2804 (aux_sym_9505 (w.A.res P) X) * dist (w.aux_sym_27 P x) (w.aux_sym_345.aux_decl_413 P (AuxStruct286.depth sc m).n (fun i => a i.2) E) ≤
      √sc.T * sc.e := mul_le_mul h_step_20682 h1 dist_nonneg (by positivity)
  have h_step_55546 := abs_le.mp hE
  have h_step_53896 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right h_step_41071 he.le
  have h_step_23329 : 40 * sc.T ≤ sc.T ^ 2 := by nlinarith only [hT]
  have hfin : 40 * sc.e * sc.T ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left h_step_23329 he.le
    linarith
  have h_step_30172 : sc.e ≤ sc.e * sc.T := by nlinarith only [he, hT]
  have h_step_17066 : aux_sym_6129 x (aux_sym_9505 w.W X) ≤ sumDef_210 m a + sc.e * sc.T ^ 2 := by
    linarith only [h_step_23599, aux_sym_4717, aux_sym_8200, h_step_55546.2, h_step_40053, h_step_53896, h_step_30172, hfin, he]
  have hcone : ∀ P ∈ sc.ω.S, (∀ E : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ (AuxStruct286.depth sc m).n),
      w.algHomZmodDef_5 P (AuxStruct286.depth sc m).n sc.τ E (fun _ => w.algHomDef_175 1 X) →
        dist (w.aux_sym_27 P x) (w.aux_sym_345.aux_decl_413 P (AuxStruct286.depth sc m).n (fun i => a i.2) E) ≤ sc.e) →
      dist (w.aux_sym_27 P x) (w.aux_sym_27 P (aux_sym_9505 w.W X)) ≤ sc.e +
        √((aux_sym_2804 x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * sumDef_210 m a +
          2 * ((aux_sym_2804 x + sc.e) * (4 * sc.e / sc.T))) ∧
      0 ≤ (aux_sym_2804 x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * sumDef_210 m a +
          2 * ((aux_sym_2804 x + sc.e) * (4 * sc.e / sc.T)) := by
    intro P hP hQ
    have hSp : P ∈ w.aux_sym_5458 := hIn hP
    obtain ⟨E, h1, hE⟩ := h_step_51691 P hP hQ
    rw [w.aux_eq_lem_15641 hSp hX.1]
    set cc := w.aux_sym_345.aux_decl_413 P (AuxStruct286.depth sc m).n (fun i => a i.2) E with hcc
    have h_step_11569 : aux_sym_2804 (aux_sym_9505 (w.A.res P) X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [aux_eq_lem_12804 hX.1, hH]
    have hnc : aux_sym_2804 cc ≤ aux_sym_2804 x + sc.e := by
      have h_step_35581 := dist_triangle cc (w.aux_sym_27 P x) 0
      have hr : aux_sym_2804 (w.aux_sym_27 P x) = aux_sym_2804 x := (w.aux_eq_lem_16468 hSp x).2
      have h2 : dist cc (w.aux_sym_27 P x) + dist (w.aux_sym_27 P x) 0 ≤ sc.e + aux_sym_2804 x :=
        add_le_add ((dist_comm _ _).trans_le h1) hr.le
      have h3 : aux_sym_2804 cc ≤ sc.e + aux_sym_2804 x := h_step_35581.trans h2
      linarith
    have hc0 := aux_sym_6881 cc
    have h_step_55546 := abs_le.mp hE
    have hcomm : aux_sym_6129 cc (aux_sym_9505 (w.A.res P) X) = aux_sym_6129 (aux_sym_9505 (w.A.res P) X) cc := aux_sym_876 _ _
    have h_step_49406 : dist cc (aux_sym_9505 (w.A.res P) X) ^ 2 = aux_sym_2804 cc ^ 2 + aux_sym_2804 (aux_sym_9505 (w.A.res P) X) ^ 2 -
        2 * aux_sym_6129 cc (aux_sym_9505 (w.A.res P) X) := dist_lem _ _
    have h_step_28296 : dist cc (aux_sym_9505 (w.A.res P) X) ^ 2 ≤ (aux_sym_2804 x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q -
        2 * sumDef_210 m a + 2 * ((aux_sym_2804 x + sc.e) * (4 * sc.e / sc.T)) := by
      rw [h_step_49406, h_step_11569, hcomm]
      have := pow_le_pow_left₀ hc0 hnc 2
      linarith [h_step_55546.1]
    refine ⟨?_, le_trans (sq_nonneg _) h_step_28296⟩
    calc dist (w.aux_sym_27 P x) (aux_sym_9505 (w.A.res P) X)
        ≤ dist (w.aux_sym_27 P x) cc + dist cc (aux_sym_9505 (w.A.res P) X) := dist_triangle _ _ _
      _ ≤ _ := add_le_add h1 (Real.le_sqrt_of_sq_le h_step_28296)
  have hM := AuxNs26.AuxNs6603.mono _ hN le_rfl fun P hP hQ => (hcone P hP hQ).1
  have h_step_12408 := (hcone P hP hQ).2
  have h_step_43708 : H X ≤ √sc.T ^ 2 := by rw [hsq, hH]; exact h_step_7959
  have hFa := aux_lem_15272 w hX.1 h_step_53037 he h_step_38886 h_step_43708
  rw [hsq] at hFa
  have h_step_28969 : 0 ≤ 10 * sc.T / sc.e := by positivity
  have h_step_50304 : 10 * sc.T / sc.e ≤ 10 * sc.T ^ 2 / sc.e := by
    apply div_le_div_of_nonneg_right _ he.le; nlinarith only [hT]
  have h_step_53920 : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.card_le_lem_138 h_step_14040
  have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ w.aux_sym_9065 := le_trans aux_sym_6653 w.card_le_lem_138
  have h_step_29987 := aux_sym_9833.Field.AuxNs305.AuxNs1462.aux_lt_lem_1045 (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) (N := √sc.T) hT h_step_41943 he he1 sc.fld_1990 h_step_28969 h_step_50304
    (Real.sqrt_nonneg _) (by linarith only [h_step_41071, hT]) hc0 h_step_14040 aux_sym_6653 h_step_53920 rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [h_step_28969, h_step_38886]
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [h_step_38886, h_step_41943, hT]
  have h_step_49122 : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith only [h_step_28969, h_step_41943, hT]
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have key := w.le_of_dist_lem_6 h_step_6214 hFa he hS1 hS2 hK0 sc.ω hIn hM h_step_29987
  have h_step_21241 : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have aux_sym_5782 : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ aux_sym_5782]]
    exact Real.sqrt_sq he.le
  rw [h_step_21241, aux_sym_4641] at key
  set ρ := (aux_sym_2804 x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * sumDef_210 m a +
    2 * ((aux_sym_2804 x + sc.e) * (4 * sc.e / sc.T)) with hρ
  have aux_sym_4074 := Real.sq_sqrt h_step_12408
  have hs0 := Real.sqrt_nonneg ρ
  have h_step_27670 : (aux_sym_2804 x + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h_step_256 : ρ ≤ (2 * sc.T) ^ 2 := by
    rw [hρ]; nlinarith only [h_step_27670, h_step_7959, aux_sym_7333, h_step_40053, h_step_38886, hT]
  have h_step_49251 : √ρ ≤ 2 * sc.T := by
    rw [show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h_step_256
  have aux_sym_4200 : (sc.e + √ρ + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 =
      √ρ ^ 2 + 28 * (√ρ * sc.e) + 196 * (sc.e * sc.e) := by ring
  have h_step_4906 : √ρ ^ 2 = aux_sym_2804 x ^ 2 + 2 * (aux_sym_2804 x * sc.e) + sc.e * sc.e + (Fintype.card w.D : ℝ) * Real.log q -
      2 * sumDef_210 m a + 2 * ((aux_sym_2804 x + sc.e) * (4 * sc.e / sc.T)) := by rw [aux_sym_4074, hρ]; ring
  have hb1 : aux_sym_2804 x * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have hb2 : √ρ * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right h_step_49251 he.le
  have h_step_34045 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_step_27575 he.le
  have h_step_45524 : sumDef_210 m a - sc.e * sc.T ^ 2 ≤ aux_sym_6129 x (aux_sym_9505 w.W X) := by
    linarith only [key, aux_sym_4200, h_step_4906, hb1, hb2, h_step_34045, h_step_40053, hfin, h_step_30172, he]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem aux_le_lem_1314 {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a) (hq : aux_sym_7570 w sc m q)
    {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) {Ω v : ℕ} (h_step_27023 : q = Ω * v) (h_step_54887 : aux_sym_7570 w sc m Ω) :
    aux_sym_6129 (R.aux_sym_3555 a q X) (aux_sym_9505 w.W fun o => auxDef_12181 Ω (X o)) ≤ sc.e * sc.T ^ 2 := by
  subst h_step_27023
  haveI : NeZero Ω := ⟨left_ne_zero_of_mul (NeZero.ne (Ω * v))⟩
  haveI : NeZero v := ⟨right_ne_zero_of_mul (NeZero.ne (Ω * v))⟩
  obtain ⟨h_step_14040, hIn, hn⟩ := MeasureGaloisNs173.aux_lem_53 ha
  have h_step_30031 : ∀ τ, AuxNs5949 m (a τ) := by
    obtain ⟨-, -, g, -, -, h_step_23016⟩ := ha
    exact fun τ => (h_step_23016 τ).1
  have hx := MeasureGaloisNs173.alg_hom_lem_168 R ha hq hX
  obtain ⟨-, -, hM⟩ := hx
  have hT := sc.aux_sym_5686
  have he := sc.aux_sym_1729
  have aux_sym_4786 : 0 < sc.T := by linarith
  obtain ⟨P, hP, hQ⟩ := AuxNs26.AuxNs6603.exists _ hM (by norm_num)
  have hSp : P ∈ w.aux_sym_5458 := hIn hP
  have h_step_7542 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
  haveI : NeZero ((P : ℕ) ^ (AuxStruct286.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h_step_45126 := aux_le_lem_8075 hc ha h_step_54887 P hP
  obtain ⟨E, hE, h_step_41553⟩ := MeasureGaloisNs140.alg_hom_zmod_exists_lem_2 w hSp (n := (AuxStruct286.depth sc m).n) hX
    (by rw [hn]; exact h_step_45126.2)
  have h_step_24262 : w.algHomZmodDef_5 P (AuxStruct286.depth sc m).n (AuxStruct286.depth sc m).τ E (fun _ => w.algHomDef_175 1 X) :=
    aux_sym_9833.Field.AuxNs305.AuxNs4125.of_alg_hom_zmod_lem_7 w hE (by
      show _ ≤ sc.τ
      rw [hn]
      linarith [h_step_45126.1, sc.aux_sym_3445])
  have h1 : dist (w.aux_sym_27 P (R.aux_sym_3555 a (Ω * v) X)) (w.aux_sym_345.aux_decl_413 P (AuxStruct286.depth sc m).n
      (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E) ≤ sc.e := hQ E h_step_24262
  have hA : ∀ i : Unit × (L ≃ₐ[ℚ] L), AuxNs5949 (AuxStruct286.depth sc m).n (a i.2) := fun i => by
    rw [hn]; exact h_step_30031 i.2
  letI : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  have aux_sym_6647 := MeasureGaloisNs85.eq_zero_of_zmod_nnreal_lem_5 w P h_step_7542 hA hE.1 h_step_41553
  have h_step_54194 : aux_sym_9505 w.W (fun o => auxDef_12181 Ω (X o)) =
      aux_sym_9505 w.W (fun ω => (auxDef_6172 w.D Ω v (X ω)).2) :=
    aux_eq_lem_12077 (fun ω ω' h => funext fun j => by
        rw [← aux_eq_lem_745, ← aux_eq_lem_745, h])
      (fun ω ω' h => funext fun j => Fin.ext (by
        rw [aux_eq_lem_745, aux_eq_lem_745]; exact congrFun h j))
  rw [h_step_54194]
  obtain ⟨-, hV, hUV⟩ := aux_lem_22706 hX
  have h_step_46249 : Loc fun ω => (auxDef_6172 w.D Ω v (X ω)).2 := hUV.2.1
  have aux_sym_4641 : aux_sym_2804 (aux_sym_9505 (w.A.res P) fun ω => (auxDef_6172 w.D Ω v (X ω)).2) ^ 2 =
      (Fintype.card w.D : ℝ) * Real.log v := by
    rw [aux_eq_lem_12804 h_step_46249, AuxNs2909.H hV, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have h_step_9234 : (Fintype.card w.D : ℝ) * Real.log v ≤ sc.T := by
    have hv1 : (1 : ℝ) ≤ Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Ω)
    have aux_sym_10642 : (0 : ℝ) < v := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne v)
    have h_step_508 : (v : ℝ) ≤ ((Ω * v : ℕ) : ℝ) := by push_cast; nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log aux_sym_10642 h_step_508) (Nat.cast_nonneg _)) hq.2
  have h_step_25088 : aux_sym_2804 (aux_sym_9505 (w.A.res P) fun ω => (auxDef_6172 w.D Ω v (X ω)).2) ≤ √sc.T :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [aux_sym_4641]; exact h_step_9234))
  have h_step_53037 : √sc.T ≤ sc.T := by
    have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt aux_sym_4786.le
    have : 1 ≤ √sc.T := by rw [Real.one_le_sqrt]; linarith
    nlinarith
  have aux_sym_4717 := aux_sym_4249.aux_sym_10020.dist_le_lem_5 (aux_sym_9505 (w.A.res P) fun ω => (auxDef_6172 w.D Ω v (X ω)).2)
    (w.aux_sym_27 P (R.aux_sym_3555 a (Ω * v) X)) (w.aux_sym_345.aux_decl_413 P (AuxStruct286.depth sc m).n (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E)
  have h_step_23599 : aux_sym_6129 (R.aux_sym_3555 a (Ω * v) X) (aux_sym_9505 w.W fun ω => (auxDef_6172 w.D Ω v (X ω)).2) ≤
      aux_sym_6129 (w.aux_sym_27 P (R.aux_sym_3555 a (Ω * v) X)) (w.aux_sym_27 P (aux_sym_9505 w.W fun ω => (auxDef_6172 w.D Ω v (X ω)).2)) := by
    rw [w.aux_sym_4429 hSp, w.aux_sym_4429 hSp]
    exact aux_sym_9833.Field.aux_sym_5890.aux_le_lem_2150 _ _ _
  rw [w.aux_eq_lem_15641 hSp h_step_46249, aux_sym_876 (w.aux_sym_27 P (R.aux_sym_3555 a (Ω * v) X))] at h_step_23599
  have aux_sym_6653 := dist_nonneg (x := w.aux_sym_27 P (R.aux_sym_3555 a (Ω * v) X))
    (y := w.aux_sym_345.aux_decl_413 P (AuxStruct286.depth sc m).n (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E)
  have aux_sym_8200 : aux_sym_2804 (aux_sym_9505 (w.A.res P) fun ω => (auxDef_6172 w.D Ω v (X ω)).2) *
      dist (w.aux_sym_27 P (R.aux_sym_3555 a (Ω * v) X)) (w.aux_sym_345.aux_decl_413 P (AuxStruct286.depth sc m).n (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E) ≤
        √sc.T * sc.e := mul_le_mul h_step_25088 h1 aux_sym_6653 (by positivity)
  have h_step_23329 : sc.T ≤ sc.T ^ 2 := by nlinarith
  have hfin : √sc.T * sc.e ≤ sc.e * sc.T ^ 2 := by nlinarith
  linarith

end aux_sym_10207.AuxNs205.MeasureGaloisNs56
