module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureGaloisNumberFieldDefs11
public import Proofs.Measure.MeasurableMeasureIntegralIff3
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureGaloisNumberFieldEq115
public import Proofs.Measure.MeasureGaloisNumberField21
public import Proofs.Measure.MeasureIntegrableIntegralEq42
public import Proofs.Measure.MeasureGaloisNumberFieldEq8
public import Proofs.Measure.MeasureGaloisNumberField158

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c : ℕ} {B : ℝ}
  (R : AuxNs205 w sc c B)

theorem exp_le_lem_291 {u : ℝ} (hu : 3 ≤ u) :
    u ^ 4 * (2 * (⌈u⌉₊ : ℝ) * u / u ^ 4) ^ ⌈u⌉₊ ≤ (Real.exp (-u) * u ^ 6) ^ 2 := by
  set k := ⌈u⌉₊ with hk
  have hu0 : 0 < u := by linarith
  have hku : u ≤ k := Nat.le_ceil u
  have aux_sym_6640 : (k : ℝ) < u + 1 := Nat.ceil_lt_add_one hu0.le
  have aux_sym_5187 : Real.exp 2 ≤ 7.39 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have h_step_3433 := Real.exp_pos 2
  set v := 2 * (k : ℝ) * u / u ^ 4 * Real.exp 2 with aux_sym_6589
  have aux_sym_10642 : 0 ≤ v := by positivity
  have hvu : v * u ^ 2 = 2 * k * Real.exp 2 / u := by
    rw [aux_sym_6589]
    field_simp
  have h_step_38650 : v * u ^ 2 ≤ 20 := by
    rw [hvu, div_le_iff₀ hu0]
    nlinarith
  have hsplit : 2 * (k : ℝ) * u / u ^ 4 = v * Real.exp (-2) := by
    rw [aux_sym_6589, mul_assoc (2 * (k : ℝ) * u / u ^ 4), ← Real.exp_add]
    norm_num
  have h_step_10227 : v ^ k ≤ u ^ 8 := by
    by_cases h_step_41701 : 20 ≤ u ^ 2
    · have hv1 : v ≤ 1 := by nlinarith
      exact (pow_le_one₀ aux_sym_10642 hv1).trans (one_le_pow₀ (by linarith))
    · push_neg at h_step_41701
      have h_step_8421 : u ≤ 5 := by nlinarith
      have h_step_45680 : k ≤ 5 := Nat.ceil_le.2 (by exact_mod_cast h_step_8421)
      have h_step_256 : 0 ≤ u ^ 2 - 9 := by nlinarith
      have h_step_23203 : v ≤ u := by nlinarith [mul_nonneg aux_sym_10642 h_step_256]
      exact (pow_le_pow_left₀ aux_sym_10642 h_step_23203 k).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have h_step_39658 : Real.exp (-2) ^ k ≤ Real.exp (-2 * u) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hrhs : (Real.exp (-u) * u ^ 6) ^ 2 = Real.exp (-2 * u) * u ^ 12 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    ring_nf
  rw [hsplit, mul_pow, hrhs]
  have h_step_22149 : 0 ≤ v ^ k := pow_nonneg aux_sym_10642 k
  have he0 : 0 ≤ Real.exp (-2) ^ k := pow_nonneg (Real.exp_pos _).le k
  have h_step_14865 : 0 ≤ u ^ 4 := by positivity
  calc u ^ 4 * (v ^ k * Real.exp (-2) ^ k) ≤ u ^ 4 * (u ^ 8 * Real.exp (-2 * u)) := by gcongr
    _ = Real.exp (-2 * u) * u ^ 12 := by ring

theorem exp_of_log_card_lem {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a) (hq : aux_sym_7570 w sc m q)
    {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) (hm : (Fintype.card w.D : ℝ) * m * Real.log sc.Y ≤ sc.T ^ (1 / 4 : ℝ))
    (aux_sym_514 : 2 ≤ c) :
    aux_sym_7723 w.toExt (√sc.T) ((sc.e + Real.exp (-(sc.T ^ (1 / 4 : ℝ)))) * sc.T ^ 2) (R.aux_sym_3555 a q X) := by
  classical
  have hT := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have he0 := sc.aux_sym_1729
  set u : ℝ := sc.T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_14865 : u ^ 4 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have hu3 : 3 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h2 : u ^ 2 < 9 := by nlinarith
    have h4 : u ^ 4 < 81 := by nlinarith [sq_nonneg u]
    linarith
  obtain ⟨-, hIn, hn⟩ := MeasureGaloisNs173.aux_lem_53 ha
  obtain ⟨-, -, h_step_50292⟩ := MeasureGaloisNs173.alg_hom_lem_168 R ha hq hX
  obtain ⟨P, hP, hQ⟩ := AuxNs26.AuxNs6603.exists _ h_step_50292 (by norm_num)
  rw [hn] at hQ
  have hSp : P ∈ w.aux_sym_5458 := hIn hP
  have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
  obtain ⟨E, hE⟩ := MeasureGaloisNs173.zmod_lem_126 hc ha hq hX P hP
  have h_step_50981 : AuxNs2909 (fun o i => E i o) := by convert hE.1
  have hd : dist (w.aux_sym_27 P (R.aux_sym_3555 a q X)) (w.aux_sym_345.aux_decl_413 P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E) ≤ sc.e :=
    hQ E (aux_sym_9833.Field.AuxNs305.AuxNs4125.of_alg_hom_zmod_lem_7 w hE (show sc.τ / 4 ≤ sc.τ by linarith [sc.aux_sym_3445]))
  obtain ⟨-, -, g, -, -, h_step_23016⟩ := id ha
  have hst : ∀ i : Unit × (L ≃ₐ[ℚ] L), AuxNs5949 m (a i.2) := fun i => (h_step_23016 i.2).1
  have hnm := w.aux_sym_345.log_card_le_of_nnreal_lem_3 P h7 hst (ϱ := 1) (fun i μ _ => (h_step_23016 i.2).2.2 0 μ) h_step_50981
  have hcard : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) ≤ Fintype.card w.D := by
    have h := MeasureGaloisNs181.card_le_lem_250 (w := w)
    rw [Finset.card_univ] at h
    rw [Fintype.card_prod, Fintype.card_unit, one_mul]
    exact_mod_cast h
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.one_lt.le
  have h_step_32110 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
  have h_step_660 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (sc.aux_sym_7862 P hP).2
  have hsq : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) * m * Real.log ((P : ℕ) : ℝ) ≤ u :=
    le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg m)) h_step_660 h_step_32110 (by positivity)) hm
  have hσ : aux_sym_2804 (w.aux_sym_345.aux_decl_413 P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E) ≤ √u := by
    refine hnm.trans ?_
    rw [NNReal.coe_one, one_mul]
    exact Real.sqrt_le_sqrt hsq
  have hsub : AuxNs3858 (w.aux_sym_345.aux_decl_413 P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E) := by
    rw [w.aux_sym_345.eq_of_zmod_nnreal_lem_69 P h7]
    exact aux_sym_9833.Field.AuxNs305.aux_lem_26629 _ fun k => Cone.aux_lem_18253 (w.aux_sym_345.sys P h7) hst h_step_50981 k
  set x := w.aux_sym_345.aux_decl_413 P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E with hx
  set a0 : ℝ≥0 := ⟨√sc.T, Real.sqrt_nonneg _⟩ with h_step_10596
  have aux_sym_9696 : (a0 : ℝ) = √sc.T := rfl
  have ha0 : 0 < a0 := by
    rw [← NNReal.coe_pos, aux_sym_9696]
    exact Real.sqrt_pos.2 aux_sym_4786
  have aux_sym_6640 : 1 ≤ ⌈u⌉₊ := Nat.lt_ceil.2 (by norm_num; linarith)
  have h1 := hsub.dist_of_nnreal_lem_2 hσ ha0 aux_sym_6640
  rw [aux_sym_9696, Real.sq_sqrt aux_sym_4786.le, Real.sq_sqrt hu0, ← h_step_14865] at h1
  have h2 := h1.trans (exp_le_lem_291 hu3)
  have hc0 : 0 ≤ Real.exp (-u) * u ^ 6 := by positivity
  have htail : dist x (x.aux_decl_133 a0) ≤ Real.exp (-u) * u ^ 6 := by
    nlinarith [dist_nonneg (x := x) (y := x.aux_decl_133 a0)]
  set y := R.aux_sym_3555 a q X with hy
  have h_step_25479 : dist y (y.aux_decl_133 a0) = dist (w.aux_sym_27 P y) ((w.aux_sym_27 P y).aux_decl_133 a0) := by
    have h1 := aux_sym_6440.integral_dist_eq_of_nnreal_lem a0 y
    have h2 := aux_sym_6440.integral_dist_eq_of_nnreal_lem a0 (w.aux_sym_27 P y)
    rw [w.aux_eq_lem_9019 hSp] at h2
    have hsq : dist y (y.aux_decl_133 a0) ^ 2 = dist (w.aux_sym_27 P y) ((w.aux_sym_27 P y).aux_decl_133 a0) ^ 2 := by rw [h1, h2]
    have d1 := dist_nonneg (x := y) (y := y.aux_decl_133 a0)
    have d2 := dist_nonneg (x := w.aux_sym_27 P y) (y := (w.aux_sym_27 P y).aux_decl_133 a0)
    apply le_antisymm <;> nlinarith
  have hl : dist (x.aux_decl_133 a0) ((w.aux_sym_27 P y).aux_decl_133 a0) ≤ sc.e := by
    have := (aux_sym_6440.of_nnreal_lem_366 a0).dist_le_mul x (w.aux_sym_27 P y)
    rw [NNReal.coe_one, one_mul] at this
    exact this.trans ((dist_comm x (w.aux_sym_27 P y)).trans_le hd)
  have h_step_23054 : dist y (y.aux_decl_133 a0) ≤ 2 * sc.e + Real.exp (-u) * u ^ 6 := by
    rw [h_step_25479]
    calc dist (w.aux_sym_27 P y) ((w.aux_sym_27 P y).aux_decl_133 a0)
        ≤ dist (w.aux_sym_27 P y) x + dist x (x.aux_decl_133 a0) + dist (x.aux_decl_133 a0) ((w.aux_sym_27 P y).aux_decl_133 a0) :=
          dist_triangle4 _ _ _ _
      _ ≤ sc.e + Real.exp (-u) * u ^ 6 + sc.e := by gcongr
      _ = 2 * sc.e + Real.exp (-u) * u ^ 6 := by ring
  refine ⟨y.aux_decl_133 a0, of_nnreal_lem_88 a0 y, h_step_23054.trans ?_⟩
  rw [← h_step_14865]
  have hx0 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have h_step_51393 : 1 ≤ u ^ 6 := one_le_pow₀ (by linarith)
  have hu2 : 9 ≤ u ^ 2 := by nlinarith
  have h_step_52225 : 9 * u ^ 6 ≤ u ^ 8 := by
    have h := mul_le_mul_of_nonneg_left hu2 (pow_nonneg hu0 6)
    linarith
  have h_step_21241 : sc.e * (9 * u ^ 6) ≤ sc.e * u ^ 8 := mul_le_mul_of_nonneg_left h_step_52225 he0.le
  have h_step_256 : sc.e * 1 ≤ sc.e * u ^ 6 := mul_le_mul_of_nonneg_left h_step_51393 he0.le
  have h_step_42554 : Real.exp (-u) * u ^ 6 ≤ Real.exp (-u) * u ^ 8 := mul_le_mul_of_nonneg_left (by linarith) hx0
  have h_step_26957 : (u ^ 4) ^ 2 = u ^ 8 := by ring
  rw [h_step_26957]
  linarith

theorem of_exp_lem_16 {Δ : Type} [Fintype Δ] {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) (hH : H Z ≤ sc.T ^ (1 / 4 : ℝ))
    (he : Real.exp (-(sc.T ^ (1 / 4 : ℝ))) ≤ sc.e) :
    aux_sym_7723 w.toExt (√sc.T) (sc.e * sc.T ^ 2) (aux_sym_9505 w.W Z) := by
  have hT := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  set u : ℝ := sc.T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_14865 : u ^ 4 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have hu3 : 3 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h2 : u ^ 2 < 9 := by nlinarith
    have h4 : u ^ 4 < 81 := by nlinarith [sq_nonneg u]
    linarith
  have h_step_38948 := aux_eq_lem_12804 (W := w.W) aux_sym_5944
  have hσ : aux_sym_2804 (aux_sym_9505 w.W Z) ≤ √u := by
    have h2 : aux_sym_2804 (aux_sym_9505 w.W Z) ^ 2 ≤ u := by rw [h_step_38948]; exact hH
    exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h2)
  set a : ℝ≥0 := ⟨√sc.T, Real.sqrt_nonneg _⟩ with ha
  have aux_sym_9696 : (a : ℝ) = √sc.T := rfl
  have ha0 : 0 < a := by
    rw [← NNReal.coe_pos, aux_sym_9696]
    exact Real.sqrt_pos.2 aux_sym_4786
  have aux_sym_6640 : 1 ≤ ⌈u⌉₊ := Nat.lt_ceil.2 (by norm_num; linarith)
  have h1 := (aux_lem_14879 (W := w.W) aux_sym_5944).dist_of_nnreal_lem_2 hσ ha0 aux_sym_6640
  rw [aux_sym_9696, Real.sq_sqrt aux_sym_4786.le, Real.sq_sqrt hu0, ← h_step_14865] at h1
  have h2 := h1.trans (exp_le_lem_291 hu3)
  have hd := dist_nonneg (x := aux_sym_9505 w.W Z) (y := (aux_sym_9505 w.W Z).aux_decl_133 a)
  have hc0 : 0 ≤ Real.exp (-u) * u ^ 6 := by positivity
  have hfin : Real.exp (-u) * u ^ 6 ≤ sc.e * sc.T ^ 2 := by
    rw [← h_step_14865]
    have h_step_26524 : u ^ 6 ≤ u ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have aux_sym_10106 : Real.exp (-u) * u ^ 6 ≤ sc.e * u ^ 6 := mul_le_mul_of_nonneg_right he (by positivity)
    have h_step_21241 : sc.e * u ^ 6 ≤ sc.e * u ^ 8 := mul_le_mul_of_nonneg_left h_step_26524 sc.aux_sym_1729.le
    have hsq : (u ^ 4) ^ 2 = u ^ 8 := by ring
    rw [hsq]
    linarith
  refine ⟨(aux_sym_9505 w.W Z).aux_decl_133 a, of_nnreal_lem_88 a _, ?_⟩
  nlinarith

theorem aux_lem_33418 {ρ ρ' o o' : ℝ} {y z : w.W.M.F} (hy : aux_sym_7723 w.toExt ρ o y) (hz : aux_sym_7723 w.toExt ρ' o' z) :
    aux_sym_7723 w.toExt (ρ + ρ') (o + o') (y ⊞₂ z) := by
  obtain ⟨y', h_step_51108, h_step_33282⟩ := hy
  obtain ⟨z', h_step_21565, h_step_43703⟩ := hz
  exact ⟨y' ⊞₂ z', h_step_51108.box h_step_21565, (dist_lem_19 y z y' z').trans (add_le_add h_step_33282 h_step_43703)⟩

theorem of_nnreal_lem_216 {ρ o : ℝ} {y : w.W.M.F} {κ : ℝ≥0} (hκ : κ ≤ 1) (hy : aux_sym_7723 w.toExt ρ o y) :
    aux_sym_7723 w.toExt ρ o (κ • y) := by
  obtain ⟨y', h_step_51108, h_step_33282⟩ := hy
  have hm1 : aux_sym_127 (w.W.M.Sub Unit) = 1 := w.W.mass
  have hρ : 0 ≤ ρ := h_step_51108.aux_le_lem_111 hm1
  refine ⟨κ • y', (h_step_51108.smul κ).mono ?_, ?_⟩
  · have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
    nlinarith [κ.coe_nonneg]
  · rw [aux_sym_10020.dist_eq_of_nnreal_lem]
    have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
    have hd := dist_nonneg (x := y) (y := y')
    nlinarith [κ.coe_nonneg]

end aux_sym_10207.AuxNs205
