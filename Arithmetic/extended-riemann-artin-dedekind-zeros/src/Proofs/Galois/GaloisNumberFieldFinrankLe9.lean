module

public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.Finset.ExpLogNnreal10
public import Proofs.Galois.GaloisNumberFieldFinsetDefs
public import Proofs.Measure.MeasureGaloisNumberFieldNonempty2
public import Proofs.Measure.MeasureGaloisNumberField36
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Galois.GaloisNumberFieldFinrankLe7
public import Proofs.Measure.MeasureGaloisNumberFieldLe289

@[expose] public section

namespace aux_sym_10207.AuxNs404.GaloisNumberFieldNs39

open aux_sym_9833 aux_sym_9833.Field.AuxNs305

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisNumberFieldNs43

theorem eventually_filter_le_lem_61 (B : ℝ) : ∀ᶠ x : ℝ in Filter.atTop, 2 * |B| * Real.log x ≤ x := by
  have h2 : (0 : ℝ) < 2 * |B| + 1 := by positivity
  have h := Real.isLittleO_log_id_atTop.bound (c := 1 / (2 * |B| + 1)) (by positivity)
  filter_upwards [h, Filter.eventually_ge_atTop 1] with x hx hx1
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
  simp only [Real.norm_eq_abs, id, abs_of_nonneg hl, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)] at hx
  have h3 : (2 * |B| + 1) * Real.log x ≤ x := by
    calc (2 * |B| + 1) * Real.log x ≤ (2 * |B| + 1) * (1 / (2 * |B| + 1) * x) :=
          mul_le_mul_of_nonneg_left hx h2.le
      _ = x := by field_simp
  nlinarith

theorem aux_lem_22845 {T : ℝ} (hT : 1 ≤ T) {i j : ℕ} (h : i ≤ j) : T ^ i ≤ T ^ j := pow_le_pow_right₀ hT h

theorem aux_eq_lem_10292 (T : ℝ) (c : ℕ) : ((T ^ c)⁻¹ / T) ^ 4 = (T ^ ((c + 1) * 4))⁻¹ := by
  rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]

theorem aux_le_lem_66 {T x v : ℝ} (hT : 1 ≤ T) (h_step_14262 : x ≤ T) (a : ℕ) (aux_sym_6589 : v ≤ T ^ a * x) :
    v * T ≤ T ^ (a + 2) := by
  have h1 : T ^ a * x ≤ T ^ a * T := mul_le_mul_of_nonneg_left h_step_14262 (by positivity)
  calc v * T ≤ T ^ a * T * T := mul_le_mul_of_nonneg_right (aux_sym_6589.trans h1) (by linarith)
    _ = T ^ (a + 2) := by ring

end GaloisNumberFieldNs43

theorem eventually_filter_le_lem_117 (w₀ : AuxNs1686 L) (c c' : ℕ) (hc : 2 ≤ c) :
    ∃ B : ℝ, ∀ᶠ x : ℝ in Filter.atTop, ∃ (w : AuxNs1686 L) (sc : AuxStruct286) (h : ℝ),
      w.toAuxStruct6 = w₀.toAuxStruct6 ∧ sc.T = x ^ c ∧ sc.e = (sc.T ^ c)⁻¹ ∧ sc.τ = (sc.e / sc.T) ^ 4 ∧
      1 ≤ h ∧ h ≤ x ^ B ∧ (∀ h' : ℝ, h ≤ h' → h' ≤ h * x → GaloisNumberFieldLogStruct w c B x sc h') ∧
      ∀ g : aux_sym_6503, h ≤ g.β → g.β ≤ h * x → (g.K : ℝ) ≤ sc.T → Real.exp (g.K * g.η) ≤ sc.T →
        w.AuxNs5751 c' sc g sc.T ∧ (g.β * sc.T) ^ c' ≤ sc.G ∧ g.β⁻¹ ≤ sc.τ := by
  classical
  obtain ⟨d, hd⟩ : ∃ n : ℕ, n = Module.finrank ℚ L := ⟨_, rfl⟩
  have aux_sym_1538 : 1 ≤ d := hd ▸ Module.finrank_pos
  obtain ⟨a, ha⟩ : ∃ n : ℕ, n = 5 * c + c' + 4 := ⟨_, rfl⟩
  obtain ⟨cm, aux_sym_7610⟩ : ∃ n : ℕ, n = c + c' := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ n : ℕ, n = (a + 2) * cm := ⟨_, rfl⟩
  obtain ⟨aux_sym_2152, h_step_18414⟩ : ∃ n : ℕ, n = (W + c) * 20 + W * c := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ n : ℕ, n = aux_sym_2152 + cm * (d + 1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ n : ℕ, n = c * (E + 3 * d * cm) + 1 := ⟨_, rfl⟩
  have aux_sym_6200 : 1 ≤ W := by
    have : 0 < (a + 2) * cm := Nat.mul_pos (by omega) (by omega)
    omega
  have h_step_41701 : (W + c) * 20 ≤ aux_sym_2152 := by rw [h_step_18414]; exact le_add_right le_rfl
  have h_step_16388 : W * c ≤ aux_sym_2152 := by rw [h_step_18414]; exact le_add_left le_rfl
  have h_step_25124 : W ≤ aux_sym_2152 := (by omega : W ≤ (W + c) * 20).trans h_step_41701
  have hLE : aux_sym_2152 ≤ E := by rw [hE]; exact le_add_right le_rfl
  have h_step_93 : W ≤ E := h_step_25124.trans hLE
  have aux_sym_5044 : c * cm * (3 * d) ≤ A := by rw [hA]; nlinarith [Nat.zero_le (c * E)]
  obtain ⟨B', C, aux_sym_9176, h_step_12496⟩ := finrank_eventually_le_of_galois_lem_2 L (A := (A : ℝ)) (by exact_mod_cast (by omega : 0 < A))
  obtain ⟨h_step_54359, h_step_51790, h_step_51563, h_step_53332⟩ := w₀.toAuxStruct6.aux_le_lem_7970 C
  let w₁ : AuxNs1686 L := { w₀ with aux_sym_9065 := h_step_54359, m0 := h_step_51790, fld_2853 := h_step_53332 }
  have hw₁ : C ≤ w₁.aux_sym_9065 := h_step_51563
  obtain ⟨aux_sym_9070, hBt⟩ : ∃ r : ℝ, r = |B'| + 1 + ((c * a : ℕ) : ℝ) := ⟨_, rfl⟩
  have h_step_36441 : 0 ≤ aux_sym_9070 := by rw [hBt]; positivity
  refine ⟨aux_sym_9070, ?_⟩
  filter_upwards [h_step_12496 w₁ hw₁, GaloisNumberFieldNs43.eventually_filter_le_lem_61 aux_sym_9070, Filter.eventually_ge_atTop (max 100 C),
    Real.tendsto_log_atTop.eventually_ge_atTop (max (w₁.aux_sym_9065 ^ 10) (Real.log 2))] with x hx aux_sym_5417 h_step_25237 h_step_51966
  have h_step_6518 : (100 : ℝ) ≤ x := (le_max_left _ _).trans h_step_25237
  have hxC : C ≤ x := (le_max_right _ _).trans h_step_25237
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have h_step_13617 : w₁.aux_sym_9065 ^ 10 ≤ Real.log x := (le_max_left _ _).trans h_step_51966
  have aux_sym_7560 : Real.log 2 ≤ Real.log x := (le_max_right _ _).trans h_step_51966
  have h_step_17229 : 0 ≤ Real.log x := Real.log_nonneg hx1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = x ^ c := ⟨_, rfl⟩
  have h_step_14262 : x ≤ T := by rw [hT]; exact le_self_pow₀ hx1 (by omega)
  have aux_sym_9572 : 1 ≤ T := hx1.trans h_step_14262
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_49552 : 100 ≤ T := h_step_6518.trans h_step_14262
  have h_step_30880 : x ^ 2 ≤ T := by rw [hT]; exact pow_le_pow_right₀ hx1 hc
  obtain ⟨ζ, hζ⟩ : ∃ z : ℝ, z = (T ^ cm)⁻¹ := ⟨_, rfl⟩
  have hζ1 : ζ ≤ 1 := by rw [hζ]; exact inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
  have aux_sym_4691 : 0 ≤ ζ := by rw [hζ]; exact inv_nonneg.2 (pow_pos aux_sym_4786 _).le
  have h_step_53762 : x ^ (-((A : ℝ) / (3 * (Module.finrank ℚ L : ℝ)))) ≤ ζ := by
    rw [← hd]
    have aux_sym_6653 : (0 : ℝ) < 3 * d := by positivity
    have aux_sym_4200 : ((c * cm : ℕ) : ℝ) ≤ (A : ℝ) / (3 * d) := by
      rw [le_div_iff₀ aux_sym_6653]; exact_mod_cast aux_sym_5044
    calc x ^ (-((A : ℝ) / (3 * d))) ≤ x ^ (-((c * cm : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg aux_sym_4200)
      _ = ζ := by rw [Real.rpow_neg hx0.le, Real.rpow_natCast, hζ, hT, pow_mul]
  obtain ⟨w', ω, Y, hH, aux_sym_10160, -, h_step_54713, h_step_23028, h_step_27448, h_step_28351, hΛ⟩ := hx ζ h_step_53762 hζ1
  rw [Real.rpow_natCast] at h_step_54713
  rw [← hd] at hΛ
  have hxA : x ^ A = T ^ (E + 3 * d * cm) * x := by rw [hA, hT, ← pow_mul, pow_succ]
  have h_step_42701 : T ^ E ≤ T ^ (E + 3 * d * cm) := GaloisNumberFieldNs43.aux_lem_22845 aux_sym_9572 (by omega)
  have hYE : T ^ E ≤ (Y : ℝ) :=
    calc T ^ E ≤ T ^ (E + 3 * d * cm) * x := h_step_42701.trans (le_mul_of_one_le_right (pow_pos aux_sym_4786 _).le hx1)
      _ = x ^ A := hxA.symm
      _ ≤ Y := h_step_54713
  have h_step_49125 : C * T ^ E ≤ (Y : ℝ) :=
    calc C * T ^ E ≤ x * T ^ (E + 3 * d * cm) := mul_le_mul hxC h_step_42701 (pow_pos aux_sym_4786 _).le hx0.le
      _ = x ^ A := by rw [hxA]; ring
      _ ≤ Y := h_step_54713
  have h_step_40752 : (1 : ℝ) ≤ Y := (one_le_pow₀ aux_sym_9572).trans hYE
  have h_step_33655 : (0 : ℝ) < Y := by linarith
  have h_step_46660 : T ^ aux_sym_2152 ≤ ω.Λ := by
    have hz : ζ ^ (d + 1) * T ^ E = T ^ aux_sym_2152 := by
      rw [hζ, hE, inv_pow, ← pow_mul, pow_add, mul_comm (T ^ aux_sym_2152), ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ aux_sym_4786.ne'), one_mul]
    calc T ^ aux_sym_2152 = ζ ^ (d + 1) * (C * T ^ E) / C := by
          rw [← hz, mul_div_assoc, mul_div_cancel_left₀ _ aux_sym_9176.ne']
      _ ≤ ζ ^ (d + 1) * Y / C :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_49125 (pow_nonneg aux_sym_4691 _)) aux_sym_9176.le
      _ ≤ ω.Λ := hΛ
  have hce : (T ^ c)⁻¹ ≤ 1 / T := by
    rw [one_div]
    exact inv_anti₀ aux_sym_4786 (by simpa using GaloisNumberFieldNs43.aux_lem_22845 aux_sym_9572 (by omega : 1 ≤ c))
  have h_step_8188 : Real.log (2 * (Y : ℝ)) ≤ aux_sym_9070 * Real.log x := by
    rw [Real.log_mul (by norm_num) h_step_33655.ne']
    have h1 : Real.log Y ≤ B' * Real.log x := by
      have := Real.log_le_log h_step_33655 h_step_23028
      rwa [Real.log_rpow hx0] at this
    have h2 : B' * Real.log x ≤ |B'| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self _) h_step_17229
    have h3 : 0 ≤ ((c * a : ℕ) : ℝ) * Real.log x := mul_nonneg (Nat.cast_nonneg _) h_step_17229
    have h4 : aux_sym_9070 * Real.log x = |B'| * Real.log x + Real.log x + ((c * a : ℕ) : ℝ) * Real.log x := by
      rw [hBt]; ring
    linarith
  have hn : ((⌈x⌉₊ : ℕ) : ℝ) ≤ 2 * x := by have := Nat.ceil_lt_add_one hx0.le; linarith
  have h_step_56121 : ((⌈x⌉₊ : ℕ) : ℝ) * Real.log (2 * (Y : ℝ)) ≤ T := by
    have h_step_55027 : 0 ≤ Real.log (2 * (Y : ℝ)) := Real.log_nonneg (by linarith)
    calc ((⌈x⌉₊ : ℕ) : ℝ) * Real.log (2 * (Y : ℝ)) ≤ (2 * x) * (aux_sym_9070 * Real.log x) :=
          mul_le_mul hn h_step_8188 h_step_55027 (by linarith)
      _ = x * (2 * |aux_sym_9070| * Real.log x) := by rw [abs_of_nonneg h_step_36441]; ring
      _ ≤ x * x := mul_le_mul_of_nonneg_left aux_sym_5417 hx0.le
      _ = x ^ 2 := by ring
      _ ≤ T := h_step_30880
  let sc : AuxStruct286 :=
    { ω := ω, n := ⌈x⌉₊, T := T, e := (T ^ c)⁻¹, τ := ((T ^ c)⁻¹ / T) ^ 4, G := T ^ W, lo := Y,
      Y := 2 * Y, aux_sym_7862 := h_step_28351, aux_sym_1418 := Nat.ceil_pos.2 hx0, log_fld_46 := h_step_56121, aux_sym_5686 := h_step_49552,
      aux_sym_10381 := by simpa using GaloisNumberFieldNs43.aux_lem_22845 aux_sym_9572 aux_sym_6200, aux_sym_1729 := inv_pos.2 (pow_pos aux_sym_4786 c), aux_sym_2272 := hce,
      aux_sym_3445 := pow_pos (div_pos (inv_pos.2 (pow_pos aux_sym_4786 c)) aux_sym_4786) 4, fld_2523 := le_rfl,
      fld_1990 := by
        rw [div_inv_eq_mul, ← pow_add, ← pow_mul]
        exact (GaloisNumberFieldNs43.aux_lem_22845 aux_sym_9572 h_step_41701).trans h_step_46660 }
  have h_step_37996 : ∀ v : ℝ, T ^ a ≤ v → v ≤ T ^ a * x → ∀ k : ℕ, k ≤ cm → (v * T) ^ k ≤ T ^ W := by
    intro v hv1 aux_sym_3543 k hk
    have aux_sym_10642 : 0 ≤ v := (pow_pos aux_sym_4786 a).le.trans hv1
    calc (v * T) ^ k ≤ (T ^ (a + 2)) ^ k :=
          pow_le_pow_left₀ (mul_nonneg aux_sym_10642 aux_sym_4786.le) (GaloisNumberFieldNs43.aux_le_lem_66 aux_sym_9572 h_step_14262 a aux_sym_3543) k
      _ = T ^ ((a + 2) * k) := by rw [← pow_mul]
      _ ≤ T ^ W := GaloisNumberFieldNs43.aux_lem_22845 aux_sym_9572 (by rw [hW]; exact Nat.mul_le_mul_left _ hk)
  have h_step_4463 : ∀ v : ℝ, T ^ a ≤ v → 100 * T * v⁻¹ ≤ ((T ^ c)⁻¹ / T) ^ 4 := by
    intro v hv1
    rw [GaloisNumberFieldNs43.aux_eq_lem_10292]
    have hp : 100 * T * T ^ ((c + 1) * 4) ≤ v := by
      calc 100 * T * T ^ ((c + 1) * 4) ≤ T * T * T ^ ((c + 1) * 4) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_49552 aux_sym_4786.le) (pow_pos aux_sym_4786 _).le
        _ = T ^ ((c + 1) * 4 + 2) := by ring
        _ ≤ T ^ a := GaloisNumberFieldNs43.aux_lem_22845 aux_sym_9572 (by omega)
        _ ≤ v := hv1
    have aux_sym_10642 : 0 < v := lt_of_lt_of_le (pow_pos aux_sym_4786 a) hv1
    rw [← div_eq_mul_inv, div_le_iff₀ aux_sym_10642, ← div_eq_inv_mul, le_div_iff₀ (pow_pos aux_sym_4786 _)]
    linarith
  have h_step_33209 : ∀ v : ℝ, T ^ a ≤ v → v⁻¹ ≤ ((T ^ c)⁻¹ / T) ^ 4 := fun v hv1 => by
    have := h_step_4463 v hv1
    have aux_sym_10642 : 0 ≤ v⁻¹ := inv_nonneg.2 ((pow_pos aux_sym_4786 a).le.trans hv1)
    have h2 : v⁻¹ ≤ 100 * T * v⁻¹ := by nlinarith
    linarith
  have h_step_46646 : ∀ k : ℕ, k ≤ cm → ζ ≤ (T ^ k)⁻¹ := fun k hk => by
    rw [hζ]; exact inv_anti₀ (pow_pos aux_sym_4786 k) (GaloisNumberFieldNs43.aux_lem_22845 aux_sym_9572 hk)
  have hfl : ⌊(Y : ℝ)⌋₊ = Y := Nat.floor_natCast Y
  have h_step_33459 : ∀ k : ℕ, k ≤ cm → w'.AuxNs1736 ω ⌊(Y : ℝ)⌋₊ (T ^ k)⁻¹ := fun k hk => by
    rw [hfl]; exact AuxNs1686.AuxNs1736.mono w' (h_step_46646 k hk) h_step_27448
  have h_step_6664 : w'.aux_sym_9065 ^ 10 ≤ Real.log x := by rw [aux_sym_10160]; exact h_step_13617
  have hlo : (Y : ℝ) = ((⌊(Y : ℝ)⌋₊ : ℕ) : ℝ) := by rw [hfl]
  refine ⟨w', sc, T ^ a, hH, hT, rfl, rfl, one_le_pow₀ aux_sym_9572, ?_, ?_, ?_⟩
  · rw [hT, ← pow_mul, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hBt]; linarith [abs_nonneg B'])
  · intro h' h_step_23650 h_step_269
    have aux_sym_5406 := h_step_37996 h' h_step_23650 h_step_269 c (by omega)
    exact
      { aux_sym_5686 := le_of_eq hT.symm
        n_eq := rfl
        aux_sym_2272 := le_rfl
        fld_2017 := h_step_33209 h' h_step_23650
        fld_1323 := h_step_4463 h' h_step_23650
        fld_2143 := (GaloisNumberFieldNs43.aux_lem_22845 aux_sym_9572 (by omega : c ≤ a)).trans h_step_23650
        aux_sym_4805 := aux_sym_5406.trans ((GaloisNumberFieldNs43.aux_lem_22845 aux_sym_9572 h_step_93).trans hYE)
        fld_1990 := aux_sym_5406.trans ((GaloisNumberFieldNs43.aux_lem_22845 aux_sym_9572 h_step_25124).trans h_step_46660)
        fld_1650 := hlo
        thin := AuxNs1686.AuxNs1736.aux_decl_403 w' (h_step_33459 c (by omega))
        aux_sym_3345 := le_rfl
        log_fld_51 := h_step_8188
        fld_2759 := aux_sym_5406
        fld_1383 := by
          show (T ^ W) ^ c ≤ ω.Λ
          rw [← pow_mul]
          exact (GaloisNumberFieldNs43.aux_lem_22845 aux_sym_9572 h_step_16388).trans h_step_46660
        fld_916 := h_step_33459 c (by omega)
        aux_sym_5715 := h_step_6664 }
  · intro g hg1 hg2 hK aux_sym_4200
    have aux_sym_5406 := h_step_37996 g.β hg1 hg2 c' (by omega)
    refine ⟨⟨⟨hK, aux_sym_4200, (GaloisNumberFieldNs43.aux_lem_22845 aux_sym_9572 (by omega : c' ≤ a)).trans hg1,
        aux_sym_5406.trans ((GaloisNumberFieldNs43.aux_lem_22845 aux_sym_9572 h_step_93).trans hYE),
        aux_sym_5406.trans ((GaloisNumberFieldNs43.aux_lem_22845 aux_sym_9572 h_step_25124).trans h_step_46660), hlo,
        AuxNs1686.AuxNs1736.aux_decl_403 w' (h_step_33459 c' (by omega)), le_rfl⟩, h_step_33459 c' (by omega), ?_⟩,
      aux_sym_5406, h_step_33209 g.β hg1⟩
    calc w'.aux_sym_9065 ^ 10 ≤ Real.log x := h_step_6664
      _ ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
      _ ≤ T := h_step_14262

end aux_sym_10207.AuxNs404.GaloisNumberFieldNs39
