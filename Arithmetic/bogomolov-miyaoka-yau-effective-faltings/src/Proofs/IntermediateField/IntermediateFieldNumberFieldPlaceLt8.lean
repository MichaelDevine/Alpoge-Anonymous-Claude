module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLt9
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyExists2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq21
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe30
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe12
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe24

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {Γ : ℕ → ℕ} {hT : AuxStruct81} {s : AuxNs1294} {d b : ℕ}

theorem AuxNs5542.aux_lem_6606 (hΓ : numberFieldPlaceMvpolyDef_21 Γ) (hs : s.AuxNs670) (hb : s.AuxNs5898 b) (hd : d ≤ b)
    {V : AuxNs1083 hT s d Unit} (hV : V.AuxNs5898 b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b)
    {pivot : Fin (auxDef_6044 s.σ.g 4)} {A : ℕ} (hA : A ≤ b) {c : ℝ} (hc : c ≤ b)
    (h : AuxNs5542 V pivot A c (m : ℝ)⁻¹ ()) :
    V.J () < ((aux_sym_1727^[7] Γ)^[100] b : ℕ) * (V.X ()).size := by
  have hG : aux_sym_8606 Γ := hΓ.1
  have hH : aux_sym_8606 (aux_sym_1727^[7] Γ) := hG.aux_sym_9103 7
  by_contra hlt
  rw [not_lt] at hlt
  obtain ⟨D, hD⟩ := AuxNs5542.aux_exists_lem_340 hG hs hb (fun _ : Unit => h) (Λ := h.aux_sym_4169)
    (fun _ => rfl)
  obtain ⟨h_step_35614, hdesc, hbase⟩ := hD ()
  obtain ⟨h_step_22216, h_step_32090, h_step_5457⟩ := hdesc.aux_lem_23 hG hb hd hV hA hc rfl
  obtain ⟨_, -, hc'⟩ := AuxNs5542.place_exp_le_lem s c
  have h_step_735 : ∀ l, h.fld_2796 l ∈ h.aux_sym_4169 := fun l => Or.inl ⟨l, rfl⟩
  have h_step_39648 : ∀ v, h.place_fld_2 v ∈ h.aux_sym_4169 := fun v => Or.inr ⟨v, rfl⟩
  have h7 : aux_sym_1727^[7] Γ b ≤ (aux_sym_1727^[7] Γ)^[3] b := hH.up (i := 1) (by rw [Function.iterate_one]) (by norm_num)
  have hj : ∀ {k x}, k ≤ 7 → x ≤ aux_sym_1727^[k] Γ b → x ≤ (aux_sym_1727^[7] Γ)^[3] b :=
    fun hk hx => (hG.aux_le_lem_8421 hx hk).trans h7
  have hbb' : b ≤ (aux_sym_1727^[7] Γ)^[3] b := hH.aux_sym_582 3 b
  have h_step_31278 : 8 * m ≤ (aux_sym_1727^[7] Γ)^[3] b := hH.aux_sym_351 (show 8 ≤ (aux_sym_1727^[7] Γ)^[2] b from hH.aux_le_lem_107 (by norm_num)) (hH.aux_sym_224 2 hmb)
  have h3 : aux_sym_1727^[3] Γ ((aux_sym_1727^[7] Γ)^[3] b) ≤ (aux_sym_1727^[7] Γ)^[4] b := hG.aux_le_lem_10429 (by norm_num) le_rfl
  have h5 : aux_sym_1727^[5] Γ b ≤ (aux_sym_1727^[7] Γ)^[4] b :=
    hH.up (i := 1) (hG.aux_le_lem_10429 (k := 5) (i := 0) (by norm_num) (by rw [Function.iterate_zero_apply])) (by norm_num)
  have h_step_5069 : aux_sym_1727^[3] Γ ((aux_sym_1727^[7] Γ)^[3] b) ≤ (aux_sym_1727^[7] Γ)^[100] b := hH.up h3 (by norm_num)
  have h_step_34434 : ((aux_sym_1727^[3] Γ ((aux_sym_1727^[7] Γ)^[3] b) : ℕ) : ℝ) ≤ ((aux_sym_1727^[7] Γ)^[100] b : ℕ) := Nat.cast_le.2 h_step_5069
  have h_step_20354 : ((aux_sym_1727^[5] Γ b : ℕ) : ℝ) * (aux_sym_1727^[3] Γ ((aux_sym_1727^[7] Γ)^[3] b) : ℕ) ≤ ((aux_sym_1727^[7] Γ)^[100] b : ℕ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.2 (hH.up (hH.aux_sym_351 h5 h3) (by norm_num))
  have hS : 0 ≤ (V.X ()).size := zero_le_one.trans (V.X ()).aux_le_lem_10575
  have h_step_2971 : (0 : ℝ) < aux_sym_1727^[3] Γ ((aux_sym_1727^[7] Γ)^[3] b) := by
    exact_mod_cast Nat.zero_lt_of_lt ((hG.aux_sym_9103 3).aux_sym_117 _)
  have hSK : (V.X ()).size * (aux_sym_1727^[3] Γ ((aux_sym_1727^[7] Γ)^[3] b) : ℕ) ≤ V.J () := by
    exact (mul_le_mul_of_nonneg_left h_step_34434 hS).trans ((mul_comm _ _).le.trans hlt)
  have h_step_5145 : (aux_sym_1727^[5] Γ b : ℕ) * (V.X ()).size * (aux_sym_1727^[3] Γ ((aux_sym_1727^[7] Γ)^[3] b) : ℕ) ≤ V.J () := by
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right h_step_20354 hS).trans hlt
  have hlt' := AuxNs1784.lt_of_place_finrank_lem hΓ (hm.trans_le (hmb.trans hbb'))
    (by rw [(V.X ()).finrank_eq]; exact hd.trans hbb') (V.aux_sym_95 ()) (hb.mono hbb')
    (hj (k := 1) (by norm_num) (aux_sym_6423.aux_lem_451 hG hb _))
    ((aux_sym_6423.aux_lem_25156 hG hb h.aux_sym_4169 hA pivot).mono (hj (k := 1) (by norm_num) le_rfl)) h_step_35614
    ⟨hbase.mono (hj (by norm_num) le_rfl), h_step_22216.mono h7, fun _ _ => aux_le_lem_10174 _, fun _ _ => aux_le_lem_10174 _⟩
    (fun f z hz => (h_step_32090 f z hz).trans h7) (fun f => (h_step_5457 f).trans h7)
    (fun v => ⟨_, h_step_39648 v⟩) (fun w => ⟨_, h_step_735 w.maximalIdeal⟩)
    ((aux_sym_2482.aux_le_lem_6340 _).trans ((le_div_iff₀ h_step_2971).2 hSK))
    (fun w z hz => by
      have := (hdesc.aux_lem_29128 (h_step_735 w.maximalIdeal)).1 z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => (hdesc.exp_le_of_place_lem_7 hG hb hc (h_step_39648 v) z hz).trans
      (Real.exp_le_exp.2 ((le_div_iff₀ h_step_2971).2 h_step_5145)))
  have hU := h.fld_698
  have hq := h.q_pos
  rw [finrank_log_eq_of_number_field_lem_6 hU (r := (((h.U * h.q : ℕ) : ℚ)⁻¹ : ℚ))
    (inv_pos.2 (Nat.cast_pos.2 (Nat.mul_pos hU hq)))
    (fun w => (hdesc.aux_lem_29128 (h_step_735 w.maximalIdeal)).2) (fun v => (hc' hdesc (h_step_39648 v)).2)] at hlt'
  have aux_sym_5417 : Real.log (((((h.U * h.q : ℕ) : ℚ)⁻¹ : ℚ) : ℝ)) + Real.log h.U = -Real.log h.q := by
    push_cast
    rw [Real.log_inv, Real.log_mul (Nat.cast_ne_zero.2 hU.ne') (Nat.cast_ne_zero.2 hq.ne')]
    ring
  rw [aux_sym_5417] at hlt'
  have hfr : (1 : ℝ) ≤ finrank ℚ (V.X ()).F := by exact_mod_cast Module.finrank_pos
  have hlq : 0 ≤ Real.log h.q := Real.log_nonneg (by exact_mod_cast hq)
  have h_step_35950 : (8 * m : ℝ) ≤ (aux_sym_1727^[7] Γ)^[3] b := by exact_mod_cast h_step_31278
  have h_step_53201 : (0 : ℝ) < m := by exact_mod_cast hm
  have h_step_29992 : V.J () / ((aux_sym_1727^[7] Γ)^[3] b : ℕ) ≤ (m : ℝ)⁻¹ * V.J () / 8 := by
    calc V.J () / ((aux_sym_1727^[7] Γ)^[3] b : ℕ) ≤ V.J () / (8 * m) :=
          div_le_div_of_nonneg_left (by linarith [V.aux_sym_95 ()]) (by linarith) h_step_35950
      _ = (m : ℝ)⁻¹ * V.J () / 8 := by ring
  generalize ((aux_sym_1727^[7] Γ)^[3] b : ℕ) = B at hlt' h_step_29992
  linarith only [hlt', h_step_29992, mul_le_mul_of_nonneg_right hfr hlq, h.log_fld_58]

end aux_sym_5167.aux_sym_3096
