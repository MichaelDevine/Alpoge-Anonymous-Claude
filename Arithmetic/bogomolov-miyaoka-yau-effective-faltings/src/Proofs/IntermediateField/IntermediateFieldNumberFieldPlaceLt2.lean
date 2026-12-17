module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLt9
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe40
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLt7
public import Proofs.General.ExpCardLe

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {Γ : ℕ → ℕ} {hT : AuxStruct81} {s : AuxNs1294} {d b : ℕ} {ψ φ : Type}

theorem AuxNs3311.AuxNs6870.aux_lem_6606 [Finite ψ] [Finite φ] (hΓ : numberFieldPlaceMvpolyDef_21 Γ) (hs : s.AuxNs670)
    (hb : s.AuxNs5898 b) (hd : d ≤ b) {V : AuxNs1083 hT s d Unit} (hV : V.AuxNs5898 b) {m : ℕ} (hm : 0 < m)
    (hmb : m ≤ b) (hψ : Nat.card ψ ≤ b) (hφ : Nat.card φ ≤ b) {c : AuxNs4972 s ψ φ} (hc : c.AuxNs5898 b)
    (hp : c.power = s.auxDef_6500) (hl : ∀ i, c.lines i = AuxNs3311.auxDef_6876 (c.fld_391 i))
    (F : (V.C ()).AuxNs6870 c (V.lam ()) ((m : ℝ)⁻¹ * V.J ())) :
    V.J () < ((aux_sym_1727^[7] Γ)^[100] b : ℕ) * (V.X ()).size := by
  set H := aux_sym_1727^[7] Γ with h_step_41540
  have hG : aux_sym_8606 Γ := hΓ.1
  have hH : aux_sym_8606 H := hG.aux_sym_9103 7
  set b' := H^[5] b with h_step_20543
  have h1b : 1 ≤ b := by omega
  obtain ⟨t, ht⟩ := hV.aux_lem_28343 hG hs hb hd c hp (δ := (m : ℝ)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hm)) (fun _ : Unit => F)
  obtain ⟨h_step_35614, h_step_47478, hbase, h_step_16059, h_step_55804⟩ := ht ()
  have aux_sym_5952 := V.aux_sym_95 ()
  have hB : 0 ≤ (m : ℝ)⁻¹ * V.J () := by positivity
  have h_step_29197 : (m : ℝ)⁻¹ * V.J () ≤ V.J () :=
    mul_le_of_le_one_left (by linarith) (inv_le_one_of_one_le₀ (by exact_mod_cast hm))
  obtain ⟨hU, hq⟩ := F.aux_lem_23 hB h_step_29197
  obtain ⟨h_step_22216, h_step_55504, h_step_5457⟩ := h_step_47478.aux_lem_23 hG hb hd hV hc (hU.trans h1b) (hq.trans h1b)
  have aux_sym_10106 : aux_sym_1727^[6] Γ b ≤ H b := hG.aux_sym_4452 6 1 b
  have aux_sym_10764 : ∀ {x}, x ≤ H b → x ≤ b' := fun hx => hH.up (i := 1) (j := 5) (by rwa [Function.iterate_one]) (by norm_num)
  have h_step_51704 : b ≤ b' := hH.aux_sym_224 (b := b) 5 le_rfl
  have hg : s.σ.g ≤ b := hb.model.aux_sym_2928
  have hb' : 32 * (8 * s.σ.g - 8) * m ≤ b' :=
    hH.aux_sym_351 (hH.aux_sym_351 (hH.aux_le_lem_107 (i := 1) (by norm_num))
      (hH.aux_lem_490 (hH.aux_sym_351 (hH.aux_le_lem_107 (i := 0) (by norm_num)) (hH.aux_sym_224 2 hg)))) (hH.aux_sym_224 4 hmb)
  have h_step_16832 : aux_sym_1727^[3] Γ b' ≤ H^[6] b := hG.aux_le_lem_10429 (l := 7) (by norm_num) le_rfl
  have hA : H b * aux_sym_1727^[3] Γ b' ≤ H^[100] b :=
    hH.up (hH.aux_sym_351 (i := 6) (hH.up (i := 1) (by rw [Function.iterate_one]) (by norm_num)) h_step_16832) (by norm_num)
  have h_step_29431 : aux_sym_1727^[3] Γ b' ≤ H^[100] b := hH.up h_step_16832 (by norm_num)
  have hSB : s.cardDef_140 ≤ (H b : ℕ) :=
    (AuxNs1294.AuxNs5898.aux_le_lem_7505 hG (i := 0) (b := b) hb).trans
      (Nat.cast_le.mpr (hG.aux_le_lem_8421 (k := 1) (hG.aux_le_lem_498 (n := 40) (by norm_num) le_rfl) (by norm_num)))
  simp only [← h_step_41540] at h_step_22216 h_step_55504 h_step_5457
  clear_value b' H
  by_contra hlt
  have h_step_34892 : ((H^[100] b : ℕ) : ℝ) * (V.X ()).size ≤ V.J () := not_lt.mp hlt
  have hsize := (V.X ()).aux_le_lem_10575
  have hpos : (0 : ℝ) < (aux_sym_1727^[3] Γ b' : ℕ) := by exact_mod_cast ((hG.aux_sym_9103 3).aux_sym_117 b').trans_le' (Nat.zero_le _)
  have h_step_10155 : ((H b : ℕ) : ℝ) * (aux_sym_1727^[3] Γ b' : ℕ) ≤ (H^[100] b : ℕ) := by exact_mod_cast hA
  have h_step_5120 : ((aux_sym_1727^[3] Γ b' : ℕ) : ℝ) ≤ (H^[100] b : ℕ) := by exact_mod_cast h_step_29431
  have hD : (V.X ()).size ≤ V.J () / (aux_sym_1727^[3] Γ b' : ℕ) := by
    rw [le_div_iff₀ hpos]
    calc (V.X ()).size * (aux_sym_1727^[3] Γ b' : ℕ) ≤ (H^[100] b : ℕ) * (V.X ()).size := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right h_step_5120 (by linarith)
      _ ≤ V.J () := h_step_34892
  have h_step_53716 : ((H b : ℕ) : ℝ) ≤ V.J () / (aux_sym_1727^[3] Γ b' : ℕ) := by
    rw [le_div_iff₀ hpos]
    exact h_step_10155.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) hsize).trans h_step_34892)
  have h_step_30401 := AuxNs4206.lt_of_place_finrank_lem hΓ hT (by omega) (by rw [(V.X ()).finrank_eq]; exact hd.trans h_step_51704) aux_sym_5952
    (hb.mono h_step_51704) (hψ.trans h_step_51704) (hφ.trans h_step_51704) (hc.mono h_step_51704) h_step_35614
    ⟨hbase.mono (aux_sym_10764 aux_sym_10106), h_step_22216.mono (aux_sym_10764 le_rfl), fun p => (h_step_16059 p).mono (aux_sym_10764 aux_sym_10106),
      fun _ _ _ => aux_le_lem_10174 _, fun _ _ _ => aux_le_lem_10174 _⟩
    (by rintro (p | f) z hz
        · exact aux_sym_10764 (aux_sym_10106.trans' (h_step_55804 p z hz))
        · exact aux_sym_10764 (h_step_55504 f z hz))
    (fun f => aux_sym_10764 (h_step_5457 f))
    (fun v => .inr (F.place_fld_3 v)) (fun w => F.fld_1175 w.maximalIdeal)
    ((V.X ()).aux_le_lem_6340.trans hD)
    (fun w z hz => by
      have := h_step_47478.place_le_lem_3 F hl (V.reduced ()) w.maximalIdeal z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => (h_step_47478.le_of_place_lem_64 F hl (V.reduced ()) v z hz).trans
      (hSB.trans (h_step_53716.trans (by linarith [Real.add_one_le_exp (V.J () / (aux_sym_1727^[3] Γ b' : ℕ))]))))
  rw [h_step_47478.log_eq_lem_93 F] at h_step_30401
  have hK : (0 : ℝ) < (8 * s.σ.g - 8 : ℕ) := by
    have := s.σ.two_le
    exact_mod_cast (by omega : 0 < 8 * s.σ.g - 8)
  have h_step_52990 : 32 * ((8 * s.σ.g - 8 : ℕ) : ℝ) * m ≤ (b' : ℕ) := by exact_mod_cast hb'
  have aux_sym_1538 : (1 : ℝ) ≤ d := by
    rw [← (V.X ()).finrank_eq]
    exact_mod_cast Module.finrank_pos
  have h_step_9445 := F.aux_sym_5421
  have hL : 0 ≤ Real.log F.q - 2 * Real.log F.U := h_step_9445.trans' (div_nonneg hB (by positivity))
  have h_step_29992 : V.J () / (b' : ℕ) ≤ (m : ℝ)⁻¹ * V.J () / (32 * (8 * s.σ.g - 8 : ℕ)) := by
    calc V.J () / (b' : ℕ) ≤ V.J () / (32 * ((8 * s.σ.g - 8 : ℕ) : ℝ) * m) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) h_step_52990
      _ = (m : ℝ)⁻¹ * V.J () / (32 * (8 * s.σ.g - 8 : ℕ)) := by field_simp
  exact lt_irrefl _ ((h_step_9445.trans (le_mul_of_one_le_left hL aux_sym_1538)).trans_lt (h_step_30401.trans_le h_step_29992))

end aux_sym_5167.aux_sym_3096
