module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe26
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq17
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe7
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe29
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace64

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {Γ : ℕ → ℕ} {hT : AuxStruct81} {s : AuxNs1294} {d b m : ℕ}

private theorem aux_le_lem_9358 {x y c : ℕ} (hx : x ≤ c) (hy : y ≤ c) : 2 * x * y ≤ (c + 2) ^ 3 := by
  nlinarith [Nat.mul_le_mul hx hy, Nat.zero_le c]

private theorem AuxNs1083.aux_lem_30370 (hΓ : numberFieldPlaceMvpolyDef_21 Γ) (hs : s.AuxNs670)
    (hb : s.AuxNs5898 b) (hd : d ≤ b) {V : AuxNs1083 hT s d Unit} (hV : V.AuxNs5898 b) (hm : 0 < m)
    (hmb : m ≤ b) (aux_sym_5952 : (aux_sym_1727^[8] Γ b : ℕ) * (V.X ()).size ≤ V.J ())
    (h_step_19785 : ((2 * V.aux_sym_7170 * m : ℕ) : ℝ) * (V.X ()).size ≤ V.J ()) :
    (V.X ()).AuxNs154 (V.J () / m) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [div_eq_inv_mul]
  have hJ₀ : 0 ≤ V.J () := zero_le_one.trans ((V.X ()).aux_le_lem_10575.trans (V.size_le ()))
  refine V.of_exp_lem_18 () (mul_nonneg (inv_nonneg.2 hm'.le) hJ₀) ((V.exp_le_lem_168 ()).trans (Real.exp_le_exp.2 ?_))
    (hV.aux_sym_1290 hΓ hs hb hd hm hmb aux_sym_5952) (hV.aux_le_lem_1274 hΓ hs hb hd hm hmb aux_sym_5952)
  rw [← div_eq_inv_mul, le_div_iff₀ hm']
  push_cast at h_step_19785
  linarith

theorem aux_lem_32605 {Γ : ℕ → ℕ} (hΓ : numberFieldPlaceMvpolyDef_21 Γ) (hT : AuxStruct81) :
    AuxNs2762 (aux_sym_1727^[9] Γ) := by
  intro g d m b hg hm hgb hdb hmb X hX J e he aux_sym_5952
  have hG := hΓ.1
  set K := aux_sym_1727^[8] Γ
  have hK : aux_sym_8606 K := hG.aux_sym_9103 8
  have hsize : (0 : ℝ) ≤ X.size := zero_le_one.trans X.aux_le_lem_10575
  have hJ₀ : X.size ≤ J := by
    have h1 : (1 : ℝ) ≤ (aux_sym_1727^[9] Γ b : ℕ) := Nat.one_le_cast.2 ((hG.aux_sym_9103 9).aux_sym_117 b).pos
    nlinarith
  refine X.aux_lem_19284 hG hg hgb hdb hX hJ₀ he fun s hs aux_sym_8090 V hV h_step_16585 h_step_39105 => ?_
  set b₁ := aux_sym_1727^[6] Γ b
  have h_step_37450 : b ≤ b₁ := hG.aux_le_lem_1728 6 le_rfl
  obtain ⟨W, rfl, hW⟩ := hV.aux_eq_lem_7066 hG hT aux_sym_8090 (hdb.trans h_step_37450)
  set b₂ := aux_sym_1727^[6] Γ b₁
  have hb₁₂ : b₁ ≤ b₂ := hG.aux_le_lem_1728 6 le_rfl
  have h₁ : b₁ ≤ K b := hG.aux_le_lem_8421 (k := 6) (l := 8) le_rfl (by norm_num)
  have h₂ : b₂ ≤ K b₁ := hG.aux_le_lem_8421 (k := 6) (l := 8) le_rfl (by norm_num)
  have hb₂ : b₂ ≤ K (K b) := h₂.trans (hK.1 h₁)
  have h₃ : K b₂ ≤ K^[3] b := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    exact hK.1 hb₂
  have h_step_2987 : K b₂ ≤ aux_sym_1727^[9] Γ b := by exact hG.aux_le_lem_2422 (k := 8) (n := 3) (by norm_num) h₃
  have h_step_19785 : 2 * W.aux_sym_7170 * m ≤ aux_sym_1727^[9] Γ b := by
    have h2 : (b₂ + 2) ^ 3 ≤ K b₂ := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hK.2 b₂)
    exact (aux_le_lem_9358 hW.aux_sym_7170 (hmb.trans (h_step_37450.trans hb₁₂))).trans (h2.trans h_step_2987)
  have aux_sym_3318 : ∀ n : ℕ, n ≤ aux_sym_1727^[9] Γ b → (n : ℝ) * (W.X ()).size ≤ W.J () := fun n hn => by
    rw [h_step_16585, h_step_39105]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) hsize).trans aux_sym_5952
  have := AuxNs1083.aux_lem_30370 hΓ hs (aux_sym_8090.mono hb₁₂) (hdb.trans (h_step_37450.trans hb₁₂)) hW hm
    (hmb.trans (h_step_37450.trans hb₁₂)) (aux_sym_3318 _ h_step_2987) (aux_sym_3318 _ h_step_19785)
  rwa [h_step_16585] at this

end aux_sym_5167.aux_sym_3096
