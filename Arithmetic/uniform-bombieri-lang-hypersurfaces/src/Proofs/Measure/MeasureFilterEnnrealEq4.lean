module

public import Proofs.Measure.MeasurableMeasureMvpolyNonempty
import Proofs.Measure.MeasureMvpolyMatrix10

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace AuxNs2746
variable (S : AuxNs2746 dep) (t : aux_sym_9450.aux_sym_384 dep → ℕ)
theorem aux_eq_lem_15721 (Z : S.Ω.Sub Unit) {Z' : S.Ω.Sub Unit} (h : S.X.AuxStruct4 S.P ≤ Z') :
    S.aux_sym_7112 t (Z ⊓ Z') = S.aux_sym_7112 t Z ⊓ S.aux_sym_7112 t Z' := by
  rw [aux_sym_7112, S.m.lift_inf Z Z' (S.aux_le_lem_2921.trans h), (AuxNs3110.of_matrix_lem_160 S.auxDef_140).u_inf, inf_inf_distrib_left]
  rfl
theorem card_lem_4 : (Fintype.card (aux_sym_6119 S.p dep S.P.N) : ℝ) =
    (aux_sym_8060 (fun β : aux_sym_9450.aux_sym_384 dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun _ => AuxNs3110.aux_lem_8533.symm))

private theorem AuxStruct27.aux_sym_189 {S : AuxNs2746 dep} {t : aux_sym_9450.aux_sym_384 dep → ℕ} {C₀ : ℝ} (h : S.AuxStruct27 t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos

private theorem aux_sym_7344 {Z : S.Ω.Sub Unit} (h : S.X.AuxStruct4 S.P ≤ Z) :
    aux_sym_6360 (Z ⊓ S.X.M S.P) - aux_sym_6360 (S.X.AuxNs187 S.P) ≤ aux_sym_6360 (S.m.lift Z) ∧
      aux_sym_6360 (S.m.lift Z) ≤ aux_sym_6360 (Z ⊓ S.X.M S.P) - aux_sym_6360 (S.X.AuxNs187 S.P) + 2 * S.P.ε * S.X.aux_sym_7933 S.P := by
  have lower := S.m.fld_1967 Z
  have upper := S.m.aux_sym_5371 Z
  rw [inf_eq_right.2 (S.aux_le_lem_2921.trans h)] at lower upper
  have hε := S.ok.ε_pos
  have err : S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep)) ≤ S.P.ε * (2 * S.X.aux_sym_7933 S.P) :=
    mul_le_mul (by nlinarith [AuxNs3110.aux_le_lem_3439 S]) S.card_le_lem_344
      (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.aux_le_lem_3918]) _)) hε.le
  exact ⟨lower, by linarith⟩

private theorem aux_eq_lem_4412 : S.X.aux_sym_7933 S.P = aux_sym_6360 (S.X.M S.P) - aux_sym_6360 (S.X.AuxStruct4 S.P) := by
  rw [AuxStruct92.aux_sym_7933, AuxStruct315.rel, inf_eq_right.2 S.aux_le_lem_3287]
  rfl
end AuxNs2746

theorem aux_sym_134 (dep : ι → ℕ) (C₀ : ℝ) : AuxNs6098 dep fun S C => ∀ t, S.AuxStruct27 t C₀ →
    |Fintype.card (aux_sym_6119 S.p dep S.P.N) * aux_sym_6360 (S.aux_decl_164 t) - S.X.aux_sym_7933 S.P| ≤ C * S.P.ε * S.X.aux_sym_7933 S.P := by
  obtain ⟨C, hC, count⟩ := AuxNs3110.measure_le_lem_2 dep
  refine ⟨2 * (C + (1 + C) * |C₀| + 10 * Fintype.card (aux_sym_9450.aux_sym_384 dep)), 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨low, up⟩ := count S
  have hC₀ := ht.aux_sym_189
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.measure_card_le_lem_3
  have h_step_51795 := AuxNs3110.measure_le_lem_14 S
  have hε := S.ok.ε_pos
  have hε₁ := AuxNs3110.aux_le_lem_3439 S
  have hr := S.ok.r_pos
  have hm : 0 ≤ aux_sym_6360 (S.aux_decl_164 t) := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hC₀, S.card_lem_4]
  set V := volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N)
  have hV : 0 ≤ V := measureReal_nonneg
  set E := S.P.ε * (S.P.r * V) with hE
  have h_step_4308 : 0 ≤ E := by positivity
  have lower : S.P.r * V - C₀ * E ≤ V * (S.prodDef_64 * aux_sym_6360 (S.aux_decl_164 t)) := by
    nlinarith [mul_le_mul_of_nonneg_left m₁ hV]
  have upper : (1 + C * S.P.ε) * (V * (S.prodDef_64 * aux_sym_6360 (S.aux_decl_164 t))) ≤ S.P.r * V + (C + (1 + C) * C₀) * E := by
    have h₁ : V * (S.prodDef_64 * aux_sym_6360 (S.aux_decl_164 t)) ≤ S.P.r * V + C₀ * E := by nlinarith [mul_le_mul_of_nonneg_left m₂ hV]
    have h₂ : C * C₀ * E * S.P.ε ≤ C * C₀ * E := mul_le_of_le_one_right (by positivity) hε₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + C * S.P.ε by positivity)]
  have scale : (C + (1 + C) * C₀ + 10 * Fintype.card (aux_sym_9450.aux_sym_384 dep)) * E ≤
      (C + (1 + C) * C₀ + 10 * Fintype.card (aux_sym_9450.aux_sym_384 dep)) * (S.P.ε * (2 * S.X.aux_sym_7933 S.P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_51795 hε.le) (by positivity)
  have hCE : 0 ≤ (C + C * C₀) * E := by positivity
  have aux_sym_10273 := mul_le_mul_of_nonneg_right low hm
  have up' := mul_le_mul_of_nonneg_right up hm
  rw [abs_le]
  constructor <;> linarith

private theorem aux_le_lem_2089 (dep : ι → ℕ) (C₀ : ℝ) : AuxNs6098 dep fun S C => ∀ t, S.AuxStruct27 t C₀ →
    aux_sym_6360 (⊤ : S.m.N.Sub Unit) - aux_sym_6360 (((S.aux_decl_164 t).pow _).matrixDef_198 S.auxDef_140 ⊔ S.m.lift (S.X.AuxStruct4 S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.aux_sym_7933 S.P := by
  obtain ⟨C, hC, count⟩ := AuxNs3110.measure_card_le_lem_6 dep
  refine ⟨2 * (C + 2 * |C₀| + 10 * Fintype.card (aux_sym_9450.aux_sym_384 dep)) + 2, 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := ht.aux_sym_189
  have image := AuxNs3110.card_le_lem_433 S t ht.high
  have top := (S.aux_sym_7344 (le_top (a := S.X.AuxStruct4 S.P))).2
  have aux_sym_1010 := (S.aux_sym_7344 le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.aux_le_lem_3287] at aux_sym_1010
  have l₂ := (abs_le.1 S.measure_card_le_lem_3).2
  have h_step_51795 := AuxNs3110.measure_le_lem_14 S
  have hε := S.ok.ε_pos
  have hr := S.ok.r_pos
  have aux_sym_1068 : 0 ≤ aux_sym_6360 (S.aux_decl_164 t) - aux_sym_6360 (S.aux_decl_164 t ⊓ S.aux_decl_255) := sub_nonneg.2 (aux_sym_4351.monotone inf_le_left)
  have mk : S.P.r - 2 * C₀ * S.P.ε * S.P.r ≤ S.prodDef_64 * (aux_sym_6360 (S.aux_decl_164 t) - aux_sym_6360 (S.aux_decl_164 t ⊓ S.aux_decl_255)) := by
    linarith [(abs_le.1 ht.mass).1, ht.ker]
  rw [abs_of_nonneg hC₀]
  set V := volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N)
  have h₁ := mul_le_mul_of_nonneg_right low aux_sym_1068
  have h₂ := mul_le_mul_of_nonneg_left mk hV'
  have h₃ := mul_le_mul_of_nonneg_left V₂ hr.le
  have h₄ := mul_le_mul_of_nonneg_left V₁ (show 0 ≤ 2 * C₀ * S.P.ε * S.P.r by positivity)
  have scale : (C + 2 * C₀ + 10 * Fintype.card (aux_sym_9450.aux_sym_384 dep)) * (S.P.ε * (S.P.r * V)) ≤
      (C + 2 * C₀ + 10 * Fintype.card (aux_sym_9450.aux_sym_384 dep)) * (S.P.ε * (2 * S.X.aux_sym_7933 S.P)) := by gcongr
  linarith [S.aux_eq_lem_4412]

theorem aux_le_lem_9133 (dep : ι → ℕ) (C₀ : ℝ) : AuxNs6098 dep fun S C => ∀ t, S.AuxStruct27 t C₀ → ∀ Z, S.X.AuxStruct4 S.P ≤ Z → Z ≤ S.X.M S.P →
    |aux_sym_6360 (S.aux_sym_7112 t Z) - (aux_sym_6360 Z - aux_sym_6360 (S.X.AuxStruct4 S.P))| ≤ C * S.P.ε * S.X.aux_sym_7933 S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, tot⟩ := aux_sym_134 dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, h_step_39954⟩ := aux_le_lem_2089 dep C₀
  refine ⟨C₁ + C₂ + 2, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂, fun S hS t ht Z hO hM => ?_⟩
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot S (hS.trans (min_le_left ..)) t ht)
  have aux_sym_10411 := h_step_39954 S (hS.trans (min_le_right ..)) t ht
  have aux_sym_8974 := AuxNs3110.eq_of_matrix_lem_276 S.auxDef_140 ((S.aux_decl_164 t).pow _) (S.m.lift Z)
  have below := aux_sym_4351.monotone (sup_le_sup_left (S.m.mono hO) (((S.aux_decl_164 t).pow _).matrixDef_198 S.auxDef_140))
  have above := aux_sym_4351.monotone (le_top (a := ((S.aux_decl_164 t).pow _).matrixDef_198 S.auxDef_140 ⊔ S.m.lift Z))
  obtain ⟨u₁, aux_sym_2424⟩ := S.aux_sym_7344 (le_top (a := S.X.AuxStruct4 S.P))
  obtain ⟨z₁, z₂⟩ := S.aux_sym_7344 hO
  rw [S.m.lift_top, top_inf_eq] at u₁ aux_sym_2424
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [aux_lem_27474] at aux_sym_8974
  have pos : 0 ≤ C₂ * S.P.ε * S.X.aux_sym_7933 S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.aux_lt_lem_442.le
  rw [AuxNs2746.aux_sym_7112, abs_le]
  constructor <;> linarith [S.aux_eq_lem_4412]

end aux_sym_4249.AuxNs4096.AuxNs5507
