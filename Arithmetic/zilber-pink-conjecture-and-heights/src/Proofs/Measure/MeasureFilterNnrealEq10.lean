module

public import Proofs.Measure.MeasurableMeasureMvpolyNonempty2
import Proofs.Measure.MeasureMvpolyMatrix37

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
  unfold aux_sym_7112
  rw [S.m.lift_inf Z Z' (S.aux_le_lem_2921.trans h),
    (AuxNs3110.of_matrix_lem_160 S.auxDef_140).u_inf, inf_inf_distrib_left]
theorem card_lem_4 : (Fintype.card (aux_sym_6119 S.p dep S.P.N) : ℝ) =
    (aux_sym_8060 (fun β : aux_sym_9450.aux_sym_384 dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card,
    Nat.card_congr (α := aux_sym_6119 S.p dep S.P.N)
      (Equiv.subtypeEquivRight fun _ => AuxNs3110.aux_lem_8533.symm)]

private theorem AuxStruct27.aux_sym_189 {S : AuxNs2746 dep} {t : aux_sym_9450.aux_sym_384 dep → ℕ} {C₀ : ℝ}
    (h : S.AuxStruct27 t C₀) : 0 ≤ C₀ := by
  nlinarith [(abs_nonneg _).trans h.mass, mul_pos S.ok.ε_pos S.ok.r_pos]

private theorem aux_sym_7344 {Z : S.Ω.Sub Unit} (h : S.X.AuxStruct4 S.P ≤ Z) :
    aux_sym_6360 (Z ⊓ S.X.M S.P) - aux_sym_6360 (S.X.AuxNs187 S.P) ≤ aux_sym_6360 (S.m.lift Z) ∧
      aux_sym_6360 (S.m.lift Z) ≤ aux_sym_6360 (Z ⊓ S.X.M S.P) - aux_sym_6360 (S.X.AuxNs187 S.P) + 2 * S.P.ε * S.X.aux_sym_7933 S.P := by
  have hK := inf_eq_right.2 (S.aux_le_lem_2921.trans h)
  have hε := S.ok.ε_pos.le
  have hr := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.aux_le_lem_3918] : (0 : ℝ) ≤ S.P.Δ)
    (Fintype.card (aux_sym_9450.aux_sym_384 dep)))
  refine ⟨hK ▸ S.m.fld_1967 Z, (hK ▸ S.m.aux_sym_5371 Z).trans ?_⟩
  nlinarith [mul_le_mul (by nlinarith [AuxNs3110.aux_le_lem_3439 S] : S.P.ε ^ 2 ≤ S.P.ε)
    S.card_le_lem_344 hr hε]

private theorem aux_eq_lem_4412 : S.X.aux_sym_7933 S.P = aux_sym_6360 (S.X.M S.P) - aux_sym_6360 (S.X.AuxStruct4 S.P) := by
  rw [AuxStruct92.aux_sym_7933, AuxStruct315.rel, inf_eq_right.2 S.aux_le_lem_3287]; rfl
end AuxNs2746

theorem aux_sym_134 (dep : ι → ℕ) (C₀ : ℝ) : AuxNs6098 dep fun S C => ∀ t, S.AuxStruct27 t C₀ →
    |Fintype.card (aux_sym_6119 S.p dep S.P.N) * aux_sym_6360 (S.aux_decl_164 t) - S.X.aux_sym_7933 S.P| ≤
      C * S.P.ε * S.X.aux_sym_7933 S.P := by
  obtain ⟨C, hC, count⟩ := AuxNs3110.measure_le_lem_2 dep
  refine ⟨2 * (C + (1 + C) * |C₀| + 10 * Fintype.card (aux_sym_9450.aux_sym_384 dep)), 1,
    by positivity, one_pos, fun S _ t ht => ?_⟩
  rw [S.card_lem_4, abs_of_nonneg ht.aux_sym_189]
  set V := volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N)
  set b := (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ)
  set g := aux_sym_6360 (S.aux_decl_164 t)
  have hg : 0 ≤ g := aux_eq_zero_lem_1398 (M := S.m.N) (ι := Unit) ▸ aux_sym_4351.monotone bot_le
  have hV : 0 ≤ V := measureReal_nonneg
  obtain ⟨n₁, n₂⟩ := count S
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.measure_card_le_lem_3
  have hε := S.ok.ε_pos; have := S.ok.r_pos; have h1 := AuxNs3110.aux_le_lem_3439 S
  have h0 : 0 ≤ b := Nat.cast_nonneg _
  have hC₀ := ht.aux_sym_189
  have e := mul_le_mul_of_nonneg_left (AuxNs3110.measure_le_lem_14 S) hε.le
  rw [abs_le]; constructor
  · nlinarith [mul_le_mul_of_nonneg_right n₁ hg, mul_le_mul_of_nonneg_left m₁ hV,
      mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C + C₀ + C * C₀ + 10 * b),
      (by positivity : 0 ≤ (C + C * C₀) * (S.P.ε * (S.P.r * V)))]
  · nlinarith [mul_le_mul_of_nonneg_right n₂ hg,
      mul_le_mul_of_nonneg_left m₂ (by positivity : 0 ≤ (1 + C * S.P.ε) * V),
      mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C * (C₀ * S.P.ε * S.P.r * V)),
      mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C + C₀ + C * C₀ + 10 * b)]

private theorem aux_le_lem_2089 (dep : ι → ℕ) (C₀ : ℝ) : AuxNs6098 dep fun S C => ∀ t, S.AuxStruct27 t C₀ →
    aux_sym_6360 (⊤ : S.m.N.Sub Unit) - aux_sym_6360 (((S.aux_decl_164 t).pow _).matrixDef_198 S.auxDef_140 ⊔ S.m.lift (S.X.AuxStruct4 S.P) :
      S.m.N.Sub Unit) ≤ C * S.P.ε * S.X.aux_sym_7933 S.P := by
  obtain ⟨C, hC, count⟩ := AuxNs3110.measure_card_le_lem_6 dep
  refine ⟨2 * (C + 2 * |C₀| + 10 * Fintype.card (aux_sym_9450.aux_sym_384 dep)) + 2, 1,
    by positivity, one_pos, fun S _ t ht => ?_⟩
  rw [abs_of_nonneg ht.aux_sym_189]
  obtain ⟨V', c₁, c₂, c₃, c₄⟩ := count S
  set V := volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N)
  set b := (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ)
  have hk : aux_sym_6360 (S.aux_decl_164 t ⊓ S.aux_decl_255) ≤ aux_sym_6360 (S.aux_decl_164 t) := aux_sym_4351.monotone inf_le_left
  have aux_sym_4418 := AuxNs3110.card_le_lem_433 S t ht.high
  have top := (S.aux_sym_7344 (le_top : S.X.AuxStruct4 S.P ≤ ⊤)).2
  have low := (S.aux_sym_7344 le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.aux_le_lem_3287] at low
  obtain ⟨m₁, -⟩ := abs_le.1 ht.mass
  obtain ⟨-, l₂⟩ := abs_le.1 S.measure_card_le_lem_3
  have hε := S.ok.ε_pos; have := S.ok.r_pos; have hC₀ := ht.aux_sym_189
  have h0 : 0 ≤ b := Nat.cast_nonneg _
  have e := mul_le_mul_of_nonneg_left (AuxNs3110.measure_le_lem_14 S) hε.le
  nlinarith [S.aux_eq_lem_4412, ht.ker, mul_le_mul_of_nonneg_right c₁ (sub_nonneg.2 hk),
    mul_le_mul_of_nonneg_left c₄ S.ok.r_pos.le,
    mul_le_mul_of_nonneg_left c₃ (by positivity : 0 ≤ C₀ * S.P.ε * S.P.r),
    mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C + 2 * C₀ + 10 * b),
    mul_le_mul_of_nonneg_left (show S.P.r - 2 * (C₀ * S.P.ε * S.P.r) ≤
      S.prodDef_64 * (aux_sym_6360 (S.aux_decl_164 t) - aux_sym_6360 (S.aux_decl_164 t ⊓ S.aux_decl_255)) by linarith [ht.ker]) c₂]

theorem aux_le_lem_9133 (dep : ι → ℕ) (C₀ : ℝ) : AuxNs6098 dep fun S C => ∀ t, S.AuxStruct27 t C₀ → ∀ Z,
    S.X.AuxStruct4 S.P ≤ Z → Z ≤ S.X.M S.P →
    |aux_sym_6360 (S.aux_sym_7112 t Z) - (aux_sym_6360 Z - aux_sym_6360 (S.X.AuxStruct4 S.P))| ≤ C * S.P.ε * S.X.aux_sym_7933 S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, tot⟩ := aux_sym_134 dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, h_step_39954⟩ := aux_le_lem_2089 dep C₀
  refine ⟨C₁ + C₂ + 2, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂, fun S hε t ht Z hO hM => ?_⟩
  have aux_sym_8974 := AuxNs3110.eq_of_matrix_lem_276 S.auxDef_140 ((S.aux_decl_164 t).pow _) (S.m.lift Z)
  rw [aux_lem_27474] at aux_sym_8974
  have mono : aux_sym_6360 (((S.aux_decl_164 t).pow _).matrixDef_198 S.auxDef_140 ⊔ S.m.lift (S.X.AuxStruct4 S.P) : S.m.N.Sub Unit) ≤
      aux_sym_6360 (((S.aux_decl_164 t).pow _).matrixDef_198 S.auxDef_140 ⊔ S.m.lift Z : S.m.N.Sub Unit) :=
    aux_sym_4351.monotone (sup_le_sup_left (S.m.mono hO) _)
  have up := aux_sym_4351.monotone
    (le_top : (((S.aux_decl_164 t).pow _).matrixDef_198 S.auxDef_140 ⊔ S.m.lift Z : S.m.N.Sub Unit) ≤ ⊤)
  have top := S.aux_sym_7344 (le_top : S.X.AuxStruct4 S.P ≤ ⊤)
  have z := S.aux_sym_7344 hO
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 hM] at z
  have t₁ := abs_le.1 (tot S (hε.trans (min_le_left _ _)) t ht)
  have c := h_step_39954 S (hε.trans (min_le_right _ _)) t ht
  have := S.ok.ε_pos; have := S.aux_lt_lem_442
  rw [abs_le, AuxNs2746.aux_sym_7112]; constructor <;> nlinarith [S.aux_eq_lem_4412, top.1, top.2, z.1, z.2]

end aux_sym_4249.AuxNs4096.AuxNs5507
