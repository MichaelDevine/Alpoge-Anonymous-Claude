import Proofs.Measure.MeasureFinrankFilter
import Proofs.Measure.MeasurableMeasureFinset
import Proofs.Matrix.MatrixEnnrealEqZero
import Proofs.Measure.MeasureMvpolyMatrix10

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_5792
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26

namespace MeasureFilterNs30
open aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs5547
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
variable (S : AuxNs2746 dep)

theorem aux_le_lem_6618 {t t' : aux_sym_9450.aux_sym_384 dep → ℕ} (ht : t ∈ aux_decl_89 (aux_sym_5647 S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ aux_decl_89 (aux_sym_5647 S) (3 * S.P.Δ) S.P.Δ) : aux_sym_6360 (S.aux_decl_164 t) - aux_sym_6360 (S.aux_decl_164 t ⊓ S.aux_decl_255) ≤ aux_sym_6360 (S.aux_decl_164 t') := by
  rw [aux_iff_lem_15 (aux_le_lem_7990 S)] at ht ht'
  have pos : ∀ β, 0 < aux_sym_5647 S β := fun β => one_pos.trans_le (aux_le_lem_7990 S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.aux_le_lem_5037 t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.aux_sym_9563 * aux_sym_5647 S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, aux_le_lem_4334 S, S.aux_le_lem_3918, show S.P.N ≤ S.aux_sym_9563 from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.aux_sym_9563 := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift

theorem sum_eq_lem_120 (a : ℝ) :
    ∑ t ∈ aux_decl_89 (aux_sym_5647 S) a S.P.Δ, aux_sym_6360 (S.aux_decl_164 t) = aux_sym_6360 (S.m.a.G.aux_sym_60 (auxDef_1928 S a)) := by
  simpa only [top_inf_eq] using (sum_eq_lem_394 (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

theorem card_sum_le_lem_16 : ∑ t ∈ aux_decl_89 (aux_sym_5647 S) (2 * S.P.Δ) S.P.Δ, aux_sym_6360 (S.aux_decl_164 t ⊓ S.aux_decl_255) ≤
    5 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep)) := by
  simp only [inf_comm _ S.aux_decl_255]
  rw [← sum_eq_lem_394 S.aux_lem_20659]
  refine le_trans (aux_le_lem_1915 (inf_le_inf_left _ (S.m.a.G.aux_le_lem_365 ?_))) S.kernel
  intro d hd _ β
  linarith [(aux_le_lem_9879 hd β).2, aux_le_lem_4334 S, S.aux_le_lem_3918, show S.P.N ≤ S.aux_sym_9563 from Nat.le_ceil _]

theorem card_le_lem_393 {a : ℝ} (ha : 0 ≤ a) : (aux_decl_89 (aux_sym_5647 S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε) * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.prodDef_64 := by
  refine (card_le_lem_418 (aux_le_lem_7990 S) ha (by linarith [S.aux_le_lem_3918])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (aux_le_lem_33 (by linarith [S.aux_le_lem_3918]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.aux_sym_7269]) (by linarith [aux_le_lem_85 S, card_le_lem_135 S, S.ok.ε_pos])) S.aux_lt_lem_1261.le

theorem card_le_lem_310 {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε) * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.prodDef_64 ≤
      (aux_decl_89 (aux_sym_5647 S) a S.P.Δ).card := by
  refine le_trans ?_ (card_prod_le_lem_3 (aux_le_lem_7990 S) ha (by linarith [S.aux_le_lem_3918]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (aux_le_lem_7047 _ (by linarith [S.aux_le_lem_3918]) (by linarith [aux_sym_4997 S])
    (by linarith [S.ok.aux_sym_7269])) S.aux_lt_lem_1261.le

theorem le_of_card_lem_13 {η : ℝ} (hη : η = (13 * Fintype.card (aux_sym_9450.aux_sym_384 dep) + 1) * S.P.ε) :
    ∃ t ∈ aux_decl_89 (aux_sym_5647 S) (2 * S.P.Δ) S.P.Δ, |aux_sym_6360 (S.aux_decl_164 t) - S.P.r / S.prodDef_64| ≤ 5 * η * (S.P.r / S.prodDef_64) ∧
      aux_sym_6360 (S.aux_decl_164 t ⊓ S.aux_decl_255) ≤ 5 * η * (S.P.r / S.prodDef_64) := by
  have hΔ := S.aux_le_lem_3918
  have hN := aux_le_lem_4334 S
  have hb := aux_le_lem_85 S
  have hb₀ := card_le_lem_135 S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.prodDef_64 := mul_pos (pow_pos (by linarith) _) S.aux_lt_lem_1261
  have total : S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.prodDef_64 * (S.P.r / S.prodDef_64) =
      S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep) := by field_simp [S.aux_lt_lem_1261.ne']
  have up : 1 + 2 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.prodDef_64) ≤ (aux_decl_89 (aux_sym_5647 S) a S.P.Δ).card :=
    fun a ha => by linarith [card_le_lem_310 S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine aux_sym_3478 (T₂ := aux_decl_89 (aux_sym_5647 S) (3 * S.P.Δ) S.P.Δ) (m := fun t => aux_sym_6360 (S.aux_decl_164 t))
    (k := fun t => aux_sym_6360 (S.aux_decl_164 t ⊓ S.aux_decl_255)) hV (div_pos S.ok.r_pos S.aux_lt_lem_1261) (by linarith) (by linarith) hε
    (by linarith) (fun _ => aux_le_lem_9167 _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => aux_le_lem_6618 S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [card_le_lem_393 S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, sum_eq_lem_120, hη]
    exact card_le_lem_346 le_rfl (by linarith)
  · rw [total, sum_eq_lem_120, hη]
    exact card_le_lem_151 (by linarith) (by linarith)
  · rw [total]
    refine (card_sum_le_lem_16 S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end MeasureFilterNs30

theorem aux_lem_18630 : auxDef_9758 := by
  intro ι _ _ dep S _
  show ∃ t, S.AuxStruct27 t (5 * (13 * (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) + 1))
  obtain ⟨t, ht, mass, ker⟩ := MeasureFilterNs30.le_of_card_lem_13 S rfl
  rw [AuxNs5547.aux_iff_lem_15 (AuxNs5547.aux_le_lem_7990 S)] at ht
  have back : S.prodDef_64 * (S.P.r / S.prodDef_64) = S.P.r := mul_div_cancel₀ _ S.aux_lt_lem_1261.ne'
  have bound : S.prodDef_64 * (5 * ((13 * Fintype.card (aux_sym_9450.aux_sym_384 dep) + 1) * S.P.ε) * (S.P.r / S.prodDef_64)) =
      5 * (13 * Fintype.card (aux_sym_9450.aux_sym_384 dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.aux_lt_lem_1261, back]
    exact mul_le_mul_of_nonneg_left mass S.aux_lt_lem_1261.le
  · exact (mul_le_mul_of_nonneg_left ker S.aux_lt_lem_1261.le).trans_eq bound

section AuxNs5395
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem aux_le_lem_4462 {S : AuxNs2746 dep} {t : aux_sym_9450.aux_sym_384 dep → ℕ} {C₀ : ℝ} (h : S.AuxStruct27 t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos

theorem aux_le_lem_4560 (S : AuxNs2746 dep) {Z : S.Ω.Sub Unit} (h : S.X.AuxStruct4 S.P ≤ Z) :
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

theorem aux_eq_lem_5451 (S : AuxNs2746 dep) : S.X.aux_sym_7933 S.P = aux_sym_6360 (S.X.M S.P) - aux_sym_6360 (S.X.AuxStruct4 S.P) := by
  rw [AuxStruct92.aux_sym_7933, AuxStruct315.rel, inf_eq_right.2 S.aux_le_lem_3287]
  rfl
end AuxNs5395

theorem aux_lem_31448 : auxDef_13453 := by
  intro aux_sym_4283 ι _ _ dep C₀ S _ t ht
  have count := aux_sym_4283 dep
  have hC : 0 ≤ aux_sym_10311 (Fintype.card (aux_sym_9450.aux_sym_384 dep)) := by unfold aux_sym_10311 aux_sym_3048; positivity
  show |Fintype.card (aux_sym_6119 S.p dep S.P.N) * aux_sym_6360 (S.aux_decl_164 t) - S.X.aux_sym_7933 S.P| ≤
    2 * (aux_sym_10311 (Fintype.card (aux_sym_9450.aux_sym_384 dep)) + (1 + aux_sym_10311 (Fintype.card (aux_sym_9450.aux_sym_384 dep))) * |C₀| +
      10 * Fintype.card (aux_sym_9450.aux_sym_384 dep)) * S.P.ε * S.X.aux_sym_7933 S.P
  generalize aux_sym_10311 (Fintype.card (aux_sym_9450.aux_sym_384 dep)) = C at hC count ⊢
  obtain ⟨low, up⟩ := count S
  have hC₀ := aux_le_lem_4462 ht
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

theorem aux_lem_23184 : auxDef_6150 := by
  intro aux_sym_4283 ι _ _ dep C₀ S _ t ht
  have count := aux_sym_4283 dep
  have hC : 0 ≤ auxDef_8745 (Fintype.card (aux_sym_9450.aux_sym_384 dep)) := by unfold auxDef_8745 aux_sym_3048; positivity
  show aux_sym_6360 (⊤ : S.m.N.Sub Unit) - aux_sym_6360 (((S.aux_decl_164 t).pow _).matrixDef_198 S.auxDef_140 ⊔ S.m.lift (S.X.AuxStruct4 S.P) : S.m.N.Sub Unit) ≤
    (2 * (auxDef_8745 (Fintype.card (aux_sym_9450.aux_sym_384 dep)) + 2 * |C₀| + 10 * Fintype.card (aux_sym_9450.aux_sym_384 dep)) + 2) *
      S.P.ε * S.X.aux_sym_7933 S.P
  generalize auxDef_8745 (Fintype.card (aux_sym_9450.aux_sym_384 dep)) = C at hC count ⊢
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := aux_le_lem_4462 ht
  have image := AuxNs3110.card_le_lem_433 S t ht.high
  have top := (aux_le_lem_4560 S (le_top (a := S.X.AuxStruct4 S.P))).2
  have aux_sym_1010 := (aux_le_lem_4560 S le_rfl).1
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
  linarith [aux_eq_lem_5451 S]

theorem aux_lem_15323 : auxDef_498 := by
  intro tot h_step_39954 ι _ _ dep C₀ S hS t ht Z hO hM
  have hC₂ : 0 ≤ auxDef_8550 (aux_sym_5 dep) C₀ := by unfold auxDef_8550 auxDef_8745 aux_sym_3048; positivity
  show |aux_sym_6360 (S.aux_sym_7112 t Z) - (aux_sym_6360 Z - aux_sym_6360 (S.X.AuxStruct4 S.P))| ≤ (auxDef_7220 (aux_sym_5 dep) C₀ + auxDef_8550 (aux_sym_5 dep) C₀ + 2) * S.P.ε * S.X.aux_sym_7933 S.P
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot dep C₀ S hS t ht)
  have aux_sym_10411 := h_step_39954 dep C₀ S hS t ht
  have aux_sym_8974 := AuxNs3110.eq_of_matrix_lem_276 S.auxDef_140 ((S.aux_decl_164 t).pow _) (S.m.lift Z)
  have below := aux_sym_4351.monotone (sup_le_sup_left (S.m.mono hO) (((S.aux_decl_164 t).pow _).matrixDef_198 S.auxDef_140))
  have above := aux_sym_4351.monotone (le_top (a := ((S.aux_decl_164 t).pow _).matrixDef_198 S.auxDef_140 ⊔ S.m.lift Z))
  obtain ⟨u₁, aux_sym_2424⟩ := aux_le_lem_4560 S (le_top (a := S.X.AuxStruct4 S.P))
  obtain ⟨z₁, z₂⟩ := aux_le_lem_4560 S hO
  rw [S.m.lift_top, top_inf_eq] at u₁ aux_sym_2424
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [aux_lem_27474] at aux_sym_8974
  have pos : 0 ≤ auxDef_8550 (aux_sym_5 dep) C₀ * S.P.ε * S.X.aux_sym_7933 S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.aux_lt_lem_442.le
  rw [AuxNs2746.aux_sym_7112, abs_le]
  constructor <;> linarith [aux_eq_lem_5451 S]

end aux_sym_5167.E.aux_sym_5792
