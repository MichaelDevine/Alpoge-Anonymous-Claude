module

public import Proofs.Measure.MeasureZmodLog9
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodLog24
public import Proofs.Measure.MeasureDistLog8
public import Proofs.Measure.MeasureDistLogDefs
public import Proofs.Measure.MeasurableMeasureIntegrableLe53
public import Proofs.Measure.MeasureFilterDistEq10
public import Proofs.Finset.NnrealFinsetCardEq5
public import Proofs.Measure.MeasureFilterDistEqZero3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3428

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

theorem log_le_lem_834 {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 3 ≤ Real.log S₁ := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have : Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
  rw [h3]; linarith

theorem log_le_lem_578 : Real.log 31622 ≤ 10.4 := by
  have h1 : Real.log 31622 ≤ Real.log (2 ^ 15) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1; linarith [Real.log_two_lt_d9]

theorem aux_le_lem_8691 {c z S₁ h_step_27043 θ : ℝ} (hcz : 1 ≤ c * z) (h_step_32146 : c * z ≤ S₁)
    (hS₁ : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ h_step_27043) (h_step_54337 : 0 ≤ θ) (hθ : θ ≤ 1) :
    100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / h_step_27043)) + 10 ≤
        1000 * √(c * z) * Real.log S₁ ∧
      100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / h_step_27043)) + 10 ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  have aux_sym_6035 : 0 < h_step_27043 := lt_of_lt_of_le (by positivity) hδ
  have aux_sym_7299 : 3 ≤ Real.log S₁ := log_le_lem_834 hS₁
  set L := Real.log S₁ with hL
  set t := √(c * z) with ht
  have aux_sym_799 : 1 ≤ t := by
    rw [ht, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hcz
  have aux_sym_9449 : 0 < t := by linarith
  have hs0 : √(2 * (c * z)) = √2 * t := by rw [ht, Real.sqrt_mul (by norm_num)]
  have h_step_49918 : √2 ≤ 1.5 := by
    calc √2 ≤ √(1.5 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 1.5 := Real.sqrt_sq (by norm_num)
  have h_step_40715 : 0 < √2 := by positivity
  have h_step_11388 : Real.log √2 ≤ 0.35 := by
    rw [Real.log_sqrt (by norm_num)]; have := Real.log_two_lt_d9; linarith
  have hu : √S₁ ^ 2 = S₁ := Real.sq_sqrt hS0.le
  have htu : t ≤ √S₁ := Real.sqrt_le_sqrt h_step_32146
  have h_step_15171 : Real.log t ≤ L / 2 := by
    calc Real.log t ≤ Real.log √S₁ := Real.log_le_log aux_sym_9449 htu
      _ = L / 2 := by rw [Real.log_sqrt hS0.le]
  have hinv : 1 / h_step_27043 ≤ S₁ := by
    rw [div_le_iff₀ aux_sym_6035]; rw [div_le_iff₀ hS0] at hδ; linarith
  have hB : 1 + Real.log (√(2 * (c * z)) / h_step_27043) ≤ 1.35 + 1.5 * L := by
    have h1 : √(2 * (c * z)) / h_step_27043 ≤ √2 * t * S₁ := by
      rw [hs0, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have h2 : Real.log (√(2 * (c * z)) / h_step_27043) ≤ Real.log (√2 * t * S₁) :=
      Real.log_le_log (by rw [hs0]; positivity) h1
    rw [Real.log_mul (by positivity) hS0.ne', Real.log_mul h_step_40715.ne' aux_sym_9449.ne'] at h2
    linarith
  have hK : 100 * (θ + 2) * √(2 * (c * z)) ≤ 450 * t := by
    rw [hs0]
    have : (θ + 2) * √2 ≤ 3 * 1.5 := mul_le_mul (by linarith) h_step_49918 h_step_40715.le (by norm_num)
    nlinarith
  have hK0 : 0 ≤ 100 * (θ + 2) * √(2 * (c * z)) := by positivity
  have h_step_7688 : 100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / h_step_27043)) + 10 ≤
      617.5 * t + 675 * t * L := by
    have e1 := mul_le_mul_of_nonneg_left hB hK0
    have e2 := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ 1.35 + 1.5 * L)
    nlinarith
  refine ⟨?_, ?_⟩
  · have : 0 ≤ t * (L - 3) := mul_nonneg aux_sym_9449.le (by linarith)
    nlinarith
  · set u := √S₁ with hu'
    have hu0 : 31622 ≤ u := by
      rw [hu']
      calc (31622 : ℝ) = √(31622 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √S₁ := Real.sqrt_le_sqrt (by linarith)
    have h_step_8996 : L = 2 * Real.log u := by
      rw [hL, hu', Real.log_sqrt hS0.le]; ring
    have h_step_12595 : Real.log u ≤ 9.4 + u / 31622 := by
      have h1 : Real.log u = Real.log 31622 + Real.log (u / 31622) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 31622)
      have h3 := log_le_lem_578
      linarith
    have h_step_14704 : 0 ≤ L := by linarith
    have e1 : 617.5 * t + 675 * t * L ≤ 617.5 * u + 675 * u * L := by
      have := mul_le_mul_of_nonneg_right htu h_step_14704
      nlinarith
    have e2 : 675 * u * L ≤ 1350 * u * (9.4 + u / 31622) := by
      rw [h_step_8996]; have := mul_le_mul_of_nonneg_left h_step_12595 (by linarith : (0 : ℝ) ≤ 1350 * u); nlinarith
    have aux_sym_7858 : 0 ≤ u * (0.4573 * u - 13307.5) := mul_nonneg (by linarith) (by linarith)
    have aux_sym_755 : S₁ = u ^ 2 := hu.symm
    nlinarith


variable {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem log_of_zmod_nnreal_lem_6 {S S₁ δ : ℝ} (hr : AuxStruct74 S S₁ δ) (θ : ℝ≥0) (h_step_37396 : (θ : ℝ) ≤ 1) {s : ℝ} (hs : 1 ≤ s)
    (hs₁ : s ≤ S₁) (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ s ^ 2) {y : AuxStruct302 w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 200 * s * (1 + Real.log (s / δ)) + 10 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : AuxNs243 y R D o) :
    AuxNs243 (aux_sym_7357.zmod_nnreal_aux θ q' y) (R + 200 * s * (1 + Real.log (s / δ)) + 10)
      (D + 20 * S₁ ^ 6 * Real.log S) (o + 30 * δ) := by
  have hθ : (θ : ℝ) ≤ S₁ := by linarith [hr.fld_2679]
  have hro : AuxNs1723.AuxNs1240 S S₁ δ := ⟨hr.fld_2679, hr.fld_780,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.fld_2679]) (by linarith [hr.fld_2679])) hr.fld_1423, hr.fld_2776, hr.aux_sym_7314⟩
  intro V hV
  obtain ⟨h1, h_step_950, hS, aux_sym_6035, hinv, aux_sym_2961, -⟩ := hro.aux_decl_217
  have hδ := hr.fld_1423
  have hδ1 := hr.fld_2776
  have aux_sym_5417 := hro.aux_sym_1586
  have h4 := hro.log_le_lem_295
  have hS₁ := hr.fld_2679
  have h_step_45126 := aux_lem_24513 (AuxNs1723.zmod_lem_5 (q := q) q') V hV
  have hV1 : AuxNs2909 fun o => (V o).1 := aux_lem_24513 aux_lem_22755 V hV
  have hV2 : AuxNs2909 fun o => (V o).2 := aux_lem_24513 aux_lem_22134 V hV
  have aux_sym_1386 := AuxNs1723.prod_le_lem_21 q
  have h_step_36723 := AuxNs1723.prod_le_lem_21 q'
  have hlq : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) =
      Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) := Real.log_mul (by positivity) (by positivity)
  have h_step_33329 : 0 ≤ Real.log (∏ α, (q α : ℝ)) := Real.log_nonneg aux_sym_1386
  have h_step_24669 : 0 ≤ Real.log (∏ α, (q' α : ℝ)) := Real.log_nonneg h_step_36723
  have aux_sym_1266 : Loc fun o => (V o).1 := hV.1.comp Prod.fst
  have hZ2 : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have h_step_37984 : H (fun o => (V o).1) ≤ s ^ 2 := by
    rw [AuxNs2909.H hV1, AuxNs1723.zmod_card_eq_lem_5]
    linarith
  have h_step_5967 : H (fun o => (V o).2) ≤ s ^ 2 := by
    rw [AuxNs2909.H hV2, AuxNs1723.zmod_card_eq_lem_5]
    linarith
  have aux_sym_8532 : Real.log (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) ≤ s ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, AuxNs1723.zmod_card_eq_lem_5, AuxNs1723.zmod_card_eq_lem_5]
    exact hH
  have h_step_20021 : 0 ≤ Real.log (s / δ) := Real.log_nonneg (by rw [le_div_iff₀ aux_sym_6035]; linarith)
  have h_step_54337 : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have h_step_53833 : 0 ≤ (θ : ℝ) * s := mul_nonneg h_step_54337 (by linarith)
  have h_step_12632 : 0 ≤ (θ : ℝ) * s * Real.log (s / δ) := mul_nonneg h_step_53833 h_step_20021
  have h_step_36291 : 0 ≤ s * Real.log (s / δ) := mul_nonneg (by linarith) h_step_20021
  have h_step_45155 : 0 ≤ (θ : ℝ) * δ := mul_nonneg h_step_54337 aux_sym_6035.le
  have h_step_31495 : (θ : ℝ) * s ≤ s := by nlinarith
  have h_step_43672 : (θ : ℝ) * s * Real.log (s / δ) ≤ s * Real.log (s / δ) := mul_le_mul_of_nonneg_right h_step_31495 h_step_20021
  have h_step_19108 : (θ : ℝ) * δ ≤ δ := by nlinarith
  have h2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have hη : 1 / (8 * S₁) ≤ δ / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := hδ
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h_step_21851 : δ / 8 ≤ 1 := by linarith
  have h_step_55228 : 1 / S ≤ δ / 8 := le_trans (one_div_le_one_div_of_le (by positivity) h_step_950) hη
  have aux_sym_10106 : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have h_step_6083 : ((2 : ℝ≥0) : ℝ) ≤ S₁ := by rw [h2]; linarith
  have hA1 := AuxNs1723.log_of_nnreal_lem_2 hro (h _ h_step_45126) hR (by linarith) θ hθ hZ2 hs hs₁ h_step_5967 h_step_55228 h_step_21851
  have hA2 := AuxNs1723.log_of_nnreal_lem_2 hro hA1 (by linarith) (by linarith) 2 h_step_6083 aux_sym_1266 hs hs₁ h_step_37984 h_step_55228 h_step_21851
  rw [h2] at hA2
  have aux_sym_5044 := AuxNs1723.log_of_nnreal_lem_2 hro hA2 (by linarith) (by linarith) 2 h_step_6083 hZ2 hs hs₁ h_step_5967 h_step_55228 h_step_21851
  rw [h2] at aux_sym_5044
  have hfix := (nnreal_aux 2 Prod.snd (nnreal_aux 2 Prod.fst (zmodNnrealDef_21 θ q' y))).fix V hV
  have aux_sym_9466 := AuxNs1723.log_of_nnreal_card_lem hro hη h_step_21851 hV hfix 2 h_step_6083 hs hs₁ aux_sym_8532 aux_sym_5044 (by rw [h2]; linarith) (by linarith)
  rw [h2] at aux_sym_9466
  have aux_sym_1810 := AuxNs1723.log_of_nnreal_lem_2 hro aux_sym_9466 (by linarith) (by linarith) θ hθ aux_sym_1266 hs hs₁ h_step_37984 h_step_55228 h_step_21851
  have h_step_26693 := (nnreal_aux θ Prod.fst (aux_sym_314 2 Prod.fst Prod.snd (zmodNnrealDef_21 θ q' y))).fix V hV
  have h_step_55556 := AuxNs1723.log_of_nnreal_card_lem hro hη h_step_21851 hV h_step_26693 θ hθ hs hs₁ aux_sym_8532 aux_sym_1810 (by linarith) (by linarith)
  exact AuxNs1686.aux_sym_49.mono _ h_step_55556 (by linarith) (by linarith) (by linarith)

theorem of_zmod_lem_107 {κ : Type} [Fintype κ] [DecidableEq κ] {m : κ → ℕ} [∀ k, NeZero (m k)]
    {X : aux_sym_1797 → ∀ k, ZMod (m k)} (hX : AuxNs2909 X) : AuxNs2970 fun k o => X o k := by
  refine ⟨fun k => (aux_sym_9833.of_zmod_lem_169 (X := fun k o => X o k) hX k).1, fun c => ?_⟩
  have h1 : aux_sym_297 (fun ω => ∀ k, X ω k = c k) = 1 / Fintype.card (∀ k, ZMod (m k)) := by
    rw [← hX.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ k, aux_sym_297 (fun ω => X ω k = c k) = 1 / (m k : ℝ) := by
    intro k
    rw [(aux_sym_9833.of_zmod_lem_169 (X := fun k o => X o k) hX k).2 (c k), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun k _ => h2 k, Fintype.card_pi]
  simp [ZMod.card]

theorem zmod_lem_83 (A : ∀ α, AuxStruct302 w (ZMod (q α))) (B : ∀ α, AuxStruct302 w (ZMod (q' α))) :
    aux_sym_7087 (aux_sym_254 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (aux_sym_1256.aux_lem_18682 _)
        (AuxStruct302.box (AuxStruct302.aux_decl_151 A) (AuxStruct302.aux_decl_151 B)))
      (AuxStruct302.aux_decl_151 fun s => Sum.rec (motive := fun s => AuxStruct302 w (ZMod (Sum.elim q q' s))) A B s) 0 := by
  intro X hX
  have h_step_6856 : ∀ s, AuxNs2909 fun o => X o s := fun s => aux_sym_9833.of_zmod_lem_169 (X := fun s o => X o s) hX s
  obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 (W := w.A.toAuxStruct53) (of_zmod_lem_107 hX)
    (x := fun s => (Sum.rec (motive := fun s => AuxStruct302 w (ZMod (Sum.elim q q' s))) A B s).Y fun o => X o s)
    (fun s => ⟨aux_lem_17726 ((Sum.rec (motive := fun s => AuxStruct302 w (ZMod (Sum.elim q q' s))) A B s).mean _ (h_step_6856 s)),
      (Sum.rec (motive := fun s => AuxStruct302 w (ZMod (Sum.elim q q' s))) A B s).fix _ (h_step_6856 s)⟩)
  have huniv : (Finset.univ : Finset (σ ⊕ σ)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  have key : (AuxStruct302.aux_decl_151 fun s => Sum.rec (motive := fun s => AuxStruct302 w (ZMod (Sum.elim q q' s))) A B s).Y X =
      (aux_sym_254 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (aux_sym_1256.aux_lem_18682 _)
        (AuxStruct302.box (AuxStruct302.aux_decl_151 A) (AuxStruct302.aux_decl_151 B))).Y X := by
    change aux_sym_4518 Finset.univ (fun s => (Sum.rec (motive := fun s => AuxStruct302 w (ZMod (Sum.elim q q' s))) A B s).Y
        fun o => X o s) =
      aux_sym_4518 Finset.univ (fun α => (A α).Y fun o => X o (Sum.inl α)) ⊞₂
        aux_sym_4518 Finset.univ (fun α => (B α).Y fun o => X o (Sum.inr α))
    rw [huniv, aux_sym_10020.AuxNs938.eq_of_finset_lem_148 h_step_11735 (Finset.disjoint_map_inl_map_inr _ _) (fun i _ => hmem i),
      aux_sym_10020.AuxNs938.eq_of_finset_lem_98 h_step_11735 _ (fun i _ => hmem (Function.Embedding.inl i)),
      aux_sym_10020.AuxNs938.eq_of_finset_lem_98 h_step_11735 _ (fun i _ => hmem (Function.Embedding.inr i))]
    rfl
  rw [← key, dist_self]

end aux_sym_10207.AuxNs3428
