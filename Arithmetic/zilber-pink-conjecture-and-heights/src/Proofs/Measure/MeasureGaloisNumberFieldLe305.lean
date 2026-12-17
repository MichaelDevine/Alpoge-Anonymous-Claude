module
public import Proofs.Galois.GaloisNumberFieldAlgHomEqZero9
public import Proofs.Galois.GaloisNumberFieldAlgHomLe58
public import Proofs.Measure.MeasureGaloisNumberFieldLe418
public import Proofs.Measure.MeasureGaloisNumberFieldLe325
public import Proofs.Measure.MeasurableMeasureIntegrableEq59
public import Proofs.Measure.MeasurableMeasureFinsetLe2
public import Proofs.Measure.MeasurePrimeFilterLe15
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Metric.DistNnrealFinsetEq15
public import Proofs.Galois.GaloisNumberFieldDistEq17

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L) {sc : AuxStruct286} {β : L ≃ₐ[ℚ] L}
  {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem dist_sum_le_lem_4 {K : Type} [Field K] {W : AuxStruct53 K} {ι : Type} (l : List ι) (u v : ι → W.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem dist_le_lem_145 {K : Type} [Field K] {W : AuxStruct53 K} {ι : Type} (s : Finset ι) (u v : ι → W.M.F) :
    dist (aux_sym_4518 s u) (aux_sym_4518 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  exact dist_sum_le_lem_4 _ _ _

private theorem sum_le_lem_307 {K : Type} [Field K] {W : AuxStruct53 K} {ι : Type} (l : List ι) (z : W.M.F)
    (u : ι → W.M.F) : (l.map fun i => aux_sym_6129 z (u i)).sum ≤ aux_sym_6129 z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (add_le_add le_rfl ih).trans (aux_lem_27896 _ _ _)

private theorem sum_le_of_finset_lem_48 {K : Type} [Field K] {W : AuxStruct53 K} {ι : Type} (s : Finset ι) (u : ι → W.M.F)
    (z : W.M.F) : ∑ i ∈ s, aux_sym_6129 (u i) z ≤ aux_sym_6129 (aux_sym_4518 s u) z := by
  rw [aux_sym_876]
  simp_rw [aux_sym_876 (u _) z]
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  exact sum_le_lem_307 _ _ _

private theorem aux_le_lem_6964 {m : ℕ} (X X' : aux_sym_1797 → aux_sym_8728 w.D m) :
    aux_sym_297 (fun o => w.algHomDef_175 β X o ≠ w.algHomDef_175 β X' o) ≤ aux_sym_297 (fun o => X o ≠ X' o) :=
  aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 fun o h heq => h (by simp only [AuxNs1686.algHomDef_175]; rw [heq])

private theorem aux_lem_12466 {K : Type} [Field K] {W : AuxStruct53 K} {Γ : Type} (Z : aux_sym_1797 → Γ) : aux_sym_34 Z (0 : W.M.F) :=
  fun g _ => aux_sym_9332 g

theorem AuxNs1686.dist_card_le_of_log_lem {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc β (q α) (a α)) (hc : w.aux_sym_9065 ≤ sc.T)
    (X X' : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) {Δ : σ → Type} [∀ α, Fintype (Δ α)] (W : ∀ α, aux_sym_1797 → Δ α)
    (hΔ : ∀ α, Real.log (Fintype.card (Δ α)) ≤ sc.T) (hU : AuxNs2909 fun o α => (X α o, W α o))
    (hX' : ∀ α, AuxNs2909 (X' α)) (κ : ∀ α, Δ α → 𝓞 L) {τ₀ : ℝ} (h_step_13602 : τ₀ ≤ 1 / 4)
    (hκ : ∀ α d, (Fintype.card w.D : ℝ) * finsetDef_86 (w.aux_decl_33 β) (κ α d) ≤ τ₀ * q α)
    (hpr : ∀ α, aux_sym_297 (fun o => X' α o ≠ w.auxDef_6287 β (X α) (fun o => κ α (W α o)) o) ≤ τ₀) :
    dist (w.nnrealFinsetDef J X' ⊞₂ aux_sym_9505 w.W (fun o α => W α o)) (w.nnrealFinsetDef J X ⊞₂ aux_sym_9505 w.W (fun o α => W α o)) ≤
      Fintype.card σ * (70 * sc.e + 40 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T) := by
  obtain ⟨hV1, h_step_51990⟩ := aux_iff_lem_1763.1 hU
  have h_step_45997 : ∀ α, AuxNs2909 (X α) := fun α => (aux_sym_3104.1 (hV1 α)).1
  have h_step_29740 : ∀ α, AuxNs2909 (W α) := fun α => (aux_sym_3104.1 (hV1 α)).2.1
  have h_step_16836 : ∀ α, Indep (X α) (W α) := fun α => (aux_sym_3104.1 (hV1 α)).2.2
  have h_step_28991 : ∀ α, AuxNs2909 (w.auxDef_6287 β (X α) (fun o => κ α (W α o))) := fun α =>
    (Indep.aux_sym_4519 (h_step_45997 α) (h_step_16836 α) fun d => Equiv.addRight (zmodDef_268 (w.aux_decl_33 β) (q α) (κ α d))).1
  have hΦ : 0 ≤ aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by unfold aux_sym_2300; positivity
  have h_step_39144 : AuxNs2970 W := aux_lem_30452 h_step_51990 fun α => Prod.snd
  have h_step_5656 : aux_sym_9505 w.W (fun o α => W α o) = aux_sym_4518 Finset.univ fun α => aux_sym_9505 w.W (W α) := by
    have h := sum_eq_lem_546 w.W ⟨(2 : L), two_ne_zero, by norm_num⟩ h_step_39144 (fun α => (h_step_29740 α).1)
      (e := id) Function.injective_id
    refine h.trans ?_
    unfold aux_sym_4646
    refine aux_eq_lem_11186 fun α _ => ?_
    simp [Finset.sum_apply, Pi.single_apply]
  have hF : ∀ α, AuxNs3846 (aux_sym_9505 w.W (W α)) ∧ aux_sym_34 (fun o => (X α o, W α o)) (aux_sym_9505 w.W (W α)) := fun α =>
    ⟨aux_lem_13361 (h_step_29740 α).1, (aux_sym_9660 (h_step_29740 α).1).mono fun o o' h => congrArg Prod.snd h⟩
  have aux_sym_5952 : ∀ α, AuxNs3846 ((J α).Y (X α)) ∧ aux_sym_34 (fun o => (X α o, W α o)) ((J α).Y (X α)) := fun α =>
    ⟨(J α).toAuxStruct96.aux_sym_3123 _ (h_step_45997 α), ((J α).toAuxStruct96.fix _ (h_step_45997 α)).mono fun o o' h => congrArg Prod.fst h⟩
  have h_step_36052 : ∀ α, AuxNs3846 ((J α).Y (w.auxDef_6287 β (X α) (fun o => κ α (W α o)))) ∧
      aux_sym_34 (fun o => (X α o, W α o)) ((J α).Y (w.auxDef_6287 β (X α) (fun o => κ α (W α o)))) := fun α =>
    ⟨(J α).toAuxStruct96.aux_sym_3123 _ (h_step_28991 α), ((J α).toAuxStruct96.fix _ (h_step_28991 α)).mono fun o o' h => by
      have h1 : X α o = X α o' := congrArg Prod.fst h
      have h2 : W α o = W α o' := congrArg Prod.snd h
      simp only [AuxNs1686.auxDef_6287, h1, h2]⟩
  have aux_sym_6612 := aux_sym_2044 (h := w.toAuxStruct6) h_step_51990 aux_sym_5952 hF
  have r1 := aux_sym_2044 (h := w.toAuxStruct6) h_step_51990 h_step_36052 hF
  calc dist (w.nnrealFinsetDef J X' ⊞₂ aux_sym_9505 w.W (fun o α => W α o)) (w.nnrealFinsetDef J X ⊞₂ aux_sym_9505 w.W (fun o α => W α o))
      ≤ dist (w.nnrealFinsetDef J X' ⊞₂ aux_sym_9505 w.W (fun o α => W α o))
          (w.nnrealFinsetDef J (fun α => w.auxDef_6287 β (X α) (fun o => κ α (W α o))) ⊞₂ aux_sym_9505 w.W (fun o α => W α o)) +
        dist (w.nnrealFinsetDef J (fun α => w.auxDef_6287 β (X α) (fun o => κ α (W α o))) ⊞₂ aux_sym_9505 w.W (fun o α => W α o))
          (w.nnrealFinsetDef J X ⊞₂ aux_sym_9505 w.W (fun o α => W α o)) := dist_triangle _ _ _
    _ ≤ ∑ _α : σ, (20 * sc.e + 20 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T) +
        ∑ _α : σ, (50 * sc.e + 20 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T) := by
      gcongr
      · refine (dist_lem_19 _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        unfold AuxNs1686.nnrealFinsetDef
        refine (dist_le_lem_145 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        exact AuxNs1686.AuxNs3805.dist_le_of_nnreal_lem_80 w (J α) hc (J α) (hX' α) (h_step_28991 α) h_step_13602
          ((aux_le_lem_6964 w _ _).trans (hpr α))
      · rw [h_step_5656]
        unfold AuxNs1686.nnrealFinsetDef
        rw [aux_sym_6612.1, r1.1]
        refine (dist_le_lem_145 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        have hH : H (W α) ≤ sc.G := ((log_card_le_lem_38 (h_step_29740 α).1).trans (hΔ α)).trans sc.aux_sym_10381
        exact AuxNs1686.AuxNs3805.dist_le_of_nnreal_lem_54 w (J α) hc (h_step_45997 α) (h_step_29740 α).1 (h_step_16836 α) hH (κ α) h_step_13602 (hκ α)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem AuxNs1686.dist_card_le_of_nnreal_lem {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc β (q α) (a α)) (hc : w.aux_sym_9065 ≤ sc.T)
    {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) (X X' : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (hX : ∀ α, AuxNs2909 (X α))
    (hX' : ∀ α, AuxNs2909 (X' α)) {τ₀ : ℝ} (h_step_13602 : τ₀ ≤ 1 / 4) (hpr : ∀ α, aux_sym_297 (fun o => X α o ≠ X' α o) ≤ τ₀) :
    dist (w.nnrealFinsetDef_6 J s X) (w.nnrealFinsetDef_6 J s X') ≤
      Fintype.card σ * s₀ * (20 * sc.e + 20 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T) := by
  unfold AuxNs1686.nnrealFinsetDef_6
  refine (dist_le_lem_145 _ _ _).trans ?_
  have hE : 0 ≤ 20 * sc.e + 20 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by
    have := sc.aux_sym_1729
    unfold aux_sym_2300
    positivity
  calc ∑ α, dist (s α • (J α).Y (X α)) (s α • (J α).Y (X' α))
      ≤ ∑ _α : σ, (s₀ : ℝ) * (20 * sc.e + 20 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T) := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [aux_sym_10020.dist_eq_of_nnreal_lem]
        have h1 := AuxNs1686.AuxNs3805.dist_le_of_nnreal_lem_80 w (J α) hc (J α) (hX α) (hX' α) h_step_13602
          ((aux_le_lem_6964 w _ _).trans (hpr α))
        exact mul_le_mul (NNReal.coe_le_coe.2 (hs α)) h1 dist_nonneg s₀.coe_nonneg
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

theorem AuxNs1686.card_sum_le_of_nnreal_lem_4 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc β (q α) (a α)) (hc : w.aux_sym_9065 ≤ sc.T)
    {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (hX : ∀ α, AuxNs2909 (X α))
    (B : aux_sym_788) (hB : aux_sym_2804 (B.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -(∑ α, (s α : ℝ) * integralNnrealFinsetDef_3 sc.n (a α)) - Fintype.card σ * s₀ * (100 * sc.e * sc.T ^ 2) ≤
      aux_sym_6129 (w.nnrealFinsetDef_6 J s X) (B.aux_sym_191 w.W) := by
  unfold AuxNs1686.nnrealFinsetDef_6
  refine le_trans ?_ (sum_le_of_finset_lem_48 _ _ _)
  have hK : 0 ≤ 100 * sc.e * sc.T ^ 2 := by
    have := sc.aux_sym_1729
    positivity
  calc -(∑ α, (s α : ℝ) * integralNnrealFinsetDef_3 sc.n (a α)) - Fintype.card σ * s₀ * (100 * sc.e * sc.T ^ 2)
      = ∑ α, ((s α : ℝ) * (-integralNnrealFinsetDef_3 sc.n (a α) - 100 * sc.e * sc.T ^ 2) +
          ((s α : ℝ) - s₀) * (100 * sc.e * sc.T ^ 2)) := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, mul_sub, mul_neg,
          Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ ∑ α, aux_sym_6129 (s α • (J α).Y (X α)) (B.aux_sym_191 w.W) := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [aux_sym_1725]
        have h1 := AuxNs1686.AuxNs3805.aux_le_lem_4232 w (J α) hc (hX α) B hB
        have h2 : ((s α : ℝ) - s₀) * (100 * sc.e * sc.T ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (NNReal.coe_le_coe.2 (hs α))) hK
        have h3 := mul_le_mul_of_nonneg_left h1 (s α).coe_nonneg
        linarith

theorem AuxNs1686.card_le_of_nnreal_lem_7 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc β (q α) (a α)) (hc : w.aux_sym_9065 ≤ sc.T)
    (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (hX : ∀ α, AuxNs2909 (X α)) {Δ : Type} (Z : aux_sym_1797 → Δ) (aux_sym_5944 : Loc Z)
    (hH : H Z ≤ sc.T) :
    -(100 * Fintype.card σ * sc.e * sc.T) ≤ aux_sym_6129 (w.nnrealFinsetDef J X) (aux_sym_9505 w.W Z) := by
  unfold AuxNs1686.nnrealFinsetDef
  refine le_trans ?_ (sum_le_of_finset_lem_48 _ _ _)
  calc -(100 * Fintype.card σ * sc.e * sc.T) = ∑ _α : σ, -(100 * sc.e * sc.T) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum fun α _ => AuxNs1686.AuxNs3805.aux_le_lem_8864 w (J α) hc (hX α) aux_sym_5944 hH

theorem AuxNs1686.card_sum_le_of_nnreal_lem {b a c : σ → ℕ → ℝ → ℝ≥0} {aux_sym_2186 aux_sym_1177 : σ → ℕ} [∀ α, NeZero (aux_sym_2186 α)] [∀ α, NeZero (aux_sym_1177 α)]
    (J : ∀ α, w.AuxNs3805 sc β (q α) (b α)) (hc : w.aux_sym_9065 ≤ sc.T) (aux_sym_2264 : ∀ α, w.AuxNs3805 sc β (aux_sym_2186 α) (a α))
    (aux_sym_1681 : ∀ α, w.AuxNs3805 sc β (aux_sym_1177 α) (c α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀)
    (X Z : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (U₀ : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_2186 α)) (aux_sym_3093 : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_1177 α))
    (hU : AuxNs2909 fun o α => (Z α o, U₀ α o, aux_sym_3093 α o))
    (h_step_35875 : ∀ α, auxDef_10189 (X α) (fun o => (Z α o, U₀ α o, aux_sym_3093 α o))) (hXY : ∀ α, AuxNs2909 (aux_sym_352 (X α) (aux_sym_3093 α)))
    {τ₀ : ℝ} (h_step_13602 : τ₀ ≤ 1 / 4)
    (hpr : ∀ α, aux_sym_297 (fun o => w.algHomDef_175 β (X α) o ≠ w.algHomDef_175 β (Z α) o + w.algHomDef_175 β (U₀ α) o) ≤ τ₀) :
    ∑ α, (s α : ℝ) * integralNnrealFinsetDef sc.n (b α) (a α) -
        Fintype.card σ * s₀ * (10000 * √sc.T * (sc.e + aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
      aux_sym_6129 (w.nnrealFinsetDef J X) ((w.nnrealFinsetDef_6 aux_sym_2264 s U₀ ⊞₂ w.nnrealFinsetDef_6 aux_sym_1681 s aux_sym_3093) ⊞₂ aux_sym_4646 w.W Z s) := by
  haveI : w.W.IsDense := w.toAuxStruct6.toExt.aux_lem_6289
  obtain ⟨aux_sym_9572, h_step_45446⟩ := aux_iff_lem_1763.1 hU
  have hE : 0 ≤ 10000 * √sc.T * (sc.e + aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T) := by
    have := sc.aux_sym_1729
    unfold aux_sym_2300
    positivity
  have aux_sym_903 : ∀ x y : w.W.M.F, AuxNs3846 x → AuxNs3846 y → AuxNs3846 (x ⊞₂ y) := (aux_sym_9833.Field.Ext.aux_lem_1820 w.toAuxStruct6.toExt).2.1
  have h_step_45997 : ∀ α, AuxNs2909 (X α) := fun α => (aux_sym_3104.1 (hXY α)).1
  have h_step_18853 : ∀ α, AuxNs2909 (Z α) := fun α => (aux_sym_3104.1 (aux_sym_9572 α)).1
  have h_step_40493 : ∀ α, AuxNs2909 (U₀ α) := fun α => (aux_sym_3104.1 (aux_sym_3104.1 (aux_sym_9572 α)).2.1).1
  have h_step_38783 : ∀ α, AuxNs2909 (aux_sym_3093 α) := fun α => (aux_sym_3104.1 (aux_sym_3104.1 (aux_sym_9572 α)).2.1).2.1
  have hA : ∀ α, AuxNs3846 (s α • (aux_sym_2264 α).Y (U₀ α)) ∧
      aux_sym_34 (fun o => (Z α o, U₀ α o, aux_sym_3093 α o)) (s α • (aux_sym_2264 α).Y (U₀ α)) := fun α =>
    ⟨((aux_sym_2264 α).toAuxStruct96.aux_sym_3123 _ (h_step_40493 α)).smul _,
      (AuxNs1721.of_nnreal_lem_478 ((aux_sym_2264 α).toAuxStruct96.fix _ (h_step_40493 α)) _).mono fun o o' h => congrArg (fun t => t.2.1) h⟩
  have hC : ∀ α, AuxNs3846 (s α • (aux_sym_1681 α).Y (aux_sym_3093 α)) ∧
      aux_sym_34 (fun o => (Z α o, U₀ α o, aux_sym_3093 α o)) (s α • (aux_sym_1681 α).Y (aux_sym_3093 α)) := fun α =>
    ⟨((aux_sym_1681 α).toAuxStruct96.aux_sym_3123 _ (h_step_38783 α)).smul _,
      (AuxNs1721.of_nnreal_lem_478 ((aux_sym_1681 α).toAuxStruct96.fix _ (h_step_38783 α)) _).mono fun o o' h => congrArg (fun t => t.2.2) h⟩
  have hF : ∀ α, AuxNs3846 (s α • aux_sym_9505 w.W (Z α)) ∧
      aux_sym_34 (fun o => (Z α o, U₀ α o, aux_sym_3093 α o)) (s α • aux_sym_9505 w.W (Z α)) := fun α =>
    ⟨(aux_lem_13361 (h_step_18853 α).1).smul _,
      (AuxNs1721.of_nnreal_lem_478 (aux_sym_9660 (h_step_18853 α).1) _).mono fun o o' h => congrArg (fun t => t.1) h⟩
  have hAC : ∀ α, AuxNs3846 (s α • (aux_sym_2264 α).Y (U₀ α) ⊞₂ s α • (aux_sym_1681 α).Y (aux_sym_3093 α)) ∧
      aux_sym_34 (fun o => (Z α o, U₀ α o, aux_sym_3093 α o)) (s α • (aux_sym_2264 α).Y (U₀ α) ⊞₂ s α • (aux_sym_1681 α).Y (aux_sym_3093 α)) := fun α =>
    ⟨aux_sym_903 _ _ (hA α).1 (hC α).1, AuxNs1721.aux_sym_459 (hA α).2 (hC α).2⟩
  have h_step_794 : ∀ α, AuxNs3846 ((s α • (aux_sym_2264 α).Y (U₀ α) ⊞₂ s α • (aux_sym_1681 α).Y (aux_sym_3093 α)) ⊞₂ s α • aux_sym_9505 w.W (Z α)) ∧
      aux_sym_34 (fun o => (Z α o, U₀ α o, aux_sym_3093 α o))
        ((s α • (aux_sym_2264 α).Y (U₀ α) ⊞₂ s α • (aux_sym_1681 α).Y (aux_sym_3093 α)) ⊞₂ s α • aux_sym_9505 w.W (Z α)) := fun α =>
    ⟨aux_sym_903 _ _ (hAC α).1 (hF α).1, AuxNs1721.aux_sym_459 (hAC α).2 (hF α).2⟩
  have aux_sym_5952 : ∀ α, AuxNs3846 ((J α).Y (X α)) ∧ aux_sym_34 (fun o => (Z α o, U₀ α o, aux_sym_3093 α o)) ((J α).Y (X α)) :=
    fun α => ⟨(J α).toAuxStruct96.aux_sym_3123 _ (h_step_45997 α), ((J α).toAuxStruct96.fix _ (h_step_45997 α)).mono (h_step_35875 α)⟩
  have r1 := aux_sym_2044 (h := w.toAuxStruct6) h_step_45446 hA hC
  have r2 := aux_sym_2044 (h := w.toAuxStruct6) h_step_45446 hAC hF
  have aux_sym_1252 := aux_sym_2044 (h := w.toAuxStruct6) h_step_45446 aux_sym_5952 h_step_794
  have key : ∀ α, (s α : ℝ) * integralNnrealFinsetDef sc.n (b α) (a α) -
      s₀ * (10000 * √sc.T * (sc.e + aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
      aux_sym_6129 ((J α).Y (X α)) ((s α • (aux_sym_2264 α).Y (U₀ α) ⊞₂ s α • (aux_sym_1681 α).Y (aux_sym_3093 α)) ⊞₂ s α • aux_sym_9505 w.W (Z α)) := by
    intro α
    obtain ⟨aux_sym_1266, hUY, h_step_42346⟩ := aux_sym_3104.1 (aux_sym_9572 α)
    have h_step_23645 : AuxNs2909 (aux_sym_352 (Z α) (U₀ α)) :=
      aux_sym_3104.2 ⟨aux_sym_1266, h_step_40493 α, h_step_42346.mono (fun _ _ h => h) fun o o' h => congrArg Prod.fst h⟩
    have hg := aux_le_lem_8876 w (J α) hc (aux_sym_2264 α) (s α) h_step_23645 (h_step_45997 α) h_step_13602 (hpr α)
    have h_step_45346 : AuxNs3846 (s α • aux_sym_9505 w.W (Z α)) := (aux_lem_13361 (h_step_18853 α).1).smul _
    have h_step_275 : aux_sym_34 (aux_sym_352 (U₀ α) (aux_sym_3093 α)) (s α • (aux_sym_2264 α).Y (U₀ α)) :=
      (AuxNs1721.of_nnreal_lem_478 ((aux_sym_2264 α).toAuxStruct96.fix _ (h_step_40493 α)) _).mono fun o o' h => congrArg Prod.fst h
    have hCf : aux_sym_34 (aux_sym_352 (U₀ α) (aux_sym_3093 α)) (s α • (aux_sym_1681 α).Y (aux_sym_3093 α)) :=
      (AuxNs1721.of_nnreal_lem_478 ((aux_sym_1681 α).toAuxStruct96.fix _ (h_step_38783 α)) _).mono fun o o' h => congrArg Prod.snd h
    have aux_sym_8919 : (s α • (aux_sym_2264 α).Y (U₀ α) ⊞₂ s α • (aux_sym_1681 α).Y (aux_sym_3093 α)) ⊞₂ s α • aux_sym_9505 w.W (Z α) =
        s α • (aux_sym_1681 α).Y (aux_sym_3093 α) ⊞₂ (s α • (aux_sym_2264 α).Y (U₀ α) ⊞₂ s α • aux_sym_9505 w.W (Z α)) := by
      rw [aux_sym_7494 _ (s α • aux_sym_9505 w.W (Z α)), aux_sym_7494 (s α • (aux_sym_2264 α).Y (U₀ α)),
        AuxNs1721.aux_eq_lem_14527 h_step_42346 h_step_45346 (AuxNs1721.of_nnreal_lem_478 (aux_sym_9660 (h_step_18853 α).1) _) hCf h_step_275,
        aux_sym_7494 (s α • aux_sym_9505 w.W (Z α))]
    have h_step_12645 : AuxNs3846 (s α • (aux_sym_1681 α).Y (aux_sym_3093 α)) := ((aux_sym_1681 α).toAuxStruct96.aux_sym_3123 _ (h_step_38783 α)).smul _
    have aux_sym_9176 : aux_sym_6129 (s α • (aux_sym_1681 α).Y (aux_sym_3093 α)) ((J α).Y (X α)) = 0 := by
      have hi := AuxNs2796.aux_eq_lem_7479 (W := w.W) (aux_sym_3104.1 (hXY α)).2.2.symm (y := 0) h_step_12645
        (AuxNs1721.of_nnreal_lem_478 ((aux_sym_1681 α).toAuxStruct96.fix _ (h_step_38783 α)) _) (aux_lem_12466 _) ((J α).toAuxStruct96.fix _ (h_step_45997 α))
      rwa [aux_sym_4274, aux_eq_zero_lem_1076] at hi
    rw [aux_sym_8919]
    have h1 := aux_lem_27896 ((J α).Y (X α)) (s α • (aux_sym_1681 α).Y (aux_sym_3093 α))
      (s α • (aux_sym_2264 α).Y (U₀ α) ⊞₂ s α • aux_sym_9505 w.W (Z α))
    rw [aux_sym_876 _ (s α • (aux_sym_1681 α).Y (aux_sym_3093 α)), aux_sym_9176, zero_add] at h1
    have h3 : (s α : ℝ) * (10000 * √sc.T * (sc.e + aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
        s₀ * (10000 * √sc.T * (sc.e + aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T)) :=
      mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hs α)) hE
    have h4 : (s α : ℝ) * integralNnrealFinsetDef sc.n (b α) (a α) -
        10000 * (s α : ℝ) * √sc.T * (sc.e + aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T) =
        (s α : ℝ) * integralNnrealFinsetDef sc.n (b α) (a α) -
          (s α : ℝ) * (10000 * √sc.T * (sc.e + aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T)) := by ring
    linarith
  unfold AuxNs1686.nnrealFinsetDef AuxNs1686.nnrealFinsetDef_6 aux_sym_4646
  rw [r1.1, r2.1, aux_sym_1252.2.2]
  have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => key α
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  linarith

end aux_sym_9833.Field.AuxNs305
