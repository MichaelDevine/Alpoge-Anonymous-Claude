module
public import Proofs.Galois.GaloisNumberFieldSum2
public import Proofs.Galois.GaloisNumberFieldDist27
public import Proofs.Measure.MeasureGaloisNumberField363
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureZmodFilter
public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.NumberField.NumberFieldNnrealLe2
public import Proofs.Galois.GaloisNumberFieldNnrealEq9
public import Proofs.Galois.GaloisNumberFieldDistLe44
public import Proofs.Galois.GaloisNumberFieldDistLe35
public import Proofs.Galois.GaloisNumberFieldLogLe13
public import Proofs.General.ExpLogNnrealLe9
public import Proofs.Galois.GaloisNumberFieldNnreal22
public import Proofs.Galois.GaloisNumberFieldDistLe42
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Measure.MeasureTendstoNhdsLe6
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasurableMeasureIntegrableEq41
public import Proofs.Measure.MeasureIntegralFilterIff2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs3481
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_9833.Field

namespace GaloisNumberFieldNs77
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_lem_24131 {𝔏 : Type} [aux_sym_7861 𝔏] {y : aux_sym_6440 𝔏} {δ R S : ℝ} (hy : AuxNs3783 y δ R) (hRS : R ≤ S) :
    AuxNs3783 y δ S := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨h1, top_unique ?_, fun a ha => h3 a (lt_of_le_of_lt hRS ha)⟩
  rw [← h2]
  exact y.anti (neg_le_neg hRS)

theorem aux_le_lem_4177 (p : aux_sym_360 L) : 0 ≤ h.logCardDef_9 p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem dist_le_lem_297 {u v : h.W.M.F} (aux_sym_6589 : AuxNs3846 v) : aux_sym_2804 (aux_sym_10645 u) ≤ dist u v := by
  have hl := (AuxNs355.aux_lem_19695 ((aux_lem_2902 (X := h.W.M.F)).1.aux_sym_571 (aux_lem_2902 (X := h.W.M.F)).2)).dist_le_mul u v
  have h0 : aux_sym_10645 v = 0 := (aux_iff_lem_2107 v).mp aux_sym_6589
  unfold aux_sym_2804
  rw [← h0]
  simpa [aux_sym_10645] using hl

theorem aux_le_lem_3726 (x y : h.W.M.F) : aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  have := dist_lem_19 x y (0 : h.W.M.F) 0
  simpa only [aux_sym_2804, aux_sym_4274] using this

open Classical in
theorem sum_le_lem_298 (ν : h.AuxNs3) (s : Finset (aux_sym_360 L)) (u u' : h.W.M.F) {D : ℝ} (hD : dist u u' ≤ D) :
    ∑ p ∈ s, h.logCardDef_9 p * (h.aux_sym_195 p).b u (ν.n p) ≤
      ∑ p ∈ s, h.logCardDef_9 p * (h.aux_sym_195 p).b u' (ν.n p) + D * ∑ p ∈ s, h.logCardDef_9 p * dist (ν.n p) AuxNs423.o := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have h1 := le_abs_self ((h.aux_sym_195 p).b u (ν.n p) - (h.aux_sym_195 p).b u' (ν.n p))
  have h2 := dist_le_lem_43 h p u u' (ν.aux_sym_10069 p)
  have h3 : dist u u' * dist (ν.n p) AuxNs423.o ≤ D * dist (ν.n p) AuxNs423.o :=
    mul_le_mul_of_nonneg_right hD dist_nonneg
  have h4 : (h.aux_sym_195 p).b u (ν.n p) ≤ (h.aux_sym_195 p).b u' (ν.n p) + D * dist (ν.n p) AuxNs423.o := by linarith
  calc h.logCardDef_9 p * (h.aux_sym_195 p).b u (ν.n p)
      ≤ h.logCardDef_9 p * ((h.aux_sym_195 p).b u' (ν.n p) + D * dist (ν.n p) AuxNs423.o) :=
        mul_le_mul_of_nonneg_left h4 (aux_le_lem_4177 h p)
    _ = h.logCardDef_9 p * (h.aux_sym_195 p).b u' (ν.n p) + D * (h.logCardDef_9 p * dist (ν.n p) AuxNs423.o) := by ring

end GaloisNumberFieldNs77

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

set_option maxHeartbeats 800000 in
open Classical in
theorem log_sum_le_of_dist_lem_2 {aux_sym_9065 : ℝ} {m0 : ℕ} (hL : AuxNs263 h aux_sym_9065 m0) {Γ Δ : Type} {W₀ : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ}
    (hW : Loc W₀) (aux_sym_5944 : Loc Z) (aux_sym_1113 : Indep W₀ Z) {I₀ J₀ : Finset aux_sym_247}
    (h_step_39144 : DependsOn W₀ (I₀ : Set aux_sym_247)) (h_step_44086 : DependsOn Z (J₀ : Set aux_sym_247)) (hIJ : Disjoint I₀ J₀) (ν : h.AuxNs3) {P₁ P₂ : Finset (aux_sym_360 L)}
    (hdisj : Disjoint P₁ P₂) (hsupp : ν.supp = P₁ ∪ P₂) (t : aux_sym_360 L → h.W.M.F)
    (hn : ∀ p ∈ ν.supp, ν.n p = (h.aux_sym_195 p).aux_sym_344 (t p))
    (ht : ∀ p ∈ ν.supp, AuxNs3846 (t p) ∧ AuxNs6591 h (t p) ∧ aux_sym_34 W₀ (t p))
    {F' : h.W.M.F} {a ρ : ℝ≥0} (hP₂ : ∀ p ∈ P₂, t p = a • F') (h_step_11022 : F'.aux_sym_181 = 0) (h_step_46755 : AuxNs3846 F')
    (h_step_43216 : aux_sym_34 W₀ F') {Λ : ℝ} (hΛ : aux_sym_2804 F' ≤ Λ)
    {y ŷ S : h.W.M.F} {R B B₁ E U κ : ℝ} (hy : h.IsRat y R B) (hyf : auxDef_10762 y) (h_step_50982 : dist y ŷ ≤ E)
    (h_step_35770 : AuxNs3846 ŷ) (h_step_22250 : ŷ.aux_sym_181 = 0) (h_step_53462 : aux_sym_34 W₀ ŷ) (hU : h.aux_sym_7532 ν y ≤ U)
    (h_step_34918 : AuxNs3846 S) (hS0 : S.aux_sym_181 = 0) (h_step_18485 : aux_sym_34 Z S)
    (h_step_49188 : ∃ S₁ : h.W.M.F, h.IsRat S₁ R B ∧ auxDef_10762 S₁ ∧ dist S₁ S ≤ κ)
    (hFa : ∃ f : h.W.M.F, h.IsRat f R B₁ ∧ auxDef_10762 f ∧ dist f (ρ • F') ≤ κ)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hE : 0 ≤ E) (hκ : 0 < κ) (h_step_9480 : κ ≤ 1) (hρ : 0 < ρ) :
    0 ≤ U + B₁ + ∑ p ∈ P₁, h.logCardDef_9 p * (h.aux_sym_195 p).b (ŷ ⊞₂ S) (ν.n p) +
      ∑ p ∈ P₂, h.logCardDef_9 p * (a * (aux_sym_6129 (ŷ ⊞₂ S) F' + aux_sym_2804 (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) +
      100 * aux_sym_9065 ^ 3 * R * Real.log (100 * aux_sym_9065 * R * (B + B₁ + 3) / κ) ^ 2 +
      10 * aux_sym_9065 * (E + κ) * h.distSumDef ν := by
  obtain ⟨S₁, hS₁, h_step_7009, h_step_36512⟩ := h_step_49188
  obtain ⟨f, hf, hff, h_step_20863⟩ := hFa
  have hc : 100 ≤ aux_sym_9065 := hL.hundred
  have hc0 : 0 ≤ aux_sym_9065 := by linarith
  obtain ⟨δ, h_step_52427⟩ : ∃ δ : ℝ, δ = κ / (10 * (B + B₁ + 3)) := ⟨_, rfl⟩
  have hX : 0 < 10 * (B + B₁ + 3) := by linarith
  have hδ : 0 < δ := h_step_52427 ▸ div_pos hκ hX
  have h_step_5784 : δ * (10 * (B + B₁ + 3)) = κ := by rw [h_step_52427]; field_simp
  have h_step_22942 : 30 * δ ≤ κ := by nlinarith
  have hδ1 : δ ≤ 1 := by linarith
  have h_step_49986 : δ ≤ κ / (B + 3) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have h_step_14658 : 6 * δ ≤ κ / (B + 3) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have hcR : R ≤ aux_sym_9065 * R := by nlinarith
  obtain ⟨g, g', I, J, hIJ', h_step_11129, h_step_25692, h_step_13914, hIf, h_step_18954⟩ := aux_sym_6958 h h_step_39144 h_step_44086 hIJ hyf hff h_step_7009
  have hy' := aux_lem_28318 h hy g
  have hf' := aux_lem_28318 h hf g
  have h_step_33277 := aux_lem_28318 h hS₁ g'
  obtain ⟨y₁, aux_sym_3313, h_step_51342, aux_sym_10730, my, h_step_23123, aux_sym_10818, aux_sym_8322, -, h_step_54975⟩ := dist_log_le_lem_25 h hL (I₀ := J) hy' h_step_13914 hδ hδ1 hR
  obtain ⟨f₁, aux_sym_4195, h_step_49881, aux_sym_5926, aux_sym_2417, h_step_27407, pf, aux_sym_3724, htf, -⟩ := dist_log_le_lem_25 h hL (I₀ := J) hf' hIf hδ hδ1 hR
  obtain ⟨S₀, h_step_44980, h_step_1979, h_step_28112, h_step_26783, h_step_42987⟩ :=
    GaloisNumberFieldNs55.dist_le_of_finset_lem_3 h.toExt (R' := R + 2) hδ h_step_33277.fin h_step_33277.range (by linarith) h_step_18954
  have h_step_19483 : Disjoint (I ∪ aux_sym_3313 ∪ aux_sym_4195) J :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hIJ', h_step_51342⟩, h_step_49881⟩
  obtain ⟨aux_sym_4990, h_step_46909, h_step_36028, ⟨aux_sym_2506, h_step_17649, h_step_36052⟩, h_step_14062, -, h_step_44514⟩ :=
    hL.fld_1012 S₀ (2 * aux_sym_9065 * R + 4) B κ δ J (I ∪ aux_sym_3313 ∪ aux_sym_4195) h_step_44980 (GaloisNumberFieldNs77.aux_lem_24131 h_step_1979 (by linarith))
      h_step_28112 (h_step_26783.trans h_step_33277.ht) h_step_19483 (by linarith) hB hκ h_step_9480 hδ h_step_49986
  have h_step_17455 : AuxNs6681 (I ∪ aux_sym_3313 ∪ aux_sym_4195) y₁ :=
    h_step_23123.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
  have h_step_15125 : AuxNs6681 (I ∪ aux_sym_3313 ∪ aux_sym_4195) f₁ :=
    h_step_27407.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
  have hxI : AuxNs6681 (I ∪ aux_sym_3313 ∪ aux_sym_4195) (y₁ ⊞₂ f₁) := (of_finset_lem_31 _).1.box _ h_step_17455 _ h_step_15125
  have fx : h.AuxNs1526 (y₁ ⊞₂ f₁) := h.toExt.aux_lem_31526 aux_sym_10730 aux_sym_5926
  have aux_sym_4537 : AuxNs3783 (y₁ ⊞₂ f₁) δ (2 * aux_sym_9065 * R + 4) := by
    have := AuxNs3783.box hδ my aux_sym_2417
    rwa [show aux_sym_9065 * R + 2 + (aux_sym_9065 * R + 2) = 2 * aux_sym_9065 * R + 4 by ring] at this
  have aux_sym_3843 : aux_sym_2804 (aux_sym_10645 (y₁ ⊞₂ f₁)) ≤ κ / (B + 3) := by
    rw [(h.toExt.eq_of_nnreal_lem_22 y₁ f₁ 0 1).2.1]
    linarith [GaloisNumberFieldNs77.aux_le_lem_3726 h (aux_sym_10645 y₁) (aux_sym_10645 f₁)]
  have h_step_14902 := h_step_44514 (y₁ ⊞₂ f₁) fx aux_sym_4537 hxI aux_sym_3843
  have aux_sym_8200 : (aux_sym_4990 ⊞₂ y₁) ⊞₂ f₁ = aux_sym_4990 ⊞₂ (y₁ ⊞₂ f₁) := by
    have h0 : AuxNs6681 aux_sym_2506 (0 : h.W.M.F) := fun g _ _ _ => aux_sym_9332 g
    have := (h.toExt.aux_decl_263 aux_sym_2506 (I ∪ aux_sym_3313 ∪ aux_sym_4195) h_step_36052 aux_sym_4990 0 y₁ f₁ h_step_17649 h0 h_step_17455 h_step_15125).1
    simpa only [aux_sym_3680, aux_sym_4274] using this
  have hchain := aux_decl_49 h hL ν hdisj hsupp
    (m := aux_sym_9065 + aux_sym_9065 * (2 * aux_sym_9065 * R + 4) * Real.log (2 * (2 * aux_sym_9065 * R + 4) / δ) ^ 2)
    (R₁ := 4 * aux_sym_9065 * R + 10) hδ (by linarith) h_step_46909 aux_sym_10730 aux_sym_5926 (h.toExt.aux_lem_31526 h_step_46909 aux_sym_10730)
    (GaloisNumberFieldNs77.aux_lem_24131 h_step_36028 (by linarith)) (GaloisNumberFieldNs77.aux_lem_24131 my (by linarith))
    (GaloisNumberFieldNs77.aux_lem_24131 aux_sym_2417 (by linarith))
    (GaloisNumberFieldNs77.aux_lem_24131 (AuxNs3783.box hδ h_step_36028 my) (by linarith)) (by rw [aux_sym_8200]; linarith)
  have h_step_8805 : g • ŷ = ŷ := h_step_53462 g h_step_11129
  have h_step_2469 : g' • S = S := h_step_18485 g' h_step_25692
  have aux_sym_3576 : g • (ρ • F') = ρ • F' := by rw [smul_comm, h_step_43216 g h_step_11129]
  have h_step_43480 : aux_sym_2804 (aux_sym_10645 y) ≤ E := (GaloisNumberFieldNs77.dist_le_lem_297 h h_step_35770).trans h_step_50982
  have h_step_25937 : aux_sym_2804 (aux_sym_10645 (g • y)) ≤ E := by rw [(aux_eq_lem_6955 g y).1]; exact h_step_43480
  have h_step_46271 : AuxNs3846 (ρ • F') := h_step_46755.smul ρ
  have aux_sym_781 : aux_sym_2804 (aux_sym_10645 f) ≤ κ := (GaloisNumberFieldNs77.dist_le_lem_297 h h_step_46271).trans h_step_20863
  have h_step_24788 : aux_sym_2804 (aux_sym_10645 (g • f)) ≤ κ := by rw [(aux_eq_lem_6955 g f).1]; exact aux_sym_781
  have h_step_28756 : dist aux_sym_4990 S ≤ 2 * κ + 2 * δ := by
    have e : dist (g' • S₁) S = dist S₁ S := by
      calc dist (g' • S₁) S = dist (g' • S₁) (g' • S) := by rw [h_step_2469]
        _ = dist S₁ S := dist_smul _ _ _
    linarith [dist_triangle aux_sym_4990 S₀ S, dist_triangle S₀ (g' • S₁) S]
  have h_step_47258 : dist y₁ ŷ ≤ (aux_sym_9065 + 1) * E + 3 * δ := by
    have e : dist (g • y) ŷ = dist y ŷ := by
      calc dist (g • y) ŷ = dist (g • y) (g • ŷ) := by rw [h_step_8805]
        _ = dist y ŷ := dist_smul _ _ _
    linarith [dist_triangle y₁ (g • y) ŷ, mul_le_mul_of_nonneg_left h_step_25937 hc0]
  have h_step_38334 : dist f₁ (ρ • F') ≤ (aux_sym_9065 + 1) * κ + 3 * δ := by
    have e : dist (g • f) (ρ • F') = dist f (ρ • F') := by
      calc dist (g • f) (ρ • F') = dist (g • f) (g • (ρ • F')) := by rw [aux_sym_3576]
        _ = dist f (ρ • F') := dist_smul _ _ _
    linarith [dist_triangle f₁ (g • f) (ρ • F'), mul_le_mul_of_nonneg_left h_step_24788 hc0]
  have h_step_24677 : dist (aux_sym_4990 ⊞₂ y₁) (ŷ ⊞₂ S) ≤ (2 * κ + 2 * δ) + ((aux_sym_9065 + 1) * E + 3 * δ) := by
    rw [aux_sym_7494 ŷ S]; linarith [dist_lem_19 aux_sym_4990 y₁ S ŷ]
  have h_step_5353 : dist ((aux_sym_4990 ⊞₂ y₁) ⊞₂ f₁) ((ŷ ⊞₂ S) ⊞₂ ρ • F') ≤
      ((2 * κ + 2 * δ) + ((aux_sym_9065 + 1) * E + 3 * δ)) + ((aux_sym_9065 + 1) * κ + 3 * δ) := by
    linarith [dist_lem_19 (aux_sym_4990 ⊞₂ y₁) f₁ (ŷ ⊞₂ S) (ρ • F')]
  have aux_sym_4786 : 0 ≤ h.distSumDef ν := aux_le_lem_9430 h ν
  have hT : h.distSumDef ν = (∑ p ∈ P₁, h.logCardDef_9 p * dist (ν.n p) AuxNs423.o) +
      ∑ p ∈ P₂, h.logCardDef_9 p * dist (ν.n p) AuxNs423.o := by
    rw [AuxStruct6.distSumDef, hsupp, Finset.sum_union hdisj]
  have h_step_42665 : 0 ≤ ∑ p ∈ P₁, h.logCardDef_9 p * dist (ν.n p) AuxNs423.o :=
    Finset.sum_nonneg fun p _ => mul_nonneg (GaloisNumberFieldNs77.aux_le_lem_4177 h p) dist_nonneg
  have h_step_39206 : 0 ≤ ∑ p ∈ P₂, h.logCardDef_9 p * dist (ν.n p) AuxNs423.o :=
    Finset.sum_nonneg fun p _ => mul_nonneg (GaloisNumberFieldNs77.aux_le_lem_4177 h p) dist_nonneg
  have aux_sym_4448 : h.aux_sym_7532 ν (g • y) = h.aux_sym_7532 ν y :=
    aux_eq_lem_14973 h ν t hn g (fun p hp => (ht p hp).2.2 g h_step_11129) hy.fin
  have h_step_4511 : h.aux_sym_7532 ν y₁ ≤ U + aux_sym_9065 * R * Real.log (2 * R / δ) + (aux_sym_9065 * E + 3 * δ) * h.distSumDef ν := by
    have h1 := h_step_54975 ν
    have h2 : (aux_sym_9065 * aux_sym_2804 (aux_sym_10645 (g • y)) + 3 * δ) * h.distSumDef ν ≤ (aux_sym_9065 * E + 3 * δ) * h.distSumDef ν :=
      mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left h_step_25937 hc0]) aux_sym_4786
    linarith
  have h_step_23559 : 0 ≤ aux_sym_2836 ν S := by
    unfold aux_sym_2836
    refine Finset.sum_nonneg fun p hp => mul_nonneg (GaloisNumberFieldNs77.aux_le_lem_4177 h p) ?_
    rw [hn p hp]
    exact aux_le_lem_8705 h hW aux_sym_5944 aux_sym_1113 h_step_34918 h_step_18485 (ht p hp).1 (ht p hp).2.2 (ht p hp).2.1 p
  have h_step_26724 : aux_sym_2836 ν S - (2 * κ + 2 * δ) * h.distSumDef ν ≤ aux_sym_2836 ν aux_sym_4990 := by
    have h1 := dist_le_lem_314 h ν aux_sym_4990 S
    have h2 := neg_abs_le (aux_sym_2836 ν aux_sym_4990 - aux_sym_2836 ν S)
    have h3 : dist aux_sym_4990 S * h.distSumDef ν ≤ (2 * κ + 2 * δ) * h.distSumDef ν :=
      mul_le_mul_of_nonneg_right h_step_28756 aux_sym_4786
    linarith
  have hP1 := GaloisNumberFieldNs77.sum_le_lem_298 h ν P₁ (aux_sym_4990 ⊞₂ y₁) (ŷ ⊞₂ S) h_step_24677
  have hP2 := GaloisNumberFieldNs77.sum_le_lem_298 h ν P₂ ((aux_sym_4990 ⊞₂ y₁) ⊞₂ f₁) ((ŷ ⊞₂ S) ⊞₂ ρ • F') h_step_5353
  have h_step_9506 := GaloisNumberFieldNs77.sum_le_lem_298 h ν P₂ (ρ • F') f₁ (D := (aux_sym_9065 + 1) * κ + 3 * δ)
    (by rw [dist_comm]; exact h_step_38334)
  have h_step_47938 : (ŷ ⊞₂ S).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_eq_lem_2289, h_step_22250, hS0, add_zero]
  have h_step_38524 : ∀ p ∈ P₂, ν.n p = (h.aux_sym_195 p).aux_sym_344 (a • F') := by
    intro p hp
    have hp' : p ∈ ν.supp := by rw [hsupp]; exact Finset.mem_union_right _ hp
    rw [hn p hp', hP₂ p hp]
  have h_step_16764 : ∑ p ∈ P₂, h.logCardDef_9 p * (h.aux_sym_195 p).b ((ŷ ⊞₂ S) ⊞₂ ρ • F') (ν.n p) ≤
      ∑ p ∈ P₂, h.logCardDef_9 p * (a * (ρ * aux_sym_2804 F' ^ 2 + aux_sym_6129 (ŷ ⊞₂ S) F' + aux_sym_2804 (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (GaloisNumberFieldNs77.aux_le_lem_4177 h p)
    rw [h_step_38524 p hp]
    exact le_of_nnreal_lem_72 (h.aux_sym_195 p) h_step_47938 h_step_11022 hρ a
  have h_step_47365 : ∑ p ∈ P₂, h.logCardDef_9 p * (a * ρ * aux_sym_2804 F' ^ 2) ≤
      ∑ p ∈ P₂, h.logCardDef_9 p * (h.aux_sym_195 p).b (ρ • F') (ν.n p) := by
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (GaloisNumberFieldNs77.aux_le_lem_4177 h p)
    rw [h_step_38524 p hp]
    exact aux_le_lem_8508 (h.aux_sym_195 p) h_step_11022 ρ a
  have hsub : ∑ p ∈ P₂, h.logCardDef_9 p * (a * (ρ * aux_sym_2804 F' ^ 2 + aux_sym_6129 (ŷ ⊞₂ S) F' + aux_sym_2804 (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) -
      ∑ p ∈ P₂, h.logCardDef_9 p * (a * ρ * aux_sym_2804 F' ^ 2) =
      ∑ p ∈ P₂, h.logCardDef_9 p * (a * (aux_sym_6129 (ŷ ⊞₂ S) F' + aux_sym_2804 (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have h_step_4059 := log_le_lem_835 hc hR hB hB₁ hκ h_step_9480
  rw [← h_step_52427] at h_step_4059
  have h_step_36023 := aux_le_lem_524 hc hE hκ hδ.le h_step_22942
  have h_step_2236 := mul_le_mul_of_nonneg_right h_step_36023 aux_sym_4786
  have aux_sym_5308 : 0 ≤ ((aux_sym_9065 + 1) * κ + 3 * δ) * ∑ p ∈ P₁, h.logCardDef_9 p * dist (ν.n p) AuxNs423.o :=
    mul_nonneg (by positivity) h_step_42665
  rw [hT] at h_step_2236 h_step_26724 h_step_4511 ⊢
  linarith

end aux_sym_9833.Field.AuxNs305.AuxNs3481
