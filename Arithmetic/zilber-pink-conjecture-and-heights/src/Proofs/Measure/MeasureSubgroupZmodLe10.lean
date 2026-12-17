module
public import Proofs.Measure.MeasureSubgroupZmod6
public import Proofs.Measure.MeasureSubgroupZmodLe16
public import Proofs.Measure.MeasureMatrixSubgroupLe3
public import Proofs.Measure.MeasureMatrixZmod32
public import Proofs.Measure.MeasureIntegralZmodLe7
public import Proofs.Measure.MeasureZmodPrime155
public import Proofs.Measure.MeasureSubmoduleLinIndepEq2
public import Proofs.Measure.MeasurableMeasureIntegralIff3
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasurableMeasureEnnreal3
public import Proofs.Matrix.MatrixLinIndepLinearMap4
public import Proofs.Metric.DistNnrealEq8
public import Proofs.Measure.MeasureIntegralLinIndepEq2
public import Proofs.Measure.MeasurePolyFilterEq5
public import Proofs.Measure.MeasurePolyTendstoLe3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.AuxStruct27
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone aux_sym_9833.AuxNs6633 aux_sym_9833.AuxNs1532

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} {aux_sym_9860 : aux_sym_10109 D} {n : ℕ}
  {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset aux_sym_247}
  {G : Subgroup auxDef_4947} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → aux_sym_1797 → ℤ} {ε₁ δ' δ M η h_step_565 ζ ρ : ℝ}

namespace MeasureSubgroupNs

theorem aux_le_lem_6015 {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (B : ℝ) (h : ∀ i, f i ≤ B) :
    𝔼 i, f i ≤ B := by
  rw [Finset.expect_eq_sum_div_card, div_le_iff₀ (by exact_mod_cast Finset.univ_nonempty.card_pos)]
  calc ∑ i, f i ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => h i
    _ = B * (Finset.univ : Finset ι).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem aux_le_lem_2122 {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (B : ℝ) (h : ∀ i, |f i| ≤ B) :
    |𝔼 i, f i| ≤ B := by
  refine abs_le.2 ⟨?_, aux_le_lem_6015 f B fun i => (abs_le.1 (h i)).2⟩
  have := aux_le_lem_6015 (fun i => -f i) B fun i => by have := (abs_le.1 (h i)).1; linarith
  rw [Finset.expect_neg_distrib] at this
  linarith

theorem aux_le_lem_376 (s : OnePoint (aux_sym_7932 p)) (z : W.M.F) (w : aux_sym_3096 p W.M) : |AuxNs4528.aux_sym_281 s z w| ≤ aux_sym_2804 z * aux_sym_2804 w := by
  have a := AuxNs4528.dist_le_lem_345 w s z 0
  have b := AuxNs4528.dist_le_lem_345 w s 0 z
  have hz : dist z (0 : W.M.F) = aux_sym_2804 z := by
    rw [dist_comm]; simpa using dist_eq_lem_127 (0 : W.M.F) z
  rw [AuxNs4528.aux_eq_zero_lem_1836, sub_zero, hz] at a
  rw [AuxNs4528.aux_eq_zero_lem_1836, zero_sub, dist_comm, hz] at b
  exact abs_le.2 ⟨by linarith, a⟩

variable (F : SubgroupZmodDistStruct aux_sym_9860 n h_step_36706 h_step_26997 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_step_565 ζ ρ)
include F

theorem aux_lem_919 : AuxNs5949 n om :=
  aux_sym_9833.Cone.MeasureZmodNs46.of_nnreal_lem_328 F.hyps.aux_sym_3831 (by
    have h1 := F.hyps.fld_2754
    have h2 : 0 < 1 / (2 * e) := by have := F.hyps.aux_sym_1729; positivity
    exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith))

theorem le_of_zmod_nnreal_lem_33 {b c : ℕ → ℝ → ℝ≥0} (hb : AuxNs5949 n b) (hc : AuxNs5949 n c)
    (h_step_34045 : ∀ i μ, (b i μ : ℝ) ≤ 4 * M) (h_step_8279 : ∀ i μ, (c i μ : ℝ) ≤ 4 * M) (s : OnePoint (ZMod p)) :
    aux_sym_2804 (zmodNnrealDef_14 aux_sym_9860 n b c h_step_36706 h_step_26997 s) ≤ 6 * M ^ 2 :=
  le_of_zmod_log_lem_9 aux_sym_9860 F.hw F.hM F.hn F.hnp hb hc h_step_34045 h_step_8279 (aux_lem_14401 F.aux_sym_4795 s).1

theorem aux_le_lem_612 (i : ℕ) (μ : ℝ) :
    (pS t lam e om n i μ : ℝ) ≤ 4 * M ∧ (aux_sym_6561 t lam e om n i μ : ℝ) ≤ 4 * M ∧
      (nnrealDef_223 t lam e om n i μ : ℝ) ≤ 4 * M ∧ (nnrealDef_66 t lam e om n i μ : ℝ) ≤ 4 * M := by
  have h := aux_le_lem_1851 F.hyps i μ
  have h1 := F.hSM; have h2 := F.hn; have h3 := F.hM
  exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2.1]⟩

theorem aux_le_lem_5540 : aux_sym_2804 (zmodNnrealDef_28 aux_sym_9860 n om h_step_36706 h_step_26997) ≤ 6 * M ^ 2 := by
  have hb : ∀ i μ, (om i μ : ℝ) ≤ 4 * M := fun i μ => by
    have := F.hyps.aux_sym_9560 i μ; linarith [F.hSM, F.hM]
  exact le_of_zmod_log_lem_9 aux_sym_9860 F.hw F.hM F.hn F.hnp (aux_lem_919 F) (aux_lem_919 F) hb hb F.aux_sym_4795

theorem aux_eq_lem_4738 : aux_sym_2804 (finsetDef_215 W I₀) = aux_sym_2804 (aux_sym_9505 W (aux_sym_9859 I₀)) := by
  have h1 := (eq_of_finset_lem_109 (W := W) I₀).2
  have h2 := aux_eq_lem_12804 (W := W) (aux_sym_1069.of_finset_lem_390 I₀)
  exact (sq_eq_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 (h1.trans h2.symm)

theorem aux_le_lem_2379 (L : aux_sym_1797 → ℤ) (hL : aux_sym_2804 (aux_sym_9505 W L) ≤ M) (g : auxDef_4947) :
    aux_sym_2804 (t.toNNReal • ((zmodNnrealDef_28 aux_sym_9860 n om h_step_36706 h_step_26997 ⊞₂ aux_sym_9505 W L) ⊞₂
      (1 / 2 + e.toNNReal) • (g • finsetDef_215 W I₀))) ≤ 8 * t * M ^ 2 := by
  have aux_sym_9449 : 0 ≤ t := F.hyps.aux_sym_2130.le
  rw [aux_eq_lem_14871, Real.coe_toNNReal _ aux_sym_9449]
  have h1 := aux_sym_4249.aux_sym_1256.AuxNs57.aux_le_lem_3726 (zmodNnrealDef_28 aux_sym_9860 n om h_step_36706 h_step_26997 ⊞₂ aux_sym_9505 W L)
    ((1 / 2 + e.toNNReal) • (g • finsetDef_215 W I₀))
  have h2 := aux_sym_4249.aux_sym_1256.AuxNs57.aux_le_lem_3726 (zmodNnrealDef_28 aux_sym_9860 n om h_step_36706 h_step_26997) (aux_sym_9505 W L)
  rw [aux_eq_lem_14871, AuxNs1557.aux_eq_lem_9803, aux_eq_lem_4738 F] at h1
  have h3 := aux_le_lem_5540 F
  have h5 := F.aux_sym_4066
  have hM := F.hM
  have hθ : ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) ≤ 3 / 4 := by
    have := F.hyps.aux_sym_2272
    push_cast
    rw [Real.coe_toNNReal']
    have : max e 0 ≤ 1 / 4 := max_le this (by norm_num)
    linarith
  have h_step_54337 : (0 : ℝ) ≤ ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hT : 0 ≤ aux_sym_2804 (aux_sym_9505 W (aux_sym_9859 I₀)) := aux_sym_6881 _
  have aux_sym_8200 : ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) * aux_sym_2804 (aux_sym_9505 W (aux_sym_9859 I₀)) ≤ M := by
    nlinarith
  have h_step_24407 : M ≤ M ^ 2 := by nlinarith
  have : aux_sym_2804 ((zmodNnrealDef_28 aux_sym_9860 n om h_step_36706 h_step_26997 ⊞₂ aux_sym_9505 W L) ⊞₂
      (1 / 2 + e.toNNReal) • (g • finsetDef_215 W I₀)) ≤ 8 * M ^ 2 := by linarith
  nlinarith

theorem aux_le_lem_8371 : aux_sym_2804 F.T.β.η ≤ 7 * M ^ 2 := by
  have hs := F.T.β.dist_fld_5 ((0 : ZMod p) : OnePoint (ZMod p))
  have h1 := AuxNs4528.aux_eq_lem_8989 F.T.β.η (aux_sym_138 (K := aux_sym_7932 p) p ((0 : ZMod p) : OnePoint (ZMod p)))
  have h2 := aux_sym_4249.aux_sym_1256.AuxNs57.dist_le_lem_234
    (F.T.β.η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p ((0 : ZMod p) : OnePoint (ZMod p))))
    (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 ((0 : ZMod p) : OnePoint (ZMod p)))
  have hst := aux_lem_19954 F.hyps
  have h3 := le_of_zmod_nnreal_lem_33 F hst.1 hst.2.1 (fun i μ => (aux_le_lem_612 F i μ).1) (fun i μ => (aux_le_lem_612 F i μ).2.1)
    ((0 : ZMod p) : OnePoint (ZMod p))
  have hε : ε₁ ≤ 1 := by
    have := F.aux_sym_6355; have := F.hδ1; have := F.hη; have := F.aux_sym_6897; linarith
  have hM := F.hM
  have h_step_24407 : 1 ≤ M ^ 2 := by nlinarith
  rw [h1] at h2
  linarith

theorem le_of_zmod_lem_16 (s : OnePoint (ZMod p)) :
    aux_sym_2804 (t.toNNReal • zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_223 t lam e om n) (nnrealDef_66 t lam e om n) h_step_36706 h_step_26997 s) ≤ 6 * t * M ^ 2 := by
  have aux_sym_9449 : 0 ≤ t := F.hyps.aux_sym_2130.le
  have hst := aux_lem_19954 F.hyps
  have h := le_of_zmod_nnreal_lem_33 F hst.2.2.1 hst.2.2.2 (fun i μ => (aux_le_lem_612 F i μ).2.2.1)
    (fun i μ => (aux_le_lem_612 F i μ).2.2.2) s
  rw [aux_eq_lem_14871, Real.coe_toNNReal _ aux_sym_9449]
  nlinarith

theorem aux_le_lem_5959 (s : OnePoint (aux_sym_7932 p)) (w : aux_sym_3096 p W.M) :
    |zmodNnrealDef_3 aux_sym_9860 n h_step_36706 h_step_26997 t lam e om F.T.β.η s w| ≤ 13 * t * M ^ 2 * aux_sym_2804 w := by
  have aux_sym_9449 : 0 ≤ t := F.hyps.aux_sym_2130.le
  unfold zmodNnrealDef_3
  have h1 := aux_le_lem_376 s (t.toNNReal • zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_223 t lam e om n) (nnrealDef_66 t lam e om n) h_step_36706 h_step_26997
    (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) s)) w
  have h2 := le_of_zmod_lem_16 F (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) s)
  have h3 := aux_le_lem_2748 F.T.β.η w
  have h4 := aux_le_lem_8371 F
  have hw := aux_sym_6881 w
  have h5 : aux_sym_2804 (t.toNNReal • zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_223 t lam e om n) (nnrealDef_66 t lam e om n) h_step_36706 h_step_26997
      (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) s)) * aux_sym_2804 w ≤ 6 * t * M ^ 2 * aux_sym_2804 w :=
    mul_le_mul_of_nonneg_right h2 hw
  have aux_sym_10106 : |t * aux_sym_6129 F.T.β.η w| ≤ 7 * t * M ^ 2 * aux_sym_2804 w := by
    rw [abs_mul, abs_of_nonneg aux_sym_9449]
    calc t * |aux_sym_6129 F.T.β.η w| ≤ t * (aux_sym_2804 F.T.β.η * aux_sym_2804 w) := mul_le_mul_of_nonneg_left h3 aux_sym_9449
      _ ≤ t * (7 * M ^ 2 * aux_sym_2804 w) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hw) aux_sym_9449
      _ = 7 * t * M ^ 2 * aux_sym_2804 w := by ring
  calc _ ≤ |AuxNs4528.aux_sym_281 s (t.toNNReal • zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_223 t lam e om n) (nnrealDef_66 t lam e om n) h_step_36706 h_step_26997
        (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) s)) w| + |t * aux_sym_6129 F.T.β.η w| := abs_sub _ _
    _ ≤ 13 * t * M ^ 2 * aux_sym_2804 w := by linarith

end MeasureSubgroupNs

open MeasureSubgroupNs

theorem aux_le_lem_4457 (F : SubgroupZmodDistStruct aux_sym_9860 n h_step_36706 h_step_26997 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_step_565 ζ ρ) (θ : Θ × G) : aux_sym_2804 (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e I₀ G (Lv ∘ ν) θ) ≤ 8 * t * M ^ 2 := by
  unfold subgroupZmodNnrealDef_2
  exact aux_le_lem_2379 F _ (F.lifts.fld_835 (ν θ.1)) _

theorem dist_le_lem_140 (F : SubgroupZmodDistStruct aux_sym_9860 n h_step_36706 h_step_26997 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_step_565 ζ ρ) (s : OnePoint (aux_sym_7932 p)) (w w' : aux_sym_3096 p W.M) :
    zmodNnrealDef_3 aux_sym_9860 n h_step_36706 h_step_26997 t lam e om F.T.β.η s w - zmodNnrealDef_3 aux_sym_9860 n h_step_36706 h_step_26997 t lam e om F.T.β.η s w' ≤
      13 * t * M ^ 2 * dist w w' := by
  unfold zmodNnrealDef_3
  have aux_sym_9449 : 0 ≤ t := F.hyps.aux_sym_2130.le
  have h1 := AuxNs4528.dist_le_lem_65 w w' s (t.toNNReal • zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_223 t lam e om n) (nnrealDef_66 t lam e om n) h_step_36706 h_step_26997
    (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) s))
  have h2 := le_of_zmod_lem_16 F (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) s)
  have h3 := dist_le_lem_5 F.T.β.η w' w
  have h4 := aux_le_lem_8371 F
  have hd : 0 ≤ dist w w' := dist_nonneg
  rw [dist_comm] at h3
  have h5 := mul_le_mul_of_nonneg_right h2 hd
  have aux_sym_10106 : t * (aux_sym_2804 F.T.β.η * dist w w') ≤ t * (7 * M ^ 2 * dist w w') :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hd) aux_sym_9449
  have h7 : t * (aux_sym_6129 F.T.β.η w' - aux_sym_6129 F.T.β.η w) ≤ t * (aux_sym_2804 F.T.β.η * dist w w') :=
    mul_le_mul_of_nonneg_left h3 aux_sym_9449
  nlinarith

open Classical in
theorem aux_le_lem_1302 (F : SubgroupZmodDistStruct aux_sym_9860 n h_step_36706 h_step_26997 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_step_565 ζ ρ) (w : aux_sym_3096 p W.M) (hw : aux_sym_2804 w ≤ k * (8 * t * M ^ 2)) (A' : Set (OnePoint (aux_sym_7932 p)))
    (hA' : A' ⊆ zmodPrimeDef_18 p N') :
    (𝔼 θ : Θ × G, if subgroupZmodPrimeDef p (sl ∘ ν) G θ ∈ A' then
        AuxNs4528.aux_sym_281 (subgroupZmodPrimeDef p (sl ∘ ν) G θ) (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e I₀ G (Lv ∘ ν) θ) w -
          zmodNnrealDef_3 aux_sym_9860 n h_step_36706 h_step_26997 t lam e om F.T.β.η (subgroupZmodPrimeDef p (sl ∘ ν) G θ) w else 0) ≤
      10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) := by
  have aux_sym_9449 : 0 ≤ t := F.hyps.aux_sym_2130.le
  have hM := F.hM
  have hwn := aux_sym_6881 w
  haveI := F.lifts.fld_2071
  set f : Λ → ℝ := fun l => if aux_sym_138 (K := aux_sym_7932 p) p ((((sl l : ℤ) : ZMod p)) : OnePoint (ZMod p)) ∈ A' then
      subgroupZmodNnrealDef_3 I₀ G (((sl l : ℤ) : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
          (zmodNnrealDef_28 aux_sym_9860 n om h_step_36706 h_step_26997 ⊞₂ aux_sym_9505 W (Lv l)) -
        zmodNnrealDef_3 aux_sym_9860 n h_step_36706 h_step_26997 t lam e om F.T.β.η (aux_sym_138 (K := aux_sym_7932 p) p (((sl l : ℤ) : ZMod p) : OnePoint (ZMod p))) w
      else 0 with hf
  have h_step_47938 : (𝔼 θ : Θ × G, if subgroupZmodPrimeDef p (sl ∘ ν) G θ ∈ A' then
        AuxNs4528.aux_sym_281 (subgroupZmodPrimeDef p (sl ∘ ν) G θ) (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e I₀ G (Lv ∘ ν) θ) w -
          zmodNnrealDef_3 aux_sym_9860 n h_step_36706 h_step_26997 t lam e om F.T.β.η (subgroupZmodPrimeDef p (sl ∘ ν) G θ) w else 0) =
      𝔼 x : Θ, f (ν x) := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    refine Finset.expect_congr rfl fun x _ => ?_
    simp only [hf, subgroupZmodPrimeDef, subgroupZmodNnrealDef_2, subgroupZmodNnrealDef_3, Function.comp]
    by_cases h : aux_sym_138 (K := aux_sym_7932 p) p ((((sl (ν x) : ℤ)) : ZMod p) : OnePoint (ZMod p)) ∈ A'
    · simp only [h, ↓reduceIte]
      rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
    · simp [h]
  have aux_sym_7917 : ∀ l, |f l| ≤ 21 * t * M ^ 2 * aux_sym_2804 w := by
    intro l
    simp only [hf]
    split_ifs
    · have h1 : |subgroupZmodNnrealDef_3 I₀ G (((sl l : ℤ) : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
          (zmodNnrealDef_28 aux_sym_9860 n om h_step_36706 h_step_26997 ⊞₂ aux_sym_9505 W (Lv l))| ≤ 8 * t * M ^ 2 * aux_sym_2804 w := by
        unfold subgroupZmodNnrealDef_3
        refine aux_le_lem_2122 _ _ fun g => (aux_le_lem_376 _ _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (aux_le_lem_2379 F _ (F.lifts.fld_835 l) _) hwn
      have h2 := aux_le_lem_5959 F (aux_sym_138 (K := aux_sym_7932 p) p (((sl l : ℤ) : ZMod p) : OnePoint (ZMod p))) w
      calc _ ≤ _ := abs_sub _ _
        _ ≤ 21 * t * M ^ 2 * aux_sym_2804 w := by linarith
    · simp only [abs_zero]; positivity
  have h_step_25479 := F.lifts.law f _ aux_sym_7917
  have hsq : √(h_step_565 + 2 * η + ε₁) ≤ δ := by
    calc √(h_step_565 + 2 * η + ε₁) ≤ √(δ ^ 2) := Real.sqrt_le_sqrt F.aux_sym_6355
      _ = δ := Real.sqrt_sq F.aux_sym_6035
  have h_step_16059 : ∀ j : J, (f (a j) + f (a' j)) / 2 ≤ t * aux_sym_2804 w * (100 * M ^ 2 * δ) := by
    intro j
    have aux_sym_446 : ((((sl (a' j) : ℤ)) : ZMod p) : OnePoint (ZMod p)) =
        ((((sl (a j) : ℤ)) : ZMod p) : OnePoint (ZMod p)) := by
      rw [F.lifts.aux_sym_1626 j]
    simp only [hf, aux_sym_446]
    split_ifs with h
    · obtain ⟨c, hc, hcb, -⟩ := hA' h
      have hvc : (((sl (a j) : ℤ)) : ZMod p) = c := by
        have := (aux_sym_138 (K := aux_sym_7932 p) p).injective hc
        exact_mod_cast this
      have hs : ((((sl (a j) : ℤ)) : ZMod p) : OnePoint (ZMod p)) ∉ zmodFinsetDef_16 N' := by
        intro hm
        simp only [zmodFinsetDef_16, Finset.mem_image] at hm
        obtain ⟨c', hc', he⟩ := hm
        have : c' = (((sl (a j) : ℤ)) : ZMod p) := by exact_mod_cast he
        exact hcb (hvc ▸ this ▸ hc')
      have aux_sym_6412 := (F.lifts.edge j).some
      have hnl := aux_le_lem_10671 aux_sym_9860 F.hw F.hyps F.aux_sym_4795 F.T F.aux_sym_5513 F.hM F.hn F.hnp F.hSM F.ht hs aux_sym_6412 F.hη F.aux_sym_6897
        (by linarith [F.aux_sym_6355, F.hδ1]) F.hH le_rfl F.hG w F.aux_sym_4066 (F.hpr _)
      rw [zmod_of_nnreal_lem_11 aux_sym_9860 F.aux_sym_4795 (aux_lem_919 F), zmod_of_nnreal_lem_11 aux_sym_9860 F.aux_sym_4795 (aux_lem_919 F)] at hnl
      have hb : t * aux_sym_2804 w * (100 * M ^ 2 * √(h_step_565 + 2 * η + ε₁)) ≤ t * aux_sym_2804 w * (100 * M ^ 2 * δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
      simp only [zmodNnrealDef_3, AuxNs5099.eq_of_zmod_lem_284]
      simp only [zmodNnrealDef_28] at hnl ⊢
      linarith
    · simp only [add_zero, zero_div]
      have := F.aux_sym_6035
      positivity
  have hj := aux_le_lem_6015 _ _ h_step_16059
  have hX : t * aux_sym_2804 w ≤ 8 * t * lam * M ^ 2 := by
    rw [F.hyps.aux_sym_2466]
    calc t * aux_sym_2804 w ≤ t * (k * (8 * t * M ^ 2)) := mul_le_mul_of_nonneg_left hw aux_sym_9449
      _ = 8 * t * (k * t) * M ^ 2 := by ring
  have aux_sym_6910 : 0 ≤ lam := by rw [F.hyps.aux_sym_2466]; positivity
  have aux_sym_6035 := F.aux_sym_6035
  have aux_sym_4691 := F.aux_sym_4691
  have hA : 0 ≤ 100 * M ^ 2 * δ := by positivity
  have hB : 0 ≤ 21 * M ^ 2 * ζ := by positivity
  have h1 : t * aux_sym_2804 w * (100 * M ^ 2 * δ) ≤ 8 * t * lam * M ^ 2 * (100 * M ^ 2 * δ) :=
    mul_le_mul_of_nonneg_right hX hA
  have h2 : 21 * t * M ^ 2 * aux_sym_2804 w * ζ ≤ 8 * t * lam * M ^ 2 * (21 * M ^ 2 * ζ) := by
    calc 21 * t * M ^ 2 * aux_sym_2804 w * ζ = t * aux_sym_2804 w * (21 * M ^ 2 * ζ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hX hB
  have h3 : 0 ≤ t * lam * M ^ 4 * δ := by positivity
  have h4 : 0 ≤ t * lam * M ^ 4 * ζ := by positivity
  rw [h_step_47938]
  nlinarith

end aux_sym_9833.Field.AuxNs305.AuxStruct27
