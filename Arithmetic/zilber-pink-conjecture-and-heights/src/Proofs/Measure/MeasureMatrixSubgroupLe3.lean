module
public import Proofs.Measure.MeasureMatrixSubgroupEq4
public import Proofs.Measure.MeasureMatrixZmod32
public import Proofs.Measure.MeasureSubgroupZmodLe11
public import Proofs.General.AuxLeLemmas182
public import Proofs.Measure.MeasureZmodPrime182
public import Proofs.Measure.MeasureZmodPrime179

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone aux_sym_9833.AuxNs6633 aux_sym_9833.AuxNs1532

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (aux_sym_9860 : aux_sym_10109 D)

private theorem dist_le_lem_315 (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  have h := dist_lem_19 x y x y'
  simpa using h

private theorem zmod_of_nnreal_lem_15 {n : ℕ} (a c : ℕ → ℝ → ℝ≥0) (h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)) (s : ZMod p) :
    zmodNnrealDef_14 aux_sym_9860 n a c h_step_36706 h_step_26997 (s : OnePoint (ZMod p)) =
      zmodPrimeNnrealDef_6 aux_sym_9860 n a (fun o => h_step_36706 o + (((s.val : ℕ) : ℤ) : ZMod (p ^ n)) * h_step_26997 o) ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n c h_step_26997 := by
  simp only [Int.cast_natCast]
  rfl

private theorem zmod_of_nnreal_finset_lem {n : ℕ} {I₀ : Finset aux_sym_247} {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)} {h_step_565 ϱ : ℝ}
    (hH : zmodNnrealFinsetDef_9 aux_sym_9860 n I₀ ![h_step_36706, h_step_26997] h_step_565 ϱ) {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    (h_step_50258 : ∀ i μ, (a i μ : ℝ) ≤ ϱ) (h_step_33354 : ∀ i μ, (c i μ : ℝ) ≤ ϱ) (s : ZMod p) :
    AuxNs3398 I₀ h_step_565 (zmodNnrealDef_14 aux_sym_9860 n a c h_step_36706 h_step_26997 (s : OnePoint (ZMod p))) := by
  have h := hH a c ha hc h_step_50258 h_step_33354 ((s.val : ℕ) : ℤ)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [zmod_of_nnreal_lem_15]
  exact h

private theorem eq_of_nnreal_lem_308 {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : NnrealStruct4 t lam e S k i₀ n om) :
    (fun i μ => nnrealDef_9 t lam e om n i μ - e.toNNReal) = nnrealDef_223 t lam e om n ∧
      (fun i μ => nnrealDef_130 t lam e om n i μ - e.toNNReal) = nnrealDef_66 t lam e om n := by
  obtain ⟨hu1, hu2, -, -⟩ := aux_lem_14819 h
  obtain ⟨-, -, hx1, hx2⟩ := aux_lem_19954 h
  have he : (e.toNNReal : ℝ) = e := Real.coe_toNNReal _ h.aux_sym_1729.le
  refine ⟨funext fun i => funext fun μ => ?_, funext fun i => funext fun μ => ?_⟩
  · by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · obtain ⟨-, -, hc, -⟩ := aux_le_lem_7806 h hμ i
        obtain ⟨h_step_51427, -, huX, -, -⟩ := hc hi
        have hpp := (AuxNs4213.aux_eq_lem_10562 (aux_lem_7883 h hμ) i hi).1
        apply NNReal.eq
        rw [NNReal.coe_sub_def, huX, h_step_51427, he, ← hpp]
        simp only [AuxNs4213.aux_sym_5344]
        congr 1
        ring
      · have h1 : nnrealDef_9 t lam e om n i μ = 0 := by simp [nnrealDef_9, aux_sym_212, hμ]
        have h2 : nnrealDef_223 t lam e om n i μ = 0 := by simp [nnrealDef_223, aux_sym_212, hμ]
        rw [h1, h2, zero_tsub]
    · push Not at hi
      rw [hu1.2.2.2 i hi, hx1.2.2.2 i hi]
      simp
  · by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · obtain ⟨-, -, hc, -⟩ := aux_le_lem_7806 h hμ i
        obtain ⟨-, h_step_20570, -, h_step_18239, -⟩ := hc hi
        have hpp := (AuxNs4213.aux_eq_lem_10562 (aux_lem_7883 h hμ) i hi).2
        apply NNReal.eq
        rw [NNReal.coe_sub_def, h_step_18239, h_step_20570, he, ← hpp]
        simp only [AuxNs4213.aux_sym_5344]
        congr 1
        ring
      · have h1 : nnrealDef_130 t lam e om n i μ = 0 := by simp [nnrealDef_130, aux_sym_212, hμ]
        have h2 : nnrealDef_66 t lam e om n i μ = 0 := by simp [nnrealDef_66, aux_sym_212, hμ]
        rw [h1, h2, zero_tsub]
    · push Not at hi
      rw [hu2.2.2.2 i hi, hx2.2.2.2 i hi]
      simp

private theorem of_zmod_nnreal_lem_61 {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : NnrealStruct4 t lam e S k i₀ n om)
    {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)} (h_step_53101 : AuxNs2909 (aux_sym_352 h_step_36706 h_step_26997)) (s : OnePoint (ZMod p)) :
    aux_sym_1256.aux_sym_23 W e.toNNReal (zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_9 t lam e om n) (nnrealDef_130 t lam e om n) h_step_36706 h_step_26997 s) =
      zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_223 t lam e om n) (nnrealDef_66 t lam e om n) h_step_36706 h_step_26997 s := by
  obtain ⟨hu1, hu2, -, -⟩ := aux_lem_14819 h
  have hc := aux_lem_9183 aux_sym_9860 hu1 hu2 e.toNNReal (aux_lem_14401 h_step_53101 s).1
  obtain ⟨hX, hY⟩ := eq_of_nnreal_lem_308 h
  rw [hX, hY] at hc
  exact hc

private theorem aux_le_lem_8151 {M x η h_step_565 : ℝ} (hM : 1 ≤ M) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hη : 0 ≤ η)
    (aux_sym_6897 : 0 ≤ h_step_565) (hxd : h_step_565 + 2 * η ≤ x) :
    √(200 * M ^ 2 * x) + 9 * h_step_565 + 6 * η ≤ 100 * M ^ 2 * √x := by
  have hs0 : 0 ≤ √x := Real.sqrt_nonneg x
  have hs1 : √x ≤ 1 := Real.sqrt_le_one.mpr hx1
  have hss : √x * √x = x := Real.mul_self_sqrt hx0
  have hxs : x ≤ √x := by nlinarith
  have aux_sym_7333 : 0 ≤ M := by linarith
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hR : √(200 * M ^ 2 * x) ≤ 15 * M * √x := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt hx0]
    nlinarith [sq_nonneg M]
  have h1 : 15 * M * √x ≤ 15 * M ^ 2 * √x := by nlinarith
  have h2 : 9 * h_step_565 + 6 * η ≤ 9 * (M ^ 2 * √x) := by nlinarith
  nlinarith

theorem aux_le_lem_10671 (hw : auxDef_5356) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : NnrealStruct4 t lam e S k i₀ n om) {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)} (h_step_53101 : AuxNs2909 (aux_sym_352 h_step_36706 h_step_26997))
    {N' : Finset (OnePoint (ZMod p))} {ε₁ δ M η h_step_565 ϱ : ℝ} (T : ZmodNnrealFinsetStruct aux_sym_9860 n h_step_36706 h_step_26997 t lam e k om N' ε₁ δ)
    (hδ : δ ≤ ε₁) (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t)
    {v : ℤ} (hs : ((v : ZMod p) : OnePoint (ZMod p)) ∉ N') {I₀ : Finset aux_sym_247} {L L' : aux_sym_1797 → ℤ}
    (aux_sym_6412 : AuxNs5255 W n v h_step_36706 h_step_26997 I₀ L L' η) (hη : 0 ≤ η) (aux_sym_6897 : 0 ≤ h_step_565) (h_step_29779 : h_step_565 + 2 * η + ε₁ ≤ 1)
    (hH : zmodNnrealFinsetDef_9 aux_sym_9860 n I₀ ![h_step_36706, h_step_26997] h_step_565 ϱ) (h_step_2350 : S + n + 2 ≤ ϱ)
    {G : Subgroup auxDef_4947} [Fintype G] (hG : ∀ g ∈ G, aux_decl_574 g (aux_sym_9859 I₀) = aux_sym_9859 I₀) (w : aux_sym_3096 p W.M)
    (aux_sym_4066 : aux_sym_2804 (aux_sym_9505 W (aux_sym_9859 I₀)) + 1 ≤ M)
    (hpr : dist (Lift.subgroupDef_10 G (aux_decl_921 (aux_sym_9859 I₀) (zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_9 t lam e om n) (nnrealDef_130 t lam e om n) h_step_36706 h_step_26997
          ((v : ZMod p) : OnePoint (ZMod p))) ⊞₂ e.toNNReal • finsetDef_215 W I₀))
        (aux_decl_921 (aux_sym_9859 I₀) (aux_decl_921 (aux_sym_9859 I₀) (zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_9 t lam e om n) (nnrealDef_130 t lam e om n) h_step_36706 h_step_26997
          ((v : ZMod p) : OnePoint (ZMod p))) ⊞₂ e.toNNReal • finsetDef_215 W I₀)) ≤ h_step_565) :
    (subgroupZmodNnrealDef_3 I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
        ((zmodPrimeNnrealDef_6 aux_sym_9860 n om (fun o => h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om h_step_26997) ⊞₂ aux_sym_9505 W L) +
      subgroupZmodNnrealDef_3 I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
        ((zmodPrimeNnrealDef_6 aux_sym_9860 n om (fun o => h_step_36706 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_step_26997 o) ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om h_step_26997) ⊞₂
          aux_sym_9505 W L')) / 2 ≤
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p ((v : ZMod p) : OnePoint (ZMod p)))
          (t.toNNReal • zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_223 t lam e om n) (nnrealDef_66 t lam e om n) h_step_36706 h_step_26997 ((v : ZMod p) : OnePoint (ZMod p))) w -
        t * aux_sym_6129 T.β.η w + t * aux_sym_2804 w * (100 * M ^ 2 * √(h_step_565 + 2 * η + ε₁)) := by
  have aux_sym_9449 : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ (by linarith)
  have he0 : (e.toNNReal : ℝ) = e := Real.coe_toNNReal _ h.aux_sym_1729.le
  have hε₁ : 0 ≤ ε₁ := le_trans dist_nonneg (T.β.dist_fld_5 OnePoint.infty)
  have hw0 : 0 ≤ aux_sym_2804 w := aux_sym_6881 w
  have h_step_35783 : 0 ≤ t * aux_sym_2804 w := mul_nonneg (by linarith) hw0
  have h_step_21851 : η ≤ 1 := by linarith
  have h_step_32093 : i₀ ≤ n := by
    have h_step_1831 : (0 : ℝ) < 1 / (2 * e) := one_div_pos.mpr (by linarith [h.aux_sym_1729])
    have : (i₀ : ℝ) ≤ n := by linarith [h.fld_2754]
    exact_mod_cast this
  have hom : AuxNs5949 n om :=
    ⟨h.aux_sym_3831.1, h.aux_sym_3831.2.1, h.aux_sym_3831.2.2.1, fun m hm => h.aux_sym_3831.2.2.2 m (le_trans h_step_32093 hm)⟩
  have hθ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [he0]
    linarith [h.aux_sym_2272]
  have hcast : ((v + p : ℤ) : ZMod p) = (v : ZMod p) := by push_cast; simp
  have h_step_11919 : S + n ≤ ϱ := by linarith
  have h_step_1873 : S + n + 2 ≤ ϱ := h_step_2350
  obtain ⟨hu1, hu2, -, -⟩ := aux_lem_14819 h
  obtain ⟨-, -, hx1, hx2⟩ := aux_lem_19954 h
  obtain ⟨hA, hA', h_step_20368, h_step_2252⟩ := aux_sym_6412.zmod_of_nnreal_lem_4 aux_sym_9860 hH hw h h_step_11919 h_step_53101
  obtain ⟨hB, hB'⟩ := aux_sym_6412.zmod_of_nnreal_lem_16 aux_sym_9860 hw hom h_step_53101
  obtain ⟨hl, hl'⟩ := aux_sym_6412.aux_lem_8906 aux_sym_9860 hw h h_step_53101
  obtain ⟨aux_sym_5944, hZ'⟩ := aux_sym_6412.aux_lem_22693
  obtain ⟨hN, hN'⟩ := aux_sym_6412.aux_le_lem_3084
  have h_step_33908 := aux_sym_6412.le_of_zmod_log_lem_7 aux_sym_9860 hw h h_step_53101 hM hn hnp hSM hη
  have aux_sym_10106 : 6 * η * M ^ 2 ≤ 6 * (h_step_565 + 2 * η) * M ^ 2 := by
    have := sq_nonneg M
    nlinarith
  have h_step_23986 : ∀ s' : OnePoint (ZMod p), aux_sym_127 p n (pS t lam e om n) + aux_sym_127 p n (aux_sym_6561 t lam e om n) -
      6 * (h_step_565 + 2 * η) * M ^ 2 ≤ aux_sym_6129 (aux_sym_9505 W (aux_sym_9859 I₀)) (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s') :=
    fun s' => le_trans (by linarith) (h_step_33908 s')
  have aux_sym_2568 := zmod_lem_35 h_step_36706 h_step_26997 v
  have aux_sym_4641 : AuxNs6901 h_step_36706 h_step_26997 ((v : ZMod p) : OnePoint (ZMod p))
      (fun o => h_step_36706 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_step_26997 o) h_step_26997 := by
    have := zmod_lem_35 h_step_36706 h_step_26997 (v + p)
    rwa [hcast] at this
  have h_step_25364 : aux_sym_2804 (aux_sym_9505 W aux_sym_6412.aux_sym_8101) ≤ M := by linarith
  have h_step_24449 : aux_sym_2804 (aux_sym_9505 W aux_sym_6412.zmodDef_20) ≤ M := by linarith
  have h_step_45290 : aux_sym_2804 (aux_sym_9505 W (aux_sym_9859 I₀)) ≤ M := by linarith
  have h_step_37616 : 0 ≤ h_step_565 + 2 * η := by linarith
  rw [hB] at hA
  rw [hB'] at hA'
  have r1 := le_of_subgroup_zmod_lem aux_sym_9860 hw h T hδ hM hn hnp hSM ht h_step_37616 h_step_29779 hs aux_sym_2568 (Z := aux_sym_6412.aux_sym_8101) aux_sym_5944 hG w hA h_step_45290 h_step_25364
    h_step_23986 hθ
  have r2 := le_of_subgroup_zmod_lem aux_sym_9860 hw h T hδ hM hn hnp hSM ht h_step_37616 h_step_29779 hs aux_sym_4641 (Z := aux_sym_6412.zmodDef_20) hZ' hG w hA' h_step_45290
    h_step_24449 h_step_23986 hθ
  rw [hl] at r1
  rw [hl'] at r2
  have aux_sym_10973 : ∀ (θ : ℝ≥0) (u u' : W.M.F), subgroupZmodNnrealDef_3 I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w θ u ≤
      subgroupZmodNnrealDef_3 I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w θ u' + t * aux_sym_2804 w * dist u u' := by
    intro θ u u'
    have := dist_le_of_nnreal_lem_35 (I₀ := I₀) (G := G) (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal)
      (w := w) θ u u'
    rw [aux_sym_9449] at this
    linarith
  have e1 := aux_sym_10973 (1 / 2 + e.toNNReal)
    ((zmodPrimeNnrealDef_6 aux_sym_9860 n om (fun o => h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om h_step_26997) ⊞₂ aux_sym_9505 W L)
    ((zmodPrimeNnrealDef_6 aux_sym_9860 n om (fun o => h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om h_step_26997) ⊞₂
      aux_sym_9505 W (aux_sym_352 aux_sym_6412.E₁ aux_sym_6412.R))
  have d1 := (dist_le_lem_315 (zmodPrimeNnrealDef_6 aux_sym_9860 n om (fun o => h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) ⊞₂
    zmodPrimeNnrealDef_6 aux_sym_9860 n om h_step_26997) _ _).trans aux_sym_6412.aux_sym_3679
  rw [hB] at e1 d1
  have e2 := aux_sym_10973 (1 / 2 + e.toNNReal)
    ((zmodPrimeNnrealDef_6 aux_sym_9860 n om (fun o => h_step_36706 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_step_26997 o) ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om h_step_26997) ⊞₂ aux_sym_9505 W L')
    ((zmodPrimeNnrealDef_6 aux_sym_9860 n om (fun o => h_step_36706 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_step_26997 o) ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om h_step_26997) ⊞₂
      aux_sym_9505 W (aux_sym_352 (fun o => aux_sym_6412.E₁ o + (p : ZMod (p ^ (n + 1))) * aux_sym_6412.E₂ o) aux_sym_6412.R'))
  have d2 := (dist_le_lem_315 (zmodPrimeNnrealDef_6 aux_sym_9860 n om (fun o => h_step_36706 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_step_26997 o) ⊞₂
    zmodPrimeNnrealDef_6 aux_sym_9860 n om h_step_26997) _ _).trans aux_sym_6412.aux_sym_827
  rw [hB'] at e2 d2
  have m := le_of_nnreal_lem_156 (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG h_step_20368 h_step_2252
    (1 / 2 + e.toNNReal)
  rw [aux_sym_6412.zmod_nnreal_lem_4 aux_sym_9860 hw h h_step_53101, aux_sym_9449] at m
  have f := aux_sym_10973 (1 / 2 + e.toNNReal)
    (zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_9 t lam e om n) (nnrealDef_130 t lam e om n) h_step_36706 h_step_26997 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • aux_sym_9505 W (fun o => (aux_sym_6412.E₁ o, h_step_26997 o, aux_sym_6412.R o, aux_sym_6412.R' o)))
    (zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_9 t lam e om n) (nnrealDef_130 t lam e om n) h_step_36706 h_step_26997 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • aux_sym_9505 W (aux_sym_9859 I₀))
  have aux_sym_3724 : dist (zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_9 t lam e om n) (nnrealDef_130 t lam e om n) h_step_36706 h_step_26997 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • aux_sym_9505 W (fun o => (aux_sym_6412.E₁ o, h_step_26997 o, aux_sym_6412.R o, aux_sym_6412.R' o)))
      (zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_9 t lam e om n) (nnrealDef_130 t lam e om n) h_step_36706 h_step_26997 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • aux_sym_9505 W (aux_sym_9859 I₀)) ≤ η := by
    refine (dist_le_lem_315 _ _ _).trans ?_
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
    have := aux_sym_6412.dist_fld_2
    push_cast
    linarith [dist_nonneg (x := aux_sym_9505 W (aux_sym_9859 I₀)) (y := aux_sym_9505 W (fun o => (aux_sym_6412.E₁ o, h_step_26997 o, aux_sym_6412.R o, aux_sym_6412.R' o)))]
  have hu0 := zmod_of_nnreal_finset_lem aux_sym_9860 hH hu1 hu2 (fun i μ => (aux_le_lem_1851 h i μ).2.2.2.2.1.trans h_step_1873)
    (fun i μ => (aux_le_lem_1851 h i μ).2.2.2.2.2.1.trans h_step_1873) (v : ZMod p)
  have hx0 := zmod_of_nnreal_finset_lem aux_sym_9860 hH hx1 hx2 (fun i μ => (aux_le_lem_1851 h i μ).2.2.1.trans h_step_1873)
    (fun i μ => (aux_le_lem_1851 h i μ).2.2.2.1.trans h_step_1873) (v : ZMod p)
  have hf := nnreal_le_lem_81 (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG hu0
    e.toNNReal
  rw [aux_sym_9449] at hf
  have hIP : AuxNs3134 (zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_9 t lam e om n) (nnrealDef_130 t lam e om n) h_step_36706 h_step_26997 ((v : ZMod p) : OnePoint (ZMod p))) :=
    (AuxStruct209.of_zmod_lem_230 aux_sym_9860 hu1 hu2 h_step_53101 _).2.aux_lem_32935 h_step_53101.1
  have c := le_of_dist_nnreal_lem_4 (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG hIP hu0
    e.toNNReal (by rw [of_zmod_nnreal_lem_61 aux_sym_9860 h h_step_53101]; exact hx0) hpr
  rw [of_zmod_nnreal_lem_61 aux_sym_9860 h h_step_53101, aux_sym_9449] at c
  have h_step_1806 := aux_le_lem_8151 hM (by linarith : 0 ≤ h_step_565 + 2 * η + ε₁) h_step_29779 hη aux_sym_6897 (by linarith)
  have key : t * aux_sym_2804 w * √(200 * M ^ 2 * (h_step_565 + 2 * η + ε₁)) + 9 * (t * aux_sym_2804 w * h_step_565) + 6 * (t * aux_sym_2804 w * η) ≤
      t * aux_sym_2804 w * (100 * M ^ 2 * √(h_step_565 + 2 * η + ε₁)) := by
    calc _ = t * aux_sym_2804 w * (√(200 * M ^ 2 * (h_step_565 + 2 * η + ε₁)) + 9 * h_step_565 + 6 * η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_step_1806 h_step_35783
  have h_step_15848 := mul_le_mul_of_nonneg_left d1 h_step_35783
  have h_step_21240 := mul_le_mul_of_nonneg_left d2 h_step_35783
  have df' := mul_le_mul_of_nonneg_left aux_sym_3724 h_step_35783
  linarith

end aux_sym_9833
