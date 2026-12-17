module
public import Proofs.Measure.MeasureIntegralZmodDefs3
public import Proofs.Measure.MeasurableMeasureIntegral108
public import Proofs.Measure.MeasureZmodPrimeLe84
public import Proofs.Measure.MeasurableMeasureIntegralLt7
public import Proofs.Measure.MeasurableMeasureIntegralLe49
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

def integralZmodNnrealDef (N : Finset (OnePoint (ZMod p))) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in aux_decl_165 p,
    (1 / 2 : ℝ) * (((zmodNnrealFinsetDef_25 N (fun _ i ν => t.toNNReal * (nnrealDef_223 t lam e om n i ν - nnrealDef_66 t lam e om n i ν)) m μ : ℝ)) ^ 2 -
      ((zmodNnrealFinsetDef_13 N (fun _ i ν => t.toNNReal * (nnrealDef_223 t lam e om n i ν - nnrealDef_66 t lam e om n i ν)) m μ : ℝ)) ^ 2) ∂measureEnnrealDef p

theorem of_zmod_lem_21 {n : ℕ} (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (w : OnePoint (ZMod p)) :
    AuxNs6901 E₁ E₂ w (aux_sym_4010 E₁ E₂ w) (aux_sym_8286 E₁ E₂ w) := by
  induction w using OnePoint.rec with
  | infty =>
    refine ⟨!![0, 1; 1, 0], ?_, ?_, ?_, 1, fun ω => by simp⟩
    · simp [Matrix.det_fin_two]
    · funext ω
      simp [aux_sym_4010, aux_sym_378, Fin.sum_univ_two]
    · funext ω
      simp [aux_sym_8286, aux_sym_378, Fin.sum_univ_two]
  | coe s =>
    refine ⟨!![1, (s.val : ZMod (p ^ n)); 0, 1], ?_, ?_, ?_, 1, fun ω => by simp⟩
    · simp [Matrix.det_fin_two]
    · funext ω
      simp [aux_sym_4010, aux_sym_378, Fin.sum_univ_two]
    · funext ω
      simp [aux_sym_8286, aux_sym_378, Fin.sum_univ_two]

theorem of_nnreal_lem_395 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (c : ℝ≥0) : AuxNs5949 n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

theorem eq_of_nnreal_lem_319 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : aux_decl_156 p n a b = aux_decl_156 p n b a := by
  unfold aux_decl_156
  exact Finset.sum_congr rfl fun i _ => MeasurableMeasureNs18.eq_of_nnreal_lem_249 fun μ _ => mul_comm _ _

theorem eq_of_nnreal_lem_260 {n : ℕ} {a b c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hb : AuxNs5949 n b) (hc : AuxNs5949 n c) :
    aux_decl_156 p n (fun i μ => a i μ + b i μ) c = aux_decl_156 p n a c + aux_decl_156 p n b c := by
  unfold aux_decl_156
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨aux_sym_7615, h_step_37978⟩ := ha.2.1
  obtain ⟨aux_sym_9057, h_step_16121⟩ := hb.2.1
  obtain ⟨aux_sym_7990, hBc⟩ := hc.2.1
  exact MeasurableMeasureNs18.eq_of_measurable_nnreal_lem_5 (ha.1 i) ⟨aux_sym_7615, fun μ => h_step_37978 i μ⟩ (hb.1 i) ⟨aux_sym_9057, fun μ => h_step_16121 i μ⟩ (hc.1 i)
    ⟨aux_sym_7990, fun μ => hBc i μ⟩

theorem of_measurable_nnreal_lem_2 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (hg : Measurable g)
    (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (hgf : ∀ μ ∈ aux_decl_165 p, g μ ≤ f μ) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f) (aux_sym_9833.aux_sym_23 p f) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p g) (aux_sym_9833.aux_sym_23 p g) =
      integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (f + g)) (aux_sym_9833.aux_sym_23 p (f + g)) / 2 + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (f - g)) (aux_sym_9833.aux_sym_23 p (f - g)) / 2 := by
  obtain ⟨aux_sym_5171, hBf⟩ := hfb
  obtain ⟨aux_sym_3305, hBg⟩ := hgb
  have aux_sym_6886 :=
    aux_sym_9833.Cone.of_measurable_nnreal_lem_3 (p := p) (hf.add hg) ⟨aux_sym_5171 + aux_sym_3305, fun μ => add_le_add (hBf μ) (hBg μ)⟩
  have pd := aux_sym_9833.Cone.of_measurable_nnreal_lem_3 (p := p) (hf.sub hg) ⟨aux_sym_5171, fun μ => tsub_le_self.trans (hBf μ)⟩
  have pf := aux_sym_9833.Cone.of_measurable_nnreal_lem_3 (p := p) hf ⟨aux_sym_5171, hBf⟩
  have aux_sym_6909 := aux_sym_9833.Cone.of_measurable_nnreal_lem_3 (p := p) hg ⟨aux_sym_3305, hBg⟩
  unfold integralPrimeNnrealDef
  rw [← integral_add (aux_sym_9833.Cone.aux_lem_509 pf.1 pf.1) (aux_sym_9833.Cone.aux_lem_509 aux_sym_6909.1 aux_sym_6909.1), ← integral_div, ← integral_div,
    ← integral_add ((aux_sym_9833.Cone.aux_lem_509 aux_sym_6886.1 aux_sym_6886.1).div_const 2) ((aux_sym_9833.Cone.aux_lem_509 pd.1 pd.1).div_const 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [aux_sym_9833.aux_sym_23]
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [Set.indicator_of_mem hμ, Pi.add_apply, Pi.sub_apply, NNReal.coe_add, NNReal.coe_sub (hgf μ hμ)]
    ring
  · simp [Set.indicator_of_notMem hμ]

theorem aux_le_lem_769 (hW : auxDef_5356) {t lam e aux_sym_5898 : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : NnrealStruct4 t lam e aux_sym_5898 k i₀ n om)
    {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)} (h_step_53101 : AuxNs2909 (aux_sym_352 h_step_36706 h_step_26997)) {N' : Finset (OnePoint (ZMod p))} {ε₁ δ : ℝ}
    (T : ZmodNnrealFinsetStruct aux_sym_9860 n h_step_36706 h_step_26997 t lam e k om N' ε₁ δ) {N : Finset (OnePoint (ZMod p))} (hN : N.card = k)
    (hNN : Disjoint N N') (hinf : (OnePoint.infty : OnePoint (ZMod p)) ∉ N) {M : ℝ} (hM : 1 ≤ M)
    (h_step_42289 : aux_decl_156 p n (pS t lam e om n) (pS t lam e om n) + aux_decl_156 p n (aux_sym_6561 t lam e om n) (aux_sym_6561 t lam e om n) ≤ M)
    (hε₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1) (w : aux_sym_3096 p W.M) (hw : w.AuxNs1207) :
    ∑ v ∈ N, (AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v)
        (t.toNNReal • zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_223 t lam e om n) (nnrealDef_66 t lam e om n) h_step_36706 h_step_26997 v) w - t * aux_sym_6129 T.β.η w) - w.aux_sym_92 ≤
      aux_sym_2804 w ^ 2 / 2 + (1 / 2) * (lam ^ 2 * (aux_decl_156 p n (nnrealDef_49 t lam e om) (nnrealDef_49 t lam e om) +
        aux_decl_156 p n (nnrealDef_77 e om) (nnrealDef_77 e om)) + integralZmodNnrealDef N t lam e om n + 10 * lam ^ 2 * M * ε₁) := by
  classical
  have ht := h.aux_sym_2130
  have h_step_41741 : 0 ≤ lam := by rw [h.aux_sym_2466]; positivity
  have h_step_45268 : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal _ h_step_41741
  have h_step_35307 : lam.toNNReal = (k : ℝ≥0) * t.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul, h_step_45268, Real.coe_toNNReal _ ht.le, h.aux_sym_2466]
    simp
  obtain ⟨hpS, h_step_32101, h_step_51427, h_step_20570⟩ := aux_lem_19954 h
  have h_step_46079 : AuxNs5949 n (nnrealDef_49 t lam e om) := (aux_lem_1513 h).1
  have h_step_5450 : AuxNs5949 n (nnrealDef_77 e om) := (aux_lem_1513 h).2
  have hpos : ∀ μ ∈ aux_decl_165 p, 0 < μ := fun μ hμ => one_pos.trans (aux_lt_lem_227 hW hμ).1
  have hint : ∀ i, ∀ μ ∈ aux_decl_165 p, nnrealDef_66 t lam e om n i μ ≤ nnrealDef_223 t lam e om n i μ ∧
      nnrealDef_223 t lam e om n (i + 1) μ ≤ nnrealDef_66 t lam e om n i μ := fun i μ hμ => (aux_sym_10025 h i (hpos μ hμ)).2.1
  have hinv : ∀ v, Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) (aux_sym_138 (K := aux_sym_7932 p) p v) = v :=
    fun v => Function.leftInverse_invFun (aux_sym_138 (K := aux_sym_7932 p) p).injective v
  set z : OnePoint (ZMod p) → W.M.F :=
    fun v => t.toNNReal • zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_223 t lam e om n) (nnrealDef_66 t lam e om n) h_step_36706 h_step_26997 v with hz
  have H := of_zmod_lem_193 N z
  have aux_sym_8921 : ∑ v ∈ N, (AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (z v) w - t * aux_sym_6129 T.β.η w) - w.aux_sym_92 =
      AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => z (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) w -
        lam * aux_sym_6129 w T.β.η := by
    rw [AuxNs4528.AuxNs6552, Finset.sum_map, Finset.sum_sub_distrib, Finset.sum_const, hN, nsmul_eq_mul, aux_sym_876 T.β.η w]
    simp only [hinv]
    linear_combination (aux_sym_6129 w T.β.η) * h.aux_sym_2466
  rw [aux_sym_8921]
  have h1 := H.le w hw
  have h2 := dist_le_lem_5 w (aux_sym_8794 N z) (lam.toNNReal • T.β.η)
  rw [aux_sym_10020.eq_of_nnreal_lem_359, h_step_45268] at h2
  have hd := dist_lem (aux_sym_8794 N z) (lam.toNNReal • T.β.η)
  rw [aux_eq_lem_14871, aux_sym_10020.eq_of_nnreal_lem_359, h_step_45268] at hd
  have hframe : ∀ u, AuxNs6901 h_step_36706 h_step_26997 u (aux_sym_4010 h_step_36706 h_step_26997 u) (aux_sym_8286 h_step_36706 h_step_26997 u) := of_zmod_lem_21 h_step_36706 h_step_26997
  have hzf : (fun v => z (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) = fun v => t.toNNReal •
      (zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_223 t lam e om n) (aux_sym_4010 h_step_36706 h_step_26997 (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) ⊞₂
        zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_66 t lam e om n) (aux_sym_8286 h_step_36706 h_step_26997 (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v))) := by
    funext v
    simp only [hz]
    rw [eq_of_zmod_lem_261 aux_sym_9860 h_step_51427 h_step_20570 hint h_step_53101 (hframe _)]
  have hnew := T.zmod_finset_fld_2 N hNN hN (aux_sym_4010 h_step_36706 h_step_26997) (aux_sym_8286 h_step_36706 h_step_26997)
    (fun v _ => hframe v)
  have h_step_3022 := H.le T.β.η T.β.aux_sym_4288
  rw [hzf] at h_step_3022
  rw [aux_sym_876 T.β.η] at h_step_3022

  have ha : ∀ _v : OnePoint (ZMod p), AuxNs5949 n (t.toNNReal • nnrealDef_223 t lam e om n) :=
    fun _ => of_nnreal_lem_395 h_step_51427 _
  have hc : ∀ _v : OnePoint (ZMod p), AuxNs5949 n (t.toNNReal • nnrealDef_66 t lam e om n) :=
    fun _ => of_nnreal_lem_395 h_step_20570 _
  have hac : ∀ (_v : OnePoint (ZMod p)) i, ∀ μ ∈ aux_decl_165 p,
      (t.toNNReal • nnrealDef_66 t lam e om n) i μ ≤ (t.toNNReal • nnrealDef_223 t lam e om n) i μ ∧
        (t.toNNReal • nnrealDef_223 t lam e om n) (i + 1) μ ≤ (t.toNNReal • nnrealDef_66 t lam e om n) i μ := by
    intro _ i μ hμ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left (hint i μ hμ).1 (by positivity),
      mul_le_mul_of_nonneg_left (hint i μ hμ).2 (by positivity)⟩
  have aux_sym_10764 := integral_finset_le_of_zmod_lem_3 aux_sym_9860 (N := N) (a := fun _ => t.toNNReal • nnrealDef_223 t lam e om n)
    (c := fun _ => t.toNNReal • nnrealDef_66 t lam e om n) ha hc (fun v i μ hμ => (hac v i μ hμ).1) h_step_53101
    (Z := fun _ : aux_sym_1797 => ()) (AuxNs325.aux_lem_29309 h_step_53101.1) (y := fun _ => 0) (fun _ _ => fun g _ => aux_sym_9332 g)
    OnePoint.infty
  have aux_sym_9320 : (fun v => zmodNnrealDef_14 aux_sym_9860 n ((fun _ => t.toNNReal • nnrealDef_223 t lam e om n) v)
      ((fun _ => t.toNNReal • nnrealDef_66 t lam e om n) v) h_step_36706 h_step_26997 v ⊞₂ (fun _ => (0 : W.M.F)) v) = z := by
    funext v
    simp only [aux_sym_4274, hz]
    exact aux_sym_9833.Cone.AuxStruct209.eq_of_zmod_nnreal_lem_53 aux_sym_9860 h_step_51427 h_step_20570 _ h_step_53101 v
  rw [aux_sym_9320, ← eq_of_zmod_lem_134 N z, AuxNs4528.aux_eq_lem_8989, AuxNs5099.aux_eq_zero_lem_2115, aux_eq_zero_lem_2150,
    ← integral_finset_mem_lem_4 hW ha hc hac] at aux_sym_10764

  have hdiff : ((fun _ => t.toNNReal • nnrealDef_223 t lam e om n) - fun _ => t.toNNReal • nnrealDef_66 t lam e om n) =
      fun (_ : OnePoint (ZMod p)) i ν => t.toNNReal * nnrealDef_223 t lam e om n i ν - t.toNNReal * nnrealDef_66 t lam e om n i ν := by
    funext v i ν
    rfl
  have h_step_1806 : integralZmodPrimeDef p n N (fun _ => t.toNNReal • nnrealDef_223 t lam e om n) (fun _ => t.toNNReal • nnrealDef_66 t lam e om n) =
      integralZmodNnrealDef N t lam e om n := by
    have hd' : ((fun _ => t.toNNReal • nnrealDef_223 t lam e om n) - fun _ => t.toNNReal • nnrealDef_66 t lam e om n) =
        fun (_ : OnePoint (ZMod p)) i ν => t.toNNReal * (nnrealDef_223 t lam e om n i ν - nnrealDef_66 t lam e om n i ν) := by
      rw [hdiff]
      funext v i ν
      rw [mul_tsub]
    unfold integralZmodPrimeDef integralZmodNnrealDef
    rw [hd', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_const_mul]

  have hA := aux_lem_30060 (N := N) hW ha hc hac
  have hC := aux_lem_5679 (N := N) hW ha hc hac
  have hCA := aux_le_lem_7058 (N := N) hW ha hc hac
  have hsum := sum_eq_lem_281 (N := N) ha hc hac
  have hsub := aux_eq_lem_9882 (N := N) ha hc hac
  have h_step_8739 : aux_decl_156 p n (zmodNnrealFinsetDef_12 N (fun _ => t.toNNReal • nnrealDef_223 t lam e om n) (fun _ => t.toNNReal • nnrealDef_66 t lam e om n)) (zmodNnrealFinsetDef_12 N (fun _ => t.toNNReal • nnrealDef_223 t lam e om n) (fun _ => t.toNNReal • nnrealDef_66 t lam e om n)) + aux_decl_156 p n (zmodNnrealFinsetDef_26 N (fun _ => t.toNNReal • nnrealDef_223 t lam e om n) (fun _ => t.toNNReal • nnrealDef_66 t lam e om n)) (zmodNnrealFinsetDef_26 N (fun _ => t.toNNReal • nnrealDef_223 t lam e om n) (fun _ => t.toNNReal • nnrealDef_66 t lam e om n)) =
      lam ^ 2 * (aux_decl_156 p n (fun i μ => pS t lam e om n i μ + nnrealDef_49 t lam e om i μ)
          (fun i μ => pS t lam e om n i μ + nnrealDef_49 t lam e om i μ) +
        aux_decl_156 p n (fun i μ => aux_sym_6561 t lam e om n i μ + nnrealDef_77 e om i μ) (fun i μ => aux_sym_6561 t lam e om n i μ + nnrealDef_77 e om i μ)) := by
    rw [← aux_lem_503 hW h]
    simp only [aux_decl_156]
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨aux_sym_4949, hBA⟩ := hA.2.1
    obtain ⟨aux_sym_8415, hBC⟩ := hC.2.1
    rw [of_measurable_nnreal_lem_2 (hA.1 m) ⟨aux_sym_4949, fun μ => hBA m μ⟩ (hC.1 m) ⟨aux_sym_8415, fun μ => hBC m μ⟩
      fun μ hμ => (hCA m μ hμ).1]
    congr 1
    · congr 1
      refine MeasurableMeasureNs18.eq_of_nnreal_lem_249 fun μ hμ => ?_
      have e1 : (zmodNnrealFinsetDef_12 N (fun _ => t.toNNReal • nnrealDef_223 t lam e om n) (fun _ => t.toNNReal • nnrealDef_66 t lam e om n) m + zmodNnrealFinsetDef_26 N (fun _ => t.toNNReal • nnrealDef_223 t lam e om n) (fun _ => t.toNNReal • nnrealDef_66 t lam e om n) m) μ = lam.toNNReal * (nnrealDef_223 t lam e om n m μ + nnrealDef_66 t lam e om n m μ) := by
        rw [Pi.add_apply, hsum m μ hμ]
        simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_const, hN, nsmul_eq_mul, h_step_35307]
        ring
      rw [e1]
    · congr 1
      refine MeasurableMeasureNs18.eq_of_nnreal_lem_249 fun μ hμ => ?_
      have e2 : (zmodNnrealFinsetDef_12 N (fun _ => t.toNNReal • nnrealDef_223 t lam e om n) (fun _ => t.toNNReal • nnrealDef_66 t lam e om n) m - zmodNnrealFinsetDef_26 N (fun _ => t.toNNReal • nnrealDef_223 t lam e om n) (fun _ => t.toNNReal • nnrealDef_66 t lam e om n) m) μ = nnrealDef_141 t lam e om n m μ := by
        rw [Pi.sub_apply, hsub m μ hμ, hdiff]
        exact of_zmod_prime_lem hW h N hN m (Finset.mem_range.1 hm) hμ
      rw [e2]
  rw [h_step_8739, h_step_1806] at aux_sym_10764

  have hQ := aux_sym_9833.Cone.AuxStruct209.eq_of_zmod_lem_171 aux_sym_9860 hpS h_step_32101 h_step_53101 OnePoint.infty
  have h_step_29713 : aux_sym_2804 T.β.η ≤ ε₁ + aux_sym_2804 (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 OnePoint.infty) := by
    rw [← AuxNs4528.aux_eq_lem_8989 T.β.η (aux_sym_138 (K := aux_sym_7932 p) p OnePoint.infty)]
    have h3 := dist_triangle (T.β.η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p OnePoint.infty))
      (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 OnePoint.infty) 0
    have h4 := T.β.dist_fld_5 OnePoint.infty
    show dist _ 0 ≤ ε₁ + dist _ 0
    linarith
  have hx0 := aux_sym_6881 (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 OnePoint.infty)
  have hy0 := aux_sym_6881 T.β.η
  have h_step_42628 : aux_sym_2804 (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 OnePoint.infty) ≤ M := by
    nlinarith
  have hy2 : aux_sym_2804 T.β.η ^ 2 ≤ (ε₁ + aux_sym_2804 (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 OnePoint.infty)) ^ 2 :=
    pow_le_pow_left₀ hy0 h_step_29713 2
  have h_step_28631 : aux_sym_2804 T.β.η ^ 2 ≤ aux_decl_156 p n (pS t lam e om n) (pS t lam e om n) +
      aux_decl_156 p n (aux_sym_6561 t lam e om n) (aux_sym_6561 t lam e om n) + 3 * M * ε₁ := by
    nlinarith [mul_le_mul_of_nonneg_left h_step_42628 hε₀, mul_le_mul_of_nonneg_left hε₁ hε₀]
  have hpb := aux_sym_9833.Cone.AuxStruct209.of_nnreal_lem_191 hpS h_step_46079
  have hqb := aux_sym_9833.Cone.AuxStruct209.of_nnreal_lem_191 h_step_32101 h_step_5450
  have g1 : aux_decl_156 p n (fun i μ => pS t lam e om n i μ + nnrealDef_49 t lam e om i μ) (fun i μ => pS t lam e om n i μ + nnrealDef_49 t lam e om i μ) = aux_decl_156 p n (pS t lam e om n) (fun i μ => pS t lam e om n i μ + nnrealDef_49 t lam e om i μ) +
      aux_decl_156 p n (nnrealDef_49 t lam e om) (fun i μ => pS t lam e om n i μ + nnrealDef_49 t lam e om i μ) :=
    eq_of_nnreal_lem_260 (p := p) hpS h_step_46079 hpb
  have g2 := eq_of_nnreal_lem_260 (p := p) hpS h_step_46079 hpS
  have aux_sym_8244 := eq_of_nnreal_lem_260 (p := p) hpS h_step_46079 h_step_46079
  have aux_sym_10718 : aux_decl_156 p n (fun i μ => aux_sym_6561 t lam e om n i μ + nnrealDef_77 e om i μ) (fun i μ => aux_sym_6561 t lam e om n i μ + nnrealDef_77 e om i μ) = aux_decl_156 p n (aux_sym_6561 t lam e om n) (fun i μ => aux_sym_6561 t lam e om n i μ + nnrealDef_77 e om i μ) +
      aux_decl_156 p n (nnrealDef_77 e om) (fun i μ => aux_sym_6561 t lam e om n i μ + nnrealDef_77 e om i μ) :=
    eq_of_nnreal_lem_260 (p := p) h_step_32101 h_step_5450 hqb
  have aux_sym_1654 := eq_of_nnreal_lem_260 (p := p) h_step_32101 h_step_5450 h_step_32101
  have aux_sym_4651 := eq_of_nnreal_lem_260 (p := p) h_step_32101 h_step_5450 h_step_5450
  have s1 := eq_of_nnreal_lem_319 (p := p) n (pS t lam e om n) (fun i μ => pS t lam e om n i μ + nnrealDef_49 t lam e om i μ)
  have s2 := eq_of_nnreal_lem_319 (p := p) n (nnrealDef_49 t lam e om) (fun i μ => pS t lam e om n i μ + nnrealDef_49 t lam e om i μ)
  have aux_sym_7098 := eq_of_nnreal_lem_319 (p := p) n (pS t lam e om n) (nnrealDef_49 t lam e om)
  have aux_sym_9858 := eq_of_nnreal_lem_319 (p := p) n (aux_sym_6561 t lam e om n) (fun i μ => aux_sym_6561 t lam e om n i μ + nnrealDef_77 e om i μ)
  have aux_sym_4813 := eq_of_nnreal_lem_319 (p := p) n (nnrealDef_77 e om) (fun i μ => aux_sym_6561 t lam e om n i μ + nnrealDef_77 e om i μ)
  have aux_sym_2697 := eq_of_nnreal_lem_319 (p := p) n (aux_sym_6561 t lam e om n) (nnrealDef_77 e om)
  have hip := hnew.trans h_step_3022
  have h_step_19227 : 0 ≤ lam ^ 2 := sq_nonneg lam
  have aux_sym_5336 := mul_le_mul_of_nonneg_left h_step_28631 h_step_19227
  have aux_sym_5555 := mul_le_mul_of_nonneg_left hip (by positivity : (0 : ℝ) ≤ 2 * lam)
  have aux_sym_3657 : lam ^ 2 * ε₁ ≤ lam ^ 2 * (M * ε₁) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hε₀ hM) h_step_19227
  have aux_sym_9236 : 0 ≤ lam ^ 2 * M * ε₁ := mul_nonneg (mul_nonneg h_step_19227 (by linarith)) hε₀
  have key : aux_decl_156 p n (fun i μ => pS t lam e om n i μ + nnrealDef_49 t lam e om i μ) (fun i μ => pS t lam e om n i μ + nnrealDef_49 t lam e om i μ) +
      aux_decl_156 p n (fun i μ => aux_sym_6561 t lam e om n i μ + nnrealDef_77 e om i μ) (fun i μ => aux_sym_6561 t lam e om n i μ + nnrealDef_77 e om i μ) - 2 * (aux_decl_156 p n (fun i μ => pS t lam e om n i μ + nnrealDef_49 t lam e om i μ) (pS t lam e om n) + aux_decl_156 p n (fun i μ => aux_sym_6561 t lam e om n i μ + nnrealDef_77 e om i μ) (aux_sym_6561 t lam e om n)) + (aux_decl_156 p n (pS t lam e om n) (pS t lam e om n) + aux_decl_156 p n (aux_sym_6561 t lam e om n) (aux_sym_6561 t lam e om n)) = (aux_decl_156 p n (nnrealDef_49 t lam e om) (nnrealDef_49 t lam e om) + aux_decl_156 p n (nnrealDef_77 e om) (nnrealDef_77 e om)) := by
    linarith
  have h_step_28296 : dist (aux_sym_8794 N z) (lam.toNNReal • T.β.η) ^ 2 ≤ lam ^ 2 * (aux_decl_156 p n (nnrealDef_49 t lam e om) (nnrealDef_49 t lam e om) +
      aux_decl_156 p n (nnrealDef_77 e om) (nnrealDef_77 e om)) + integralZmodNnrealDef N t lam e om n + 10 * lam ^ 2 * M * ε₁ := by
    rw [hd]
    linear_combination aux_sym_10764 + aux_sym_5336 + aux_sym_5555 + 2 * aux_sym_3657 + 5 * aux_sym_9236 + lam ^ 2 * key
  linear_combination h1 + h2 + (1 / 2 : ℝ) * sq_nonneg (aux_sym_2804 w - dist (aux_sym_8794 N z) (lam.toNNReal • T.β.η)) +
    (1 / 2 : ℝ) * h_step_28296

end aux_sym_9833
