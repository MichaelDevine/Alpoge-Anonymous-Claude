module
public import Proofs.Measure.MeasureSubgroupZmod9
public import Proofs.Measure.MeasureIntegralZmodLe7
public import Proofs.Measure.MeasureMatrixZmod32
public import Proofs.Measure.MeasureZmodPrime179
public import Proofs.Measure.MeasureZmodPrime178
public import Proofs.Measure.MeasureZmodPrime155

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone aux_sym_9833.AuxNs6633 aux_sym_9833.AuxNs1532

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} {aux_sym_9860 : aux_sym_10109 D} {n : ℕ}
  {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset aux_sym_247}
  {G : Subgroup auxDef_4947} [Fintype G] {Y N' H' : ℕ} {ε₁ δ' δ M η h_step_565 ζ : ℝ}

theorem zmod_eq_lem_125 :
    aux_sym_138 (K := aux_sym_7932 p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
  show OnePoint.map (algebraMap (ZMod p) (aux_sym_7932 p)) ((0 : ZMod p) : OnePoint (ZMod p)) = _
  simp only [OnePoint.map]
  exact congrArg Option.some (map_zero _)

omit [W.IsDense] in
theorem zmod_eq_of_nnreal_lem_4 (a c : ℕ → ℝ → ℝ≥0) (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) :
    zmodNnrealDef_14 aux_sym_9860 n a c E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = zmodPrimeNnrealDef_6 aux_sym_9860 n a E₁ ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n c E₂ := by
  have h : aux_sym_4010 (p := p) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = E₁ := by
    funext ω
    show E₁ ω + (((0 : ZMod p).val : ℕ) : ZMod (p ^ n)) * E₂ ω = E₁ ω
    simp
  show zmodPrimeNnrealDef_6 aux_sym_9860 n a (aux_sym_4010 E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) ⊞₂
    zmodPrimeNnrealDef_6 aux_sym_9860 n c (aux_sym_8286 E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) = _
  rw [h]
  rfl

theorem aux_le_lem_3361 (F : AuxNs6371 aux_sym_9860 n h_step_36706 h_step_26997 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_step_565 ζ) :
    aux_sym_2804 (zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_49 t lam e om) h_step_36706 ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_77 e om) h_step_26997) ≤ 6 * M ^ 2 := by
  have hb := aux_lem_1513 F.hyps
  have h1 := F.hSM
  have h2 := F.hn
  have h3 := F.hM
  refine le_of_zmod_log_lem_9 aux_sym_9860 F.hw F.hM F.hn F.hnp hb.1 hb.2 (fun i μ => ?_) (fun i μ => ?_) F.aux_sym_4795
  · have := (aux_le_lem_1851 F.hyps i μ).2.2.2.2.2.2.2.2.1
    show (aux_sym_9833.auxDef_4841 (auxDef_8876 t lam) e om i μ : ℝ) ≤ 4 * M
    linarith
  · have := (aux_le_lem_1851 F.hyps i μ).2.2.2.2.2.2.2.2.2
    show (aux_sym_9833.auxDef_2225 e om i μ : ℝ) ≤ 4 * M
    linarith

theorem aux_le_lem_10298 (F : AuxNs6371 aux_sym_9860 n h_step_36706 h_step_26997 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_step_565 ζ) :
    aux_decl_156 p n (nnrealDef_49 t lam e om) (nnrealDef_49 t lam e om) + aux_decl_156 p n (nnrealDef_77 e om) (nnrealDef_77 e om) ≤ 36 * M ^ 4 := by
  have hb := aux_lem_1513 F.hyps
  have h := Cone.AuxStruct209.eq_of_zmod_lem_171 aux_sym_9860 (a := nnrealDef_49 t lam e om) (c := nnrealDef_77 e om) hb.1 hb.2 F.aux_sym_4795
    ((0 : ZMod p) : OnePoint (ZMod p))
  rw [zmod_eq_of_nnreal_lem_4] at h
  have aux_sym_10106 := aux_le_lem_3361 F
  have h0 := aux_sym_6881 (zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_49 t lam e om) h_step_36706 ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_77 e om) h_step_26997)
  rw [← h]
  calc aux_sym_2804 (zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_49 t lam e om) h_step_36706 ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_77 e om) h_step_26997) ^ 2 ≤ (6 * M ^ 2) ^ 2 := by gcongr
    _ = 36 * M ^ 4 := by ring

theorem aux_eq_lem_6012 (g : auxDef_4947) : (⟨g, I₀⟩ : aux_sym_788).aux_sym_191 W = g • finsetDef_215 W I₀ := rfl

theorem aux_eq_lem_10570 (he : 0 ≤ e) : (AuxNs4213.aux_sym_5344 e).toNNReal = 1 / 2 + e.toNNReal := by
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (by unfold AuxNs4213.aux_sym_5344; positivity)]
  simp [AuxNs4213.aux_sym_5344, Real.coe_toNNReal _ he]

theorem dist_le_lem_41 (F : AuxNs6371 aux_sym_9860 n h_step_36706 h_step_26997 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_step_565 ζ)
    (θ : (Bool × Fin H') × G) (Z : W.M.F) (aux_sym_5944 : dist (aux_sym_9505 W (auxDef_13368 Y N' (AuxNs5259.aux_sym_118 Y H' θ.1))) Z ≤ η) :
    dist (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e Y N' H' I₀ G θ)
      (t.toNNReal • ((zmodNnrealDef_28 aux_sym_9860 n om h_step_36706 h_step_26997 ⊞₂ Z) ⊞₂ (1 / 2 + e.toNNReal) • ((θ.2 : auxDef_4947) • finsetDef_215 W I₀))) ≤
      t * η := by
  have ht := F.ht
  unfold subgroupZmodNnrealDef_2
  rw [aux_sym_10020.dist_eq_of_nnreal_lem, Real.coe_toNNReal _ (by linarith)]
  have h1 := dist_lem_19 (zmodNnrealDef_28 aux_sym_9860 n om h_step_36706 h_step_26997 ⊞₂ aux_sym_9505 W (auxDef_13368 Y N' (AuxNs5259.aux_sym_118 Y H' θ.1)))
    ((1 / 2 + e.toNNReal) • ((θ.2 : auxDef_4947) • finsetDef_215 W I₀)) (zmodNnrealDef_28 aux_sym_9860 n om h_step_36706 h_step_26997 ⊞₂ Z)
    ((1 / 2 + e.toNNReal) • ((θ.2 : auxDef_4947) • finsetDef_215 W I₀))
  have h2 := dist_lem_19 (zmodNnrealDef_28 aux_sym_9860 n om h_step_36706 h_step_26997) (aux_sym_9505 W (auxDef_13368 Y N' (AuxNs5259.aux_sym_118 Y H' θ.1))) (zmodNnrealDef_28 aux_sym_9860 n om h_step_36706 h_step_26997) Z
  rw [dist_self] at h1 h2
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem zmod_dist_le_lem_28 (F : AuxNs6371 aux_sym_9860 n h_step_36706 h_step_26997 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_step_565 ζ)
    (θ : (Bool × Fin H') × G) :
    ∃ y : W.M.F, AuxNs3134 y ∧ dist (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e Y N' H' I₀ G θ)
      (t.toNNReal • (((zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n)
          (fun o => h_step_36706 o + ((AuxNs5259.aux_sym_118 Y H' θ.1 : ℤ) : ZMod (p ^ n)) * h_step_26997 o) ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om h_step_26997) ⊞₂ y) ⊞₂
        (AuxNs4213.aux_sym_5344 e).toNNReal • (⟨(θ.2 : auxDef_4947), I₀⟩ : aux_sym_788).aux_sym_191 W)) ≤ t * η := by
  have hom : AuxNs5949 n om := by
    refine Cone.MeasureZmodNs46.of_nnreal_lem_328 F.hyps.aux_sym_3831 ?_
    have h1 := F.hyps.fld_2754
    have h2 : 0 < 1 / (2 * e) := by have := F.hyps.aux_sym_1729; positivity
    exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)
  rw [aux_eq_lem_6012, aux_eq_lem_10570 F.hyps.aux_sym_1729.le]
  have h_step_55150 : (p : ℤ) - Y ≤ H' := by
    have h1 : (p : ℝ) - Y ≤ H' := by
      have := mul_le_mul_of_nonneg_right F.hζ (Nat.cast_nonneg (α := ℝ) H')
      linarith [F.aux_sym_4677]
    exact_mod_cast h1
  have aux_sym_5173 : (Y : ℤ) ≤ p := by exact_mod_cast F.aux_sym_5173
  have hj := θ.1.2.isLt
  rcases hb : θ.1.1 with _ | _
  · have aux_sym_6589 : AuxNs5259.aux_sym_118 Y H' θ.1 = (θ.1.2 : ℤ) + 1 := by simp [AuxNs5259.aux_sym_118, hb]
    obtain ⟨aux_sym_6412⟩ := F.edges ((θ.1.2 : ℤ) + 1) (abs_le.mpr ⟨by    omega, by omega⟩)
      (abs_le.mpr ⟨by omega, by omega⟩)
    have hl : Loc aux_sym_6412.aux_sym_8101 := aux_sym_6412.aux_lem_22693.1.1.comp Prod.snd
    refine ⟨aux_sym_9505 W aux_sym_6412.aux_sym_8101, (aux_sym_9660 hl).aux_lem_32935 hl, ?_⟩
    rw [aux_sym_6589, ← (aux_sym_6412.zmod_of_nnreal_lem_16 aux_sym_9860 F.hw hom F.aux_sym_4795).1, zmod_of_nnreal_lem_11 aux_sym_9860 F.aux_sym_4795 hom]
    exact dist_le_lem_41 F θ _ (by rw [aux_sym_6589]; exact aux_sym_6412.aux_sym_3679)
  · have aux_sym_6589 : AuxNs5259.aux_sym_118 Y H' θ.1 = (Y : ℤ) + θ.1.2 + 1 - p + p := by simp [AuxNs5259.aux_sym_118, hb]
    obtain ⟨aux_sym_6412⟩ := F.edges ((Y : ℤ) + θ.1.2 + 1 - p) (abs_le.mpr ⟨by omega, by omega⟩)
      (abs_le.mpr ⟨by omega, by omega⟩)
    have hl : Loc aux_sym_6412.zmodDef_20 := aux_sym_6412.aux_lem_22693.2.1.comp Prod.snd
    have aux_sym_903 := (aux_sym_6412.zmod_of_nnreal_lem_16 aux_sym_9860 F.hw hom F.aux_sym_4795).2
    have h_step_42453 := aux_sym_6412.aux_sym_827
    refine ⟨aux_sym_9505 W aux_sym_6412.zmodDef_20, (aux_sym_9660 hl).aux_lem_32935 hl, ?_⟩
    rw [aux_sym_6589, ← aux_sym_903, zmod_of_nnreal_lem_11 aux_sym_9860 F.aux_sym_4795 hom]
    exact dist_le_lem_41 F θ _ (by rw [aux_sym_6589]; exact h_step_42453)

end aux_sym_9833
