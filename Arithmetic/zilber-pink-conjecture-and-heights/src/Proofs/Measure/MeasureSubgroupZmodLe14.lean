module
public import Proofs.Measure.MeasureSubgroupZmod6
public import Proofs.Measure.MeasureAlgHomSubgroupEq2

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

theorem aux_le_lem_3361 (F : SubgroupZmodDistStruct aux_sym_9860 n h_step_36706 h_step_26997 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_step_565 ζ ρ) :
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

theorem aux_le_lem_10298 (F : SubgroupZmodDistStruct aux_sym_9860 n h_step_36706 h_step_26997 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_step_565 ζ ρ) :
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

theorem dist_le_lem_41 (F : SubgroupZmodDistStruct aux_sym_9860 n h_step_36706 h_step_26997 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_step_565 ζ ρ) (θ : Θ × G) (Z : W.M.F) (aux_sym_5944 : dist (aux_sym_9505 W (Lv (ν θ.1))) Z ≤ η) :
    dist (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e I₀ G (Lv ∘ ν) θ)
      (t.toNNReal • ((zmodNnrealDef_28 aux_sym_9860 n om h_step_36706 h_step_26997 ⊞₂ Z) ⊞₂ (1 / 2 + e.toNNReal) • ((θ.2 : auxDef_4947) • finsetDef_215 W I₀))) ≤
      t * η := by
  have ht := F.ht
  unfold subgroupZmodNnrealDef_2
  rw [aux_sym_10020.dist_eq_of_nnreal_lem, Real.coe_toNNReal _ (by linarith)]
  have h1 := dist_lem_19 (zmodNnrealDef_28 aux_sym_9860 n om h_step_36706 h_step_26997 ⊞₂ aux_sym_9505 W ((Lv ∘ ν) θ.1))
    ((1 / 2 + e.toNNReal) • ((θ.2 : auxDef_4947) • finsetDef_215 W I₀)) (zmodNnrealDef_28 aux_sym_9860 n om h_step_36706 h_step_26997 ⊞₂ Z)
    ((1 / 2 + e.toNNReal) • ((θ.2 : auxDef_4947) • finsetDef_215 W I₀))
  have h2 := dist_lem_19 (zmodNnrealDef_28 aux_sym_9860 n om h_step_36706 h_step_26997) (aux_sym_9505 W ((Lv ∘ ν) θ.1)) (zmodNnrealDef_28 aux_sym_9860 n om h_step_36706 h_step_26997) Z
  have hZ' : dist (aux_sym_9505 W ((Lv ∘ ν) θ.1)) Z ≤ η := aux_sym_5944
  rw [dist_self] at h1 h2
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem zmod_dist_le_lem_28 (F : SubgroupZmodDistStruct aux_sym_9860 n h_step_36706 h_step_26997 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_step_565 ζ ρ) (θ : Θ × G) :
    ∃ y : W.M.F, AuxNs3134 y ∧ dist (subgroupZmodNnrealDef_2 aux_sym_9860 n om h_step_36706 h_step_26997 t e I₀ G (Lv ∘ ν) θ)
      (t.toNNReal • (((zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n)
          (fun o => h_step_36706 o + ((sl (ν θ.1) : ℤ) : ZMod (p ^ n)) * h_step_26997 o) ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om h_step_26997) ⊞₂ y) ⊞₂
        (AuxNs4213.aux_sym_5344 e).toNNReal • (⟨(θ.2 : auxDef_4947), I₀⟩ : aux_sym_788).aux_sym_191 W)) ≤ t * η := by
  have hom : AuxNs5949 n om := by
    refine Cone.MeasureZmodNs46.of_nnreal_lem_328 F.hyps.aux_sym_3831 ?_
    have h1 := F.hyps.fld_2754
    have h2 : 0 < 1 / (2 * e) := by have := F.hyps.aux_sym_1729; positivity
    exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)
  rw [aux_eq_lem_6012, aux_eq_lem_10570 F.hyps.aux_sym_1729.le]
  obtain ⟨v, L', h⟩ := F.lifts.fld_192 θ.1
  rcases h with ⟨aux_sym_6589, ⟨aux_sym_6412⟩⟩ | ⟨aux_sym_6589, ⟨aux_sym_6412⟩⟩
  · have hl : Loc aux_sym_6412.aux_sym_8101 := aux_sym_6412.aux_lem_22693.1.1.comp Prod.snd
    refine ⟨aux_sym_9505 W aux_sym_6412.aux_sym_8101, (aux_sym_9660 hl).aux_lem_32935 hl, ?_⟩
    rw [← aux_sym_6589, ← (aux_sym_6412.zmod_of_nnreal_lem_16 aux_sym_9860 F.hw hom F.aux_sym_4795).1, zmod_of_nnreal_lem_11 aux_sym_9860 F.aux_sym_4795 hom]
    exact dist_le_lem_41 F θ _ aux_sym_6412.aux_sym_3679
  · have hl : Loc aux_sym_6412.zmodDef_20 := aux_sym_6412.aux_lem_22693.2.1.comp Prod.snd
    refine ⟨aux_sym_9505 W aux_sym_6412.zmodDef_20, (aux_sym_9660 hl).aux_lem_32935 hl, ?_⟩
    rw [← aux_sym_6589, ← (aux_sym_6412.zmod_of_nnreal_lem_16 aux_sym_9860 F.hw hom F.aux_sym_4795).2, zmod_of_nnreal_lem_11 aux_sym_9860 F.aux_sym_4795 hom]
    exact dist_le_lem_41 F θ _ aux_sym_6412.aux_sym_827

end aux_sym_9833.Field.AuxNs305.AuxStruct27
