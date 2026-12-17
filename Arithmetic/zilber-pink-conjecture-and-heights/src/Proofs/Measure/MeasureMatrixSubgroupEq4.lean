module
public import Proofs.Measure.MeasureIntegralZmodDefs3
public import Proofs.Measure.MeasureSubgroupZmod7
public import Proofs.Measure.MeasureIntegralZmodLe7
public import Proofs.Measure.MeasureZmodPrimeLe84
public import Proofs.Measure.MeasureZmodPrime178
public import Proofs.Measure.MeasurableMeasureMatrixEq10
public import Proofs.Measure.MeasureZmodPrime179
public import Proofs.Measure.MeasureZmodPrime163
public import Proofs.Measure.MeasureMatrixZmod28
public import Proofs.Measure.MeasurableMeasureZmodLt4
public import Proofs.Finset.NnrealFinsetCard19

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

theorem aux_eq_lem_4005 (x y : W.M.F) :
    AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) (x ⊞₂ y) = AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) x ⊞₂ AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) y := by
  have hiso : Isometry (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) : W.M.F → aux_sym_3096 p W.M) := by
    refine Isometry.of_dist_eq fun a b => ?_
    have h1 := dist_lem (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) a) (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) b)
    have h2 := dist_lem a b
    rw [← aux_sym_2604, ← aux_sym_2604, AuxNs4528.aux_eq_lem_8995, AuxNs4528.aux_eq_lem_8995, AuxNs4528.aux_eq_lem_8995] at h1
    rw [← aux_sym_2604, ← aux_sym_2604] at h2
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (h1.trans h2.symm)
  exact eq_of_dist_nnreal_lem_2 hiso.lipschitz (fun a z => AuxNs4528.eq_of_nnreal_lem_331 z a) (hiso.dist_eq x y)

theorem aux_le_lem_3726 (x y : W.M.F) : aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  have h := dist_lem_19 x y 0 0
  rw [aux_sym_4274] at h
  exact h

theorem aux_le_lem_6715 {R P ε₁ η θ δ M : ℝ} (h_step_2433 : R ^ 2 = P) (h_step_12408 : 0 ≤ R) (hR : R ≤ 12 * M ^ 2) (hε0 : 0 ≤ ε₁)
    (hη : 0 ≤ η) (h_step_29779 : η + ε₁ ≤ 1) (h_step_54337 : 0 ≤ θ) (h_step_37396 : θ ≤ 1) (hδ : δ ≤ ε₁) (hM : 1 ≤ M) :
    (R + ε₁) ^ 2 - P + 2 * (ε₁ + θ * δ + (6 * M ^ 2 + M) * ε₁ + 6 * θ * η * M ^ 2 + θ * M * ε₁ +
      2 * η * (R + ε₁)) ≤ 200 * M ^ 2 * (η + ε₁) := by
  have aux_sym_7333 : 0 ≤ M := by linarith
  have aux_sym_3785 : ε₁ ≤ 1 := by linarith
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  have h_step_24407 : M ≤ M ^ 2 := by nlinarith
  have aux_sym_5336 : R * ε₁ ≤ 12 * M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right hR hε0
  have aux_sym_5555 : η * R ≤ η * (12 * M ^ 2) := mul_le_mul_of_nonneg_left hR hη
  have aux_sym_3657 : ε₁ * ε₁ ≤ M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right (by linarith) hε0
  have aux_sym_10616 : θ * δ ≤ θ * ε₁ := mul_le_mul_of_nonneg_left hδ h_step_54337
  have aux_sym_10527 : θ * ε₁ ≤ 1 * ε₁ := mul_le_mul_of_nonneg_right h_step_37396 hε0
  have aux_sym_4183 : θ * (η * M ^ 2) ≤ 1 * (η * M ^ 2) := mul_le_mul_of_nonneg_right h_step_37396 (mul_nonneg hη (sq_nonneg M))
  have aux_sym_7150 : θ * (M * ε₁) ≤ 1 * (M * ε₁) := mul_le_mul_of_nonneg_right h_step_37396 (mul_nonneg aux_sym_7333 hε0)
  have aux_sym_9378 : M * ε₁ ≤ M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right h_step_24407 hε0
  have aux_sym_7587 : η * ε₁ ≤ η * M ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hη
  have aux_sym_1301 : 1 * ε₁ ≤ M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right hM2 hε0
  have aux_sym_1847 : 1 * η ≤ M ^ 2 * η := mul_le_mul_of_nonneg_right hM2 hη
  linarith

theorem aux_le_lem_1817 {t d b c c' P R ε E B : ℝ} (ht : 0 ≤ t) (h1 : d ^ 2 ≤ P) (h2 : b ^ 2 ≤ (R + ε) ^ 2)
    (h3 : t * (P - E) ≤ c' - c) (h4 : (R + ε) ^ 2 - P + 2 * E ≤ B) :
    (t * d) ^ 2 + (t * b) ^ 2 - 2 * (t * c' - t * c) ≤ t ^ 2 * B := by
  have t2 : 0 ≤ t ^ 2 := sq_nonneg t
  have r1 := mul_le_mul_of_nonneg_left h1 t2
  have r2 := mul_le_mul_of_nonneg_left h2 t2
  have aux_sym_1252 := mul_le_mul_of_nonneg_left h3 ht
  have aux_sym_8663 := mul_le_mul_of_nonneg_left h4 t2
  nlinarith

theorem le_of_zmod_nnreal_lem_2 {n : ℕ} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {ε δ : ℝ}
    (β : dist_sum_aux aux_sym_9860 n E₁ E₂ A C ε δ) (I₀ : Finset aux_sym_247) (g : auxDef_4947) {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) :
    -aux_sym_127 p n A - aux_sym_127 p n C - δ ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) (g • finsetDef_215 W I₀)) β.η := by
  obtain ⟨B, u, -, hu, hg⟩ := aux_eq_lem_10470 (W := W) (I₀ := I₀) (g := g) aux_sym_5944
  rw [hg, aux_eq_lem_4005, aux_sym_876]
  have h1 := aux_lem_27896 β.η (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) u) (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) (B.aux_sym_191 W))
  have h2 := β.pos u hu
  have h3 := β.neg B
  rw [aux_sym_876] at h2 h3
  linarith

theorem le_of_subgroup_zmod_lem (hw : auxDef_5356) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : NnrealStruct4 t lam e S k i₀ n om) {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)} {N' : Finset (OnePoint (ZMod p))} {ε₁ δ M η : ℝ}
    (T : ZmodNnrealFinsetStruct aux_sym_9860 n h_step_36706 h_step_26997 t lam e k om N' ε₁ δ) (hδ : δ ≤ ε₁) (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M)
    (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t) (hη : 0 ≤ η) (h_step_29779 : η + ε₁ ≤ 1)
    {s : OnePoint (ZMod p)} (hs : s ∉ N') {L L' : aux_sym_1797 → ZMod (p ^ n)} (hF : AuxNs6901 h_step_36706 h_step_26997 s L L')
    {Δ : Type} [Fintype Δ] {Z : aux_sym_1797 → Δ} (aux_sym_5944 : AuxNs2909 (aux_sym_352 (aux_sym_352 h_step_36706 h_step_26997) Z))
    {I₀ : Finset aux_sym_247} {G : Subgroup auxDef_4947} [Fintype G] (hG : ∀ g ∈ G, aux_decl_574 g (aux_sym_9859 I₀) = aux_sym_9859 I₀) (w : aux_sym_3096 p W.M)
    (hz : AuxNs3398 I₀ η ((zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') ⊞₂ aux_sym_9505 W Z))
    (aux_sym_4066 : aux_sym_2804 (aux_sym_9505 W (aux_sym_9859 I₀)) ≤ M) (h_step_39879 : aux_sym_2804 (aux_sym_9505 W Z) ≤ M)
    (h_step_33908 : ∀ s' : OnePoint (ZMod p), aux_sym_127 p n (pS t lam e om n) + aux_sym_127 p n (aux_sym_6561 t lam e om n) - 6 * η * M ^ 2 ≤
      aux_sym_6129 (aux_sym_9505 W (aux_sym_9859 I₀)) (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s')) {θ : ℝ≥0} (hθ : θ ≤ 1) :
    subgroupZmodNnrealDef_3 I₀ G s t.toNNReal w θ ((zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') ⊞₂ aux_sym_9505 W Z) ≤
      subgroupZmodNnrealDef_3 I₀ G s t.toNNReal w θ
          ((zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_5446 t lam e om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_222 t lam e om n) L') ⊞₂ aux_sym_9505 W Z) -
        t * aux_sym_6129 T.β.η w + t * aux_sym_2804 w * √(200 * M ^ 2 * (η + ε₁)) := by
  classical
  obtain ⟨hE, h_step_18853, h_step_5212⟩ := aux_sym_3104.1 aux_sym_5944
  have h_step_14446 : AuxNs2909 (aux_sym_352 L L') := AuxNs4250.AuxNs6901.aux_sym_4795 hF hE
  obtain ⟨hL₁, hL₂, h_step_23094⟩ := aux_sym_3104.1 h_step_14446
  have aux_sym_9449 : 0 ≤ t := by linarith
  have h_step_10498 : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t aux_sym_9449
  have aux_sym_7333 : 0 ≤ M := by linarith
  have h_step_54337 : (0 : ℝ) ≤ θ := θ.2
  have h_step_37396 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have hε0 : 0 ≤ ε₁ := dist_nonneg.trans (T.β.dist_fld_5 s)
  have hi₀ : i₀ ≤ n := by
    have h1 := h.fld_2754
    have h2 : (0 : ℝ) ≤ 1 / (2 * e) := by have := h.aux_sym_1729; positivity
    exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith)
  have hom : AuxNs5949 n om :=
    ⟨h.aux_sym_3831.1, h.aux_sym_3831.2.1, h.aux_sym_3831.2.2.1, fun m hm => h.aux_sym_3831.2.2.2 m (hi₀.trans hm)⟩
  obtain ⟨-, -, h_step_28783, haN⟩ := aux_lem_3743 h
  have h_step_13127 := (aux_lem_14819 h).2.2.1
  obtain ⟨hpS, h_step_32101, -, -⟩ := aux_lem_19954 h
  have hqp : ∀ m, ∀ μ ∈ aux_decl_165 p, aux_sym_6561 t lam e om n m μ ≤ pS t lam e om n m μ ∧
      pS t lam e om n (m + 1) μ ≤ aux_sym_6561 t lam e om n m μ := fun m μ hμ =>
    (aux_sym_10025 h m (MeasurableMeasureNs96.aux_lt_lem_139 hμ)).1
  have hca : ∀ m, ∀ μ ∈ aux_decl_165 p, om m μ ≤ auxDef_8061 om n m μ := fun m μ _ => by
    unfold auxDef_8061
    split_ifs with hm
    · exact le_self_add
    · simp [hom.2.2.2 m (not_lt.1 hm)]
  have h_step_34045 : ∀ i μ, (auxDef_8061 om n i μ : ℝ) ≤ 4 * M ∧ (om i μ : ℝ) ≤ 4 * M ∧
      (aux_sym_5446 t lam e om n i μ : ℝ) ≤ 4 * M ∧ (auxDef_222 t lam e om n i μ : ℝ) ≤ 4 * M := by
    intro i μ
    have hb := aux_le_lem_1851 h i μ
    have ho := h.aux_sym_9560 i μ
    have hB : S + n + 2 ≤ 4 * M := by linarith
    refine ⟨?_, by linarith, ?_, hb.2.2.2.2.2.2.2.1.trans hB⟩
    · unfold auxDef_8061
      split_ifs
      · push_cast; linarith
      · simp; linarith
    · unfold aux_sym_5446
      split_ifs
      · exact hb.2.2.2.2.2.2.1.trans hB
      · simp; linarith
  have hny : aux_sym_2804 (zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') ≤ 6 * M ^ 2 :=
    le_of_zmod_log_lem_9 aux_sym_9860 hw hM hn hnp h_step_28783 hom (fun i μ => (h_step_34045 i μ).1) (fun i μ => (h_step_34045 i μ).2.1) h_step_14446
  have h_step_9298 : aux_sym_2804 (zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_5446 t lam e om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_222 t lam e om n) L') ≤ 6 * M ^ 2 :=
    le_of_zmod_log_lem_9 aux_sym_9860 hw hM hn hnp haN h_step_13127 (fun i μ => (h_step_34045 i μ).2.2.1) (fun i μ => (h_step_34045 i μ).2.2.2) h_step_14446
  have h_step_46828 : ∀ {a : ℕ → ℝ → ℝ≥0}, AuxNs5949 n a → aux_sym_34 L (zmodPrimeNnrealDef_6 aux_sym_9860 n a L) := fun ha =>
    ((aux_sym_9860.aux_lem_5543 hL₁).2 _ (aux_sym_6999 aux_sym_9860 ha)).2
  have h_step_7432 : ∀ {a : ℕ → ℝ → ℝ≥0}, AuxNs5949 n a → aux_sym_34 L' (zmodPrimeNnrealDef_6 aux_sym_9860 n a L') := fun ha =>
    ((aux_sym_9860.aux_lem_5543 hL₂).2 _ (aux_sym_6999 aux_sym_9860 ha)).2
  have hsum : AuxNs3846 (zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_5446 t lam e om n) L) := by
    rw [← aux_eq_lem_14879 aux_sym_9860 h_step_28783 haN hL₁]
    exact (aux_sym_460 aux_sym_9860 (AuxNs2527.aux_lem_8366 h_step_28783 haN)).aux_sym_3123 _ hL₁
  obtain ⟨hd, -, -⟩ := dist_eq_lem_155 h_step_23094 ((aux_sym_460 aux_sym_9860 h_step_28783).aux_sym_3123 _ hL₁) ((aux_sym_460 aux_sym_9860 haN).aux_sym_3123 _ hL₁) hsum
    (h_step_46828 h_step_28783) (h_step_46828 haN) (h_step_7432 hom) (h_step_7432 h_step_13127)
  have hdc : ∀ {a b : ℕ → ℝ → ℝ≥0}, AuxNs5949 n a → AuxNs5949 n b → aux_sym_6029 p n a b = aux_sym_6029 p n b a := fun ha hb => by
    rw [← dist_eq_lem_91 aux_sym_9860 ha hb hL₁, ← dist_eq_lem_91 aux_sym_9860 hb ha hL₁, dist_comm]
  obtain ⟨h_step_45986, hp2, aux_sym_5010⟩ := AuxNs1532.aux_sym_7026 (p := p) hw h
  have hD : dist (zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') (zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_5446 t lam e om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_222 t lam e om n) L') ^ 2 = (aux_decl_156 p n (pS t lam e om n) (pS t lam e om n) + aux_decl_156 p n (aux_sym_6561 t lam e om n) (aux_sym_6561 t lam e om n)) := by
    rw [hd, dist_eq_lem_91 aux_sym_9860 h_step_28783 haN hL₁, dist_eq_lem_91 aux_sym_9860 hom h_step_13127 hL₂, hp2, aux_sym_5010, hdc h_step_13127 hom, hdc haN h_step_28783]
    ring
  obtain ⟨s', hs'⟩ : ∃ v : OnePoint (ZMod p), v ≠ s := by
    by_cases aux_sym_6589 : s = OnePoint.infty
    · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), by rw [aux_sym_6589]; exact OnePoint.coe_ne_infty 0⟩
    · exact ⟨OnePoint.infty, fun h => aux_sym_6589 h.symm⟩
  have aux_sym_8683 : aux_sym_138 (K := aux_sym_7932 p) p s ≠ aux_sym_138 (K := aux_sym_7932 p) p s' := fun h =>
    hs' ((aux_sym_138 (K := aux_sym_7932 p) p).injective h).symm
  have hX2 : aux_sym_2804 (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s') ^ 2 = (aux_decl_156 p n (pS t lam e om n) (pS t lam e om n) + aux_decl_156 p n (aux_sym_6561 t lam e om n) (aux_sym_6561 t lam e om n)) := by
    rw [← aux_sym_2604, eq_of_zmod_lem_341 aux_sym_9860 hpS hpS h_step_32101 h_step_32101 (fun m μ hμ => (hqp m μ hμ).1) (fun m μ hμ => (hqp m μ hμ).1) hE s']
  have hR : aux_sym_2804 (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s') ≤ 12 * M ^ 2 := by
    have h1 : dist (zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') (zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_5446 t lam e om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_222 t lam e om n) L') ≤ aux_sym_2804 (zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') + aux_sym_2804 (zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_5446 t lam e om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_222 t lam e om n) L') := by
      have h0 := dist_triangle (zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') 0 (zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_5446 t lam e om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_222 t lam e om n) L')
      rw [dist_comm (0 : W.M.F)] at h0
      exact h0
    have h2 : aux_sym_2804 (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s') = dist (zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') (zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_5446 t lam e om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_222 t lam e om n) L') :=
      (pow_left_inj₀ (aux_sym_6881 _) dist_nonneg two_ne_zero).1 (hX2.trans hD.symm)
    linarith
  have h_step_35875 : AuxNs3846 (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s') ∧ aux_sym_34 (aux_sym_352 h_step_36706 h_step_26997) (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s') := AuxStruct209.of_zmod_lem_230 aux_sym_9860 hpS h_step_32101 hE s'
  have hYX : aux_sym_6129 (zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s') = aux_sym_8378 p t lam e om n (auxDef_8061 om n) om := by
    rw [finset_sum_mem_of_zmod_lem aux_sym_9860 h_step_28783 hom hpS h_step_32101 hca hqp hE hF hs']
    unfold aux_sym_8378
    have e2 : ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (auxDef_8061 om n m ⊓ om m))
        (aux_sym_9833.aux_sym_23 p (pS t lam e om n m - aux_sym_6561 t lam e om n m)) =
        ∑ i ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (om i)) (aux_sym_9833.aux_sym_23 p (aux_sym_2121 t lam e om n i)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have h1 : auxDef_8061 om n m ⊓ om m = om m := by
        funext μ
        simp only [Pi.inf_apply, auxDef_8061, if_pos (Finset.mem_range.1 hm)]
        exact inf_eq_right.2 le_self_add
      rw [h1]
      rfl
    rw [e2]
    rfl
  have h_step_55675 : auxDef_10189 L (aux_sym_352 h_step_36706 h_step_26997) ∧ auxDef_10189 L' (aux_sym_352 h_step_36706 h_step_26997) := by
    rcases id hF with ⟨g, -, hL, hL', -⟩
    refine ⟨fun ω ω' hω => ?_, fun ω ω' hω => ?_⟩ <;>
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hω
      simp only [hL, hL', aux_sym_378, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, h1, h2]
  have h_step_17879 : aux_sym_34 (aux_sym_352 h_step_36706 h_step_26997) (zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') :=
    (aux_lem_5172 (aux_sym_352 h_step_36706 h_step_26997)).1.box _ (aux_sym_34.mono (h_step_46828 h_step_28783) h_step_55675.1) _ (aux_sym_34.mono (h_step_7432 hom) h_step_55675.2)
  have h_step_37468 : aux_sym_6129 ((zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') ⊞₂ aux_sym_9505 W Z) (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s') = aux_sym_6129 (zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s') := by
    have h0 := (dist_eq_lem_155 h_step_5212.symm (aux_lem_13361 h_step_18853.1) aux_sym_4366.aux_sym_610
      (by rw [aux_sym_4274]; exact aux_lem_13361 h_step_18853.1) (aux_sym_9660 h_step_18853.1) ((aux_lem_5172 Z).1.zero) h_step_17879 h_step_35875.2).2.1
    rw [aux_eq_zero_lem_235, zero_add, aux_sym_3680] at h0
    rw [aux_sym_7494 (zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') (aux_sym_9505 W Z), h0]
  have aux_sym_10764 : ∀ g : G, AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p s) (t.toNNReal • (((zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') ⊞₂ aux_sym_9505 W Z) ⊞₂ θ • ((g : auxDef_4947) • finsetDef_215 W I₀))) T.β.η - T.β.η.aux_sym_92 ≤ t * (aux_sym_8378 p t lam e om n (auxDef_8061 om n) om + (6 * M ^ 2 + M) * ε₁ - θ * ((aux_sym_127 p n (pS t lam e om n) + aux_sym_127 p n (aux_sym_6561 t lam e om n)) - 6 * η * M ^ 2) + θ * M * ε₁ + 2 * η * (aux_sym_2804 (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s') + ε₁)) := by
    intro g
    have h2 := aux_sym_1955 p aux_sym_8683 (t.toNNReal • (((zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') ⊞₂ aux_sym_9505 W Z) ⊞₂ θ • ((g : auxDef_4947) • finsetDef_215 W I₀))) 0 T.β.aux_sym_4288
    rw [AuxNs4528.aux_eq_zero_lem_1836, aux_sym_4274, add_zero] at h2
    have h3 := AuxNs4528.aux_le_lem_412 T.β.η (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) (t.toNNReal • (((zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') ⊞₂ aux_sym_9505 W Z) ⊞₂ θ • ((g : auxDef_4947) • finsetDef_215 W I₀)))) (aux_sym_138 (K := aux_sym_7932 p) p s')
    rw [AuxNs4528.aux_eq_lem_12057, aux_sym_876 (T.β.η.aux_sym_347 _), aux_sym_1725, h_step_10498] at h3
    have h4 := le_of_nnreal_lem_35 (hG g g.2) hz θ (y := (T.β.η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s')))
    have hfX : dist (T.β.η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s')) (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s') ≤ ε₁ := T.β.dist_fld_5 s'
    have h5 := (abs_le.1 (aux_le_lem_3977 ((zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') ⊞₂ aux_sym_9505 W Z) (T.β.η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s')) (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s'))).2
    have aux_sym_10106 := (abs_le.1 (aux_le_lem_3977 (aux_sym_9505 W (aux_sym_9859 I₀)) (T.β.η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s')) (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s'))).1
    have hnz : aux_sym_2804 ((zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') ⊞₂ aux_sym_9505 W Z) ≤ 6 * M ^ 2 + M := (aux_le_lem_3726 _ _).trans (by linarith)
    have aux_sym_6672 : aux_sym_2804 (T.β.η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s')) ≤ dist (T.β.η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s')) (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s') + aux_sym_2804 (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s') := dist_triangle _ _ _
    have e1 : aux_sym_2804 ((zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') ⊞₂ aux_sym_9505 W Z) * dist (T.β.η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s')) (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s') ≤ (6 * M ^ 2 + M) * ε₁ :=
      mul_le_mul hnz hfX dist_nonneg (by positivity)
    have e2 : aux_sym_2804 (aux_sym_9505 W (aux_sym_9859 I₀)) * dist (T.β.η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s')) (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s') ≤ M * ε₁ := mul_le_mul aux_sym_4066 hfX dist_nonneg aux_sym_7333
    have aux_sym_7858 := h_step_33908 s'
    rw [h_step_37468, hYX] at h5
    have aux_sym_755 : aux_sym_6129 (((zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') ⊞₂ aux_sym_9505 W Z) ⊞₂ θ • ((g : auxDef_4947) • finsetDef_215 W I₀)) (T.β.η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s')) ≤ (aux_sym_8378 p t lam e om n (auxDef_8061 om n) om + (6 * M ^ 2 + M) * ε₁ - θ * ((aux_sym_127 p n (pS t lam e om n) + aux_sym_127 p n (aux_sym_6561 t lam e om n)) - 6 * η * M ^ 2) + θ * M * ε₁ + 2 * η * (aux_sym_2804 (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s') + ε₁)) := by
      have m1 := mul_le_mul_of_nonneg_left
        (show (aux_sym_127 p n (pS t lam e om n) + aux_sym_127 p n (aux_sym_6561 t lam e om n)) - 6 * η * M ^ 2 - M * ε₁ ≤ aux_sym_6129 (aux_sym_9505 W (aux_sym_9859 I₀)) (T.β.η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s')) by linarith) h_step_54337
      have aux_sym_1112 := mul_le_mul_of_nonneg_left (show aux_sym_2804 (T.β.η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s')) ≤ aux_sym_2804 (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s') + ε₁ by linarith)
        (show (0 : ℝ) ≤ 2 * η by linarith)
      linarith
    have aux_sym_9946 := mul_le_mul_of_nonneg_left aux_sym_755 aux_sym_9449
    linarith
  have aux_sym_8976 : ∀ g : G, t * (aux_sym_8378 p t lam e om n (aux_sym_5446 t lam e om n) (auxDef_222 t lam e om n) - ε₁) + t * θ * (-aux_sym_127 p n (pS t lam e om n) - aux_sym_127 p n (aux_sym_6561 t lam e om n) - δ) ≤
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p s) (t.toNNReal • (((zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_5446 t lam e om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_222 t lam e om n) L') ⊞₂ aux_sym_9505 W Z) ⊞₂ θ • ((g : auxDef_4947) • finsetDef_215 W I₀))) T.β.η - T.β.η.aux_sym_92 := by
    intro g
    have hr := T.aux_sym_7026 s hs L L' hF
    simp only [AuxNs4528.AuxNs6552, Finset.sum_singleton] at hr
    rw [aux_sym_7451, aux_sym_7451]
    have c1 := AuxNs4528.aux_le_lem_10053 T.β.η (aux_sym_138 (K := aux_sym_7932 p) p s) (t.toNNReal • (zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_5446 t lam e om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_222 t lam e om n) L') ⊞₂ t.toNNReal • aux_sym_9505 W Z)
      (t.toNNReal • (θ • ((g : auxDef_4947) • finsetDef_215 W I₀)))
    have c2 := AuxNs4528.aux_le_lem_10053 T.β.η (aux_sym_138 (K := aux_sym_7932 p) p s) (t.toNNReal • (zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_5446 t lam e om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_222 t lam e om n) L')) (t.toNNReal • aux_sym_9505 W Z)
    have h_step_50881 : 0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) (t.toNNReal • aux_sym_9505 W Z)) T.β.η := by
      rw [AuxNs4528.eq_of_nnreal_lem_331, aux_sym_1725]
      exact mul_nonneg (NNReal.coe_nonneg _) (T.β.pos _ (aux_sym_34.aux_lem_32935 (aux_sym_9660 h_step_18853.1) h_step_18853.1))
    have hng : aux_sym_6129 (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) (t.toNNReal • (θ • ((g : auxDef_4947) • finsetDef_215 W I₀)))) T.β.η =
        t * θ * aux_sym_6129 (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) ((g : auxDef_4947) • finsetDef_215 W I₀)) T.β.η := by
      rw [AuxNs4528.eq_of_nnreal_lem_331, AuxNs4528.eq_of_nnreal_lem_331, aux_sym_1725, aux_sym_1725, h_step_10498]
      ring
    have hn := le_of_zmod_nnreal_lem_2 aux_sym_9860 T.β I₀ (g : auxDef_4947) h_step_18853.1
    have hn' := mul_le_mul_of_nonneg_left hn (mul_nonneg aux_sym_9449 h_step_54337)
    linarith
  have aux_sym_9620 := aux_le_lem_6715 hX2 (aux_sym_6881 _) hR hε0 hη h_step_29779 h_step_54337 h_step_37396 hδ hM
  have hgb : ∀ g : G, AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p s) (t.toNNReal • (((zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') ⊞₂ aux_sym_9505 W Z) ⊞₂ θ • ((g : auxDef_4947) • finsetDef_215 W I₀))) w ≤
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p s) (t.toNNReal • (((zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_5446 t lam e om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_222 t lam e om n) L') ⊞₂ aux_sym_9505 W Z) ⊞₂ θ • ((g : auxDef_4947) • finsetDef_215 W I₀))) w +
        (-(t * aux_sym_6129 T.β.η w) + t * aux_sym_2804 w * √(200 * M ^ 2 * (η + ε₁))) := by
    intro g
    have hu := aux_sym_10764 g
    have hl := aux_sym_8976 g
    have aux_sym_8919 := AuxNs4528.dist_le_lem_173 (t.toNNReal • T.β.η) w (aux_sym_138 (K := aux_sym_7932 p) p s) (t.toNNReal • (((zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') ⊞₂ aux_sym_9505 W Z) ⊞₂ θ • ((g : auxDef_4947) • finsetDef_215 W I₀)))
      (t.toNNReal • (((zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_5446 t lam e om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_222 t lam e om n) L') ⊞₂ aux_sym_9505 W Z) ⊞₂ θ • ((g : auxDef_4947) • finsetDef_215 W I₀)))
    rw [AuxNs4528.eq_of_nnreal_lem_86, AuxNs4528.eq_of_nnreal_lem_86, aux_sym_1725, aux_eq_lem_14871, aux_sym_10020.dist_eq_of_nnreal_lem, h_step_10498] at aux_sym_8919
    have h_step_12493 : dist (((zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') ⊞₂ aux_sym_9505 W Z) ⊞₂ θ • ((g : auxDef_4947) • finsetDef_215 W I₀)) (((zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_5446 t lam e om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_222 t lam e om n) L') ⊞₂ aux_sym_9505 W Z) ⊞₂ θ • ((g : auxDef_4947) • finsetDef_215 W I₀)) ≤ dist (zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') (zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_5446 t lam e om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_222 t lam e om n) L') := by
      have a1 := dist_lem_19 ((zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') ⊞₂ aux_sym_9505 W Z) (θ • ((g : auxDef_4947) • finsetDef_215 W I₀)) ((zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_5446 t lam e om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_222 t lam e om n) L') ⊞₂ aux_sym_9505 W Z) (θ • ((g : auxDef_4947) • finsetDef_215 W I₀))
      have a2 := dist_lem_19 (zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') (aux_sym_9505 W Z) (zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_5446 t lam e om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_222 t lam e om n) L') (aux_sym_9505 W Z)
      rw [dist_self, add_zero] at a1 a2
      exact a1.trans a2
    have hnb : aux_sym_2804 T.β.η ≤ aux_sym_2804 (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s') + ε₁ := by
      have aux_sym_8407 := AuxNs4528.aux_le_lem_412 T.β.η T.β.η (aux_sym_138 (K := aux_sym_7932 p) p s')
      rw [aux_sym_2604, aux_sym_2604] at aux_sym_8407
      have aux_sym_6691 : aux_sym_2804 T.β.η ≤ aux_sym_2804 (T.β.η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s')) := (pow_le_pow_iff_left₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 aux_sym_8407
      have aux_sym_5404 : aux_sym_2804 (T.β.η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s')) ≤ dist (T.β.η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s')) (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s') + aux_sym_2804 (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s') := dist_triangle _ _ _
      linarith [T.β.dist_fld_5 s']
    have aux_sym_1323 : dist (((zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') ⊞₂ aux_sym_9505 W Z) ⊞₂ θ • ((g : auxDef_4947) • finsetDef_215 W I₀)) (((zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_5446 t lam e om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_222 t lam e om n) L') ⊞₂ aux_sym_9505 W Z) ⊞₂ θ • ((g : auxDef_4947) • finsetDef_215 W I₀)) ^ 2 ≤ (aux_decl_156 p n (pS t lam e om n) (pS t lam e om n) + aux_decl_156 p n (aux_sym_6561 t lam e om n) (aux_sym_6561 t lam e om n)) := hD ▸ pow_le_pow_left₀ dist_nonneg h_step_12493 2
    have aux_sym_1492 : aux_sym_2804 T.β.η ^ 2 ≤ (aux_sym_2804 (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s') + ε₁) ^ 2 := pow_le_pow_left₀ (aux_sym_6881 _) hnb 2
    have aux_sym_1417 : t * (aux_sym_8378 p t lam e om n (aux_sym_5446 t lam e om n) (auxDef_222 t lam e om n) - aux_sym_8378 p t lam e om n (auxDef_8061 om n) om) = t * (aux_decl_156 p n (pS t lam e om n) (pS t lam e om n) + aux_decl_156 p n (aux_sym_6561 t lam e om n) (aux_sym_6561 t lam e om n)) := by rw [h_step_45986]
    have aux_sym_4257 : t * ((aux_decl_156 p n (pS t lam e om n) (pS t lam e om n) + aux_decl_156 p n (aux_sym_6561 t lam e om n) (aux_sym_6561 t lam e om n)) - (ε₁ + θ * δ + (6 * M ^ 2 + M) * ε₁ + 6 * θ * η * M ^ 2 + θ * M * ε₁ + 2 * η * (aux_sym_2804 (zmodNnrealDef_14 aux_sym_9860 n (pS t lam e om n) (aux_sym_6561 t lam e om n) h_step_36706 h_step_26997 s') + ε₁))) ≤ AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p s) (t.toNNReal • (((zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_5446 t lam e om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_222 t lam e om n) L') ⊞₂ aux_sym_9505 W Z) ⊞₂ θ • ((g : auxDef_4947) • finsetDef_215 W I₀))) T.β.η -
        AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p s) (t.toNNReal • (((zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') ⊞₂ aux_sym_9505 W Z) ⊞₂ θ • ((g : auxDef_4947) • finsetDef_215 W I₀))) T.β.η := by
      linarith
    have t2 : 0 ≤ t ^ 2 := sq_nonneg t
    have hQ := aux_le_lem_1817 aux_sym_9449 aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_9620
    have hs1 := (Real.sqrt_le_sqrt hQ).trans_eq
      (show √(t ^ 2 * (200 * M ^ 2 * (η + ε₁))) = t * √(200 * M ^ 2 * (η + ε₁)) by rw [Real.sqrt_mul t2, Real.sqrt_sq aux_sym_9449])
    have aux_sym_4074 := mul_le_mul_of_nonneg_right hs1 (aux_sym_6881 w)
    linarith
  unfold subgroupZmodNnrealDef_3
  calc (𝔼 g : G, AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p s) (t.toNNReal • (((zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om L') ⊞₂ aux_sym_9505 W Z) ⊞₂ θ • ((g : auxDef_4947) • finsetDef_215 W I₀))) w)
      ≤ 𝔼 g : G, (AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p s) (t.toNNReal • (((zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_5446 t lam e om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_222 t lam e om n) L') ⊞₂ aux_sym_9505 W Z) ⊞₂ θ • ((g : auxDef_4947) • finsetDef_215 W I₀))) w +
          (-(t * aux_sym_6129 T.β.η w) + t * aux_sym_2804 w * √(200 * M ^ 2 * (η + ε₁)))) :=
        Finset.expect_le_expect fun g _ => hgb g
    _ = _ := by
      rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
      ring

end aux_sym_9833
