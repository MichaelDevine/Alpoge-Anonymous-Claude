module
public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasurableMeasureZmod34
import Proofs.Measure.MeasureZmodPrimeDefs22
import Proofs.Measure.MeasurableMeasureIntegralEqZero5
import Proofs.Measure.MeasurableMeasureIntegral104
import Proofs.Matrix.MatrixDetFinsetMem
import Proofs.Measure.MeasureMatrixDet30
import Proofs.Measure.MeasureZmodPrime107
import Proofs.Measure.MeasureIntegrableIntegralEq40
import Proofs.Measure.MeasureZmodPrime96
import Proofs.Measure.MeasurePolyPrimeLt
import Proofs.Measure.MeasureFilterDistEq14
import Proofs.ZMod.ZmodPrimeNnreal25
import Proofs.Measure.MeasureZmodFinsetIff2
import Proofs.Measure.MeasureTendstoNhdsEqZero2
import Proofs.Measure.MeasureIntegralFilterLe4


@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.AuxNs4769
open aux_sym_10207.aux_sym_142
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

section h_step_1079
open aux_sym_4249.AuxNs4096

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
variable {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem of_measurable_lem_27 (hfm : Measurable f) (aux_sym_875 : ∀ μ, f μ ≤ n) : aux_sym_9833.AuxNs5949 n (aux_sym_305.aux_sym_294 f) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold aux_sym_305.aux_sym_294
    exact Measurable.ite (measurableSet_lt measurable_const hfm) measurable_const measurable_const
  · unfold aux_sym_305.aux_sym_294
    split_ifs <;> simp
  · unfold aux_sym_305.aux_sym_294
    split_ifs with h₁ h₂ <;> simp <;> omega
  · funext μ
    have := aux_sym_875 μ
    simp only [aux_sym_305.aux_sym_294, Pi.zero_apply]
    rw [ite_eq_right_iff]
    intro h
    exact absurd h (by omega)

private theorem of_nnreal_lem_166 {a : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) (t : ℝ≥0) :
    aux_sym_9833.AuxNs5949 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · simp [hz i hi]

private theorem nnreal_eq_lem_8 {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) (i : Fin (q + 1)) :
    (t • aux_sym_305.auxDef_9918 c f) i = (t * (c i : ℝ≥0)) • aux_sym_305.aux_sym_294 f := by
  funext j μ
  simp [aux_sym_305.auxDef_9918, nsmul_eq_mul, mul_assoc]

private theorem of_measurable_nnreal_lem_10 (hfm : Measurable f) (aux_sym_875 : ∀ μ, f μ ≤ n) {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) :
    auxDef_3059 n (t • aux_sym_305.auxDef_9918 c f) := fun i => by
  rw [nnreal_eq_lem_8]
  exact of_nnreal_lem_166 (of_measurable_lem_27 hfm aux_sym_875) _

private theorem nnreal_le_lem_61 {q : ℕ} (c : Fin (q + 1) → ℕ) (K : ℕ) (hc : ∀ i, c i ≤ K) (t : ℝ≥0)
    (i : Fin (q + 1)) (μ : ℝ) : (t • aux_sym_305.auxDef_9918 c f) i 0 μ ≤ t * (K : ℝ≥0) := by
  rw [nnreal_eq_lem_8]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  unfold aux_sym_305.aux_sym_294
  split_ifs
  · simpa using (Nat.cast_le (α := ℝ≥0)).2 (hc i)
  · simp

private def matrixZmodDef_6 {q : ℕ} (s : ZMod (p ^ n)) : (Fin (q + 1) → ZMod (p ^ n)) ≃ (Fin (q + 1) → ZMod (p ^ n)) where
  toFun x := aux_sym_8814 s x
  invFun x := aux_sym_8814 (-s) x
  left_inv x := by simp only [aux_sym_8814, Matrix.mulVec_mulVec, aux_eq_lem_11843, neg_add_cancel, aux_eq_lem_9915, Matrix.one_mulVec]
  right_inv x := by simp only [aux_sym_8814, Matrix.mulVec_mulVec, aux_eq_lem_11843, add_neg_cancel, aux_eq_lem_9915, Matrix.one_mulVec]

private theorem of_zmod_lem_131 {q : ℕ} {a : aux_decl_584 q} (ha : auxDef_3059 n a) {Z : aux_sym_1797 → Fin (q + 1) → ZMod (p ^ n)}
    (aux_sym_5944 : AuxNs2909 Z) (u : AuxNs269) : aux_sym_34 Z (zmodDef_159 S n a Z u) := by
  cases u with
  | none => exact aux_sym_9833.Cone.aux_lem_11205 S (fun i => ha _) aux_sym_5944
  | some w =>
    exact (aux_sym_9833.Cone.aux_lem_11205 S ha (AuxNs1417.of_zmod_lem_269 aux_sym_5944 _)).mono fun ω ω' h => by simp only [h]

private theorem eq_of_zmod_nnreal_lem_8 {q : ℕ} {a : aux_decl_584 q} (ha : auxDef_3059 n a) {ϱ : ℝ≥0} (h_step_2350 : ∀ i, ∀ μ ∈ aux_decl_165 p, a i 0 μ ≤ ϱ)
    {E E' : aux_sym_1797 → Fin (q + 1) → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E E')) (u : AuxNs269) :
    zmodDef_159 S n a (fun ω => E ω + E' ω) u ⊞₂ ϱ • aux_sym_9505 W E' = zmodDef_159 S n a E u ⊞₂ ϱ • aux_sym_9505 W E' := by
  cases u with
  | none => exact aux_sym_9833.Cone.of_nnreal_lem_357 S (fun i => ha _) (fun i μ hμ => h_step_2350 _ μ hμ) E E' hE
  | some w =>
    have hU : AuxNs2909 (aux_sym_352 (fun ω => aux_sym_8814 (w : ZMod (p ^ n)) (E ω)) fun ω => aux_sym_8814 (w : ZMod (p ^ n)) (E' ω)) :=
      aux_sym_4366.aux_lem_18343 hE (aux_lem_18682 (matrixZmodDef_6 (q := q) (w : ZMod (p ^ n))))
        (aux_lem_18682 (matrixZmodDef_6 (q := q) (w : ZMod (p ^ n))))
    have hL := aux_sym_9833.Cone.of_nnreal_lem_357 S ha h_step_2350 _ _ hU
    have hF : aux_sym_9505 W (fun ω => aux_sym_8814 (w : ZMod (p ^ n)) (E' ω)) = aux_sym_9505 W E' :=
      aux_eq_lem_12077 (fun ω ω' h => by simp only [h]) fun ω ω' h =>
        (matrixZmodDef_6 (q := q) (w : ZMod (p ^ n))).injective h
    have aux_sym_1264 : (fun ω => aux_sym_8814 (w : ZMod (p ^ n)) (E ω + E' ω)) =
        fun ω => aux_sym_8814 (w : ZMod (p ^ n)) (E ω) + aux_sym_8814 (w : ZMod (p ^ n)) (E' ω) :=
      funext fun ω => Matrix.mulVec_add _ _ _
    show aux_sym_9833.Cone.aux_decl_413 S n a (fun ω => aux_sym_8814 (w : ZMod (p ^ n)) (E ω + E' ω)) ⊞₂ ϱ • aux_sym_9505 W E' =
      aux_sym_9833.Cone.aux_decl_413 S n a (fun ω => aux_sym_8814 (w : ZMod (p ^ n)) (E ω)) ⊞₂ ϱ • aux_sym_9505 W E'
    rw [aux_sym_1264, ← hF]
    exact hL

private theorem sum_eq_of_zmod_nnreal_lem_11 {Γ Δ : Type} [Fintype Δ] {T : aux_sym_1797 → Δ} (hT : AuxNs2909 T) {X : aux_sym_1797 → Γ} (hi : Indep T X)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, aux_sym_34 X (y v))
    (a : OnePoint (ZMod p) → ℝ≥0) (s : OnePoint (ZMod p)) :
    aux_sym_312 p N (fun v => y v ⊞₂ a v • aux_sym_9505 W T) s = aux_sym_312 p N y s ⊞₂ (∑ v ∈ N, a v) • aux_sym_9505 W T := by
  obtain ⟨B, hB, hoff⟩ := AuxNs2909.aux_lem_17258 hT hi
  rw [← hB.top]
  have hk : ∀ v ∈ N.map (aux_sym_138 (K := aux_sym_7932 p) p), aux_sym_6440.AuxNs5301 (B.top W) (B.aux_sym_191 W) (y (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) := by
    intro v aux_sym_6589
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 aux_sym_6589
    rw [Function.leftInverse_invFun (aux_sym_138 (K := aux_sym_7932 p) p).injective w]
    exact aux_sym_788.aux_lem_1993 ((hy w hw).aux_sym_90 hoff)
  have h := sum_eq_of_nnreal_lem_13 p (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => y (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (aux_sym_138 (K := aux_sym_7932 p) p s) (aux_sym_788.aux_sym_2786 B) hk
    (fun v => a (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v))
  have hsum : ∑ v ∈ N.map (aux_sym_138 (K := aux_sym_7932 p) p), a (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) = ∑ v ∈ N, a v := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun w _ => by rw [Function.leftInverse_invFun (aux_sym_138 (K := aux_sym_7932 p) p).injective w]
  rw [hsum] at h
  exact h

private theorem aux_ne_lem_87 : AuxNs269.aux_sym_205 p (some (-1)) ≠ AuxNs269.aux_sym_205 p (some (-2)) ∧
    AuxNs269.aux_sym_205 p (some (-1)) ≠ AuxNs269.aux_sym_205 p none ∧ AuxNs269.aux_sym_205 p (some (-2)) ≠ AuxNs269.aux_sym_205 p none := by
  refine ⟨fun h => ?_, fun h => OnePoint.coe_ne_infty _ h, fun h => OnePoint.coe_ne_infty _ h⟩
  have h' : ((-1 : ℤ) : ZMod p) = ((-2 : ℤ) : ZMod p) := OnePoint.coe_injective h
  push_cast at h'
  have h1 : (1 : ZMod p) = 0 := by linear_combination h'
  exact one_ne_zero h1

private theorem sum_eq_of_zmod_lem_14 {β : Type*} [AddCommMonoid β] (φ : OnePoint (ZMod p) → β) :
    ∑ v ∈ aux_sym_305.auxDef_8627 p, φ v = φ (AuxNs269.aux_sym_205 p (some (-1))) + φ (AuxNs269.aux_sym_205 p (some (-2))) + φ (AuxNs269.aux_sym_205 p none) := by
  classical
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := aux_ne_lem_87 (p := p)
  unfold aux_sym_305.auxDef_8627
  rw [Finset.sum_insert (by simp [h₁₂, h₁₃]), Finset.sum_insert (by simp [h₂₃]), Finset.sum_singleton,
    add_assoc]

private theorem of_zmod_lem_222 {q : ℕ} {t₁ t₂ t₃ : aux_decl_584 q} (h₁ : auxDef_3059 n t₁) (h₂ : auxDef_3059 n t₂) (h₃ : auxDef_3059 n t₃)
    {Z : aux_sym_1797 → Fin (q + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) (v : OnePoint (ZMod p)) :
    aux_sym_34 Z (aux_sym_305.aux_sym_8347 S n t₁ t₂ t₃ Z v) := by
  unfold aux_sym_305.aux_sym_8347
  split_ifs
  · exact of_zmod_lem_131 S h₃ aux_sym_5944 _
  · exact of_zmod_lem_131 S h₂ aux_sym_5944 _
  · exact of_zmod_lem_131 S h₁ aux_sym_5944 _

private theorem nnreal_of_measurable_lem (hϖ : 0 < ϖ) (hfm : Measurable f) (aux_sym_875 : ∀ μ, f μ ≤ n) (r : ℕ) :
    distDef_23 0 (aux_sym_305.aux_decl_212 S n ϖ 0 r f) fun Z => ((4 * r : ℕ) : ℝ≥0) • aux_sym_9505 W Z := by
  classical
  intro E E' hE
  have hT₁ := of_measurable_nnreal_lem_10 hfm aux_sym_875 (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) ϖ
  have hT₃ := of_measurable_nnreal_lem_10 hfm aux_sym_875 (fun i : Fin (0 + 1) => 4 * (0 - (i : ℕ) + r)) ϖ
  have hb₁ : ∀ i, ∀ μ ∈ aux_decl_165 p, (ϖ • aux_sym_305.auxDef_9918 (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) f) i 0 μ ≤
      ϖ * ((0 : ℕ) : ℝ≥0) := fun i μ _ => nnreal_le_lem_61 _ _ (fun i => by omega) ϖ i μ
  have h_step_49465 : ∀ i, ∀ μ ∈ aux_decl_165 p, (ϖ • aux_sym_305.auxDef_9918 (fun i : Fin (0 + 1) => 4 * (0 - (i : ℕ) + r)) f) i 0 μ ≤
      ϖ * ((4 * r : ℕ) : ℝ≥0) := fun i μ _ => nnreal_le_lem_61 _ _ (fun i => by omega) ϖ i μ
  have hS : AuxNs2909 (aux_sym_352 (fun ω => E ω + E' ω) E') := aux_sym_4366.aux_lem_3356 hE
  have hT : AuxNs2909 E' := aux_sym_1069.aux_sym_10511 hE
  have hi₁ : Indep E' fun ω => E ω + E' ω := (AuxNs1266.aux_lem_29603 hS).symm
  have hi₀ : Indep E' E := (AuxNs1266.aux_lem_29603 hE).symm
  have hu₁ : AuxNs2909 fun ω => E ω + E' ω := aux_sym_1069.aux_sym_9113 hS
  have h_step_22970 : AuxNs2909 E := aux_sym_1069.aux_sym_9113 hE
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := aux_ne_lem_87 (p := p)
  let c : OnePoint (ZMod p) → ℝ≥0 := fun v =>
    if v = AuxNs269.aux_sym_205 p none then ϖ * ((4 * r : ℕ) : ℝ≥0) else ϖ * ((0 : ℕ) : ℝ≥0)
  let L := aux_sym_305.aux_sym_8347 S n (ϖ • aux_sym_305.auxDef_9918 (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) f)
    (ϖ • aux_sym_305.auxDef_9918 (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) f)
    (ϖ • aux_sym_305.auxDef_9918 (fun i : Fin (0 + 1) => 4 * (0 - (i : ℕ) + r)) f)
  have aux_sym_9320 : ∀ v, L (fun ω => E ω + E' ω) v ⊞₂ c v • aux_sym_9505 W E' = L E v ⊞₂ c v • aux_sym_9505 W E' := by
    intro v
    dsimp only [L, c]
    unfold aux_sym_305.aux_sym_8347
    split_ifs
    · exact eq_of_zmod_nnreal_lem_8 S hT₃ h_step_49465 hE _
    · exact eq_of_zmod_nnreal_lem_8 S hT₁ hb₁ hE _
    · exact eq_of_zmod_nnreal_lem_8 S hT₁ hb₁ hE _
  have hsum : ∑ v ∈ aux_sym_305.auxDef_8627 p, c v = ϖ * ((4 * r : ℕ) : ℝ≥0) := by
    rw [sum_eq_of_zmod_lem_14]
    simp only [c, h₁₃, h₂₃, if_false, if_true]
    push_cast
    ring
  have k₁ := sum_eq_of_zmod_nnreal_lem_11 hT hi₁ (aux_sym_305.auxDef_8627 p) (L fun ω => E ω + E' ω)
    (fun v _ => of_zmod_lem_222 S hT₁ hT₁ hT₃ hu₁ v) c (AuxNs269.aux_sym_205 p (some 0))
  have k₀ := sum_eq_of_zmod_nnreal_lem_11 hT hi₀ (aux_sym_305.auxDef_8627 p) (L E) (fun v _ => of_zmod_lem_222 S hT₁ hT₁ hT₃ h_step_22970 v) c
    (AuxNs269.aux_sym_205 p (some 0))
  rw [hsum] at k₁ k₀
  have key : aux_sym_312 p (aux_sym_305.auxDef_8627 p) (L fun ω => E ω + E' ω) (AuxNs269.aux_sym_205 p (some 0)) ⊞₂
      (ϖ * ((4 * r : ℕ) : ℝ≥0)) • aux_sym_9505 W E' =
      aux_sym_312 p (aux_sym_305.auxDef_8627 p) (L E) (AuxNs269.aux_sym_205 p (some 0)) ⊞₂ (ϖ * ((4 * r : ℕ) : ℝ≥0)) • aux_sym_9505 W E' := by
    rw [← k₁, ← k₀]
    exact congrArg (fun z => aux_sym_312 p (aux_sym_305.auxDef_8627 p) z (AuxNs269.aux_sym_205 p (some 0))) (funext aux_sym_9320)
  have hF : ((4 * r : ℕ) : ℝ≥0) • aux_sym_9505 W E' = ϖ⁻¹ • ((ϖ * ((4 * r : ℕ) : ℝ≥0)) • aux_sym_9505 W E') := by
    rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hϖ.ne', one_mul]
  show dist (ϖ⁻¹ • aux_sym_312 p (aux_sym_305.auxDef_8627 p) (L fun ω => E ω + E' ω) (AuxNs269.aux_sym_205 p (some 0)) ⊞₂
      ((4 * r : ℕ) : ℝ≥0) • aux_sym_9505 W E') (ϖ⁻¹ • aux_sym_312 p (aux_sym_305.auxDef_8627 p) (L E) (AuxNs269.aux_sym_205 p (some 0)) ⊞₂
      ((4 * r : ℕ) : ℝ≥0) • aux_sym_9505 W E') ≤ 0
  rw [hF, ← aux_sym_7451, ← aux_sym_7451, key, dist_self]

end h_step_1079



theorem exp_log_ne_zero_lem_9 : ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → aux_sym_7357.auxDef_12108 sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.aux_sym_2084 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ i₁ kl aux_sym_2565 : ℕ, sc.ω.AuxNs6603 (aux_sym_7357.aux_decl_302 sc 6) fun P =>
        distDef_23 (aux_sym_7357.aux_decl_302 sc 6) (aux_sym_10693 sc.n ϖ 0 r g f P) (zmodDef_80 (w := w) r 0 r sc.n g i₁ kl aux_sym_2565 P) := by
  classical
  refine ⟨0, ?_⟩
  intro w sc g _ _ _ _ Θ r _ hrn _ _ _ _ _ _ ϖ i₀ _ hϖ f aux_sym_875 hft i₁ kl aux_sym_2565
  have h_step_2318 : 0 < ϖ := by
    have h0 : (0 : ℝ) < ϖ := by
      rw [hϖ]
      have := g.fld_2271
      positivity
    exact_mod_cast h0
  have hdisj : ∀ i j : ℕ, ∀ μ, μ ∈ g.aux_sym_2084 i → μ ∈ g.aux_sym_2084 j → i = j := by
    intro i j μ hi hj
    by_contra aux_sym_8036
    rcases Nat.lt_or_gt_of_ne aux_sym_8036 with h | h
    · have h1 : g.β * Real.exp ((i + 1 : ℕ) * g.η) ≤ g.β * Real.exp (j * g.η) := by
        gcongr
        · exact g.fld_2271.le
        · exact g.fld_2681.le
        · exact_mod_cast h
      have := hi.2
      have := hj.1
      push_cast at h1
      linarith
    · have h1 : g.β * Real.exp ((j + 1 : ℕ) * g.η) ≤ g.β * Real.exp (i * g.η) := by
        gcongr
        · exact g.fld_2271.le
        · exact g.fld_2681.le
        · exact_mod_cast h
      have := hj.2
      have := hi.1
      push_cast at h1
      linarith
  have h_step_48416 : ∀ μ, finsetSumDef_115 g f μ ≤ sc.n := by
    intro μ
    unfold finsetSumDef_115
    by_cases hex : ∃ i ∈ Finset.range g.K, μ ∈ g.aux_sym_2084 i
    · obtain ⟨i, h_step_47289, hμ⟩ := hex
      rw [Finset.sum_eq_single_of_mem i h_step_47289 fun j _ hji => if_neg fun h_step_14393 => hji (hdisj j i μ h_step_14393 hμ)]
      rw [if_pos hμ]
      exact aux_sym_875 i
    · push_neg at hex
      rw [Finset.sum_eq_zero fun i hi => if_neg (hex i hi)]
      exact Nat.zero_le _
  have hfm : Measurable (finsetSumDef_115 g f) := by
    unfold finsetSumDef_115
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite measurableSet_Ioc measurable_const measurable_const
  have h_step_1806 : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 := by
    unfold aux_sym_7357.aux_decl_302
    exact Real.rpow_nonneg (by linarith [sc.aux_sym_5686]) _
  have key : ∀ P : Nat.Primes, distDef_23 (aux_sym_7357.aux_decl_302 sc 6) (aux_sym_10693 sc.n ϖ 0 r g f P) (zmodDef_80 (w := w) r 0 r sc.n g i₁ kl aux_sym_2565 P) := by
    intro P
    by_cases h : 7 ≤ (P : ℕ)
    · intro E E' hE
      let e : (Unit × Fin (0 + 1) → ZMod ((P : ℕ) ^ sc.n)) ≃ (Fin (0 + 1) → ZMod ((P : ℕ) ^ sc.n)) :=
        Equiv.arrowCongr (Equiv.punitProd (Fin (0 + 1))) (Equiv.refl _)
      have aux_sym_5944 : AuxNs2909 (aux_sym_352 (fun ω (i : Fin (0 + 1)) => E ω ((), i)) fun ω i => E' ω ((), i)) :=
        aux_sym_4366.aux_lem_18343 hE (aux_lem_18682 e) (aux_lem_18682 e)
      have hZ' : AuxNs2909 fun ω (i : Fin (0 + 1)) => E' ω ((), i) := aux_sym_1069.aux_sym_10511 aux_sym_5944
      have h0 := nnreal_of_measurable_lem (w.sys P h) h_step_2318 hfm h_step_48416 r _ _ aux_sym_5944
      have hst : ∀ _ : Fin (0 + 1), aux_sym_9833.AuxNs5949 sc.n (aux_sym_9833.Cone.auxDef_5939 sc.n (1 : ℝ → ℝ≥0)) := by
        intro _
        refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
        · unfold aux_sym_9833.Cone.auxDef_5939
          split_ifs
          · exact measurable_const
          · exact measurable_const
        · unfold aux_sym_9833.Cone.auxDef_5939
          split_ifs <;> simp
        · unfold aux_sym_9833.Cone.auxDef_5939
          split_ifs <;> simp <;> omega
        · unfold aux_sym_9833.Cone.auxDef_5939
          rw [if_neg (by omega)]
      have hb : ∀ F : aux_sym_1797 → Fin (0 + 1) → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 F →
          aux_sym_9833.Cone.aux_decl_413 (w.sys P h) sc.n (aux_sym_6869 r 0 r sc.n g i₁ kl aux_sym_2565) F =
            ((4 * r : ℕ) : ℝ≥0) • aux_sym_9505 (w.core P).W' F := by
        intro F hF
        have h_step_2843 : aux_sym_6869 r 0 r sc.n g i₁ kl aux_sym_2565 =
            ((4 * r : ℕ) : ℝ≥0) • fun _ : Fin (0 + 1) => aux_sym_9833.Cone.auxDef_5939 sc.n (1 : ℝ → ℝ≥0) := by
          funext i j μ
          have h_step_37546 : 5 * r - r = 4 * r := by omega
          simp only [aux_sym_6869, aux_sym_9833.Cone.auxDef_5939, Pi.smul_apply, smul_eq_mul, h_step_37546]
          split_ifs <;> simp
        have hF0 : AuxNs2909 fun ω => F ω 0 := ((aux_iff_lem_1763 (E := fun α ω => F ω α)).1 hF).1 0
        rw [h_step_2843, aux_sym_9833.Cone.eq_of_nnreal_lem_142 _ hst _ hF]
        congr 1
        have hu : (Finset.univ : Finset (Fin (0 + 1))) = {0} := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Fin.fin_one_eq_zero i
        simp only [aux_sym_9833.Cone.aux_decl_413]
        rw [hu, aux_eq_lem_1467]
        rw [aux_sym_9833.Cone.aux_lem_7330 _ w.aux_sym_545 le_rfl hF0]
        refine aux_eq_lem_12077 (fun ω ω' hω => ?_) fun ω ω' hω => ?_
        · simp only [Function.comp, hω]
        · funext i
          have hi : i = 0 := Fin.fin_one_eq_zero i
          subst hi
          simpa [Function.comp, aux_sym_27, ZMod.natCast_zmod_val] using hω
      simp only [aux_sym_10693, zmodDef_80, h, ↓reduceDIte]
      rw [hb _ hZ']
      exact h0.trans h_step_1806
    · intro E E' _
      simp only [aux_sym_10693, zmodDef_80, h, ↓reduceDIte]
      rw [dist_self]
      exact h_step_1806
  unfold AuxNs26.AuxNs6603
  rw [Finset.filter_false_of_mem fun P _ => not_not.2 (key P), Finset.sum_empty]
  exact h_step_1806

end aux_sym_10207.aux_sym_142.AuxNs4769
