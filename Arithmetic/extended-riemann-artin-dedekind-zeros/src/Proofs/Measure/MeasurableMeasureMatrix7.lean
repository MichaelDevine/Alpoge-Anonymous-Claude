module

public import Proofs.Measure.MeasurableMeasureZmodDefs
public import Proofs.Measure.MeasureFilterDist28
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
namespace aux_sym_10207.aux_sym_305.MeasurableMeasureNs85
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.aux_sym_305

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem aux_lem_1891 (hf : AuxNs3906 p n ϖ f) : aux_sym_9833.AuxNs5949 n (aux_sym_294 f) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold aux_sym_294
    exact Measurable.ite (measurableSet_lt measurable_const hf.measurable) measurable_const measurable_const
  · unfold aux_sym_294
    split_ifs <;> simp
  · unfold aux_sym_294
    split_ifs with h₁ h₂ <;> simp <;> omega
  · funext μ
    have := hf.le μ
    simp only [aux_sym_294, Pi.zero_apply]
    rw [ite_eq_right_iff]
    intro h
    exact absurd h (by omega)

private theorem of_nnreal_lem_244 {a : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) (t : ℝ≥0) :
    aux_sym_9833.AuxNs5949 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · simp [hz i hi]

private theorem nnreal_eq_lem_68 {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) (i : Fin (q + 1)) :
    (t • auxDef_9918 c f) i = (t * (c i : ℝ≥0)) • aux_sym_294 f := by
  funext j μ
  simp [auxDef_9918, nsmul_eq_mul, mul_assoc]

private theorem of_nnreal_lem_285 (hf : AuxNs3906 p n ϖ f) {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) :
    auxDef_3059 n (t • auxDef_9918 c f) := fun i => by
  rw [nnreal_eq_lem_68]
  exact of_nnreal_lem_244 (aux_lem_1891 hf) _

private theorem aux_lem_21603 {q : ℕ} (c : Fin (q + 1) → ℕ) (K : ℕ) (hc : ∀ i, c i ≤ K) (t : ℝ≥0)
    (i : Fin (q + 1)) (μ : ℝ) : (t • auxDef_9918 c f) i 0 μ ≤ t * (K : ℝ≥0) := by
  rw [nnreal_eq_lem_68]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  unfold aux_sym_294
  split_ifs
  · simpa using (Nat.cast_le (α := ℝ≥0)).2 (hc i)
  · simp

private theorem aux_eq_lem_939 (t : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    aux_sym_9833.Cone.aux_sym_127 p n (t • a) = t * aux_sym_9833.Cone.aux_sym_127 p n a := by
  unfold aux_sym_9833.Cone.aux_sym_127
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold integralPrimeNnrealDef_3 aux_sym_9833.aux_sym_23
  rw [← integral_const_mul]
  congr 1
  funext μ
  by_cases h : μ ∈ aux_decl_165 p <;> simp [h]

private theorem sum_eq_of_nnreal_lem_19 {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) :
    aux_sym_8858 p n (t • auxDef_9918 c f) = t * (∑ i, (c i : ℝ)) * aux_sym_9833.Cone.aux_sym_127 p n (aux_sym_294 f) := by
  unfold aux_sym_8858
  simp only [nnreal_eq_lem_68, aux_eq_lem_939, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

private theorem sum_eq_lem_790 (q : ℕ) : (∑ i : Fin (q + 1), ((q - (i : ℕ) : ℕ) : ℝ)) * 2 = q * (q + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ((q - i : ℕ) : ℝ)) (q + 1)]
  have h₁ : ∑ i ∈ Finset.range (q + 1), (q - i : ℕ) = ∑ i ∈ Finset.range (q + 1), i := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    omega
  have h₂ := Finset.sum_range_id_mul_two (q + 1)
  rw [Nat.add_sub_cancel] at h₂
  rw [← Nat.cast_sum, h₁]
  exact_mod_cast (h₂.trans (Nat.mul_comm _ _))

private def auxDef_12074 {q : ℕ} (s : ZMod (p ^ n)) : (Fin (q + 1) → ZMod (p ^ n)) ≃ (Fin (q + 1) → ZMod (p ^ n)) where
  toFun x := aux_sym_8814 s x
  invFun x := aux_sym_8814 (-s) x
  left_inv x := by simp only [aux_sym_8814, Matrix.mulVec_mulVec, aux_eq_lem_11843, neg_add_cancel, aux_eq_lem_9915, Matrix.one_mulVec]
  right_inv x := by simp only [aux_sym_8814, Matrix.mulVec_mulVec, aux_eq_lem_11843, add_neg_cancel, aux_eq_lem_9915, Matrix.one_mulVec]

private theorem sum_eq_of_zmod_nnreal_lem_14 {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, aux_sym_9833.AuxNs5949 n (A α)) {E : aux_sym_1797 → σ → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    aux_sym_6129 (aux_sym_9833.Cone.aux_decl_413 S n A E) (aux_sym_9505 W E) = ∑ α, aux_sym_9833.Cone.aux_sym_127 p n (A α) := by
  classical
  have h_step_23314 : ∀ α, AuxNs2909 fun ω => E ω α := fun α => ((aux_iff_lem_1763 (E := fun α ω => E ω α)).1 hE).1 α
  have h_step_40667 : ∀ α, auxDef_10189 (fun ω => E ω α) E := fun α ω ω' h => congrFun h α
  have h_step_42243 : ∀ α, aux_sym_6129 (aux_sym_9505 W E) (aux_sym_9833.zmodPrimeNnrealDef_6 S n (A α) fun ω => E ω α) = aux_sym_9833.Cone.aux_sym_127 p n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := aux_sym_9833.Cone.aux_exists_lem_99 hE (h_step_23314 α) (h_step_40667 α)
    rw [aux_eq_lem_12077 h₂ h₁]
    exact aux_sym_9833.Cone.aux_eq_lem_3433 S (hA α) (h_step_23314 α) hind
  have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, aux_sym_34 E (aux_sym_9833.zmodPrimeNnrealDef_6 S n (A α) fun ω => E ω α) :=
    fun α _ => ((aux_sym_9833.Cone.aux_sym_460 S (hA α)).eqv.aux_sym_35 (h_step_23314 α)).mono (h_step_40667 α)
  have h := (aux_sym_9833.Cone.sum_eq_of_list_lem_2 hE (fun α => aux_sym_9833.zmodPrimeNnrealDef_6 S n (A α) fun ω => E ω α) _ hfix).2
  rw [aux_sym_876]
  show aux_sym_6129 _ (aux_sym_4518 Finset.univ fun α => aux_sym_9833.zmodPrimeNnrealDef_6 S n (A α) fun ω => E ω α) = _
  rw [aux_sym_4518, h, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun α _ => h_step_42243 α

private theorem of_zmod_lem_185 {q : ℕ} {a : aux_decl_584 q} (ha : auxDef_3059 n a) {Z : aux_sym_1797 → Fin (q + 1) → ZMod (p ^ n)}
    (aux_sym_5944 : AuxNs2909 Z) (u : AuxNs269) : aux_sym_34 Z (zmodDef_159 S n a Z u) := by
  cases u with
  | none => exact aux_sym_9833.Cone.aux_lem_11205 S (fun i => ha _) aux_sym_5944
  | some w =>
    exact (aux_sym_9833.Cone.aux_lem_11205 S ha (AuxNs1417.of_zmod_lem_269 aux_sym_5944 _)).mono fun ω ω' h => by simp only [h]

private theorem eq_of_zmod_lem_319 {q : ℕ} {a : aux_decl_584 q} (ha : auxDef_3059 n a) {Z : aux_sym_1797 → Fin (q + 1) → ZMod (p ^ n)}
    (aux_sym_5944 : AuxNs2909 Z) (u : AuxNs269) : aux_sym_6129 (zmodDef_159 S n a Z u) (aux_sym_9505 W Z) = aux_sym_8858 p n a := by
  cases u with
  | none =>
    show aux_sym_6129 (aux_sym_9833.Cone.aux_decl_413 S n (a ∘ Fin.rev) Z) (aux_sym_9505 W Z) = _
    rw [sum_eq_of_zmod_nnreal_lem_14 S (A := a ∘ Fin.rev) (fun i => ha _) aux_sym_5944, aux_sym_8858]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun i => rfl
  | some w =>
    show aux_sym_6129 (aux_sym_9833.Cone.aux_decl_413 S n a fun ω => aux_sym_8814 (w : ZMod (p ^ n)) (Z ω)) (aux_sym_9505 W Z) = _
    have hF : aux_sym_9505 W Z = aux_sym_9505 W fun ω => aux_sym_8814 (w : ZMod (p ^ n)) (Z ω) :=
      aux_eq_lem_12077 (fun ω ω' h => (auxDef_12074 (q := q) (w : ZMod (p ^ n))).injective h) fun ω ω' h => by simp only [h]
    rw [hF, sum_eq_of_zmod_nnreal_lem_14 S ha (AuxNs1417.of_zmod_lem_269 aux_sym_5944 _), aux_sym_8858]

private theorem sum_eq_of_zmod_finset_lem_5 {Γ : Type} [Fintype Γ] {Z : aux_sym_1797 → Γ} (aux_sym_5944 : AuxNs2909 Z) (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → W.M.F) (hz : ∀ v ∈ N, aux_sym_34 Z (z v)) (s : OnePoint (ZMod p)) :
    aux_sym_6129 (aux_sym_312 p N z s) (aux_sym_9505 W Z) = ∑ v ∈ N, aux_sym_6129 (z v) (aux_sym_9505 W Z) := by
  obtain ⟨B, hB⟩ := aux_sym_4366.aux_exists_lem_448 aux_sym_5944
  have aux_sym_9255 : aux_sym_6440.aux_sym_9799 (aux_sym_9505 W Z) (B.aux_sym_191 W) := by
    rw [← hB.top]
    exact aux_sym_788.aux_sym_2786 B
  have h_step_1592 : ∀ v ∈ N, aux_sym_6440.AuxNs5301 (aux_sym_9505 W Z) (B.aux_sym_191 W) (z v) := fun v aux_sym_6589 => by
    rw [← hB.top]
    exact aux_sym_788.aux_lem_21342 ((hz v aux_sym_6589).on (le_of_eq hB.symm))
  have aux_sym_5649 : ∀ v ∈ N, aux_sym_5591 (aux_sym_9505 W Z) (B.aux_sym_191 W) (z v) := fun v aux_sym_6589 =>
    (aux_sym_6440.aux_sym_9799.aux_iff_lem_232 aux_sym_9255).1 (h_step_1592 v aux_sym_6589)
  have h_step_23817 : aux_sym_5591 (aux_sym_9505 W Z) (B.aux_sym_191 W) (aux_sym_312 p N z s) := AuxNs1557.aux_lem_31573 N s aux_sym_9255 aux_sym_5649
  have e₀ := (aux_sym_6440.aux_sym_9799.aux_sym_6701 aux_sym_9255 _).1 ((aux_sym_6440.aux_sym_9799.aux_iff_lem_232 aux_sym_9255).2 h_step_23817)
  have e₁ : ∀ v ∈ N, aux_sym_6129 (z v) (aux_sym_9505 W Z) + aux_sym_6129 (z v) (B.aux_sym_191 W) = 0 := fun v aux_sym_6589 =>
    (aux_sym_6440.aux_sym_9799.aux_sym_6701 aux_sym_9255 _).1 (h_step_1592 v aux_sym_6589)
  have h₁ := AuxNs1557.sum_le_lem_237 N (z := z) s (aux_sym_9505 W Z)
  have h₂ := AuxNs1557.sum_le_lem_237 N (z := z) s (B.aux_sym_191 W)
  have hs : ∑ v ∈ N, aux_sym_6129 (z v) (B.aux_sym_191 W) = -∑ v ∈ N, aux_sym_6129 (z v) (aux_sym_9505 W Z) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v aux_sym_6589 => by linarith [e₁ v aux_sym_6589]
  linarith

private theorem sum_eq_of_zmod_nnreal_lem_10 {Γ Δ : Type} [Fintype Δ] {T : aux_sym_1797 → Δ} (hT : AuxNs2909 T) {X : aux_sym_1797 → Γ} (hi : Indep T X)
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

private theorem of_zmod_nnreal_lem_33 {q : ℕ} {a : aux_decl_584 q} (ha : auxDef_3059 n a) {ϱ : ℝ≥0} (h_step_2350 : ∀ i, ∀ μ ∈ aux_decl_165 p, a i 0 μ ≤ ϱ)
    {E E' : aux_sym_1797 → Fin (q + 1) → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E E')) (u : AuxNs269) :
    zmodDef_159 S n a (fun ω => E ω + E' ω) u ⊞₂ ϱ • aux_sym_9505 W E' = zmodDef_159 S n a E u ⊞₂ ϱ • aux_sym_9505 W E' := by
  cases u with
  | none => exact aux_sym_9833.Cone.of_nnreal_lem_357 S (fun i => ha _) (fun i μ hμ => h_step_2350 _ μ hμ) E E' hE
  | some w =>
    have hU : AuxNs2909 (aux_sym_352 (fun ω => aux_sym_8814 (w : ZMod (p ^ n)) (E ω)) fun ω => aux_sym_8814 (w : ZMod (p ^ n)) (E' ω)) :=
      aux_sym_4366.aux_lem_18343 hE (aux_lem_18682 (auxDef_12074 (q := q) (w : ZMod (p ^ n))))
        (aux_lem_18682 (auxDef_12074 (q := q) (w : ZMod (p ^ n))))
    have hL := aux_sym_9833.Cone.of_nnreal_lem_357 S ha h_step_2350 _ _ hU
    have hF : aux_sym_9505 W (fun ω => aux_sym_8814 (w : ZMod (p ^ n)) (E' ω)) = aux_sym_9505 W E' :=
      aux_eq_lem_12077 (fun ω ω' h => by simp only [h]) fun ω ω' h =>
        (auxDef_12074 (q := q) (w : ZMod (p ^ n))).injective h
    have aux_sym_1264 : (fun ω => aux_sym_8814 (w : ZMod (p ^ n)) (E ω + E' ω)) =
        fun ω => aux_sym_8814 (w : ZMod (p ^ n)) (E ω) + aux_sym_8814 (w : ZMod (p ^ n)) (E' ω) :=
      funext fun ω => Matrix.mulVec_add _ _ _
    show aux_sym_9833.Cone.aux_decl_413 S n a (fun ω => aux_sym_8814 (w : ZMod (p ^ n)) (E ω + E' ω)) ⊞₂ ϱ • aux_sym_9505 W E' =
      aux_sym_9833.Cone.aux_decl_413 S n a (fun ω => aux_sym_8814 (w : ZMod (p ^ n)) (E ω)) ⊞₂ ϱ • aux_sym_9505 W E'
    rw [aux_sym_1264, ← hF]
    exact hL

private theorem eq_of_zmod_lem_164 {q : ℕ} {a : aux_decl_584 q} (ha : auxDef_3059 n a) (g : auxDef_4947) {E : aux_sym_1797 → Fin (q + 1) → ZMod (p ^ n)}
    (hE : AuxNs2909 E) (u : AuxNs269) : g • zmodDef_159 S n a E u = zmodDef_159 S n a (aux_decl_574 g E) u := by
  cases u with
  | none => exact (aux_sym_9833.Cone.aux_lem_11819 S (fun i => ha _)).eqv g E hE
  | some w => exact (aux_sym_9833.Cone.aux_lem_11819 S ha).eqv g _ (AuxNs1417.of_zmod_lem_269 hE _)

private theorem aux_ne_lem_204 : AuxNs269.aux_sym_205 p (some (-1)) ≠ AuxNs269.aux_sym_205 p (some (-2)) ∧
    AuxNs269.aux_sym_205 p (some (-1)) ≠ AuxNs269.aux_sym_205 p none ∧ AuxNs269.aux_sym_205 p (some (-2)) ≠ AuxNs269.aux_sym_205 p none := by
  refine ⟨fun h => ?_, fun h => OnePoint.coe_ne_infty _ h, fun h => OnePoint.coe_ne_infty _ h⟩
  have h' : ((-1 : ℤ) : ZMod p) = ((-2 : ℤ) : ZMod p) := OnePoint.coe_injective h
  push_cast at h'
  have h1 : (1 : ZMod p) = 0 := by linear_combination h'
  exact one_ne_zero h1

private theorem sum_eq_lem_241 {β : Type*} [AddCommMonoid β] (φ : OnePoint (ZMod p) → β) :
    ∑ v ∈ auxDef_8627 p, φ v = φ (AuxNs269.aux_sym_205 p (some (-1))) + φ (AuxNs269.aux_sym_205 p (some (-2))) + φ (AuxNs269.aux_sym_205 p none) := by
  classical
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := aux_ne_lem_204 (p := p)
  unfold auxDef_8627
  rw [Finset.sum_insert (by simp [h₁₂, h₁₃]), Finset.sum_insert (by simp [h₂₃]), Finset.sum_singleton,
    add_assoc]

private theorem eq_of_zmod_lem_309 {q : ℕ} (t₁ t₂ t₃ : aux_decl_584 q) (Z : aux_sym_1797 → Fin (q + 1) → ZMod (p ^ n)) :
    aux_sym_8347 S n t₁ t₂ t₃ Z (AuxNs269.aux_sym_205 p (some (-1))) = zmodDef_159 S n t₁ Z (some (-1)) ∧
    aux_sym_8347 S n t₁ t₂ t₃ Z (AuxNs269.aux_sym_205 p (some (-2))) = zmodDef_159 S n t₂ Z (some (-2)) ∧
    aux_sym_8347 S n t₁ t₂ t₃ Z (AuxNs269.aux_sym_205 p none) = zmodDef_159 S n t₃ Z none := by
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := aux_ne_lem_204 (p := p)
  refine ⟨?_, ?_, ?_⟩ <;> unfold aux_sym_8347
  · simp [h₁₂, h₁₃]
  · simp [h₂₃]
  · simp

private theorem of_zmod_lem_6 {q : ℕ} {t₁ t₂ t₃ : aux_decl_584 q} (h₁ : auxDef_3059 n t₁) (h₂ : auxDef_3059 n t₂) (h₃ : auxDef_3059 n t₃)
    {Z : aux_sym_1797 → Fin (q + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) (v : OnePoint (ZMod p)) :
    aux_sym_34 Z (aux_sym_8347 S n t₁ t₂ t₃ Z v) := by
  unfold aux_sym_8347
  split_ifs
  · exact of_zmod_lem_185 S h₃ aux_sym_5944 _
  · exact of_zmod_lem_185 S h₂ aux_sym_5944 _
  · exact of_zmod_lem_185 S h₁ aux_sym_5944 _

theorem eq_of_zmod_lem_348 (hW : aux_sym_9833.auxDef_5356) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : AuxNs3906 p n ϖ f)
    {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) :
    aux_sym_6129 (aux_decl_212 S n ϖ r 0 f Z) (aux_sym_9505 W Z) = 5 * r * (r + 1) * aux_sym_9833.Cone.aux_sym_127 p n (aux_sym_294 f) := by
  have hT₁ := of_nnreal_lem_285 hf (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) ϖ
  have hT₃ := of_nnreal_lem_285 hf (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) ϖ
  unfold aux_decl_212
  rw [aux_sym_1725, sum_eq_of_zmod_finset_lem_5 aux_sym_5944 _ _ (fun v _ => of_zmod_lem_6 S hT₁ hT₁ hT₃ aux_sym_5944 v), sum_eq_lem_241]
  obtain ⟨e₁, e₂, e₃⟩ := eq_of_zmod_lem_309 S (ϖ • auxDef_9918 (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • auxDef_9918 (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • auxDef_9918 (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) f) Z
  rw [e₁, e₂, e₃, eq_of_zmod_lem_319 S hT₁ aux_sym_5944, eq_of_zmod_lem_319 S hT₁ aux_sym_5944, eq_of_zmod_lem_319 S hT₃ aux_sym_5944, sum_eq_of_nnreal_lem_19, sum_eq_of_nnreal_lem_19]
  have hs := sum_eq_lem_790 r
  have hinv : (ϖ : ℝ)⁻¹ * (ϖ : ℝ) = 1 := inv_mul_cancel₀ (by exact_mod_cast hϖ.ne')
  simp only [NNReal.coe_inv, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero, add_zero,
    ← Finset.mul_sum]
  linear_combination (5 * aux_sym_9833.Cone.aux_sym_127 p n (aux_sym_294 f)) * hs +
    (10 * (∑ i : Fin (r + 1), ((r - (i : ℕ) : ℕ) : ℝ)) * aux_sym_9833.Cone.aux_sym_127 p n (aux_sym_294 f)) * hinv

theorem aux_lem_28403 (hW : aux_sym_9833.auxDef_5356) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : AuxNs3906 p n ϖ f) :
    Eqv (aux_decl_212 S n ϖ m k f) := by
  intro g E hE
  have hT₁ := of_nnreal_lem_285 hf (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) ϖ
  have hT₃ := of_nnreal_lem_285 hf (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) ϖ
  unfold aux_decl_212
  rw [smul_comm g ϖ⁻¹, eq_of_zmod_lem_330]
  refine congrArg (fun z => ϖ⁻¹ • aux_sym_312 p (auxDef_8627 p) z (AuxNs269.aux_sym_205 p (some 0))) (funext fun v => ?_)
  unfold aux_sym_8347
  split_ifs
  · exact eq_of_zmod_lem_164 S hT₃ g hE _
  · exact eq_of_zmod_lem_164 S hT₁ g hE _
  · exact eq_of_zmod_lem_164 S hT₁ g hE _

theorem nnreal_lem_36 (hW : aux_sym_9833.auxDef_5356) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : AuxNs3906 p n ϖ f) :
    distDef_23 0 (aux_decl_212 S n ϖ r 0 f) fun Z => ((10 * r : ℕ) : ℝ≥0) • aux_sym_9505 W Z := by
  classical
  intro E E' hE
  have hT₁ := of_nnreal_lem_285 hf (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) ϖ
  have hT₃ := of_nnreal_lem_285 hf (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) ϖ
  have hb₁ : ∀ i, ∀ μ ∈ aux_decl_165 p, (ϖ • auxDef_9918 (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f) i 0 μ ≤
      ϖ * ((3 * r : ℕ) : ℝ≥0) := fun i μ _ => aux_lem_21603 _ _ (fun i => by omega) ϖ i μ
  have h_step_49465 : ∀ i, ∀ μ ∈ aux_decl_165 p, (ϖ • auxDef_9918 (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) f) i 0 μ ≤
      ϖ * ((4 * r : ℕ) : ℝ≥0) := fun i μ _ => aux_lem_21603 _ _ (fun i => by omega) ϖ i μ
  have hS : AuxNs2909 (aux_sym_352 (fun ω => E ω + E' ω) E') := aux_sym_4366.aux_lem_3356 hE
  have hT : AuxNs2909 E' := aux_sym_1069.aux_sym_10511 hE
  have hi₁ : Indep E' fun ω => E ω + E' ω := (AuxNs1266.aux_lem_29603 hS).symm
  have hi₀ : Indep E' E := (AuxNs1266.aux_lem_29603 hE).symm
  have hu₁ : AuxNs2909 fun ω => E ω + E' ω := aux_sym_1069.aux_sym_9113 hS
  have h_step_22970 : AuxNs2909 E := aux_sym_1069.aux_sym_9113 hE
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := aux_ne_lem_204 (p := p)
  let c : OnePoint (ZMod p) → ℝ≥0 := fun v =>
    if v = AuxNs269.aux_sym_205 p none then ϖ * ((4 * r : ℕ) : ℝ≥0) else ϖ * ((3 * r : ℕ) : ℝ≥0)
  let L := aux_sym_8347 S n (ϖ • auxDef_9918 (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • auxDef_9918 (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • auxDef_9918 (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) f)
  have aux_sym_9320 : ∀ v, L (fun ω => E ω + E' ω) v ⊞₂ c v • aux_sym_9505 W E' = L E v ⊞₂ c v • aux_sym_9505 W E' := by
    intro v
    dsimp only [L, c]
    unfold aux_sym_8347
    split_ifs
    · exact of_zmod_nnreal_lem_33 S hT₃ h_step_49465 hE _
    · exact of_zmod_nnreal_lem_33 S hT₁ hb₁ hE _
    · exact of_zmod_nnreal_lem_33 S hT₁ hb₁ hE _
  have hsum : ∑ v ∈ auxDef_8627 p, c v = ϖ * ((10 * r : ℕ) : ℝ≥0) := by
    rw [sum_eq_lem_241]
    simp only [c, h₁₃, h₂₃, if_false, if_true]
    push_cast
    ring
  have k₁ := sum_eq_of_zmod_nnreal_lem_10 hT hi₁ (auxDef_8627 p) (L fun ω => E ω + E' ω)
    (fun v _ => of_zmod_lem_6 S hT₁ hT₁ hT₃ hu₁ v) c (AuxNs269.aux_sym_205 p (some 0))
  have k₀ := sum_eq_of_zmod_nnreal_lem_10 hT hi₀ (auxDef_8627 p) (L E) (fun v _ => of_zmod_lem_6 S hT₁ hT₁ hT₃ h_step_22970 v) c
    (AuxNs269.aux_sym_205 p (some 0))
  rw [hsum] at k₁ k₀
  have key : aux_sym_312 p (auxDef_8627 p) (L fun ω => E ω + E' ω) (AuxNs269.aux_sym_205 p (some 0)) ⊞₂
      (ϖ * ((10 * r : ℕ) : ℝ≥0)) • aux_sym_9505 W E' =
      aux_sym_312 p (auxDef_8627 p) (L E) (AuxNs269.aux_sym_205 p (some 0)) ⊞₂ (ϖ * ((10 * r : ℕ) : ℝ≥0)) • aux_sym_9505 W E' := by
    rw [← k₁, ← k₀]
    exact congrArg (fun z => aux_sym_312 p (auxDef_8627 p) z (AuxNs269.aux_sym_205 p (some 0))) (funext aux_sym_9320)
  have hF : ((10 * r : ℕ) : ℝ≥0) • aux_sym_9505 W E' = ϖ⁻¹ • ((ϖ * ((10 * r : ℕ) : ℝ≥0)) • aux_sym_9505 W E') := by
    rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hϖ.ne', one_mul]
  show dist (ϖ⁻¹ • aux_sym_312 p (auxDef_8627 p) (L fun ω => E ω + E' ω) (AuxNs269.aux_sym_205 p (some 0)) ⊞₂
      ((10 * r : ℕ) : ℝ≥0) • aux_sym_9505 W E') (ϖ⁻¹ • aux_sym_312 p (auxDef_8627 p) (L E) (AuxNs269.aux_sym_205 p (some 0)) ⊞₂
      ((10 * r : ℕ) : ℝ≥0) • aux_sym_9505 W E') ≤ 0
  rw [hF, ← aux_sym_7451, ← aux_sym_7451, key, dist_self]

end aux_sym_10207.aux_sym_305.MeasurableMeasureNs85
