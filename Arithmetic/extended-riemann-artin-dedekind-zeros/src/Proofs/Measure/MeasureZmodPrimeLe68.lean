module
public import Proofs.Measure.MeasurableMeasurePrime9
public import Proofs.Measure.MeasureZmodPrimeDefs22
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurableMatrixZmod
public import Proofs.Measure.MeasurableMeasureIntegral80
public import Proofs.Measure.MeasureZmodPrimeLe46
import Proofs.Topology.PrimeTendstoEventuallyEq2
import Proofs.Measure.MeasureIntegralPolyEq3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4689.AuxNs4331

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214 aux_sym_10207.AuxNs4689

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

private theorem sum_le_of_zmod_finset_lem_7 (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → W.M.F)
    (s : OnePoint (ZMod p)) (u : W.M.F) : ∑ v ∈ N, aux_sym_6129 (z v) u ≤ aux_sym_6129 (aux_sym_312 p N z s) u := by
  have h := sum_le_lem_121 p (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => z (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v))
    (aux_sym_138 (K := aux_sym_7932 p) p s) u
  rw [Finset.sum_map] at h
  simpa only [AuxNs5099.eq_of_zmod_lem_284, aux_sym_312] using h

private theorem of_nnreal_lem_445 {aux_sym_7644 : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : aux_sym_9833.AuxNs5949 aux_sym_7644 b) (h_step_13365 : aux_sym_7644 ≤ n) :
    aux_sym_9833.AuxNs5949 n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun m hm => hb.2.2.2 m (h_step_13365.trans hm)⟩

private theorem nnreal_lem_17 (a : ℝ≥0) (lo : ℝ) (b c : ℕ → ℝ → ℝ≥0) (B : Set ℝ)
    (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    (((a • nnrealDef_146 r b c) i j μ + (a • nnrealDef_146 r b c) (Fin.rev i) j μ : ℝ≥0) : ℝ) *
        (nnrealIndicatorDef_8 r (a : ℝ) lo b c B i j μ : ℝ) =
      2 / 3 * ((nnrealIndicatorDef_8 r (a : ℝ) lo b c B i j μ : ℝ) * (nnrealIndicatorDef_8 r (a : ℝ) lo b c B i j μ : ℝ)) := by
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  have aux_sym_6589 : r - ((Fin.rev i : Fin (r + 1)) : ℕ) = i := by rw [Fin.val_rev]; omega
  simp only [nnrealIndicatorDef_8, nnrealDef_146, Pi.smul_apply, smul_eq_mul, aux_sym_6589]
  by_cases h : μ ∈ iUnionDef_2 (a : ℝ) lo B
  · rw [Set.indicator_of_mem h, Real.coe_toNNReal _ (by positivity)]
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_sub hi]
    ring
  · simp [Set.indicator_of_notMem h]

private theorem of_nnreal_lem_386 {a : ℝ≥0} {lo : ℝ} {b c : ℕ → ℝ → ℝ≥0} {B : Set ℝ}
    (hA : auxDef_3059 n (a • nnrealDef_146 r b c)) (hK : auxDef_3059 n (nnrealIndicatorDef_8 r (a : ℝ) lo b c B)) (i : Fin (r + 1)) :
    aux_sym_9833.Cone.aux_decl_156 p n ((a • nnrealDef_146 r b c) i) (nnrealIndicatorDef_8 r (a : ℝ) lo b c B i) +
        aux_sym_9833.Cone.aux_decl_156 p n ((a • nnrealDef_146 r b c) (Fin.rev i)) (nnrealIndicatorDef_8 r (a : ℝ) lo b c B i) =
      2 / 3 * aux_sym_9833.Cone.aux_decl_156 p n (nnrealIndicatorDef_8 r (a : ℝ) lo b c B i) (nnrealIndicatorDef_8 r (a : ℝ) lo b c B i) := by
  rw [← aux_sym_9833.eq_of_nnreal_lem_260 (hA i) (hA (Fin.rev i)) (hK i)]
  unfold aux_sym_9833.Cone.aux_decl_156
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold integralPrimeNnrealDef
  rw [← integral_const_mul]
  congr 1
  funext μ
  unfold aux_sym_9833.aux_sym_23
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [Set.indicator_of_mem hμ]
    exact nnreal_lem_17 a lo b c B i j μ
  · simp [Set.indicator_of_notMem hμ]

private theorem of_nnreal_lem_313 {a : ℝ≥0} {lo : ℝ} {b c : ℕ → ℝ → ℝ≥0} {B : Set ℝ}
    (hA : auxDef_3059 n (a • nnrealDef_146 r b c)) (hK : auxDef_3059 n (nnrealIndicatorDef_8 r (a : ℝ) lo b c B)) :
    3 * primeSumDef p n (a • nnrealDef_146 r b c) (nnrealIndicatorDef_8 r (a : ℝ) lo b c B) =
      primeSumDef p n (nnrealIndicatorDef_8 r (a : ℝ) lo b c B) (nnrealIndicatorDef_8 r (a : ℝ) lo b c B) := by
  unfold primeSumDef
  have h_step_28251 : ∑ i, aux_sym_9833.Cone.aux_decl_156 p n ((a • nnrealDef_146 r b c) (Fin.rev i)) (nnrealIndicatorDef_8 r (a : ℝ) lo b c B i) =
      ∑ i, aux_sym_9833.Cone.aux_decl_156 p n ((a • nnrealDef_146 r b c) i) (nnrealIndicatorDef_8 r (a : ℝ) lo b c B i) :=
    Equiv.sum_comp Fin.revPerm fun i => aux_sym_9833.Cone.aux_decl_156 p n ((a • nnrealDef_146 r b c) i) (nnrealIndicatorDef_8 r (a : ℝ) lo b c B i)
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => of_nnreal_lem_386 (p := p) hA hK i
  rw [Finset.sum_add_distrib, h_step_28251, ← Finset.mul_sum] at hsum
  linarith

theorem le_of_zmod_finset_lem_7 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : NnrealStruct2 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → AuxNs269)
    (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) {Δ : Type} {Z' : aux_sym_1797 → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, aux_sym_34 Z' (y v)) (aux_sym_5944 : AuxNs2909 Z) (h_step_29191 : Indep Z Z') {B : Set ℝ} (hB : measurableDef L B) (s : AuxNs269) :
    aux_sym_2804 (zmodDef_159 S n (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) Z s) ^ 2 ≤
      aux_sym_6129 (zmodFinsetDef_15 S L r N ℓ y Z s) (zmodDef_159 S n (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) Z s) := by
  have hK : auxDef_3059 n (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) := of_measurable_lem_18 L hB.1
  have hA : auxDef_3059 n (L.a • nnrealDef_146 r L.b L.c) :=
    MeasurableMatrixNs.of_nnreal_lem_409 L.a (of_nnreal_lem_445 L.fld_371 L.fld_2396) (of_nnreal_lem_445 L.fld_1563 L.fld_2396)
  have hu : ∀ v, zmodDef_159 S n (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) Z s = zmodDef_159 S n (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) Z (ℓ v) :=
    fun v => (aux_eq_lem_16253 S hK (fun _ => rfl) aux_sym_5944 s).trans (aux_eq_lem_16253 S hK (fun _ => rfl) aux_sym_5944 (ℓ v)).symm
  have h_step_12338 : ∀ v ∈ N, primeSumDef p n (L.a • nnrealDef_146 r L.b L.c) (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) ≤
      aux_sym_6129 (zmodDef_159 S n (L.a • nnrealDef_146 r L.b L.c) Z (ℓ v) ⊞₂ y v) (zmodDef_159 S n (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) Z s) := by
    intro v aux_sym_6589
    have h0 : aux_sym_6129 (zmodDef_159 S n (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) Z s) (y v) = 0 :=
      aux_eq_zero_lem_338 h_step_29191 (aux_lem_11483 S hK aux_sym_5944 s) (aux_lem_4526 S hK aux_sym_5944 s) (hy v aux_sym_6589)
    have hg : aux_sym_6129 (zmodDef_159 S n (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) Z s) (zmodDef_159 S n (L.a • nnrealDef_146 r L.b L.c) Z (ℓ v)) =
        primeSumDef p n (L.a • nnrealDef_146 r L.b L.c) (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) := by
      rw [aux_sym_876, hu v]
      exact aux_eq_lem_2989 S hA hK aux_sym_5944 (ℓ v)
    have hb := aux_lem_27896 (zmodDef_159 S n (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) Z s) (zmodDef_159 S n (L.a • nnrealDef_146 r L.b L.c) Z (ℓ v)) (y v)
    rw [aux_sym_876]
    linarith
  have hsum := sum_le_of_zmod_finset_lem_7 N (fun v => zmodDef_159 S n (L.a • nnrealDef_146 r L.b L.c) Z (ℓ v) ⊞₂ y v) (s.aux_sym_205 p)
    (zmodDef_159 S n (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) Z s)
  have hle := Finset.sum_le_sum h_step_12338
  rw [Finset.sum_const, hN, nsmul_eq_mul] at hle
  have h_step_14260 : aux_sym_2804 (zmodDef_159 S n (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) Z s) ^ 2 =
      primeSumDef p n (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) := by
    rw [← aux_sym_2604]
    exact aux_eq_lem_2989 S hK hK aux_sym_5944 s
  have h3 := of_nnreal_lem_313 (p := p) hA hK
  have hL : zmodFinsetDef_15 S L r N ℓ y Z s =
      aux_sym_312 p N (fun v => zmodDef_159 S n (L.a • nnrealDef_146 r L.b L.c) Z (ℓ v) ⊞₂ y v) (s.aux_sym_205 p) := rfl
  rw [hL, h_step_14260]
  push_cast at hle
  linarith

end aux_sym_10207.AuxNs4689.AuxNs4331
