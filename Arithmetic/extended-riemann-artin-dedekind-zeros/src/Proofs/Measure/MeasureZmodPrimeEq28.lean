module
public import Proofs.Measure.MeasurableMeasureZmodMem
public import Proofs.Measure.MeasureZmodPrime69
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurablePrimeNnreal2
public import Proofs.Measure.MeasurableMeasureIntegrableEqZero4
public import Proofs.Measure.MeasureZmodPrimeLe53
public import Proofs.ZMod.ZmodPrimeNnreal35

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4689

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

theorem aux_eq_lem_5692 (L : NnrealStruct2 p n) :
    L.a • nnrealDef_146 r L.b L.c = nnrealDef_190 r (L.a • L.b) (L.a • L.c) := by
  funext i j μ
  show L.a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * L.b j μ + L.c j μ) =
    (r - (i : ℕ)) • (L.a * L.b j μ) + L.a * L.c j μ
  rw [nsmul_eq_mul]
  ring

theorem dist_le_of_zmod_finset_lem (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : NnrealStruct2 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → AuxNs269)
    (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) {Δ : Type} {Z' : aux_sym_1797 → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, aux_sym_34 Z' (y v)) (aux_sym_5944 : AuxNs2909 Z) (h_step_29191 : Indep Z Z')
    (hhi : ∀ j μ, μ ∉ auxDef_1974 L.a → L.b j μ = 0 ∧ L.c j μ = 0) (s : AuxNs269) :
    dist (zmodFinsetDef_15 S L r N ℓ y Z s) (zmodDef_159 S n (nnrealIndicatorDef_4 r L.a L.b L.c) Z s ⊞₂ aux_sym_312 p N y (s.aux_sym_205 p)) ^ 2 ≤
      aux_decl_862 p r n := by
  have hK := AuxNs3473.aux_lem_18757 (r := r) L
  have hnorm : aux_sym_2804 (zmodFinsetDef_15 S L r N ℓ y Z s) ^ 2 ≤
      ∑ j ∈ Finset.range n, integralZmodPrimeDef_2 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j +
        aux_sym_2804 (aux_sym_312 p N y (s.aux_sym_205 p)) ^ 2 := by
    have h := finset_sum_le_of_zmod_lem_3 S hW hn aux_sym_5944 h_step_29191 N (fun _ => L.a • L.b) (fun _ => L.a • L.c)
      (fun _ => AuxNs3473.of_nnreal_lem_244 L.fld_371 L.fld_2396 L.a)
      (fun _ => AuxNs3473.of_nnreal_lem_244 L.fld_1563 L.fld_2396 L.a) ℓ hℓ hy (s.aux_sym_205 p)
    rw [zmodFinsetDef_15, aux_eq_lem_5692]
    exact h
  have hfix : aux_sym_34 Z' (aux_sym_312 p N y (s.aux_sym_205 p)) := aux_sym_4249.AuxNs4096.AuxNs148.of_zmod_finset_lem_13 hy _
  have h0 : aux_sym_6129 (zmodDef_159 S n (nnrealIndicatorDef_4 r L.a L.b L.c) Z s) (aux_sym_312 p N y (s.aux_sym_205 p)) = 0 :=
    aux_eq_zero_lem_338 h_step_29191 (aux_lem_11483 S hK aux_sym_5944 s) (aux_lem_4526 S hK aux_sym_5944 s) hfix
  have hT : aux_sym_2804 (zmodDef_159 S n (nnrealIndicatorDef_4 r L.a L.b L.c) Z s) ^ 2 =
      primeSumDef p n (nnrealIndicatorDef_4 r L.a L.b L.c) (nnrealIndicatorDef_4 r L.a L.b L.c) := by
    rw [← aux_sym_2604]
    exact aux_eq_lem_2989 S hK hK aux_sym_5944 s
  have aux_sym_903 : aux_sym_2804 (zmodDef_159 S n (nnrealIndicatorDef_4 r L.a L.b L.c) Z s ⊞₂ aux_sym_312 p N y (s.aux_sym_205 p)) ^ 2 =
      primeSumDef p n (nnrealIndicatorDef_4 r L.a L.b L.c) (nnrealIndicatorDef_4 r L.a L.b L.c) + aux_sym_2804 (aux_sym_312 p N y (s.aux_sym_205 p)) ^ 2 := by
    rw [aux_eq_lem_15214, h0, hT]
    ring
  have hd : ∀ x x' : W.M.F, dist x x' ^ 2 = aux_sym_2804 x ^ 2 + aux_sym_2804 x' ^ 2 - 2 * aux_sym_6129 x x' := by
    intro x x'
    unfold aux_sym_6129
    ring
  have hsum := AuxNs3473.finset_sum_le_of_zmod_lem (r := r) hp L hN hhi
  have aux_sym_8200 := AuxNs3473.le_of_zmod_finset_lem_5 S hW hn hp hrp L hN ℓ hℓ hy aux_sym_5944 h_step_29191 hhi s
  rw [hd]
  linarith

end aux_sym_10207.AuxNs4689
