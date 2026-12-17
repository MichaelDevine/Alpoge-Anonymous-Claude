module
public import Proofs.Measure.MeasurableMeasureZmodMem
public import Proofs.Measure.MeasurablePrimeNnreal2
public import Proofs.Measure.MeasurableMeasureIntegrable107
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurableMatrixZmod
public import Proofs.Measure.MeasureZmodPrimeLe46

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4689.AuxNs3473

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214 aux_sym_10207.AuxNs4689

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

theorem le_of_zmod_finset_lem_5 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : NnrealStruct2 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → AuxNs269)
    (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) {Δ : Type} {Z' : aux_sym_1797 → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, aux_sym_34 Z' (y v)) (aux_sym_5944 : AuxNs2909 Z) (h_step_29191 : Indep Z Z')
    (hhi : ∀ j μ, μ ∉ auxDef_1974 L.a → L.b j μ = 0 ∧ L.c j μ = 0) (s : AuxNs269) :
    primeSumDef p n (nnrealIndicatorDef_4 r L.a L.b L.c) (nnrealIndicatorDef_4 r L.a L.b L.c) + aux_sym_2804 (aux_sym_312 p N y (s.aux_sym_205 p)) ^ 2 ≤
      aux_sym_6129 (zmodFinsetDef_15 S L r N ℓ y Z s) (zmodDef_159 S n (nnrealIndicatorDef_4 r L.a L.b L.c) Z s ⊞₂ aux_sym_312 p N y (s.aux_sym_205 p)) := by
  have hK : auxDef_3059 n (nnrealIndicatorDef_4 r L.a L.b L.c) := aux_lem_18757 L
  have hb : aux_sym_9833.AuxNs5949 n L.b := by
    obtain ⟨hm, hB, ha, hz⟩ := L.fld_371
    exact ⟨hm, hB, ha, fun m hm' => hz m (L.fld_2396.trans hm')⟩
  have hc : aux_sym_9833.AuxNs5949 n L.c := by
    obtain ⟨hm, hB, ha, hz⟩ := L.fld_1563
    exact ⟨hm, hB, ha, fun m hm' => hz m (L.fld_2396.trans hm')⟩
  have hX : auxDef_3059 n (L.a • nnrealDef_146 r L.b L.c) := aux_sym_10207.AuxNs214.MeasurableMatrixNs.of_nnreal_lem_409 L.a hb hc
  have h1 := AuxNs4331.le_of_zmod_finset_lem_8 S hW hn hp hrp L hN ℓ hℓ hy aux_sym_5944 h_step_29191 s
  have hT : aux_sym_2804 (zmodDef_159 S n (nnrealIndicatorDef_4 r L.a L.b L.c) Z s) ^ 2 =
      primeSumDef p n (nnrealIndicatorDef_4 r L.a L.b L.c) (nnrealIndicatorDef_4 r L.a L.b L.c) := by
    rw [← aux_sym_2604]
    exact aux_eq_lem_2989 S hK hK aux_sym_5944 s
  have h2 := aux_sym_9833.Cone.sum_le_of_zmod_lem N y (fun v => zmodDef_159 S n (L.a • nnrealDef_146 r L.b L.c) Z (ℓ v)) (s.aux_sym_205 p)
  have h0 : ∑ v ∈ N, ∑ w ∈ N, aux_sym_6129 (y w) (zmodDef_159 S n (L.a • nnrealDef_146 r L.b L.c) Z (ℓ v)) = 0 :=
    Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w hw => by
      rw [aux_sym_876]
      exact aux_eq_zero_lem_338 h_step_29191 (aux_lem_11483 S hX aux_sym_5944 (ℓ v)) (aux_lem_4526 S hX aux_sym_5944 (ℓ v)) (hy w hw)
  have aux_sym_9320 : (fun v => y v ⊞₂ zmodDef_159 S n (L.a • nnrealDef_146 r L.b L.c) Z (ℓ v)) =
      fun v => zmodDef_159 S n (L.a • nnrealDef_146 r L.b L.c) Z (ℓ v) ⊞₂ y v := funext fun v => aux_sym_7494 _ _
  rw [h0, add_zero, aux_sym_9320] at h2
  have h3 : aux_sym_6129 (zmodFinsetDef_15 S L r N ℓ y Z s) (aux_sym_312 p N y (s.aux_sym_205 p)) = aux_sym_6129 (aux_sym_312 p N y (s.aux_sym_205 p)) (zmodFinsetDef_15 S L r N ℓ y Z s) :=
    aux_sym_876 _ _
  have h4 := aux_lem_27896 (zmodFinsetDef_15 S L r N ℓ y Z s) (zmodDef_159 S n (nnrealIndicatorDef_4 r L.a L.b L.c) Z s) (aux_sym_312 p N y (s.aux_sym_205 p))
  unfold zmodFinsetDef_15 at h1 h3 h4 ⊢
  linarith

end aux_sym_10207.AuxNs4689.AuxNs3473
