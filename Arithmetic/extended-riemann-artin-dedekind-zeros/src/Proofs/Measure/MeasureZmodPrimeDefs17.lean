module
public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Measure.MeasureMatrixDetEq8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} {r n : ℕ}

structure AuxNs2557 (S : aux_sym_10109 D) (n : ℕ) (σ : aux_decl_584 r) (Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)) {J : Type}
    (y : J → aux_decl_584 r) (δ : ℝ) where
  η : aux_sym_3096 p W.M
  aux_sym_4288 : η.AuxNs1207
  fld_752 : ∀ s : OnePoint (aux_sym_7932 p), aux_sym_34 Z (η.aux_sym_347 s)
  dist_fld_5 : ∀ v : AuxNs269, dist (η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p (v.aux_sym_205 p))) (zmodDef_159 S n σ Z v) ≤ δ
  pos : ∀ u : W.M.F, AuxNs3134 u → 0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) η
  neg : ∀ B : aux_sym_788, -aux_sym_8858 p n σ - δ ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (B.aux_sym_191 W)) η
  aux_sym_4155 : η.aux_sym_92 ≤ primeFinsetSumDef_8 p n σ + δ
  gen : ∀ j, AuxNs3837 p (y j) → ∀ v : AuxNs269, primeDef_70 p n (y j) σ - δ ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (zmodDef_159 S n (y j) Z v)) η
  con : ∀ j, (∀ (i : Fin r) (l : ℕ), ∀ μ ∈ aux_decl_165 p, (∃ i' l', σ i' l' μ ≠ 0) →
      y j i.castSucc l μ ≤ y j i.succ l μ + μ.toNNReal) →
    ∀ v : AuxNs269, (v = none → AuxNs3837 p (y j)) →
      primeSumDef p n (y j) σ - δ ≤ AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p (v.aux_sym_205 p)) (zmodDef_159 S n (y j) Z v) η

variable (S : aux_sym_10109 D) {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} {σ : aux_decl_584 r}

def AuxNs2557.aux_decl_105 {J J' : Type} {y : J → aux_decl_584 r} {y' : J' → aux_decl_584 r} (f : J → J') (hf : ∀ j, y' (f j) = y j)
    {δ δ' : ℝ} (h_step_9427 : δ' ≤ δ) (c : AuxNs2557 S n σ Z y' δ') : AuxNs2557 S n σ Z y δ where
  η := c.η
  aux_sym_4288 := c.aux_sym_4288
  fld_752 := c.fld_752
  dist_fld_5 v := (c.dist_fld_5 v).trans h_step_9427
  pos := c.pos
  neg B := le_trans (by linarith) (c.neg B)
  aux_sym_4155 := c.aux_sym_4155.trans (by linarith)
  gen j hj v := by
    have h := c.gen (f j) (by rw [hf]; exact hj) v
    rw [hf] at h
    linarith
  con j hj v aux_sym_6589 := by
    have h := c.con (f j) (by rw [hf]; exact hj) v (by rw [hf]; exact aux_sym_6589)
    rw [hf] at h
    linarith

end aux_sym_10207.AuxNs829
