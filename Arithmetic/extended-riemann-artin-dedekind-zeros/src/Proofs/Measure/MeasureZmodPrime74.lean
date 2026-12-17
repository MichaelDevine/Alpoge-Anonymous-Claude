module
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurePolyPrime4
public import Proofs.Measure.MeasurePolyDet3
public import Proofs.Submodule.SubmodulePrimeFilterDefs2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n r : ℕ}

def AuxNs269.aux_sym_283 (p : ℕ) [Fact p.Prime] (v : AuxNs269) : OnePoint (aux_sym_7932 p) := aux_sym_138 (K := aux_sym_7932 p) p (AuxNs269.aux_sym_205 p v)

structure ZmodNnrealStruct2 (n : ℕ) (U : Set ℝ) (Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)) (v₀ : ℤ)
    (c : Fin (r + 1) → ℕ → ℝ≥0) (η : aux_sym_3096 p W.M) : Prop where
  aux_sym_4288 : η.AuxNs1207
  fix : ∀ s, aux_sym_34 Z (η.aux_sym_347 s)
  pos : ∀ u : W.M.F, AuxNs3134 u → 0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) η
  neg : ∀ B : aux_sym_788, -aux_sym_8858 p n (aux_sym_10075 c U) ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (B.aux_sym_191 W)) η
  aux_sym_9005 : aux_sym_2804 η ^ 2 = primeSumDef p n (aux_sym_10075 c U) (aux_sym_10075 c U)
  con : ∀ y, nnrealDef_51 n y → nnrealDef_23 p (aux_sym_9676 U) (aux_sym_10075 y U) →
    primeSumDef p n (aux_sym_10075 y U) (aux_sym_10075 c U) ≤ AuxNs4528.aux_sym_281 (AuxNs269.aux_sym_283 p (some v₀)) (zmodDef_34 S n (aux_sym_10075 y U) Z v₀) η
  fib : nnrealDef_23 p (aux_sym_9676 U) (aux_sym_10075 c U) → η.aux_sym_347 (AuxNs269.aux_sym_283 p (some v₀)) = zmodDef_34 S n (aux_sym_10075 c U) Z v₀
  dg : AuxNs3837 p (aux_sym_10075 c U) → η.aux_sym_92 ≤ primeFinsetSumDef_8 p n (aux_sym_10075 c U)
  nnreal_fld_6 : AuxNs3837 p (aux_sym_10075 c U) → ∀ x : ℝ≥0, x ≤ 1 →
    x * primeSumDef p n (auxDef_280 r n (aux_sym_9676 U)) (aux_sym_10075 c U) ≤ AuxNs4528.aux_sym_281 OnePoint.infty (x • zmodDef_173 S n (auxDef_280 r n (aux_sym_9676 U)) Z) η
  fld_543 : AuxNs3837 p (aux_sym_10075 c U) → ∀ y, nnrealDef_51 n y → AuxNs3837 p (aux_sym_10075 y U) → nnrealDef_23 p (aux_sym_9676 U) (aux_sym_10075 y U) →
    primeSumDef p n (aux_sym_10075 y U) (aux_sym_10075 c U) ≤ AuxNs4528.aux_sym_281 OnePoint.infty (zmodDef_173 S n (aux_sym_10075 y U) Z) η
  gen : AuxNs3837 p (aux_sym_10075 c U) → ∀ y, nnrealDef_51 n y → AuxNs3837 p (aux_sym_10075 y U) → ∀ v : AuxNs269,
    aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (zmodDef_159 S n (aux_sym_10075 y U) Z v)) η = primeDef_70 p n (aux_sym_10075 y U) (aux_sym_10075 c U)
  fld_2704 : auxDef_13596 p (aux_sym_10075 c U) → ∀ v : AuxNs269, η.aux_sym_347 (AuxNs269.aux_sym_283 p v) = zmodDef_159 S n (aux_sym_10075 c U) Z v
  fld_1273 : auxDef_13596 p (aux_sym_10075 c U) → ∀ (v : ℤ) y, nnrealDef_51 n y → nnrealDef_23 p (aux_sym_9676 U) (aux_sym_10075 y U) →
    primeSumDef p n (aux_sym_10075 y U) (aux_sym_10075 c U) ≤ AuxNs4528.aux_sym_281 (AuxNs269.aux_sym_283 p (some v)) (zmodDef_34 S n (aux_sym_10075 y U) Z v) η

end aux_sym_10207.AuxNs829
