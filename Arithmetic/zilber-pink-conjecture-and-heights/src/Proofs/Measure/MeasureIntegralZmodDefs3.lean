module
public import Proofs.Measure.MeasurePrimeNnreal9
public import Proofs.Measure.MeasurableMeasureIntegralLe56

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

structure dist_sum_aux (n : ℕ) (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (A C : ℕ → ℝ → ℝ≥0) (ε δ : ℝ) where
  η : aux_sym_3096 p W.M
  aux_sym_4288 : η.AuxNs1207
  fld_752 : ∀ s : OnePoint (aux_sym_7932 p), aux_sym_34 (aux_sym_352 E₁ E₂) (η.aux_sym_347 s)
  dist_fld_5 : ∀ s : OnePoint (ZMod p), dist (η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s)) (zmodNnrealDef_14 aux_sym_9860 n A C E₁ E₂ s) ≤ ε
  aux_sym_2940 : ∀ (a c : ℕ → ℝ → ℝ≥0), AuxNs5949 n a → AuxNs5949 n c → ∀ (v : OnePoint (ZMod p)) (L L' : aux_sym_1797 → ZMod (p ^ n)),
    AuxNs6901 E₁ E₂ v L L' →
    aux_decl_156 p n (a + c) C + ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) (aux_sym_9833.aux_sym_23 p (A m - C m)) -
        δ * (√(aux_decl_156 p n a a) + √(aux_decl_156 p n c c)) ≤
      aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (zmodPrimeNnrealDef_6 aux_sym_9860 n a L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n c L')) η
  pos : ∀ u : W.M.F, AuxNs3134 u → 0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) η
  neg : ∀ B : aux_sym_788, -aux_sym_127 p n A - aux_sym_127 p n C - δ ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (B.aux_sym_191 W)) η
  integral_finset_fld : η.aux_sym_92 ≤ ∑ m ∈ Finset.range n, ∫ μ in aux_decl_165 p, ((A m μ : ℝ) - C m μ) * μ ∂measureEnnrealDef p

structure ZmodNnrealFinsetStruct (n : ℕ) (h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)) (t lam e : ℝ) (k : ℕ) (om : ℕ → ℝ → ℝ≥0)
    (N' : Finset (OnePoint (ZMod p))) (ε₁ δ : ℝ) where
  β : dist_sum_aux aux_sym_9860 n h_step_36706 h_step_26997 (pS t lam e om n) (aux_sym_6561 t lam e om n) ε₁ δ
  b : dist_sum_aux aux_sym_9860 n h_step_36706 h_step_26997 (nnrealDef_49 t lam e om) (nnrealDef_77 e om) ε₁ δ
  aux_sym_7026 : ∀ s : OnePoint (ZMod p), s ∉ N' → ∀ L L' : aux_sym_1797 → ZMod (p ^ n), AuxNs6901 h_step_36706 h_step_26997 s L L' →
    t * aux_sym_8378 p t lam e om n (aux_sym_5446 t lam e om n) (auxDef_222 t lam e om n) - t * ε₁ ≤
      AuxNs4528.AuxNs6552 {aux_sym_138 (K := aux_sym_7932 p) p s}
        (fun _ => t.toNNReal • (zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_5446 t lam e om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_222 t lam e om n) L')) β.η
  zmod_finset_fld_2 : ∀ N : Finset (OnePoint (ZMod p)), Disjoint N N' → N.card = k →
    ∀ L L' : OnePoint (ZMod p) → aux_sym_1797 → ZMod (p ^ n), (∀ v ∈ N, AuxNs6901 h_step_36706 h_step_26997 v (L v) (L' v)) →
    lam * (aux_decl_156 p n (fun i μ => pS t lam e om n i μ + nnrealDef_49 t lam e om i μ) (pS t lam e om n) +
        aux_decl_156 p n (fun i μ => aux_sym_6561 t lam e om n i μ + nnrealDef_77 e om i μ) (aux_sym_6561 t lam e om n) - ε₁) ≤
      AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p))
        (fun v => t.toNNReal • (zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_223 t lam e om n) (L (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) ⊞₂
          zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_66 t lam e om n) (L' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)))) β.η
  zmod_finset_fld : ∀ N : Finset (OnePoint (ZMod p)), Disjoint N N' → N.card = k →
    ∀ L L' : OnePoint (ZMod p) → aux_sym_1797 → ZMod (p ^ n), (∀ v ∈ N, AuxNs6901 h_step_36706 h_step_26997 v (L v) (L' v)) →
    lam * (aux_decl_156 p n (nnrealDef_49 t lam e om) (nnrealDef_49 t lam e om) + aux_decl_156 p n (nnrealDef_77 e om) (nnrealDef_77 e om) +
        AuxNs4213.aux_sym_5344 e * (aux_sym_127 p n (nnrealDef_49 t lam e om) + aux_sym_127 p n (nnrealDef_77 e om)) - ε₁) ≤
      AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p))
        (fun v => t.toNNReal • (zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) (L (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) ⊞₂
          zmodPrimeNnrealDef_6 aux_sym_9860 n om (L' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)))) b.η

end aux_sym_9833
