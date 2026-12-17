module
public import Proofs.Measure.MeasureIntegralZmodDefs3
public import Proofs.Measure.MeasurePrimeDistLe
public import Proofs.Measure.MeasureZmodPrime179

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

theorem aux_le_lem_403 {t lam e aux_sym_5898 : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : NnrealStruct4 t lam e aux_sym_5898 k i₀ n om)
    {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)} (h_step_53101 : AuxNs2909 (aux_sym_352 h_step_36706 h_step_26997)) {N' : Finset (OnePoint (ZMod p))} {ε₁ δ : ℝ}
    (T : ZmodNnrealFinsetStruct aux_sym_9860 n h_step_36706 h_step_26997 t lam e k om N' ε₁ δ) {N : Finset (OnePoint (ZMod p))} (hN : N.card = k)
    (hNN : Disjoint N N') (L L' : OnePoint (ZMod p) → aux_sym_1797 → ZMod (p ^ n))
    (hF : ∀ v ∈ N, AuxNs6901 h_step_36706 h_step_26997 v (L v) (L' v)) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, AuxNs3134 (y v))
    (B : OnePoint (ZMod p) → aux_sym_788) (z : OnePoint (ZMod p) → W.M.F) {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hz : ∀ v ∈ N, dist (z v) (t.toNNReal • (((zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) (L v) ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om (L' v)) ⊞₂ y v) ⊞₂
      (AuxNs4213.aux_sym_5344 e).toNNReal • (B v).aux_sym_191 W)) ≤ t * η)
    {M : ℝ} (hM : 1 ≤ M) (hMb : aux_decl_156 p n (nnrealDef_49 t lam e om) (nnrealDef_49 t lam e om) + aux_decl_156 p n (nnrealDef_77 e om) (nnrealDef_77 e om) ≤ M)
    (hε₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ ε₁) :
    dist ((aux_sym_8794 N z).aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p ((0 : ZMod p) : OnePoint (ZMod p)))) (lam.toNNReal • zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_49 t lam e om) (nnrealDef_77 e om) h_step_36706 h_step_26997 ((0 : ZMod p) : OnePoint (ZMod p))) ^ 2 ≤
      2 * (aux_sym_2804 (aux_sym_8794 N z) ^ 2 - lam ^ 2 * (aux_decl_156 p n (nnrealDef_49 t lam e om) (nnrealDef_49 t lam e om) +
        aux_decl_156 p n (nnrealDef_77 e om) (nnrealDef_77 e om))) + 40 * lam ^ 2 * M * (η + ε₁) := by
  classical
  set R := aux_sym_138 (K := aux_sym_7932 p) p with hR
  set G := aux_decl_156 p n (nnrealDef_49 t lam e om) (nnrealDef_49 t lam e om) + aux_decl_156 p n (nnrealDef_77 e om) (nnrealDef_77 e om) with hG
  set aux_sym_9404 := aux_sym_127 p n (nnrealDef_49 t lam e om) + aux_sym_127 p n (nnrealDef_77 e om) with hmb
  set aux_sym_5344 := AuxNs4213.aux_sym_5344 e with h_step_7003
  have ht : 0 < t := h.aux_sym_2130
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  have aux_sym_6910 : 0 < lam := by rw [h.aux_sym_2466]; positivity
  have h_step_38918 : 0 ≤ aux_sym_5344 := by rw [h_step_7003, AuxNs4213.aux_sym_5344]; linarith [h.aux_sym_1729]
  have h_step_1020 : aux_sym_5344 ≤ 1 := by rw [h_step_7003, AuxNs4213.aux_sym_5344]; linarith [h.aux_sym_2272]
  have hT : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal _ ht.le
  have hL : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal _ aux_sym_6910.le
  have h_step_6216 : ((aux_sym_5344.toNNReal : ℝ≥0) : ℝ) = aux_sym_5344 := Real.coe_toNNReal _ h_step_38918
  obtain ⟨h_step_18188, hsY⟩ := aux_lem_1513 h
  set x0 := zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_49 t lam e om) (nnrealDef_77 e om) h_step_36706 h_step_26997 ((0 : ZMod p) : OnePoint (ZMod p)) with hx0
  have hnb : aux_sym_2804 x0 ^ 2 = G := Cone.AuxStruct209.eq_of_zmod_lem_171 aux_sym_9860 h_step_18188 hsY h_step_53101 _
  have h_step_41509 : 0 ≤ G := hnb ▸ sq_nonneg _
  set s := √G with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsG : s ^ 2 = G := Real.sq_sqrt h_step_41509
  have hnx : aux_sym_2804 x0 = s := by
    rw [hs, ← hnb, Real.sqrt_sq (aux_sym_10020.aux_sym_6881 _)]
  have h_step_35520 : s ≤ M := by
    have h1 : s ≤ √M := Real.sqrt_le_sqrt hMb
    have h2 : √M ≤ M := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  have hinv : ∀ u, Function.invFun R (R u) = u := fun u => Function.leftInverse_invFun R.injective u
  have hcard : (N.map R).card = k := by rw [Finset.card_map, hN]
  have aux_sym_10268 : ∀ u ∈ N, ∀ v : OnePoint (aux_sym_7932 p),
      AuxNs4528.aux_sym_281 v (t.toNNReal • (zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) (L u) ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om (L' u))) T.b.η -
          t * aux_sym_5344 * (aux_sym_9404 + δ) ≤
        AuxNs4528.aux_sym_281 v (t.toNNReal • (((zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) (L u) ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om (L' u)) ⊞₂ y u) ⊞₂
          aux_sym_5344.toNNReal • (B u).aux_sym_191 W)) T.b.η := by
    intro u hu v
    have hpos := T.b.pos (y u) (hy u hu)
    have hneg := T.b.neg (B u)
    rw [aux_sym_10020.aux_sym_7451 t.toNNReal ((zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) (L u) ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om (L' u)) ⊞₂ y u),
      aux_sym_10020.aux_sym_7451 t.toNNReal (zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) (L u) ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om (L' u)) (y u)]
    have e1 := AuxNs4528.aux_le_lem_10053 T.b.η v
      (t.toNNReal • (zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) (L u) ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om (L' u)) ⊞₂ t.toNNReal • y u)
      (t.toNNReal • aux_sym_5344.toNNReal • (B u).aux_sym_191 W)
    have e2 := AuxNs4528.aux_le_lem_10053 T.b.η v
      (t.toNNReal • (zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) (L u) ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om (L' u))) (t.toNNReal • y u)
    rw [AuxNs4528.eq_of_nnreal_lem_331, aux_sym_10020.aux_sym_1725, hT] at e2
    rw [AuxNs4528.eq_of_nnreal_lem_331, AuxNs4528.eq_of_nnreal_lem_331, aux_sym_10020.aux_sym_1725, aux_sym_10020.aux_sym_1725, hT, h_step_6216] at e1
    have h1 : 0 ≤ t * aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (y u)) T.b.η := mul_nonneg ht.le hpos
    have h2 : t * aux_sym_5344 * (-aux_sym_127 p n (nnrealDef_49 t lam e om) - aux_sym_127 p n (nnrealDef_77 e om) - δ) ≤
        t * aux_sym_5344 * aux_sym_6129 (AuxNs4528.aux_sym_2745 _ ((B u).aux_sym_191 W)) T.b.η :=
      mul_le_mul_of_nonneg_left hneg (mul_nonneg ht.le h_step_38918)
    rw [hmb]
    linarith
  set aux_sym_5829 : OnePoint (ZMod p) → W.M.F := fun u => t.toNNReal • (((zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) (L u) ⊞₂
    zmodPrimeNnrealDef_6 aux_sym_9860 n om (L' u)) ⊞₂ y u) ⊞₂ aux_sym_5344.toNNReal • (B u).aux_sym_191 W) with aux_sym_9320
  have aux_sym_6193 := T.zmod_finset_fld N hNN hN L L' hF
  have hsum : ∑ v ∈ N.map R, AuxNs4528.aux_sym_281 v (t.toNNReal • (zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) (L (Function.invFun R v)) ⊞₂
        zmodPrimeNnrealDef_6 aux_sym_9860 n om (L' (Function.invFun R v)))) T.b.η - ∑ _v ∈ N.map R, t * aux_sym_5344 * (aux_sym_9404 + δ) ≤
      ∑ v ∈ N.map R, AuxNs4528.aux_sym_281 v (aux_sym_5829 (Function.invFun R v)) T.b.η := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v aux_sym_6589 => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 aux_sym_6589
    rw [hinv]
    exact aux_sym_10268 u hu _
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
  have aux_sym_7550 : (k : ℝ) * (t * aux_sym_5344 * (aux_sym_9404 + δ)) = lam * aux_sym_5344 * (aux_sym_9404 + δ) := by rw [h.aux_sym_2466]; ring
  have aux_sym_8921 : lam * (G - ε₁ - aux_sym_5344 * δ) ≤ AuxNs4528.AuxNs6552 (N.map R) (fun v => aux_sym_5829 (Function.invFun R v)) T.b.η := by
    unfold AuxNs4528.AuxNs6552 at aux_sym_6193 ⊢
    rw [← h_step_7003, ← hmb] at aux_sym_6193
    linarith
  set ξ := lam.toNNReal • T.b.η with h_step_39748
  have hξ : ξ.AuxNs1207 := T.b.aux_sym_4288.smul _
  have hfb : dist (T.b.η.aux_sym_347 (R ((0 : ZMod p) : OnePoint (ZMod p)))) x0 ≤ ε₁ := T.b.dist_fld_5 _
  have h_step_30893 : aux_sym_2804 T.b.η ≤ s + ε₁ := by
    rw [← AuxNs4528.aux_eq_lem_8989 T.b.η (R ((0 : ZMod p) : OnePoint (ZMod p))), ← hnx]
    simp only [aux_sym_10020.aux_sym_2804]
    linarith [dist_triangle (T.b.η.aux_sym_347 (R ((0 : ZMod p) : OnePoint (ZMod p)))) x0 0]
  have h_step_16964 : aux_sym_2804 ξ ≤ lam * (s + ε₁) := by
    rw [h_step_39748, aux_sym_10020.aux_eq_lem_14871, hL]
    exact mul_le_mul_of_nonneg_left h_step_30893 aux_sym_6910.le
  have hx : dist (ξ.aux_sym_347 (R ((0 : ZMod p) : OnePoint (ZMod p)))) (lam.toNNReal • x0) ≤ lam * ε₁ := by
    rw [h_step_39748, AuxNs4528.aux_eq_lem_6979, aux_sym_10020.dist_eq_of_nnreal_lem, hL]
    exact mul_le_mul_of_nonneg_left hfb aux_sym_6910.le
  have hD : lam ^ 2 * (G - ε₁ - aux_sym_5344 * δ) ≤ AuxNs4528.AuxNs6552 (N.map R) (fun v => aux_sym_5829 (Function.invFun R v)) ξ := by
    rw [h_step_39748, AuxNs4528.eq_of_nnreal_lem_238, hL]
    have := mul_le_mul_of_nonneg_left aux_sym_8921 aux_sym_6910.le
    calc lam ^ 2 * (G - ε₁ - aux_sym_5344 * δ) = lam * (lam * (G - ε₁ - aux_sym_5344 * δ)) := by ring
      _ ≤ _ := this
  have hn : aux_sym_2804 ξ ^ 2 ≤ lam ^ 2 * (G - ε₁ - aux_sym_5344 * δ) + lam ^ 2 * (2 * ε₁ * s + ε₁ ^ 2 + ε₁ + aux_sym_5344 * δ) := by
    have h1 : aux_sym_2804 ξ ^ 2 ≤ (lam * (s + ε₁)) ^ 2 := pow_le_pow_left₀ (aux_sym_10020.aux_sym_6881 _) h_step_16964 2
    have h2 : (lam * (s + ε₁)) ^ 2 = lam ^ 2 * (G - ε₁ - aux_sym_5344 * δ) + lam ^ 2 * (2 * ε₁ * s + ε₁ ^ 2 + ε₁ + aux_sym_5344 * δ) := by
      rw [← hsG]; ring
    linarith
  have h_step_45611 : ∀ v ∈ N.map R, dist (z (Function.invFun R v)) (aux_sym_5829 (Function.invFun R v)) ≤ t * η := by
    intro v aux_sym_6589
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 aux_sym_6589
    rw [hinv]
    exact hz u hu
  have key := dist_card_le_of_finset_lem_2 p (N.map R) (fun v => z (Function.invFun R v)) (fun v => aux_sym_5829 (Function.invFun R v)) hξ
    (R ((0 : ZMod p) : OnePoint (ZMod p))) (lam.toNNReal • x0) hD hn h_step_45611 hx
  rw [Cone.aux_sym_8794, ← hR, aux_eq_lem_14502]
  rw [hcard] at key
  have h4 : (k : ℝ) * (t * η) * aux_sym_2804 ξ ≤ lam * η * (lam * (s + ε₁)) := by
    rw [show (k : ℝ) * (t * η) = lam * η by rw [h.aux_sym_2466]; ring]
    exact mul_le_mul_of_nonneg_left h_step_16964 (mul_nonneg aux_sym_6910.le hη)
  have hb1 : aux_sym_5344 * δ ≤ ε₁ := by
    have := mul_le_mul_of_nonneg_right h_step_1020 hδ₀
    linarith
  have hb2 : ε₁ * s ≤ ε₁ * M := mul_le_mul_of_nonneg_left h_step_35520 hε₀
  have h_step_52102 : ε₁ ^ 2 ≤ ε₁ := by rw [_root_.sq]; exact mul_le_of_le_one_left hε₀ hε₁
  have h_step_34045 : η * s ≤ η * M := mul_le_mul_of_nonneg_left h_step_35520 hη
  have h_step_53896 : η * ε₁ ≤ η := mul_le_of_le_one_right hη hε₁
  have h_step_30172 : ε₁ ≤ M * ε₁ := le_mul_of_one_le_left hε₀ hM
  have h_step_34718 : η ≤ M * η := le_mul_of_one_le_left hη hM
  have h_step_42392 : 4 * ε₁ + 4 * (aux_sym_5344 * δ) + 4 * (ε₁ * s) + 4 * ε₁ ^ 2 + 4 * (η * s) + 4 * (η * ε₁) ≤
      40 * M * (η + ε₁) := by linarith
  have hfin := mul_le_mul_of_nonneg_left h_step_42392 (sq_nonneg lam)
  linarith

end aux_sym_9833
