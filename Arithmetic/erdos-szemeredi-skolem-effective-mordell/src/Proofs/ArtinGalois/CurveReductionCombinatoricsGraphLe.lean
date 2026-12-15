module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs1328
import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart23

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {κ : Type} [Fintype κ] {N n m : ℕ} {k K : Type} [Field k] [Field K] [Algebra k K] {L : ArtinGaloisNs1328 κ k}
  {t : CoreArithmeticNs704 κ N k} {x y : K}

omit [Fintype κ] in
private theorem ArtinGaloisNs1328.combinatorics_graph_le_lem_650 (L : ArtinGaloisNs1328 κ k) (x : K) :
    L.artinGaloisDef_50 x = algebraMap k K L.val_fld_4166 * (aeval x L.π - algebraMap k K L.b) := by
  rw [ArtinGaloisNs1328.artinGaloisDef_50, ArtinGaloisNs1328.mvpolyPolyDef_630, map_mul, map_sub, aeval_C, aeval_C]

omit [Fintype κ] in
private theorem ArtinGaloisNs1328.ArtinGaloisNs664.artin_galois_eq_lem_9688 (hL : L.ArtinGaloisNs664 n m) (x : K) :
    aeval x L.π = aeval (L.artinGaloisDef_50 x) (C L.ρ * X + C L.b) := by
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, ArtinGaloisNs1328.combinatorics_graph_le_lem_650, ← mul_assoc, ← map_mul, hL.unit,
    map_one, one_mul, sub_add_cancel]

omit [Fintype κ] in
theorem ArtinGaloisNs1328.ArtinGaloisNs664.artin_galois_eq_lem_10368 (hL : L.ArtinGaloisNs664 n m) (x : K) : k⟮L.artinGaloisDef_50 x⟯ = k⟮aeval x L.π⟯ := by
  refine le_antisymm ((adjoin_simple_le_iff).2 ?_) ((adjoin_simple_le_iff).2 ?_)
  · rw [ArtinGaloisNs1328.combinatorics_graph_le_lem_650]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (sub_mem (mem_adjoin_simple_self k _) (IntermediateField.algebraMap_mem _ _))
  · rw [hL.artin_galois_eq_lem_9688, map_add, map_mul, aeval_C, aeval_C, aeval_X]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self k _)) (IntermediateField.algebraMap_mem _ _)

omit [Fintype κ] in
theorem ArtinGaloisNs1328.ArtinGaloisNs664.artin_galois_prop_lem_116 (hL : L.ArtinGaloisNs664 n m) (hm : 0 < m) (h : ArtinGaloisNs1122 x y L.G) :
    Transcendental k (L.artinGaloisDef_50 x) := by
  have H := h.artin_galois_prop_lem_2520 hm hL.val_fld_1472
  rw [hL.artin_galois_eq_lem_9688 x] at H
  exact (transcendental_aeval_iff.1 H).1

omit [Fintype κ] in
theorem ArtinGaloisNs1328.ArtinGaloisNs664.finrank_eq_lem_232 (hL : L.ArtinGaloisNs664 n m) (hn : 0 < n) (hm : 0 < m)
    (h : ArtinGaloisNs1122 x y L.G) : finrank k⟮L.artinGaloisDef_50 x⟯ K = n * m := by
  rw [hL.artin_galois_eq_lem_10368 x]
  exact h.finrank_eq_lem_136 hL.val_fld_782 hn hm hL.val_fld_1472

private theorem artin_galois_eq_lem_1166 {M M' : IntermediateField k K} (e : M = M') (v : K) :
    algebraMap M K (Algebra.trace M K v) = algebraMap M' K (Algebra.trace M' K v) := by
  subst e
  rfl

omit [Fintype κ] in
private theorem ArtinGaloisNs1328.witt_iff_lem_2 (h : ArtinGaloisNs1122 x y L.G) (hD : aeval (L.artinGaloisDef_50 x) L.D ≠ 0) {e : ℕ}
    {χ : k[X][Y]} (hχ : CoreArithmeticNs3424 e χ) (c : κ) :
    L.G ∣ ∑ j ∈ Finset.range (e + 1), C ((χ.coeff j).comp L.mvpolyPolyDef_630) * L.num c ^ j *
      C (L.D.comp L.mvpolyPolyDef_630) ^ (L.wt c * (e - j)) ↔ aevalAeval (L.artinGaloisDef_50 x) (L.value_2 x y c) χ = 0 := by
  have h_step_hyp_46074 : aeval x L.mvpolyPolyDef_630 = L.artinGaloisDef_50 x := rfl
  rw [← h.polynomial_rings_iff_lem_186]
  conv_rhs => rw [as_sum_range_C_mul_X_pow' χ (Nat.lt_succ_of_le hχ.2)]
  simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_comp, h_step_hyp_46074]
  suffices hs : (∑ j ∈ Finset.range (e + 1), aeval (L.artinGaloisDef_50 x) (χ.coeff j) * aevalAeval x y (L.num c) ^ j *
      aeval (L.artinGaloisDef_50 x) L.D ^ (L.wt c * (e - j))) = aeval (L.artinGaloisDef_50 x) L.D ^ (L.wt c * e) *
      ∑ j ∈ Finset.range (e + 1), aeval (L.artinGaloisDef_50 x) (χ.coeff j) * L.value_2 x y c ^ j by
    rw [hs, mul_eq_zero, or_iff_right (pow_ne_zero _ hD)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h_le_hyp_13486 : j ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hw : L.wt c * e = L.wt c * (e - j) + L.wt c * j := by rw [← mul_add, Nat.sub_add_cancel h_le_hyp_13486]
  have h_norm_hyp_46 : aeval (L.artinGaloisDef_50 x) L.D ^ (L.wt c * j) ≠ 0 := pow_ne_zero _ hD
  rw [ArtinGaloisNs1328.value_2, div_pow, ← pow_mul, hw, pow_add]
  field_simp

private theorem ArtinGaloisNs1328.sum_prod_eq_lem_134 (x y : K) (γ : κ → Fin N) :
    ∏ c, L.value_2 x y c ^ (γ c : ℕ) = aevalAeval x y (∏ c, L.num c ^ (γ c : ℕ)) /
      aeval (L.artinGaloisDef_50 x) L.D ^ (∑ c, L.wt c * (γ c : ℕ)) := by
  simp only [ArtinGaloisNs1328.value_2, div_pow, ← pow_mul, Finset.prod_div_distrib, map_prod, map_pow,
    Finset.prod_pow_eq_pow_sum]

private theorem ArtinGaloisNs1328.sum_prod_eq_lem_50 (hL : L.ArtinGaloisNs664 n m) (hn : 0 < n) (hm : 0 < m)
    (h : ArtinGaloisNs1122 x y L.G) (γ : κ → Fin N) :
    algebraMap k⟮L.artinGaloisDef_50 x⟯ K (Algebra.trace k⟮L.artinGaloisDef_50 x⟯ K (∏ c, L.value_2 x y c ^ (γ c : ℕ))) =
      (aeval (L.artinGaloisDef_50 x) L.D ^ (∑ c, L.wt c * (γ c : ℕ)))⁻¹ *
        aeval (L.artinGaloisDef_50 x) ((IsArtinGaloisLtPred10 n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)) := by
  have hd : algebraMap k⟮L.artinGaloisDef_50 x⟯ K (aeval (AdjoinSimple.gen k (L.artinGaloisDef_50 x)) L.D ^ (∑ c, L.wt c * (γ c : ℕ))) =
      aeval (L.artinGaloisDef_50 x) L.D ^ (∑ c, L.wt c * (γ c : ℕ)) := by
    rw [map_pow, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  conv_lhs => rw [L.sum_prod_eq_lem_134, div_eq_inv_mul, ← hd, ← map_inv₀, ← Algebra.smul_def, map_smul, smul_eq_mul,
    map_mul, map_inv₀, hd]
  rw [artin_galois_eq_lem_1166 (hL.artin_galois_eq_lem_10368 x), h.artin_galois_eq_lem_1220 hL.val_fld_782 hn hm hL.val_fld_1472, aeval_comp,
    ← hL.artin_galois_eq_lem_9688]

private theorem ArtinGaloisNs1328.sum_prod_iff_lem_6 (hL : L.ArtinGaloisNs664 n m) (hn : 0 < n) (hm : 0 < m) (h : ArtinGaloisNs1122 x y L.G)
    (hD : aeval (L.artinGaloisDef_50 x) L.D ≠ 0) (hT : Transcendental k (L.artinGaloisDef_50 x)) (τ : k[X]) (γ : κ → Fin N) :
    τ * L.D ^ (∑ c, L.wt c * (γ c : ℕ)) =
        (IsArtinGaloisLtPred10 n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b) ↔
      Algebra.trace k⟮L.artinGaloisDef_50 x⟯ K (∏ c, L.value_2 x y c ^ (γ c : ℕ)) =
        aeval (AdjoinSimple.gen k (L.artinGaloisDef_50 x)) τ := by
  rw [← (algebraMap k⟮L.artinGaloisDef_50 x⟯ K).injective.eq_iff, L.sum_prod_eq_lem_50 hL hn hm h γ,
    ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hD),
    ← map_pow, ← map_mul, (transcendental_iff_injective.1 hT).eq_iff]
  exact ⟨fun e => by rw [← e, mul_comm], fun e => by rw [e, mul_comm]⟩

theorem CoreArithmeticNs704.artin_galois_iff_lem_852 (hL : L.ArtinGaloisNs664 n m) (hn : 0 < n) (hm : 0 < m) (h : ArtinGaloisNs1122 x y L.G)
    (hD : L.D ≠ 0) :
    t.CoreArithmeticNs294 L n m ↔ (∀ c, CoreArithmeticNs3424 (n * m) (t.χ c)) ∧ t.MatrixLinearNs622 (L.artinGaloisDef_50 x) (L.value_2 x y) := by
  have hT := hL.artin_galois_prop_lem_116 hm h
  have h_coeff_ne_zero_hyp_14 : aeval (L.artinGaloisDef_50 x) L.D ≠ 0 := fun h0 => hD (transcendental_iff.1 hT _ h0)
  constructor
  · intro hc
    exact ⟨hc.monic, fun c => (L.witt_iff_lem_2 h h_coeff_ne_zero_hyp_14 (hc.monic c) c).1 (hc.eqn c),
      fun γ => (L.sum_prod_iff_lem_6 hL hn hm h h_coeff_ne_zero_hyp_14 hT (t.τ γ) γ).1 (hc.trace γ)⟩
  · rintro ⟨h_step_hyp_18768, hh⟩
    exact ⟨h_step_hyp_18768, fun c => (L.witt_iff_lem_2 h h_coeff_ne_zero_hyp_14 (h_step_hyp_18768 c) c).2 (hh.eqn c),
      fun γ => (L.sum_prod_iff_lem_6 hL hn hm h h_coeff_ne_zero_hyp_14 hT (t.τ γ) γ).2 (hh.trace γ)⟩

end Arithmetic2.CurveReduction
