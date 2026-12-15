import Mathlib
import Proofs.WittSubspace.AbelianHeightsNs16PolynomialRingsNs244
import Proofs.CombinatoricsGraph.MatrixLinearNs184CombinatoricsGraph336

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs184

open Polynomial

namespace C

section Helpers

variable {L : Type} [Field L]

noncomputable def matrixLinearDef_258 : L[X][X] →ₗ[L] (L × L → L) where
  toFun G := MatrixLinearNs184.ev G
  map_add' G H := by
    funext z
    exact evalEval_add _ _ G H
  map_smul' c G := by
    funext z
    simp [MatrixLinearNs184.ev, evalEval_smul]

theorem matrix_linear_eq_lem_9112 (G : L[X][X]) : matrixLinearDef_258 G = MatrixLinearNs184.ev G := rfl

theorem matrix_linear_eq_lem_1408 (p q : ℕ) : MatrixLinearNs184.submoduleDef_96 L p q = (submoduleDef_298 (L := L) p q).map matrixLinearDef_258 := by
  unfold MatrixLinearNs184.submoduleDef_96
  have : (MatrixLinearNs184.ev '' (box p q : Set L[X][X])) =
      (matrixLinearDef_258 : L[X][X] →ₗ[L] (L × L → L)) '' ((submoduleDef_298 (L := L) p q : Set L[X][X])) := rfl
  rw [this, Submodule.span_image, Submodule.span_eq]

theorem matrix_linear_iff_lem_816 {p q : ℕ} {φ : L × L → L} :
    φ ∈ MatrixLinearNs184.submoduleDef_96 L p q ↔ ∃ G ∈ box p q, MatrixLinearNs184.ev G = φ := by
  rw [matrix_linear_eq_lem_1408, Submodule.mem_map]
  exact Iff.rfl

theorem finrank_eq_lem_214 (Z : Finset (L × L)) (p q : ℕ) :
    MatrixLinearNs184.artinGaloisDef_56 (MatrixLinearNs184.submoduleDef_96 L p q) Z = Module.finrank L (IsFinrankSubmoduleCardEqZeroPred (Z : Set (L × L)) p q) := by
  unfold MatrixLinearNs184.artinGaloisDef_56
  rw [matrix_linear_eq_lem_1408, ← Submodule.map_comp]
  rfl

theorem finrank_eq_lem_106 (S : Set (L × L)) (p q : ℕ)
    (h : ∀ G ∈ box p q, (∀ z ∈ S, G.evalEval z.1 z.2 = 0) → G = 0) :
    Module.finrank L (IsFinrankSubmoduleCardEqZeroPred S p q) = (p + 1) * (q + 1) := by
  obtain ⟨T, hT, hrange⟩ : ∃ T : submoduleDef_298 (L := L) p q →ₗ[L] (S → L),
      (∀ G, T G = combinatoricsGraphDef_354 S (G : L[X][X])) ∧ LinearMap.range T = IsFinrankSubmoduleCardEqZeroPred S p q :=
    ⟨(combinatoricsGraphDef_354 S).comp (submoduleDef_298 p q).subtype, fun G => rfl, by
      rw [LinearMap.range_comp, Submodule.range_subtype]
      rfl⟩
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro G hG
    apply Subtype.ext
    exact h G (submodule_iff_lem_196.mp G.2) (fun z hz => by
      have := congrFun hG ⟨z, hz⟩
      rw [hT] at this
      exact this)
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, MatrixLinearNs184.CoreArithmeticNs100]

theorem matrix_linear_eq_lem_12578 (G : L[X][X]) (x y : L) :
    G.evalEval x y = ((Bivariate.swap G).map (evalRingHom y)).eval x := by
  rw [matrix_linear_eq_lem_8080, matrix_linear_eq_lem_1348]

theorem nat_deg_le_lem_24 (G : L[X][X]) (y : L) :
    ((Bivariate.swap G).map (evalRingHom y)).natDegree ≤ polyNatDegDef G :=
  natDegree_map_le

theorem finrank_eq_of_card_lem {p q : ℕ} (A : Finset L) (hA : p < A.card) (y : L) :
    Module.finrank L (IsFinrankSubmoduleCardEqZeroPred ((A ×ˢ {y} : Finset (L × L)) : Set (L × L)) p q) = p + 1 := by
  set S : Set (L × L) := ((A ×ˢ {y} : Finset (L × L)) : Set (L × L))
  obtain ⟨T, hT, hrange⟩ : ∃ T : degreeLT L (p + 1) →ₗ[L] (S → L),
      (∀ g, T g = combinatoricsGraphDef_354 S (C (g : L[X]))) ∧
        LinearMap.range T = (degreeLT L (p + 1)).map ((combinatoricsGraphDef_354 S).comp combinatoricsGraphDef_68) :=
    ⟨((combinatoricsGraphDef_354 S).comp combinatoricsGraphDef_68).comp (degreeLT L (p + 1)).subtype, fun g => rfl, by
      rw [LinearMap.range_comp, Submodule.range_subtype]⟩
  have hS : ∀ z ∈ S, z.2 = y ∧ z.1 ∈ A := by
    intro z hz
    simp only [S, Finset.coe_product, Finset.coe_singleton, Set.mem_prod, Finset.mem_coe,
      Set.mem_singleton_iff] at hz
    exact ⟨hz.2, hz.1⟩
  have heq : IsFinrankSubmoduleCardEqZeroPred S p q = (degreeLT L (p + 1)).map ((combinatoricsGraphDef_354 S).comp combinatoricsGraphDef_68) := by
    apply le_antisymm
    · intro f hf
      obtain ⟨G, hG, rfl⟩ := Submodule.mem_map.mp hf
      refine Submodule.mem_map.mpr ⟨(Bivariate.swap G).map (evalRingHom y), ?_, ?_⟩
      · rw [mem_degreeLT]
        have hd : ((Bivariate.swap G).map (evalRingHom y)).natDegree ≤ p :=
          (nat_deg_le_lem_24 G y).trans (submodule_iff_lem_196.mp hG).1
        exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hd)
      · funext z
        obtain ⟨hz2, -⟩ := hS z z.2
        show (C ((Bivariate.swap G).map (evalRingHom y))).evalEval (z : L × L).1 (z : L × L).2 =
          G.evalEval (z : L × L).1 (z : L × L).2
        rw [evalEval_C, matrix_linear_eq_lem_12578 G _ _, hz2]
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hf
      refine Submodule.mem_map.mpr ⟨C g, ?_, rfl⟩
      exact matrix_linear_subset_lem_60 le_rfl (Nat.zero_le q) (nat_deg_le_lem_236 (nat_deg_le_of_deg_lem_2 hg))
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    apply Subtype.ext
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ A
    · intro x hx
      have hxS : (x, y) ∈ S := by
        simp [S, hx]
      have := congrFun hg ⟨(x, y), hxS⟩
      rw [hT] at this
      change (C (g : L[X])).evalEval x y = 0 at this
      rwa [evalEval_C] at this
    · exact (nat_deg_le_of_deg_lem_2 g.2).trans_lt hA
  rw [heq, ← hrange, LinearMap.finrank_range_of_inj hinj,
    (Polynomial.degreeLTEquiv L (p + 1)).finrank_eq, Module.finrank_fin_fun]

end Helpers

theorem submodule_eq_lem_102 : MatrixLinearNs184.AbelianHeightsNs16.CoeffNatDegStruct := by
  intro L _ p q p' q' G H
  refine ⟨fun hG hH => matrix_linear_mem_lem_1666 hG hH, fun hG hH => (submoduleDef_298 p q).add_mem hG hH,
    fun c hG => (submoduleDef_298 p q).smul_mem c hG, matrix_linear_iff_lem_898.symm,
    fun hG hH => ⟨matrix_linear_ne_zero_lem_618 hG hH, nat_deg_mem_lem_2 hG hH⟩,
    ⟨fun h => ⟨h.2, coeff_nat_deg_iff_lem_6.mp h.1⟩, fun h => ⟨coeff_nat_deg_iff_lem_6.mpr h.2, h.1⟩⟩,
    fun z => matrix_linear_eq_lem_1348 _ _ G, matrix_linear_eq_lem_12712 G, matrix_linear_iff_lem_50 G, fun m h => matrix_linear_iff_lem_774.mpr h, ?_,
    fun φ => matrix_linear_iff_lem_816⟩
  have : Submodule.span L (box p q : Set L[X][X]) = submoduleDef_298 p q :=
    Submodule.span_eq (submoduleDef_298 p q)
  rw [this, MatrixLinearNs184.CoreArithmeticNs100]

theorem matrix_linear_ne_zero_lem_656 : MatrixLinearNs184.AbelianHeightsNs16.CardStruct110 := by
  intro L _ m towerBound x h_submodule_mem_hyp_12
  classical
  have coeff_ne_zero_of_val_lem : MatrixLinearNs184.convex_measure_eq_lem_120 towerBound x ≠ 0 := matrix_linear_ne_zero_lem_60 h_submodule_mem_hyp_12 x
  refine ⟨coeff_ne_zero_of_val_lem, ?_, ?_⟩
  · unfold MatrixLinearNs184.matrix_linear_nonempty_lem_12
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)
  · intro y
    unfold MatrixLinearNs184.matrix_linear_nonempty_lem_12
    simp only [Multiset.mem_toFinset]
    rw [mem_roots coeff_ne_zero_of_val_lem, IsRoot.def]
    exact matrix_linear_eq_lem_8080 x y towerBound ▸ Iff.rfl

theorem matrix_linear_eq_lem_2726 : MatrixLinearNs184.AbelianHeightsNs16.CardStruct48 := by
  intro L _ p q A B hA
  refine ⟨fun hB => ⟨?_, ?_⟩, fun y => ⟨?_, ?_⟩⟩
  · intro G hG h
    exact matrix_linear_eq_zero_of_card_lem_4 hG A B (by omega) (by omega)
      (fun x hx y hy => h (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩))
  · rw [finrank_eq_lem_214]
    apply finrank_eq_lem_106
    intro G hG h
    exact matrix_linear_eq_zero_of_card_lem_4 hG A B (by omega) (by omega)
      (fun x hx y hy => h (x, y) (by
        rw [Finset.mem_coe, Finset.mem_product]
        exact ⟨hx, hy⟩))
  · rw [finrank_eq_lem_214]
    exact finrank_eq_of_card_lem A hA y
  · intro G hG h x
    have hg : (Bivariate.swap G).map (evalRingHom y) = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ A
      · intro x' hx'
        rw [← matrix_linear_eq_lem_12578]
        exact h x' hx'
      · exact ((nat_deg_le_lem_24 G y).trans hG.1).trans_lt hA
    show G.evalEval x y = 0
    rw [matrix_linear_eq_lem_12578, hg, eval_zero]

theorem submodule_eq_lem_28 : MatrixLinearNs184.AbelianHeightsNs16.SubmoduleDegStruct := by
  intro L ι _ k g g' hg hg'
  rw [matrix_linear_eq_lem_1408, ← submodule_eq_of_poly_lem g g' hg hg', Submodule.map_span, ← Set.range_comp]
  congr 2
  funext a z
  simp [matrix_linear_eq_lem_9112, MatrixLinearNs184.ev, evalEval_mul, evalEval_C, evalEval_map_C]

end C

theorem C.polynomial_rings_eq_lem_3572 : MatrixLinearNs184.AbelianHeightsNs16.SchemesCurvesNs34 := by
  intro L W _ _ _ _ towerBound p q ψ h_submodule_mem_hyp_12 hp hq hps hW
  refine MatrixLinearNs184.SchemesCurvesNs34 h_submodule_mem_hyp_12 hp hq ψ hps ?_
  have hYX : (p + 1 - polyNatDegDef towerBound) * (q + 1 - natDegDef_22 towerBound) ≤ (p + 1) * (q + 1) :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  generalize (p + 1) * (q + 1) = X at hW hYX ⊢
  generalize (p + 1 - polyNatDegDef towerBound) * (q + 1 - natDegDef_22 towerBound) = Y at hW hYX ⊢
  generalize Module.finrank L W = F at hW ⊢
  omega

theorem C.matrix_linear_eq_lem_11106 : MatrixLinearNs184.AbelianHeightsNs16.ArtinGaloisNs674 := by
  intro L _ m p q towerBound G Z h_submodule_mem_hyp_12 hG hdvd IsConvexMeasureExistsPred82
  exact MatrixLinearNs184.ArtinGaloisNs674 h_submodule_mem_hyp_12 hG hdvd Z IsConvexMeasureExistsPred82

theorem C.core_arithmetic_eq_lem_9286 : MatrixLinearNs184.AbelianHeightsNs16.MatrixLinearNs1582 := by
  intro L _ m k towerBound Z h_submodule_mem_hyp_12 hk IsConvexMeasureExistsPred82 hcard
  have h := (MatrixLinearNs184.MatrixLinearNs1582 h_submodule_mem_hyp_12 (Z := (Z : Set (L × L))) (fun z hz => IsConvexMeasureExistsPred82 z hz) Z subset_rfl hcard hk).2
  have hab : polyNatDegDef towerBound * natDegDef_22 towerBound ≤ (polyNatDegDef towerBound + natDegDef_22 towerBound) * (k + 1) :=
    Nat.mul_le_mul (Nat.le_add_right _ _) (by have := h_submodule_mem_hyp_12.2.2.2.2; omega)
  rw [C.finrank_eq_lem_214, h]
  exact Nat.sub_add_cancel hab

end MatrixLinearNs184
