import Mathlib
import Proofs.NumberField.NumberFieldPlacePoly5
import Proofs.Polynomial.PolyFinrankSubmodule4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs604

open Polynomial

namespace C

section Helpers

variable {L : Type} [Field L]

noncomputable def polyLinearMapDef_2 : L[X][X] →ₗ[L] (L × L → L) where
  toFun G := AuxNs604.ev G
  map_add' G H := by
    funext z
    exact evalEval_add _ _ G H
  map_smul' c G := by
    funext z
    simp [AuxNs604.ev, evalEval_smul]

theorem eq_of_poly_lem_189 (G : L[X][X]) : polyLinearMapDef_2 G = AuxNs604.ev G := rfl

theorem aux_eq_lem_1718 (p q : ℕ) : AuxNs604.polySubmoduleDef L p q = (polySubmoduleDef_3 (L := L) p q).map polyLinearMapDef_2 := by
  unfold AuxNs604.polySubmoduleDef
  have : (AuxNs604.ev '' (box p q : Set L[X][X])) =
      (polyLinearMapDef_2 : L[X][X] →ₗ[L] (L × L → L)) '' ((polySubmoduleDef_3 (L := L) p q : Set L[X][X])) := rfl
  rw [this, Submodule.span_image, Submodule.span_eq]

theorem aux_iff_lem_1321 {p q : ℕ} {φ : L × L → L} :
    φ ∈ AuxNs604.polySubmoduleDef L p q ↔ ∃ G ∈ box p q, AuxNs604.ev G = φ := by
  rw [aux_eq_lem_1718, Submodule.mem_map]
  exact Iff.rfl

theorem finrank_eq_of_finset_lem_2 (Z : Finset (L × L)) (p q : ℕ) :
    AuxNs604.aux_sym_332 (AuxNs604.polySubmoduleDef L p q) Z = Module.finrank L (submoduleDef_64 (Z : Set (L × L)) p q) := by
  unfold AuxNs604.aux_sym_332
  rw [aux_eq_lem_1718, ← Submodule.map_comp]
  rfl

theorem finrank_eq_lem_34 (S : Set (L × L)) (p q : ℕ)
    (h : ∀ G ∈ box p q, (∀ z ∈ S, G.evalEval z.1 z.2 = 0) → G = 0) :
    Module.finrank L (submoduleDef_64 S p q) = (p + 1) * (q + 1) := by
  obtain ⟨T, hT, hrange⟩ : ∃ T : polySubmoduleDef_3 (L := L) p q →ₗ[L] (S → L),
      (∀ G, T G = linearMapDef_64 S (G : L[X][X])) ∧ LinearMap.range T = submoduleDef_64 S p q :=
    ⟨(linearMapDef_64 S).comp (polySubmoduleDef_3 p q).subtype, fun G => rfl, by
      rw [LinearMap.range_comp, Submodule.range_subtype]
      rfl⟩
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro G hG
    apply Subtype.ext
    exact h G (iff_of_poly_lem_24.mp G.2) (fun z hz => by
      have := congrFun hG ⟨z, hz⟩
      rw [hT] at this
      exact this)
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, AuxNs604.AuxNs195]

theorem eval_eq_of_poly_lem_28 (G : L[X][X]) (x y : L) :
    G.evalEval x y = ((Bivariate.swap G).map (evalRingHom y)).eval x := by
  rw [eval_eq_of_poly_lem_20, eq_of_poly_lem_21]

theorem poly_le_lem_17 (G : L[X][X]) (y : L) :
    ((Bivariate.swap G).map (evalRingHom y)).natDegree ≤ aux_decl_550 G :=
  natDegree_map_le

theorem finrank_finset_eq_of_card_lem {p q : ℕ} (A : Finset L) (hA : p < A.card) (y : L) :
    Module.finrank L (submoduleDef_64 ((A ×ˢ {y} : Finset (L × L)) : Set (L × L)) p q) = p + 1 := by
  set S : Set (L × L) := ((A ×ˢ {y} : Finset (L × L)) : Set (L × L))
  obtain ⟨T, hT, hrange⟩ : ∃ T : degreeLT L (p + 1) →ₗ[L] (S → L),
      (∀ g, T g = linearMapDef_64 S (C (g : L[X]))) ∧
        LinearMap.range T = (degreeLT L (p + 1)).map ((linearMapDef_64 S).comp polyLinearMapDef) :=
    ⟨((linearMapDef_64 S).comp polyLinearMapDef).comp (degreeLT L (p + 1)).subtype, fun g => rfl, by
      rw [LinearMap.range_comp, Submodule.range_subtype]⟩
  have hS : ∀ z ∈ S, z.2 = y ∧ z.1 ∈ A := by
    intro z hz
    simp only [S, Finset.coe_product, Finset.coe_singleton, Set.mem_prod, Finset.mem_coe,
      Set.mem_singleton_iff] at hz
    exact ⟨hz.2, hz.1⟩
  have heq : submoduleDef_64 S p q = (degreeLT L (p + 1)).map ((linearMapDef_64 S).comp polyLinearMapDef) := by
    apply le_antisymm
    · intro f hf
      obtain ⟨G, hG, rfl⟩ := Submodule.mem_map.mp hf
      refine Submodule.mem_map.mpr ⟨(Bivariate.swap G).map (evalRingHom y), ?_, ?_⟩
      · rw [mem_degreeLT]
        have hd : ((Bivariate.swap G).map (evalRingHom y)).natDegree ≤ p :=
          (poly_le_lem_17 G y).trans (iff_of_poly_lem_24.mp hG).1
        exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hd)
      · funext z
        obtain ⟨hz2, -⟩ := hS z z.2
        show (C ((Bivariate.swap G).map (evalRingHom y))).evalEval (z : L × L).1 (z : L × L).2 =
          G.evalEval (z : L × L).1 (z : L × L).2
        rw [evalEval_C, eval_eq_of_poly_lem_28 G _ _, hz2]
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hf
      refine Submodule.mem_map.mpr ⟨C g, ?_, rfl⟩
      exact aux_lem_19508 le_rfl (Nat.zero_le q) (poly_mem_lem_20 (poly_le_lem_82 hg))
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
    · exact (poly_le_lem_82 g.2).trans_lt hA
  rw [heq, ← hrange, LinearMap.finrank_range_of_inj hinj,
    (Polynomial.degreeLTEquiv L (p + 1)).finrank_eq, Module.finrank_fin_fun]

end Helpers

theorem aux_lem_6650 : AuxNs604.AuxStruct23.polyFinrankSubmoduleDef := by
  intro L _ p q p' q' G H
  refine ⟨fun hG hH => aux_mem_lem_1640 hG hH, fun hG hH => (polySubmoduleDef_3 p q).add_mem hG hH,
    fun c hG => (polySubmoduleDef_3 p q).smul_mem c hG, iff_of_poly_lem_20.symm,
    fun hG hH => ⟨eq_of_poly_lem_222 hG hH, eq_of_poly_lem_174 hG hH⟩,
    ⟨fun h => ⟨h.2, poly_coeff_iff_lem_6.mp h.1⟩, fun h => ⟨poly_coeff_iff_lem_6.mpr h.2, h.1⟩⟩,
    fun z => eq_of_poly_lem_21 _ _ G, eq_of_poly_lem_276 G, eq_of_poly_lem_10 G, fun m h => iff_of_poly_lem_18.mpr h, ?_,
    fun φ => aux_iff_lem_1321⟩
  have : Submodule.span L (box p q : Set L[X][X]) = polySubmoduleDef_3 p q :=
    Submodule.span_eq (polySubmoduleDef_3 p q)
  rw [this, AuxNs604.AuxNs195]

theorem aux_lem_25465 : AuxNs604.AuxStruct23.polyCardDef_3 := by
  intro L _ m aux_sym_1797 x h_step_10452
  classical
  have aux_sym_8036 : AuxNs604.aux_sym_347 aux_sym_1797 x ≠ 0 := ne_zero_of_poly_lem_3 h_step_10452 x
  refine ⟨aux_sym_8036, ?_, ?_⟩
  · unfold AuxNs604.aux_sym_8060
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)
  · intro y
    unfold AuxNs604.aux_sym_8060
    simp only [Multiset.mem_toFinset]
    rw [mem_roots aux_sym_8036, IsRoot.def]
    exact eval_eq_of_poly_lem_20 x y aux_sym_1797 ▸ Iff.rfl

theorem aux_lem_6559 : AuxNs604.AuxStruct23.finsetCardDef_34 := by
  intro L _ p q A B hA
  refine ⟨fun hB => ⟨?_, ?_⟩, fun y => ⟨?_, ?_⟩⟩
  · intro G hG h
    exact aux_eq_zero_lem_1360 hG A B (by omega) (by omega)
      (fun x hx y hy => h (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩))
  · rw [finrank_eq_of_finset_lem_2]
    apply finrank_eq_lem_34
    intro G hG h
    exact aux_eq_zero_lem_1360 hG A B (by omega) (by omega)
      (fun x hx y hy => h (x, y) (by
        rw [Finset.mem_coe, Finset.mem_product]
        exact ⟨hx, hy⟩))
  · rw [finrank_eq_of_finset_lem_2]
    exact finrank_finset_eq_of_card_lem A hA y
  · intro G hG h x
    have hg : (Bivariate.swap G).map (evalRingHom y) = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ A
      · intro x' hx'
        rw [← eval_eq_of_poly_lem_28]
        exact h x' hx'
      · exact ((poly_le_lem_17 G y).trans hG.1).trans_lt hA
    show G.evalEval x y = 0
    rw [eval_eq_of_poly_lem_28, hg, eval_zero]

theorem aux_lem_2372 : AuxNs604.AuxStruct23.polySubmoduleEvalDef := by
  intro L ι _ k g g' hg hg'
  rw [aux_eq_lem_1718, ← submodule_of_poly_lem g g' hg hg', Submodule.map_span, ← Set.range_comp]
  congr 2
  funext a z
  simp [eq_of_poly_lem_189, AuxNs604.ev, evalEval_mul, evalEval_C, evalEval_map_C]

end C

theorem C.aux_lem_16067 : AuxNs604.AuxStruct23.AuxNs335 := by
  intro L W _ _ _ _ aux_sym_1797 p q ψ h_step_10452 hp hq hps hW
  refine AuxNs604.AuxNs335 h_step_10452 hp hq ψ hps ?_
  have hYX : (p + 1 - aux_decl_550 aux_sym_1797) * (q + 1 - polyDef_208 aux_sym_1797) ≤ (p + 1) * (q + 1) :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  generalize (p + 1) * (q + 1) = X at hW hYX ⊢
  generalize (p + 1 - aux_decl_550 aux_sym_1797) * (q + 1 - polyDef_208 aux_sym_1797) = Y at hW hYX ⊢
  generalize Module.finrank L W = F at hW ⊢
  omega

theorem C.aux_lem_26281 : AuxNs604.AuxStruct23.aux_sym_2246 := by
  intro L _ m p q aux_sym_1797 G Z h_step_10452 hG hdvd aux_sym_5944
  exact AuxNs604.aux_sym_2246 h_step_10452 hG hdvd Z aux_sym_5944

theorem C.aux_lem_12005 : AuxNs604.AuxStruct23.aux_sym_6164 := by
  intro L _ m k aux_sym_1797 Z h_step_10452 hk aux_sym_5944 hcard
  have h := (AuxNs604.aux_sym_6164 h_step_10452 (Z := (Z : Set (L × L))) (fun z hz => aux_sym_5944 z hz) Z subset_rfl hcard hk).2
  have hab : aux_decl_550 aux_sym_1797 * polyDef_208 aux_sym_1797 ≤ (aux_decl_550 aux_sym_1797 + polyDef_208 aux_sym_1797) * (k + 1) :=
    Nat.mul_le_mul (Nat.le_add_right _ _) (by have := h_step_10452.2.2.2.2; omega)
  rw [C.finrank_eq_of_finset_lem_2, h]
  exact Nat.sub_add_cancel hab

end AuxNs604
