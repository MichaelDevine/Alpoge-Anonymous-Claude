import Mathlib
import Proofs.Polynomial.Poly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs604

open Polynomial

variable {L : Type} [Field L]

namespace C

theorem coeff_eq_of_poly_lem_34 (G : L[X][X]) (i j : ℕ) :
    ((Bivariate.swap G).coeff i).coeff j = (G.coeff j).coeff i := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : j = n
    · subst h; simp
    · simp [h, Ne.symm h]

theorem poly_coeff_iff_lem_6 {G : L[X][X]} {p : ℕ} : aux_decl_550 G ≤ p ↔ ∀ j, (G.coeff j).natDegree ≤ p := by
  unfold aux_decl_550
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h j N hN
    have := congrArg (fun f : L[X] => f.coeff j) (h N hN)
    simpa [coeff_eq_of_poly_lem_34] using this
  · intro h N hN
    ext j
    simpa [coeff_eq_of_poly_lem_34] using h j N hN

theorem eq_of_poly_lem_276 (G : L[X][X]) : aux_decl_550 (Bivariate.swap G) = polyDef_208 G := by
  simp [aux_decl_550, polyDef_208, Bivariate.swap_swap_apply]

theorem eq_of_poly_lem_10 (G : L[X][X]) : polyDef_208 (Bivariate.swap G) = aux_decl_550 G := by
  rfl

theorem iff_of_poly_lem_20 {p q : ℕ} {G : L[X][X]} : Bivariate.swap G ∈ box q p ↔ G ∈ box p q := by
  simp only [box, Set.mem_ofPred_eq, eq_of_poly_lem_276, eq_of_poly_lem_10]
  exact And.comm

theorem eq_of_poly_lem_21 (x y : L) (G : L[X][X]) :
    (Bivariate.swap G).evalEval x y = G.evalEval y x := by
  have h := Bivariate.aevalAeval_swap x y G
  rwa [coe_aevalAeval_eq_evalEval, coe_aevalAeval_eq_evalEval] at h

theorem iff_of_poly_lem_14 {G : L[X][X]} {z : L × L} :
    z ∈ auxDef_3113 (Bivariate.swap G) ↔ z.swap ∈ auxDef_3113 G := by
  simp only [auxDef_3113, Set.mem_ofPred_eq, eq_of_poly_lem_21, Prod.fst_swap, Prod.snd_swap]

theorem iff_of_poly_lem_4 {G H : L[X][X]} : Bivariate.swap G ∣ Bivariate.swap H ↔ G ∣ H := by
  exact map_dvd_iff Bivariate.swap

theorem iff_of_poly_lem_18 {m : ℕ} {aux_sym_1797 : L[X][X]} : AuxNs699 m (Bivariate.swap aux_sym_1797) ↔ AuxNs699 m aux_sym_1797 := by
  unfold AuxNs699
  rw [eq_of_poly_lem_276, eq_of_poly_lem_10, MulEquiv.irreducible_iff (Bivariate.swap (R := L))]
  tauto

theorem AuxNs699.aux_sym_356 {m : ℕ} {aux_sym_1797 : L[X][X]} (h : AuxNs699 m aux_sym_1797) : aux_sym_1797 ≠ 0 := h.1.ne_zero

theorem le_of_poly_lem_120 (G H : L[X][X]) : aux_decl_550 (G * H) ≤ aux_decl_550 G + aux_decl_550 H := by
  unfold aux_decl_550
  rw [map_mul]
  exact natDegree_mul_le

theorem le_of_poly_lem_14 (G H : L[X][X]) : polyDef_208 (G * H) ≤ polyDef_208 G + polyDef_208 H := by
  exact natDegree_mul_le

theorem eq_of_poly_lem_222 {G H : L[X][X]} (hG : G ≠ 0) (hH : H ≠ 0) : aux_decl_550 (G * H) = aux_decl_550 G + aux_decl_550 H := by
  have hs : ∀ F : L[X][X], F ≠ 0 → Bivariate.swap F ≠ 0 := by
    intro F hF h
    apply hF
    rw [← Bivariate.swap_swap_apply F, h, map_zero]
  unfold aux_decl_550
  rw [map_mul]
  exact natDegree_mul (hs G hG) (hs H hH)

theorem eq_of_poly_lem_174 {G H : L[X][X]} (hG : G ≠ 0) (hH : H ≠ 0) : polyDef_208 (G * H) = polyDef_208 G + polyDef_208 H := by
  exact natDegree_mul hG hH

theorem aux_mem_lem_1640 {p q p' q' : ℕ} {G H : L[X][X]} (hG : G ∈ box p q) (hH : H ∈ box p' q') :
    G * H ∈ box (p + p') (q + q') := by
  exact ⟨(le_of_poly_lem_120 G H).trans (add_le_add hG.1 hH.1), (le_of_poly_lem_14 G H).trans (add_le_add hG.2 hH.2)⟩

theorem aux_lem_19508 {p q p' q' : ℕ} (hp : p ≤ p') (hq : q ≤ q') :
    (box p q : Set L[X][X]) ⊆ box p' q' := by
  intro G hG
  exact ⟨hG.1.trans hp, hG.2.trans hq⟩

def polySubmoduleDef_3 (p q : ℕ) : Submodule L L[X][X] where
  carrier := box p q
  add_mem' := by
    intro G H hG hH
    refine ⟨?_, ?_⟩
    · show (Bivariate.swap (G + H)).natDegree ≤ p
      rw [map_add]
      exact (natDegree_add_le _ _).trans (max_le hG.1 hH.1)
    · exact (natDegree_add_le _ _).trans (max_le hG.2 hH.2)
  zero_mem' := ⟨by simp [aux_decl_550], by simp [polyDef_208]⟩
  smul_mem' := by
    intro c G hG
    refine ⟨?_, ?_⟩
    · show (Bivariate.swap (c • G)).natDegree ≤ p
      rw [map_smul]
      exact (natDegree_smul_le _ _).trans hG.1
    · exact (natDegree_smul_le _ _).trans hG.2

theorem iff_of_poly_lem_24 {p q : ℕ} {G : L[X][X]} : G ∈ polySubmoduleDef_3 p q ↔ G ∈ box p q := Iff.rfl

theorem poly_submodule_eq_lem (p q : ℕ) :
    ((polySubmoduleDef_3 p q : Submodule L L[X][X]) : Set L[X][X]) = box p q := rfl

noncomputable def polyCoeffDef_34 (G : L[X][X]) (i j : ℕ) : L := (G.coeff j).coeff i

theorem eq_zero_of_poly_lem_16 {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) {i j : ℕ}
    (h : p < i ∨ q < j) : polyCoeffDef_34 G i j = 0 := by
  rcases h with h | h
  · exact coeff_eq_zero_of_natDegree_lt ((poly_coeff_iff_lem_6.mp hG.1 j).trans_lt h)
  · unfold polyCoeffDef_34
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hG.2 h), coeff_zero]

theorem poly_mem_lem_20 {p : ℕ} {f : L[X]} (hf : f.natDegree ≤ p) : (C f : L[X][X]) ∈ box p 0 := by
  refine ⟨?_, by simp [polyDef_208]⟩
  show (Bivariate.swap (C f)).natDegree ≤ p
  rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective]
  exact hf

theorem poly_mem_lem_17 {q : ℕ} {f : L[X]} (hf : f.natDegree ≤ q) : (f.map C : L[X][X]) ∈ box 0 q := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (f.map C)).natDegree ≤ 0
    simp [Bivariate.swap_map_C]
  · show (f.map C).natDegree ≤ q
    rw [natDegree_map_eq_of_injective C_injective]
    exact hf

theorem poly_le_lem_82 {f : L[X]} {p : ℕ} (hf : f ∈ degreeLT L (p + 1)) :
    f.natDegree ≤ p :=
  natDegree_le_iff_coeff_eq_zero.mpr fun N hN =>
    (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp hf) N (by exact_mod_cast Nat.succ_le_of_lt hN)

theorem eq_of_poly_lem_97 {G H : L[X][X]} (h : ∀ i j, polyCoeffDef_34 G i j = polyCoeffDef_34 H i j) : G = H := by
  ext j i
  exact h i j

noncomputable def polyFinsetSumDef_14 (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → L) : L[X][X] :=
  ∑ aux_sym_9412 ∈ s, monomial aux_sym_9412.2 (monomial aux_sym_9412.1 (f aux_sym_9412))

theorem aux_eq_lem_4670 (b : ℕ × ℕ) (a : L) (i j : ℕ) :
    polyCoeffDef_34 (monomial b.2 (monomial b.1 a)) i j = if b = (i, j) then a else 0 := by
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := b
  unfold polyCoeffDef_34
  by_cases h2 : aux_sym_6691 = j <;> by_cases h1 : aux_sym_8407 = i <;> simp [coeff_monomial, h1, h2]

theorem eq_of_finset_lem_89 (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → L) (i j : ℕ) :
    polyCoeffDef_34 (polyFinsetSumDef_14 s f) i j = if (i, j) ∈ s then f (i, j) else 0 := by
  have : polyCoeffDef_34 (polyFinsetSumDef_14 s f) i j = ∑ b ∈ s, polyCoeffDef_34 (monomial b.2 (monomial b.1 (f b))) i j := by
    unfold polyCoeffDef_34 polyFinsetSumDef_14
    rw [finsetSum_coeff, finsetSum_coeff]
  rw [this]
  simp only [aux_eq_lem_4670]
  simp

theorem poly_mem_lem_12 {p q i j : ℕ} (hi : i ≤ p) (hj : j ≤ q) (a : L) :
    (monomial j (monomial i a) : L[X][X]) ∈ box p q := by
  refine ⟨poly_coeff_iff_lem_6.mpr fun k => ?_, (natDegree_monomial_le _).trans hj⟩
  rw [coeff_monomial]
  split_ifs
  · exact (natDegree_monomial_le _).trans hi
  · simp

theorem finset_mem_lem_32 {p q : ℕ} (f : ℕ × ℕ → L) :
    polyFinsetSumDef_14 (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) f ∈ box p q := by
  have : polyFinsetSumDef_14 (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) f ∈ polySubmoduleDef_3 (L := L) p q := by
    apply Submodule.sum_mem
    intro b hb
    simp only [Finset.mem_product, Finset.mem_range] at hb
    exact poly_mem_lem_12 (Nat.lt_succ_iff.mp hb.1) (Nat.lt_succ_iff.mp hb.2) _
  exact this

theorem finset_eq_of_poly_lem_2 {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) :
    G = polyFinsetSumDef_14 (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) (fun aux_sym_9412 => polyCoeffDef_34 G aux_sym_9412.1 aux_sym_9412.2) := by
  apply eq_of_poly_lem_97
  intro i j
  rw [eq_of_finset_lem_89]
  split_ifs with h
  · rfl
  · simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at h
    apply eq_zero_of_poly_lem_16 hG
    omega

noncomputable def polyLinearMapDef_10 (p q : ℕ) : polySubmoduleDef_3 (L := L) p q →ₗ[L] (Fin (p + 1) × Fin (q + 1) → L) where
  toFun G := fun aux_sym_9412 => polyCoeffDef_34 (G : L[X][X]) aux_sym_9412.1 aux_sym_9412.2
  map_add' := by
    intro G H
    funext aux_sym_9412
    simp [polyCoeffDef_34]
  map_smul' := by
    intro c G
    funext aux_sym_9412
    simp [polyCoeffDef_34]

theorem aux_bijective_lem_36 (p q : ℕ) : Function.Bijective (polyLinearMapDef_10 (L := L) p q) := by
  constructor
  · intro G H h
    apply Subtype.ext
    apply eq_of_poly_lem_97
    intro i j
    by_cases hij : i ≤ p ∧ j ≤ q
    · have := congrFun h (⟨i, Nat.lt_succ_of_le hij.1⟩, ⟨j, Nat.lt_succ_of_le hij.2⟩)
      exact this
    · have h' : p < i ∨ q < j := by omega
      rw [eq_zero_of_poly_lem_16 G.2                h', eq_zero_of_poly_lem_16 H.2 h']
  · intro f
    let F : ℕ × ℕ → L := fun aux_sym_9412 =>
      if h : aux_sym_9412.1 < p + 1 ∧ aux_sym_9412.2 < q + 1 then f (⟨aux_sym_9412.1, h.1⟩, ⟨aux_sym_9412.2, h.2⟩) else 0
    refine ⟨⟨polyFinsetSumDef_14 (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) F, finset_mem_lem_32 F⟩, ?_⟩
    funext aux_sym_9412
    have := eq_of_finset_lem_89 (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) F aux_sym_9412.1 aux_sym_9412.2
    simp only [polyLinearMapDef_10, LinearMap.coe_mk, AddHom.coe_mk]
    rw [this]
    have h1 : (aux_sym_9412.1 : ℕ) ≤ p := Nat.lt_succ_iff.mp aux_sym_9412.1.2
    have h2 : (aux_sym_9412.2 : ℕ) ≤ q := Nat.lt_succ_iff.mp aux_sym_9412.2.2
    simp [F, h1, h2]

noncomputable def auxDef_9489 (p q : ℕ) : polySubmoduleDef_3 (L := L) p q ≃ₗ[L] (Fin (p + 1) × Fin (q + 1) → L) :=
  LinearEquiv.ofBijective (polyLinearMapDef_10 p q) (aux_bijective_lem_36 p q)

instance h_step_46692 (p q : ℕ) :
    FiniteDimensional L (polySubmoduleDef_3 (L := L) p q) :=
  LinearEquiv.finiteDimensional (auxDef_9489 p q).symm

end C

theorem AuxNs195 (p q : ℕ) : Module.finrank L (C.polySubmoduleDef_3 (L := L) p q) = (p + 1) * (q + 1) := by
  rw [LinearEquiv.finrank_eq (C.auxDef_9489 p q), Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

namespace C

theorem submodule_of_poly_lem {ι ι' : Type*} (g : ι → L[X]) (g' : ι' → L[X]) {p q : ℕ}
    (hg : Submodule.span L (Set.range g) = Polynomial.degreeLT L (p + 1))
    (hg' : Submodule.span L (Set.range g') = Polynomial.degreeLT L (q + 1)) :
    Submodule.span L (Set.range fun aux_sym_9412 : ι × ι' => C (g aux_sym_9412.1) * (g' aux_sym_9412.2).map C) =
      polySubmoduleDef_3 p q := by
  let B : L[X] →ₗ[L] L[X] →ₗ[L] L[X][X] := LinearMap.mk₂ L (fun u v => C u * v.map C)
    (by intros; simp [add_mul])
    (by intro c u v; rw [← Polynomial.smul_C, smul_mul_assoc])
    (by intros; rw [Polynomial.map_add, mul_add])
    (by
      intro c u v
      rw [← mul_smul_comm]
      congr 1
      ext n : 1
      simp [coeff_map, coeff_smul, Polynomial.smul_C])
  have hS : Submodule.span L (Set.range fun aux_sym_9412 : ι × ι' => C (g aux_sym_9412.1) * (g' aux_sym_9412.2).map C) =
      Submodule.map₂ B (Submodule.span L (Set.range g)) (Submodule.span L (Set.range g')) := by
    rw [Submodule.map₂_span_span, Set.image2_range]
    rfl
  rw [hS, hg, hg']
  apply le_antisymm
  · rw [Submodule.map₂_le]
    intro u hu v aux_sym_6589
    have := aux_mem_lem_1640 (poly_mem_lem_20 (poly_le_lem_82 hu))
      (poly_mem_lem_17 (poly_le_lem_82 aux_sym_6589))
    show C u * v.map C ∈ box p q
    simpa using this
  · intro G hG
    rw [finset_eq_of_poly_lem_2 hG]
    apply Submodule.sum_mem
    intro b hb
    simp only [Finset.mem_product, Finset.mem_range] at hb
    have h1 : (monomial b.1 (polyCoeffDef_34 G b.1 b.2) : L[X]) ∈ degreeLT L (p + 1) := by
      rw [mem_degreeLT]
      exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast hb.1)
    have h2 : ((X : L[X]) ^ b.2) ∈ degreeLT L (q + 1) := by
      rw [mem_degreeLT]
      exact (degree_X_pow_le _).trans_lt (by exact_mod_cast hb.2)
    have := Submodule.apply_mem_map₂ B h1 h2
    convert this using 1
    simp [B, Polynomial.map_pow, C_mul_X_pow_eq_monomial]

theorem eval_eq_of_poly_lem_20 (x y : L) (G : L[X][X]) :
    (G.map (evalRingHom x)).eval y = G.evalEval x y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.map_add, evalEval_add, hp, hq]
  | monomial n a => simp [Polynomial.evalEval, eval_monomial]

theorem aux_eq_zero_lem_1360 {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) (xs aux_sym_7479 : Finset L)
    (hx : p + 1 ≤ xs.card) (hy : q + 1 ≤ aux_sym_7479.card)
    (h : ∀ x ∈ xs, ∀ y ∈ aux_sym_7479, G.evalEval x y = 0) : G = 0 := by
  have hcol : ∀ x ∈ xs, G.map (evalRingHom x) = 0 := by
    intro x hx
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ aux_sym_7479
    · intro y hy
      rw [eval_eq_of_poly_lem_20]
      exact h x hx y hy
    · exact (natDegree_map_le.trans hG.2).trans_lt (by omega)
  ext j i
  have hj : G.coeff j = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ xs
    · intro x hx
      have := congrArg (fun P : L[X] => P.coeff j) (hcol x hx)
      simpa [coeff_map] using this
    · exact (poly_coeff_iff_lem_6.mp hG.1 j).trans_lt (by omega)
  simp [hj]

theorem ne_zero_of_poly_lem_3 {m : ℕ} {aux_sym_1797 : L[X][X]} (h_step_10452 : AuxNs699 m aux_sym_1797) (x : L) :
    aux_sym_1797.map (evalRingHom x) ≠ 0 := by
  intro h0
  have hdvd : C (X - C x) ∣ aux_sym_1797 := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have : (aux_sym_1797.map (evalRingHom x)).coeff i = 0 := by rw [h0, coeff_zero]
    rw [coeff_map, coe_evalRingHom] at this
    exact dvd_iff_isRoot.mpr this
  obtain ⟨r, hr⟩ := hdvd
  rcases h_step_10452.1.isUnit_or_isUnit hr with hu | hu
  · exact not_isUnit_X_sub_C x (isUnit_C.mp hu)
  · have h1 := h_step_10452.2.2.2.1
    have : polyDef_208 aux_sym_1797 = 0 := by
      unfold polyDef_208
      rw [hr, natDegree_mul (C_ne_zero.mpr (X_sub_C_ne_zero x)) hu.ne_zero, natDegree_C,
        natDegree_eq_zero_of_isUnit hu]
    omega

theorem card_le_lem_144 {m : ℕ} {aux_sym_1797 : L[X][X]} (h_step_10452 : AuxNs699 m aux_sym_1797) (x : L) (aux_sym_7479 : Finset L)
    (h : ∀ y ∈ aux_sym_7479, (x, y) ∈ auxDef_3113 aux_sym_1797) : aux_sym_7479.card ≤ polyDef_208 aux_sym_1797 := by
  have hP := ne_zero_of_poly_lem_3 h_step_10452 x
  have hsub : aux_sym_7479.val ⊆ (aux_sym_1797.map (evalRingHom x)).roots := by
    intro y hy
    rw [mem_roots hP, IsRoot.def, eval_eq_of_poly_lem_20]
    exact h y hy
  exact (card_le_degree_of_subset_roots hsub).trans natDegree_map_le

theorem card_le_of_poly_finset_lem_8 {m : ℕ} {aux_sym_1797 : L[X][X]} (h_step_10452 : AuxNs699 m aux_sym_1797) (y : L) (xs : Finset L)
    (h : ∀ x ∈ xs, (x, y) ∈ auxDef_3113 aux_sym_1797) : xs.card ≤ aux_decl_550 aux_sym_1797 := by
  have := card_le_lem_144 (iff_of_poly_lem_18.mpr h_step_10452) y xs (fun x hx => by
    rw [iff_of_poly_lem_14]
    exact h x hx)
  rwa [eq_of_poly_lem_10] at this

theorem aux_lem_17496 {m : ℕ} {aux_sym_1797 : L[X][X]} (h_step_10452 : AuxNs699 m aux_sym_1797) (x : L) :
    {y : L | (x, y) ∈ auxDef_3113 aux_sym_1797}.Finite := by
  classical
  apply ((aux_sym_1797.map (evalRingHom x)).roots.toFinset.finite_toSet).subset
  intro y hy
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [mem_roots (ne_zero_of_poly_lem_3 h_step_10452 x), IsRoot.def, eval_eq_of_poly_lem_20]
  exact hy

theorem eq_of_poly_lem_182 {aux_sym_1797 G : L[X][X]} (h_step_10452 : aux_sym_1797 ≠ 0) {p q : ℕ} (hG : G ∈ box p q)
    (h : aux_sym_1797 ∣ G) : ∃ R ∈ box (p - aux_decl_550 aux_sym_1797) (q - polyDef_208 aux_sym_1797), G = aux_sym_1797 * R := by
  obtain ⟨R, rfl⟩ := h
  by_cases hR : R = 0
  · subst hR
    exact ⟨0, ⟨by simp [aux_decl_550], by simp [polyDef_208]⟩, by simp⟩
  · refine ⟨R, ⟨?_, ?_⟩, rfl⟩
    · have := hG.1
      rw [eq_of_poly_lem_222 h_step_10452 hR] at this
      show aux_decl_550 R ≤ p - aux_decl_550 aux_sym_1797
      omega
    · have := hG.2
      rw [eq_of_poly_lem_174 h_step_10452 hR] at this
      show polyDef_208 R ≤ q - polyDef_208 aux_sym_1797
      omega

end C

end AuxNs604
