import Mathlib
import Proofs.PolynomialRings.MatrixLinearNs184PolyNatDeg

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs184

open Polynomial

variable {L : Type} [Field L]

namespace C

theorem coeff_eq_lem_530 (G : L[X][X]) (i j : ℕ) :
    ((Bivariate.swap G).coeff i).coeff j = (G.coeff j).coeff i := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : j = n
    · subst h; simp
    · simp [h, Ne.symm h]

theorem coeff_nat_deg_iff_lem_6 {G : L[X][X]} {p : ℕ} : polyNatDegDef G ≤ p ↔ ∀ j, (G.coeff j).natDegree ≤ p := by
  unfold polyNatDegDef
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h j N hN
    have := congrArg (fun f : L[X] => f.coeff j) (h N hN)
    simpa [coeff_eq_lem_530] using this
  · intro h N hN
    ext j
    simpa [coeff_eq_lem_530] using h j N hN

theorem matrix_linear_eq_lem_12712 (G : L[X][X]) : polyNatDegDef (Bivariate.swap G) = natDegDef_22 G := by
  simp [polyNatDegDef, natDegDef_22, Bivariate.swap_swap_apply]

theorem matrix_linear_iff_lem_50 (G : L[X][X]) : natDegDef_22 (Bivariate.swap G) = polyNatDegDef G := by
  rfl

theorem matrix_linear_iff_lem_898 {p q : ℕ} {G : L[X][X]} : Bivariate.swap G ∈ box q p ↔ G ∈ box p q := by
  simp only [box, Set.mem_ofPred_eq, matrix_linear_eq_lem_12712, matrix_linear_iff_lem_50]
  exact And.comm

theorem matrix_linear_eq_lem_1348 (x y : L) (G : L[X][X]) :
    (Bivariate.swap G).evalEval x y = G.evalEval y x := by
  have h := Bivariate.aevalAeval_swap x y G
  rwa [coe_aevalAeval_eq_evalEval, coe_aevalAeval_eq_evalEval] at h

theorem matrix_linear_iff_lem_618 {G : L[X][X]} {z : L × L} :
    z ∈ polyAbsDef (Bivariate.swap G) ↔ z.swap ∈ polyAbsDef G := by
  simp only [polyAbsDef, Set.mem_ofPred_eq, matrix_linear_eq_lem_1348, Prod.fst_swap, Prod.snd_swap]

theorem matrix_linear_iff_lem_54 {G H : L[X][X]} : Bivariate.swap G ∣ Bivariate.swap H ↔ G ∣ H := by
  exact map_dvd_iff Bivariate.swap

theorem matrix_linear_iff_lem_774 {m : ℕ} {towerBound : L[X][X]} : MatrixLinearNs232 m (Bivariate.swap towerBound) ↔ MatrixLinearNs232 m towerBound := by
  unfold MatrixLinearNs232
  rw [matrix_linear_eq_lem_12712, matrix_linear_iff_lem_50, MulEquiv.irreducible_iff (Bivariate.swap (R := L))]
  tauto

theorem MatrixLinearNs232.matrix_linear_ne_zero_lem_18 {m : ℕ} {towerBound : L[X][X]} (h : MatrixLinearNs232 m towerBound) : towerBound ≠ 0 := h.1.ne_zero

theorem nat_deg_le_lem_264 (G H : L[X][X]) : polyNatDegDef (G * H) ≤ polyNatDegDef G + polyNatDegDef H := by
  unfold polyNatDegDef
  rw [map_mul]
  exact natDegree_mul_le

theorem nat_deg_ne_zero_lem_4 (G H : L[X][X]) : natDegDef_22 (G * H) ≤ natDegDef_22 G + natDegDef_22 H := by
  exact natDegree_mul_le

theorem matrix_linear_ne_zero_lem_618 {G H : L[X][X]} (hG : G ≠ 0) (hH : H ≠ 0) : polyNatDegDef (G * H) = polyNatDegDef G + polyNatDegDef H := by
  have hs : ∀ F : L[X][X], F ≠ 0 → Bivariate.swap F ≠ 0 := by
    intro F hF h
    apply hF
    rw [← Bivariate.swap_swap_apply F, h, map_zero]
  unfold polyNatDegDef
  rw [map_mul]
  exact natDegree_mul (hs G hG) (hs H hH)

theorem nat_deg_mem_lem_2 {G H : L[X][X]} (hG : G ≠ 0) (hH : H ≠ 0) : natDegDef_22 (G * H) = natDegDef_22 G + natDegDef_22 H := by
  exact natDegree_mul hG hH

theorem matrix_linear_mem_lem_1666 {p q p' q' : ℕ} {G H : L[X][X]} (hG : G ∈ box p q) (hH : H ∈ box p' q') :
    G * H ∈ box (p + p') (q + q') := by
  exact ⟨(nat_deg_le_lem_264 G H).trans (add_le_add hG.1 hH.1), (nat_deg_ne_zero_lem_4 G H).trans (add_le_add hG.2 hH.2)⟩

theorem matrix_linear_subset_lem_60 {p q p' q' : ℕ} (hp : p ≤ p') (hq : q ≤ q') :
    (box p q : Set L[X][X]) ⊆ box p' q' := by
  intro G hG
  exact ⟨hG.1.trans hp, hG.2.trans hq⟩

def submoduleDef_298 (p q : ℕ) : Submodule L L[X][X] where
  carrier := box p q
  add_mem' := by
    intro G H hG hH
    refine ⟨?_, ?_⟩
    · show (Bivariate.swap (G + H)).natDegree ≤ p
      rw [map_add]
      exact (natDegree_add_le _ _).trans (max_le hG.1 hH.1)
    · exact (natDegree_add_le _ _).trans (max_le hG.2 hH.2)
  zero_mem' := ⟨by simp [polyNatDegDef], by simp [natDegDef_22]⟩
  smul_mem' := by
    intro c G hG
    refine ⟨?_, ?_⟩
    · show (Bivariate.swap (c • G)).natDegree ≤ p
      rw [map_smul]
      exact (natDegree_smul_le _ _).trans hG.1
    · exact (natDegree_smul_le _ _).trans hG.2

theorem submodule_iff_lem_196 {p q : ℕ} {G : L[X][X]} : G ∈ submoduleDef_298 p q ↔ G ∈ box p q := Iff.rfl

theorem submodule_eq_lem_314 (p q : ℕ) :
    ((submoduleDef_298 p q : Submodule L L[X][X]) : Set L[X][X]) = box p q := rfl

noncomputable def IsCoeffEqZeroPred4 (G : L[X][X]) (i j : ℕ) : L := (G.coeff j).coeff i

theorem matrix_linear_eq_zero_lem_468 {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) {i j : ℕ}
    (h : p < i ∨ q < j) : IsCoeffEqZeroPred4 G i j = 0 := by
  rcases h with h | h
  · exact coeff_eq_zero_of_natDegree_lt ((coeff_nat_deg_iff_lem_6.mp hG.1 j).trans_lt h)
  · unfold IsCoeffEqZeroPred4
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hG.2 h), coeff_zero]

theorem nat_deg_le_lem_236 {p : ℕ} {f : L[X]} (hf : f.natDegree ≤ p) : (C f : L[X][X]) ∈ box p 0 := by
  refine ⟨?_, by simp [natDegDef_22]⟩
  show (Bivariate.swap (C f)).natDegree ≤ p
  rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective]
  exact hf

theorem deg_nat_deg_le_lem_4 {q : ℕ} {f : L[X]} (hf : f.natDegree ≤ q) : (f.map C : L[X][X]) ∈ box 0 q := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (f.map C)).natDegree ≤ 0
    simp [Bivariate.swap_map_C]
  · show (f.map C).natDegree ≤ q
    rw [natDegree_map_eq_of_injective C_injective]
    exact hf

theorem nat_deg_le_of_deg_lem_2 {f : L[X]} {p : ℕ} (hf : f ∈ degreeLT L (p + 1)) :
    f.natDegree ≤ p :=
  natDegree_le_iff_coeff_eq_zero.mpr fun N hN =>
    (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp hf) N (by exact_mod_cast Nat.succ_le_of_lt hN)

theorem matrix_linear_eq_lem_5032 {G H : L[X][X]} (h : ∀ i j, IsCoeffEqZeroPred4 G i j = IsCoeffEqZeroPred4 H i j) : G = H := by
  ext j i
  exact h i j

noncomputable def sumDef_498 (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → L) : L[X][X] :=
  ∑ mvpolyPolyAbsDef_78 ∈ s, monomial mvpolyPolyAbsDef_78.2 (monomial mvpolyPolyAbsDef_78.1 (f mvpolyPolyAbsDef_78))

theorem matrix_linear_eq_lem_3894 (b : ℕ × ℕ) (a : L) (i j : ℕ) :
    IsCoeffEqZeroPred4 (monomial b.2 (monomial b.1 a)) i j = if b = (i, j) then a else 0 := by
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := b
  unfold IsCoeffEqZeroPred4
  by_cases h2 : polynomial_rings_eq_lem_4406 = j <;> by_cases h1 : mvpoly_poly_eq_lem_1986 = i <;> simp [coeff_monomial, h1, h2]

theorem matrix_linear_mem_lem_500 (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → L) (i j : ℕ) :
    IsCoeffEqZeroPred4 (sumDef_498 s f) i j = if (i, j) ∈ s then f (i, j) else 0 := by
  have : IsCoeffEqZeroPred4 (sumDef_498 s f) i j = ∑ b ∈ s, IsCoeffEqZeroPred4 (monomial b.2 (monomial b.1 (f b))) i j := by
    unfold IsCoeffEqZeroPred4 sumDef_498
    rw [finsetSum_coeff, finsetSum_coeff]
  rw [this]
  simp only [matrix_linear_eq_lem_3894]
  simp

theorem matrix_linear_mem_lem_1270 {p q i j : ℕ} (hi : i ≤ p) (hj : j ≤ q) (a : L) :
    (monomial j (monomial i a) : L[X][X]) ∈ box p q := by
  refine ⟨coeff_nat_deg_iff_lem_6.mpr fun k => ?_, (natDegree_monomial_le _).trans hj⟩
  rw [coeff_monomial]
  split_ifs
  · exact (natDegree_monomial_le _).trans hi
  · simp

theorem matrix_linear_mem_lem_2826 {p q : ℕ} (f : ℕ × ℕ → L) :
    sumDef_498 (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) f ∈ box p q := by
  have : sumDef_498 (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) f ∈ submoduleDef_298 (L := L) p q := by
    apply Submodule.sum_mem
    intro b hb
    simp only [Finset.mem_product, Finset.mem_range] at hb
    exact matrix_linear_mem_lem_1270 (Nat.lt_succ_iff.mp hb.1) (Nat.lt_succ_iff.mp hb.2) _
  exact this

theorem matrix_linear_eq_lem_4796 {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) :
    G = sumDef_498 (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) (fun mvpolyPolyAbsDef_78 => IsCoeffEqZeroPred4 G mvpolyPolyAbsDef_78.1 mvpolyPolyAbsDef_78.2) := by
  apply matrix_linear_eq_lem_5032
  intro i j
  rw [matrix_linear_mem_lem_500]
  split_ifs with h
  · rfl
  · simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at h
    apply matrix_linear_eq_zero_lem_468 hG
    omega

noncomputable def matrixLinearDef_1492 (p q : ℕ) : submoduleDef_298 (L := L) p q →ₗ[L] (Fin (p + 1) × Fin (q + 1) → L) where
  toFun G := fun mvpolyPolyAbsDef_78 => IsCoeffEqZeroPred4 (G : L[X][X]) mvpolyPolyAbsDef_78.1 mvpolyPolyAbsDef_78.2
  map_add' := by
    intro G H
    funext mvpolyPolyAbsDef_78
    simp [IsCoeffEqZeroPred4]
  map_smul' := by
    intro c G
    funext mvpolyPolyAbsDef_78
    simp [IsCoeffEqZeroPred4]

theorem bij_le_lem (p q : ℕ) : Function.Bijective (matrixLinearDef_1492 (L := L) p q) := by
  constructor
  · intro G H h
    apply Subtype.ext
    apply matrix_linear_eq_lem_5032
    intro i j
    by_cases hij : i ≤ p ∧ j ≤ q
    · have := congrFun h (⟨i, Nat.lt_succ_of_le hij.1⟩, ⟨j, Nat.lt_succ_of_le hij.2⟩)
      exact this
    · have h' : p < i ∨ q < j := by omega
      rw [matrix_linear_eq_zero_lem_468 G.2                h', matrix_linear_eq_zero_lem_468 H.2 h']
  · intro f
    let F : ℕ × ℕ → L := fun mvpolyPolyAbsDef_78 =>
      if h : mvpolyPolyAbsDef_78.1 < p + 1 ∧ mvpolyPolyAbsDef_78.2 < q + 1 then f (⟨mvpolyPolyAbsDef_78.1, h.1⟩, ⟨mvpolyPolyAbsDef_78.2, h.2⟩) else 0
    refine ⟨⟨sumDef_498 (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) F, matrix_linear_mem_lem_2826 F⟩, ?_⟩
    funext mvpolyPolyAbsDef_78
    have := matrix_linear_mem_lem_500 (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) F mvpolyPolyAbsDef_78.1 mvpolyPolyAbsDef_78.2
    simp only [matrixLinearDef_1492, LinearMap.coe_mk, AddHom.coe_mk]
    rw [this]
    have h1 : (mvpolyPolyAbsDef_78.1 : ℕ) ≤ p := Nat.lt_succ_iff.mp mvpolyPolyAbsDef_78.1.2
    have h2 : (mvpolyPolyAbsDef_78.2 : ℕ) ≤ q := Nat.lt_succ_iff.mp mvpolyPolyAbsDef_78.2.2
    simp [F, h1, h2]

noncomputable def bijDef_26 (p q : ℕ) : submoduleDef_298 (L := L) p q ≃ₗ[L] (Fin (p + 1) × Fin (q + 1) → L) :=
  LinearEquiv.ofBijective (matrixLinearDef_1492 p q) (bij_le_lem p q)

instance h_step_hyp_52736 (p q : ℕ) :
    FiniteDimensional L (submoduleDef_298 (L := L) p q) :=
  LinearEquiv.finiteDimensional (bijDef_26 p q).symm

end C

theorem CoreArithmeticNs100 (p q : ℕ) : Module.finrank L (C.submoduleDef_298 (L := L) p q) = (p + 1) * (q + 1) := by
  rw [LinearEquiv.finrank_eq (C.bijDef_26 p q), Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

namespace C

theorem submodule_eq_of_poly_lem {ι ι' : Type*} (g : ι → L[X]) (g' : ι' → L[X]) {p q : ℕ}
    (hg : Submodule.span L (Set.range g) = Polynomial.degreeLT L (p + 1))
    (hg' : Submodule.span L (Set.range g') = Polynomial.degreeLT L (q + 1)) :
    Submodule.span L (Set.range fun mvpolyPolyAbsDef_78 : ι × ι' => C (g mvpolyPolyAbsDef_78.1) * (g' mvpolyPolyAbsDef_78.2).map C) =
      submoduleDef_298 p q := by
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
  have hS : Submodule.span L (Set.range fun mvpolyPolyAbsDef_78 : ι × ι' => C (g mvpolyPolyAbsDef_78.1) * (g' mvpolyPolyAbsDef_78.2).map C) =
      Submodule.map₂ B (Submodule.span L (Set.range g)) (Submodule.span L (Set.range g')) := by
    rw [Submodule.map₂_span_span, Set.image2_range]
    rfl
  rw [hS, hg, hg']
  apply le_antisymm
  · rw [Submodule.map₂_le]
    intro u hu v core_arithmetic_eq_lem_15176
    have := matrix_linear_mem_lem_1666 (nat_deg_le_lem_236 (nat_deg_le_of_deg_lem_2 hu))
      (deg_nat_deg_le_lem_4 (nat_deg_le_of_deg_lem_2 core_arithmetic_eq_lem_15176))
    show C u * v.map C ∈ box p q
    simpa using this
  · intro G hG
    rw [matrix_linear_eq_lem_4796 hG]
    apply Submodule.sum_mem
    intro b hb
    simp only [Finset.mem_product, Finset.mem_range] at hb
    have h1 : (monomial b.1 (IsCoeffEqZeroPred4 G b.1 b.2) : L[X]) ∈ degreeLT L (p + 1) := by
      rw [mem_degreeLT]
      exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast hb.1)
    have h2 : ((X : L[X]) ^ b.2) ∈ degreeLT L (q + 1) := by
      rw [mem_degreeLT]
      exact (degree_X_pow_le _).trans_lt (by exact_mod_cast hb.2)
    have := Submodule.apply_mem_map₂ B h1 h2
    convert this using 1
    simp [B, Polynomial.map_pow, C_mul_X_pow_eq_monomial]

theorem matrix_linear_eq_lem_8080 (x y : L) (G : L[X][X]) :
    (G.map (evalRingHom x)).eval y = G.evalEval x y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.map_add, evalEval_add, hp, hq]
  | monomial n a => simp [Polynomial.evalEval, eval_monomial]

theorem matrix_linear_eq_zero_of_card_lem_4 {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) (xs artinGaloisDef_1116 : Finset L)
    (hx : p + 1 ≤ xs.card) (hy : q + 1 ≤ artinGaloisDef_1116.card)
    (h : ∀ x ∈ xs, ∀ y ∈ artinGaloisDef_1116, G.evalEval x y = 0) : G = 0 := by
  have hcol : ∀ x ∈ xs, G.map (evalRingHom x) = 0 := by
    intro x hx
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ artinGaloisDef_1116
    · intro y hy
      rw [matrix_linear_eq_lem_8080]
      exact h x hx y hy
    · exact (natDegree_map_le.trans hG.2).trans_lt (by omega)
  ext j i
  have hj : G.coeff j = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ xs
    · intro x hx
      have := congrArg (fun P : L[X] => P.coeff j) (hcol x hx)
      simpa [coeff_map] using this
    · exact (coeff_nat_deg_iff_lem_6.mp hG.1 j).trans_lt (by omega)
  simp [hj]

theorem matrix_linear_ne_zero_lem_60 {m : ℕ} {towerBound : L[X][X]} (h_submodule_mem_hyp_12 : MatrixLinearNs232 m towerBound) (x : L) :
    towerBound.map (evalRingHom x) ≠ 0 := by
  intro h0
  have hdvd : C (X - C x) ∣ towerBound := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have : (towerBound.map (evalRingHom x)).coeff i = 0 := by rw [h0, coeff_zero]
    rw [coeff_map, coe_evalRingHom] at this
    exact dvd_iff_isRoot.mpr this
  obtain ⟨r, hr⟩ := hdvd
  rcases h_submodule_mem_hyp_12.1.isUnit_or_isUnit hr with hu | hu
  · exact not_isUnit_X_sub_C x (isUnit_C.mp hu)
  · have h1 := h_submodule_mem_hyp_12.2.2.2.1
    have : natDegDef_22 towerBound = 0 := by
      unfold natDegDef_22
      rw [hr, natDegree_mul (C_ne_zero.mpr (X_sub_C_ne_zero x)) hu.ne_zero, natDegree_C,
        natDegree_eq_zero_of_isUnit hu]
    omega

theorem card_le_lem_380 {m : ℕ} {towerBound : L[X][X]} (h_submodule_mem_hyp_12 : MatrixLinearNs232 m towerBound) (x : L) (artinGaloisDef_1116 : Finset L)
    (h : ∀ y ∈ artinGaloisDef_1116, (x, y) ∈ polyAbsDef towerBound) : artinGaloisDef_1116.card ≤ natDegDef_22 towerBound := by
  have hP := matrix_linear_ne_zero_lem_60 h_submodule_mem_hyp_12 x
  have hsub : artinGaloisDef_1116.val ⊆ (towerBound.map (evalRingHom x)).roots := by
    intro y hy
    rw [mem_roots hP, IsRoot.def, matrix_linear_eq_lem_8080]
    exact h y hy
  exact (card_le_degree_of_subset_roots hsub).trans natDegree_map_le

theorem card_le_lem_978 {m : ℕ} {towerBound : L[X][X]} (h_submodule_mem_hyp_12 : MatrixLinearNs232 m towerBound) (y : L) (xs : Finset L)
    (h : ∀ x ∈ xs, (x, y) ∈ polyAbsDef towerBound) : xs.card ≤ polyNatDegDef towerBound := by
  have := card_le_lem_380 (matrix_linear_iff_lem_774.mpr h_submodule_mem_hyp_12) y xs (fun x hx => by
    rw [matrix_linear_iff_lem_618]
    exact h x hx)
  rwa [matrix_linear_iff_lem_50] at this

theorem abs_mem_lem_222 {m : ℕ} {towerBound : L[X][X]} (h_submodule_mem_hyp_12 : MatrixLinearNs232 m towerBound) (x : L) :
    {y : L | (x, y) ∈ polyAbsDef towerBound}.Finite := by
  classical
  apply ((towerBound.map (evalRingHom x)).roots.toFinset.finite_toSet).subset
  intro y hy
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [mem_roots (matrix_linear_ne_zero_lem_60 h_submodule_mem_hyp_12 x), IsRoot.def, matrix_linear_eq_lem_8080]
  exact hy

theorem matrix_linear_exists_lem_942 {towerBound G : L[X][X]} (h_submodule_mem_hyp_12 : towerBound ≠ 0) {p q : ℕ} (hG : G ∈ box p q)
    (h : towerBound ∣ G) : ∃ R ∈ box (p - polyNatDegDef towerBound) (q - natDegDef_22 towerBound), G = towerBound * R := by
  obtain ⟨R, rfl⟩ := h
  by_cases hR : R = 0
  · subst hR
    exact ⟨0, ⟨by simp [polyNatDegDef], by simp [natDegDef_22]⟩, by simp⟩
  · refine ⟨R, ⟨?_, ?_⟩, rfl⟩
    · have := hG.1
      rw [matrix_linear_ne_zero_lem_618 h_submodule_mem_hyp_12 hR] at this
      show polyNatDegDef R ≤ p - polyNatDegDef towerBound
      omega
    · have := hG.2
      rw [nat_deg_mem_lem_2 h_submodule_mem_hyp_12 hR] at this
      show natDegDef_22 R ≤ q - natDegDef_22 towerBound
      omega

end C

end MatrixLinearNs184
