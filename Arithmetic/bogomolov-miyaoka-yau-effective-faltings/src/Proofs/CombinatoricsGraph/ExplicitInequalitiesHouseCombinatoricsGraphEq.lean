module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEq

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities
open Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 Polynomial IntermediateField Module

namespace CombinatoricsGraphHouseNs2

theorem combinatorics_graph_eq_lem_3136 (k b : ℕ) : coreArithmeticDef_808 (k + 1) b = 2 ^ coreArithmeticDef_808 k b := by
  rw [coreArithmeticDef_808, coreArithmeticDef_808, Function.iterate_succ_apply']

theorem mono_eq_lem_10 (b : ℕ) : coreArithmeticDef_808 0 b = b + 1 := rfl

theorem mono_le_lem_124 (k : ℕ) : Monotone (coreArithmeticDef_808 k) := fun a c h =>
  (Monotone.iterate (fun x y hxy => Nat.pow_le_pow_right (by norm_num) hxy) k) (Nat.succ_le_succ h)

theorem combinatorics_graph_le_lem_348 (b : ℕ) : 4 * (b + 1) ^ 2 ≤ coreArithmeticDef_808 2 b := by
  have h1 : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
  have h2 : 2 * (b + 1) ≤ 2 ^ (b + 1) := by rw [pow_succ]; omega
  have h3 : 2 ^ (2 * (b + 1)) ≤ coreArithmeticDef_808 2 b := by
    rw [combinatorics_graph_eq_lem_3136, combinatorics_graph_eq_lem_3136, mono_eq_lem_10]; exact Nat.pow_le_pow_right (by norm_num) h2
  have h4 : 2 ^ (2 * (b + 1)) = 4 * (2 ^ b) ^ 2 := by ring
  rw [h4] at h3
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)).trans h3

theorem combinatorics_graph_le_lem_2126 (b : ℕ) : b ^ ((2 * b + 1) * (b + 1)) ≤ coreArithmeticDef_808 4 b := by
  set e := (2 * b + 1) * (b + 1)
  have h0 : b + e ≤ coreArithmeticDef_808 2 b := le_trans (by simp only [e]; nlinarith) (combinatorics_graph_le_lem_348 b)
  have h1 : b * e ≤ coreArithmeticDef_808 3 b := by
    rw [combinatorics_graph_eq_lem_3136]
    calc b * e ≤ 2 ^ b * 2 ^ e := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
      _ = 2 ^ (b + e) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h0
  rw [combinatorics_graph_eq_lem_3136]
  calc b ^ e ≤ (2 ^ b) ^ e := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (b * e) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h1

theorem combinatorics_graph_le_lem_948 {x b : ℕ} (h : x ≤ coreArithmeticDef_808 4 b) : x ≤ coreArithmeticDef_808 5 b - 1 := by
  have : coreArithmeticDef_808 4 b < coreArithmeticDef_808 5 b := by rw [combinatorics_graph_eq_lem_3136]; exact Nat.lt_two_pow_self
  omega

theorem combinatorics_graph_lt_lem_54 (b : ℕ) : coreArithmeticDef_1012 (coreArithmeticDef_808 5 b - 1) = IsAbelianHeightsNeZeroPred42 b := by
  have : 0 < coreArithmeticDef_808 5 b := by rw [combinatorics_graph_eq_lem_3136]; positivity
  rw [coreArithmeticDef_1012, IsAbelianHeightsNeZeroPred42, show coreArithmeticDef_808 3 (coreArithmeticDef_808 5 b - 1) = (fun x => 2 ^ x)^[3] (coreArithmeticDef_808 5 b) by
    rw [coreArithmeticDef_808, Nat.sub_add_cancel this], coreArithmeticDef_808, coreArithmeticDef_808, ← Function.iterate_add_apply]

theorem finrank_nat_deg_prod_le_lem_2 {K L : Type*} [Field K] [Field L] [Algebra K L] (s : Finset L)
    (hs : ∀ x ∈ s, IsIntegral K x) :
    finrank K (adjoin K (s : Set L)) ≤ ∏ x ∈ s, (minpoly K x).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, adjoin_empty, IntermediateField.finrank_bot]; simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, adjoin_union, Finset.prod_insert ha]
    refine (finrank_sup_le _ _).trans (Nat.mul_le_mul (adjoin.finrank (hs a (by simp))).le ?_)
    exact ih fun x hx => hs x (by simp [hx])

theorem nat_deg_le_of_deg_lem {K L : Type*} [Field K] [Field L] [Algebra K L] (E : IntermediateField K L)
    [FiniteDimensional K E] {x : L} {p : E[X]} (hp : p ≠ 0) (hx : aeval x p = 0) :
    (minpoly K x).natDegree ≤ finrank K E * p.natDegree := by
  by_cases hxK : IsIntegral K x
  swap
  · simp [minpoly.eq_zero hxK]
  have hxE : IsIntegral E x := IsAlgebraic.isIntegral ⟨p, hp, hx⟩
  have : FiniteDimensional E E⟮x⟯ := adjoin.finiteDimensional hxE
  have : FiniteDimensional K E⟮x⟯ := FiniteDimensional.trans K E E⟮x⟯
  have : FiniteDimensional K (E⟮x⟯.restrictScalars K) := ‹FiniteDimensional K E⟮x⟯›
  have : Module.Free E E⟮x⟯ := Module.Free.of_divisionRing _ _
  have hle : K⟮x⟯ ≤ E⟮x⟯.restrictScalars K := adjoin_simple_le_iff.2 (mem_adjoin_simple_self E x)
  rw [← adjoin.finrank hxK]
  calc finrank K K⟮x⟯ ≤ finrank K (E⟮x⟯.restrictScalars K) := finrank_le_of_le_right hle
    _ = finrank K E * finrank E E⟮x⟯ := (Module.finrank_mul_finrank K E E⟮x⟯).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (by
      rw [adjoin.finrank hxE]; exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E x hp hx))

theorem prod_eq_lem_150 {F : Type} [Field F] [NumberField F] (x₀ : F) {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) :
    (Algebra.lmul ℚ F x₀).charpoly.map (algebraMap ℚ ℂ) = ∏ i, (X - C (σ i x₀)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun q : ℚ => (q : ℂ)) Rat.cast_injective
  intro q
  have hq : (q : ℂ) = algebraMap ℚ ℂ q := by simp
  have hl : algebraMap ℚ (Module.End ℚ F) q - Algebra.lmul ℚ F x₀ = Algebra.lmul ℚ F (algebraMap ℚ F q - x₀) := by
    rw [map_sub, AlgHom.commutes]
  show eval _ _ = eval _ _
  rw [eval_map, hq, eval₂_at_apply, LinearMap.eval_charpoly, hl, ← Algebra.norm_apply,
    Algebra.norm_eq_prod_embeddings ℚ ℂ, ← Equiv.prod_comp σ, eval_prod]
  simp

theorem coeff_abs_sum_le_lem_6 (k x : ℕ) : x ≤ coreArithmeticDef_808 k x := by
  induction k with
  | zero => rw [mono_eq_lem_10]; omega
  | succ k ih => rw [combinatorics_graph_eq_lem_3136]; exact ih.trans Nat.lt_two_pow_self.le

theorem coeff_sum_lt_lem_14 {R : Type*} [Semiring R] (d : ℕ) (c : ℕ → R) (k : ℕ) :
    (X ^ d + ∑ l ∈ Finset.range d, C (c l) * X ^ l).coeff k = (if k = d then 1 else 0) + (if k < d then c k else 0) := by
  simp [coeff_X_pow]

theorem sum_mem_lem_686 {R : Type*} [CommRing R] [Nontrivial R] (d : ℕ) (c : ℕ → R) :
    (X ^ d + ∑ l ∈ Finset.range d, C (c l) * X ^ l).Monic := by
  apply monic_X_pow_add
  rw [← Fin.sum_univ_eq_sum_range (fun l => C (c l) * X ^ l)]
  exact degree_sum_fin_lt _

theorem sum_prod_mem_lem_88 {K : Type*} [Field K] [Infinite K] {d : ℕ} {g : K} (hg : g ≠ 0) (z : Fin d → K) (a : ℕ → K)
    (h : ∏ i, (X - C (z i)) = X ^ d + ∑ l ∈ Finset.range d, C (a l) * X ^ l) :
    ∏ i, (X - C (g * z i)) = X ^ d + ∑ l ∈ Finset.range d, C (g ^ (d - l) * a l) * X ^ l := by
  apply Polynomial.funext
  intro u
  have hu := congrArg (eval (u / g)) h
  simp only [eval_prod, eval_sub, eval_X, eval_C, eval_add, eval_pow, eval_finsetSum, eval_mul] at hu ⊢
  have e1 : ∏ i, (u - g * z i) = g ^ d * ∏ i, (u / g - z i) := by
    rw [show g ^ d = ∏ _i : Fin d, g by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    field_simp
  rw [e1, hu, mul_add, Finset.mul_sum, ← mul_pow, mul_div_cancel₀ _ hg]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  rw [show g ^ d = g ^ (d - l) * g ^ l by rw [← pow_add, Nat.sub_add_cancel hl.le], div_pow]
  field_simp

section House
variable {X : ℕ} (h_step_hyp_59074 : IsMvpolyPolyLePred26) (hX : 2 ≤ X)
include h_step_hyp_59074 hX

theorem combinatorics_graph_eq_lem_3968 {s a b : ℕ} {y : artinGaloisDef_1112 s} (h : PolynomialRingsNs56 X a y) (hab : a ≤ b) : PolynomialRingsNs56 X b y :=
  (h_step_hyp_59074 s X a b y 0 hX).1 h hab

theorem combinatorics_graph_prop_lem_1214 {s a b : ℕ} {y y' : artinGaloisDef_1112 s} (h : PolynomialRingsNs56 X a y) (h' : PolynomialRingsNs56 X b y') :
    PolynomialRingsNs56 X (max a b + 1) (y + y') :=
  (h_step_hyp_59074 s X a b y y' hX).2.2.1 h h'

theorem combinatorics_graph_le_lem_846 {s a b : ℕ} {y y' : artinGaloisDef_1112 s} (h : PolynomialRingsNs56 X a y) (h' : PolynomialRingsNs56 X b y') : PolynomialRingsNs56 X (a + b) (y * y') :=
  (h_step_hyp_59074 s X a b y y' hX).2.2.2.1 h h'

theorem mvpoly_poly_eq_lem_16 {s b : ℕ} (n : ℤ) (hn : n.natAbs ≤ X ^ b) : PolynomialRingsNs56 X b (n : artinGaloisDef_1112 s) := by
  have hS : ConvexMeasurePermNs X b (MvPolynomial.C n : mvpolyPolyDef_380 s) := by
    classical
    refine ⟨(MvPolynomial.totalDegree_C n).le.trans (Nat.zero_le _), ?_⟩
    by_cases h0 : n = 0
    · simp [mvpolyPolySuppDef_48, h0]
    · rw [mvpolyPolySuppDef_48, MvPolynomial.support_C]
      simp only [h0, ↓reduceIte, Finset.sum_singleton, MvPolynomial.coeff_C]
      exact hn
  simpa using (h_step_hyp_59074 s X 0 b 0 0 hX).2.2.2.2.1 _ hS

theorem mvpoly_poly_eq_lem_588 {s : ℕ} (j : Fin s) : PolynomialRingsNs56 X 1 (artinGaloisDef_46 (MvPolynomial.X j) : artinGaloisDef_1112 s) := by
  have hS : ConvexMeasurePermNs X 1 (MvPolynomial.X j : mvpolyPolyDef_380 s) := by
    refine ⟨by simp, ?_⟩
    simp [mvpolyPolySuppDef_48, MvPolynomial.support_X]
    omega
  exact (h_step_hyp_59074 s X 0 1 0 0 hX).2.2.2.2.1 _ hS

theorem card_sum_mem_lem_66 {s a : ℕ} {ι : Type*} (u : Finset ι) (f : ι → artinGaloisDef_1112 s) (h : ∀ k ∈ u, PolynomialRingsNs56 X a (f k)) :
    PolynomialRingsNs56 X (a + u.card) (∑ k ∈ u, f k) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using mvpoly_poly_eq_lem_16 h_step_hyp_59074 hX (s := s) (b := a) 0 (by simp)
  | insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine combinatorics_graph_eq_lem_3968 h_step_hyp_59074 hX (combinatorics_graph_prop_lem_1214 h_step_hyp_59074 hX (h i (by simp)) (ih fun k hk => h k (by simp [hk]))) ?_
    omega

end House

theorem artin_galois_exists_of_poly_lem_2 (h_step_hyp_21180 : IsPolyProdExistsPred2) {s : ℕ} (q : Polynomial (artinGaloisDef_1112 s)) (χ : artinGaloisDef_1112 s →+* ℂ) {c : ℂ}
    (hq : q.Monic) (hc : (q.map χ).IsRoot c) : ∃ y, q.IsRoot y ∧ χ y = c := by
  set l := ((q.map χ).roots).toList
  have hsplit : q.map χ = ∏ k : Fin l.length, (X - C l[k.1]) := by
    rw [Fin.prod_univ_fun_getElem l (fun z => X - C z), ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hq.map χ) IsAlgClosed.card_roots_eq_natDegree).symm
  obtain ⟨y, hy, hyc⟩ := h_step_hyp_21180 s l.length q χ (fun k => l[k.1]) hq hsplit
  have hmem : c ∈ l := by
    rw [Multiset.mem_toList, mem_roots (hq.map χ).ne_zero]; exact hc
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 hmem
  refine ⟨y k, ?_, by rw [hyc]; exact hk⟩
  rw [hy, IsRoot, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

theorem abs_ne_zero_lem_94 (k j b : ℕ) : coreArithmeticDef_808 k b ≤ coreArithmeticDef_808 (k + j) b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (by rw [← add_assoc, combinatorics_graph_eq_lem_3136]; exact Nat.lt_two_pow_self.le)

theorem mvpoly_poly_ne_zero_lem_136 {s : ℕ} {n : ℤ} (hn : n ≠ 0) : (n : artinGaloisDef_666 s) ≠ 0 := by
  have h : (n : artinGaloisDef_666 s) = algebraMap (artinGaloisDef_1536 s) (artinGaloisDef_666 s) (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) (MvPolynomial.C n)) := by
    simp
  rw [h]
  refine (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s))).2 ?_)
  exact (map_ne_zero_iff _ (MvPolynomial.C_injective (Fin s) ℤ)).2 hn

theorem combinatorics_graph_le_lem_2540 (b : ℕ) : b + 2 ≤ 4 * (b + 1) ^ 2 ∧ b * b + 3 * b + 3 ≤ 4 * (b + 1) ^ 2 :=
  ⟨by nlinarith, by nlinarith⟩

end CombinatoricsGraphHouseNs2

open CombinatoricsGraphHouseNs2

theorem combinatorics_graph_le_lem_3136 : IsCoreArithmeticEqPred1722 := by
  intro h_le_hyp_1434 h_step_hyp_59074 h_mem_hyp_4030 h_step_hyp_21180 h_prod_le_hyp_18 G _ h_le_hyp_14222 N b s r d F _ _ x₀ S σ hfin hsr hd hX hdb
  classical
  have hb : 1 ≤ b := by omega
  set g₀ : ℤ := S.scale with hg₀
  have hg0 : g₀ ≠ 0 := S.prop_fld_222.1
  set w : Fin s ⊕ Fin r → ℚ := fun k => ∑ l, (S.left k l : ℚ) * coeffDef_90 d x₀ l with hw
  obtain ⟨χ, hχ⟩ := h_le_hyp_1434 s (fun j => (S.combinatorics_graph_eq_of_finrank_lem j : ℂ))
  have h_step_hyp_27480 : χ.comp artinGaloisDef_46 = (algebraMap ℚ ℂ).comp (MvPolynomial.aeval S.combinatorics_graph_eq_of_finrank_lem).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp
    · intro j; simp [hχ]
  have hlift : ∀ i : Fin r, ∃ y : artinGaloisDef_1112 s, ((S.eqn i).map artinGaloisDef_46).IsRoot y ∧
      χ y = algebraMap ℚ ℂ (g₀ * w (.inr i)) := by
    intro i
    refine artin_galois_exists_of_poly_lem_2 h_step_hyp_21180 _ χ ((S.prop_fld_488 i).1.map _) ?_
    have h0 := congrArg (algebraMap ℚ ℂ) (S.prop_fld_488 i).2.2
    rw [map_zero, hom_eval₂] at h0
    rw [Polynomial.map_map, h_step_hyp_27480, IsRoot, eval_map]
    exact h0
  choose t' h_step_hyp_60700 h_step_hyp_23644 using hlift
  have h_step_hyp_61418 : ∀ i, PolynomialRingsNs56 N (b + 1) (t' i) := fun i =>
    h_mem_hyp_4030 N b s _ _ hX ((S.prop_fld_488 i).1.map _)
      (fun k => by rw [coeff_map]; exact (h_step_hyp_59074 s N 0 b 0 0 hX).2.2.2.2.1 _ ((S.prop_fld_488 i).2.1.2 k)) (h_step_hyp_60700 i)
  set v : Fin s ⊕ Fin r → artinGaloisDef_1112 s := Sum.elim (fun j => (g₀ : artinGaloisDef_1112 s) * artinGaloisDef_46 (MvPolynomial.X j)) t' with core_arithmetic_eq_lem_15176
  have h_step_hyp_5984 : ∀ k, χ (v k) = algebraMap ℚ ℂ (g₀ * w k) := by
    rintro (j | i)
    · simp [core_arithmetic_eq_lem_15176, hχ, hw, MatrixLinearStateNs.combinatorics_graph_eq_of_finrank_lem]
    · exact h_step_hyp_23644 i
  have h_step_hyp_20464 : ∀ k, PolynomialRingsNs56 N (b + 1) (v k) := by
    rintro (j | i)
    · simpa [core_arithmetic_eq_lem_15176] using combinatorics_graph_le_lem_846 h_step_hyp_59074 hX (mvpoly_poly_eq_lem_16 h_step_hyp_59074 hX (s := s) (b := b) g₀ S.prop_fld_222.2) (mvpoly_poly_eq_lem_588 h_step_hyp_59074 hX j)
    · exact h_step_hyp_61418 i
  set A : Fin d → artinGaloisDef_1112 s := fun l => ∑ k, (S.right l k : artinGaloisDef_1112 s) * v k with hA
  have h_step_hyp_27836 : ∀ l, χ (A l) = algebraMap ℚ ℂ (g₀ * coeffDef_90 d x₀ l) := by
    intro l
    have h_eq_hyp_6034 : ∀ m, ∑ k, (S.right l k : ℚ) * S.left k m = if l = m then 1 else 0 := by
      intro m
      have h := congrFun (congrFun S.inv.2.1 l) m
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact_mod_cast h
    have key : ∑ k, (S.right l k : ℚ) * (g₀ * w k) = g₀ * coeffDef_90 d x₀ l := by
      calc ∑ k, (S.right l k : ℚ) * (g₀ * w k) = ∑ k, ∑ m, (g₀ : ℚ) * ((S.right l k : ℚ) * S.left k m) * coeffDef_90 d x₀ m := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [hw, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            ring
        _ = ∑ m, (g₀ : ℚ) * (∑ k, (S.right l k : ℚ) * S.left k m) * coeffDef_90 d x₀ m := by
            rw [Finset.sum_comm]; simp only [Finset.mul_sum, Finset.sum_mul]
        _ = g₀ * coeffDef_90 d x₀ l := by simp [h_eq_hyp_6034]
    rw [← key]
    simp [hA, h_step_hyp_5984]
  have h_step_hyp_43148 : ∀ l, PolynomialRingsNs56 N (3 * b + 1) (A l) := by
    intro l
    have h := card_sum_mem_lem_66 h_step_hyp_59074 hX (a := b + (b + 1)) Finset.univ (fun k => (S.right l k : artinGaloisDef_1112 s) * v k) fun k _ =>
      combinatorics_graph_le_lem_846 h_step_hyp_59074 hX (mvpoly_poly_eq_lem_16 h_step_hyp_59074 hX (s := s) (b := b) _ (S.inv.2.2.2 l k)) (h_step_hyp_20464 k)
    refine combinatorics_graph_eq_lem_3968 h_step_hyp_59074 hX h ?_
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    omega
  set cN : ℕ → artinGaloisDef_1112 s := fun l => if h : l < d then (g₀ : artinGaloisDef_1112 s) ^ (d - 1 - l) * A ⟨l, h⟩ else 0 with h_le_hyp_2026
  set q : Polynomial (artinGaloisDef_1112 s) := X ^ d + ∑ l ∈ Finset.range d, C (cN l) * X ^ l with h_step_hyp_38540
  have hq : q.Monic := sum_mem_lem_686 d cN
  have h_step_hyp_21678 : ∀ l, PolynomialRingsNs56 N (b * b + 3 * b + 1) (cN l) := by
    intro l
    by_cases hl : l < d
    · have deriv_coeff_nat_deg_le_lem_6 : PolynomialRingsNs56 N (b * b) (((g₀ ^ (d - 1 - l) : ℤ)) : artinGaloisDef_1112 s) := by
        refine mvpoly_poly_eq_lem_16 h_step_hyp_59074 hX _ ?_
        rw [Int.natAbs_pow, pow_mul]
        exact (Nat.pow_le_pow_left S.prop_fld_222.2 _).trans
          (Nat.pow_le_pow_right (by positivity) (by omega))
      have h := combinatorics_graph_le_lem_846 h_step_hyp_59074 hX deriv_coeff_nat_deg_le_lem_6 (h_step_hyp_43148 ⟨l, hl⟩)
      simp only [h_le_hyp_2026, hl, ↓reduceDIte]
      push_cast at h
      exact combinatorics_graph_eq_lem_3968 h_step_hyp_59074 hX h (by omega)
    · simp only [h_le_hyp_2026, hl, ↓reduceDIte]
      simpa using mvpoly_poly_eq_lem_16 h_step_hyp_59074 hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
  have h_step_hyp_9198 : ∀ k, PolynomialRingsNs56 N (b * b + 3 * b + 2) (q.coeff k) := by
    intro k
    rw [h_step_hyp_38540, coeff_sum_lt_lem_14]
    have h1 : PolynomialRingsNs56 N (b * b + 3 * b + 1) (if k = d then (1 : artinGaloisDef_1112 s) else 0) := by
      split_ifs
      · simpa using mvpoly_poly_eq_lem_16 h_step_hyp_59074 hX (s := s) (b := b * b + 3 * b + 1) 1 (by simp; exact Nat.one_le_pow _ _ (by omega))
      · simpa using mvpoly_poly_eq_lem_16 h_step_hyp_59074 hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
    have h2 : PolynomialRingsNs56 N (b * b + 3 * b + 1) (if k < d then cN k else 0) := by
      split_ifs
      · exact h_step_hyp_21678 k
      · simpa using mvpoly_poly_eq_lem_16 h_step_hyp_59074 hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
    simpa using combinatorics_graph_prop_lem_1214 h_step_hyp_59074 hX h1 h2
  set P := (Algebra.lmul ℚ F x₀).charpoly with h_step_hyp_30688
  have hPdeg : (P.map (algebraMap ℚ ℂ)).natDegree = d := by
    rw [(LinearMap.charpoly_monic _).natDegree_map, LinearMap.charpoly_natDegree, hfin]
  have h_sum_hyp_22 : ∏ i, (X - C (σ i x₀)) = X ^ d + ∑ l ∈ Finset.range d, C (algebraMap ℚ ℂ (P.coeff l)) * X ^ l := by
    rw [← prod_eq_lem_150 x₀ σ]
    conv_lhs => rw [((LinearMap.charpoly_monic _).map (algebraMap ℚ ℂ)).as_sum, hPdeg]
    simp only [coeff_map]
    rfl
  have h_step_hyp_52798 : q.map χ = ∏ i, (X - C ((g₀ : ℂ) * σ i x₀)) := by
    rw [sum_prod_mem_lem_88 (Int.cast_ne_zero.2 hg0) _ _ h_sum_hyp_22, h_step_hyp_38540]
    simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum, Polynomial.map_mul, map_C]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    congr 2
    simp only [h_le_hyp_2026, hl, ↓reduceDIte, map_mul, map_pow, map_intCast, h_step_hyp_27836]
    rw [show d - l = d - 1 - l + 1 by omega, pow_succ]
    simp only [coeffDef_90, h_step_hyp_30688]
    ring
  obtain ⟨y, h_step_hyp_36240, h_step_hyp_3004⟩ := h_step_hyp_21180 s d q χ (fun i => (g₀ : ℂ) * σ i x₀) hq h_step_hyp_52798
  have h_step_hyp_24100 : ∀ i, q.IsRoot (y i) := fun i => by
    rw [h_step_hyp_36240, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h_step_hyp_31616 : ∀ i, PolynomialRingsNs56 N (b * b + 3 * b + 3) (y i) := fun i => h_mem_hyp_4030 N _ s q (y i) hX hq h_step_hyp_9198 (h_step_hyp_24100 i)
  have hfac : d.factorial ≠ 0 := Nat.factorial_ne_zero d
  have hprim := Complex.isPrimitiveRoot_exp d.factorial hfac
  obtain ⟨ζ, h_step_hyp_36024, h_step_hyp_6234⟩ := artin_galois_exists_of_poly_lem_2 h_step_hyp_21180 (X ^ d.factorial - C (1 : artinGaloisDef_1112 s)) χ (monic_X_pow_sub_C _ hfac)
    (c := Complex.exp (2 * Real.pi * Complex.I / d.factorial)) (by simp [hprim.pow_eq_one])
  have h_step_hyp_33796 : ζ ^ d.factorial = 1 := by
    simpa [sub_eq_zero] using h_step_hyp_36024
  have h_step_hyp_3320 : PolynomialRingsNs56 N 2 ζ := by
    refine h_mem_hyp_4030 N 1 s _ ζ hX (monic_X_pow_sub_C _ hfac) (fun k => ?_) h_step_hyp_36024
    rw [coeff_sub, sub_eq_add_neg]
    have h0 : ∀ p : Prop, [Decidable p] → PolynomialRingsNs56 N 0 (if p then (1 : artinGaloisDef_1112 s) else 0) := by
      intro p _
      split_ifs
      · simpa using mvpoly_poly_eq_lem_16 h_step_hyp_59074 hX (s := s) (b := 0) 1 (by simp)
      · simpa using mvpoly_poly_eq_lem_16 h_step_hyp_59074 hX (s := s) (b := 0) 0 (by simp)
    have h1 := combinatorics_graph_prop_lem_1214 h_step_hyp_59074 hX (h0 (k = d.factorial)) ((h_step_hyp_59074 s N 0 0 _ 0 hX).2.1 (h0 (k = 0)))
    rw [coeff_X_pow, coeff_C]
    simpa [eq_comm] using h1
  set K := artinGaloisDef_1536 s
  have hint : ∀ z : artinGaloisDef_1112 s, IsIntegral K (z : artinGaloisDef_666 s) := fun z => z.2.tower_top
  set E := adjoin K ((Finset.univ.image fun i => (t' i : artinGaloisDef_666 s) : Finset _) : Set (artinGaloisDef_666 s)) with hE
  have hEfin : FiniteDimensional K E := finiteDimensional_adjoin fun x hx => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact hint _
  have h_step_hyp_12376 : ∀ i, (minpoly K (t' i : artinGaloisDef_666 s)).natDegree ≤ b := by
    intro i
    have hm := (S.prop_fld_488 i).1.map (algebraMap (mvpolyPolyDef_380 s) K)
    refine (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K _ hm.ne_zero ?_)).trans
      (natDegree_map_le.trans (S.prop_fld_488 i).2.1.1)
    have h := h_step_hyp_60700 i
    rw [IsRoot, eval_map_algebraMap] at h
    rw [aeval_map_algebraMap, show (t' i : artinGaloisDef_666 s) = (artinGaloisDef_1112 s).val (t' i) from rfl, aeval_algHom_apply, h, map_zero]
  have h_finrank_le_hyp_124 : finrank K E ≤ b ^ b := by
    refine (finrank_nat_deg_prod_le_lem_2 _ fun x hx => ?_).trans ((Finset.prod_le_pow_card _ _ _ fun x hx => ?_).trans
      (Nat.pow_le_pow_right hb (Finset.card_image_le.trans (by simp; omega))))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hint _
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact h_step_hyp_12376 i
  set R : Subring (artinGaloisDef_1112 s) := E.toSubalgebra.toSubring.comap (artinGaloisDef_1112 s).val.toRingHom
  have h_mem_hyp_3984 : ∀ k, v k ∈ R := by
    rintro (j | i)
    · refine R.mul_mem (intCast_mem R _) ?_
      show ((artinGaloisDef_46 (MvPolynomial.X j) : artinGaloisDef_1112 s) : artinGaloisDef_666 s) ∈ E
      rw [show ((artinGaloisDef_46 (MvPolynomial.X j) : artinGaloisDef_1112 s) : artinGaloisDef_666 s) =
        algebraMap K (artinGaloisDef_666 s) (algebraMap (mvpolyPolyDef_380 s) K (MvPolynomial.X j)) from
        (IsScalarTower.algebraMap_apply (mvpolyPolyDef_380 s) K (artinGaloisDef_666 s) _)]
      exact E.algebraMap_mem _
    · show (t' i : artinGaloisDef_666 s) ∈ E
      exact subset_adjoin K _ (by simp)
  have h_mem_hyp_2162 : ∀ l, cN l ∈ R := by
    intro l
    by_cases hl : l < d
    · simp only [h_le_hyp_2026, hl, ↓reduceDIte, hA]
      exact R.mul_mem (R.pow_mem (intCast_mem R _) _) (R.sum_mem fun k _ => R.mul_mem (intCast_mem R _) (h_mem_hyp_3984 k))
    · simp only [h_le_hyp_2026, hl, ↓reduceDIte]
      exact R.zero_mem
  have h_step_hyp_5010 : ∀ i, (minpoly K (y i : artinGaloisDef_666 s)).natDegree ≤ b ^ b * b := by
    intro i
    have hlifts : q.map (algebraMap (artinGaloisDef_1112 s) (artinGaloisDef_666 s)) ∈ lifts (algebraMap E (artinGaloisDef_666 s)) := by
      rw [lifts_iff_coeff_lifts]
      intro n
      rw [coeff_map, h_step_hyp_38540, coeff_sum_lt_lem_14]
      have hmem : (if n = d then (1 : artinGaloisDef_1112 s) else 0) + (if n < d then cN n else 0) ∈ R := by
        refine R.add_mem ?_ ?_ <;> split_ifs
        exacts [R.one_mem, R.zero_mem, h_mem_hyp_2162 n, R.zero_mem]
      exact ⟨⟨_, hmem⟩, rfl⟩
    obtain ⟨p, h_ideal_eq_hyp_16, hpdeg, h_step_hyp_32110⟩ := lifts_and_natDegree_eq_and_monic hlifts (hq.map _)
    have h_nat_deg_hyp_38 : q.natDegree = d := by
      rw [h_step_hyp_36240, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
    have hpe : aeval (y i : artinGaloisDef_666 s) p = 0 := by
      rw [aeval_def, ← eval_map, h_ideal_eq_hyp_16, eval_map,
        show (y i : artinGaloisDef_666 s) = algebraMap (artinGaloisDef_1112 s) (artinGaloisDef_666 s) (y i) from rfl, eval₂_at_apply, (h_step_hyp_24100 i).eq_zero,
        map_zero]
    refine (nat_deg_le_of_deg_lem E h_step_hyp_32110.ne_zero hpe).trans ?_
    rw [hpdeg, (hq.natDegree_map _), h_nat_deg_hyp_38]
    exact Nat.mul_le_mul h_finrank_le_hyp_124 hdb
  have h_nat_deg_le_hyp_54 : (minpoly K (ζ : artinGaloisDef_666 s)).natDegree ≤ b ^ b := by
    have hm : (X ^ d.factorial - C (1 : K)).Monic := monic_X_pow_sub_C _ hfac
    refine (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K _ hm.ne_zero ?_)).trans ?_
    · have h : ((ζ : artinGaloisDef_666 s)) ^ d.factorial = 1 := by
        rw [← SubmonoidClass.coe_pow, h_step_hyp_33796]; rfl
      simp [h]
    · rw [natDegree_X_pow_sub_C]
      exact d.factorial_le_pow.trans ((Nat.pow_le_pow_left hdb d).trans (Nat.pow_le_pow_right hb hdb))
  set matrixLinearDef_1624 : Fin (d + 1) → artinGaloisDef_1112 s := Fin.snoc (α := fun _ => artinGaloisDef_1112 s) y ζ with h_step_hyp_15664
  have h_step_hyp_42874 : ∀ k, (minpoly K (matrixLinearDef_1624 k : artinGaloisDef_666 s)).natDegree ≤ b ^ b * b * b ^ b := by
    intro k
    induction k using Fin.lastCases with
    | last => simp only [h_step_hyp_15664, Fin.snoc_last]; exact h_nat_deg_le_hyp_54.trans (Nat.le_mul_of_pos_left _ (by positivity))
    | cast i => simp only [h_step_hyp_15664, Fin.snoc_castSucc]; exact (h_step_hyp_5010 i).trans (Nat.le_mul_of_pos_right _ (by positivity))
  set b' := coreArithmeticDef_808 5 b - 1 with hb'
  have val_fld_2596 : coreArithmeticDef_808 2 b ≤ coreArithmeticDef_808 4 b := abs_ne_zero_lem_94 2 2 b
  have hsq : 4 * (b + 1) ^ 2 ≤ b' := combinatorics_graph_le_lem_948 ((combinatorics_graph_le_lem_348 b).trans val_fld_2596)
  obtain ⟨h_step_hyp_57098, h_step_hyp_56404⟩ := combinatorics_graph_le_lem_2540 b
  have hrank : finrank K (adjoin K (Set.range fun k => (matrixLinearDef_1624 k : artinGaloisDef_666 s))) ≤ b' := by
    have hT : Set.range (fun k => (matrixLinearDef_1624 k : artinGaloisDef_666 s)) = ↑(Finset.univ.image fun k => (matrixLinearDef_1624 k : artinGaloisDef_666 s)) := by simp
    rw [hT]
    refine (finrank_nat_deg_prod_le_lem_2 _ fun x hx => ?_).trans
      ((Finset.prod_le_pow_card _ _ (b ^ b * b * b ^ b) fun x hx => ?_).trans ?_)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hint _
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact h_step_hyp_42874 i
    · calc (b ^ b * b * b ^ b) ^ (Finset.univ.image fun k => (matrixLinearDef_1624 k : artinGaloisDef_666 s)).card ≤ (b ^ b * b * b ^ b) ^ (d + 1) :=
            pow_le_pow_right₀ (Nat.one_le_iff_ne_zero.2 (by positivity)) (Finset.card_image_le.trans (by simp))
        _ ≤ b' := ?_
      refine combinatorics_graph_le_lem_948 (le_trans ?_ (combinatorics_graph_le_lem_2126 b))
      rw [show b ^ b * b * b ^ b = b ^ (2 * b + 1) by ring, ← pow_mul]
      exact Nat.pow_le_pow_right hb (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨Θ, h_step_hyp_37358, h_step_hyp_46876, h_step_hyp_32696⟩ := h_prod_le_hyp_18 coreArithmeticDef_1012 (mono_le_lem_124 3) (fun _ => le_rfl) N b' s (d + 1) matrixLinearDef_1624 hX
    (by omega) (fun k => by
      induction k using Fin.lastCases with
      | last => simp only [h_step_hyp_15664, Fin.snoc_last]; exact combinatorics_graph_eq_lem_3968 h_step_hyp_59074 hX h_step_hyp_3320 (by omega)
      | cast i => simp only [h_step_hyp_15664, Fin.snoc_castSucc]; exact combinatorics_graph_eq_lem_3968 h_step_hyp_59074 hX (h_step_hyp_31616 i) (by omega)) hrank
  rw [combinatorics_graph_lt_lem_54] at h_step_hyp_37358
  have h_le_hyp_2830 : b' ≤ G b := (Nat.sub_le _ _).trans ((abs_ne_zero_lem_94 5 3 b).trans (h_le_hyp_14222 b))
  have hbG : b ≤ G b := le_trans (by omega) h_le_hyp_2830
  refine ⟨⟨Θ, ⟨combinatorics_graph_eq_lem_3968 h_step_hyp_59074 hX h_step_hyp_37358 (h_le_hyp_14222 b), h_step_hyp_46876.trans h_le_hyp_2830⟩, χ, hχ, g₀,
    ⟨hg0, S.prop_fld_222.2.trans (Nat.pow_le_pow_right (by omega) hbG)⟩, y,
    fun i => ⟨by have h := h_step_hyp_32696 (Fin.castSucc i); simp only [h_step_hyp_15664, Fin.snoc_castSucc] at h; exact h, combinatorics_graph_eq_lem_3968 h_step_hyp_59074 hX (h_step_hyp_31616 i) (by omega), h_step_hyp_3004 i⟩,
    ζ, ⟨by have h := h_step_hyp_32696 (Fin.last d); simp only [h_step_hyp_15664, Fin.snoc_last] at h; exact h, h_step_hyp_33796, by rw [h_step_hyp_6234]; exact hprim⟩, fun j => ?_⟩⟩
  set ι := algebraMap (artinGaloisDef_1112 s) (artinGaloisDef_666 s) with hι
  have polynomialRingsDef_228 : ((g₀ : ℤ) : artinGaloisDef_666 s) ≠ 0 := mvpoly_poly_ne_zero_lem_136 hg0
  have h_ne_zero_hyp_136 : ∏ i, (X - C (ι (y i))) = X ^ d + ∑ l ∈ Finset.range d, C (ι (cN l)) * X ^ l := by
    have h := congrArg (Polynomial.map ι) h_step_hyp_36240
    rw [h_step_hyp_38540] at h
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_sum, Polynomial.map_mul] at h
    exact h.symm
  set x : Fin d → artinGaloisDef_666 s := fun i => ((g₀ : ℤ) : artinGaloisDef_666 s)⁻¹ * ι (y i) with h_step_hyp_23350
  have hx := sum_prod_mem_lem_88 (inv_ne_zero polynomialRingsDef_228) (fun i => ι (y i)) (fun l => ι (cN l)) h_ne_zero_hyp_136
  have h_step_hyp_40776 : ∀ l : Fin d, (∏ i, (X - C (x i))).coeff l = ι (A l) / (g₀ : artinGaloisDef_666 s) := by
    intro l
    rw [hx, coeff_sum_lt_lem_14]
    simp only [l.2, l.2.ne, ↓reduceIte, ↓reduceDIte, h_le_hyp_2026, zero_add, map_mul, map_pow, map_intCast, Fin.eta]
    rw [show d - l = d - 1 - l + 1 by omega, pow_succ]
    field_simp
    rw [← mul_pow, one_div, inv_mul_cancel₀ polynomialRingsDef_228, one_pow, one_mul]
  have h_step_hyp_59586 : ∀ l : Fin d, (∏ i, (X - C (x i))).coeff l =
      (-1) ^ (d - l) * MvPolynomial.aeval x (MvPolynomial.esymm (Fin d) ℤ (d - l)) := by
    intro l
    have hp : ∏ i, (X - C (x i)) = ((Finset.univ.val.map x).map fun t => X - C t).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    have hcard : Multiset.card (Finset.univ.val.map x) = d := by simp
    rw [hp, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact l.2.le), hcard, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have h_eq_hyp_8270 : ∑ l, (S.left (.inl j) l : artinGaloisDef_666 s) * ι (A l) = (g₀ : artinGaloisDef_666 s) * ι (artinGaloisDef_46 (MvPolynomial.X j)) := by
    have h_le_hyp_10214 : ∀ k, ∑ l, (S.left (.inl j) l : artinGaloisDef_1112 s) * S.right l k = if Sum.inl j = k then 1 else 0 := by
      intro k
      have h := congrFun (congrFun S.inv.1 (.inl j)) k
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact_mod_cast h
    have h : ∑ l, (S.left (.inl j) l : artinGaloisDef_1112 s) * A l = (g₀ : artinGaloisDef_1112 s) * artinGaloisDef_46 (MvPolynomial.X j) := by
      simp only [hA, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, h_le_hyp_10214]
      simp [core_arithmetic_eq_lem_15176]
    simpa [map_sum, map_mul, map_intCast] using congrArg ι h
  refine ⟨∑ l : Fin d, MvPolynomial.C (S.left (.inl j) l * (-1) ^ (d - (l : ℕ))) *
    MvPolynomial.esymm (Fin d) ℤ (d - l), ?_⟩
  have h_eq_hyp_6988 : (fun i => (y i : artinGaloisDef_666 s) / (g₀ : artinGaloisDef_666 s)) = x := funext fun i => by
    simp [h_step_hyp_23350, hι, div_eq_inv_mul]
  rw [h_eq_hyp_6988]
  simp only [map_sum, map_mul, map_intCast, map_pow, map_neg, map_one, eq_intCast]
  calc ∑ l : Fin d, (S.left (.inl j) l : artinGaloisDef_666 s) * (-1) ^ (d - (l : ℕ)) *
        MvPolynomial.aeval x (MvPolynomial.esymm (Fin d) ℤ (d - l))
      = ∑ l : Fin d, (S.left (.inl j) l : artinGaloisDef_666 s) * (ι (A l) / (g₀ : artinGaloisDef_666 s)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mul_assoc, ← h_step_hyp_59586, h_step_hyp_40776]
    _ = (artinGaloisDef_46 (MvPolynomial.X j) : artinGaloisDef_666 s) := by
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div, h_eq_hyp_8270, mul_div_cancel_left₀ _ polynomialRingsDef_228]
        rfl

end Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities
