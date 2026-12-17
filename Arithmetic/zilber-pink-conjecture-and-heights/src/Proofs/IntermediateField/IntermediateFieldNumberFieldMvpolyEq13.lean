module
public import Proofs.General.AuxLemmas292

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs3439
open aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs6472 Polynomial IntermediateField Module

namespace IntermediateFieldNumberFieldNs

theorem aux_eq_lem_8466 (k b : ℕ) : auxDef_3830 (k + 1) b = 2 ^ auxDef_3830 k b := by
  rw [auxDef_3830, auxDef_3830, Function.iterate_succ_apply']

theorem aux_eq_lem_2058 (b : ℕ) : auxDef_3830 0 b = b + 1 := rfl

theorem aux_mono_lem_149 (k : ℕ) : Monotone (auxDef_3830 k) := fun a c h =>
  (Monotone.iterate (fun x y hxy => Nat.pow_le_pow_right (by norm_num) hxy) k) (Nat.succ_le_succ h)

theorem aux_le_lem_1170 (b : ℕ) : 4 * (b + 1) ^ 2 ≤ auxDef_3830 2 b := by
  have h1 : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
  have h2 : 2 * (b + 1) ≤ 2 ^ (b + 1) := by rw [pow_succ]; omega
  have h3 : 2 ^ (2 * (b + 1)) ≤ auxDef_3830 2 b := by
    rw [aux_eq_lem_8466, aux_eq_lem_8466, aux_eq_lem_2058]; exact Nat.pow_le_pow_right (by norm_num) h2
  have h4 : 2 ^ (2 * (b + 1)) = 4 * (2 ^ b) ^ 2 := by ring
  rw [h4] at h3
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)).trans h3

theorem aux_le_lem_7264 (b : ℕ) : b ^ ((2 * b + 1) * (b + 1)) ≤ auxDef_3830 4 b := by
  set e := (2 * b + 1) * (b + 1)
  have h0 : b + e ≤ auxDef_3830 2 b := le_trans (by simp only [e]; nlinarith) (aux_le_lem_1170 b)
  have h1 : b * e ≤ auxDef_3830 3 b := by
    rw [aux_eq_lem_8466]
    calc b * e ≤ 2 ^ b * 2 ^ e := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
      _ = 2 ^ (b + e) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h0
  rw [aux_eq_lem_8466]
  calc b ^ e ≤ (2 ^ b) ^ e := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (b * e) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h1

theorem aux_le_lem_3309 {x b : ℕ} (h : x ≤ auxDef_3830 4 b) : x ≤ auxDef_3830 5 b - 1 := by
  have : auxDef_3830 4 b < auxDef_3830 5 b := by rw [aux_eq_lem_8466]; exact Nat.lt_two_pow_self
  omega

theorem aux_eq_lem_1579 (b : ℕ) : auxDef_4749 (auxDef_3830 5 b - 1) = auxDef_6211 b := by
  have : 0 < auxDef_3830 5 b := by rw [aux_eq_lem_8466]; positivity
  rw [auxDef_4749, auxDef_6211, show auxDef_3830 3 (auxDef_3830 5 b - 1) = (fun x => 2 ^ x)^[3] (auxDef_3830 5 b) by
    rw [auxDef_3830, Nat.sub_add_cancel this], auxDef_3830, auxDef_3830, ← Function.iterate_add_apply]

theorem poly_finrank_le_of_finset_lem {K L : Type*} [Field K] [Field L] [Algebra K L] (s : Finset L)
    (hs : ∀ x ∈ s, IsIntegral K x) :
    finrank K (adjoin K (s : Set L)) ≤ ∏ x ∈ s, (minpoly K x).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, adjoin_empty, IntermediateField.finrank_bot]; simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, adjoin_union, Finset.prod_insert ha]
    refine (finrank_sup_le _ _).trans (Nat.mul_le_mul (adjoin.finrank (hs a (by simp))).le ?_)
    exact ih fun x hx => hs x (by simp [hx])

theorem poly_le_lem_72 {K L : Type*} [Field K] [Field L] [Algebra K L] (E : IntermediateField K L)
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

theorem alg_hom_prod_eq_of_number_field_lem {F : Type} [Field F] [NumberField F] (x₀ : F) {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) :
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

theorem aux_le_lem_7697 (k x : ℕ) : x ≤ auxDef_3830 k x := by
  induction k with
  | zero => rw [aux_eq_lem_2058]; omega
  | succ k ih => rw [aux_eq_lem_8466]; exact ih.trans Nat.lt_two_pow_self.le

theorem finset_coeff_lt_lem_3 {R : Type*} [Semiring R] (d : ℕ) (c : ℕ → R) (k : ℕ) :
    (X ^ d + ∑ l ∈ Finset.range d, C (c l) * X ^ l).coeff k = (if k = d then 1 else 0) + (if k < d then c k else 0) := by
  simp [coeff_X_pow]

theorem poly_finset_mem_lem_4 {R : Type*} [CommRing R] [Nontrivial R] (d : ℕ) (c : ℕ → R) :
    (X ^ d + ∑ l ∈ Finset.range d, C (c l) * X ^ l).Monic := by
  apply monic_X_pow_add
  rw [← Fin.sum_univ_eq_sum_range (fun l => C (c l) * X ^ l)]
  exact degree_sum_fin_lt _

theorem finset_sum_eq_lem_64 {K : Type*} [Field K] [Infinite K] {d : ℕ} {g : K} (hg : g ≠ 0) (z : Fin d → K) (a : ℕ → K)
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
variable {X : ℕ} (h_step_52281 : auxDef_4380) (hX : 2 ≤ X)
include h_step_52281 hX

theorem aux_lem_21221 {s a b : ℕ} {y : auxDef_9537 s} (h : AuxNs211 X a y) (hab : a ≤ b) : AuxNs211 X b y :=
  (h_step_52281 s X a b y 0 hX).1 h hab

theorem aux_lem_25441 {s a b : ℕ} {y y' : auxDef_9537 s} (h : AuxNs211 X a y) (h' : AuxNs211 X b y') :
    AuxNs211 X (max a b + 1) (y + y') :=
  (h_step_52281 s X a b y y' hX).2.2.1 h h'

theorem aux_lem_9339 {s a b : ℕ} {y y' : auxDef_9537 s} (h : AuxNs211 X a y) (h' : AuxNs211 X b y') : AuxNs211 X (a + b) (y * y') :=
  (h_step_52281 s X a b y y' hX).2.2.2.1 h h'

theorem aux_lem_342 {s b : ℕ} (n : ℤ) (hn : n.natAbs ≤ X ^ b) : AuxNs211 X b (n : auxDef_9537 s) := by
  have hS : aux_sym_270 X b (MvPolynomial.C n : mvpolyDef_89 s) := by
    classical
    refine ⟨(MvPolynomial.totalDegree_C n).le.trans (Nat.zero_le _), ?_⟩
    by_cases h0 : n = 0
    · simp [mvpolyCoeffSumDef_18, h0]
    · rw [mvpolyCoeffSumDef_18, MvPolynomial.support_C]
      simp only [h0, ↓reduceIte, Finset.sum_singleton, MvPolynomial.coeff_C]
      exact hn
  simpa using (h_step_52281 s X 0 b 0 0 hX).2.2.2.2.1 _ hS

theorem mvpoly_lem_76 {s : ℕ} (j : Fin s) : AuxNs211 X 1 (ringHomDef (MvPolynomial.X j) : auxDef_9537 s) := by
  have hS : aux_sym_270 X 1 (MvPolynomial.X j : mvpolyDef_89 s) := by
    refine ⟨by simp, ?_⟩
    simp [mvpolyCoeffSumDef_18, MvPolynomial.support_X]
    omega
  exact (h_step_52281 s X 0 1 0 0 hX).2.2.2.2.1 _ hS

theorem sum_lem_210 {s a : ℕ} {ι : Type*} (u : Finset ι) (f : ι → auxDef_9537 s) (h : ∀ k ∈ u, AuxNs211 X a (f k)) :
    AuxNs211 X (a + u.card) (∑ k ∈ u, f k) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using aux_lem_342 h_step_52281 hX (s := s) (b := a) 0 (by simp)
  | insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine aux_lem_21221 h_step_52281 hX (aux_lem_25441 h_step_52281 hX (h i (by simp)) (ih fun k hk => h k (by simp [hk]))) ?_
    omega

end House

theorem of_poly_ring_hom_lem_38 (h_step_18731 : polyRingHomComplexDef_2) {s : ℕ} (q : Polynomial (auxDef_9537 s)) (χ : auxDef_9537 s →+* ℂ) {c : ℂ}
    (hq : q.Monic) (hc : (q.map χ).IsRoot c) : ∃ y, q.IsRoot y ∧ χ y = c := by
  set l := ((q.map χ).roots).toList
  have hsplit : q.map χ = ∏ k : Fin l.length, (X - C l[k.1]) := by
    rw [Fin.prod_univ_fun_getElem l (fun z => X - C z), ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hq.map χ) IsAlgClosed.card_roots_eq_natDegree).symm
  obtain ⟨y, hy, hyc⟩ := h_step_18731 s l.length q χ (fun k => l[k.1]) hq hsplit
  have hmem : c ∈ l := by
    rw [Multiset.mem_toList, mem_roots (hq.map χ).ne_zero]; exact hc
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 hmem
  refine ⟨y k, ?_, by rw [hyc]; exact hk⟩
  rw [hy, IsRoot, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

theorem aux_le_lem_2938 (k j b : ℕ) : auxDef_3830 k b ≤ auxDef_3830 (k + j) b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (by rw [← add_assoc, aux_eq_lem_8466]; exact Nat.lt_two_pow_self.le)

theorem aux_ne_zero_lem_571 {s : ℕ} {n : ℤ} (hn : n ≠ 0) : (n : auxDef_5737 s) ≠ 0 := by
  have h : (n : auxDef_5737 s) = algebraMap (localizationDef_13 s) (auxDef_5737 s) (algebraMap (mvpolyDef_89 s) (localizationDef_13 s) (MvPolynomial.C n)) := by
    simp
  rw [h]
  refine (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective (mvpolyDef_89 s) (localizationDef_13 s))).2 ?_)
  exact (map_ne_zero_iff _ (MvPolynomial.C_injective (Fin s) ℤ)).2 hn

theorem aux_le_lem_8816 (b : ℕ) : b + 2 ≤ 4 * (b + 1) ^ 2 ∧ b * b + 3 * b + 3 ≤ 4 * (b + 1) ^ 2 :=
  ⟨by nlinarith, by nlinarith⟩

end IntermediateFieldNumberFieldNs

open IntermediateFieldNumberFieldNs

theorem aux_lem_32851 : auxDef_8002 := by
  intro h_step_5293 h_step_52281 h_step_51876 h_step_18731 h_step_50477 G _ h_step_51441 N b s r d F _ _ x₀ S σ hfin hsr hd hX hdb
  classical
  have hb : 1 ≤ b := by omega
  set g₀ : ℤ := S.scale with hg₀
  have hg0 : g₀ ≠ 0 := S.fld_286.1
  set w : Fin s ⊕ Fin r → ℚ := fun k => ∑ l, (S.left k l : ℚ) * aux_sym_10132 d x₀ l with hw
  obtain ⟨χ, hχ⟩ := h_step_5293 s (fun j => (S.aux_sym_313 j : ℂ))
  have h_step_24300 : χ.comp ringHomDef = (algebraMap ℚ ℂ).comp (MvPolynomial.aeval S.aux_sym_313).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp
    · intro j; simp [hχ]
  have hlift : ∀ i : Fin r, ∃ y : auxDef_9537 s, ((S.eqn i).map ringHomDef).IsRoot y ∧
      χ y = algebraMap ℚ ℂ (g₀ * w (.inr i)) := by
    intro i
    refine of_poly_ring_hom_lem_38 h_step_18731 _ χ ((S.poly_fld_5 i).1.map _) ?_
    have h0 := congrArg (algebraMap ℚ ℂ) (S.poly_fld_5 i).2.2
    rw [map_zero, hom_eval₂] at h0
    rw [Polynomial.map_map, h_step_24300, IsRoot, eval_map]
    exact h0
  choose t' h_step_53727 h_step_20943 using hlift
  have h_step_54350 : ∀ i, AuxNs211 N (b + 1) (t' i) := fun i =>
    h_step_51876 N b s _ _ hX ((S.poly_fld_5 i).1.map _)
      (fun k => by rw [coeff_map]; exact (h_step_52281 s N 0 b 0 0 hX).2.2.2.2.1 _ ((S.poly_fld_5 i).2.1.2 k)) (h_step_53727 i)
  set v : Fin s ⊕ Fin r → auxDef_9537 s := Sum.elim (fun j => (g₀ : auxDef_9537 s) * ringHomDef (MvPolynomial.X j)) t' with aux_sym_6589
  have h_step_5235 : ∀ k, χ (v k) = algebraMap ℚ ℂ (g₀ * w k) := by
    rintro (j | i)
    · simp [aux_sym_6589, hχ, hw, AuxNs343.aux_sym_313]
    · exact h_step_20943 i
  have h_step_18105 : ∀ k, AuxNs211 N (b + 1) (v k) := by
    rintro (j | i)
    · simpa [aux_sym_6589] using aux_lem_9339 h_step_52281 hX (aux_lem_342 h_step_52281 hX (s := s) (b := b) g₀ S.fld_286.2) (mvpoly_lem_76 h_step_52281 hX j)
    · exact h_step_54350 i
  set A : Fin d → auxDef_9537 s := fun l => ∑ k, (S.right l k : auxDef_9537 s) * v k with hA
  have h_step_24603 : ∀ l, χ (A l) = algebraMap ℚ ℂ (g₀ * aux_sym_10132 d x₀ l) := by
    intro l
    have h_step_34673 : ∀ m, ∑ k, (S.right l k : ℚ) * S.left k m = if l = m then 1 else 0 := by
      intro m
      have h := congrFun (congrFun S.inv.2.1 l) m
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact_mod_cast h
    have key : ∑ k, (S.right l k : ℚ) * (g₀ * w k) = g₀ * aux_sym_10132 d x₀ l := by
      calc ∑ k, (S.right l k : ℚ) * (g₀ * w k) = ∑ k, ∑ m, (g₀ : ℚ) * ((S.right l k : ℚ) * S.left k m) * aux_sym_10132 d x₀ m := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [hw, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            ring
        _ = ∑ m, (g₀ : ℚ) * (∑ k, (S.right l k : ℚ) * S.left k m) * aux_sym_10132 d x₀ m := by
            rw [Finset.sum_comm]; simp only [Finset.mul_sum, Finset.sum_mul]
        _ = g₀ * aux_sym_10132 d x₀ l := by simp [h_step_34673]
    rw [← key]
    simp [hA, h_step_5235]
  have h_step_38101 : ∀ l, AuxNs211 N (3 * b + 1) (A l) := by
    intro l
    have h := sum_lem_210 h_step_52281 hX (a := b + (b + 1)) Finset.univ (fun k => (S.right l k : auxDef_9537 s) * v k) fun k _ =>
      aux_lem_9339 h_step_52281 hX (aux_lem_342 h_step_52281 hX (s := s) (b := b) _ (S.inv.2.2.2 l k)) (h_step_18105 k)
    refine aux_lem_21221 h_step_52281 hX h ?_
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    omega
  set cN : ℕ → auxDef_9537 s := fun l => if h : l < d then (g₀ : auxDef_9537 s) ^ (d - 1 - l) * A ⟨l, h⟩ else 0 with h_step_7475
  set q : Polynomial (auxDef_9537 s) := X ^ d + ∑ l ∈ Finset.range d, C (cN l) * X ^ l with h_step_34025
  have hq : q.Monic := poly_finset_mem_lem_4 d cN
  have h_step_19184 : ∀ l, AuxNs211 N (b * b + 3 * b + 1) (cN l) := by
    intro l
    by_cases hl : l < d
    · have aux_sym_5406 : AuxNs211 N (b * b) (((g₀ ^ (d - 1 - l) : ℤ)) : auxDef_9537 s) := by
        refine aux_lem_342 h_step_52281 hX _ ?_
        rw [Int.natAbs_pow, pow_mul]
        exact (Nat.pow_le_pow_left S.fld_286.2 _).trans
          (Nat.pow_le_pow_right (by positivity) (by omega))
      have h := aux_lem_9339 h_step_52281 hX aux_sym_5406 (h_step_38101 ⟨l, hl⟩)
      simp only [h_step_7475, hl, ↓reduceDIte]
      push_cast at h
      exact aux_lem_21221 h_step_52281 hX h (by omega)
    · simp only [h_step_7475, hl, ↓reduceDIte]
      simpa using aux_lem_342 h_step_52281 hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
  have h_step_8093 : ∀ k, AuxNs211 N (b * b + 3 * b + 2) (q.coeff k) := by
    intro k
    rw [h_step_34025, finset_coeff_lt_lem_3]
    have h1 : AuxNs211 N (b * b + 3 * b + 1) (if k = d then (1 : auxDef_9537 s) else 0) := by
      split_ifs
      · simpa using aux_lem_342 h_step_52281 hX (s := s) (b := b * b + 3 * b + 1) 1 (by simp; exact Nat.one_le_pow _ _ (by omega))
      · simpa using aux_lem_342 h_step_52281 hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
    have h2 : AuxNs211 N (b * b + 3 * b + 1) (if k < d then cN k else 0) := by
      split_ifs
      · exact h_step_19184 k
      · simpa using aux_lem_342 h_step_52281 hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
    simpa using aux_lem_25441 h_step_52281 hX h1 h2
  set P := (Algebra.lmul ℚ F x₀).charpoly with h_step_27095
  have hPdeg : (P.map (algebraMap ℚ ℂ)).natDegree = d := by
    rw [(LinearMap.charpoly_monic _).natDegree_map, LinearMap.charpoly_natDegree, hfin]
  have h_step_4334 : ∏ i, (X - C (σ i x₀)) = X ^ d + ∑ l ∈ Finset.range d, C (algebraMap ℚ ℂ (P.coeff l)) * X ^ l := by
    rw [← alg_hom_prod_eq_of_number_field_lem x₀ σ]
    conv_lhs => rw [((LinearMap.charpoly_monic _).map (algebraMap ℚ ℂ)).as_sum, hPdeg]
    simp only [coeff_map]
    rfl
  have h_step_46746 : q.map χ = ∏ i, (X - C ((g₀ : ℂ) * σ i x₀)) := by
    rw [finset_sum_eq_lem_64 (Int.cast_ne_zero.2 hg0) _ _ h_step_4334, h_step_34025]
    simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum, Polynomial.map_mul, map_C]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    congr 2
    simp only [h_step_7475, hl, ↓reduceDIte, map_mul, map_pow, map_intCast, h_step_24603]
    rw [show d - l = d - 1 - l + 1 by omega, pow_succ]
    simp only [aux_sym_10132, h_step_27095]
    ring
  obtain ⟨y, h_step_31961, h_step_2605⟩ := h_step_18731 s d q χ (fun i => (g₀ : ℂ) * σ i x₀) hq h_step_46746
  have h_step_21355 : ∀ i, q.IsRoot (y i) := fun i => by
    rw [h_step_31961, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h_step_27885 : ∀ i, AuxNs211 N (b * b + 3 * b + 3) (y i) := fun i => h_step_51876 N _ s q (y i) hX hq h_step_8093 (h_step_21355 i)
  have hfac : d.factorial ≠ 0 := Nat.factorial_ne_zero d
  have hprim := Complex.isPrimitiveRoot_exp d.factorial hfac
  obtain ⟨ζ, h_step_31774, h_step_5435⟩ := of_poly_ring_hom_lem_38 h_step_18731 (X ^ d.factorial - C (1 : auxDef_9537 s)) χ (monic_X_pow_sub_C _ hfac)
    (c := Complex.exp (2 * Real.pi * Complex.I / d.factorial)) (by simp [hprim.pow_eq_one])
  have h_step_29769 : ζ ^ d.factorial = 1 := by
    simpa [sub_eq_zero] using h_step_31774
  have h_step_2879 : AuxNs211 N 2 ζ := by
    refine h_step_51876 N 1 s _ ζ hX (monic_X_pow_sub_C _ hfac) (fun k => ?_) h_step_31774
    rw [coeff_sub, sub_eq_add_neg]
    have h0 : ∀ p : Prop, [Decidable p] → AuxNs211 N 0 (if p then (1 : auxDef_9537 s) else 0) := by
      intro p _
      split_ifs
      · simpa using aux_lem_342 h_step_52281 hX (s := s) (b := 0) 1 (by simp)
      · simpa using aux_lem_342 h_step_52281 hX (s := s) (b := 0) 0 (by simp)
    have h1 := aux_lem_25441 h_step_52281 hX (h0 (k = d.factorial)) ((h_step_52281 s N 0 0 _ 0 hX).2.1 (h0 (k = 0)))
    rw [coeff_X_pow, coeff_C]
    simpa [eq_comm] using h1
  set K := localizationDef_13 s
  have hint : ∀ z : auxDef_9537 s, IsIntegral K (z : auxDef_5737 s) := fun z => z.2.tower_top
  set E := adjoin K ((Finset.univ.image fun i => (t' i : auxDef_5737 s) : Finset _) : Set (auxDef_5737 s)) with hE
  have hEfin : FiniteDimensional K E := finiteDimensional_adjoin fun x hx => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact hint _
  have h_step_10914 : ∀ i, (minpoly K (t' i : auxDef_5737 s)).natDegree ≤ b := by
    intro i
    have hm := (S.poly_fld_5 i).1.map (algebraMap (mvpolyDef_89 s) K)
    refine (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K _ hm.ne_zero ?_)).trans
      (natDegree_map_le.trans (S.poly_fld_5 i).2.1.1)
    have h := h_step_53727 i
    rw [IsRoot, eval_map_algebraMap] at h
    rw [aeval_map_algebraMap, show (t' i : auxDef_5737 s) = (auxDef_9537 s).val (t' i) from rfl, aeval_algHom_apply, h, map_zero]
  have h_step_41980 : finrank K E ≤ b ^ b := by
    refine (poly_finrank_le_of_finset_lem _ fun x hx => ?_).trans ((Finset.prod_le_pow_card _ _ _ fun x hx => ?_).trans
      (Nat.pow_le_pow_right hb (Finset.card_image_le.trans (by simp; omega))))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hint _
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact h_step_10914 i
  set R : Subring (auxDef_9537 s) := E.toSubalgebra.toSubring.comap (auxDef_9537 s).val.toRingHom
  have h_step_51284 : ∀ k, v k ∈ R := by
    rintro (j | i)
    · refine R.mul_mem (intCast_mem R _) ?_
      show ((ringHomDef (MvPolynomial.X j) : auxDef_9537 s) : auxDef_5737 s) ∈ E
      rw [show ((ringHomDef (MvPolynomial.X j) : auxDef_9537 s) : auxDef_5737 s) =
        algebraMap K (auxDef_5737 s) (algebraMap (mvpolyDef_89 s) K (MvPolynomial.X j)) from
        (IsScalarTower.algebraMap_apply (mvpolyDef_89 s) K (auxDef_5737 s) _)]
      exact E.algebraMap_mem _
    · show (t' i : auxDef_5737 s) ∈ E
      exact subset_adjoin K _ (by simp)
  have h_step_28020 : ∀ l, cN l ∈ R := by
    intro l
    by_cases hl : l < d
    · simp only [h_step_7475, hl, ↓reduceDIte, hA]
      exact R.mul_mem (R.pow_mem (intCast_mem R _) _) (R.sum_mem fun k _ => R.mul_mem (intCast_mem R _) (h_step_51284 k))
    · simp only [h_step_7475, hl, ↓reduceDIte]
      exact R.zero_mem
  have h_step_4417 : ∀ i, (minpoly K (y i : auxDef_5737 s)).natDegree ≤ b ^ b * b := by
    intro i
    have hlifts : q.map (algebraMap (auxDef_9537 s) (auxDef_5737 s)) ∈ lifts (algebraMap E (auxDef_5737 s)) := by
      rw [lifts_iff_coeff_lifts]
      intro n
      rw [coeff_map, h_step_34025, finset_coeff_lt_lem_3]
      have hmem : (if n = d then (1 : auxDef_9537 s) else 0) + (if n < d then cN n else 0) ∈ R := by
        refine R.add_mem ?_ ?_ <;> split_ifs
        exacts [R.one_mem, R.zero_mem, h_step_28020 n, R.zero_mem]
      exact ⟨⟨_, hmem⟩, rfl⟩
    obtain ⟨p, h_step_10501, hpdeg, h_step_28321⟩ := lifts_and_natDegree_eq_and_monic hlifts (hq.map _)
    have h_step_32603 : q.natDegree = d := by
      rw [h_step_31961, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
    have hpe : aeval (y i : auxDef_5737 s) p = 0 := by
      rw [aeval_def, ← eval_map, h_step_10501, eval_map,
        show (y i : auxDef_5737 s) = algebraMap (auxDef_9537 s) (auxDef_5737 s) (y i) from rfl, eval₂_at_apply, (h_step_21355 i).eq_zero,
        map_zero]
    refine (poly_le_lem_72 E h_step_28321.ne_zero hpe).trans ?_
    rw [hpdeg, (hq.natDegree_map _), h_step_32603]
    exact Nat.mul_le_mul h_step_41980 hdb
  have h_step_21869 : (minpoly K (ζ : auxDef_5737 s)).natDegree ≤ b ^ b := by
    have hm : (X ^ d.factorial - C (1 : K)).Monic := monic_X_pow_sub_C _ hfac
    refine (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K _ hm.ne_zero ?_)).trans ?_
    · have h : ((ζ : auxDef_5737 s)) ^ d.factorial = 1 := by
        rw [← SubmonoidClass.coe_pow, h_step_29769]; rfl
      simp [h]
    · rw [natDegree_X_pow_sub_C]
      exact d.factorial_le_pow.trans ((Nat.pow_le_pow_left hdb d).trans (Nat.pow_le_pow_right hb hdb))
  set aux_sym_10943 : Fin (d + 1) → auxDef_9537 s := Fin.snoc (α := fun _ => auxDef_9537 s) y ζ with h_step_13826
  have h_step_37860 : ∀ k, (minpoly K (aux_sym_10943 k : auxDef_5737 s)).natDegree ≤ b ^ b * b * b ^ b := by
    intro k
    induction k using Fin.lastCases with
    | last => simp only [h_step_13826, Fin.snoc_last]; exact h_step_21869.trans (Nat.le_mul_of_pos_left _ (by positivity))
    | cast i => simp only [h_step_13826, Fin.snoc_castSucc]; exact (h_step_4417 i).trans (Nat.le_mul_of_pos_right _ (by positivity))
  set b' := auxDef_3830 5 b - 1 with hb'
  have aux_sym_4384 : auxDef_3830 2 b ≤ auxDef_3830 4 b := aux_le_lem_2938 2 2 b
  have hsq : 4 * (b + 1) ^ 2 ≤ b' := aux_le_lem_3309 ((aux_le_lem_1170 b).trans aux_sym_4384)
  obtain ⟨h_step_50534, h_step_49918⟩ := aux_le_lem_8816 b
  have hrank : finrank K (adjoin K (Set.range fun k => (aux_sym_10943 k : auxDef_5737 s))) ≤ b' := by
    have hT : Set.range (fun k => (aux_sym_10943 k : auxDef_5737 s)) = ↑(Finset.univ.image fun k => (aux_sym_10943 k : auxDef_5737 s)) := by simp
    rw [hT]
    refine (poly_finrank_le_of_finset_lem _ fun x hx => ?_).trans
      ((Finset.prod_le_pow_card _ _ (b ^ b * b * b ^ b) fun x hx => ?_).trans ?_)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hint _
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact h_step_37860 i
    · calc (b ^ b * b * b ^ b) ^ (Finset.univ.image fun k => (aux_sym_10943 k : auxDef_5737 s)).card ≤ (b ^ b * b * b ^ b) ^ (d + 1) :=
            pow_le_pow_right₀ (Nat.one_le_iff_ne_zero.2 (by positivity)) (Finset.card_image_le.trans (by simp))
        _ ≤ b' := ?_
      refine aux_le_lem_3309 (le_trans ?_ (aux_le_lem_7264 b))
      rw [show b ^ b * b * b ^ b = b ^ (2 * b + 1) by ring, ← pow_mul]
      exact Nat.pow_le_pow_right hb (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨Θ, h_step_32979, h_step_41412, h_step_28816⟩ := h_step_50477 auxDef_4749 (aux_mono_lem_149 3) (fun _ => le_rfl) N b' s (d + 1) aux_sym_10943 hX
    (by omega) (fun k => by
      induction k using Fin.lastCases with
      | last => simp only [h_step_13826, Fin.snoc_last]; exact aux_lem_21221 h_step_52281 hX h_step_2879 (by omega)
      | cast i => simp only [h_step_13826, Fin.snoc_castSucc]; exact aux_lem_21221 h_step_52281 hX (h_step_27885 i) (by omega)) hrank
  rw [aux_eq_lem_1579] at h_step_32979
  have h_step_10415 : b' ≤ G b := (Nat.sub_le _ _).trans ((aux_le_lem_2938 5 3 b).trans (h_step_51441 b))
  have hbG : b ≤ G b := le_trans (by omega) h_step_10415
  refine ⟨⟨Θ, ⟨aux_lem_21221 h_step_52281 hX h_step_32979 (h_step_51441 b), h_step_41412.trans h_step_10415⟩, χ, hχ, g₀,
    ⟨hg0, S.fld_286.2.trans (Nat.pow_le_pow_right (by omega) hbG)⟩, y,
    fun i => ⟨by have h := h_step_28816 (Fin.castSucc i); simp only [h_step_13826, Fin.snoc_castSucc] at h; exact h, aux_lem_21221 h_step_52281 hX (h_step_27885 i) (by omega), h_step_2605 i⟩,
    ζ, ⟨by have h := h_step_28816 (Fin.last d); simp only [h_step_13826, Fin.snoc_last] at h; exact h, h_step_29769, by rw [h_step_5435]; exact hprim⟩, fun j => ?_⟩⟩
  set ι := algebraMap (auxDef_9537 s) (auxDef_5737 s) with hι
  have aux_sym_2037 : ((g₀ : ℤ) : auxDef_5737 s) ≠ 0 := aux_ne_zero_lem_571 hg0
  have h_step_4248 : ∏ i, (X - C (ι (y i))) = X ^ d + ∑ l ∈ Finset.range d, C (ι (cN l)) * X ^ l := by
    have h := congrArg (Polynomial.map ι) h_step_31961
    rw [h_step_34025] at h
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_sum, Polynomial.map_mul] at h
    exact h.symm
  set x : Fin d → auxDef_5737 s := fun i => ((g₀ : ℤ) : auxDef_5737 s)⁻¹ * ι (y i) with h_step_20676
  have hx := finset_sum_eq_lem_64 (inv_ne_zero aux_sym_2037) (fun i => ι (y i)) (fun l => ι (cN l)) h_step_4248
  have h_step_36023 : ∀ l : Fin d, (∏ i, (X - C (x i))).coeff l = ι (A l) / (g₀ : auxDef_5737 s) := by
    intro l
    rw [hx, finset_coeff_lt_lem_3]
    simp only [l.2, l.2.ne, ↓reduceIte, ↓reduceDIte, h_step_7475, zero_add, map_mul, map_pow, map_intCast, Fin.eta]
    rw [show d - l = d - 1 - l + 1 by omega, pow_succ]
    field_simp
    rw [← mul_pow, one_div, inv_mul_cancel₀ aux_sym_2037, one_pow, one_mul]
  have h_step_52732 : ∀ l : Fin d, (∏ i, (X - C (x i))).coeff l =
      (-1) ^ (d - l) * MvPolynomial.aeval x (MvPolynomial.esymm (Fin d) ℤ (d - l)) := by
    intro l
    have hp : ∏ i, (X - C (x i)) = ((Finset.univ.val.map x).map fun t => X - C t).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    have hcard : Multiset.card (Finset.univ.val.map x) = d := by simp
    rw [hp, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact l.2.le), hcard, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have h_step_47478 : ∑ l, (S.left (.inl j) l : auxDef_5737 s) * ι (A l) = (g₀ : auxDef_5737 s) * ι (ringHomDef (MvPolynomial.X j)) := by
    have h_step_36402 : ∀ k, ∑ l, (S.left (.inl j) l : auxDef_9537 s) * S.right l k = if Sum.inl j = k then 1 else 0 := by
      intro k
      have h := congrFun (congrFun S.inv.1 (.inl j)) k
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact_mod_cast h
    have h : ∑ l, (S.left (.inl j) l : auxDef_9537 s) * A l = (g₀ : auxDef_9537 s) * ringHomDef (MvPolynomial.X j) := by
      simp only [hA, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, h_step_36402]
      simp [aux_sym_6589]
    simpa [map_sum, map_mul, map_intCast] using congrArg ι h
  refine ⟨∑ l : Fin d, MvPolynomial.C (S.left (.inl j) l * (-1) ^ (d - (l : ℕ))) *
    MvPolynomial.esymm (Fin d) ℤ (d - l), ?_⟩
  have h_step_40087 : (fun i => (y i : auxDef_5737 s) / (g₀ : auxDef_5737 s)) = x := funext fun i => by
    simp [h_step_20676, hι, div_eq_inv_mul]
  rw [h_step_40087]
  simp only [map_sum, map_mul, map_intCast, map_pow, map_neg, map_one, eq_intCast]
  calc ∑ l : Fin d, (S.left (.inl j) l : auxDef_5737 s) * (-1) ^ (d - (l : ℕ)) *
        MvPolynomial.aeval x (MvPolynomial.esymm (Fin d) ℤ (d - l))
      = ∑ l : Fin d, (S.left (.inl j) l : auxDef_5737 s) * (ι (A l) / (g₀ : auxDef_5737 s)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mul_assoc, ← h_step_52732, h_step_36023]
    _ = (ringHomDef (MvPolynomial.X j) : auxDef_5737 s) := by
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div, h_step_47478, mul_div_cancel_left₀ _ aux_sym_2037]
        rfl

end aux_sym_5167.aux_sym_10678.AuxNs3439
