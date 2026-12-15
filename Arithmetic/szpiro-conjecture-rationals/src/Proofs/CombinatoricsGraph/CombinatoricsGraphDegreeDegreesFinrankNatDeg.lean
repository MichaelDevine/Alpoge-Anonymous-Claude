module
public import Proofs.ArtinGalois.ArtinGaloisNs2960ArtinGaloisNs2150
public import Proofs.CoreArithmetic.ArtinGaloisNs2960PolyNatDeg

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.CombinatoricsGraphDegreesNs2
open Polynomial IntermediateField

section
open Polynomial IntermediateField

section Degrees

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem finrank_nat_deg_le_of_coeff_lem (A : IntermediateField F K) [FiniteDimensional F A] (x : K)
    (p : K[X]) (hp : p.Monic) (hcoeff : ∀ k, p.coeff k ∈ A) (hx : p.eval x = 0) :
    ∃ B : IntermediateField F K, A ≤ B ∧ x ∈ B ∧ FiniteDimensional F B ∧
      Module.finrank F B ≤ Module.finrank F A * p.natDegree := by
  obtain ⟨p', mvpoly_poly_coeff_eq_lem_106, IsPolyCoeffNatDegLePred6, h_step_hyp_18768⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := algebraMap A K) p).2 fun k => ⟨⟨p.coeff k, hcoeff k⟩, rfl⟩) hp
  have hint : IsIntegral A x := ⟨p', h_step_hyp_18768, by rw [← eval_map, mvpoly_poly_coeff_eq_lem_106, hx]⟩
  let E : IntermediateField A K := A⟮x⟯
  have hle : A ≤ E.restrictScalars F := fun a ha => E.algebraMap_mem ⟨a, ha⟩
  have hE : extendScalars hle = E := IntermediateField.ext fun _ => Iff.rfl
  have h1 := finrank_bot_mul_relfinrank hle
  rw [relfinrank_eq_finrank_of_le hle, hE, adjoin.finrank hint] at h1
  have h2 : (minpoly A x).natDegree ≤ p.natDegree := by
    rw [← IsPolyCoeffNatDegLePred6]
    exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero A x h_step_hyp_18768.ne_zero
      (by rw [aeval_def, ← eval_map, mvpoly_poly_coeff_eq_lem_106, hx]))
  have hpos : 0 < Module.finrank F (E.restrictScalars F) := by
    rw [← h1]
    exact Nat.mul_pos Module.finrank_pos (minpoly.natDegree_pos hint)
  refine ⟨E.restrictScalars F, hle, mem_adjoin_simple_self A x, Module.finite_of_finrank_pos hpos, ?_⟩
  rw [← h1]
  exact Nat.mul_le_mul_left _ h2

theorem finrank_le_of_coeff_nat_deg_lem_2 (n : ℕ) :
    ∀ (m : ℕ) (A : IntermediateField F K) [FiniteDimensional F A] (x : Fin m → K) (p : Fin m → K[X]),
      (∀ k, (p k).Monic) → (∀ k j, (p k).coeff j ∈ A) → (∀ k, (p k).eval (x k) = 0) →
      (∀ k, (p k).natDegree ≤ n) →
      ∃ B : IntermediateField F K, A ≤ B ∧ (∀ k, x k ∈ B) ∧ FiniteDimensional F B ∧
        Module.finrank F B ≤ Module.finrank F A * n ^ m := by
  intro m
  induction m with
  | zero =>
    intro A _ x p _ _ _ _
    exact ⟨A, le_rfl, fun k => k.elim0, inferInstance, by rw [pow_zero, mul_one]⟩
  | succ m ih =>
    intro A _ x p h_step_hyp_18768 hcoeff witt_subspace_prop_of_mvpoly_poly_lem_138 IsPolyCoeffNatDegLePred6
    obtain ⟨B₁, h_step_hyp_13058, hx₁, h_supp_eq_hyp_34, h_step_hyp_18414⟩ :=
      finrank_nat_deg_le_of_coeff_lem A (x 0) (p 0) (h_step_hyp_18768 0) (hcoeff 0) (witt_subspace_prop_of_mvpoly_poly_lem_138 0)
    obtain ⟨B, h_step_hyp_12808, hx, hfin, hrank⟩ := ih B₁ (fun k => x k.succ) (fun k => p k.succ)
      (fun k => h_step_hyp_18768 _) (fun k j => h_step_hyp_13058 (hcoeff _ j)) (fun k => witt_subspace_prop_of_mvpoly_poly_lem_138 _) fun k => IsPolyCoeffNatDegLePred6 _
    refine ⟨B, h_step_hyp_13058.trans h_step_hyp_12808, Fin.cases (h_step_hyp_12808 hx₁) hx, hfin, hrank.trans ?_⟩
    calc Module.finrank F B₁ * n ^ m ≤ Module.finrank F A * n * n ^ m :=
          Nat.mul_le_mul_right _ (h_step_hyp_18414.trans (Nat.mul_le_mul_left _ (IsPolyCoeffNatDegLePred6 0)))
      _ = Module.finrank F A * n ^ (m + 1) := by ring

end Degrees

theorem prod_mem_lem_270 {R ι : Type} [CommRing R] [IsDomain R] (s : Finset ι) (z : ι → R)
    (g : R) : (∏ i ∈ s, (X - C (z i))).scaleRoots g = ∏ i ∈ s, (X - C (z i * g)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_scaleRoots]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_scaleRoots_of_noZeroDivisors, ih,
      X_sub_C_scaleRoots]

end

def combinatoricsGraphDef_140 (b : ℕ) : ℕ := b ^ (3 * b) + b ^ 2 + 5 * b + 2

def sumDef_484 (G : ℕ → ℕ) (c : ℕ) : ℕ := ∑ k ∈ Finset.range (c + 1), G k

def monoDef_14 (G₁ : ℕ → ℕ) (b : ℕ) : ℕ := sumDef_484 G₁ (combinatoricsGraphDef_140 b) + combinatoricsGraphDef_140 b

theorem mono_le_lem_120 (G : ℕ → ℕ) : Monotone (sumDef_484 G) := fun a c h =>
  Finset.sum_le_sum_of_subset fun k hk =>
    Finset.mem_range.2 ((Finset.mem_range.1 hk).trans_le (Nat.succ_le_succ h))

theorem combinatorics_graph_le_lem_358 (G : ℕ → ℕ) (c : ℕ) : G c ≤ sumDef_484 G c :=
  Finset.single_le_sum (f := G) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ c)

theorem mvpoly_poly_supp_le_lem_40 {σ : Type} (n : ℤ) : mvpolyPolySuppDef_48 (MvPolynomial.C n : MvPolynomial σ ℤ) = n.natAbs := by
  classical
  rw [mvpolyPolySuppDef_48, Finset.sum_eq_single (0 : σ →₀ ℕ)]
  · rw [MvPolynomial.coeff_C, ite_cond_eq_true _ _ (eq_self 0)]
  · intro m _ hm
    rw [MvPolynomial.coeff_C, ite_cond_eq_false _ _ (eq_false (Ne.symm hm))]
    rfl
  · intro h0
    rw [not_not.1 (MvPolynomial.mem_support_iff.not.1 h0)]
    rfl

theorem mvpoly_poly_matrix_le_lem_12 {σ : Type} (j : σ) : mvpolyPolySuppDef_48 (MvPolynomial.X j : MvPolynomial σ ℤ) = 1 := by
  classical
  simp [mvpolyPolySuppDef_48, MvPolynomial.X, MvPolynomial.support_monomial]

section House

variable {s : ℕ} (hH : IsMvpolyPolyLePred26) {X : ℕ} (hX : 2 ≤ X)
include hH hX

theorem mvpoly_poly_eq_lem_16 {a : ℕ} {n : ℤ} (hn : n.natAbs ≤ X ^ a) : PolynomialRingsNs56 X a (n : artinGaloisDef_1112 s) := by
  have h := (hH s X a a 0 0 hX).2.2.2.2.1 (MvPolynomial.C n)
    ⟨by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _, by rw [mvpoly_poly_supp_le_lem_40]; exact hn⟩
  rwa [eq_intCast, map_intCast] at h

theorem mvpoly_poly_tot_deg_le_lem_18 (j : Fin s) : PolynomialRingsNs56 X 1 (artinGaloisDef_46 (MvPolynomial.X j) : artinGaloisDef_1112 s) :=
  (hH s X 1 1 0 0 hX).2.2.2.2.1 _ ⟨(MvPolynomial.totalDegree_X j).le, by
    rw [mvpoly_poly_matrix_le_lem_12, pow_one]; omega⟩

theorem combinatorics_graph_eq_lem_3968 {a c : ℕ} {y : artinGaloisDef_1112 s} (h : PolynomialRingsNs56 X a y) (hac : a ≤ c) : PolynomialRingsNs56 X c y :=
  (hH s X a c y y hX).1 h hac

theorem card_sum_mem_lem_20 {ι : Type} (t : Finset ι) (f : ι → artinGaloisDef_1112 s) {a : ℕ}
    (h : ∀ i ∈ t, PolynomialRingsNs56 X a (f i)) : PolynomialRingsNs56 X (a + t.card) (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using mvpoly_poly_eq_lem_16 (s := s) hH hX (a := a) (n := 0) (by simp)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have h3 := (hH s X a (a + t.card) (f i) (∑ j ∈ t, f j) hX).2.2.1 (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rwa [max_eq_right (Nat.le_add_right a _), add_assoc] at h3

theorem combinatorics_graph_le_lem_846 {a c : ℕ} {y y' : artinGaloisDef_1112 s} (h : PolynomialRingsNs56 X a y) (h' : PolynomialRingsNs56 X c y') :
    PolynomialRingsNs56 X (a + c) (y * y') :=
  (hH s X a c y y' hX).2.2.2.1 h h'

end House

theorem combinatorics_graph_lt_of_poly_coeff_lem {R : Type} [CommRing R] {d : ℕ} (c : Fin d → R) (k : ℕ) :
    (X ^ d + ∑ l : Fin d, C (c l) * X ^ (l : ℕ)).coeff k =
      if h : k < d then c ⟨k, h⟩ else if k = d then 1 else 0 := by
  classical
  rw [coeff_add, coeff_X_pow, finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : k < d
  · rw [dif_pos h, if_neg h.ne, zero_add, Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro l _ hl
      rw [ite_eq_right_iff]
      intro artin_galois_exists_lem_838
      exact absurd (Fin.ext artin_galois_exists_lem_838.symm) hl
    · simp
  · rw [dif_neg h, Finset.sum_eq_zero fun l _ => by
      rw [ite_eq_right_iff]; intro artin_galois_exists_lem_838; exact absurd (artin_galois_exists_lem_838 ▸ l.2) h, add_zero]

theorem nat_deg_sum_eq_lem {R : Type} [CommRing R] [Nontrivial R] {d : ℕ} (c : Fin d → R) :
    (X ^ d + ∑ l : Fin d, C (c l) * X ^ (l : ℕ)).Monic ∧
      (X ^ d + ∑ l : Fin d, C (c l) * X ^ (l : ℕ)).natDegree = d := by
  have h := degree_sum_fin_lt c
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem combinatorics_graph_eq_zero_of_poly_lem {s : ℕ} {p : Polynomial (artinGaloisDef_1112 s)} {z : artinGaloisDef_1112 s} (h : p.IsRoot z) :
    (p.map (algebraMap (artinGaloisDef_1112 s) (artinGaloisDef_666 s))).eval (z : artinGaloisDef_666 s) = 0 := by
  rw [eval_map, show (z : artinGaloisDef_666 s) = algebraMap (artinGaloisDef_1112 s) (artinGaloisDef_666 s) z from rfl, eval₂_at_apply,
    h.eq_zero, map_zero]

theorem prod_prop_lem_30 {R : Type} [CommRing R] {n : ℕ} (y : Fin n → R) (i : Fin n) :
    (∏ j, (X - C (y j))).IsRoot (y i) := by
  rw [IsRoot, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem sum_eq_of_matrix_lem_290 {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι]
    {M : Matrix ι κ ℤ} {N : Matrix κ ι ℤ} (h : M * N = 1) (l m : ι) :
    ∑ o, (M l o : R) * (N o m : R) = if l = m then 1 else 0 := by
  have h' := congrArg (fun P : Matrix ι ι ℤ => ((P l m : ℤ) : R)) h
  simp only [Matrix.mul_apply, Matrix.one_apply, Int.cast_sum, Int.cast_mul] at h'
  rw [h']
  split_ifs <;> simp

section ArtinGaloisNs2124

variable {H b s r d : ℕ} {a : Fin d → ℚ}

def combinatoricsGraphDef_642 (S : MatrixLinearStateNs H b s r a) : Fin s ⊕ Fin r → ℤ := Sum.elim (fun _ => S.scale) fun _ => 1

def mvpolyPolyDef_912 (w : Fin r → artinGaloisDef_1112 s) : Fin s ⊕ Fin r → artinGaloisDef_1112 s :=
  Sum.elim (fun j => artinGaloisDef_46 (MvPolynomial.X j)) w

def sumDef_640 (S : MatrixLinearStateNs H b s r a) (w : Fin r → artinGaloisDef_1112 s) (l : Fin d) : artinGaloisDef_1112 s :=
  ∑ o, ((combinatoricsGraphDef_642 S o * S.right l o : ℤ) : artinGaloisDef_1112 s) * mvpolyPolyDef_912 w o

def polyDef_64 (S : MatrixLinearStateNs H b s r a) (w : Fin r → artinGaloisDef_1112 s) (l : Fin d) : artinGaloisDef_1112 s :=
  ((S.scale ^ (d - 1 - l) : ℤ) : artinGaloisDef_1112 s) * sumDef_640 S w l

def IsMvpolyPolySumEqPred (S : MatrixLinearStateNs H b s r a) (w : Fin r → artinGaloisDef_1112 s) : Polynomial (artinGaloisDef_1112 s) :=
  X ^ d + ∑ l : Fin d, C (polyDef_64 S w l) * X ^ (l : ℕ)

theorem combinatorics_graph_eq_of_mvpoly_poly_lem_26 (S : MatrixLinearStateNs H b s r a) (w : Fin r → artinGaloisDef_1112 s) (χ : artinGaloisDef_1112 s →+* ℂ)
    (hχ : ∀ j, χ (artinGaloisDef_46 (MvPolynomial.X j)) = (S.combinatorics_graph_eq_of_finrank_lem j : ℂ))
    (hw : ∀ i, χ (w i) = algebraMap ℚ ℂ (S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l)) (l : Fin d) :
    χ (sumDef_640 S w l) = S.scale * (a l : ℂ) := by
  have hg : ∀ o, (combinatoricsGraphDef_642 S o : ℂ) * χ (mvpolyPolyDef_912 w o) =
      S.scale * ∑ m, (S.left o m : ℂ) * (a m : ℂ) := by
    rintro (j | i)
    · simp [combinatoricsGraphDef_642, mvpolyPolyDef_912, hχ, MatrixLinearStateNs.combinatorics_graph_eq_of_finrank_lem]
    · simp [combinatoricsGraphDef_642, mvpolyPolyDef_912, hw]
  rw [sumDef_640, map_sum]
  simp_rw [map_mul, map_intCast]
  calc ∑ o, ((combinatoricsGraphDef_642 S o * S.right l o : ℤ) : ℂ) * χ (mvpolyPolyDef_912 w o)
      = ∑ o, (S.right l o : ℂ) * (S.scale * ∑ m, (S.left o m : ℂ) * (a m : ℂ)) := by
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [← hg o]
        push_cast
        ring
    _ = S.scale * ∑ m, (∑ o, (S.right l o : ℂ) * (S.left o m : ℂ)) * (a m : ℂ) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun o _ => by ring
    _ = S.scale * (a l : ℂ) := by
        simp_rw [sum_eq_of_matrix_lem_290 (R := ℂ) S.inv.2.1]
        simp

theorem mvpoly_poly_sum_eq_lem_40 (S : MatrixLinearStateNs H b s r a) (w : Fin r → artinGaloisDef_1112 s) (j : Fin s) :
    ∑ l, (S.left (.inl j) l : artinGaloisDef_1112 s) * sumDef_640 S w l = S.scale * artinGaloisDef_46 (MvPolynomial.X j) := by
  classical
  simp_rw [sumDef_640, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ o, ∑ l, (S.left (.inl j) l : artinGaloisDef_1112 s) * (((combinatoricsGraphDef_642 S o * S.right l o : ℤ) : artinGaloisDef_1112 s) *
        mvpolyPolyDef_912 w o)
      = ∑ o, (combinatoricsGraphDef_642 S o : artinGaloisDef_1112 s) * (∑ l, (S.left (.inl j) l : artinGaloisDef_1112 s) * (S.right l o : artinGaloisDef_1112 s)) *
          mvpolyPolyDef_912 w o := by
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        push_cast
        ring
    _ = S.scale * artinGaloisDef_46 (MvPolynomial.X j) := by
        simp_rw [sum_eq_of_matrix_lem_290 (R := artinGaloisDef_1112 s) S.inv.1]
        simp [combinatoricsGraphDef_642, mvpolyPolyDef_912]

theorem combinatorics_graph_eq_of_mvpoly_poly_lem_4 (S : MatrixLinearStateNs H b s r a) (w : Fin r → artinGaloisDef_1112 s) (χ : artinGaloisDef_1112 s →+* ℂ)
    (hχ : ∀ j, χ (artinGaloisDef_46 (MvPolynomial.X j)) = (S.combinatorics_graph_eq_of_finrank_lem j : ℂ))
    (hw : ∀ i, χ (w i) = algebraMap ℚ ℂ (S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l))
    (p : Polynomial ℚ) (hp : p.Monic) (hpd : p.natDegree = d) (hpa : ∀ l : Fin d, p.coeff l = a l) :
    (IsMvpolyPolySumEqPred S w).map χ = (p.map (algebraMap ℚ ℂ)).scaleRoots (S.scale : ℂ) := by
  have IsPolyCoeffNatDegLePred6 : (p.map (algebraMap ℚ ℂ)).natDegree = d := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, hpd]
  ext k
  rw [coeff_map, IsMvpolyPolySumEqPred, combinatorics_graph_lt_of_poly_coeff_lem, coeff_scaleRoots, IsPolyCoeffNatDegLePred6, coeff_map]
  by_cases hk : k < d
  · rw [dif_pos hk, polyDef_64, map_mul, map_intCast, combinatorics_graph_eq_of_mvpoly_poly_lem_26 S w χ hχ hw,
      hpa ⟨k, hk⟩, show d - k = d - 1 - k + 1 by omega]
    simp only [eq_ratCast]
    push_cast
    ring
  · rw [dif_neg hk]
    by_cases abs_exists_lem_270 : k = d
    · have h1 : p.coeff k = 1 := by rw [abs_exists_lem_270, ← hpd]; exact hp.coeff_natDegree
      rw [ite_cond_eq_true _ _ (eq_true abs_exists_lem_270), h1, abs_exists_lem_270, Nat.sub_self]
      simp
    · rw [ite_cond_eq_false _ _ (eq_false abs_exists_lem_270), map_zero,
        coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k)]
      simp

end ArtinGaloisNs2124

theorem combinatorics_graph_le_lem_622 (b : ℕ) : b ^ (3 * b) ≤ combinatoricsGraphDef_140 b := by
  unfold combinatoricsGraphDef_140
  omega

theorem mvpoly_poly_prod_exists_lem_8 (b : ℕ) : b * b + (4 * b + 1) + 1 ≤ combinatoricsGraphDef_140 b := by
  unfold combinatoricsGraphDef_140
  nlinarith [Nat.zero_le (b ^ (3 * b))]

theorem mvpoly_poly_eq_of_prod_lem {H b s r d : ℕ} {a : Fin d → ℚ} (S : MatrixLinearStateNs H b s r a)
    (w : Fin r → artinGaloisDef_1112 s) (y : Fin d → artinGaloisDef_1112 s) (h_step_hyp_36240 : IsMvpolyPolySumEqPred S w = ∏ i, (X - C (y i))) (j : Fin s) :
    ∃ P : MvPolynomial (Fin d) ℤ, MvPolynomial.aeval (fun i => (y i : artinGaloisDef_666 s) / S.scale) P =
      ((artinGaloisDef_46 (MvPolynomial.X j) : artinGaloisDef_1112 s) : artinGaloisDef_666 s) := by
  classical
  have hinj : Function.Injective (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_666 s)) := by
    rw [IsScalarTower.algebraMap_eq (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) (artinGaloisDef_666 s)]
    exact (algebraMap (artinGaloisDef_1536 s) (artinGaloisDef_666 s)).injective.comp (IsFractionRing.injective _ _)
  have mvpoly_poly_supp_mem_lem_114 : (S.scale : artinGaloisDef_666 s) ≠ 0 := by
    rw [← map_intCast (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_666 s))]
    exact (map_ne_zero_iff _ hinj).2 (Int.cast_ne_zero.2 S.prop_fld_222.1)
  have h_step_hyp_9328 := (nat_deg_sum_eq_lem (polyDef_64 S w)).2
  set xs : Fin d → artinGaloisDef_666 s := fun i => (y i : artinGaloisDef_666 s) / S.scale with hxs
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, (X - C (xs i)) =
      ((IsMvpolyPolySumEqPred S w).map (algebraMap (artinGaloisDef_1112 s) (artinGaloisDef_666 s))).scaleRoots (S.scale : artinGaloisDef_666 s)⁻¹ := by
    rw [h_step_hyp_36240, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    rw [prod_mem_lem_270]
    simp only [hxs, div_eq_mul_inv]
    rfl
  have hnd : ((IsMvpolyPolySumEqPred S w).map (algebraMap (artinGaloisDef_1112 s) (artinGaloisDef_666 s))).natDegree = d := by
    rw [natDegree_map_eq_of_injective (f := algebraMap (artinGaloisDef_1112 s) (artinGaloisDef_666 s)) Subtype.val_injective]
    exact h_step_hyp_9328
  have hcoeff : ∀ l : Fin d, (∏ i, (X - C (xs i))).coeff l =
      algebraMap (artinGaloisDef_1112 s) (artinGaloisDef_666 s) (sumDef_640 S w l) / S.scale := by
    intro l
    rw [mvpoly_poly_tot_deg_le_lem_206, coeff_scaleRoots, hnd, coeff_map, IsMvpolyPolySumEqPred, combinatorics_graph_lt_of_poly_coeff_lem, dif_pos l.2,
      polyDef_64, map_mul, map_intCast, show d - (l : ℕ) = d - 1 - l + 1 by omega]
    push_cast
    rw [inv_pow, pow_succ]
    have hm : (S.scale : artinGaloisDef_666 s) ^ (d - 1 - (l : ℕ)) ≠ 0 := pow_ne_zero _ mvpoly_poly_supp_mem_lem_114
    field_simp
  have h_step_hyp_59586 : ∀ l : Fin d, (∏ i, (X - C (xs i))).coeff l =
      (-1) ^ (d - l) * MvPolynomial.aeval xs (MvPolynomial.esymm (Fin d) ℤ (d - l)) := by
    intro l
    have h1 : ∏ i, (X - C (xs i)) = ((Finset.univ.val.map xs).map fun t => X - C t).prod := by
      rw [Multiset.map_map]
      rfl
    have hcard : Multiset.card (Finset.univ.val.map xs) = d := by simp
    rw [h1, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact l.2.le), hcard,
      MvPolynomial.aeval_esymm_eq_multiset_esymm]
  refine ⟨∑ l : Fin d, MvPolynomial.C (S.left (.inl j) l) *
    ((-1) ^ (d - l) * MvPolynomial.esymm (Fin d) ℤ (d - l)), ?_⟩
  rw [map_sum]
  calc ∑ l, MvPolynomial.aeval xs (MvPolynomial.C (S.left (.inl j) l) *
        ((-1) ^ (d - l) * MvPolynomial.esymm (Fin d) ℤ (d - l)))
      = ∑ l, (S.left (.inl j) l : artinGaloisDef_666 s) *
          (algebraMap (artinGaloisDef_1112 s) (artinGaloisDef_666 s) (sumDef_640 S w l) / S.scale) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, MvPolynomial.aeval_C, map_mul, map_pow, map_neg, map_one, ← h_step_hyp_59586, hcoeff,
          eq_intCast]
    _ = algebraMap (artinGaloisDef_1112 s) (artinGaloisDef_666 s) (∑ l, (S.left (.inl j) l : artinGaloisDef_1112 s) * sumDef_640 S w l) /
          S.scale := by
        rw [map_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, map_intCast, mul_div_assoc]
    _ = ((artinGaloisDef_46 (MvPolynomial.X j) : artinGaloisDef_1112 s) : artinGaloisDef_666 s) := by
        rw [mvpoly_poly_sum_eq_lem_40, map_mul, map_intCast]
        field_simp
        rfl

theorem combinatorics_graph_prop_of_mono_lem_2 (h_le_hyp_1434 : PolyFinrankProdStruct2) (h_step_hyp_29500 : CombinatoricsGraphNs1104) (hH : IsMvpolyPolyLePred26)
    (hR : IsPolyCoeffLePred) (hRs : IsPolyProdExistsPred2) {G₁ : ℕ → ℕ}
    (h_ne_zero_hyp_1314 : ∀ G, Monotone G → (∀ b, G₁ b ≤ G b) → IsFinrankNatDegExistsPred G) {G : ℕ → ℕ}
    (hG : ∀ b, monoDef_14 G₁ b ≤ G b) : IsFinrankLePred54 G := by
  intro N b s r d F _ _ x₀ S σ hd hsr core_arithmetic_exists_lem_828 hN hdb
  classical
  have h_le_hyp_11880 : 1 ≤ N ^ b := Nat.one_le_pow _ _ (by omega)
  have hb : 1 ≤ b := core_arithmetic_exists_lem_828.trans_le hdb
  have hbG : combinatoricsGraphDef_140 b ≤ G b := (Nat.le_add_left _ _).trans (hG b)
  obtain ⟨χ, hχ⟩ := h_step_hyp_29500 s fun j => ((S.combinatorics_graph_eq_of_finrank_lem j : ℚ) : ℂ)
  have h_mem_hyp_2666 : χ.comp artinGaloisDef_46 = (algebraMap ℚ ℂ).comp
      (MvPolynomial.aeval fun j => ∑ l, (S.left (.inl j) l : ℚ) * coeffDef_90 d x₀ l).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun j => ?_)
    · simp only [RingHom.comp_apply, eq_intCast MvPolynomial.C n, map_intCast]
    · rw [RingHom.comp_apply, hχ j, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, eq_ratCast]
      rfl
  have hw : ∀ i : Fin r, ∃ w : artinGaloisDef_1112 s, ((S.eqn i).map artinGaloisDef_46).IsRoot w ∧
      χ w = algebraMap ℚ ℂ (S.scale * ∑ l, (S.left (.inr i) l : ℚ) * coeffDef_90 d x₀ l) := by
    intro i
    refine nat_deg_eq_lem_72 s _ χ _ ((S.prop_fld_488 i).1.map _) ?_
    rw [IsRoot, Polynomial.map_map, eval_map, h_mem_hyp_2666, ← hom_eval₂, (S.prop_fld_488 i).2.2, map_zero]
  choose w h_step_hyp_22404 h_step_hyp_21534 using hw
  have hwH : ∀ i, PolynomialRingsNs56 N (b + 1) (w i) := fun i =>
    hR N b s _ (w i) hN ((S.prop_fld_488 i).1.map _)
      (fun k => by rw [coeff_map]; exact (hH s N b b 0 0 hN).2.2.2.2.1 _ ((S.prop_fld_488 i).2.1.2 k))
      (h_step_hyp_22404 i)
  obtain ⟨hqm, h_step_hyp_9328⟩ : (IsMvpolyPolySumEqPred S w).Monic ∧ (IsMvpolyPolySumEqPred S w).natDegree = d :=
    nat_deg_sum_eq_lem (polyDef_64 S w)
  have mvpoly_poly_coeff_eq_lem_106 : (IsMvpolyPolySumEqPred S w).map χ = ∏ i, (X - C ((S.scale : ℂ) * σ i x₀)) := by
    rw [combinatorics_graph_eq_of_mvpoly_poly_lem_4 S w χ hχ h_step_hyp_21534 _ (LinearMap.charpoly_monic _)
      (by rw [LinearMap.charpoly_natDegree, hd]) (fun l => rfl), h_le_hyp_1434 F σ x₀ hd,
      prod_mem_lem_270]
    exact Finset.prod_congr rfl fun i _ => by rw [mul_comm]
  obtain ⟨y, h_step_hyp_36240, h_step_hyp_3004⟩ := hRs s d (IsMvpolyPolySumEqPred S w) χ (fun i => S.scale * σ i x₀) hqm mvpoly_poly_coeff_eq_lem_106
  have h_le_hyp_6738 : ∀ o, PolynomialRingsNs56 N (b + 1) (mvpolyPolyDef_912 w o) := by
    rintro (j | i)
    · exact combinatorics_graph_eq_lem_3968 hH hN (mvpoly_poly_tot_deg_le_lem_18 hH hN j) (by omega)
    · exact hwH i
  have hwt : ∀ o l, (combinatoricsGraphDef_642 S o * S.right l o).natAbs ≤ N ^ (2 * b) := by
    intro o l
    rw [Int.natAbs_mul, two_mul, pow_add]
    refine Nat.mul_le_mul ?_ (S.inv.2.2.2 l o)
    rcases o with j | i
    · simpa [combinatoricsGraphDef_642] using S.prop_fld_222.2
    · simpa [combinatoricsGraphDef_642] using h_le_hyp_11880
  have h_le_hyp_11060 : ∀ l, PolynomialRingsNs56 N (3 * b + 1 + d) (sumDef_640 S w l) := by
    intro l
    have h := card_sum_mem_lem_20 hH hN Finset.univ
      (fun o => ((combinatoricsGraphDef_642 S o * S.right l o : ℤ) : artinGaloisDef_1112 s) * mvpolyPolyDef_912 w o) (a := 2 * b + (b + 1))
      fun o _ => combinatorics_graph_le_lem_846 hH hN (mvpoly_poly_eq_lem_16 hH hN (hwt o l)) (h_le_hyp_6738 o)
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hsr] at h
    exact combinatorics_graph_eq_lem_3968 hH hN h (by omega)
  have h_ne_zero_hyp_4 : ∀ l, PolynomialRingsNs56 N (b * b + (4 * b + 1)) (polyDef_64 S w l) := by
    intro l
    refine combinatorics_graph_le_lem_846 hH hN (mvpoly_poly_eq_lem_16 hH hN ?_) (combinatorics_graph_eq_lem_3968 hH hN (h_le_hyp_11060 l) (by omega))
    rw [Int.natAbs_pow]
    calc S.scale.natAbs ^ (d - 1 - (l : ℕ)) ≤ (N ^ b) ^ (d - 1 - (l : ℕ)) :=
          Nat.pow_le_pow_left S.prop_fld_222.2 _
      _ ≤ (N ^ b) ^ b := Nat.pow_le_pow_right h_le_hyp_11880 (by omega)
      _ = N ^ (b * b) := by rw [← pow_mul]
  have h_step_hyp_38730 : ∀ k, PolynomialRingsNs56 N (b * b + (4 * b + 1)) ((IsMvpolyPolySumEqPred S w).coeff k) := by
    intro k
    rw [IsMvpolyPolySumEqPred, combinatorics_graph_lt_of_poly_coeff_lem]
    split_ifs
    · exact h_ne_zero_hyp_4 _
    · simpa using mvpoly_poly_eq_lem_16 hH hN (s := s) (a := b * b + (4 * b + 1)) (n := 1)
        (by simpa using Nat.one_le_pow _ _ (by omega))
    · simpa using mvpoly_poly_eq_lem_16 hH hN (s := s) (a := b * b + (4 * b + 1)) (n := 0) (by simp)
  have h_eq_hyp_1518 : ∀ i, PolynomialRingsNs56 N (b * b + (4 * b + 1) + 1) (y i) := fun i =>
    hR N _ s _ (y i) hN hqm h_step_hyp_38730 (by rw [h_step_hyp_36240]; exact prod_prop_lem_30 y i)
  have core_arithmetic_le_lem_1142 : d.factorial ≠ 0 := Nat.factorial_ne_zero d
  obtain ⟨ζ, h_step_hyp_36024, h_step_hyp_6234⟩ := nat_deg_eq_lem_72 s (X ^ d.factorial - C 1 : Polynomial (artinGaloisDef_1112 s)) χ
    (Complex.exp (2 * Real.pi * Complex.I / d.factorial)) (monic_X_pow_sub_C 1 core_arithmetic_le_lem_1142) (by
      rw [IsRoot, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_one, eval_sub, eval_pow,
        eval_X, eval_C, (Complex.isPrimitiveRoot_exp _ core_arithmetic_le_lem_1142).pow_eq_one, sub_self])
  have h_step_hyp_33796 : ζ ^ d.factorial = 1 := by
    have h := h_step_hyp_36024
    rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C] at h
    exact sub_eq_zero.1 h
  have matrix_linear_le_lem_662 : ∀ n : ℤ, n.natAbs ≤ 1 → PolynomialRingsNs56 N 0 (n : artinGaloisDef_1112 s) := fun n hn =>
    mvpoly_poly_eq_lem_16 hH hN (by simpa using hn)
  have h_step_hyp_8808 : PolynomialRingsNs56 N 1 ζ := hR N 0 s _ ζ hN (monic_X_pow_sub_C 1 core_arithmetic_le_lem_1142) (fun k => by
      rw [coeff_sub, coeff_X_pow, coeff_C]
      split_ifs
      all_goals first
        | simpa using matrix_linear_le_lem_662 0 (by simp)
        | simpa using matrix_linear_le_lem_662 1 (by simp)
        | simpa using matrix_linear_le_lem_662 (-1) (by simp)) h_step_hyp_36024
  obtain ⟨A₁, -, h_step_hyp_32762, h_supp_eq_hyp_34, h_step_hyp_18414⟩ := finrank_le_of_coeff_nat_deg_lem_2 b r
    (⊥ : IntermediateField (artinGaloisDef_1536 s) (artinGaloisDef_666 s)) (fun i => (w i : artinGaloisDef_666 s))
    (fun i => (S.eqn i).map (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_666 s))) (fun i => (S.prop_fld_488 i).1.map _)
    (fun i k => by
      rw [coeff_map, IsScalarTower.algebraMap_apply (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) (artinGaloisDef_666 s)]
      exact IntermediateField.algebraMap_mem _ _)
    (fun i => by
      rw [IsScalarTower.algebraMap_eq (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s) (artinGaloisDef_666 s), ← Polynomial.map_map]
      exact combinatorics_graph_eq_zero_of_poly_lem (h_step_hyp_22404 i))
    (fun i => natDegree_map_le.trans (S.prop_fld_488 i).2.1.1)
  haveI := h_supp_eq_hyp_34
  obtain ⟨A₂, h_step_hyp_51654, h_step_hyp_38596, h_eq_hyp_6878, h_step_hyp_52104⟩ := finrank_nat_deg_le_of_coeff_lem A₁ (ζ : artinGaloisDef_666 s)
    (X ^ d.factorial - C 1) (monic_X_pow_sub_C 1 core_arithmetic_le_lem_1142)
    (fun k => by
      rw [coeff_sub, coeff_X_pow, coeff_C]
      exact A₁.sub_mem (by split_ifs <;> simp) (by split_ifs <;> simp))
    (by
      have h := congrArg Subtype.val h_step_hyp_33796
      push_cast at h
      rw [eval_sub, eval_pow, eval_X, eval_C, h, sub_self])
  haveI := h_eq_hyp_6878
  have hT : ∀ P : mvpolyPolyDef_380 s, ((artinGaloisDef_46 P : artinGaloisDef_1112 s) : artinGaloisDef_666 s) =
      algebraMap (artinGaloisDef_1536 s) (artinGaloisDef_666 s) (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) P) := fun P =>
    (IsScalarTower.algebraMap_apply (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s) (artinGaloisDef_666 s) P).symm.trans
      (IsScalarTower.algebraMap_apply (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) (artinGaloisDef_666 s) P)
  have h_step_hyp_5992 : ∀ o, (mvpolyPolyDef_912 w o : artinGaloisDef_666 s) ∈ A₂ := by
    rintro (j | i)
    · show ((artinGaloisDef_46 (MvPolynomial.X j) : artinGaloisDef_1112 s) : artinGaloisDef_666 s) ∈ A₂
      rw [hT]
      exact A₂.algebraMap_mem _
    · exact h_step_hyp_51654 (h_step_hyp_32762 i)
  have h_step_hyp_13160 : ∀ k, ((IsMvpolyPolySumEqPred S w).map (algebraMap (artinGaloisDef_1112 s) (artinGaloisDef_666 s))).coeff k ∈ A₂ := by
    intro k
    rw [coeff_map, IsMvpolyPolySumEqPred, combinatorics_graph_lt_of_poly_coeff_lem]
    split_ifs
    · rw [polyDef_64, sumDef_640, map_mul, map_intCast, map_sum]
      refine A₂.mul_mem (intCast_mem A₂ _) (A₂.sum_mem fun o _ => ?_)
      rw [map_mul, map_intCast]
      exact A₂.mul_mem (intCast_mem A₂ _) (h_step_hyp_5992 o)
    · rw [map_one]
      exact A₂.one_mem
    · rw [map_zero]
      exact A₂.zero_mem
  obtain ⟨A₃, h_step_hyp_48192, h_step_hyp_55112, h_step_hyp_30794, h_step_hyp_43598⟩ := finrank_le_of_coeff_nat_deg_lem_2 d d A₂
    (fun i => (y i : artinGaloisDef_666 s)) (fun _ => (IsMvpolyPolySumEqPred S w).map (algebraMap (artinGaloisDef_1112 s) (artinGaloisDef_666 s)))
    (fun _ => hqm.map _) (fun _ => h_step_hyp_13160)
    (fun i => combinatorics_graph_eq_zero_of_poly_lem (by rw [h_step_hyp_36240]; exact prod_prop_lem_30 y i))
    (fun _ => natDegree_map_le.trans h_step_hyp_9328.le)
  have h_card_le_hyp_212 : Module.finrank (artinGaloisDef_1536 s) A₃ ≤ b ^ (3 * b) := by
    rw [IntermediateField.finrank_bot, one_mul] at h_step_hyp_18414
    rw [natDegree_X_pow_sub_C] at h_step_hyp_52104
    calc Module.finrank (artinGaloisDef_1536 s) A₃ ≤ b ^ r * d.factorial * d ^ d :=
          h_step_hyp_43598.trans (Nat.mul_le_mul_right _ (h_step_hyp_52104.trans (Nat.mul_le_mul_right _ h_step_hyp_18414)))
      _ ≤ b ^ b * b ^ b * b ^ b := by
          refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right hb (by omega)) ?_) ?_
          · exact (Nat.factorial_le_pow d).trans
              ((Nat.pow_le_pow_left hdb d).trans (Nat.pow_le_pow_right hb hdb))
          · exact (Nat.pow_le_pow_left hdb d).trans (Nat.pow_le_pow_right hb hdb)
      _ = b ^ (3 * b) := by ring
  let g : Fin (d + 1) → artinGaloisDef_1112 s := Fin.cases ζ y
  have h_step_hyp_53088 : ∀ k, (g k : artinGaloisDef_666 s) ∈ A₃ := by
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · exact h_step_hyp_48192 h_step_hyp_38596
    · exact h_step_hyp_55112 i
  have hadj : Module.finrank (artinGaloisDef_1536 s) (adjoin (artinGaloisDef_1536 s) (Set.range fun k => (g k : artinGaloisDef_666 s))) ≤
      combinatoricsGraphDef_140 b := by
    haveI := h_step_hyp_30794
    refine (IntermediateField.finrank_le_of_le_right (adjoin_le_iff.2 ?_)).trans
      (h_card_le_hyp_212.trans (combinatorics_graph_le_lem_622 b))
    rintro _ ⟨k, rfl⟩
    exact h_step_hyp_53088 k
  have h_step_hyp_6934 : ∀ k, PolynomialRingsNs56 N (combinatoricsGraphDef_140 b) (g k) := by
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · exact combinatorics_graph_eq_lem_3968 hH hN h_step_hyp_8808 (by have := mvpoly_poly_prod_exists_lem_8 b; omega)
    · exact combinatorics_graph_eq_lem_3968 hH hN (h_eq_hyp_1518 i) (mvpoly_poly_prod_exists_lem_8 b)
  obtain ⟨Θ, h_step_hyp_43702, h_step_hyp_46876, h_step_hyp_32696⟩ := h_ne_zero_hyp_1314 (sumDef_484 G₁) (mono_le_lem_120 G₁)
    (combinatorics_graph_le_lem_358 G₁) N (combinatoricsGraphDef_140 b) s (d + 1) g hN
    (by have := mvpoly_poly_prod_exists_lem_8 b; nlinarith) h_step_hyp_6934 hadj
  refine ⟨{ Θ := Θ
            hΘ := ⟨combinatorics_graph_eq_lem_3968 hH hN h_step_hyp_43702 ((Nat.le_add_right _ _).trans (hG b)), h_step_hyp_46876.trans hbG⟩
            χ := χ
            hχ := hχ
            g₀ := S.scale
            hg := ⟨S.prop_fld_222.1, S.prop_fld_222.2.trans (Nat.pow_le_pow_right (by omega)
              ((by have := mvpoly_poly_prod_exists_lem_8 b; nlinarith : b ≤ combinatoricsGraphDef_140 b).trans hbG))⟩
            y := y
            hy := fun i => ⟨h_step_hyp_32696 i.succ, combinatorics_graph_eq_lem_3968 hH hN (h_eq_hyp_1518 i) ((mvpoly_poly_prod_exists_lem_8 b).trans hbG),
              h_step_hyp_3004 i⟩
            ζ := ζ
            hζ := ⟨h_step_hyp_32696 0, h_step_hyp_33796, by rw [h_step_hyp_6234]; exact Complex.isPrimitiveRoot_exp _ core_arithmetic_le_lem_1142⟩
            coords := mvpoly_poly_eq_of_prod_lem S w y h_step_hyp_36240 }⟩

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.CombinatoricsGraphDegreesNs2
