module
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldDefs
public import Proofs.Polynomial.PolyRingHomAlgHomEq3

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472.IntermediateFieldMvpolyNs51
open Polynomial IntermediateField

section
open Polynomial IntermediateField

section Degrees

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem intermediate_field_poly_le_of_coeff_lem (A : IntermediateField F K) [FiniteDimensional F A] (x : K)
    (p : K[X]) (hp : p.Monic) (hcoeff : ∀ k, p.coeff k ∈ A) (hx : p.eval x = 0) :
    ∃ B : IntermediateField F K, A ≤ B ∧ x ∈ B ∧ FiniteDimensional F B ∧
      Module.finrank F B ≤ Module.finrank F A * p.natDegree := by
  obtain ⟨p', aux_sym_5060, aux_sym_8921, h_step_16576⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := algebraMap A K) p).2 fun k => ⟨⟨p.coeff k, hcoeff k⟩, rfl⟩) hp
  have hint : IsIntegral A x := ⟨p', h_step_16576, by rw [← eval_map, aux_sym_5060, hx]⟩
  let E : IntermediateField A K := A⟮x⟯
  have hle : A ≤ E.restrictScalars F := fun a ha => E.algebraMap_mem ⟨a, ha⟩
  have hE : extendScalars hle = E := IntermediateField.ext fun _ => Iff.rfl
  have h1 := finrank_bot_mul_relfinrank hle
  rw [relfinrank_eq_finrank_of_le hle, hE, adjoin.finrank hint] at h1
  have h2 : (minpoly A x).natDegree ≤ p.natDegree := by
    rw [← aux_sym_8921]
    exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero A x h_step_16576.ne_zero
      (by rw [aeval_def, ← eval_map, aux_sym_5060, hx]))
  have hpos : 0 < Module.finrank F (E.restrictScalars F) := by
    rw [← h1]
    exact Nat.mul_pos Module.finrank_pos (minpoly.natDegree_pos hint)
  refine ⟨E.restrictScalars F, hle, mem_adjoin_simple_self A x, Module.finite_of_finrank_pos hpos, ?_⟩
  rw [← h1]
  exact Nat.mul_le_mul_left _ h2

theorem intermediate_field_poly_eq_zero_lem (n : ℕ) :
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
    intro A _ x p h_step_16576 hcoeff aux_sym_5102 aux_sym_8921
    obtain ⟨B₁, h_step_11513, hx₁, h_step_31306, h_step_16270⟩ :=
      intermediate_field_poly_le_of_coeff_lem A (x 0) (p 0) (h_step_16576 0) (hcoeff 0) (aux_sym_5102 0)
    obtain ⟨B, h_step_11314, hx, hfin, hrank⟩ := ih B₁ (fun k => x k.succ) (fun k => p k.succ)
      (fun k => h_step_16576 _) (fun k j => h_step_11513 (hcoeff _ j)) (fun k => aux_sym_5102 _) fun k => aux_sym_8921 _
    refine ⟨B, h_step_11513.trans h_step_11314, Fin.cases (h_step_11314 hx₁) hx, hfin, hrank.trans ?_⟩
    calc Module.finrank F B₁ * n ^ m ≤ Module.finrank F A * n * n ^ m :=
          Nat.mul_le_mul_right _ (h_step_16270.trans (Nat.mul_le_mul_left _ (aux_sym_8921 0)))
      _ = Module.finrank F A * n ^ (m + 1) := by ring

end Degrees

theorem prod_eq_of_finset_lem_20 {R ι : Type} [CommRing R] [IsDomain R] (s : Finset ι) (z : ι → R)
    (g : R) : (∏ i ∈ s, (X - C (z i))).scaleRoots g = ∏ i ∈ s, (X - C (z i * g)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_scaleRoots]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_scaleRoots_of_noZeroDivisors, ih,
      X_sub_C_scaleRoots]

end

def auxDef_1975 (b : ℕ) : ℕ := b ^ (3 * b) + b ^ 2 + 5 * b + 2

def finsetSumDef_111 (G : ℕ → ℕ) (c : ℕ) : ℕ := ∑ k ∈ Finset.range (c + 1), G k

def auxDef_10407 (G₁ : ℕ → ℕ) (b : ℕ) : ℕ := finsetSumDef_111 G₁ (auxDef_1975 b) + auxDef_1975 b

theorem aux_mono_lem_147 (G : ℕ → ℕ) : Monotone (finsetSumDef_111 G) := fun a c h =>
  Finset.sum_le_sum_of_subset fun k hk =>
    Finset.mem_range.2 ((Finset.mem_range.1 hk).trans_le (Nat.succ_le_succ h))

theorem aux_le_lem_1196 (G : ℕ → ℕ) (c : ℕ) : G c ≤ finsetSumDef_111 G c :=
  Finset.single_le_sum (f := G) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ c)

theorem mvpoly_lem_55 {σ : Type} (n : ℤ) : mvpolyCoeffSumDef_18 (MvPolynomial.C n : MvPolynomial σ ℤ) = n.natAbs := by
  classical
  rw [mvpolyCoeffSumDef_18, Finset.sum_eq_single (0 : σ →₀ ℕ)]
  · rw [MvPolynomial.coeff_C, ite_cond_eq_true _ _ (eq_self 0)]
  · intro m _ hm
    rw [MvPolynomial.coeff_C, ite_cond_eq_false _ _ (eq_false (Ne.symm hm))]
    rfl
  · intro h0
    rw [not_not.1 (MvPolynomial.mem_support_iff.not.1 h0)]
    rfl

theorem mvpoly_eq_lem_168 {σ : Type} (j : σ) : mvpolyCoeffSumDef_18 (MvPolynomial.X j : MvPolynomial σ ℤ) = 1 := by
  classical
  simp [mvpolyCoeffSumDef_18, MvPolynomial.X, MvPolynomial.support_monomial]

section House

variable {s : ℕ} (hH : auxDef_4380) {X : ℕ} (hX : 2 ≤ X)
include hH hX

theorem aux_lem_342 {a : ℕ} {n : ℤ} (hn : n.natAbs ≤ X ^ a) : AuxNs211 X a (n : auxDef_9537 s) := by
  have h := (hH s X a a 0 0 hX).2.2.2.2.1 (MvPolynomial.C n)
    ⟨by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _, by rw [mvpoly_lem_55]; exact hn⟩
  rwa [eq_intCast, map_intCast] at h

theorem mvpoly_lem_13 (j : Fin s) : AuxNs211 X 1 (ringHomDef (MvPolynomial.X j) : auxDef_9537 s) :=
  (hH s X 1 1 0 0 hX).2.2.2.2.1 _ ⟨(MvPolynomial.totalDegree_X j).le, by
    rw [mvpoly_eq_lem_168, pow_one]; omega⟩

theorem aux_lem_21221 {a c : ℕ} {y : auxDef_9537 s} (h : AuxNs211 X a y) (hac : a ≤ c) : AuxNs211 X c y :=
  (hH s X a c y y hX).1 h hac

theorem card_sum_mem_of_finset_lem_5 {ι : Type} (t : Finset ι) (f : ι → auxDef_9537 s) {a : ℕ}
    (h : ∀ i ∈ t, AuxNs211 X a (f i)) : AuxNs211 X (a + t.card) (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using aux_lem_342 (s := s) hH hX (a := a) (n := 0) (by simp)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have h3 := (hH s X a (a + t.card) (f i) (∑ j ∈ t, f j) hX).2.2.1 (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rwa [max_eq_right (Nat.le_add_right a _), add_assoc] at h3

theorem aux_lem_9339 {a c : ℕ} {y y' : auxDef_9537 s} (h : AuxNs211 X a y) (h' : AuxNs211 X c y') :
    AuxNs211 X (a + c) (y * y') :=
  (hH s X a c y y' hX).2.2.2.1 h h'

end House

theorem coeff_sum_lt_lem_2 {R : Type} [CommRing R] {d : ℕ} (c : Fin d → R) (k : ℕ) :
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
      intro aux_sym_8910
      exact absurd (Fin.ext aux_sym_8910.symm) hl
    · simp
  · rw [dif_neg h, Finset.sum_eq_zero fun l _ => by
      rw [ite_eq_right_iff]; intro aux_sym_8910; exact absurd (aux_sym_8910 ▸ l.2) h, add_zero]

theorem poly_sum_eq_lem_2 {R : Type} [CommRing R] [Nontrivial R] {d : ℕ} (c : Fin d → R) :
    (X ^ d + ∑ l : Fin d, C (c l) * X ^ (l : ℕ)).Monic ∧
      (X ^ d + ∑ l : Fin d, C (c l) * X ^ (l : ℕ)).natDegree = d := by
  have h := degree_sum_fin_lt c
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem alg_hom_eval_eq_zero_of_poly_lem {s : ℕ} {p : Polynomial (auxDef_9537 s)} {z : auxDef_9537 s} (h : p.IsRoot z) :
    (p.map (algebraMap (auxDef_9537 s) (auxDef_5737 s))).eval (z : auxDef_5737 s) = 0 := by
  rw [eval_map, show (z : auxDef_5737 s) = algebraMap (auxDef_9537 s) (auxDef_5737 s) z from rfl, eval₂_at_apply,
    h.eq_zero, map_zero]

theorem prod_lem_74 {R : Type} [CommRing R] {n : ℕ} (y : Fin n → R) (i : Fin n) :
    (∏ j, (X - C (y j))).IsRoot (y i) := by
  rw [IsRoot, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem sum_eq_of_matrix_lem_71 {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι]
    {M : Matrix ι κ ℤ} {N : Matrix κ ι ℤ} (h : M * N = 1) (l m : ι) :
    ∑ o, (M l o : R) * (N o m : R) = if l = m then 1 else 0 := by
  have h' := congrArg (fun P : Matrix ι ι ℤ => ((P l m : ℤ) : R)) h
  simp only [Matrix.mul_apply, Matrix.one_apply, Int.cast_sum, Int.cast_mul] at h'
  rw [h']
  split_ifs <;> simp

section AuxNs4599

variable {H b s r d : ℕ} {a : Fin d → ℚ}

def auxDef_13095 (S : AuxNs343 H b s r a) : Fin s ⊕ Fin r → ℤ := Sum.elim (fun _ => S.scale) fun _ => 1

def mvpolyDef_218 (w : Fin r → auxDef_9537 s) : Fin s ⊕ Fin r → auxDef_9537 s :=
  Sum.elim (fun j => ringHomDef (MvPolynomial.X j)) w

def sumDef_239 (S : AuxNs343 H b s r a) (w : Fin r → auxDef_9537 s) (l : Fin d) : auxDef_9537 s :=
  ∑ o, ((auxDef_13095 S o * S.right l o : ℤ) : auxDef_9537 s) * mvpolyDef_218 w o

def auxDef_5679 (S : AuxNs343 H b s r a) (w : Fin r → auxDef_9537 s) (l : Fin d) : auxDef_9537 s :=
  ((S.scale ^ (d - 1 - l) : ℤ) : auxDef_9537 s) * sumDef_239 S w l

def polySumDef_24 (S : AuxNs343 H b s r a) (w : Fin r → auxDef_9537 s) : Polynomial (auxDef_9537 s) :=
  X ^ d + ∑ l : Fin d, C (auxDef_5679 S w l) * X ^ (l : ℕ)

theorem complex_eq_of_mvpoly_ring_hom_lem (S : AuxNs343 H b s r a) (w : Fin r → auxDef_9537 s) (χ : auxDef_9537 s →+* ℂ)
    (hχ : ∀ j, χ (ringHomDef (MvPolynomial.X j)) = (S.aux_sym_313 j : ℂ))
    (hw : ∀ i, χ (w i) = algebraMap ℚ ℂ (S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l)) (l : Fin d) :
    χ (sumDef_239 S w l) = S.scale * (a l : ℂ) := by
  have hg : ∀ o, (auxDef_13095 S o : ℂ) * χ (mvpolyDef_218 w o) =
      S.scale * ∑ m, (S.left o m : ℂ) * (a m : ℂ) := by
    rintro (j | i)
    · simp [auxDef_13095, mvpolyDef_218, hχ, AuxNs343.aux_sym_313]
    · simp [auxDef_13095, mvpolyDef_218, hw]
  rw [sumDef_239, map_sum]
  simp_rw [map_mul, map_intCast]
  calc ∑ o, ((auxDef_13095 S o * S.right l o : ℤ) : ℂ) * χ (mvpolyDef_218 w o)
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
        simp_rw [sum_eq_of_matrix_lem_71 (R := ℂ) S.inv.2.1]
        simp

theorem mvpoly_sum_eq_lem_10 (S : AuxNs343 H b s r a) (w : Fin r → auxDef_9537 s) (j : Fin s) :
    ∑ l, (S.left (.inl j) l : auxDef_9537 s) * sumDef_239 S w l = S.scale * ringHomDef (MvPolynomial.X j) := by
  classical
  simp_rw [sumDef_239, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ o, ∑ l, (S.left (.inl j) l : auxDef_9537 s) * (((auxDef_13095 S o * S.right l o : ℤ) : auxDef_9537 s) *
        mvpolyDef_218 w o)
      = ∑ o, (auxDef_13095 S o : auxDef_9537 s) * (∑ l, (S.left (.inl j) l : auxDef_9537 s) * (S.right l o : auxDef_9537 s)) *
          mvpolyDef_218 w o := by
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        push_cast
        ring
    _ = S.scale * ringHomDef (MvPolynomial.X j) := by
        simp_rw [sum_eq_of_matrix_lem_71 (R := auxDef_9537 s) S.inv.1]
        simp [auxDef_13095, mvpolyDef_218]

theorem alg_hom_complex_eq_of_mvpoly_lem (S : AuxNs343 H b s r a) (w : Fin r → auxDef_9537 s) (χ : auxDef_9537 s →+* ℂ)
    (hχ : ∀ j, χ (ringHomDef (MvPolynomial.X j)) = (S.aux_sym_313 j : ℂ))
    (hw : ∀ i, χ (w i) = algebraMap ℚ ℂ (S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l))
    (p : Polynomial ℚ) (hp : p.Monic) (hpd : p.natDegree = d) (hpa : ∀ l : Fin d, p.coeff l = a l) :
    (polySumDef_24 S w).map χ = (p.map (algebraMap ℚ ℂ)).scaleRoots (S.scale : ℂ) := by
  have aux_sym_8921 : (p.map (algebraMap ℚ ℂ)).natDegree = d := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, hpd]
  ext k
  rw [coeff_map, polySumDef_24, coeff_sum_lt_lem_2, coeff_scaleRoots, aux_sym_8921, coeff_map]
  by_cases hk : k < d
  · rw [dif_pos hk, auxDef_5679, map_mul, map_intCast, complex_eq_of_mvpoly_ring_hom_lem S w χ hχ hw,
      hpa ⟨k, hk⟩, show d - k = d - 1 - k + 1 by omega]
    simp only [eq_ratCast]
    push_cast
    ring
  · rw [dif_neg hk]
    by_cases aux_sym_5302 : k = d
    · have h1 : p.coeff k = 1 := by rw [aux_sym_5302, ← hpd]; exact hp.coeff_natDegree
      rw [ite_cond_eq_true _ _ (eq_true aux_sym_5302), h1, aux_sym_5302, Nat.sub_self]
      simp
    · rw [ite_cond_eq_false _ _ (eq_false aux_sym_5302), map_zero,
        coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k)]
      simp

end AuxNs4599

theorem aux_le_lem_2173 (b : ℕ) : b ^ (3 * b) ≤ auxDef_1975 b := by
  unfold auxDef_1975
  omega

theorem aux_le_lem_9330 (b : ℕ) : b * b + (4 * b + 1) + 1 ≤ auxDef_1975 b := by
  unfold auxDef_1975
  nlinarith [Nat.zero_le (b ^ (3 * b))]

theorem mvpoly_aeval_exists_of_prod_lem {H b s r d : ℕ} {a : Fin d → ℚ} (S : AuxNs343 H b s r a)
    (w : Fin r → auxDef_9537 s) (y : Fin d → auxDef_9537 s) (h_step_31961 : polySumDef_24 S w = ∏ i, (X - C (y i))) (j : Fin s) :
    ∃ P : MvPolynomial (Fin d) ℤ, MvPolynomial.aeval (fun i => (y i : auxDef_5737 s) / S.scale) P =
      ((ringHomDef (MvPolynomial.X j) : auxDef_9537 s) : auxDef_5737 s) := by
  classical
  have hinj : Function.Injective (algebraMap (mvpolyDef_89 s) (auxDef_5737 s)) := by
    rw [IsScalarTower.algebraMap_eq (mvpolyDef_89 s) (localizationDef_13 s) (auxDef_5737 s)]
    exact (algebraMap (localizationDef_13 s) (auxDef_5737 s)).injective.comp (IsFractionRing.injective _ _)
  have aux_sym_9897 : (S.scale : auxDef_5737 s) ≠ 0 := by
    rw [← map_intCast (algebraMap (mvpolyDef_89 s) (auxDef_5737 s))]
    exact (map_ne_zero_iff _ hinj).2 (Int.cast_ne_zero.2 S.fld_286.1)
  have h_step_8192 := (poly_sum_eq_lem_2 (auxDef_5679 S w)).2
  set xs : Fin d → auxDef_5737 s := fun i => (y i : auxDef_5737 s) / S.scale with hxs
  have aux_sym_8200 : ∏ i, (X - C (xs i)) =
      ((polySumDef_24 S w).map (algebraMap (auxDef_9537 s) (auxDef_5737 s))).scaleRoots (S.scale : auxDef_5737 s)⁻¹ := by
    rw [h_step_31961, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    rw [prod_eq_of_finset_lem_20]
    simp only [hxs, div_eq_mul_inv]
    rfl
  have hnd : ((polySumDef_24 S w).map (algebraMap (auxDef_9537 s) (auxDef_5737 s))).natDegree = d := by
    rw [natDegree_map_eq_of_injective (f := algebraMap (auxDef_9537 s) (auxDef_5737 s)) Subtype.val_injective]
    exact h_step_8192
  have hcoeff : ∀ l : Fin d, (∏ i, (X - C (xs i))).coeff l =
      algebraMap (auxDef_9537 s) (auxDef_5737 s) (sumDef_239 S w l) / S.scale := by
    intro l
    rw [aux_sym_8200, coeff_scaleRoots, hnd, coeff_map, polySumDef_24, coeff_sum_lt_lem_2, dif_pos l.2,
      auxDef_5679, map_mul, map_intCast, show d - (l : ℕ) = d - 1 - l + 1 by omega]
    push_cast
    rw [inv_pow, pow_succ]
    have hm : (S.scale : auxDef_5737 s) ^ (d - 1 - (l : ℕ)) ≠ 0 := pow_ne_zero _ aux_sym_9897
    field_simp
  have h_step_52732 : ∀ l : Fin d, (∏ i, (X - C (xs i))).coeff l =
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
      = ∑ l, (S.left (.inl j) l : auxDef_5737 s) *
          (algebraMap (auxDef_9537 s) (auxDef_5737 s) (sumDef_239 S w l) / S.scale) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, MvPolynomial.aeval_C, map_mul, map_pow, map_neg, map_one, ← h_step_52732, hcoeff,
          eq_intCast]
    _ = algebraMap (auxDef_9537 s) (auxDef_5737 s) (∑ l, (S.left (.inl j) l : auxDef_9537 s) * sumDef_239 S w l) /
          S.scale := by
        rw [map_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, map_intCast, mul_div_assoc]
    _ = ((ringHomDef (MvPolynomial.X j) : auxDef_9537 s) : auxDef_5737 s) := by
        rw [mvpoly_sum_eq_lem_10, map_mul, map_intCast]
        field_simp
        rfl

theorem aux_lem_10113 (h_step_5293 : numberFieldPolyFinrankDef_59) (h_step_26073 : AuxNs6889) (hH : auxDef_4380)
    (hR : polyCoeffDef_7) (hRs : polyRingHomComplexDef_2) {G₁ : ℕ → ℕ}
    (h_step_36498 : ∀ G, Monotone G → (∀ b, G₁ b ≤ G b) → polyFinrankDef_2 G) {G : ℕ → ℕ}
    (hG : ∀ b, auxDef_10407 G₁ b ≤ G b) : numberFieldFinrankDef_95 G := by
  intro N b s r d F _ _ x₀ S σ hd hsr aux_sym_6653 hN hdb
  classical
  have h_step_42629 : 1 ≤ N ^ b := Nat.one_le_pow _ _ (by omega)
  have hb : 1 ≤ b := aux_sym_6653.trans_le hdb
  have hbG : auxDef_1975 b ≤ G b := (Nat.le_add_left _ _).trans (hG b)
  obtain ⟨χ, hχ⟩ := h_step_26073 s fun j => ((S.aux_sym_313 j : ℚ) : ℂ)
  have h_step_34301 : χ.comp ringHomDef = (algebraMap ℚ ℂ).comp
      (MvPolynomial.aeval fun j => ∑ l, (S.left (.inl j) l : ℚ) * aux_sym_10132 d x₀ l).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun j => ?_)
    · simp only [RingHom.comp_apply, eq_intCast MvPolynomial.C n, map_intCast]
    · rw [RingHom.comp_apply, hχ j, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, eq_ratCast]
      rfl
  have hw : ∀ i : Fin r, ∃ w : auxDef_9537 s, ((S.eqn i).map ringHomDef).IsRoot w ∧
      χ w = algebraMap ℚ ℂ (S.scale * ∑ l, (S.left (.inr i) l : ℚ) * aux_sym_10132 d x₀ l) := by
    intro i
    refine aux_sym_4325 s _ χ _ ((S.poly_fld_5 i).1.map _) ?_
    rw [IsRoot, Polynomial.map_map, eval_map, h_step_34301, ← hom_eval₂, (S.poly_fld_5 i).2.2, map_zero]
  choose w h_step_19805 h_step_19044 using hw
  have hwH : ∀ i, AuxNs211 N (b + 1) (w i) := fun i =>
    hR N b s _ (w i) hN ((S.poly_fld_5 i).1.map _)
      (fun k => by rw [coeff_map]; exact (hH s N b b 0 0 hN).2.2.2.2.1 _ ((S.poly_fld_5 i).2.1.2 k))
      (h_step_19805 i)
  obtain ⟨hqm, h_step_8192⟩ : (polySumDef_24 S w).Monic ∧ (polySumDef_24 S w).natDegree = d :=
    poly_sum_eq_lem_2 (auxDef_5679 S w)
  have aux_sym_5060 : (polySumDef_24 S w).map χ = ∏ i, (X - C ((S.scale : ℂ) * σ i x₀)) := by
    rw [alg_hom_complex_eq_of_mvpoly_lem S w χ hχ h_step_19044 _ (LinearMap.charpoly_monic _)
      (by rw [LinearMap.charpoly_natDegree, hd]) (fun l => rfl), h_step_5293 F σ x₀ hd,
      prod_eq_of_finset_lem_20]
    exact Finset.prod_congr rfl fun i _ => by rw [mul_comm]
  obtain ⟨y, h_step_31961, h_step_2605⟩ := hRs s d (polySumDef_24 S w) χ (fun i => S.scale * σ i x₀) hqm aux_sym_5060
  have h_step_24178 : ∀ o, AuxNs211 N (b + 1) (mvpolyDef_218 w o) := by
    rintro (j | i)
    · exact aux_lem_21221 hH hN (mvpoly_lem_13 hH hN j) (by omega)
    · exact hwH i
  have hwt : ∀ o l, (auxDef_13095 S o * S.right l o).natAbs ≤ N ^ (2 * b) := by
    intro o l
    rw [Int.natAbs_mul, two_mul, pow_add]
    refine Nat.mul_le_mul ?_ (S.inv.2.2.2 l o)
    rcases o with j | i
    · simpa [auxDef_13095] using S.fld_286.2
    · simpa [auxDef_13095] using h_step_42629
  have h_step_39626 : ∀ l, AuxNs211 N (3 * b + 1 + d) (sumDef_239 S w l) := by
    intro l
    have h := card_sum_mem_of_finset_lem_5 hH hN Finset.univ
      (fun o => ((auxDef_13095 S o * S.right l o : ℤ) : auxDef_9537 s) * mvpolyDef_218 w o) (a := 2 * b + (b + 1))
      fun o _ => aux_lem_9339 hH hN (aux_lem_342 hH hN (hwt o l)) (h_step_24178 o)
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hsr] at h
    exact aux_lem_21221 hH hN h (by omega)
  have h_step_370 : ∀ l, AuxNs211 N (b * b + (4 * b + 1)) (auxDef_5679 S w l) := by
    intro l
    refine aux_lem_9339 hH hN (aux_lem_342 hH hN ?_) (aux_lem_21221 hH hN (h_step_39626 l) (by omega))
    rw [Int.natAbs_pow]
    calc S.scale.natAbs ^ (d - 1 - (l : ℕ)) ≤ (N ^ b) ^ (d - 1 - (l : ℕ)) :=
          Nat.pow_le_pow_left S.fld_286.2 _
      _ ≤ (N ^ b) ^ b := Nat.pow_le_pow_right h_step_42629 (by omega)
      _ = N ^ (b * b) := by rw [← pow_mul]
  have h_step_34210 : ∀ k, AuxNs211 N (b * b + (4 * b + 1)) ((polySumDef_24 S w).coeff k) := by
    intro k
    rw [polySumDef_24, coeff_sum_lt_lem_2]
    split_ifs
    · exact h_step_370 _
    · simpa using aux_lem_342 hH hN (s := s) (a := b * b + (4 * b + 1)) (n := 1)
        (by simpa using Nat.one_le_pow _ _ (by omega))
    · simpa using aux_lem_342 hH hN (s := s) (a := b * b + (4 * b + 1)) (n := 0) (by simp)
  have h_step_8828 : ∀ i, AuxNs211 N (b * b + (4 * b + 1) + 1) (y i) := fun i =>
    hR N _ s _ (y i) hN hqm h_step_34210 (by rw [h_step_31961]; exact prod_lem_74 y i)
  have aux_sym_1930 : d.factorial ≠ 0 := Nat.factorial_ne_zero d
  obtain ⟨ζ, h_step_31774, h_step_5435⟩ := aux_sym_4325 s (X ^ d.factorial - C 1 : Polynomial (auxDef_9537 s)) χ
    (Complex.exp (2 * Real.pi * Complex.I / d.factorial)) (monic_X_pow_sub_C 1 aux_sym_1930) (by
      rw [IsRoot, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_one, eval_sub, eval_pow,
        eval_X, eval_C, (Complex.isPrimitiveRoot_exp _ aux_sym_1930).pow_eq_one, sub_self])
  have h_step_29769 : ζ ^ d.factorial = 1 := by
    have h := h_step_31774
    rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C] at h
    exact sub_eq_zero.1 h
  have aux_sym_3145 : ∀ n : ℤ, n.natAbs ≤ 1 → AuxNs211 N 0 (n : auxDef_9537 s) := fun n hn =>
    aux_lem_342 hH hN (by simpa using hn)
  have h_step_7743 : AuxNs211 N 1 ζ := hR N 0 s _ ζ hN (monic_X_pow_sub_C 1 aux_sym_1930) (fun k => by
      rw [coeff_sub, coeff_X_pow, coeff_C]
      split_ifs
      all_goals first
        | simpa using aux_sym_3145 0 (by simp)
        | simpa using aux_sym_3145 1 (by simp)
        | simpa using aux_sym_3145 (-1) (by simp)) h_step_31774
  obtain ⟨A₁, -, h_step_28876, h_step_31306, h_step_16270⟩ := intermediate_field_poly_eq_zero_lem b r
    (⊥ : IntermediateField (localizationDef_13 s) (auxDef_5737 s)) (fun i => (w i : auxDef_5737 s))
    (fun i => (S.eqn i).map (algebraMap (mvpolyDef_89 s) (auxDef_5737 s))) (fun i => (S.poly_fld_5 i).1.map _)
    (fun i k => by
      rw [coeff_map, IsScalarTower.algebraMap_apply (mvpolyDef_89 s) (localizationDef_13 s) (auxDef_5737 s)]
      exact IntermediateField.algebraMap_mem _ _)
    (fun i => by
      rw [IsScalarTower.algebraMap_eq (mvpolyDef_89 s) (auxDef_9537 s) (auxDef_5737 s), ← Polynomial.map_map]
      exact alg_hom_eval_eq_zero_of_poly_lem (h_step_19805 i))
    (fun i => natDegree_map_le.trans (S.poly_fld_5 i).2.1.1)
  haveI := h_step_31306
  obtain ⟨A₂, h_step_45746, h_step_34071, h_step_39470, h_step_46138⟩ := intermediate_field_poly_le_of_coeff_lem A₁ (ζ : auxDef_5737 s)
    (X ^ d.factorial - C 1) (monic_X_pow_sub_C 1 aux_sym_1930)
    (fun k => by
      rw [coeff_sub, coeff_X_pow, coeff_C]
      exact A₁.sub_mem (by split_ifs <;> simp) (by split_ifs <;> simp))
    (by
      have h := congrArg Subtype.val h_step_29769
      push_cast at h
      rw [eval_sub, eval_pow, eval_X, eval_C, h, sub_self])
  haveI := h_step_39470
  have hT : ∀ P : mvpolyDef_89 s, ((ringHomDef P : auxDef_9537 s) : auxDef_5737 s) =
      algebraMap (localizationDef_13 s) (auxDef_5737 s) (algebraMap (mvpolyDef_89 s) (localizationDef_13 s) P) := fun P =>
    (IsScalarTower.algebraMap_apply (mvpolyDef_89 s) (auxDef_9537 s) (auxDef_5737 s) P).symm.trans
      (IsScalarTower.algebraMap_apply (mvpolyDef_89 s) (localizationDef_13 s) (auxDef_5737 s) P)
  have h_step_5240 : ∀ o, (mvpolyDef_218 w o : auxDef_5737 s) ∈ A₂ := by
    rintro (j | i)
    · show ((ringHomDef (MvPolynomial.X j) : auxDef_9537 s) : auxDef_5737 s) ∈ A₂
      rw [hT]
      exact A₂.algebraMap_mem _
    · exact h_step_45746 (h_step_28876 i)
  have h_step_11605 : ∀ k, ((polySumDef_24 S w).map (algebraMap (auxDef_9537 s) (auxDef_5737 s))).coeff k ∈ A₂ := by
    intro k
    rw [coeff_map, polySumDef_24, coeff_sum_lt_lem_2]
    split_ifs
    · rw [auxDef_5679, sumDef_239, map_mul, map_intCast, map_sum]
      refine A₂.mul_mem (intCast_mem A₂ _) (A₂.sum_mem fun o _ => ?_)
      rw [map_mul, map_intCast]
      exact A₂.mul_mem (intCast_mem A₂ _) (h_step_5240 o)
    · rw [map_one]
      exact A₂.one_mem
    · rw [map_zero]
      exact A₂.zero_mem
  obtain ⟨A₃, h_step_42637, h_step_48787, h_step_27183, h_step_38504⟩ := intermediate_field_poly_eq_zero_lem d d A₂
    (fun i => (y i : auxDef_5737 s)) (fun _ => (polySumDef_24 S w).map (algebraMap (auxDef_9537 s) (auxDef_5737 s)))
    (fun _ => hqm.map _) (fun _ => h_step_11605)
    (fun i => alg_hom_eval_eq_zero_of_poly_lem (by rw [h_step_31961]; exact prod_lem_74 y i))
    (fun _ => natDegree_map_le.trans h_step_8192.le)
  have h_step_26588 : Module.finrank (localizationDef_13 s) A₃ ≤ b ^ (3 * b) := by
    rw [IntermediateField.finrank_bot, one_mul] at h_step_16270
    rw [natDegree_X_pow_sub_C] at h_step_46138
    calc Module.finrank (localizationDef_13 s) A₃ ≤ b ^ r * d.factorial * d ^ d :=
          h_step_38504.trans (Nat.mul_le_mul_right _ (h_step_46138.trans (Nat.mul_le_mul_right _ h_step_16270)))
      _ ≤ b ^ b * b ^ b * b ^ b := by
          refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right hb (by omega)) ?_) ?_
          · exact (Nat.factorial_le_pow d).trans
              ((Nat.pow_le_pow_left hdb d).trans (Nat.pow_le_pow_right hb hdb))
          · exact (Nat.pow_le_pow_left hdb d).trans (Nat.pow_le_pow_right hb hdb)
      _ = b ^ (3 * b) := by ring
  let g : Fin (d + 1) → auxDef_9537 s := Fin.cases ζ y
  have h_step_47000 : ∀ k, (g k : auxDef_5737 s) ∈ A₃ := by
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · exact h_step_42637 h_step_34071
    · exact h_step_48787 i
  have hadj : Module.finrank (localizationDef_13 s) (adjoin (localizationDef_13 s) (Set.range fun k => (g k : auxDef_5737 s))) ≤
      auxDef_1975 b := by
    haveI := h_step_27183
    refine (IntermediateField.finrank_le_of_le_right (adjoin_le_iff.2 ?_)).trans
      (h_step_26588.trans (aux_le_lem_2173 b))
    rintro _ ⟨k, rfl⟩
    exact h_step_47000 k
  have h_step_6055 : ∀ k, AuxNs211 N (auxDef_1975 b) (g k) := by
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · exact aux_lem_21221 hH hN h_step_7743 (by have := aux_le_lem_9330 b; omega)
    · exact aux_lem_21221 hH hN (h_step_8828 i) (aux_le_lem_9330 b)
  obtain ⟨Θ, h_step_38606, h_step_41412, h_step_28816⟩ := h_step_36498 (finsetSumDef_111 G₁) (aux_mono_lem_147 G₁)
    (aux_le_lem_1196 G₁) N (auxDef_1975 b) s (d + 1) g hN
    (by have := aux_le_lem_9330 b; nlinarith) h_step_6055 hadj
  refine ⟨{ Θ := Θ
            hΘ := ⟨aux_lem_21221 hH hN h_step_38606 ((Nat.le_add_right _ _).trans (hG b)), h_step_41412.trans hbG⟩
            χ := χ
            hχ := hχ
            g₀ := S.scale
            hg := ⟨S.fld_286.1, S.fld_286.2.trans (Nat.pow_le_pow_right (by omega)
              ((by have := aux_le_lem_9330 b; nlinarith : b ≤ auxDef_1975 b).trans hbG))⟩
            y := y
            hy := fun i => ⟨h_step_28816 i.succ, aux_lem_21221 hH hN (h_step_8828 i) ((aux_le_lem_9330 b).trans hbG),
              h_step_2605 i⟩
            ζ := ζ
            hζ := ⟨h_step_28816 0, h_step_29769, by rw [h_step_5435]; exact Complex.isPrimitiveRoot_exp _ aux_sym_1930⟩
            coords := mvpoly_aeval_exists_of_prod_lem S w y h_step_31961 }⟩

end aux_sym_5167.aux_sym_10678.AuxNs6472.IntermediateFieldMvpolyNs51
