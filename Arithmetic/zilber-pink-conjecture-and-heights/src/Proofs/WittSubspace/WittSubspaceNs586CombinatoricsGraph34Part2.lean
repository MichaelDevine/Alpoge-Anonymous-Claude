module
public import Proofs.ArtinGalois.WittSubspaceNs1048FacComputableAbsExists
public import Proofs.WittSubspace.WittSubspaceNs586SumNeZeroPart2
public import Proofs.MatrixLinear.WittSubspaceNs586ConvexMeasureNs1988Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs586
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {A : Type} [CommRing A]

def combinatoricsGraphDef_34 (l : ι) (k : ℕ) (h : k < dep l) : ConvexMeasureNs106 dep := ⟨(l, k), h⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem coeff_eq_lem_622 (l : ι) {k : ℕ} (h : k < dep l) : (threeSiteGhzOrWittVar p dep A l).coeff k = X (combinatoricsGraphDef_34 l k h) := by
  simp [threeSiteGhzOrWittVar, combinatoricsGraphDef_34, h]

omit [Fintype ι] [DecidableEq ι] in
theorem prod_mem_lem_130 {α : Type} (s : Finset α) {T : α → CoreArithmeticNs16 A dep} (h : ∀ i ∈ s, WittSubspaceFacNs p (T i)) :
    WittSubspaceFacNs p (∏ i ∈ s, T i) := by
  refine ⟨by rw [map_prod]; exact Finset.prod_eq_one fun i hi => (h i hi).zero, fun S _ _ x y => ?_⟩
  rw [map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi => (h i hi).add S x y

omit [Fact p.Prime] in
theorem witt_subspace_eq_of_witt_coeff_lem_6 {n : ℕ} {ξ η : WittVector p A} (h : ∀ k < n, ξ.coeff k = η.coeff k) (ν : A) :
    coeffSumProdDef c n ξ ν = coeffSumProdDef c n η ν := by
  unfold coeffSumProdDef; exact Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.mp hk)]

omit [Fintype ι] [DecidableEq ι] in
private theorem coeff_eq_zero_lem_28 (hp : (p : A) = 0) : (p : CoreArithmeticNs16 A dep) = 0 := by
  simpa only [map_natCast, map_zero] using congrArg (C : A →+* CoreArithmeticNs16 A dep) hp

omit [Fintype ι] [DecidableEq ι] in
theorem coeff_eq_lem_176 (hp : (p : A) = 0) (l : ι) (i : ℕ) {k : ℕ} (hk : k < dep l) :
    (ArtinGaloisNs1088.convexMeasureDef_12 (fun _ => i) (threeSiteGhzOrWittVar p dep A) l).coeff k = X (combinatoricsGraphDef_34 l k hk) ^ p ^ i := by
  simp only [ArtinGaloisNs1088.convexMeasureDef_12]; rw [witt_prop_lem_36 (coeff_eq_zero_lem_28 hp), coeff_eq_lem_622 l hk]

omit [Fintype ι] [DecidableEq ι] in
theorem witt_eq_lem_92 {S : Type} [CommRing S] [Algebra A S] (φ : CoreArithmeticNs16 A dep →ₐ[A] S) (l : ι) (i : ℕ)
    (ν : A) : φ (computable_abs_exists_lem p dep c l i ν) = coeffSumProdDef c (dep l)
      (WittVector.map (φ : CoreArithmeticNs16 A dep →+* S) (ArtinGaloisNs1088.convexMeasureDef_12 (fun _ => i) (threeSiteGhzOrWittVar p dep A) l))
      (algebraMap A S ν) := by
  unfold computable_abs_exists_lem; rw [← algHom_C φ ν]; exact witt_eq_lem_118 c (dep l) (φ : CoreArithmeticNs16 A dep →+* S) _ (C ν)

omit [Fintype ι] [DecidableEq ι] in
theorem witt_eq_lem_82 (hp : (p : A) = 0) (z : ι → ℤ) (l : ι) (i : ℕ) (ν : A) :
    ev A dep (wittDef_82 p A z) (computable_abs_exists_lem p dep c l i ν) = coeffSumProdDef c (dep l) (z l : WittVector p A) ν := by
  rw [witt_eq_lem_92, Algebra.algebraMap_self, RingHom.id_apply]
  refine witt_subspace_eq_of_witt_coeff_lem_6 (fun k hk => ?_) ν
  have hz := congrArg (·.coeff k) (witt_prop_lem_30 (p := p) (S := A) (z l) i)
  simp only [witt_prop_lem_36 hp] at hz
  rwa [WittVector.map_coeff, coeff_eq_lem_176 hp l i hk, RingHom.coe_coe, map_pow, ideal_eq_lem_354]

theorem poly_coeff_eq_of_mvpoly_lem_30 {σ : Type} [DecidableEq σ] (v : σ) (e : ℕ) (Q : MvPolynomial σ A) :
    (aeval (fun u => if u = v then (Polynomial.X : Polynomial A) else 0) Q).coeff e =
      Q.coeff (Finsupp.single v e) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' h h' => simp [h, h']
  | monomial a r =>
    rw [aeval_monomial, coeff_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
    by_cases ha : ∀ u, u ≠ v → a u = 0
    · obtain ⟨n, rfl⟩ : ∃ n, a = Finsupp.single v n := ⟨a v, Finsupp.ext fun u => if hu : u = v
        then by rw [hu, Finsupp.single_eq_same] else by rw [ha u hu, Finsupp.single_eq_of_ne hu]⟩
      rw [Finsupp.prod_single_index (by simp), if_pos rfl, Polynomial.coeff_X_pow]
      simp only [(Finsupp.single_injective v).eq_iff, eq_comm (a := e)]; split_ifs <;> simp
    push_neg at ha; obtain ⟨u, hu, hau⟩ := ha
    have h0 : (a.prod fun w k => (if w = v then (Polynomial.X : Polynomial A) else 0) ^ k) = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hau)
        (by beta_reduce; rw [if_neg hu, zero_pow hau])
    rw [h0, Polynomial.coeff_zero, mul_zero,
      if_neg fun h => hau (by rw [h, Finsupp.single_eq_of_ne hu])]

omit [Fintype ι] in
theorem coeff_eq_lem_490 (hc : WittWittStruct p c) (hp : (p : A) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ)
    (ν : A) : (computable_abs_exists_lem p dep c l i ν).coeff (Finsupp.single (combinatoricsGraphDef_34 l 0 hl) (p ^ i)) = ν := by
  rw [← poly_coeff_eq_of_mvpoly_lem_30, witt_eq_lem_92, coeff_sum_mem_of_witt_lem hc.zero hl]
  · rw [WittVector.map_coeff, coeff_eq_lem_176 hp l i hl, RingHom.coe_coe, map_pow (aeval _),
      aeval_X, if_pos rfl, pow_zero, pow_one, Polynomial.algebraMap_eq, Polynomial.finsetSum_coeff,
      Finset.sum_eq_single 1]
    · rw [hc.one, Nat.cast_one, one_mul, pow_one, mul_comm, Polynomial.coeff_C_mul_X_pow,
        if_pos rfl]
    · refine fun s _ hs => ?_
      rw [mul_pow, ← pow_mul, ← Polynomial.C_pow, mul_comm (Polynomial.X ^ (p ^ i * s)),
        Polynomial.coeff_natCast_mul, Polynomial.coeff_C_mul_X_pow, if_neg fun h => hs ?_, mul_zero]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (witt_prime_ne_zero_lem i))
        (h.symm.trans (mul_one _).symm)
    · simp [Nat.one_lt_pow hl.ne' (Fact.out : p.Prime).one_lt]
  intro k hk; rw [WittVector.map_coeff]
  rcases lt_or_ge k (dep l) with hk' | hk'
  · rw [coeff_eq_lem_176 hp l i hk', RingHom.coe_coe, map_pow (aeval _), aeval_X,
      if_neg fun e => hk (congrArg (fun v : ConvexMeasureNs106 dep => v.1.2) e), zero_pow (witt_prime_ne_zero_lem i)]
  have h0 : (threeSiteGhzOrWittVar p dep A l).coeff k = 0 := by simp [threeSiteGhzOrWittVar, not_lt.2 hk']
  simp only [ArtinGaloisNs1088.convexMeasureDef_12]
  rw [witt_prop_lem_36 (coeff_eq_zero_lem_28 hp), h0, zero_pow (witt_prime_ne_zero_lem i), map_zero]

omit [Fact p.Prime] [Fintype ι] in
theorem witt_subspace_eq_lem_1726 (I J : CombinatoricsGraphNs4 dep) : absDef_436 p (I + J) = absDef_436 p I + absDef_436 p J := funext fun l => by simp [absDef_436]

omit [Fact p.Prime] [Fintype ι] in
theorem witt_subspace_eq_zero_lem_90 : absDef_436 p (0 : CombinatoricsGraphNs4 dep) = 0 := funext fun l => by simp [absDef_436]

omit [Fact p.Prime] [Fintype ι] in
theorem witt_subspace_eq_lem_458 (v : ConvexMeasureNs106 dep) (e : ℕ) :
    absDef_436 p (Finsupp.single v e) = Pi.single v.1.1 (p ^ v.1.2 * e) := by
  ext l; rw [absDef_436, Finsupp.weight_single, smul_eq_mul]
  by_cases h : v.1.1 = l
  · subst h; rw [if_pos rfl, Pi.single_eq_same, mul_comm]
  · rw [if_neg h, mul_zero, Pi.single_eq_of_ne' h]

omit [Fact p.Prime] [Fintype ι] in
theorem witt_subspace_eq_lem_2596 {l : ι} (hl : 0 < dep l) (e : ℕ) :
    absDef_436 p (Finsupp.single (combinatoricsGraphDef_34 l 0 hl) e) = Pi.single l e := by
  rw [witt_subspace_eq_lem_458]; exact congrArg (Pi.single l) (by simp [combinatoricsGraphDef_34])

omit [Fintype ι] in
theorem witt_subspace_ne_zero_lem_152 {I : CombinatoricsGraphNs4 dep} (hI : I ≠ 0) : absDef_436 p I ≠ 0 := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Finsupp.support_nonempty_iff.2 hI; intro h
  have key := congrFun (witt_subspace_eq_lem_1726 (p := p) (Finsupp.single v (I v)) (I.erase v)) v.1.1
  rw [Finsupp.single_add_erase, h, witt_subspace_eq_lem_458, Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at key
  exact Finsupp.mem_support_iff.1 core_arithmetic_eq_lem_15176
    ((mul_eq_zero.1 (add_eq_zero.1 key.symm).1).resolve_left (witt_prime_ne_zero_lem _))

omit [Fintype ι] in
private theorem prime_ne_zero_lem_50 {l : ι} {n : ℕ} (hn : n ≠ 0) : (Pi.single l n : ι → ℕ) ≠ 0 :=
  fun e => hn (by simpa using congrFun e l)

section IsMatrixLinearIffPred80
variable {K W : Type} [CommRing K] [Algebra K A] [AddCommMonoid W] {F : ConvexMeasureNs1988 K A W}
  {R R' : (ι → ℕ) → W → Prop}

omit [Fact p.Prime] [Fintype ι] in
theorem witt_subspace_eq_zero_lem_14 (hR : MatrixLinearStruct30 R) : MatrixLinearStruct30 fun I : CombinatoricsGraphNs4 dep => R (absDef_436 p I) :=
  ⟨by simpa only [witt_subspace_eq_zero_lem_90] using hR.zero,
    fun a b w w' h h' => by simpa only [witt_subspace_eq_lem_1726] using hR.add _ _ _ _ h h'⟩

theorem witt_subspace_prop_lem_744 (hp : (p : A) = 0) (hR : MatrixLinearStruct30 R) {l : ι} {i : ℕ} {ν : A}
    (hν : ν ∈ F.G (R (Pi.single l (p ^ i)))) :
    F.MatrixLinearNs130 (fun I => R (absDef_436 p I)) (computable_abs_exists_lem p dep c l i ν) := by
  intro I
  by_cases h0 : (computable_abs_exists_lem p dep c l i ν).coeff I = 0
  · rw [h0]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := coeff_eq_lem_940 c hp l i ν I h0; show _ ∈ F.G (R (absDef_436 p I))
  rw [hz, hs, mul_comm (p ^ i), ← smul_eq_mul s, Pi.single_smul]
  exact F.witt_subspace_mem_lem_332 (F.witt_subspace_mem_of_witt_lem hR hν s) z

theorem coeff_mem_lem_210 (hc : WittWittStruct p c) (hp : (p : A) = 0) (hR : MatrixLinearStruct30 R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w'))
    {l l' : ι} (hl : 0 < dep l) (i : ℕ) {i' : ℕ} {ν : A}
    (hν : ν ∈ F.G (R (Pi.single l' (p ^ i')))) :
    (computable_abs_exists_lem p dep c l' i' ν).coeff (Finsupp.single (combinatoricsGraphDef_34 l 0 hl) (p ^ i)) -
      (if l' = l ∧ i' = i then ν else 0) ∈ F.G (R' (Pi.single l (p ^ i))) := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rw [coeff_eq_lem_490 hc hp, sub_self]; exact zero_mem _
  rw [sub_zero]
  by_cases h0 : (computable_abs_exists_lem p dep c l' i' ν).coeff (Finsupp.single (combinatoricsGraphDef_34 l 0 hl) (p ^ i)) = 0
  · rw [h0]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := coeff_eq_lem_940 c hp l' i' ν _ h0; rw [witt_subspace_eq_lem_2596] at hs
  have hll : l' = l := by
    by_contra coeff_ne_zero_of_val_lem; have h1 := congrFun hs l
    rw [Pi.single_eq_same, Pi.single_eq_of_ne' coeff_ne_zero_of_val_lem] at h1; exact witt_prime_ne_zero_lem i h1
  subst hll
  have hi : p ^ i = p ^ i' * s := by
    have h1 := congrFun hs l'; rwa [Pi.single_eq_same, Pi.single_eq_same] at h1
  rw [hz]; rcases s with _ | _ | t
  · exact absurd (hi.trans (mul_zero _)) (witt_prime_ne_zero_lem i)
  · exact (h ⟨rfl, (Nat.pow_right_injective (Fact.out : p.Prime).two_le
      (hi.trans (mul_one _))).symm⟩).elim
  have deriv_coeff_nat_deg_le_lem_6 : ν ^ (t + 1) ∈ F.G (R (Pi.single l' (p ^ i' * (t + 1)))) := by
    have h1 := F.witt_subspace_mem_of_witt_lem hR hν (t + 1); rwa [← Pi.single_smul, smul_eq_mul, mul_comm] at h1
  rw [hi, mul_add, mul_one, Pi.single_add, pow_succ]
  exact F.witt_subspace_mem_lem_332 (F.mul (fun w w' => hR' _ _ w w' (prime_ne_zero_lem_50 (mul_ne_zero
    (witt_prime_ne_zero_lem _) t.succ_ne_zero)) (prime_ne_zero_lem_50 (witt_prime_ne_zero_lem _))) deriv_coeff_nat_deg_le_lem_6 hν) z

theorem coeff_sum_prod_mem_lem_8 (hc : WittWittStruct p c) (hp : (p : A) = 0) (hR : MatrixLinearStruct30 R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w'))
    {α : Type} (s : Finset α) {L : α → ι} {e : α → ℕ} {ν : α → A}
    (hν : ∀ a ∈ s, ν a ∈ F.G (R (Pi.single (L a) (p ^ e a))))
    (hn : ∀ a ∈ s, ν a ^ p ^ dep (L a) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ) :
    (∏ a ∈ s, computable_abs_exists_lem p dep c (L a) (e a) (ν a)).coeff (Finsupp.single (combinatoricsGraphDef_34 l 0 hl) (p ^ i)) -
      ∑ a ∈ s, (if L a = l ∧ e a = i then ν a else 0) ∈ F.G (R' (Pi.single l (p ^ i))) := by
  have matrixLinearDef_1242 := Submodule.sum_mem _ fun a (ha : a ∈ s) => coeff_mem_lem_210 hc hp hR hR' hl i (hν a ha)
  rw [Finset.sum_sub_distrib] at matrixLinearDef_1242
  have mvpoly_poly_tot_deg_le_lem_206 := ConvexMeasureNs1988.MatrixLinearNs130.coeff_sum_mem_of_mvpoly_poly_lem_16 (P' := fun I => R' (absDef_436 p I)) (witt_subspace_eq_zero_lem_14 hR)
    (fun _ _ _ _ hI matrix_eq_zero_lem_168 => by rw [witt_subspace_eq_lem_1726]; exact hR' _ _ _ _ (witt_subspace_ne_zero_lem_152 hI) (witt_subspace_ne_zero_lem_152 matrix_eq_zero_lem_168))
    s (fun a ha => witt_subspace_prop_lem_744 (c := c) hp hR (hν a ha))
    (fun a ha => (witt_subspace_prop_lem_122 hc hp _ _ (hn a ha)).zero)
    (I := Finsupp.single (combinatoricsGraphDef_34 l 0 hl) (p ^ i)) (Finsupp.single_ne_zero.2 (witt_prime_ne_zero_lem i))
  rw [witt_subspace_eq_lem_2596] at mvpoly_poly_tot_deg_le_lem_206
  convert add_mem mvpoly_poly_tot_deg_le_lem_206 matrixLinearDef_1242 using 1; ring
end IsMatrixLinearIffPred80

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs586
