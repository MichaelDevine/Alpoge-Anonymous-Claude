module
public import Proofs.WittSubspace.AbelianHeightsSumProdMem
public import Proofs.WittSubspace.PolynomialRingsNs28SubmoduleSumStruct4

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g : ℕ}

abbrev wittSubspaceDef_198 (M : ℕ) (a : CoreArithmeticNs3768 g M) : WittSubspaceStruct322 g :=
  algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (matrixSumMatrixDef_10 M a)

structure PolynomialRingsNs1208 (g M : ℕ) where
  η : Type
  [val_fld_2348 : Fintype η]
  [val_fld_6522 : DecidableEq η]
  wt : η → ℕ
  gen : η → WittSubspaceStruct322 g
  root : η
  polynomial_rings_eq_lem_1064 : gen root = algebraMap ℂ (WittSubspaceStruct322 g) (matrixLinearDef_1310 M)
  prop_fld_2038 : wt root = 0
  prop_fld_2058 : ∀ y, WittSubspaceNs854 (wt y) (gen y)
  prop_fld_2066 : ∀ y, gen y ∈ matrixLinearDef_302 g M
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℤ), q.Monic ∧
    q.eval₂ (eval₂Hom (Int.castRingHom (WittSubspaceStruct322 g)) (wittSubspaceDef_198 M)) (gen y) = 0
  prop_fld_858 : matrixLinearDef_674 g M ≤ Algebra.adjoin ℚ (Set.range (Sum.elim (wittSubspaceDef_198 M) gen))
  normal : IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range (Sum.elim (wittSubspaceDef_198 M) gen)))

attribute [instance] PolynomialRingsNs1208.val_fld_2348 PolynomialRingsNs1208.val_fld_6522

namespace PolynomialRingsNs1208

variable {M : ℕ} (P : PolynomialRingsNs1208 g M)

abbrev WittSubspaceNs16 : Type := CoreArithmeticNs3768 g M ⊕ P.η

def wittSubspaceDef_824 : P.WittSubspaceNs16 → WittSubspaceStruct322 g := Sum.elim (wittSubspaceDef_198 M) P.gen

def mvpolyPolyIdealDef : P.WittSubspaceNs16 → ℕ := Sum.elim (fun _ => 1) P.wt

def mvpolyPolyIdealDef_2 : Ideal (MvPolynomial P.WittSubspaceNs16 ℤ) :=
  RingHom.ker (aeval P.wittSubspaceDef_824 : MvPolynomial P.WittSubspaceNs16 ℤ →ₐ[ℤ] WittSubspaceStruct322 g)

def ring : Subalgebra ℚ (WittSubspaceStruct322 g) := Algebra.adjoin ℚ (Set.range P.wittSubspaceDef_824)

end PolynomialRingsNs1208



private theorem witt_subspace_eq_lem_2872 : WittSubspaceNs1122 0 (1 : combinatoricsGraphDef_64 g) := by
  simpa using matrix_linear_eq_lem_11614 (g := g) 1

private theorem witt_subspace_prop_lem_54 {d : ℕ} {F : combinatoricsGraphDef_64 g} (hF : WittSubspaceNs1122 d F) (n : ℕ) :
    WittSubspaceNs1122 (n * d) (F ^ n) := by
  induction n with
  | zero => simpa using witt_subspace_eq_lem_2872 (g := g)
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hF

private theorem witt_subspace_prop_lem_614 {σ : Type*} {w : σ → ℕ} {v : σ → combinatoricsGraphDef_64 g}
    (core_arithmetic_eq_lem_15176 : ∀ s, WittSubspaceNs1122 (w s) (v s)) (u : σ →₀ ℕ) (c : ℚ) :
    WittSubspaceNs1122 (Finsupp.weight w u) (aeval v (monomial u c)) := by
  classical
  rw [aeval_monomial, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum]
  have h : WittSubspaceNs1122 (∑ i ∈ u.support, u i • w i) (∏ i ∈ u.support, v i ^ u i) := by
    induction u.support using Finset.induction_on with
    | empty => simpa using witt_subspace_eq_lem_2872 (g := g)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact (witt_subspace_prop_lem_54 (core_arithmetic_eq_lem_15176 a) (u a)).mul ih
  have h' := (matrix_linear_eq_lem_11614 (g := g) (algebraMap ℚ ℂ c)).mul h
  rwa [zero_add, ← IsScalarTower.algebraMap_apply ℚ ℂ (combinatoricsGraphDef_64 g)] at h'

private theorem witt_subspace_prop_of_mvpoly_poly_lem_146 {σ : Type*} {w : σ → ℕ} {v : σ → combinatoricsGraphDef_64 g}
    (core_arithmetic_eq_lem_15176 : ∀ s, WittSubspaceNs1122 (w s) (v s)) {P : MvPolynomial σ ℚ} {m : ℕ}
    (hP : P.IsWeightedHomogeneous w m) : WittSubspaceNs1122 m (aeval v P) := by
  classical
  rw [P.as_sum, map_sum]
  refine Finset.sum_induction _ (WittSubspaceNs1122 m) (fun _ _ h₁ h₂ => h₁.add h₂)
    ⟨0, fun x => by simp⟩ ?_
  intro u hu
  rw [← hP (mem_support_iff.mp hu)]
  exact witt_subspace_prop_lem_614 core_arithmetic_eq_lem_15176 u _

private theorem supp_sum_mem_of_mvpoly_poly_lem_4 {τ : Type*} (w : τ → ℕ) (P : MvPolynomial τ ℚ) :
    ∑ k ∈ P.support.image (Finsupp.weight w), weightedHomogeneousComponent w k P = P := by
  classical
  have hsub : Function.support (fun k => weightedHomogeneousComponent w k P) ⊆
      (P.support.image (Finsupp.weight w) : Set ℕ) := fun k hk => by
    by_contra matrix_linear_exists_of_surj_lem
    refine hk (weightedHomogeneousComponent_eq_zero' k P fun d hd hdk => matrix_linear_exists_of_surj_lem ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, hdk⟩)
  rw [← finsum_eq_sum_of_support_subset _ hsub, finsum_weightedHomogeneousComponent]

private theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_14 {σ : Type*} {w : σ → ℕ}
    {v : σ → combinatoricsGraphDef_64 g} (core_arithmetic_eq_lem_15176 : ∀ s, WittSubspaceNs1122 (w s) (v s)) {P : MvPolynomial σ ℚ}
    (hP : aeval v P = 0) (m : ℕ) : aeval v (weightedHomogeneousComponent w m P) = 0 := by
  classical
  set s := P.support.image (Finsupp.weight w) with hs
  by_cases hm : m ∈ s
  · have h0 : ∑ k ∈ s, aeval v (weightedHomogeneousComponent w k P) = 0 := by
      rw [← map_sum, hs, supp_sum_mem_of_mvpoly_poly_lem_4, hP]
    exact WittSubspaceNs1122.witt_subspace_eq_zero_of_sum_lem
      (fun k _ => witt_subspace_prop_of_mvpoly_poly_lem_146 core_arithmetic_eq_lem_15176 (weightedHomogeneousComponent_isWeightedHomogeneous k P))
      h0 m hm
  · rw [weightedHomogeneousComponent_eq_zero' m P fun d hd hdm =>
      hm (Finset.mem_image.mpr ⟨d, hd, hdm⟩), map_zero]

private theorem witt_subspace_eq_of_mvpoly_poly_lem_68 {τ : Type*} (w : τ → ℕ) (i : τ) (n : ℕ)
    (p : MvPolynomial τ ℚ) :
    weightedHomogeneousComponent w (w i + n) (X i * p) = X i * weightedHomogeneousComponent w n p := by
  classical
  ext m
  simp only [coeff_weightedHomogeneousComponent, coeff_X_mul']
  by_cases hi : i ∈ m.support
  · have hw := Finsupp.weight_sub_single_add (w := w) (Finsupp.mem_support_iff.mp hi)
    simp only [hi, ite_true]
    have h : (Finsupp.weight w m = w i + n) ↔ (Finsupp.weight w (m - Finsupp.single i 1) = n) := by
      omega
    simp only [h]
  · simp only [hi, ite_false, ite_self]

private theorem witt_subspace_eq_of_mvpoly_poly_lem_366 {τ κ : Type*} (w : τ → ℕ) (w' : κ → ℕ)
    (n : ℕ) (p : MvPolynomial τ ℚ) :
    weightedHomogeneousComponent (Sum.elim w w') n (rename Sum.inl p) =
      rename Sum.inl (weightedHomogeneousComponent w n p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    have h_step_hyp_44462 : Finsupp.weight (Sum.elim w w') (Finsupp.mapDomain Sum.inl u) =
        Finsupp.weight w u := by
      rw [Finsupp.weight_apply, Finsupp.weight_apply,
        Finsupp.sum_mapDomain_index_inj Sum.inl_injective]
      rfl
    rw [rename_monomial,
      weightedHomogeneousComponent_of_mem (m := n) (n := Finsupp.weight w u)
        (isWeightedHomogeneous_monomial _ _ _ rfl),
      weightedHomogeneousComponent_of_mem (m := n)
        (isWeightedHomogeneous_monomial (Sum.elim w w') (Finsupp.mapDomain Sum.inl u) c h_step_hyp_44462)]
    split_ifs <;> simp [rename_monomial]
  | add p q hp hq => simp only [map_add, hp, hq]

private theorem mvpoly_poly_eq_lem_2212 {τ : Type*} (r : MvPolynomial τ ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : MvPolynomial τ ℤ,
      map (Int.castRingHom ℚ) z = (N : MvPolynomial τ ℚ) * r := by
  induction r using MvPolynomial.induction_on' with
  | monomial u c =>
    refine ⟨c.den, c.den_pos, monomial u c.num, ?_⟩
    rw [map_monomial, show ((c.den : ℕ) : MvPolynomial τ ℚ) = C (c.den : ℚ) from
      (map_natCast (C : ℚ →+* MvPolynomial τ ℚ) c.den).symm, C_mul_monomial]
    congr 1
    simp [Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨N₁, h₁, z₁, e₁⟩ := hp
    obtain ⟨N₂, h₂, z₂, e₂⟩ := hq
    refine ⟨N₁ * N₂, mul_pos h₁ h₂, (N₂ : MvPolynomial τ ℤ) * z₁ + (N₁ : MvPolynomial τ ℤ) * z₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, e₁, e₂]
    push_cast
    ring

private theorem witt_subspace_prop_lem_48 {M : ℕ} {x : WittSubspaceStruct322 g}
    (hx : IsIntegral (Algebra.adjoin ℚ (Set.range (wittSubspaceDef_198 (g := g) M))) x) :
    ∃ n : ℕ, 0 < n ∧ ∃ q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℤ), q.Monic ∧
      q.eval₂ (eval₂Hom (Int.castRingHom (WittSubspaceStruct322 g)) (wittSubspaceDef_198 M)) ((n : WittSubspaceStruct322 g) * x) = 0 := by
  classical
  set h_eq_hyp_4540 := Algebra.adjoin ℚ (Set.range (wittSubspaceDef_198 (g := g) M))
  set φ := eval₂Hom (Int.castRingHom (WittSubspaceStruct322 g)) (wittSubspaceDef_198 (g := g) M)
  have hφ : ∀ w : MvPolynomial (CoreArithmeticNs3768 g M) ℤ,
      φ w = aeval (wittSubspaceDef_198 M) (map (Int.castRingHom ℚ) w) := fun w => by
    rw [aeval_def, MvPolynomial.eval₂_map, RingHom.ext_int ((algebraMap ℚ _).comp _) (Int.castRingHom _)]
    rfl
  obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := hx
  have h_step_hyp_40776 : ∀ i, ∃ r : MvPolynomial (CoreArithmeticNs3768 g M) ℚ,
      aeval (wittSubspaceDef_198 M) r = ((p.coeff i : h_eq_hyp_4540) : WittSubspaceStruct322 g) := fun i => by
    simpa [h_eq_hyp_4540, Algebra.adjoin_range_eq_range_aeval] using (p.coeff i).2
  choose r hr using h_step_hyp_40776
  choose IsCoreArithmeticExistsPred300 h_step_hyp_28792 core_arithmetic_eq_of_matrix_lem_184 hzi using fun i => mvpoly_poly_eq_lem_2212 (r i)
  set N := ∏ i ∈ Finset.range p.natDegree, IsCoreArithmeticExistsPred300 i
  have hN : 0 < N := Finset.prod_pos fun i _ => h_step_hyp_28792 i
  set pB := p.map (algebraMap h_eq_hyp_4540 (WittSubspaceStruct322 g))
  have h_step_hyp_24618 : pB.Monic := matrix_linear_eq_lem_7668.map _
  have h_nat_deg_hyp_22 : pB.natDegree = p.natDegree := matrix_linear_eq_lem_7668.natDegree_map _
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : pB.eval₂ (RingHom.id _) x = 0 := by
    rw [Polynomial.eval₂_map]
    simpa using hp
  set q' := pB.scaleRoots (N : WittSubspaceStruct322 g)
  have h_step_hyp_49554 : q'.eval₂ (RingHom.id _) ((N : WittSubspaceStruct322 g) * x) = 0 := by
    simpa using Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id _) (s := (N : WittSubspaceStruct322 g)) witt_subspace_prop_of_mvpoly_poly_lem_138
  have h_step_hyp_6460 : q'.Monic := (Polynomial.monic_scaleRoots_iff _).mpr h_step_hyp_24618
  have hlift : q' ∈ Polynomial.lifts φ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots, h_nat_deg_hyp_22]
    rcases lt_trichotomy i p.natDegree with hi | rfl | hi
    · obtain ⟨K, hK⟩ : IsCoreArithmeticExistsPred300 i ∣ N := Finset.dvd_prod_of_mem IsCoreArithmeticExistsPred300 (Finset.mem_range.mpr hi)
      obtain ⟨k, hk⟩ : ∃ k, p.natDegree - i = k + 1 := ⟨p.natDegree - i - 1, by omega⟩
      refine ⟨(N : MvPolynomial (CoreArithmeticNs3768 g M) ℤ) ^ k * ((K : MvPolynomial _ ℤ) * core_arithmetic_eq_of_matrix_lem_184 i), ?_⟩
      have hc : pB.coeff i = ((p.coeff i : h_eq_hyp_4540) : WittSubspaceStruct322 g) := (Polynomial.coeff_map _ _).trans rfl
      simp only [hk, map_mul, map_pow, map_natCast, hφ, hzi, hr, pow_succ, hc, hK, Nat.cast_mul]
      ring
    · refine ⟨1, ?_⟩
      rw [map_one, Nat.sub_self, pow_zero, mul_one, ← h_nat_deg_hyp_22]
      exact h_step_hyp_24618.coeff_natDegree.symm
    · refine ⟨0, ?_⟩
      rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  obtain ⟨q, h_step_hyp_9986, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift h_step_hyp_6460
  refine ⟨N, hN, q, hqm, ?_⟩
  rw [← h_step_hyp_49554, ← h_step_hyp_9986, Polynomial.eval₂_map, RingHom.id_comp]

private theorem witt_subspace_prop_lem_802 {M : ℕ} :
    Algebra.adjoin ℚ (Set.range (wittSubspaceDef_198 (g := g) M)) ≤ matrixLinearDef_674 g M :=
  Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    exact Subalgebra.mem_map.mpr ⟨matrixSumMatrixDef_10 M a, matrix_linear_mem_lem_1004 M a, rfl⟩)

private theorem witt_subspace_prop_lem_734 {M : ℕ} {r : combinatoricsGraphDef_64 g}
    (hr : r ∈ Algebra.adjoin ℚ (Set.range (matrixSumMatrixDef_10 (g := g) M))) :
    algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) r ∈ Algebra.adjoin ℚ (Set.range (wittSubspaceDef_198 (g := g) M)) := by
  set f := IsScalarTower.toAlgHom ℚ (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)
  have h : f r ∈ (Algebra.adjoin ℚ (Set.range (matrixSumMatrixDef_10 (g := g) M))).map f :=
    Subalgebra.mem_map.mpr ⟨r, hr, rfl⟩
  rw [AlgHom.map_adjoin] at h
  refine Algebra.adjoin_mono ?_ h
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨a, rfl⟩

private theorem witt_subspace_prop_of_submodule_lem_8 {M : ℕ} {s : Finset (combinatoricsGraphDef_64 g)}
    (hs : (IsAbsMemPred30 g M : Set (combinatoricsGraphDef_64 g)) =
      Submodule.span (Algebra.adjoin ℚ (Set.range (matrixSumMatrixDef_10 (g := g) M))) (s : Set (combinatoricsGraphDef_64 g)))
    (N : Submodule (Algebra.adjoin ℚ (Set.range (wittSubspaceDef_198 (g := g) M))) (WittSubspaceStruct322 g))
    (hN : ∀ F ∈ s, algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F ∈ N) {y : WittSubspaceStruct322 g}
    (hy : y ∈ matrixLinearDef_674 g M) : y ∈ N := by
  obtain ⟨F, hF, rfl⟩ := Subalgebra.mem_map.mp hy
  have hF' : F ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (matrixSumMatrixDef_10 (g := g) M))) (s : Set _) := by
    rw [← SetLike.mem_coe, ← hs]; exact hF
  clear hF hy
  induction hF' using Submodule.span_induction with
  | mem x hx => exact hN x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    exact N.smul_mem (⟨_, witt_subspace_prop_lem_734 a.2⟩ : Algebra.adjoin ℚ _) hx

private theorem witt_subspace_prop_lem_174 {M : ℕ} (hfin : IsSubmoduleExistsPred54 g M) {x : WittSubspaceStruct322 g}
    (hx : x ∈ matrixLinearDef_674 g M) : IsIntegral (Algebra.adjoin ℚ (Set.range (wittSubspaceDef_198 (g := g) M))) x := by
  classical
  obtain ⟨s, hs⟩ := hfin
  set h_eq_hyp_4540 := Algebra.adjoin ℚ (Set.range (wittSubspaceDef_198 (g := g) M))
  set f := IsScalarTower.toAlgHom ℚ (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)
  set N : Submodule h_eq_hyp_4540 (WittSubspaceStruct322 g) := Submodule.span h_eq_hyp_4540 (f '' (s : Set (combinatoricsGraphDef_64 g)))
  have hsub₁ : ∀ y ∈ matrixLinearDef_674 g M, y ∈ N := fun y hy =>
    witt_subspace_prop_of_submodule_lem_8 hs N (fun F hF => Submodule.subset_span ⟨F, hF, rfl⟩) hy
  have h_mem_hyp_3648 : ∀ y ∈ N, y ∈ matrixLinearDef_674 g M := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨F, hFs, rfl⟩ := hx
      exact Subalgebra.mem_map.mpr ⟨F, by rw [← SetLike.mem_coe, hs]; exact Submodule.subset_span hFs, rfl⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def]
      exact mul_mem (witt_subspace_prop_lem_802 a.2) hx
  refine isIntegral_of_smul_mem_submodule N ?_ ⟨s.image f, by rw [Finset.coe_image]⟩ x
    fun n hn => hsub₁ _ (mul_mem hx (h_mem_hyp_3648 n hn))
  exact fun h => one_ne_zero ((Submodule.mem_bot _).mp (h ▸ hsub₁ 1 (one_mem _)))

private theorem witt_subspace_prop_lem_706 {M : ℕ} (hfin : IsSubmoduleExistsPred54 g M) {R : Type*}
    [CommRing R] (f : R →+* WittSubspaceStruct322 g) (hf : ∀ r, f r ∈ matrixLinearDef_674 g M) {x : WittSubspaceStruct322 g}
    (hx : f.IsIntegralElem x) :
    IsIntegral (Algebra.adjoin ℚ (Set.range (wittSubspaceDef_198 (g := g) M))) x := by
  set h_eq_hyp_4540 := Algebra.adjoin ℚ (Set.range (wittSubspaceDef_198 (g := g) M))
  set C := integralClosure h_eq_hyp_4540 (WittSubspaceStruct322 g)
  have hC : ∀ r, f r ∈ C := fun r => witt_subspace_prop_lem_174 hfin (hf r)
  let f' : R →+* C := f.codRestrict C hC
  obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := hx
  exact isIntegral_trans x ⟨p.map f', matrix_linear_eq_lem_7668.map _, by rwa [Polynomial.eval₂_map]⟩

private theorem witt_subspace_eq_of_mvpoly_poly_lem_48 {τ K : Type*} [Semiring K] (f₁ f₂ : MvPolynomial τ ℚ →+* K) (r : ℚ) :
    f₁ (C r) = f₂ (C r) :=
  RingHom.congr_fun (RingHom.ext_rat (f₁.comp C) (f₂.comp C)) r

private theorem MvpolyPolyStruct212 (hN : PolynomialRingsNs28.MvpolyPolyIdealStruct144) {σ : Type} [Fintype σ]
    {w : σ → ℕ} {v : σ → combinatoricsGraphDef_64 g} (core_arithmetic_eq_lem_15176 : ∀ s, WittSubspaceNs1122 (w s) (v s)) :
    ∃ (η : Type) (_ : Fintype η) (wt : η → ℕ) (Y : η → WittSubspaceStruct322 g),
      IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range
        (Sum.elim (fun s => algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (v s)) Y))) ∧
      (∀ y, WittSubspaceNs854 (wt y) (Y y)) ∧
      (∀ y, ∃ P Q : MvPolynomial σ ℚ, aeval v Q ≠ 0 ∧
        Y y = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (aeval v P) /
          algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (aeval v Q)) ∧
      (∀ y, ((algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)).comp (aeval (R := ℚ) v).toRingHom).IsIntegralElem (Y y)) := by
  classical
  set π : MvPolynomial σ ℚ →ₐ[ℚ] combinatoricsGraphDef_64 g := aeval v with h_step_hyp_21618
  set 𝔭 : Ideal (MvPolynomial σ ℚ) := RingHom.ker π with h_step_hyp_15362
  have h_step_hyp_14842 : 𝔭.IsPrime := RingHom.ker_isPrime π
  have hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭 := fun P hP m =>
    RingHom.mem_ker.mpr (witt_subspace_eq_zero_of_mvpoly_poly_lem_14 core_arithmetic_eq_lem_15176 (RingHom.mem_ker.mp hP) m)
  obtain ⟨η, hη, wt, J, matrix_eq_zero_lem_168, hcomap, h_step_hyp_61894, hint, h_eq_hyp_7502, hclosed⟩ := hN σ w 𝔭 h_step_hyp_14842 hhom
  choose P Q hQ hPQ using h_eq_hyp_7502
  let ιR : combinatoricsGraphDef_64 g →+* WittSubspaceStruct322 g := algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)
  have h_inj_hyp_64 : Function.Injective ιR := IsFractionRing.injective (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)
  let h_mvpoly_poly_hyp_66 : MvPolynomial σ ℚ ⧸ 𝔭 →+* WittSubspaceStruct322 g :=
    Ideal.Quotient.lift 𝔭 (ιR.comp π.toRingHom) fun a ha => by
      simp [RingHom.mem_ker.mp ha]
  have h_dvd_hyp_116 : Function.Injective h_mvpoly_poly_hyp_66 := RingHom.lift_injective_of_ker_le_ideal 𝔭 _ fun a ha =>
    RingHom.mem_ker.mpr ((map_eq_zero_iff ιR h_inj_hyp_64).mp (RingHom.mem_ker.mp ha))
  let CardStruct150 := FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)
  let matrix_linear_exists_lem_1216 := FractionRing (MvPolynomial (σ ⊕ η) ℚ ⧸ J)
  let h_step_hyp_44040 : CardStruct150 →+* WittSubspaceStruct322 g := IsFractionRing.lift h_dvd_hyp_116
  have hle : 𝔭 ≤ J.comap (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom := hcomap.ge
  let h_mvpoly_poly_hyp_34 : MvPolynomial σ ℚ ⧸ 𝔭 →+* MvPolynomial (σ ⊕ η) ℚ ⧸ J :=
    Ideal.quotientMap J (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom hle
  have h_inj_hyp_210 : Function.Injective h_mvpoly_poly_hyp_34 := Ideal.quotientMap_injective' hcomap.le
  let mvpolyPolyDef_1070 : MvPolynomial (σ ⊕ η) ℚ ⧸ J →+* matrix_linear_exists_lem_1216 := algebraMap _ matrix_linear_exists_lem_1216
  have h_inj_hyp_84 : Function.Injective mvpolyPolyDef_1070 := IsFractionRing.injective _ _
  let h_step_hyp_31440 : CardStruct150 →+* matrix_linear_exists_lem_1216 := IsFractionRing.lift (g := mvpolyPolyDef_1070.comp h_mvpoly_poly_hyp_34) (h_inj_hyp_84.comp h_inj_hyp_210)
  let h_mvpoly_poly_hyp_78 : MvPolynomial σ ℚ ⧸ 𝔭 →+* CardStruct150 := algebraMap _ CardStruct150
  let W : σ ⊕ η → CardStruct150 := Sum.elim (fun s => h_mvpoly_poly_hyp_78 (Ideal.Quotient.mk 𝔭 (X s)))
    (fun y => h_mvpoly_poly_hyp_78 (Ideal.Quotient.mk 𝔭 (P y)) / h_mvpoly_poly_hyp_78 (Ideal.Quotient.mk 𝔭 (Q y)))
  let ψ : MvPolynomial (σ ⊕ η) ℚ →+* CardStruct150 := eval₂Hom (h_mvpoly_poly_hyp_78.comp (algebraMap ℚ _)) W
  have h_step_hyp_48448 : ∀ y, mvpolyPolyDef_1070 (Ideal.Quotient.mk J (rename Sum.inl (Q y))) ≠ 0 := fun y h => hQ y (by
    rw [← hcomap, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((map_eq_zero_iff mvpolyPolyDef_1070 h_inj_hyp_84).mp h))
  have h_step_hyp_49434 : h_step_hyp_31440.comp ψ = mvpolyPolyDef_1070.comp (Ideal.Quotient.mk J) := by
    refine MvPolynomial.ringHom_ext (fun r => witt_subspace_eq_of_mvpoly_poly_lem_48 _ _ r) (fun i => ?_)
    rcases i with s | y
    · simp [ψ, W, h_step_hyp_31440, h_mvpoly_poly_hyp_78, IsFractionRing.lift_algebraMap, h_mvpoly_poly_hyp_34, Ideal.quotientMap_mk]
    · simp only [RingHom.comp_apply, ψ, coe_eval₂Hom, eval₂_X, W, Sum.elim_inr, map_div₀, h_step_hyp_31440, h_mvpoly_poly_hyp_78,
        IsFractionRing.lift_algebraMap, h_mvpoly_poly_hyp_34, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [div_eq_iff (h_step_hyp_48448 y), ← map_mul, ← map_mul]
      congr 1
      refine Ideal.Quotient.eq.mpr ?_
      rw [← neg_sub]
      exact J.neg_mem (hPQ y)
  have h_mem_hyp_828 : ∀ G ∈ J, ψ G = 0 := fun G hG => h_step_hyp_31440.injective (by
    rw [map_zero, ← RingHom.comp_apply, h_step_hyp_49434, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr hG, map_zero])
  let ψ' : MvPolynomial (σ ⊕ η) ℚ ⧸ J →+* CardStruct150 := Ideal.Quotient.lift J ψ h_mem_hyp_828
  have h_inj_hyp_280 : Function.Injective ψ' := by
    have h : h_step_hyp_31440.comp ψ' = mvpolyPolyDef_1070 := Ideal.Quotient.ringHom_ext (RingHom.ext fun G => by
      simpa [ψ'] using RingHom.congr_fun h_step_hyp_49434 G)
    exact Function.Injective.of_comp (f := h_step_hyp_31440) (by rw [← RingHom.coe_comp, h]; exact h_inj_hyp_84)
  let Φ : MvPolynomial (σ ⊕ η) ℚ ⧸ J →+* WittSubspaceStruct322 g := h_step_hyp_44040.comp ψ'
  have h_inj_hyp_260 : Function.Injective Φ := h_step_hyp_44040.injective.comp h_inj_hyp_280
  let V : σ ⊕ η → WittSubspaceStruct322 g := fun i => h_step_hyp_44040 (W i)
  have h_step_hyp_55704 : ∀ G, Φ (Ideal.Quotient.mk J G) = aeval V G := by
    intro G
    have h : h_step_hyp_44040.comp ψ = (aeval V).toRingHom :=
      MvPolynomial.ringHom_ext (fun r => witt_subspace_eq_of_mvpoly_poly_lem_48 _ _ r) (fun i => by simp [ψ, V])
    simpa [Φ, ψ'] using RingHom.congr_fun h G
  have h_mem_hyp_1362 : ∀ G ∈ J, aeval V G = 0 := fun G hG => by
    rw [← h_step_hyp_55704, Ideal.Quotient.eq_zero_iff_mem.mpr hG, map_zero]
  have hVl : ∀ s, V (Sum.inl s) = ιR (v s) := fun s => by
    simp [V, W, h_step_hyp_44040, h_mvpoly_poly_hyp_78, IsFractionRing.lift_algebraMap, h_mvpoly_poly_hyp_66, π, ιR]
  have hVr : ∀ y, V (Sum.inr y) = ιR (π (P y)) / ιR (π (Q y)) := fun y => by
    simp [V, W, h_step_hyp_44040, h_mvpoly_poly_hyp_78, map_div₀, IsFractionRing.lift_algebraMap, h_mvpoly_poly_hyp_66, ιR]
  have h_step_hyp_47626 : ∀ R : MvPolynomial σ ℚ, aeval V (rename Sum.inl R) = ιR (π R) := fun R => by
    rw [aeval_rename, show V ∘ Sum.inl = fun s => (IsScalarTower.toAlgHom ℚ (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g))
      (v s) from funext hVl, ← comp_aeval, AlgHom.comp_apply]
    rfl
  refine ⟨η, hη, wt, fun y => V (Sum.inr y), ?_, ?_, ?_, ?_⟩
  ·
    have hV : Sum.elim (fun s => ιR (v s)) (fun y => V (Sum.inr y)) = V :=
      funext fun i => i.casesOn (fun s => (hVl s).symm) fun _ => rfl
    have hrange : Algebra.adjoin ℚ (Set.range V) = Φ.toRatAlgHom.range := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      ext z
      refine ⟨fun ⟨G, hG⟩ => ⟨Ideal.Quotient.mk J G, (h_step_hyp_55704 G).trans hG⟩, fun ⟨a, ha⟩ => ?_⟩
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨G, (h_step_hyp_55704 G).symm.trans ha⟩
    rw [hV, hrange]
    exact IsIntegrallyClosed.of_equiv (AlgEquiv.ofInjective Φ.toRatAlgHom h_inj_hyp_260).toRingEquiv
  ·
    intro y
    obtain ⟨e, he⟩ : ∃ e, π (weightedHomogeneousComponent w e (Q y)) ≠ 0 := by
      by_contra! h
      apply hQ y
      rw [RingHom.mem_ker, ← supp_sum_mem_of_mvpoly_poly_lem_4 w (Q y), map_sum]
      exact Finset.sum_eq_zero fun k _ => h k
    have hcomp := h_step_hyp_61894 _ (hPQ y) (wt y + e)
    rw [map_sub, show wt y + e = Sum.elim w wt (Sum.inr y) + e from rfl,
      witt_subspace_eq_of_mvpoly_poly_lem_68, witt_subspace_eq_of_mvpoly_poly_lem_366,
      witt_subspace_eq_of_mvpoly_poly_lem_366] at hcomp
    have h0 := h_mem_hyp_1362 _ hcomp
    rw [map_sub, map_mul, aeval_X, h_step_hyp_47626, h_step_hyp_47626, sub_eq_zero] at h0
    exact ⟨e, π (weightedHomogeneousComponent w (wt y + e) (P y)),
      π (weightedHomogeneousComponent w e (Q y)), he,
      witt_subspace_prop_of_mvpoly_poly_lem_146 core_arithmetic_eq_lem_15176 (weightedHomogeneousComponent_isWeightedHomogeneous _ _),
      witt_subspace_prop_of_mvpoly_poly_lem_146 core_arithmetic_eq_lem_15176 (weightedHomogeneousComponent_isWeightedHomogeneous _ _), h0⟩
  ·
    intro y
    exact ⟨P y, Q y, fun h => hQ y (RingHom.mem_ker.mpr h), hVr y⟩
  ·
    intro y
    obtain ⟨q, hqm, hq⟩ := hint y
    refine ⟨q, hqm, ?_⟩
    have h := h_mem_hyp_1362 _ hq
    rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h
    have hcomp : ((aeval (R := ℚ) V : MvPolynomial (σ ⊕ η) ℚ →ₐ[ℚ] WittSubspaceStruct322 g) :
        MvPolynomial (σ ⊕ η) ℚ →+* WittSubspaceStruct322 g).comp
        (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom = ιR.comp π.toRingHom :=
      RingHom.ext fun R => by simpa using h_step_hyp_47626 R
    rw [hcomp, RingHom.coe_coe, aeval_X] at h
    exact h

private theorem witt_subspace_mem_lem_544 {S : Subalgebra ℚ (WittSubspaceStruct322 g)} {x : WittSubspaceStruct322 g} {n : ℕ}
    (hn : 0 < n) (h : (n : WittSubspaceStruct322 g) * x ∈ S) : x ∈ S := by
  have hn' : (n : WittSubspaceStruct322 g) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (WittSubspaceStruct322 g))]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hn.ne')
  have h' := S.smul_mem h ((n : ℚ)⁻¹)
  rwa [Algebra.smul_def, map_inv₀, map_natCast, inv_mul_cancel_left₀ hn'] at h'

private theorem mvpoly_poly_eq_zero_lem_84 (M : ℕ) :
    ∃ q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℤ), q.Monic ∧
      q.eval₂ (eval₂Hom (Int.castRingHom (WittSubspaceStruct322 g)) (wittSubspaceDef_198 M))
        (algebraMap ℂ (WittSubspaceStruct322 g) (matrixLinearDef_1310 M)) = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨Polynomial.X - Polynomial.C 1, Polynomial.monic_X_sub_C 1, ?_⟩
    simp [matrixLinearDef_1310]
  · have hk : 8 * M ^ 2 ≠ 0 := by positivity
    refine ⟨Polynomial.X ^ (8 * M ^ 2) - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hk, ?_⟩
    have h := (Complex.isPrimitiveRoot_exp (8 * M ^ 2) hk).pow_eq_one
    push_cast at h
    simp [matrixLinearDef_1310, ← map_pow, h]

theorem witt_subspace_nonempty_lem_4 (hN : PolynomialRingsNs28.MvpolyPolyIdealStruct144) {M : ℕ} (hfin : IsSubmoduleExistsPred54 g M)
    (hgr : IsSumExistsPred138 g M) : Nonempty (PolynomialRingsNs1208 g M) := by
  classical
  obtain ⟨s, hs⟩ := id hfin
  have h_step_hyp_16456 : ∀ f : s, ∃ (D : ℕ) (G : ℕ → combinatoricsGraphDef_64 g),
      (∀ d, G d ∈ IsAbsMemPred30 g M ∧ WittSubspaceNs1122 d (G d)) ∧ (f : combinatoricsGraphDef_64 g) = ∑ d ∈ Finset.range D, G d :=
    fun f => hgr f (by rw [← SetLike.mem_coe, hs]; exact Submodule.subset_span f.2)
  choose D G hG hfG using h_step_hyp_16456
  set ιR : combinatoricsGraphDef_64 g →+* WittSubspaceStruct322 g := algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)
  let v : CoreArithmeticNs3768 g M ⊕ ((Σ f : s, Fin (D f)) ⊕ Unit) → combinatoricsGraphDef_64 g :=
    Sum.elim (matrixSumMatrixDef_10 M) (Sum.elim (fun p => G p.1 p.2) fun _ => algebraMap ℂ (combinatoricsGraphDef_64 g) (matrixLinearDef_1310 M))
  let w : CoreArithmeticNs3768 g M ⊕ ((Σ f : s, Fin (D f)) ⊕ Unit) → ℕ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun p => (p.2 : ℕ)) fun _ => 0)
  have core_arithmetic_eq_lem_15176 : ∀ i, WittSubspaceNs1122 (w i) (v i) := by
    rintro (a | p | _)
    exacts [matrix_linear_eq_lem_3666 M a, (hG p.1 p.2).2, matrix_linear_eq_lem_11614 _]
  have h_mem_hyp_3984 : ∀ i, v i ∈ IsAbsMemPred30 g M := by
    rintro (a | p | _)
    exacts [matrix_linear_mem_lem_1004 M a, (hG p.1 p.2).1, matrix_linear_mem_lem_1524 M]
  have h_step_hyp_3088 : ∀ r : MvPolynomial _ ℚ, aeval v r ∈ IsAbsMemPred30 g M := fun r =>
    Algebra.adjoin_le (Set.range_subset_iff.mpr h_mem_hyp_3984)
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨r, rfl⟩)
  have hsub : ∀ F ∈ IsAbsMemPred30 g M, ιR F ∈ matrixLinearDef_674 g M := fun F hF =>
    Subalgebra.mem_map.mpr ⟨F, hF, rfl⟩
  obtain ⟨η', val_fld_128, IsArtinGaloisLtPred98, Y, hclosed, h_step_hyp_33646, h_step_hyp_46820, h_step_hyp_62276⟩ := MvpolyPolyStruct212 hN core_arithmetic_eq_lem_15176
  choose coreArithmeticDef_1968 h_step_hyp_15986 h_step_hyp_29294 using fun p : Σ f : s, Fin (D f) =>
    witt_subspace_prop_lem_48 (witt_subspace_prop_lem_174 hfin (hsub _ (hG p.1 p.2).1))
  choose coreArithmeticDef_1150 h_le_hyp_80 h_step_hyp_61718 using fun y => witt_subspace_prop_lem_48
    (witt_subspace_prop_lem_706 hfin (ιR.comp (aeval (R := ℚ) v).toRingHom)
      (fun r => hsub _ (h_step_hyp_3088 r)) (h_step_hyp_62276 y))
  let gen : ((Σ f : s, Fin (D f)) ⊕ Unit) ⊕ η' → WittSubspaceStruct322 g :=
    Sum.elim (Sum.elim (fun p => (coreArithmeticDef_1968 p : WittSubspaceStruct322 g) * ιR (G p.1 p.2))
      fun _ => algebraMap ℂ (WittSubspaceStruct322 g) (matrixLinearDef_1310 M)) fun y => (coreArithmeticDef_1150 y : WittSubspaceStruct322 g) * Y y
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : algebraMap ℂ (WittSubspaceStruct322 g) (matrixLinearDef_1310 M) = ιR (algebraMap ℂ (combinatoricsGraphDef_64 g) (matrixLinearDef_1310 M)) :=
    IsScalarTower.algebraMap_apply ℂ (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) _
  have h_step_hyp_30614 : Algebra.adjoin ℚ (Set.range (Sum.elim (wittSubspaceDef_198 M) gen)) =
      Algebra.adjoin ℚ (Set.range (Sum.elim (fun i => ιR (v i)) Y)) := by
    apply le_antisymm
    · refine Algebra.adjoin_le (Set.range_subset_iff.mpr ?_)
      rintro (a | (p | _) | y)
      · exact Algebra.subset_adjoin ⟨Sum.inl (Sum.inl a), rfl⟩
      · exact mul_mem (natCast_mem _ _) (Algebra.subset_adjoin ⟨Sum.inl (Sum.inr (Sum.inl p)), rfl⟩)
      · exact Algebra.subset_adjoin ⟨Sum.inl (Sum.inr (Sum.inr ())), witt_subspace_prop_of_mvpoly_poly_lem_138.symm⟩
      · exact mul_mem (natCast_mem _ _) (Algebra.subset_adjoin ⟨Sum.inr y, rfl⟩)
    · refine Algebra.adjoin_le (Set.range_subset_iff.mpr ?_)
      rintro ((a | p | _) | y)
      · exact Algebra.subset_adjoin ⟨Sum.inl a, rfl⟩
      · exact witt_subspace_mem_lem_544 (h_step_hyp_15986 p)
          (Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (Sum.inl p)), rfl⟩)
      · exact Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (Sum.inr ())), witt_subspace_prop_of_mvpoly_poly_lem_138⟩
      · exact witt_subspace_mem_lem_544 (h_le_hyp_80 y) (Algebra.subset_adjoin ⟨Sum.inr (Sum.inr y), rfl⟩)
  refine ⟨{
    η := ((Σ f : s, Fin (D f)) ⊕ Unit) ⊕ η'
    val_fld_2348 := inferInstance
    val_fld_6522 := inferInstance
    wt := Sum.elim (Sum.elim (fun p => (p.2 : ℕ)) fun _ => 0) IsArtinGaloisLtPred98
    gen := gen
    root := Sum.inl (Sum.inr ())
    polynomial_rings_eq_lem_1064 := rfl
    prop_fld_2038 := rfl
    prop_fld_2058 := ?_
    prop_fld_2066 := ?_
    integral := ?_
    prop_fld_858 := ?_
    normal := ?_ }⟩
  · rintro ((p | _) | y)
    · have h := (witt_subspace_prop_lem_36 (hG p.1 p.2).2).witt_subspace_prop_lem (coreArithmeticDef_1968 p : ℤ)
      rwa [Int.cast_natCast] at h
    · show WittSubspaceNs854 0 (algebraMap ℂ (WittSubspaceStruct322 g) (matrixLinearDef_1310 M))
      rw [witt_subspace_prop_of_mvpoly_poly_lem_138]
      exact witt_subspace_prop_lem_36 (matrix_linear_eq_lem_11614 _)
    · have h := (h_step_hyp_33646 y).witt_subspace_prop_lem (coreArithmeticDef_1150 y : ℤ)
      rwa [Int.cast_natCast] at h
  · rintro ((p | _) | y)
    · exact mul_mem (natCast_mem _ _) (matrix_linear_subset_lem_82 g M (hsub _ (hG p.1 p.2).1))
    · show algebraMap ℂ (WittSubspaceStruct322 g) (matrixLinearDef_1310 M) ∈ matrixLinearDef_302 g M
      rw [witt_subspace_prop_of_mvpoly_poly_lem_138]
      exact matrix_linear_subset_lem_82 g M (hsub _ (matrix_linear_mem_lem_1524 M))
    · obtain ⟨P, Q, -, hPQ⟩ := h_step_hyp_46820 y
      refine mul_mem (natCast_mem _ _) ?_
      rw [hPQ]
      exact div_mem (matrix_linear_subset_lem_82 g M (hsub _ (h_step_hyp_3088 P)))
        (matrix_linear_subset_lem_82 g M (hsub _ (h_step_hyp_3088 Q)))
  · rintro ((p | _) | y)
    exacts [h_step_hyp_29294 p, mvpoly_poly_eq_zero_lem_84 M, h_step_hyp_61718 y]
  · intro y hy
    have hRT : Algebra.adjoin ℚ (Set.range (wittSubspaceDef_198 (g := g) M)) ≤
        Algebra.adjoin ℚ (Set.range (Sum.elim (wittSubspaceDef_198 M) gen)) :=
      Algebra.adjoin_mono (by rintro _ ⟨b, rfl⟩; exact ⟨Sum.inl b, rfl⟩)
    let N : Submodule (Algebra.adjoin ℚ (Set.range (wittSubspaceDef_198 (g := g) M))) (WittSubspaceStruct322 g) :=
      { carrier := Algebra.adjoin ℚ (Set.range (Sum.elim (wittSubspaceDef_198 M) gen))
        add_mem' := add_mem
        zero_mem' := zero_mem _
        smul_mem' := fun c _ hx => mul_mem (hRT c.2) hx }
    refine witt_subspace_prop_of_submodule_lem_8 hs N (fun f hf => ?_) hy
    show ιR f ∈ Algebra.adjoin ℚ _
    rw [show f = ((⟨f, hf⟩ : s) : combinatoricsGraphDef_64 g) from rfl, hfG, map_sum, Finset.sum_range]
    exact sum_mem fun d _ => witt_subspace_mem_lem_544 (h_step_hyp_15986 ⟨⟨f, hf⟩, d⟩)
      (Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (Sum.inl ⟨⟨f, hf⟩, d⟩)), rfl⟩)
  · rw [h_step_hyp_30614]
    exact hclosed

end Arithmetic2.AbelianHeights
