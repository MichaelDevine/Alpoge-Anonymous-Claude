module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom13
public import Proofs.MvPolynomial.MvpolyPolySubmodule3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g : ℕ}

abbrev algHomDef_40 (M : ℕ) (a : aux_sym_10374 g M) : aux_sym_10545 g :=
  algebraMap (aux_sym_765 g) (aux_sym_10545 g) (aux_sym_3115 M a)

structure AuxNs3551 (g M : ℕ) where
  η : Type
  [h_step_18541 : Fintype η]
  [h_step_53960 : DecidableEq η]
  wt : η → ℕ
  gen : η → aux_sym_10545 g
  root : η
  aux_sym_1871 : gen root = algebraMap ℂ (aux_sym_10545 g) (auxDef_11426 M)
  fld_2542 : wt root = 0
  fld_2574 : ∀ y, AuxNs4854 (wt y) (gen y)
  fld_2579 : ∀ y, gen y ∈ subfieldDef_2 g M
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial (aux_sym_10374 g M) ℤ), q.Monic ∧
    q.eval₂ (eval₂Hom (Int.castRingHom (aux_sym_10545 g)) (algHomDef_40 M)) (gen y) = 0
  fld_1130 : subalgebraDef_12 g M ≤ Algebra.adjoin ℚ (Set.range (Sum.elim (algHomDef_40 M) gen))
  normal : IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range (Sum.elim (algHomDef_40 M) gen)))

attribute [instance] AuxNs3551.h_step_18541 AuxNs3551.h_step_53960

namespace AuxNs3551

variable {M : ℕ} (P : AuxNs3551 g M)

abbrev AuxNs73 : Type := aux_sym_10374 g M ⊕ P.η

def auxDef_10981 : P.AuxNs73 → aux_sym_10545 g := Sum.elim (algHomDef_40 M) P.gen

def aux_sym_257 : P.AuxNs73 → ℕ := Sum.elim (fun _ => 1) P.wt

def aux_decl_323 : Ideal (MvPolynomial P.AuxNs73 ℤ) :=
  RingHom.ker (aeval P.auxDef_10981 : MvPolynomial P.AuxNs73 ℤ →ₐ[ℤ] aux_sym_10545 g)

def ring : Subalgebra ℚ (aux_sym_10545 g) := Algebra.adjoin ℚ (Set.range P.auxDef_10981)

end AuxNs3551



private theorem aux_lem_26936 : AuxNs6355 0 (1 : aux_sym_765 g) := by
  simpa using alg_hom_complex_lem_23 (g := g) 1

private theorem aux_lem_1588 {d : ℕ} {F : aux_sym_765 g} (hF : AuxNs6355 d F) (n : ℕ) :
    AuxNs6355 (n * d) (F ^ n) := by
  induction n with
  | zero => simpa using aux_lem_26936 (g := g)
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hF

private theorem finsupp_aeval_lem_5 {σ : Type*} {w : σ → ℕ} {v : σ → aux_sym_765 g}
    (aux_sym_6589 : ∀ s, AuxNs6355 (w s) (v s)) (u : σ →₀ ℕ) (c : ℚ) :
    AuxNs6355 (Finsupp.weight w u) (aeval v (monomial u c)) := by
  classical
  rw [aeval_monomial, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum]
  have h : AuxNs6355 (∑ i ∈ u.support, u i • w i) (∏ i ∈ u.support, v i ^ u i) := by
    induction u.support using Finset.induction_on with
    | empty => simpa using aux_lem_26936 (g := g)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact (aux_lem_1588 (aux_sym_6589 a) (u a)).mul ih
  have h' := (alg_hom_complex_lem_23 (g := g) (algebraMap ℚ ℂ c)).mul h
  rwa [zero_add, ← IsScalarTower.algebraMap_apply ℚ ℂ (aux_sym_765 g)] at h'

private theorem aeval_of_mvpoly_lem_44 {σ : Type*} {w : σ → ℕ} {v : σ → aux_sym_765 g}
    (aux_sym_6589 : ∀ s, AuxNs6355 (w s) (v s)) {P : MvPolynomial σ ℚ} {m : ℕ}
    (hP : P.IsWeightedHomogeneous w m) : AuxNs6355 m (aeval v P) := by
  classical
  rw [P.as_sum, map_sum]
  refine Finset.sum_induction _ (AuxNs6355 m) (fun _ _ h₁ h₂ => h₁.add h₂)
    ⟨0, fun x => by simp⟩ ?_
  intro u hu
  rw [← hP (mem_support_iff.mp hu)]
  exact finsupp_aeval_lem_5 aux_sym_6589 u _

private theorem finsupp_sum_eq_of_mvpoly_lem_2 {τ : Type*} (w : τ → ℕ) (P : MvPolynomial τ ℚ) :
    ∑ k ∈ P.support.image (Finsupp.weight w), weightedHomogeneousComponent w k P = P := by
  classical
  have hsub : Function.support (fun k => weightedHomogeneousComponent w k P) ⊆
      (P.support.image (Finsupp.weight w) : Set ℕ) := fun k hk => by
    by_contra aux_sym_1427
    refine hk (weightedHomogeneousComponent_eq_zero' k P fun d hd hdk => aux_sym_1427 ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, hdk⟩)
  rw [← finsum_eq_sum_of_support_subset _ hsub, finsum_weightedHomogeneousComponent]

private theorem aeval_eq_zero_of_mvpoly_lem_18 {σ : Type*} {w : σ → ℕ}
    {v : σ → aux_sym_765 g} (aux_sym_6589 : ∀ s, AuxNs6355 (w s) (v s)) {P : MvPolynomial σ ℚ}
    (hP : aeval v P = 0) (m : ℕ) : aeval v (weightedHomogeneousComponent w m P) = 0 := by
  classical
  set s := P.support.image (Finsupp.weight w) with hs
  by_cases hm : m ∈ s
  · have h0 : ∑ k ∈ s, aeval v (weightedHomogeneousComponent w k P) = 0 := by
      rw [← map_sum, hs, finsupp_sum_eq_of_mvpoly_lem_2, hP]
    exact AuxNs6355.aux_eq_zero_lem_11
      (fun k _ => aeval_of_mvpoly_lem_44 aux_sym_6589 (weightedHomogeneousComponent_isWeightedHomogeneous k P))
      h0 m hm
  · rw [weightedHomogeneousComponent_eq_zero' m P fun d hd hdm =>
      hm (Finset.mem_image.mpr ⟨d, hd, hdm⟩), map_zero]

private theorem eq_of_mvpoly_lem_38 {τ : Type*} (w : τ → ℕ) (i : τ) (n : ℕ)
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

private theorem of_mvpoly_lem_352 {τ κ : Type*} (w : τ → ℕ) (w' : κ → ℕ)
    (n : ℕ) (p : MvPolynomial τ ℚ) :
    weightedHomogeneousComponent (Sum.elim w w') n (rename Sum.inl p) =
      rename Sum.inl (weightedHomogeneousComponent w n p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    have h_step_39268 : Finsupp.weight (Sum.elim w w') (Finsupp.mapDomain Sum.inl u) =
        Finsupp.weight w u := by
      rw [Finsupp.weight_apply, Finsupp.weight_apply,
        Finsupp.sum_mapDomain_index_inj Sum.inl_injective]
      rfl
    rw [rename_monomial,
      weightedHomogeneousComponent_of_mem (m := n) (n := Finsupp.weight w u)
        (isWeightedHomogeneous_monomial _ _ _ rfl),
      weightedHomogeneousComponent_of_mem (m := n)
        (isWeightedHomogeneous_monomial (Sum.elim w w') (Finsupp.mapDomain Sum.inl u) c h_step_39268)]
    split_ifs <;> simp [rename_monomial]
  | add p q hp hq => simp only [map_add, hp, hq]

private theorem mvpoly_lem_267 {τ : Type*} (r : MvPolynomial τ ℚ) :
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

private theorem mvpoly_poly_eq_zero_lem_2 {M : ℕ} {x : aux_sym_10545 g}
    (hx : IsIntegral (Algebra.adjoin ℚ (Set.range (algHomDef_40 (g := g) M))) x) :
    ∃ n : ℕ, 0 < n ∧ ∃ q : Polynomial (MvPolynomial (aux_sym_10374 g M) ℤ), q.Monic ∧
      q.eval₂ (eval₂Hom (Int.castRingHom (aux_sym_10545 g)) (algHomDef_40 M)) ((n : aux_sym_10545 g) * x) = 0 := by
  classical
  set h_step_26274 := Algebra.adjoin ℚ (Set.range (algHomDef_40 (g := g) M))
  set φ := eval₂Hom (Int.castRingHom (aux_sym_10545 g)) (algHomDef_40 (g := g) M)
  have hφ : ∀ w : MvPolynomial (aux_sym_10374 g M) ℤ,
      φ w = aeval (algHomDef_40 M) (map (Int.castRingHom ℚ) w) := fun w => by
    rw [aeval_def, MvPolynomial.eval₂_map, RingHom.ext_int ((algebraMap ℚ _).comp _) (Int.castRingHom _)]
    rfl
  obtain ⟨p, aux_sym_6094, hp⟩ := hx
  have h_step_36023 : ∀ i, ∃ r : MvPolynomial (aux_sym_10374 g M) ℚ,
      aeval (algHomDef_40 M) r = ((p.coeff i : h_step_26274) : aux_sym_10545 g) := fun i => by
    simpa [h_step_26274, Algebra.adjoin_range_eq_range_aeval] using (p.coeff i).2
  choose r hr using h_step_36023
  choose aux_sym_6224 h_step_25440 aux_sym_2279 hzi using fun i => mvpoly_lem_267 (r i)
  set N := ∏ i ∈ Finset.range p.natDegree, aux_sym_6224 i
  have hN : 0 < N := Finset.prod_pos fun i _ => h_step_25440 i
  set pB := p.map (algebraMap h_step_26274 (aux_sym_10545 g))
  have h_step_21788 : pB.Monic := aux_sym_6094.map _
  have h_step_23150 : pB.natDegree = p.natDegree := aux_sym_6094.natDegree_map _
  have aux_sym_5102 : pB.eval₂ (RingHom.id _) x = 0 := by
    rw [Polynomial.eval₂_map]
    simpa using hp
  set q' := pB.scaleRoots (N : aux_sym_10545 g)
  have h_step_43873 : q'.eval₂ (RingHom.id _) ((N : aux_sym_10545 g) * x) = 0 := by
    simpa using Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id _) (s := (N : aux_sym_10545 g)) aux_sym_5102
  have h_step_5646 : q'.Monic := (Polynomial.monic_scaleRoots_iff _).mpr h_step_21788
  have hlift : q' ∈ Polynomial.lifts φ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots, h_step_23150]
    rcases lt_trichotomy i p.natDegree with hi | rfl | hi
    · obtain ⟨K, hK⟩ : aux_sym_6224 i ∣ N := Finset.dvd_prod_of_mem aux_sym_6224 (Finset.mem_range.mpr hi)
      obtain ⟨k, hk⟩ : ∃ k, p.natDegree - i = k + 1 := ⟨p.natDegree - i - 1, by omega⟩
      refine ⟨(N : MvPolynomial (aux_sym_10374 g M) ℤ) ^ k * ((K : MvPolynomial _ ℤ) * aux_sym_2279 i), ?_⟩
      have hc : pB.coeff i = ((p.coeff i : h_step_26274) : aux_sym_10545 g) := (Polynomial.coeff_map _ _).trans rfl
      simp only [hk, map_mul, map_pow, map_natCast, hφ, hzi, hr, pow_succ, hc, hK, Nat.cast_mul]
      ring
    · refine ⟨1, ?_⟩
      rw [map_one, Nat.sub_self, pow_zero, mul_one, ← h_step_23150]
      exact h_step_21788.coeff_natDegree.symm
    · refine ⟨0, ?_⟩
      rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  obtain ⟨q, h_step_8780, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift h_step_5646
  refine ⟨N, hN, q, hqm, ?_⟩
  rw [← h_step_43873, ← h_step_8780, Polynomial.eval₂_map, RingHom.id_comp]

private theorem aux_le_lem_8559 {M : ℕ} :
    Algebra.adjoin ℚ (Set.range (algHomDef_40 (g := g) M)) ≤ subalgebraDef_12 g M :=
  Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    exact Subalgebra.mem_map.mpr ⟨aux_sym_3115 M a, aux_sym_4061 M a, rfl⟩)

private theorem alg_hom_mem_lem_47 {M : ℕ} {r : aux_sym_765 g}
    (hr : r ∈ Algebra.adjoin ℚ (Set.range (aux_sym_3115 (g := g) M))) :
    algebraMap (aux_sym_765 g) (aux_sym_10545 g) r ∈ Algebra.adjoin ℚ (Set.range (algHomDef_40 (g := g) M)) := by
  set f := IsScalarTower.toAlgHom ℚ (aux_sym_765 g) (aux_sym_10545 g)
  have h : f r ∈ (Algebra.adjoin ℚ (Set.range (aux_sym_3115 (g := g) M))).map f :=
    Subalgebra.mem_map.mpr ⟨r, hr, rfl⟩
  rw [AlgHom.map_adjoin] at h
  refine Algebra.adjoin_mono ?_ h
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨a, rfl⟩

private theorem mem_of_submodule_alg_hom_lem_7 {M : ℕ} {s : Finset (aux_sym_765 g)}
    (hs : (aux_sym_7552 g M : Set (aux_sym_765 g)) =
      Submodule.span (Algebra.adjoin ℚ (Set.range (aux_sym_3115 (g := g) M))) (s : Set (aux_sym_765 g)))
    (N : Submodule (Algebra.adjoin ℚ (Set.range (algHomDef_40 (g := g) M))) (aux_sym_10545 g))
    (hN : ∀ F ∈ s, algebraMap (aux_sym_765 g) (aux_sym_10545 g) F ∈ N) {y : aux_sym_10545 g}
    (hy : y ∈ subalgebraDef_12 g M) : y ∈ N := by
  obtain ⟨F, hF, rfl⟩ := Subalgebra.mem_map.mp hy
  have hF' : F ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (aux_sym_3115 (g := g) M))) (s : Set _) := by
    rw [← SetLike.mem_coe, ← hs]; exact hF
  clear hF hy
  induction hF' using Submodule.span_induction with
  | mem x hx => exact hN x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    exact N.smul_mem (⟨_, alg_hom_mem_lem_47 a.2⟩ : Algebra.adjoin ℚ _) hx

private theorem aux_lem_5893 {M : ℕ} (hfin : submoduleFinsetDef_6 g M) {x : aux_sym_10545 g}
    (hx : x ∈ subalgebraDef_12 g M) : IsIntegral (Algebra.adjoin ℚ (Set.range (algHomDef_40 (g := g) M))) x := by
  classical
  obtain ⟨s, hs⟩ := hfin
  set h_step_26274 := Algebra.adjoin ℚ (Set.range (algHomDef_40 (g := g) M))
  set f := IsScalarTower.toAlgHom ℚ (aux_sym_765 g) (aux_sym_10545 g)
  set N : Submodule h_step_26274 (aux_sym_10545 g) := Submodule.span h_step_26274 (f '' (s : Set (aux_sym_765 g)))
  have hsub₁ : ∀ y ∈ subalgebraDef_12 g M, y ∈ N := fun y hy =>
    mem_of_submodule_alg_hom_lem_7 hs N (fun F hF => Submodule.subset_span ⟨F, hF, rfl⟩) hy
  have h_step_46885 : ∀ y ∈ N, y ∈ subalgebraDef_12 g M := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨F, hFs, rfl⟩ := hx
      exact Subalgebra.mem_map.mpr ⟨F, by rw [← SetLike.mem_coe, hs]; exact Submodule.subset_span hFs, rfl⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def]
      exact mul_mem (aux_le_lem_8559 a.2) hx
  refine isIntegral_of_smul_mem_submodule N ?_ ⟨s.image f, by rw [Finset.coe_image]⟩ x
    fun n hn => hsub₁ _ (mul_mem hx (h_step_46885 n hn))
  exact fun h => one_ne_zero ((Submodule.mem_bot _).mp (h ▸ hsub₁ 1 (one_mem _)))

private theorem of_ring_hom_lem_160 {M : ℕ} (hfin : submoduleFinsetDef_6 g M) {R : Type*}
    [CommRing R] (f : R →+* aux_sym_10545 g) (hf : ∀ r, f r ∈ subalgebraDef_12 g M) {x : aux_sym_10545 g}
    (hx : f.IsIntegralElem x) :
    IsIntegral (Algebra.adjoin ℚ (Set.range (algHomDef_40 (g := g) M))) x := by
  set h_step_26274 := Algebra.adjoin ℚ (Set.range (algHomDef_40 (g := g) M))
  set C := integralClosure h_step_26274 (aux_sym_10545 g)
  have hC : ∀ r, f r ∈ C := fun r => aux_lem_5893 hfin (hf r)
  let f' : R →+* C := f.codRestrict C hC
  obtain ⟨p, aux_sym_6094, hp⟩ := hx
  exact isIntegral_trans x ⟨p.map f', aux_sym_6094.map _, by rwa [Polynomial.eval₂_map]⟩

private theorem eq_of_mvpoly_ring_hom_lem_6 {τ K : Type*} [Semiring K] (f₁ f₂ : MvPolynomial τ ℚ →+* K) (r : ℚ) :
    f₁ (C r) = f₂ (C r) :=
  RingHom.congr_fun (RingHom.ext_rat (f₁.comp C) (f₂.comp C)) r

private theorem mvpoly_alg_hom_ne_zero_lem_9 (hN : AuxNs109.mvpolyPolyIdealDef_21) {σ : Type} [Fintype σ]
    {w : σ → ℕ} {v : σ → aux_sym_765 g} (aux_sym_6589 : ∀ s, AuxNs6355 (w s) (v s)) :
    ∃ (η : Type) (_ : Fintype η) (wt : η → ℕ) (Y : η → aux_sym_10545 g),
      IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range
        (Sum.elim (fun s => algebraMap (aux_sym_765 g) (aux_sym_10545 g) (v s)) Y))) ∧
      (∀ y, AuxNs4854 (wt y) (Y y)) ∧
      (∀ y, ∃ P Q : MvPolynomial σ ℚ, aeval v Q ≠ 0 ∧
        Y y = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (aeval v P) /
          algebraMap (aux_sym_765 g) (aux_sym_10545 g) (aeval v Q)) ∧
      (∀ y, ((algebraMap (aux_sym_765 g) (aux_sym_10545 g)).comp (aeval (R := ℚ) v).toRingHom).IsIntegralElem (Y y)) := by
  classical
  set π : MvPolynomial σ ℚ →ₐ[ℚ] aux_sym_765 g := aeval v with h_step_19126
  set 𝔭 : Ideal (MvPolynomial σ ℚ) := RingHom.ker π with h_step_13569
  have h_step_13091 : 𝔭.IsPrime := RingHom.ker_isPrime π
  have hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭 := fun P hP m =>
    RingHom.mem_ker.mpr (aeval_eq_zero_of_mvpoly_lem_18 aux_sym_6589 (RingHom.mem_ker.mp hP) m)
  obtain ⟨η, hη, wt, J, aux_sym_5952, hcomap, h_step_54801, hint, h_step_43002, hclosed⟩ := hN σ w 𝔭 h_step_13091 hhom
  choose P Q hQ hPQ using h_step_43002
  let ιR : aux_sym_765 g →+* aux_sym_10545 g := algebraMap (aux_sym_765 g) (aux_sym_10545 g)
  have h_step_11787 : Function.Injective ιR := IsFractionRing.injective (aux_sym_765 g) (aux_sym_10545 g)
  let h_step_22902 : MvPolynomial σ ℚ ⧸ 𝔭 →+* aux_sym_10545 g :=
    Ideal.Quotient.lift 𝔭 (ιR.comp π.toRingHom) fun a ha => by
      simp [RingHom.mem_ker.mp ha]
  have h_step_24217 : Function.Injective h_step_22902 := RingHom.lift_injective_of_ker_le_ideal 𝔭 _ fun a ha =>
    RingHom.mem_ker.mpr ((map_eq_zero_iff ιR h_step_11787).mp (RingHom.mem_ker.mp ha))
  let aux_sym_10787 := FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)
  let aux_sym_8795 := FractionRing (MvPolynomial (σ ⊕ η) ℚ ⧸ J)
  let h_step_38910 : aux_sym_10787 →+* aux_sym_10545 g := IsFractionRing.lift h_step_24217
  have hle : 𝔭 ≤ J.comap (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom := hcomap.ge
  let h_step_11821 : MvPolynomial σ ℚ ⧸ 𝔭 →+* MvPolynomial (σ ⊕ η) ℚ ⧸ J :=
    Ideal.quotientMap J (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom hle
  have h_step_35797 : Function.Injective h_step_11821 := Ideal.quotientMap_injective' hcomap.le
  let aux_sym_8124 : MvPolynomial (σ ⊕ η) ℚ ⧸ J →+* aux_sym_8795 := algebraMap _ aux_sym_8795
  have h_step_14430 : Function.Injective aux_sym_8124 := IsFractionRing.injective _ _
  let h_step_27733 : aux_sym_10787 →+* aux_sym_8795 := IsFractionRing.lift (g := aux_sym_8124.comp h_step_11821) (h_step_14430.comp h_step_35797)
  let h_step_27093 : MvPolynomial σ ℚ ⧸ 𝔭 →+* aux_sym_10787 := algebraMap _ aux_sym_10787
  let W : σ ⊕ η → aux_sym_10787 := Sum.elim (fun s => h_step_27093 (Ideal.Quotient.mk 𝔭 (X s)))
    (fun y => h_step_27093 (Ideal.Quotient.mk 𝔭 (P y)) / h_step_27093 (Ideal.Quotient.mk 𝔭 (Q y)))
  let ψ : MvPolynomial (σ ⊕ η) ℚ →+* aux_sym_10787 := eval₂Hom (h_step_27093.comp (algebraMap ℚ _)) W
  have h_step_42869 : ∀ y, aux_sym_8124 (Ideal.Quotient.mk J (rename Sum.inl (Q y))) ≠ 0 := fun y h => hQ y (by
    rw [← hcomap, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((map_eq_zero_iff aux_sym_8124 h_step_14430).mp h))
  have h_step_43763 : h_step_27733.comp ψ = aux_sym_8124.comp (Ideal.Quotient.mk J) := by
    refine MvPolynomial.ringHom_ext (fun r => eq_of_mvpoly_ring_hom_lem_6 _ _ r) (fun i => ?_)
    rcases i with s | y
    · simp [ψ, W, h_step_27733, h_step_27093, IsFractionRing.lift_algebraMap, h_step_11821, Ideal.quotientMap_mk]
    · simp only [RingHom.comp_apply, ψ, coe_eval₂Hom, eval₂_X, W, Sum.elim_inr, map_div₀, h_step_27733, h_step_27093,
        IsFractionRing.lift_algebraMap, h_step_11821, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [div_eq_iff (h_step_42869 y), ← map_mul, ← map_mul]
      congr 1
      refine Ideal.Quotient.eq.mpr ?_
      rw [← neg_sub]
      exact J.neg_mem (hPQ y)
  have h_step_10191 : ∀ G ∈ J, ψ G = 0 := fun G hG => h_step_27733.injective (by
    rw [map_zero, ← RingHom.comp_apply, h_step_43763, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr hG, map_zero])
  let ψ' : MvPolynomial (σ ⊕ η) ℚ ⧸ J →+* aux_sym_10787 := Ideal.Quotient.lift J ψ h_step_10191
  have h_step_44114 : Function.Injective ψ' := by
    have h : h_step_27733.comp ψ' = aux_sym_8124 := Ideal.Quotient.ringHom_ext (RingHom.ext fun G => by
      simpa [ψ'] using RingHom.congr_fun h_step_43763 G)
    exact Function.Injective.of_comp (f := h_step_27733) (by rw [← RingHom.coe_comp, h]; exact h_step_14430)
  let Φ : MvPolynomial (σ ⊕ η) ℚ ⧸ J →+* aux_sym_10545 g := h_step_38910.comp ψ'
  have h_step_41398 : Function.Injective Φ := h_step_38910.injective.comp h_step_44114
  let V : σ ⊕ η → aux_sym_10545 g := fun i => h_step_38910 (W i)
  have h_step_49327 : ∀ G, Φ (Ideal.Quotient.mk J G) = aeval V G := by
    intro G
    have h : h_step_38910.comp ψ = (aeval V).toRingHom :=
      MvPolynomial.ringHom_ext (fun r => eq_of_mvpoly_ring_hom_lem_6 _ _ r) (fun i => by simp [ψ, V])
    simpa [Φ, ψ'] using RingHom.congr_fun h G
  have h_step_16585 : ∀ G ∈ J, aeval V G = 0 := fun G hG => by
    rw [← h_step_49327, Ideal.Quotient.eq_zero_iff_mem.mpr hG, map_zero]
  have hVl : ∀ s, V (Sum.inl s) = ιR (v s) := fun s => by
    simp [V, W, h_step_38910, h_step_27093, IsFractionRing.lift_algebraMap, h_step_22902, π, ιR]
  have hVr : ∀ y, V (Sum.inr y) = ιR (π (P y)) / ιR (π (Q y)) := fun y => by
    simp [V, W, h_step_38910, h_step_27093, map_div₀, IsFractionRing.lift_algebraMap, h_step_22902, ιR]
  have h_step_42114 : ∀ R : MvPolynomial σ ℚ, aeval V (rename Sum.inl R) = ιR (π R) := fun R => by
    rw [aeval_rename, show V ∘ Sum.inl = fun s => (IsScalarTower.toAlgHom ℚ (aux_sym_765 g) (aux_sym_10545 g))
      (v s) from funext hVl, ← comp_aeval, AlgHom.comp_apply]
    rfl
  refine ⟨η, hη, wt, fun y => V (Sum.inr y), ?_, ?_, ?_, ?_⟩
  ·
    have hV : Sum.elim (fun s => ιR (v s)) (fun y => V (Sum.inr y)) = V :=
      funext fun i => i.casesOn (fun s => (hVl s).symm) fun _ => rfl
    have hrange : Algebra.adjoin ℚ (Set.range V) = Φ.toRatAlgHom.range := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      ext z
      refine ⟨fun ⟨G, hG⟩ => ⟨Ideal.Quotient.mk J G, (h_step_49327 G).trans hG⟩, fun ⟨a, ha⟩ => ?_⟩
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨G, (h_step_49327 G).symm.trans ha⟩
    rw [hV, hrange]
    exact IsIntegrallyClosed.of_equiv (AlgEquiv.ofInjective Φ.toRatAlgHom h_step_41398).toRingEquiv
  ·
    intro y
    obtain ⟨e, he⟩ : ∃ e, π (weightedHomogeneousComponent w e (Q y)) ≠ 0 := by
      by_contra! h
      apply hQ y
      rw [RingHom.mem_ker, ← finsupp_sum_eq_of_mvpoly_lem_2 w (Q y), map_sum]
      exact Finset.sum_eq_zero fun k _ => h k
    have hcomp := h_step_54801 _ (hPQ y) (wt y + e)
    rw [map_sub, show wt y + e = Sum.elim w wt (Sum.inr y) + e from rfl,
      eq_of_mvpoly_lem_38, of_mvpoly_lem_352,
      of_mvpoly_lem_352] at hcomp
    have h0 := h_step_16585 _ hcomp
    rw [map_sub, map_mul, aeval_X, h_step_42114, h_step_42114, sub_eq_zero] at h0
    exact ⟨e, π (weightedHomogeneousComponent w (wt y + e) (P y)),
      π (weightedHomogeneousComponent w e (Q y)), he,
      aeval_of_mvpoly_lem_44 aux_sym_6589 (weightedHomogeneousComponent_isWeightedHomogeneous _ _),
      aeval_of_mvpoly_lem_44 aux_sym_6589 (weightedHomogeneousComponent_isWeightedHomogeneous _ _), h0⟩
  ·
    intro y
    exact ⟨P y, Q y, fun h => hQ y (RingHom.mem_ker.mpr h), hVr y⟩
  ·
    intro y
    obtain ⟨q, hqm, hq⟩ := hint y
    refine ⟨q, hqm, ?_⟩
    have h := h_step_16585 _ hq
    rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h
    have hcomp : ((aeval (R := ℚ) V : MvPolynomial (σ ⊕ η) ℚ →ₐ[ℚ] aux_sym_10545 g) :
        MvPolynomial (σ ⊕ η) ℚ →+* aux_sym_10545 g).comp
        (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom = ιR.comp π.toRingHom :=
      RingHom.ext fun R => by simpa using h_step_42114 R
    rw [hcomp, RingHom.coe_coe, aeval_X] at h
    exact h

private theorem mem_of_subalgebra_lem_23 {S : Subalgebra ℚ (aux_sym_10545 g)} {x : aux_sym_10545 g} {n : ℕ}
    (hn : 0 < n) (h : (n : aux_sym_10545 g) * x ∈ S) : x ∈ S := by
  have hn' : (n : aux_sym_10545 g) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (aux_sym_10545 g))]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hn.ne')
  have h' := S.smul_mem h ((n : ℚ)⁻¹)
  rwa [Algebra.smul_def, map_inv₀, map_natCast, inv_mul_cancel_left₀ hn'] at h'

private theorem mvpoly_poly_eq_zero_lem_5 (M : ℕ) :
    ∃ q : Polynomial (MvPolynomial (aux_sym_10374 g M) ℤ), q.Monic ∧
      q.eval₂ (eval₂Hom (Int.castRingHom (aux_sym_10545 g)) (algHomDef_40 M))
        (algebraMap ℂ (aux_sym_10545 g) (auxDef_11426 M)) = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨Polynomial.X - Polynomial.C 1, Polynomial.monic_X_sub_C 1, ?_⟩
    simp [auxDef_11426]
  · have hk : 8 * M ^ 2 ≠ 0 := by positivity
    refine ⟨Polynomial.X ^ (8 * M ^ 2) - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hk, ?_⟩
    have h := (Complex.isPrimitiveRoot_exp (8 * M ^ 2) hk).pow_eq_one
    push_cast at h
    simp [auxDef_11426, ← map_pow, h]

theorem aux_nonempty_lem_93 (hN : AuxNs109.mvpolyPolyIdealDef_21) {M : ℕ} (hfin : submoduleFinsetDef_6 g M)
    (hgr : finsetSumDef_150 g M) : Nonempty (AuxNs3551 g M) := by
  classical
  obtain ⟨s, hs⟩ := id hfin
  have h_step_14496 : ∀ f : s, ∃ (D : ℕ) (G : ℕ → aux_sym_765 g),
      (∀ d, G d ∈ aux_sym_7552 g M ∧ AuxNs6355 d (G d)) ∧ (f : aux_sym_765 g) = ∑ d ∈ Finset.range D, G d :=
    fun f => hgr f (by rw [← SetLike.mem_coe, hs]; exact Submodule.subset_span f.2)
  choose D G hG hfG using h_step_14496
  set ιR : aux_sym_765 g →+* aux_sym_10545 g := algebraMap (aux_sym_765 g) (aux_sym_10545 g)
  let v : aux_sym_10374 g M ⊕ ((Σ f : s, Fin (D f)) ⊕ Unit) → aux_sym_765 g :=
    Sum.elim (aux_sym_3115 M) (Sum.elim (fun p => G p.1 p.2) fun _ => algebraMap ℂ (aux_sym_765 g) (auxDef_11426 M))
  let w : aux_sym_10374 g M ⊕ ((Σ f : s, Fin (D f)) ⊕ Unit) → ℕ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun p => (p.2 : ℕ)) fun _ => 0)
  have aux_sym_6589 : ∀ i, AuxNs6355 (w i) (v i) := by
    rintro (a | p | _)
    exacts [aux_lem_8698 M a, (hG p.1 p.2).2, alg_hom_complex_lem_23 _]
  have h_step_51284 : ∀ i, v i ∈ aux_sym_7552 g M := by
    rintro (a | p | _)
    exacts [aux_sym_4061 M a, (hG p.1 p.2).1, alg_hom_complex_mem_lem_3 M]
  have h_step_2667 : ∀ r : MvPolynomial _ ℚ, aeval v r ∈ aux_sym_7552 g M := fun r =>
    Algebra.adjoin_le (Set.range_subset_iff.mpr h_step_51284)
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨r, rfl⟩)
  have hsub : ∀ F ∈ aux_sym_7552 g M, ιR F ∈ subalgebraDef_12 g M := fun F hF =>
    Subalgebra.mem_map.mpr ⟨F, hF, rfl⟩
  obtain ⟨η', aux_sym_600, aux_sym_9956, Y, hclosed, h_step_29633, h_step_41363, h_step_55134⟩ := mvpoly_alg_hom_ne_zero_lem_9 hN aux_sym_6589
  choose aux_sym_7388 h_step_14105 h_step_25872 using fun p : Σ f : s, Fin (D f) =>
    mvpoly_poly_eq_zero_lem_2 (aux_lem_5893 hfin (hsub _ (hG p.1 p.2).1))
  choose aux_sym_4386 h_step_341 h_step_54615 using fun y => mvpoly_poly_eq_zero_lem_2
    (of_ring_hom_lem_160 hfin (ιR.comp (aeval (R := ℚ) v).toRingHom)
      (fun r => hsub _ (h_step_2667 r)) (h_step_55134 y))
  let gen : ((Σ f : s, Fin (D f)) ⊕ Unit) ⊕ η' → aux_sym_10545 g :=
    Sum.elim (Sum.elim (fun p => (aux_sym_7388 p : aux_sym_10545 g) * ιR (G p.1 p.2))
      fun _ => algebraMap ℂ (aux_sym_10545 g) (auxDef_11426 M)) fun y => (aux_sym_4386 y : aux_sym_10545 g) * Y y
  have aux_sym_5102 : algebraMap ℂ (aux_sym_10545 g) (auxDef_11426 M) = ιR (algebraMap ℂ (aux_sym_765 g) (auxDef_11426 M)) :=
    IsScalarTower.algebraMap_apply ℂ (aux_sym_765 g) (aux_sym_10545 g) _
  have h_step_27027 : Algebra.adjoin ℚ (Set.range (Sum.elim (algHomDef_40 M) gen)) =
      Algebra.adjoin ℚ (Set.range (Sum.elim (fun i => ιR (v i)) Y)) := by
    apply le_antisymm
    · refine Algebra.adjoin_le (Set.range_subset_iff.mpr ?_)
      rintro (a | (p | _) | y)
      · exact Algebra.subset_adjoin ⟨Sum.inl (Sum.inl a), rfl⟩
      · exact mul_mem (natCast_mem _ _) (Algebra.subset_adjoin ⟨Sum.inl (Sum.inr (Sum.inl p)), rfl⟩)
      · exact Algebra.subset_adjoin ⟨Sum.inl (Sum.inr (Sum.inr ())), aux_sym_5102.symm⟩
      · exact mul_mem (natCast_mem _ _) (Algebra.subset_adjoin ⟨Sum.inr y, rfl⟩)
    · refine Algebra.adjoin_le (Set.range_subset_iff.mpr ?_)
      rintro ((a | p | _) | y)
      · exact Algebra.subset_adjoin ⟨Sum.inl a, rfl⟩
      · exact mem_of_subalgebra_lem_23 (h_step_14105 p)
          (Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (Sum.inl p)), rfl⟩)
      · exact Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (Sum.inr ())), aux_sym_5102⟩
      · exact mem_of_subalgebra_lem_23 (h_step_341 y) (Algebra.subset_adjoin ⟨Sum.inr (Sum.inr y), rfl⟩)
  refine ⟨{
    η := ((Σ f : s, Fin (D f)) ⊕ Unit) ⊕ η'
    h_step_18541 := inferInstance
    h_step_53960 := inferInstance
    wt := Sum.elim (Sum.elim (fun p => (p.2 : ℕ)) fun _ => 0) aux_sym_9956
    gen := gen
    root := Sum.inl (Sum.inr ())
    aux_sym_1871 := rfl
    fld_2542 := rfl
    fld_2574 := ?_
    fld_2579 := ?_
    integral := ?_
    fld_1130 := ?_
    normal := ?_ }⟩
  · rintro ((p | _) | y)
    · have h := (alg_hom_lem_9 (hG p.1 p.2).2).aux_lem_101 (aux_sym_7388 p : ℤ)
      rwa [Int.cast_natCast] at h
    · show AuxNs4854 0 (algebraMap ℂ (aux_sym_10545 g) (auxDef_11426 M))
      rw [aux_sym_5102]
      exact alg_hom_lem_9 (alg_hom_complex_lem_23 _)
    · have h := (h_step_29633 y).aux_lem_101 (aux_sym_4386 y : ℤ)
      rwa [Int.cast_natCast] at h
  · rintro ((p | _) | y)
    · exact mul_mem (natCast_mem _ _) (aux_subset_lem_195 g M (hsub _ (hG p.1 p.2).1))
    · show algebraMap ℂ (aux_sym_10545 g) (auxDef_11426 M) ∈ subfieldDef_2 g M
      rw [aux_sym_5102]
      exact aux_subset_lem_195 g M (hsub _ (alg_hom_complex_mem_lem_3 M))
    · obtain ⟨P, Q, -, hPQ⟩ := h_step_41363 y
      refine mul_mem (natCast_mem _ _) ?_
      rw [hPQ]
      exact div_mem (aux_subset_lem_195 g M (hsub _ (h_step_2667 P)))
        (aux_subset_lem_195 g M (hsub _ (h_step_2667 Q)))
  · rintro ((p | _) | y)
    exacts [h_step_25872 p, mvpoly_poly_eq_zero_lem_5 M, h_step_54615 y]
  · intro y hy
    have hRT : Algebra.adjoin ℚ (Set.range (algHomDef_40 (g := g) M)) ≤
        Algebra.adjoin ℚ (Set.range (Sum.elim (algHomDef_40 M) gen)) :=
      Algebra.adjoin_mono (by rintro _ ⟨b, rfl⟩; exact ⟨Sum.inl b, rfl⟩)
    let N : Submodule (Algebra.adjoin ℚ (Set.range (algHomDef_40 (g := g) M))) (aux_sym_10545 g) :=
      { carrier := Algebra.adjoin ℚ (Set.range (Sum.elim (algHomDef_40 M) gen))
        add_mem' := add_mem
        zero_mem' := zero_mem _
        smul_mem' := fun c _ hx => mul_mem (hRT c.2) hx }
    refine mem_of_submodule_alg_hom_lem_7 hs N (fun f hf => ?_) hy
    show ιR f ∈ Algebra.adjoin ℚ _
    rw [show f = ((⟨f, hf⟩ : s) : aux_sym_765 g) from rfl, hfG, map_sum, Finset.sum_range]
    exact sum_mem fun d _ => mem_of_subalgebra_lem_23 (h_step_14105 ⟨⟨f, hf⟩, d⟩)
      (Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (Sum.inl ⟨⟨f, hf⟩, d⟩)), rfl⟩)
  · rw [h_step_27027]
    exact hclosed

end aux_sym_5167.aux_sym_6953
