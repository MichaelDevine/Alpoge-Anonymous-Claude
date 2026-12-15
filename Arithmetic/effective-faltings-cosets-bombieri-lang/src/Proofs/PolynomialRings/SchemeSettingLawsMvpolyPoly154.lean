module

public import Proofs.PolynomialRings.SchemeSettingMvpolyPolySupp

@[expose] public section

noncomputable section

namespace Arithmetic2.V.SchemeSetting

open MvPolynomial Encodable Arithmetic2.V.EffectiveForm

private abbrev mvpolyPolyDef_154 (p : SearchProcedure) : MvPolynomial ℕ ℤ := p.val X

section Laws

variable (hL : IsMvpolyPolyDerivIffPred)
include hL

private lemma artin_galois_eq_lem_1066 (p q : SearchProcedure) : mvpolyPolyDef_154 (p ++ q) = mvpolyPolyDef_154 p + mvpolyPolyDef_154 q :=
  (hL p q).1

private lemma artin_galois_eq_lem_5564 (p q : SearchProcedure) : mvpolyPolyDef_154 (p.core_arithmetic_prop_lem_12 q) = mvpolyPolyDef_154 p - mvpolyPolyDef_154 q :=
  (hL p q).2.1

private lemma deriv_eq_lem_276 (p q : SearchProcedure) : mvpolyPolyDef_154 (p.mul q) = mvpolyPolyDef_154 p * mvpolyPolyDef_154 q :=
  (hL p q).2.2.1

private lemma mvpoly_poly_iff_lem_180 (p : SearchProcedure) : p.polynomialRingsDef_22 = true ↔ mvpolyPolyDef_154 p = 0 :=
  (hL p p).2.2.2.2.1

end Laws

section WittSubspaceWeightNs6

private abbrev mvpolyPolyProdDef (N : ℕ) : Polynomial (MvPolynomial (Fin N) ℤ) →+* MvPolynomial ℕ ℤ :=
  Polynomial.eval₂RingHom (rename (Fin.val : Fin N → ℕ)).toRingHom (X N)

private def IsMvpolyPolyLtPred10 (N : ℕ) (c : SearchProcedure) : MvPolynomial (Fin N) ℤ :=
  (c.map fun m => (if m.1 then -1 else 1) *
    ((m.2.filter (· < N)).map fun i => if h : i < N then X ⟨i, h⟩ else 1).prod).sum

private lemma polynomial_rings_lt_lem_14 (N k : ℕ) (c : SearchProcedure) :
    mvpolyPolyDef_154 (c.map fun m => (m.1, m.2.filter (· < N) ++ List.replicate k N)) =
      rename (Fin.val : Fin N → ℕ) (IsMvpolyPolyLtPred10 N c) * X N ^ k := by
  simp only [mvpolyPolyDef_154, SearchProcedure.val, IsMvpolyPolyLtPred10, map_list_sum, List.map_map, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  have mvpoly_poly_tot_deg_le_lem_206 : rename (Fin.val : Fin N → ℕ) (((m.2.filter (· < N)).map
      fun i => if h : i < N then (X ⟨i, h⟩ : MvPolynomial (Fin N) ℤ) else 1).prod) =
      ((m.2.filter (· < N)).map X).prod := by
    rw [map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have : i < N := by simpa using (List.mem_filter.1 hi).2
    simp [this]
  simp only [Function.comp_apply, List.map_append, List.prod_append, List.map_replicate,
    List.prod_replicate, map_mul, mvpoly_poly_tot_deg_le_lem_206]
  split_ifs <;> simp

private lemma polynomial_rings_eq_lem_5356 (hL : IsMvpolyPolyDerivIffPred) {α : Type} (l : List α) (g : α → SearchProcedure) :
    mvpolyPolyDef_154 (l.flatMap g) = (l.map fun x => mvpolyPolyDef_154 (g x)).sum := by
  induction l with
  | nil => simp [SearchProcedure.val]
  | cons x l ih => rw [List.flatMap_cons, artin_galois_eq_lem_1066 hL, ih, List.map_cons, List.sum_cons]

private lemma deg_lt_of_poly_lem {R : Type} [CommRing R] (l : List (Polynomial R)) (n : ℕ)
    (h : ∀ p ∈ l, p.degree < n) : l.sum.degree < n := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.sum_cons]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (h p List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem _ hq)))

private lemma mvpoly_poly_eq_lem_398 (hL : IsMvpolyPolyDerivIffPred) (N : ℕ) (w : List SearchProcedure) :
    ∃ W : Polynomial (MvPolynomial (Fin N) ℤ),
      W.Monic ∧ mvpolyPolyProdDef N W = mvpolyPolyDef_154 (SearchProcedure.coeff_le_lem_2 N w) := by
  refine ⟨Polynomial.X ^ w.length + (w.zipIdx.map fun c =>
    Polynomial.C (IsMvpolyPolyLtPred10 N c.1) * Polynomial.X ^ c.2).sum, ?_, ?_⟩
  · refine Polynomial.monic_X_pow_add (deg_lt_of_poly_lem _ _ fun p hp => ?_)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
    have hk : c.2 < w.length := by
      have := List.mem_zipIdx hc
      omega
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by exact_mod_cast hk)
  · rw [SearchProcedure.coeff_le_lem_2, show ∀ (x : Bool × List ℕ) (l : SearchProcedure), x :: l = [x] ++ l from fun _ _ => rfl,
      artin_galois_eq_lem_1066 hL, polynomial_rings_eq_lem_5356 hL]
    simp only [mvpolyPolyProdDef, map_add, map_pow, map_list_sum, List.map_map, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X]
    congr 1
    · simp [SearchProcedure.val, List.prod_replicate]
    · congr 1
      refine List.map_congr_left fun c _ => ?_
      rw [polynomial_rings_lt_lem_14]
      simp

private lemma poly_nat_deg_eq_zero_of_irred_lem (N : ℕ) (W : Polynomial (MvPolynomial (Fin N) ℤ))
    (hW : W.Monic) : ∃ MatrixLinearNs2862 : List (Polynomial (MvPolynomial (Fin N) ℤ)), MatrixLinearNs2862.prod = W ∧
      ∀ V ∈ MatrixLinearNs2862, V.Monic ∧ Irreducible (V.map (algebraMap (MvPolynomial (Fin N) ℤ)
        (FractionRing (MvPolynomial (Fin N) ℤ)))) := by
  classical
  induction h : W.natDegree using Nat.strong_induction_on generalizing W with
  | _ d ih =>
  by_cases hd : W.natDegree = 0
  · exact ⟨[], by simp [hW.natDegree_eq_zero.1 hd], by simp⟩
  set F := FractionRing (MvPolynomial (Fin N) ℤ)
  have mvpoly_poly_coeff_eq_lem_106 : (W.map (algebraMap (MvPolynomial (Fin N) ℤ) F)).natDegree = W.natDegree :=
    hW.natDegree_map _
  have h_eq_hyp_2426 : ¬ IsUnit (W.map (algebraMap (MvPolynomial (Fin N) ℤ) F)) := by
    intro hu
    exact hd (by rw [← mvpoly_poly_coeff_eq_lem_106]; exact Polynomial.natDegree_eq_zero_of_isUnit hu)
  obtain ⟨g, hg, h_mem_hyp_906⟩ := WfDvdMonoid.exists_irreducible_factor h_eq_hyp_2426
    ((hW.map _).ne_zero)
  have : Fact (Irreducible g) := ⟨hg⟩
  set ϑ := AdjoinRoot.root g
  have val_fld_2606 : Polynomial.aeval ϑ W = 0 := by
    obtain ⟨q, hq⟩ := h_mem_hyp_906
    have : Polynomial.aeval ϑ (W.map (algebraMap (MvPolynomial (Fin N) ℤ) F)) = 0 := by
      rw [hq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    rwa [Polynomial.aeval_map_algebraMap] at this
  have hint : IsIntegral (MvPolynomial (Fin N) ℤ) ϑ := ⟨W, hW, val_fld_2606⟩
  set m := minpoly (MvPolynomial (Fin N) ℤ) ϑ
  have hm : m.Monic := minpoly.monic hint
  have : Module.IsTorsionFree (MvPolynomial (Fin N) ℤ) (AdjoinRoot g) := by
    rw [Module.isTorsionFree_iff_algebraMap_injective,
      IsScalarTower.algebraMap_eq (MvPolynomial (Fin N) ℤ) F (AdjoinRoot g)]
    exact (algebraMap F (AdjoinRoot g)).injective.comp (IsFractionRing.injective _ F)
  obtain ⟨V, hV⟩ := minpoly.isIntegrallyClosed_dvd hint val_fld_2606
  have h_mem_hyp_500 : V.Monic := by
    rw [hV] at hW
    exact hm.of_mul_monic_left hW
  have IsPolyCoeffNatDegLePred6 : V.natDegree < d := by
    have h1 : W.natDegree = m.natDegree + V.natDegree := by
      rw [hV]; exact hm.natDegree_mul h_mem_hyp_500
    have h2 : 0 < m.natDegree := minpoly.natDegree_pos hint
    omega
  obtain ⟨MatrixLinearNs2862, hWs, core_arithmetic_eq_lem_7230⟩ := ih _ IsPolyCoeffNatDegLePred6 V h_mem_hyp_500 rfl
  refine ⟨m :: MatrixLinearNs2862, by rw [List.prod_cons, hWs, hV], ?_⟩
  intro V' hV'
  rcases List.mem_cons.1 hV' with rfl | hV'
  · refine ⟨hm, ?_⟩
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' F hint]
    exact minpoly.irreducible (IsIntegral.tower_top hint)
  · exact core_arithmetic_eq_lem_7230 V' hV'


section WittSubspaceNs508

attribute [local instance 2000] Ring.toIntAlgebra

variable {N : ℕ} (W : Polynomial (MvPolynomial (Fin N) ℤ))

private abbrev WittSubspaceNs508 : Type := AdjoinRoot (W.map (algebraMap (MvPolynomial (Fin N) ℤ)
  (FractionRing (MvPolynomial (Fin N) ℤ))))

variable [Fact (Irreducible (W.map (algebraMap (MvPolynomial (Fin N) ℤ)
  (FractionRing (MvPolynomial (Fin N) ℤ)))))]

private def IsMvpolyPolyLtPred18 (t : ℕ) : WittSubspaceNs508 W :=
  if h : t < N then algebraMap (MvPolynomial (Fin N) ℤ) (WittSubspaceNs508 W) (X ⟨t, h⟩)
  else if t = N then AdjoinRoot.root _ else 0

private lemma mvpoly_poly_eq_lem_1958 {t : ℕ} (h : t < N) :
    IsMvpolyPolyLtPred18 W t = algebraMap (MvPolynomial (Fin N) ℤ) (WittSubspaceNs508 W) (X ⟨t, h⟩) := by
  simp [IsMvpolyPolyLtPred18, h]

private lemma mvpoly_poly_inj_prop_lem_2 :
    Function.Injective (algebraMap (MvPolynomial (Fin N) ℤ) (WittSubspaceNs508 W)) := by
  rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin N) ℤ)
    (FractionRing (MvPolynomial (Fin N) ℤ)) (WittSubspaceNs508 W)]
  exact (algebraMap (FractionRing (MvPolynomial (Fin N) ℤ)) (WittSubspaceNs508 W)).injective.comp
    (IsFractionRing.injective _ _)

private lemma mvpoly_poly_eq_lem_2084 : CharZero (WittSubspaceNs508 W) :=
  charZero_of_injective_algebraMap (mvpoly_poly_inj_prop_lem_2 W)

private lemma poly_eq_of_mvpoly_lem_72 (Q : Polynomial (MvPolynomial (Fin N) ℤ)) :
    aeval (IsMvpolyPolyLtPred18 W) (mvpolyPolyProdDef N Q) = Polynomial.aeval (AdjoinRoot.root _ : WittSubspaceNs508 W) Q := by
  have hC : (aeval (IsMvpolyPolyLtPred18 W)).toRingHom.comp (rename (Fin.val : Fin N → ℕ)).toRingHom =
      algebraMap (MvPolynomial (Fin N) ℤ) (WittSubspaceNs508 W) := by
    refine MvPolynomial.ringHom_ext (fun z => by simp) (fun i => ?_)
    simp [IsMvpolyPolyLtPred18, i.2]
  have h := congrArg (fun φ : Polynomial (MvPolynomial (Fin N) ℤ) →+* WittSubspaceNs508 W => φ Q)
    (Polynomial.ringHom_ext (f := (aeval (IsMvpolyPolyLtPred18 W)).toRingHom.comp (mvpolyPolyProdDef N))
      (g := (Polynomial.aeval (AdjoinRoot.root _ : WittSubspaceNs508 W)).toRingHom)
      (fun r => by
        have := congrArg (fun φ => φ r) hC
        simpa [mvpolyPolyProdDef] using this)
      (by simp [mvpolyPolyProdDef, IsMvpolyPolyLtPred18]))
  simpa using h

private lemma supp_mem_of_mvpoly_poly_lem_22 (b : MvPolynomial (Fin N) ℤ) :
    rename (Fin.val : Fin N → ℕ) b ∈ supported ℤ (Set.Iio N) := by
  rw [mem_supported]
  refine (Finset.coe_subset.2 (vars_rename _ _)).trans ?_
  intro t ht
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ht
  obtain ⟨i, -, rfl⟩ := ht
  exact i.2

omit [Fact (Irreducible (W.map (algebraMap (MvPolynomial (Fin N) ℤ)
  (FractionRing (MvPolynomial (Fin N) ℤ)))))] in
private lemma supp_mem_of_mvpoly_poly_lem_30 (Q : Polynomial (MvPolynomial (Fin N) ℤ)) :
    mvpolyPolyProdDef N Q ∈ supported ℤ (Set.Iio (N + 1)) := by
  have hsub : supported ℤ (Set.Iio N) ≤ supported ℤ (Set.Iio (N + 1)) :=
    supported_mono (Set.Iio_subset_Iio (Nat.le_succ N))
  induction Q using Polynomial.induction_on with
  | C b => simpa [mvpolyPolyProdDef] using hsub (supp_mem_of_mvpoly_poly_lem_22 b)
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | monomial k b _ =>
    simp only [mvpolyPolyProdDef, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    exact Subalgebra.mul_mem _ (hsub (supp_mem_of_mvpoly_poly_lem_22 b))
      (Subalgebra.pow_mem _ (X_mem_supported.2 (by simp)) _)

private lemma polynomial_rings_exists_of_mvpoly_poly_lem_82 (f : MvPolynomial ℕ ℤ) (hf : f ∈ supported ℤ (Set.Iio (N + 1))) :
    ∃ Q, mvpolyPolyProdDef N Q = f := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    rcases Nat.lt_or_ge t N with h_eq_hyp_1834 | h_eq_hyp_1834
    · exact ⟨Polynomial.C (X ⟨t, h_eq_hyp_1834⟩), by simp [mvpolyPolyProdDef]⟩
    · have : t = N := by simp only [Set.mem_Iio] at ht; omega
      exact ⟨Polynomial.X, by simp [mvpolyPolyProdDef, this]⟩
  | algebraMap z => exact ⟨Polynomial.C (C z), by simp [mvpolyPolyProdDef]⟩
  | add x y _ _ hx hy =>
    obtain ⟨CoreArithmeticNs1878, rfl⟩ := hx
    obtain ⟨IsValProdExistsPred, rfl⟩ := hy
    exact ⟨CoreArithmeticNs1878 + IsValProdExistsPred, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨CoreArithmeticNs1878, rfl⟩ := hx
    obtain ⟨IsValProdExistsPred, rfl⟩ := hy
    exact ⟨CoreArithmeticNs1878 * IsValProdExistsPred, map_mul _ _ _⟩

private lemma polynomial_rings_dvd_of_mvpoly_poly_lem_30 (hW : W.Monic) (f : MvPolynomial ℕ ℤ)
    (hf : f ∈ supported ℤ (Set.Iio (N + 1))) (h0 : aeval (IsMvpolyPolyLtPred18 W) f = 0) :
    mvpolyPolyProdDef N W ∣ f := by
  obtain ⟨Q, rfl⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_82 f hf
  rw [poly_eq_of_mvpoly_lem_72,
    ← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin N) ℤ)),
    AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at h0
  refine map_dvd _ ?_
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hW]
  have hinj : Function.Injective (Polynomial.map (algebraMap (MvPolynomial (Fin N) ℤ)
      (FractionRing (MvPolynomial (Fin N) ℤ)))) :=
    Polynomial.map_injective _ (IsFractionRing.injective _ _)
  refine hinj ?_
  rw [Polynomial.map_modByMonic _ hW, Polynomial.map_zero]
  exact (Polynomial.modByMonic_eq_zero_iff_dvd (hW.map _)).2 h0

private lemma core_arithmetic_eq_lem_21128 (κ : WittSubspaceNs508 W) :
    ∃ D p : MvPolynomial ℕ ℤ, D ∈ supported ℤ (Set.Iio N) ∧ p ∈ supported ℤ (Set.Iio (N + 1)) ∧
      aeval (IsMvpolyPolyLtPred18 W) D ≠ 0 ∧ aeval (IsMvpolyPolyLtPred18 W) D * κ = aeval (IsMvpolyPolyLtPred18 W) p := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective κ
  obtain ⟨b, hb, h_le_hyp_8214⟩ := IsLocalization.integerNormalization_spec
    (nonZeroDivisors (MvPolynomial (Fin N) ℤ)) P
  set Q := IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin N) ℤ)) P
  refine ⟨rename Fin.val b, mvpolyPolyProdDef N Q, ?_, ?_, ?_, ?_⟩
  · exact supp_mem_of_mvpoly_poly_lem_22 b
  · exact supp_mem_of_mvpoly_poly_lem_30 Q
  · have : aeval (IsMvpolyPolyLtPred18 W) (rename (Fin.val : Fin N → ℕ) b) =
        algebraMap (MvPolynomial (Fin N) ℤ) (WittSubspaceNs508 W) b := by
      have := poly_eq_of_mvpoly_lem_72 W (Polynomial.C b)
      simpa [mvpolyPolyProdDef] using this
    rw [this]
    exact fun h => nonZeroDivisors.ne_zero hb
      ((map_eq_zero_iff _ (mvpoly_poly_inj_prop_lem_2 W)).1 h)
  · have h1 : aeval (IsMvpolyPolyLtPred18 W) (rename (Fin.val : Fin N → ℕ) b) =
        algebraMap (MvPolynomial (Fin N) ℤ) (WittSubspaceNs508 W) b := by
      have := poly_eq_of_mvpoly_lem_72 W (Polynomial.C b)
      simpa [mvpolyPolyProdDef] using this
    rw [h1, poly_eq_of_mvpoly_lem_72,
      ← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin N) ℤ)), h_le_hyp_8214,
      AdjoinRoot.aeval_eq, Algebra.smul_def, map_mul]
    rfl

end WittSubspaceNs508

section h_step_hyp_25486

variable {a n : ℕ} (W : Polynomial (MvPolynomial (Fin (a + n)) ℤ))
  [Fact (Irreducible (W.map (algebraMap (MvPolynomial (Fin (a + n)) ℤ)
    (FractionRing (MvPolynomial (Fin (a + n)) ℤ)))))]

attribute [local instance] mvpoly_poly_eq_lem_2084
attribute [local instance 2000] Ring.toIntAlgebra

private def polynomialRingsDef_860 : Fin a ⊕ Fin n → WittSubspaceNs508 W := fun i =>
  IsMvpolyPolyLtPred18 W (Sum.elim (fun i : Fin a => (i : ℕ)) (fun j : Fin n => a + j) i)

private lemma mvpoly_poly_eq_lem_2100 : polynomialRingsDef_860 W =
    algebraMap (MvPolynomial (Fin (a + n)) ℤ) (WittSubspaceNs508 W) ∘ X ∘ finSumFinEquiv := by
  funext i
  rcases i with i | j
  · change IsMvpolyPolyLtPred18 W i = _
    rw [mvpoly_poly_eq_lem_1958 W (by omega)]
    rfl
  · change IsMvpolyPolyLtPred18 W (a + j) = _
    rw [mvpoly_poly_eq_lem_1958 W (by omega)]
    rfl

private lemma polynomial_rings_eq_lem_4666 : AlgebraicIndependent ℚ (polynomialRingsDef_860 W) := by
  have : IsScalarTower ℤ ℚ (WittSubspaceNs508 W) := IsScalarTower.of_algebraMap_eq fun z => by simp
  have IsConvexMeasureExistsPred82 : AlgebraicIndependent ℤ (polynomialRingsDef_860 W) := by
    rw [mvpoly_poly_eq_lem_2100]
    exact ((MvPolynomial.algebraicIndependent_X (R := ℤ) (σ := Fin (a + n))).map'
      (f := IsScalarTower.toAlgHom ℤ (MvPolynomial (Fin (a + n)) ℤ) (WittSubspaceNs508 W))
      (mvpoly_poly_inj_prop_lem_2 W)).comp _ finSumFinEquiv.injective
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic (R := ℤ) (S := ℚ) (nonZeroDivisors ℤ)
  exact IsConvexMeasureExistsPred82.extendScalars ℚ

private lemma artin_galois_mem_of_mvpoly_poly_lem_112 (f : MvPolynomial ℕ ℤ) (hf : f ∈ supported ℤ (Set.Iio (a + n + 1))) :
    aeval (IsMvpolyPolyLtPred18 W) f ∈ gen fun o : Option (Fin a ⊕ Fin n) =>
      o.elim (AdjoinRoot.root _ : WittSubspaceNs508 W) (polynomialRingsDef_860 W) := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    refine IntermediateField.subset_adjoin _ _ ?_
    rcases Nat.lt_or_ge t (a + n) with h_eq_hyp_1834 | h_eq_hyp_1834
    · rcases Nat.lt_or_ge t a with core_arithmetic_prop_lem_2528 | core_arithmetic_prop_lem_2528
      · exact ⟨some (Sum.inl ⟨t, core_arithmetic_prop_lem_2528⟩), by simp [polynomialRingsDef_860]⟩
      · refine ⟨some (Sum.inr ⟨t - a, by omega⟩), ?_⟩
        simp only [Option.elim_some, polynomialRingsDef_860, Sum.elim_inr, aeval_X]
        congr 1
        omega
    · have : t = a + n := by simp only [Set.mem_Iio] at ht; omega
      exact ⟨none, by simp [this, IsMvpolyPolyLtPred18]⟩
  | algebraMap z => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

private lemma polynomial_rings_eq_lem_188 : (gen fun o : Option (Fin a ⊕ Fin n) =>
    o.elim (AdjoinRoot.root _ : WittSubspaceNs508 W) (polynomialRingsDef_860 W)) = ⊤ := by
  refine eq_top_iff.2 fun κ _ => ?_
  obtain ⟨D, p, hD, hp, hD0, h_step_hyp_15138⟩ := core_arithmetic_eq_lem_21128 W κ
  have hD' : D ∈ supported ℤ (Set.Iio (a + n + 1)) :=
    supported_mono (Set.Iio_subset_Iio (Nat.le_succ _)) hD
  have : κ = aeval (IsMvpolyPolyLtPred18 W) p / aeval (IsMvpolyPolyLtPred18 W) D := by
    rw [eq_div_iff hD0, mul_comm]
    exact h_step_hyp_15138
  rw [this]
  exact div_mem (artin_galois_mem_of_mvpoly_poly_lem_112 W p hp) (artin_galois_mem_of_mvpoly_poly_lem_112 W D hD')

private lemma polynomial_rings_prop_lem_862 (hW : W.Monic) :
    IsAlgebraic (gen (polynomialRingsDef_860 W)) (AdjoinRoot.root _ : WittSubspaceNs508 W) := by
  have hmem : ∀ r : MvPolynomial (Fin (a + n)) ℤ,
      algebraMap _ (WittSubspaceNs508 W) r ∈ gen (polynomialRingsDef_860 W) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C z =>
      have : algebraMap (MvPolynomial (Fin (a + n)) ℤ) (WittSubspaceNs508 W) (C z) = (z : WittSubspaceNs508 W) := by
        simp
      rw [this]
      exact intCast_mem _ z
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨finSumFinEquiv.symm i, ?_⟩)
      rw [mvpoly_poly_eq_lem_2100]
      simp
  let φ := (algebraMap (MvPolynomial (Fin (a + n)) ℤ) (WittSubspaceNs508 W)).codRestrict
    (gen (polynomialRingsDef_860 W)) hmem
  refine ⟨W.map φ, (hW.map φ).ne_zero, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have : (algebraMap (gen (polynomialRingsDef_860 W)) (WittSubspaceNs508 W)).comp φ =
      algebraMap (MvPolynomial (Fin (a + n)) ℤ) (WittSubspaceNs508 W) := RingHom.ext fun r => rfl
  rw [this, ← Polynomial.aeval_def,
    ← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin (a + n)) ℤ)),
    AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

end h_step_hyp_25486

attribute [local instance 2000] Ring.toIntAlgebra in
private lemma sum_exists_lem_156 (hP : MvpolyPolySuppStruct8) (hA : PolynomialRingsStruct268) (a n : ℕ)
    (W : Polynomial (MvPolynomial (Fin (a + n)) ℤ)) (hW : W.Monic)
    (hirr : Irreducible (W.map (algebraMap (MvPolynomial (Fin (a + n)) ℤ)
      (FractionRing (MvPolynomial (Fin (a + n)) ℤ))))) :
    ∃ P : PolynomialRingsNs1712, mvpolyPolyDef_154 P.1 = mvpolyPolyProdDef (a + n) W ∧ P.check a (a + n) = true := by
  have : Fact (Irreducible (W.map (algebraMap (MvPolynomial (Fin (a + n)) ℤ)
      (FractionRing (MvPolynomial (Fin (a + n)) ℤ))))) := ⟨hirr⟩
  have : CharZero (WittSubspaceNs508 W) := mvpoly_poly_eq_lem_2084 W
  obtain ⟨J, A, hcomp⟩ := hA (WittSubspaceNs508 W) a n (polynomialRingsDef_860 W) (AdjoinRoot.root _)
    (polynomial_rings_eq_lem_4666 W) (polynomial_rings_prop_lem_862 W hW) (polynomial_rings_eq_lem_188 W)
  exact hP (WittSubspaceNs508 W) a n (IsMvpolyPolyLtPred18 W) (mvpolyPolyProdDef (a + n) W) (supp_mem_of_mvpoly_poly_lem_30 W)
    (by
      rw [poly_eq_of_mvpoly_lem_72,
        ← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin (a + n)) ℤ)),
        AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    (polynomial_rings_dvd_of_mvpoly_poly_lem_30 W hW) (core_arithmetic_eq_lem_21128 W) J A hcomp

private lemma polynomial_rings_eq_lem_196 (hL : IsMvpolyPolyDerivIffPred) (c : List PolynomialRingsNs1712) :
    mvpolyPolyDef_154 (c.foldr (fun P q => P.1.mul q) [(false, [])]) =
      (c.map fun P => mvpolyPolyDef_154 P.1).prod := by
  induction c with
  | nil => simp [SearchProcedure.val]
  | cons P c ih => simp [deriv_eq_lem_276 hL, ih]

private lemma polynomial_rings_exists_lem_278 (hL : IsMvpolyPolyDerivIffPred) (hP : MvpolyPolySuppStruct8) (hA : PolynomialRingsStruct268) (a n : ℕ)
    (w : List SearchProcedure) :
    ∃ c, polynomialRingsDef_118 (a, n, w) c = true := by
  obtain ⟨W, hW, h_step_hyp_18994⟩ := mvpoly_poly_eq_lem_398 hL (a + n) w
  obtain ⟨MatrixLinearNs2862, mvpoly_poly_tot_deg_le_lem_206, hWs⟩ := poly_nat_deg_eq_zero_of_irred_lem (a + n) W hW
  have hP : ∀ V ∈ MatrixLinearNs2862, ∃ P : PolynomialRingsNs1712, mvpolyPolyDef_154 P.1 = mvpolyPolyProdDef (a + n) V ∧
      P.check a (a + n) = true := fun V hV => sum_exists_lem_156 hP hA a n V (hWs V hV).1 (hWs V hV).2
  obtain ⟨c, hc1, norm_le_lem_26⟩ : ∃ c : List PolynomialRingsNs1712, c.map (fun P => mvpolyPolyDef_154 P.1) =
      MatrixLinearNs2862.map (mvpolyPolyProdDef (a + n)) ∧ ∀ P ∈ c, P.check a (a + n) = true := by
    clear mvpoly_poly_tot_deg_le_lem_206 hWs
    induction MatrixLinearNs2862 with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons V MatrixLinearNs2862 ih =>
      obtain ⟨P, h1, h2⟩ := hP V List.mem_cons_self
      obtain ⟨c, hc1, norm_le_lem_26⟩ := ih fun V' h => hP V' (List.mem_cons_of_mem _ h)
      refine ⟨P :: c, by simp [h1, hc1], ?_⟩
      intro P' hP'
      rcases List.mem_cons.1 hP' with rfl | hP'
      · exact h2
      · exact norm_le_lem_26 P' hP'
  refine ⟨c, ?_⟩
  simp only [polynomialRingsDef_118, Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_, norm_le_lem_26⟩
  rw [mvpoly_poly_iff_lem_180 hL, artin_galois_eq_lem_5564 hL, sub_eq_zero, polynomial_rings_eq_lem_196 hL, hc1, ← map_list_prod,
    mvpoly_poly_tot_deg_le_lem_206, h_step_hyp_18994]

end WittSubspaceWeightNs6

theorem abs_eq_lem_1402 : IsPolynomialRingsEqPred1020 := by
  intro hP hL hA i
  rcases h : (decode i : Option (ℕ × ℕ × List SearchProcedure)) with _ | ⟨a, n, w⟩
  · exact ⟨0, by simp [polynomialRingsDef_86, h]⟩
  · obtain ⟨c, hc⟩ := polynomial_rings_exists_lem_278 hL hP hA a n w
    exact ⟨encode c, by simp [polynomialRingsDef_86, h, hc]⟩

end Arithmetic2.V.SchemeSetting
