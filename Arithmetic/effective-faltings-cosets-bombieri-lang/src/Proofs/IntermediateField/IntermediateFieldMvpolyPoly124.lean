module

public import Proofs.MvPolynomial.MvpolyAeval8

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.aux_sym_956

open MvPolynomial Encodable aux_sym_5167.V.aux_sym_7037

private abbrev mvpolyDef_34 (p : AuxNs44) : MvPolynomial ℕ ℤ := p.val X

section Laws

variable (hL : mvpolyCoeffMultisetDef)
include hL

private lemma aux_eq_lem_1834 (p q : AuxNs44) : mvpolyDef_34 (p ++ q) = mvpolyDef_34 p + mvpolyDef_34 q :=
  (hL p q).1

private lemma aux_eq_lem_8878 (p q : AuxNs44) : mvpolyDef_34 (p.aux_sym_60 q) = mvpolyDef_34 p - mvpolyDef_34 q :=
  (hL p q).2.1

private lemma aux_eq_lem_4656 (p q : AuxNs44) : mvpolyDef_34 (p.mul q) = mvpolyDef_34 p * mvpolyDef_34 q :=
  (hL p q).2.2.1

private lemma aux_iff_lem_2060 (p : AuxNs44) : p.auxDef_130 = true ↔ mvpolyDef_34 p = 0 :=
  (hL p p).2.2.2.2.1

end Laws

section AuxNs5739

private abbrev aux_sym_131 (N : ℕ) : Polynomial (MvPolynomial (Fin N) ℤ) →+* MvPolynomial ℕ ℤ :=
  Polynomial.eval₂RingHom (rename (Fin.val : Fin N → ℕ)).toRingHom (X N)

private def mvpolySumProdDef (N : ℕ) (c : AuxNs44) : MvPolynomial (Fin N) ℤ :=
  (c.map fun m => (if m.1 then -1 else 1) *
    ((m.2.filter (· < N)).map fun i => if h : i < N then X ⟨i, h⟩ else 1).prod).sum

private lemma list_lt_lem (N k : ℕ) (c : AuxNs44) :
    mvpolyDef_34 (c.map fun m => (m.1, m.2.filter (· < N) ++ List.replicate k N)) =
      rename (Fin.val : Fin N → ℕ) (mvpolySumProdDef N c) * X N ^ k := by
  simp only [mvpolyDef_34, AuxNs44.val, mvpolySumProdDef, map_list_sum, List.map_map, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  have aux_sym_8200 : rename (Fin.val : Fin N → ℕ) (((m.2.filter (· < N)).map
      fun i => if h : i < N then (X ⟨i, h⟩ : MvPolynomial (Fin N) ℤ) else 1).prod) =
      ((m.2.filter (· < N)).map X).prod := by
    rw [map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have : i < N := by simpa using (List.mem_filter.1 hi).2
    simp [this]
  simp only [Function.comp_apply, List.map_append, List.prod_append, List.map_replicate,
    List.prod_replicate, map_mul, aux_sym_8200]
  split_ifs <;> simp

private lemma sum_eq_of_list_lem_17 (hL : mvpolyCoeffMultisetDef) {α : Type} (l : List α) (g : α → AuxNs44) :
    mvpolyDef_34 (l.flatMap g) = (l.map fun x => mvpolyDef_34 (g x)).sum := by
  induction l with
  | nil => simp [AuxNs44.val]
  | cons x l ih => rw [List.flatMap_cons, aux_eq_lem_1834 hL, ih, List.map_cons, List.sum_cons]

private lemma sum_lt_of_poly_list_lem {R : Type} [CommRing R] (l : List (Polynomial R)) (n : ℕ)
    (h : ∀ p ∈ l, p.degree < n) : l.sum.degree < n := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.sum_cons]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (h p List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem _ hq)))

private lemma mvpoly_poly_eq_of_list_lem (hL : mvpolyCoeffMultisetDef) (N : ℕ) (w : List AuxNs44) :
    ∃ W : Polynomial (MvPolynomial (Fin N) ℤ),
      W.Monic ∧ aux_sym_131 N W = mvpolyDef_34 (AuxNs44.aux_decl_332 N w) := by
  refine ⟨Polynomial.X ^ w.length + (w.zipIdx.map fun c =>
    Polynomial.C (mvpolySumProdDef N c.1) * Polynomial.X ^ c.2).sum, ?_, ?_⟩
  · refine Polynomial.monic_X_pow_add (sum_lt_of_poly_list_lem _ _ fun p hp => ?_)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
    have hk : c.2 < w.length := by
      have := List.mem_zipIdx hc
      omega
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by exact_mod_cast hk)
  · rw [AuxNs44.aux_decl_332, show ∀ (x : Bool × List ℕ) (l : AuxNs44), x :: l = [x] ++ l from fun _ _ => rfl,
      aux_eq_lem_1834 hL, sum_eq_of_list_lem_17 hL]
    simp only [aux_sym_131, map_add, map_pow, map_list_sum, List.map_map, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X]
    congr 1
    · simp [AuxNs44.val, List.prod_replicate]
    · congr 1
      refine List.map_congr_left fun c _ => ?_
      rw [list_lt_lem]
      simp

private lemma poly_lem_119 (N : ℕ) (W : Polynomial (MvPolynomial (Fin N) ℤ))
    (hW : W.Monic) : ∃ aux_sym_10804 : List (Polynomial (MvPolynomial (Fin N) ℤ)), aux_sym_10804.prod = W ∧
      ∀ V ∈ aux_sym_10804, V.Monic ∧ Irreducible (V.map (algebraMap (MvPolynomial (Fin N) ℤ)
        (FractionRing (MvPolynomial (Fin N) ℤ)))) := by
  classical
  induction h : W.natDegree using Nat.strong_induction_on generalizing W with
  | _ d ih =>
  by_cases hd : W.natDegree = 0
  · exact ⟨[], by simp [hW.natDegree_eq_zero.1 hd], by simp⟩
  set F := FractionRing (MvPolynomial (Fin N) ℤ)
  have aux_sym_5060 : (W.map (algebraMap (MvPolynomial (Fin N) ℤ) F)).natDegree = W.natDegree :=
    hW.natDegree_map _
  have h_step_13830 : ¬ IsUnit (W.map (algebraMap (MvPolynomial (Fin N) ℤ) F)) := by
    intro hu
    exact hd (by rw [← aux_sym_5060]; exact Polynomial.natDegree_eq_zero_of_isUnit hu)
  obtain ⟨g, hg, h_step_11129⟩ := WfDvdMonoid.exists_irreducible_factor h_step_13830
    ((hW.map _).ne_zero)
  have : Fact (Irreducible g) := ⟨hg⟩
  set ϑ := AdjoinRoot.root g
  have aux_sym_4395 : Polynomial.aeval ϑ W = 0 := by
    obtain ⟨q, hq⟩ := h_step_11129
    have : Polynomial.aeval ϑ (W.map (algebraMap (MvPolynomial (Fin N) ℤ) F)) = 0 := by
      rw [hq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    rwa [Polynomial.aeval_map_algebraMap] at this
  have hint : IsIntegral (MvPolynomial (Fin N) ℤ) ϑ := ⟨W, hW, aux_sym_4395⟩
  set m := minpoly (MvPolynomial (Fin N) ℤ) ϑ
  have hm : m.Monic := minpoly.monic hint
  have : Module.IsTorsionFree (MvPolynomial (Fin N) ℤ) (AdjoinRoot g) := by
    rw [Module.isTorsionFree_iff_algebraMap_injective,
      IsScalarTower.algebraMap_eq (MvPolynomial (Fin N) ℤ) F (AdjoinRoot g)]
    exact (algebraMap F (AdjoinRoot g)).injective.comp (IsFractionRing.injective _ F)
  obtain ⟨V, hV⟩ := minpoly.isIntegrallyClosed_dvd hint aux_sym_4395
  have h_step_6005 : V.Monic := by
    rw [hV] at hW
    exact hm.of_mul_monic_left hW
  have aux_sym_8921 : V.natDegree < d := by
    have h1 : W.natDegree = m.natDegree + V.natDegree := by
      rw [hV]; exact hm.natDegree_mul h_step_6005
    have h2 : 0 < m.natDegree := minpoly.natDegree_pos hint
    omega
  obtain ⟨aux_sym_10804, hWs, aux_sym_3246⟩ := ih _ aux_sym_8921 V h_step_6005 rfl
  refine ⟨m :: aux_sym_10804, by rw [List.prod_cons, hWs, hV], ?_⟩
  intro V' hV'
  rcases List.mem_cons.1 hV' with rfl | hV'
  · refine ⟨hm, ?_⟩
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' F hint]
    exact minpoly.irreducible (IsIntegral.tower_top hint)
  · exact aux_sym_3246 V' hV'


section AuxNs3092

attribute [local instance 2000] Ring.toIntAlgebra

variable {N : ℕ} (W : Polynomial (MvPolynomial (Fin N) ℤ))

private abbrev AuxNs3092 : Type := AdjoinRoot (W.map (algebraMap (MvPolynomial (Fin N) ℤ)
  (FractionRing (MvPolynomial (Fin N) ℤ))))

variable [Fact (Irreducible (W.map (algebraMap (MvPolynomial (Fin N) ℤ)
  (FractionRing (MvPolynomial (Fin N) ℤ)))))]

private def mvpolyAlgHomDef_10 (t : ℕ) : AuxNs3092 W :=
  if h : t < N then algebraMap (MvPolynomial (Fin N) ℤ) (AuxNs3092 W) (X ⟨t, h⟩)
  else if t = N then AdjoinRoot.root _ else 0

private lemma mvpoly_alg_hom_eq_lem_52 {t : ℕ} (h : t < N) :
    mvpolyAlgHomDef_10 W t = algebraMap (MvPolynomial (Fin N) ℤ) (AuxNs3092 W) (X ⟨t, h⟩) := by
  simp [mvpolyAlgHomDef_10, h]

private lemma mvpoly_alg_hom_injective_lem :
    Function.Injective (algebraMap (MvPolynomial (Fin N) ℤ) (AuxNs3092 W)) := by
  rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin N) ℤ)
    (FractionRing (MvPolynomial (Fin N) ℤ)) (AuxNs3092 W)]
  exact (algebraMap (FractionRing (MvPolynomial (Fin N) ℤ)) (AuxNs3092 W)).injective.comp
    (IsFractionRing.injective _ _)

private lemma aux_lem_26361 : CharZero (AuxNs3092 W) :=
  charZero_of_injective_algebraMap (mvpoly_alg_hom_injective_lem W)

private lemma poly_aeval_eq_of_mvpoly_lem_11 (Q : Polynomial (MvPolynomial (Fin N) ℤ)) :
    aeval (mvpolyAlgHomDef_10 W) (aux_sym_131 N Q) = Polynomial.aeval (AdjoinRoot.root _ : AuxNs3092 W) Q := by
  have hC : (aeval (mvpolyAlgHomDef_10 W)).toRingHom.comp (rename (Fin.val : Fin N → ℕ)).toRingHom =
      algebraMap (MvPolynomial (Fin N) ℤ) (AuxNs3092 W) := by
    refine MvPolynomial.ringHom_ext (fun z => by simp) (fun i => ?_)
    simp [mvpolyAlgHomDef_10, i.2]
  have h := congrArg (fun φ : Polynomial (MvPolynomial (Fin N) ℤ) →+* AuxNs3092 W => φ Q)
    (Polynomial.ringHom_ext (f := (aeval (mvpolyAlgHomDef_10 W)).toRingHom.comp (aux_sym_131 N))
      (g := (Polynomial.aeval (AdjoinRoot.root _ : AuxNs3092 W)).toRingHom)
      (fun r => by
        have := congrArg (fun φ => φ r) hC
        simpa [aux_sym_131] using this)
      (by simp [aux_sym_131, mvpolyAlgHomDef_10]))
  simpa using h

private lemma mem_of_mvpoly_lem_70 (b : MvPolynomial (Fin N) ℤ) :
    rename (Fin.val : Fin N → ℕ) b ∈ supported ℤ (Set.Iio N) := by
  rw [mem_supported]
  refine (Finset.coe_subset.2 (vars_rename _ _)).trans ?_
  intro t ht
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ht
  obtain ⟨i, -, rfl⟩ := ht
  exact i.2

omit [Fact (Irreducible (W.map (algebraMap (MvPolynomial (Fin N) ℤ)
  (FractionRing (MvPolynomial (Fin N) ℤ)))))] in
private lemma mem_of_mvpoly_poly_lem_12 (Q : Polynomial (MvPolynomial (Fin N) ℤ)) :
    aux_sym_131 N Q ∈ supported ℤ (Set.Iio (N + 1)) := by
  have hsub : supported ℤ (Set.Iio N) ≤ supported ℤ (Set.Iio (N + 1)) :=
    supported_mono (Set.Iio_subset_Iio (Nat.le_succ N))
  induction Q using Polynomial.induction_on with
  | C b => simpa [aux_sym_131] using hsub (mem_of_mvpoly_lem_70 b)
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | monomial k b _ =>
    simp only [aux_sym_131, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    exact Subalgebra.mul_mem _ (hsub (mem_of_mvpoly_lem_70 b))
      (Subalgebra.pow_mem _ (X_mem_supported.2 (by simp)) _)

private lemma eq_of_mvpoly_lem_217 (f : MvPolynomial ℕ ℤ) (hf : f ∈ supported ℤ (Set.Iio (N + 1))) :
    ∃ Q, aux_sym_131 N Q = f := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    rcases Nat.lt_or_ge t N with h_step_10498 | h_step_10498
    · exact ⟨Polynomial.C (X ⟨t, h_step_10498⟩), by simp [aux_sym_131]⟩
    · have : t = N := by simp only [Set.mem_Iio] at ht; omega
      exact ⟨Polynomial.X, by simp [aux_sym_131, this]⟩
  | algebraMap z => exact ⟨Polynomial.C (C z), by simp [aux_sym_131]⟩
  | add x y _ _ hx hy =>
    obtain ⟨aux_sym_4884, rfl⟩ := hx
    obtain ⟨aux_sym_6486, rfl⟩ := hy
    exact ⟨aux_sym_4884 + aux_sym_6486, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨aux_sym_4884, rfl⟩ := hx
    obtain ⟨aux_sym_6486, rfl⟩ := hy
    exact ⟨aux_sym_4884 * aux_sym_6486, map_mul _ _ _⟩

private lemma of_mvpoly_poly_lem_81 (hW : W.Monic) (f : MvPolynomial ℕ ℤ)
    (hf : f ∈ supported ℤ (Set.Iio (N + 1))) (h0 : aeval (mvpolyAlgHomDef_10 W) f = 0) :
    aux_sym_131 N W ∣ f := by
  obtain ⟨Q, rfl⟩ := eq_of_mvpoly_lem_217 f hf
  rw [poly_aeval_eq_of_mvpoly_lem_11,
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

private lemma aux_lem_27294 (κ : AuxNs3092 W) :
    ∃ D p : MvPolynomial ℕ ℤ, D ∈ supported ℤ (Set.Iio N) ∧ p ∈ supported ℤ (Set.Iio (N + 1)) ∧
      aeval (mvpolyAlgHomDef_10 W) D ≠ 0 ∧ aeval (mvpolyAlgHomDef_10 W) D * κ = aeval (mvpolyAlgHomDef_10 W) p := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective κ
  obtain ⟨b, hb, h_step_29513⟩ := IsLocalization.integerNormalization_spec
    (nonZeroDivisors (MvPolynomial (Fin N) ℤ)) P
  set Q := IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin N) ℤ)) P
  refine ⟨rename Fin.val b, aux_sym_131 N Q, ?_, ?_, ?_, ?_⟩
  · exact mem_of_mvpoly_lem_70 b
  · exact mem_of_mvpoly_poly_lem_12 Q
  · have : aeval (mvpolyAlgHomDef_10 W) (rename (Fin.val : Fin N → ℕ) b) =
        algebraMap (MvPolynomial (Fin N) ℤ) (AuxNs3092 W) b := by
      have := poly_aeval_eq_of_mvpoly_lem_11 W (Polynomial.C b)
      simpa [aux_sym_131] using this
    rw [this]
    exact fun h => nonZeroDivisors.ne_zero hb
      ((map_eq_zero_iff _ (mvpoly_alg_hom_injective_lem W)).1 h)
  · have h1 : aeval (mvpolyAlgHomDef_10 W) (rename (Fin.val : Fin N → ℕ) b) =
        algebraMap (MvPolynomial (Fin N) ℤ) (AuxNs3092 W) b := by
      have := poly_aeval_eq_of_mvpoly_lem_11 W (Polynomial.C b)
      simpa [aux_sym_131] using this
    rw [h1, poly_aeval_eq_of_mvpoly_lem_11,
      ← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin N) ℤ)), h_step_29513,
      AdjoinRoot.aeval_eq, Algebra.smul_def, map_mul]
    rfl

end AuxNs3092

section h_step_22541

variable {a n : ℕ} (W : Polynomial (MvPolynomial (Fin (a + n)) ℤ))
  [Fact (Irreducible (W.map (algebraMap (MvPolynomial (Fin (a + n)) ℤ)
    (FractionRing (MvPolynomial (Fin (a + n)) ℤ)))))]

attribute [local instance] aux_lem_26361
attribute [local instance 2000] Ring.toIntAlgebra

private def auxDef_9607 : Fin a ⊕ Fin n → AuxNs3092 W := fun i =>
  mvpolyAlgHomDef_10 W (Sum.elim (fun i : Fin a => (i : ℕ)) (fun j : Fin n => a + j) i)

private lemma mvpoly_alg_hom_lem_26 : auxDef_9607 W =
    algebraMap (MvPolynomial (Fin (a + n)) ℤ) (AuxNs3092 W) ∘ X ∘ finSumFinEquiv := by
  funext i
  rcases i with i | j
  · change mvpolyAlgHomDef_10 W i = _
    rw [mvpoly_alg_hom_eq_lem_52 W (by omega)]
    rfl
  · change mvpolyAlgHomDef_10 W (a + j) = _
    rw [mvpoly_alg_hom_eq_lem_52 W (by omega)]
    rfl

private lemma aux_lem_21160 : AlgebraicIndependent ℚ (auxDef_9607 W) := by
  have : IsScalarTower ℤ ℚ (AuxNs3092 W) := IsScalarTower.of_algebraMap_eq fun z => by simp
  have aux_sym_5944 : AlgebraicIndependent ℤ (auxDef_9607 W) := by
    rw [mvpoly_alg_hom_lem_26]
    exact ((MvPolynomial.algebraicIndependent_X (R := ℤ) (σ := Fin (a + n))).map'
      (f := IsScalarTower.toAlgHom ℤ (MvPolynomial (Fin (a + n)) ℤ) (AuxNs3092 W))
      (mvpoly_alg_hom_injective_lem W)).comp _ finSumFinEquiv.injective
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic (R := ℤ) (S := ℚ) (nonZeroDivisors ℤ)
  exact aux_sym_5944.extendScalars ℚ

private lemma aeval_mem_lem_26 (f : MvPolynomial ℕ ℤ) (hf : f ∈ supported ℤ (Set.Iio (a + n + 1))) :
    aeval (mvpolyAlgHomDef_10 W) f ∈ gen fun o : Option (Fin a ⊕ Fin n) =>
      o.elim (AdjoinRoot.root _ : AuxNs3092 W) (auxDef_9607 W) := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    refine IntermediateField.subset_adjoin _ _ ?_
    rcases Nat.lt_or_ge t (a + n) with h_step_10498 | h_step_10498
    · rcases Nat.lt_or_ge t a with aux_sym_7163 | aux_sym_7163
      · exact ⟨some (Sum.inl ⟨t, aux_sym_7163⟩), by simp [auxDef_9607]⟩
      · refine ⟨some (Sum.inr ⟨t - a, by omega⟩), ?_⟩
        simp only [Option.elim_some, auxDef_9607, Sum.elim_inr, aeval_X]
        congr 1
        omega
    · have : t = a + n := by simp only [Set.mem_Iio] at ht; omega
      exact ⟨none, by simp [this, mvpolyAlgHomDef_10]⟩
  | algebraMap z => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

private lemma option_eq_lem_2 : (gen fun o : Option (Fin a ⊕ Fin n) =>
    o.elim (AdjoinRoot.root _ : AuxNs3092 W) (auxDef_9607 W)) = ⊤ := by
  refine eq_top_iff.2 fun κ _ => ?_
  obtain ⟨D, p, hD, hp, hD0, h_step_13365⟩ := aux_lem_27294 W κ
  have hD' : D ∈ supported ℤ (Set.Iio (a + n + 1)) :=
    supported_mono (Set.Iio_subset_Iio (Nat.le_succ _)) hD
  have : κ = aeval (mvpolyAlgHomDef_10 W) p / aeval (mvpolyAlgHomDef_10 W) D := by
    rw [eq_div_iff hD0, mul_comm]
    exact h_step_13365
  rw [this]
  exact div_mem (aeval_mem_lem_26 W p hp) (aeval_mem_lem_26 W D hD')

private lemma aux_lem_13605 (hW : W.Monic) :
    IsAlgebraic (gen (auxDef_9607 W)) (AdjoinRoot.root _ : AuxNs3092 W) := by
  have hmem : ∀ r : MvPolynomial (Fin (a + n)) ℤ,
      algebraMap _ (AuxNs3092 W) r ∈ gen (auxDef_9607 W) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C z =>
      have : algebraMap (MvPolynomial (Fin (a + n)) ℤ) (AuxNs3092 W) (C z) = (z : AuxNs3092 W) := by
        simp
      rw [this]
      exact intCast_mem _ z
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨finSumFinEquiv.symm i, ?_⟩)
      rw [mvpoly_alg_hom_lem_26]
      simp
  let φ := (algebraMap (MvPolynomial (Fin (a + n)) ℤ) (AuxNs3092 W)).codRestrict
    (gen (auxDef_9607 W)) hmem
  refine ⟨W.map φ, (hW.map φ).ne_zero, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have : (algebraMap (gen (auxDef_9607 W)) (AuxNs3092 W)).comp φ =
      algebraMap (MvPolynomial (Fin (a + n)) ℤ) (AuxNs3092 W) := RingHom.ext fun r => rfl
  rw [this, ← Polynomial.aeval_def,
    ← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin (a + n)) ℤ)),
    AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

end h_step_22541

attribute [local instance 2000] Ring.toIntAlgebra in
private lemma aux_lem_14807 (hP : mvpolyAevalDef_48) (hA : auxDef_8338) (a n : ℕ)
    (W : Polynomial (MvPolynomial (Fin (a + n)) ℤ)) (hW : W.Monic)
    (hirr : Irreducible (W.map (algebraMap (MvPolynomial (Fin (a + n)) ℤ)
      (FractionRing (MvPolynomial (Fin (a + n)) ℤ))))) :
    ∃ P : AuxNs5049, mvpolyDef_34 P.1 = aux_sym_131 (a + n) W ∧ P.check a (a + n) = true := by
  have : Fact (Irreducible (W.map (algebraMap (MvPolynomial (Fin (a + n)) ℤ)
      (FractionRing (MvPolynomial (Fin (a + n)) ℤ))))) := ⟨hirr⟩
  have : CharZero (AuxNs3092 W) := aux_lem_26361 W
  obtain ⟨J, A, hcomp⟩ := hA (AuxNs3092 W) a n (auxDef_9607 W) (AdjoinRoot.root _)
    (aux_lem_21160 W) (aux_lem_13605 W hW) (option_eq_lem_2 W)
  exact hP (AuxNs3092 W) a n (mvpolyAlgHomDef_10 W) (aux_sym_131 (a + n) W) (mem_of_mvpoly_poly_lem_12 W)
    (by
      rw [poly_aeval_eq_of_mvpoly_lem_11,
        ← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin (a + n)) ℤ)),
        AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    (of_mvpoly_poly_lem_81 W hW) (aux_lem_27294 W) J A hcomp

private lemma prod_of_list_lem (hL : mvpolyCoeffMultisetDef) (c : List AuxNs5049) :
    mvpolyDef_34 (c.foldr (fun P q => P.1.mul q) [(false, [])]) =
      (c.map fun P => mvpolyDef_34 P.1).prod := by
  induction c with
  | nil => simp [AuxNs44.val]
  | cons P c ih => simp [aux_eq_lem_4656 hL, ih]

private lemma eq_of_list_lem_50 (hL : mvpolyCoeffMultisetDef) (hP : mvpolyAevalDef_48) (hA : auxDef_8338) (a n : ℕ)
    (w : List AuxNs44) :
    ∃ c, listDef_16 (a, n, w) c = true := by
  obtain ⟨W, hW, h_step_16790⟩ := mvpoly_poly_eq_of_list_lem hL (a + n) w
  obtain ⟨aux_sym_10804, aux_sym_8200, hWs⟩ := poly_lem_119 (a + n) W hW
  have hP : ∀ V ∈ aux_sym_10804, ∃ P : AuxNs5049, mvpolyDef_34 P.1 = aux_sym_131 (a + n) V ∧
      P.check a (a + n) = true := fun V hV => aux_lem_14807 hP hA a n V (hWs V hV).1 (hWs V hV).2
  obtain ⟨c, hc1, aux_sym_514⟩ : ∃ c : List AuxNs5049, c.map (fun P => mvpolyDef_34 P.1) =
      aux_sym_10804.map (aux_sym_131 (a + n)) ∧ ∀ P ∈ c, P.check a (a + n) = true := by
    clear aux_sym_8200 hWs
    induction aux_sym_10804 with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons V aux_sym_10804 ih =>
      obtain ⟨P, h1, h2⟩ := hP V List.mem_cons_self
      obtain ⟨c, hc1, aux_sym_514⟩ := ih fun V' h => hP V' (List.mem_cons_of_mem _ h)
      refine ⟨P :: c, by simp [h1, hc1], ?_⟩
      intro P' hP'
      rcases List.mem_cons.1 hP' with rfl | hP'
      · exact h2
      · exact aux_sym_514 P' hP'
  refine ⟨c, ?_⟩
  simp only [listDef_16, Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_, aux_sym_514⟩
  rw [aux_iff_lem_2060 hL, aux_eq_lem_8878 hL, sub_eq_zero, prod_of_list_lem hL, hc1, ← map_list_prod,
    aux_sym_8200, h_step_16790]

end AuxNs5739

theorem aux_lem_30224 : auxDef_8757 := by
  intro hP hL hA i
  rcases h : (decode i : Option (ℕ × ℕ × List AuxNs44)) with _ | ⟨a, n, w⟩
  · exact ⟨0, by simp [listOptionDef, h]⟩
  · obtain ⟨c, hc⟩ := eq_of_list_lem_50 hL hP hA a n w
    exact ⟨encode c, by simp [listOptionDef, h, hc]⟩

end aux_sym_5167.V.aux_sym_956
