module

public import Proofs.PolynomialRings.PolynomialRingsNs210SuppMemMvpoly

@[expose] public section

noncomputable section

namespace Arithmetic2.V.SchemeSetting.PolynomialRingsNs210

open MvPolynomial Encodable Arithmetic2.V.EffectiveForm

section h_step_hyp_22940

lemma polynomial_rings_eq_of_mvpoly_poly_lem_106 {K : Type} [CommRing K] {s : Set ℕ} (ξ ζ : ℕ → K)
    (h : ∀ t ∈ s, ξ t = ζ t) (f : MvPolynomial ℕ ℤ) (hf : f ∈ supported ℤ s) :
    aeval ξ f = aeval ζ f := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    simp [h t ht]
  | algebraMap z => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [hx, hy]

def IsInjLePred (a n s b : ℕ) : Fin a ⊕ Fin n ⊕ Fin s → ℕ :=
  Sum.elim (fun i => (i : ℕ)) (Sum.elim (fun u => b + 2 * (u : ℕ)) fun v => b + 2 * (n + (v : ℕ)))

lemma inj_prop_lem_192 (a n s b : ℕ) (hb : a ≤ b) :
    Function.Injective (IsInjLePred a n s b) := by
  intro i j hij
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp only [IsInjLePred, Sum.elim_inl, Sum.elim_inr] at hij
  · exact congrArg Sum.inl (Fin.ext hij)
  · have := i.2; omega
  · have := i.2; omega
  · have := j.2; omega
  · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
  · have := i.2; omega
  · have := j.2; omega
  · have := j.2; omega
  · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega))

lemma matrix_deriv_sum_eq_lem {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K}
    (C : SchemesCurvesNs632 y n) (r c : Fin C.s) :
    aeval (Sum.elim y C.x) (∑ l, pderiv (Sum.inr (Sum.inr l)) (C.ρ r) *
      (C.inv * (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)).adjugate l c)) =
      if r = c then 1 else 0 := by
  set M := Matrix.of fun i j : Fin C.s => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)
  set φ := (aeval (Sum.elim y C.x) : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ →ₐ[ℤ] K)
  have hunit : φ C.inv * (φ.mapMatrix M).det = 1 := by
    have := C.unit
    rw [map_mul, AlgHom.map_det] at this
    exact this
  have key : (φ.mapMatrix M) * (φ.mapMatrix M).adjugate = (φ.mapMatrix M).det • 1 :=
    Matrix.mul_adjugate _
  have h := congrFun (congrFun key r) c
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
  rw [map_sum]
  simp only [map_mul]
  have hadj : ∀ l, φ (M.adjugate l c) = (φ.mapMatrix M).adjugate l c := fun l => by
    have := congrFun (congrFun (RingHom.map_adjugate φ.toRingHom M) l) c
    simpa using this
  simp only [hadj]
  calc ∑ l, φ (pderiv (Sum.inr (Sum.inr l)) (C.ρ r)) * (φ C.inv * (φ.mapMatrix M).adjugate l c)
      = φ C.inv * ∑ l, (φ.mapMatrix M) r l * (φ.mapMatrix M).adjugate l c := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply]
        ring
    _ = if r = c then 1 else 0 := by
        rw [h, ← mul_assoc, hunit, one_mul]

def mvpolyPolyMvpolyDef_130 (hL : IsMvpolyPolyDerivIffPred) (f : MvPolynomial ℕ ℤ) : SearchProcedure := (core_arithmetic_iff_lem_4 hL f).choose

lemma polynomial_rings_eq_of_mvpoly_poly_lem_384 (hL : IsMvpolyPolyDerivIffPred) (f : MvPolynomial ℕ ℤ) :
    mvpolyPolyDef_154 (mvpolyPolyMvpolyDef_130 hL f) = f :=
  (core_arithmetic_iff_lem_4 hL f).choose_spec.1

def polynomialRingsDef_1142 (hL : IsMvpolyPolyDerivIffPred) {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K} (b : ℕ)
    (C : SchemesCurvesNs632 y n) (det_eq_lem_342 : Fin (a + n + 1) → (Fin n ⊕ Fin C.s) × (Fin n ⊕ Fin C.s) ×
      (Fin n ⊕ Fin C.s)) : PolynomialRingsNs1598 :=
  (List.ofFn (fun u : Fin n => b + 2 * (u : ℕ)),
    List.ofFn (fun v : Fin C.s => b + 2 * (n + (v : ℕ))),
    List.ofFn (fun r => mvpolyPolyMvpolyDef_130 hL (rename (IsInjLePred a n C.s b) (C.ρ r))),
    List.ofFn (fun c => List.ofFn fun l => mvpolyPolyMvpolyDef_130 hL (rename (IsInjLePred a n C.s b)
      (C.inv * (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)).adjugate l c))),
    List.ofFn (fun t => (IsInjLePred a n C.s b (Sum.inr (det_eq_lem_342 t).1),
      IsInjLePred a n C.s b (Sum.inr (det_eq_lem_342 t).2.1), IsInjLePred a n C.s b (Sum.inr (det_eq_lem_342 t).2.2))))

lemma polynomial_rings_eq_lem_5338 (hL : IsMvpolyPolyDerivIffPred) {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K}
    (b : ℕ) (C : SchemesCurvesNs632 y n) (det_eq_lem_342) :
    (polynomialRingsDef_1142 hL b C det_eq_lem_342).complex_analytic_eq_lem_98 =
      (List.finRange (n + C.s)).map (fun k : Fin (n + C.s) => b + 2 * (k : ℕ)) := by
  rw [← List.ofFn_eq_map, List.ofFn_add]
  simp [polynomialRingsDef_1142, PolynomialRingsNs1598.complex_analytic_eq_lem_98]

lemma polynomial_rings_eq_of_mvpoly_poly_lem_470 (hL : IsMvpolyPolyDerivIffPred) (f : MvPolynomial ℕ ℤ) (B : ℕ) (L : List ℕ)
    (hf : ∀ i ∈ f.vars, i < B ∨ i ∈ L) : (mvpolyPolyMvpolyDef_130 hL f).IsAbsLtPred28 B L = true := by
  classical
  have hm := (core_arithmetic_iff_lem_4 hL f).choose_spec.2
  simp only [SearchProcedure.IsAbsLtPred28, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem]
  intro m h_le_hyp_10594 i hi
  refine hf i ((mem_vars_iff_mem_support i).2 ⟨_, hm m h_le_hyp_10594, ?_⟩)
  simpa [Multiset.toFinsupp_support] using hi

lemma polynomial_rings_lt_lem_38 (a n s b : ℕ) (v : Fin a ⊕ Fin n ⊕ Fin s) :
    IsInjLePred a n s b v < a ∨ IsInjLePred a n s b v ∈
      (List.finRange (n + s)).map (fun k : Fin (n + s) => b + 2 * (k : ℕ)) := by
  rcases v with i | u | v
  · exact Or.inl i.2
  · exact Or.inr (List.mem_map.2 ⟨Fin.castAdd s u, List.mem_finRange _, by simp [IsInjLePred]⟩)
  · exact Or.inr (List.mem_map.2 ⟨Fin.natAdd n v, List.mem_finRange _, by simp [IsInjLePred]⟩)

lemma polynomial_rings_lt_of_mvpoly_poly_lem_6 (a n s b : ℕ) (f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ) :
    ∀ i ∈ (rename (IsInjLePred a n s b) f).vars, i < a ∨ i ∈
      (List.finRange (n + s)).map (fun k : Fin (n + s) => b + 2 * (k : ℕ)) := by
  intro i hi
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ f hi)
  exact polynomial_rings_lt_lem_38 a n s b v

lemma polynomial_rings_eq_lem_2000 (hL : IsMvpolyPolyDerivIffPred) {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K}
    (b : ℕ) (hb : a + n < b) (C : SchemesCurvesNs632 y n) (det_eq_lem_342) :
    (polynomialRingsDef_1142 hL b C det_eq_lem_342).combinatoricsGraphDef a (a + n) = true := by
  classical
  have hG := polynomial_rings_eq_lem_5338 hL b C det_eq_lem_342
  have hnd : ((List.finRange (n + C.s)).map (fun k : Fin (n + C.s) => b + 2 * (k : ℕ))).Nodup :=
    (List.nodup_finRange _).map fun k l h => Fin.ext (by simp at h; omega)
  simp only [PolynomialRingsNs1598.combinatoricsGraphDef, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, hG,
    decide_eq_true_eq, List.contains_iff_mem]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [polynomialRingsDef_1142]; omega
  · simp [polynomialRingsDef_1142]
  · simp [polynomialRingsDef_1142]
  · simp [polynomialRingsDef_1142]
  · intro i hi
    refine ⟨?_, List.count_eq_one_of_mem hnd hi⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi
    omega
  · intro p hp
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hp
    rw [← hG]
    exact polynomial_rings_eq_of_mvpoly_poly_lem_470 hL _ a _ fun i hi => by
      rw [hG]; exact polynomial_rings_lt_of_mvpoly_poly_lem_6 a n C.s b _ i hi
  · intro col hcol p hp
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hcol
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hp
    rw [← hG]
    exact polynomial_rings_eq_of_mvpoly_poly_lem_470 hL _ a _ fun i hi => by
      rw [hG]; exact polynomial_rings_lt_of_mvpoly_poly_lem_6 a n C.s b _ i hi
  · intro t ht
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 ht
    have h : ∀ v : Fin n ⊕ Fin C.s, IsInjLePred a n C.s b (Sum.inr v) ∈
        (List.finRange (n + C.s)).map (fun k : Fin (n + C.s) => b + 2 * (k : ℕ)) := by
      intro v
      rcases polynomial_rings_lt_lem_38 a n C.s b (Sum.inr v) with h | h
      · rcases v with u | v <;> simp [IsInjLePred] at h <;> omega
      · exact h
    exact ⟨⟨h _, h _⟩, h _⟩

lemma polynomial_rings_eq_lem_6880 (a n s b : ℕ) (v : Fin n ⊕ Fin s) :
    IsInjLePred a n s b (Sum.inr v) = b + 2 * (finSumFinEquiv v : ℕ) := by
  rcases v with u | v <;> simp [IsInjLePred]

lemma polynomial_rings_lt_lem_88 (a n s b : ℕ) (hb : a ≤ b) (v : Fin a ⊕ Fin n ⊕ Fin s) :
    IsInjLePred a n s b v < b + 2 * (n + s) := by
  rcases v with i | u | v
  · have := i.2; simp only [IsInjLePred, Sum.elim_inl]; omega
  · have := u.2; simp only [IsInjLePred, Sum.elim_inr, Sum.elim_inl]; omega
  · have := v.2; simp only [IsInjLePred, Sum.elim_inr]; omega

lemma supp_mem_of_mvpoly_poly_lem_6 (a n s b : ℕ) (hb : a ≤ b)
    (f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ) :
    rename (IsInjLePred a n s b) f ∈ supported ℤ (Set.Iio (b + 2 * (n + s))) := by
  rw [mem_supported]
  intro i hi
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ f hi)
  exact polynomial_rings_lt_lem_88 a n s b hb v

lemma polynomial_rings_mem_lem_300 (hL : IsMvpolyPolyDerivIffPred) {K : Type} [Field K] [CharZero K] (a n b : ℕ)
    (ζ : ℕ → K) (y : Fin a → K) (hy : ∀ i : Fin a, ζ i = y i) (C : SchemesCurvesNs632 y n) (hb : a + n < b)
    (hgen : ∀ i, ζ (IsInjLePred a n C.s b (Sum.inr i)) = C.x i)
    (hinv : ∀ i, ζ (IsInjLePred a n C.s b (Sum.inr i) + 1) = (C.x i)⁻¹)
    (det_eq_lem_342 : Fin (a + n + 1) → (Fin n ⊕ Fin C.s) × (Fin n ⊕ Fin C.s) × (Fin n ⊕ Fin C.s))
    (h_eq_hyp_6180 : ∀ t, C.x (det_eq_lem_342 t).2.1 * ζ t = C.x (det_eq_lem_342 t).1 - C.x (det_eq_lem_342 t).2.2) :
    ∀ q ∈ (polynomialRingsDef_1142 hL b C det_eq_lem_342).polynomialRingsDef_1160,
      mvpolyPolyDef_154 q ∈ supported ℤ (Set.Iio (b + 2 * (n + C.s))) ∧ aeval ζ (mvpolyPolyDef_154 q) = 0 := by
  classical
  have hab : a ≤ b := by omega
  have hι : ζ ∘ IsInjLePred a n C.s b = Sum.elim y C.x := by
    funext v
    rcases v with i | v
    · exact hy i
    · exact hgen v
  have h_eq_hyp_9790 : ∀ f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ,
      aeval ζ (rename (IsInjLePred a n C.s b) f) = aeval (Sum.elim y C.x) f := fun f => by
    rw [aeval_rename, hι]
  intro q hq
  simp only [PolynomialRingsNs1598.polynomialRingsDef_1160, List.mem_append, List.mem_map, List.mem_flatMap] at hq
  rcases hq with ((⟨i, hi, rfl⟩ | hq) | ⟨⟨r, sum_le_lem_556⟩, hr, ⟨⟨c, ci⟩, hc, rfl⟩⟩) | ⟨⟨t, convexMeasureDef_126⟩, ht, rfl⟩
  · rw [polynomial_rings_eq_lem_5338] at hi
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi
    set v := finSumFinEquiv.symm k
    have hk : (k : ℕ) = (finSumFinEquiv v : ℕ) := by simp [v]
    have h1 := hgen v
    have h2 := hinv v
    rw [polynomial_rings_eq_lem_6880, ← hk] at h1 h2
    have hq : mvpolyPolyDef_154 [(false, [b + 2 * (k : ℕ), b + 2 * (k : ℕ) + 1]), (true, [])] =
        X (b + 2 * (k : ℕ)) * X (b + 2 * (k : ℕ) + 1) - 1 := by
      simp [SearchProcedure.val, sub_eq_add_neg]
    rw [hq]
    refine ⟨Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (X_mem_supported.2 ?_)
      (X_mem_supported.2 ?_)) (Subalgebra.one_mem _), ?_⟩
    · have := k.2; simp only [Set.mem_Iio]; omega
    · have := k.2; simp only [Set.mem_Iio]; omega
    · simp only [map_sub, map_mul, aeval_X, map_one, h1, h2]
      rw [mul_inv_cancel₀ (C.ne v), sub_self]
  · simp only [polynomialRingsDef_1142, List.mem_ofFn] at hq
    obtain ⟨r, rfl⟩ := hq
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_384]
    exact ⟨supp_mem_of_mvpoly_poly_lem_6 a n C.s b hab _, by rw [h_eq_hyp_9790]; exact C.root r⟩
  · obtain ⟨-, hri, hrx⟩ := List.mem_zipIdx hr
    obtain ⟨-, hci, hcx⟩ := List.mem_zipIdx hc
    simp only [polynomialRingsDef_1142, List.length_ofFn, zero_add] at hri hci
    simp only [polynomialRingsDef_1142, Nat.sub_zero, List.getElem_ofFn] at hrx hcx
    set R : Fin C.s := ⟨sum_le_lem_556, hri⟩
    set CoreArithmeticNs966 : Fin C.s := ⟨ci, hci⟩
    set ι := IsInjLePred a n C.s b
    set M := Matrix.of fun i j : Fin C.s => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)
    set S : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ :=
      ∑ l, pderiv (Sum.inr (Sum.inr l)) (C.ρ R) * (C.inv * M.adjugate l CoreArithmeticNs966)
    have hδ : mvpolyPolyDef_154 (if sum_le_lem_556 = ci then [(false, [])] else []) = if R = CoreArithmeticNs966 then 1 else 0 := by
      by_cases h : sum_le_lem_556 = ci
      · have : R = CoreArithmeticNs966 := Fin.ext h
        simp [h, this, SearchProcedure.val]
      · have : R ≠ CoreArithmeticNs966 := fun e => h (congrArg Fin.val e)
        simp [h, this, SearchProcedure.val]
    have hq : mvpolyPolyDef_154 ((SearchProcedure.sum_eq_lem_42 ((polynomialRingsDef_1142 hL b C det_eq_lem_342).2.1.map fun l => r.tendsto_exists_lem l) c).core_arithmetic_prop_lem_12
        (if sum_le_lem_556 = ci then [(false, [])] else [])) = rename ι S - if R = CoreArithmeticNs966 then 1 else 0 := by
      rw [artin_galois_eq_lem_5564 hL, hδ, hrx, hcx]
      simp only [polynomialRingsDef_1142, List.map_ofFn]
      rw [sum_eq_lem_730 hL]
      simp only [S, map_sum, map_mul]
      refine congrArg (· - _) (Finset.sum_congr rfl fun l _ => ?_)
      simp only [Function.comp_apply, deriv_eq_lem_870 hL, polynomial_rings_eq_of_mvpoly_poly_lem_384]
      rw [← pderiv_rename (inj_prop_lem_192 a n C.s b hab)]
      rfl
    rw [hq]
    refine ⟨Subalgebra.sub_mem _ (supp_mem_of_mvpoly_poly_lem_6 a n C.s b hab S) ?_, ?_⟩
    · split_ifs
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
    · rw [map_sub, h_eq_hyp_9790, matrix_deriv_sum_eq_lem C R CoreArithmeticNs966]
      split_ifs <;> simp
  · obtain ⟨-, hti, hx⟩ := List.mem_zipIdx ht
    simp only [polynomialRingsDef_1142, List.length_ofFn, zero_add] at hti
    simp only [polynomialRingsDef_1142, Nat.sub_zero, List.getElem_ofFn] at hx
    rw [hx]
    dsimp only
    set T : Fin (a + n + 1) := ⟨convexMeasureDef_126, hti⟩
    set ι := IsInjLePred a n C.s b
    have hq : mvpolyPolyDef_154 [(false, [ι (Sum.inr (det_eq_lem_342 T).2.1), convexMeasureDef_126]), (true, [ι (Sum.inr (det_eq_lem_342 T).1)]),
        (false, [ι (Sum.inr (det_eq_lem_342 T).2.2)])] = X (ι (Sum.inr (det_eq_lem_342 T).2.1)) * X convexMeasureDef_126 -
          X (ι (Sum.inr (det_eq_lem_342 T).1)) + X (ι (Sum.inr (det_eq_lem_342 T).2.2)) := by
      simp [SearchProcedure.val]
      ring
    rw [hq]
    have hlt : ∀ v, ι v ∈ Set.Iio (b + 2 * (n + C.s)) := fun v => polynomial_rings_lt_lem_88 a n C.s b hab v
    refine ⟨Subalgebra.add_mem _ (Subalgebra.sub_mem _ (Subalgebra.mul_mem _
      (X_mem_supported.2 (hlt _)) (X_mem_supported.2 ?_)) (X_mem_supported.2 (hlt _)))
      (X_mem_supported.2 (hlt _)), ?_⟩
    · simp only [Set.mem_Iio]; omega
    · have h := h_eq_hyp_6180 T
      simp only [map_add, map_sub, map_mul, aeval_X, hgen, ι]
      have : ζ convexMeasureDef_126 = ζ (T : ℕ) := rfl
      rw [this, h]
      ring

lemma polynomial_rings_eq_lem_5118 (hL : IsMvpolyPolyDerivIffPred) {K : Type} [Field K] [CharZero K] (a n b : ℕ)
    (ζ : ℕ → K) (y : Fin a → K) (hy : ∀ i : Fin a, ζ i = y i) (C : SchemesCurvesNs632 y n) (hb : a + n < b)
    (hgen : ∀ i, ζ (IsInjLePred a n C.s b (Sum.inr i)) = C.x i)
    (hinv : ∀ i, ζ (IsInjLePred a n C.s b (Sum.inr i) + 1) = (C.x i)⁻¹)
    (h_eq_hyp_6180 : ∀ t : Fin (a + n + 1), ∃ i j k, C.x j * ζ t = C.x i - C.x k) :
    ∃ CC : PolynomialRingsNs1598,
      CC.complex_analytic_eq_lem_98 = (List.finRange (n + C.s)).map (fun k : Fin (n + C.s) => b + 2 * (k : ℕ)) ∧
      CC.combinatoricsGraphDef a (a + n) = true ∧ ∀ q ∈ CC.polynomialRingsDef_1160,
        mvpolyPolyDef_154 q ∈ supported ℤ (Set.Iio (b + 2 * (n + C.s))) ∧ aeval ζ (mvpolyPolyDef_154 q) = 0 := by
  choose i j k h_step_hyp_29314 using h_eq_hyp_6180
  refine ⟨polynomialRingsDef_1142 hL b C fun t => (i t, j t, k t), polynomial_rings_eq_lem_5338 hL b C _,
    polynomial_rings_eq_lem_2000 hL b hb C _, polynomial_rings_mem_lem_300 hL a n b ζ y hy C hb hgen hinv _ h_step_hyp_29314⟩

end h_step_hyp_22940

end Arithmetic2.V.SchemeSetting.PolynomialRingsNs210
