import Proofs.NumberField.NumberFieldMvpolyPoly47

noncomputable section
namespace aux_sym_5167.D
open Polynomial

section Ring
variable {R : Type} [CommRing R]

lemma eq_of_poly_lem_90 (P Q : R[X][X]) (e : ℕ × ℕ) : auxDef_1910 (P + Q) e = auxDef_1910 P e + auxDef_1910 Q e := by
  simp [auxDef_1910]

lemma eq_of_poly_lem_142 (P : R[X][X]) (e : ℕ × ℕ) : auxDef_1910 (-P) e = -auxDef_1910 P e := by
  simp [auxDef_1910]

lemma poly_eq_zero_lem_22 (e : ℕ × ℕ) : auxDef_1910 (0 : R[X][X]) e = 0 := by
  simp [auxDef_1910]

lemma sum_eq_of_poly_finset_lem_7 {ι : Type} (s : Finset ι) (f : ι → R[X][X]) (e : ℕ × ℕ) :
    auxDef_1910 (∑ i ∈ s, f i) e = ∑ i ∈ s, auxDef_1910 (f i) e := by
  simp [auxDef_1910]

lemma eq_of_poly_lem_103 (c : R) (P : R[X][X]) (e : ℕ × ℕ) : auxDef_1910 (C (C c) * P) e = c * auxDef_1910 P e := by
  simp [auxDef_1910, coeff_C_mul]

lemma poly_eq_lem_147 (e f : ℕ × ℕ) : auxDef_1910 (polyDef_174 e : R[X][X]) f = if e = f then 1 else 0 := by
  obtain ⟨e1, e2⟩ := e
  obtain ⟨f1, f2⟩ := f
  simp only [auxDef_1910, polyDef_174, coeff_monomial, Prod.mk.injEq]
  by_cases h1 : e1 = f1 <;> by_cases h2 : e2 = f2 <;> simp [h1, h2, coeff_monomial]

lemma aux_injective_lem_397 (A T : ℕ) : Function.Injective (auxDef_8103 A T) := by
  intro k l h
  apply finProdFinEquiv.symm.injective
  simp only [auxDef_8103, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

private lemma aux_le_lem_640 (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : (auxDef_8103 A T k).1 ≤ A ∧ (auxDef_8103 A T k).2 ≤ T :=
  ⟨Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).1.2, Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).2.2⟩

lemma aux_eq_lem_1005 {A T : ℕ} {e : ℕ × ℕ} (h1 : e.1 ≤ A) (h2 : e.2 ≤ T) : ∃ k, auxDef_8103 A T k = e :=
  ⟨finProdFinEquiv (⟨e.1, Nat.lt_succ_of_le h1⟩, ⟨e.2, Nat.lt_succ_of_le h2⟩), by simp [auxDef_8103]⟩

def polySumDef_2 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : R[X][X] :=
  ∑ k, C (C (v k)) * polyDef_174 (auxDef_8103 A T k)

lemma sum_eq_lem_261 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (e : ℕ × ℕ) :
    auxDef_1910 (polySumDef_2 A T v) e = ∑ k, if auxDef_8103 A T k = e then v k else 0 := by
  simp only [polySumDef_2, sum_eq_of_poly_finset_lem_7, eq_of_poly_lem_103, poly_eq_lem_147, mul_ite, mul_one, mul_zero]

lemma aux_eq_lem_13028 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (k : Fin ((A + 1) * (T + 1))) :
    auxDef_1910 (polySumDef_2 A T v) (auxDef_8103 A T k) = v k := by
  rw [sum_eq_lem_261, Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [(aux_injective_lem_397 A T).ne hl]
  · simp

lemma aux_eq_zero_lem_39 {A T : ℕ} (v : Fin ((A + 1) * (T + 1)) → R) {e : ℕ × ℕ}
    (h : ¬ (e.1 ≤ A ∧ e.2 ≤ T)) : auxDef_1910 (polySumDef_2 A T v) e = 0 := by
  rw [sum_eq_lem_261]
  refine Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun hk => absurd ?_ h
  rw [← hk]
  exact aux_le_lem_640 A T k

lemma iff_of_poly_lem_6 {A T : ℕ} {P : R[X][X]} :
    AuxNs5388 A T P ↔ ∀ e : ℕ × ℕ, auxDef_1910 P e ≠ 0 → e.1 ≤ A ∧ e.2 ≤ T := by
  constructor
  · rintro ⟨h1, h2⟩ e he
    refine ⟨?_, ?_⟩
    · by_contra h
      exact he (by simp [auxDef_1910, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 (not_le.mp h))])
    · by_contra h
      exact he (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h2 e.1) (not_le.mp h)))
  · intro h
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_,
      fun i => natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_⟩
    · ext j
      rw [coeff_zero]
      by_contra hc
      exact absurd (h (i, j) hc).1 (not_le.mpr hi)
    · by_contra hc
      exact absurd (h (i, j) hc).2 (not_le.mpr hj)

lemma aux_lem_31920 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : AuxNs5388 A T (polySumDef_2 A T v) :=
  iff_of_poly_lem_6.mpr fun _ he => by_contra fun h => he (aux_eq_zero_lem_39 v h)

lemma eq_of_poly_lem_266 {A T : ℕ} {P : R[X][X]} (hP : AuxNs5388 A T P) :
    polySumDef_2 A T (fun k => auxDef_1910 P (auxDef_8103 A T k)) = P := by
  ext i j
  change auxDef_1910 _ (i, j) = auxDef_1910 P (i, j)
  by_cases h : i ≤ A ∧ j ≤ T
  · obtain ⟨k, hk⟩ := aux_eq_lem_1005 (e := (i, j)) h.1 h.2
    rw [← hk, aux_eq_lem_13028]
  · rw [aux_eq_zero_lem_39 _ h]
    by_contra hc
    exact h (iff_of_poly_lem_6.mp hP (i, j) (Ne.symm hc))

lemma eq_zero_of_poly_lem_9 {A T : ℕ} {P : R[X][X]} (hP : AuxNs5388 A T P)
    (h : ∀ k, auxDef_1910 P (auxDef_8103 A T k) = 0) : P = 0 := by
  rw [← eq_of_poly_lem_266 hP]
  simp [h, polySumDef_2]

private lemma AuxNs5388.mono {A T A' T' : ℕ} {P : R[X][X]} (h : AuxNs5388 A T P) (hA : A ≤ A') (hT : T ≤ T') :
    AuxNs5388 A' T' P :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

lemma poly_lem_67 {A T : ℕ} : AuxNs5388 A T (0 : R[X][X]) :=
  ⟨by simp, fun i => by simp⟩

lemma AuxNs5388.aux_lem_207 {A T : ℕ} {P : R[X][X]} (c : R) (hP : AuxNs5388 A T P) : AuxNs5388 A T (C (C c) * P) :=
  iff_of_poly_lem_6.mpr fun e he => iff_of_poly_lem_6.mp hP e (by rw [eq_of_poly_lem_103] at he; exact right_ne_zero_of_mul he)

private lemma AuxNs5388.add {A T : ℕ} {P Q : R[X][X]} (hP : AuxNs5388 A T P) (hQ : AuxNs5388 A T Q) : AuxNs5388 A T (P + Q) :=
  ⟨natDegree_add_le_of_degree_le hP.1 hQ.1, fun i => by
    rw [coeff_add]; exact natDegree_add_le_of_degree_le (hP.2 i) (hQ.2 i)⟩

private lemma AuxNs5388.aux_sym_191 {A T : ℕ} {P : R[X][X]} (hP : AuxNs5388 A T P) : AuxNs5388 A T (-P) :=
  ⟨(natDegree_neg P).le.trans hP.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hP.2 i⟩

private lemma AuxNs5388.aux_sym_60 {A T : ℕ} {P Q : R[X][X]} (hP : AuxNs5388 A T P) (hQ : AuxNs5388 A T Q) : AuxNs5388 A T (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.aux_sym_191

private lemma AuxNs5388.mul {A T A' T' : ℕ} {P Q : R[X][X]} (hP : AuxNs5388 A T P) (hQ : AuxNs5388 A' T' Q) :
    AuxNs5388 (A + A') (T + T') (P * Q) :=
  ⟨natDegree_mul_le.trans (add_le_add hP.1 hQ.1), fun i => by
    rw [coeff_mul]
    exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans (add_le_add (hP.2 _) (hQ.2 _))⟩

private lemma AuxNs5388.aux_lem_224 {A T : ℕ} {P : R[X][X]} (hP : AuxNs5388 A T P) : AuxNs5388 (A - 1) T (derivative P) := by
  refine ⟨(natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP.1 1), fun i => ?_⟩
  have hc : ((i : R[X]) + 1) = C ((i : R) + 1) := by simp
  rw [coeff_derivative, hc]
  exact (natDegree_mul_C_le _ _).trans (hP.2 _)

private lemma coeff_eq_of_poly_lem_38 (u : R[X][X]) (j : ℕ) : (aux_decl_807 u).coeff j = derivative (u.coeff j) := by
  simp only [aux_decl_807, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hj
    simp only [mem_support_iff, not_not] at hj
    simp [hj]

private lemma AuxNs5388.aux_decl_807 {A T : ℕ} {P : R[X][X]} (hP : AuxNs5388 A T P) : AuxNs5388 A T (aux_decl_807 P) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun i => ?_⟩
  · rw [coeff_eq_of_poly_lem_38, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP.1 hj), derivative_zero]
  · rw [coeff_eq_of_poly_lem_38]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hP.2 i))

lemma eq_of_poly_lem_115 (P Q : R[X][X]) : aux_decl_807 (P + Q) = aux_decl_807 P + aux_decl_807 Q := by
  ext1 j; simp [coeff_eq_of_poly_lem_38]

lemma eq_of_poly_lem_22 (c : R) (P : R[X][X]) : aux_decl_807 (C (C c) * P) = C (C c) * aux_decl_807 P := by
  ext1 j; simp [coeff_eq_of_poly_lem_38, coeff_C_mul]

lemma eq_of_poly_lem_140 (G P Q : R[X][X]) : polyDef_202 G (P + Q) = polyDef_202 G P + polyDef_202 G Q := by
  simp only [polyDef_202, polyDef_73, eq_of_poly_lem_115, derivative_add]; ring

lemma eq_of_poly_lem_203 (G : R[X][X]) (c : R) (P : R[X][X]) :
    polyDef_202 G (C (C c) * P) = C (C c) * polyDef_202 G P := by
  simp only [polyDef_202, polyDef_73, eq_of_poly_lem_22, derivative_C_mul]; ring

lemma sum_eq_of_poly_finset_lem_13 (G : R[X][X]) {ι : Type} (s : Finset ι) (v : ι → R) (m : ι → R[X][X]) :
    polyDef_202 G (∑ k ∈ s, C (C (v k)) * m k) = ∑ k ∈ s, C (C (v k)) * polyDef_202 G (m k) := by
  classical
  refine Finset.induction_on s (by simp [polyDef_202, polyDef_73, aux_decl_807]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, eq_of_poly_lem_140, eq_of_poly_lem_203, ih]

lemma eq_zero_of_poly_lem_36 (G : R[X][X]) : polyDef_202 G (derivative G) = 0 := by
  simp [polyDef_202]

lemma eq_of_poly_ring_hom_lem_39 {K : Type} [CommRing K] (φ : R →+* K) (P : R[X][X]) (e : ℕ × ℕ) :
    auxDef_1910 (P.map (mapRingHom φ)) e = φ (auxDef_1910 P e) := by
  simp [auxDef_1910, coeff_map]

lemma eq_of_poly_ring_hom_lem_24 {K : Type} [CommRing K] (φ : R →+* K) (u : R[X][X]) :
    (aux_decl_807 u).map (mapRingHom φ) = aux_decl_807 (u.map (mapRingHom φ)) := by
  ext1 j
  simp [coeff_eq_of_poly_lem_38, coeff_map, derivative_map]

lemma of_poly_ring_hom_lem_35 {K : Type} [CommRing K] (φ : R →+* K) (G u : R[X][X]) :
    (polyDef_202 G u).map (mapRingHom φ) = polyDef_202 (G.map (mapRingHom φ)) (u.map (mapRingHom φ)) := by
  simp only [polyDef_202, polyDef_73, Polynomial.map_sub, Polynomial.map_mul, eq_of_poly_ring_hom_lem_24, ← derivative_map]

lemma poly_eq_of_ring_hom_lem_2 {K : Type} [CommRing K] (φ : R →+* K) (e : ℕ × ℕ) :
    (polyDef_174 e : R[X][X]).map (mapRingHom φ) = polyDef_174 e := by
  simp [polyDef_174]

lemma poly_of_ring_hom_lem {S : Type} [CommRing S] (ψ : R[X] →+* S[X]) {m n : ℕ} (f₁ : Fin m → R[X][X])
    (f₂ : Fin n → R[X][X]) (c : Fin (m + n)) :
    (Fin.addCases (motive := fun _ => R[X][X]) f₁ f₂ c).map ψ =
      Fin.addCases (motive := fun _ => S[X][X]) (fun i => (f₁ i).map ψ) (fun i => (f₂ i).map ψ) c := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c <;> simp

lemma eq_of_poly_ring_hom_lem_22 {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (polyMatrixDef_4 a N G).map φ = polyMatrixDef_4 a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, polyMatrixDef_4]
  rw [← eq_of_poly_ring_hom_lem_39]
  erw [poly_of_ring_hom_lem]
  simp only [of_poly_ring_hom_lem_35, poly_eq_of_ring_hom_lem_2, Polynomial.map_neg, Polynomial.map_mul]

lemma eq_of_poly_ring_hom_lem_51 {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (polyMatrixDef_6 a N G).map φ = polyMatrixDef_6 a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, polyMatrixDef_6]
  rw [← eq_of_poly_ring_hom_lem_39]
  erw [poly_of_ring_hom_lem]
  simp only [poly_eq_of_ring_hom_lem_2, Polynomial.map_mul, derivative_map]

def polyDef_196 (A T A' T' : ℕ) (u w : R[X][X]) : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R :=
  Fin.addCases (motive := fun _ => R) (fun k => auxDef_1910 u (auxDef_8103 A T k)) (fun k => auxDef_1910 w (auxDef_8103 A' T' k))

def polyDef_5 (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) : R[X][X] :=
  polySumDef_2 A T fun k => v (Fin.castAdd _ k)

def polyDef_122 (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) : R[X][X] :=
  polySumDef_2 A' T' fun k => v (Fin.natAdd _ k)

section Pair
variable {A T A' T' : ℕ}

lemma eq_of_poly_lem_254 {u : R[X][X]} (w : R[X][X]) (hu : AuxNs5388 A T u) :
    polyDef_5 A T A' T' (polyDef_196 A T A' T' u w) = u := by
  simp only [polyDef_5, polyDef_196, Fin.addCases_left]
  exact eq_of_poly_lem_266 hu

lemma eq_of_poly_lem_17 (u : R[X][X]) {w : R[X][X]} (hw : AuxNs5388 A' T' w) :
    polyDef_122 A T A' T' (polyDef_196 A T A' T' u w) = w := by
  simp only [polyDef_122, polyDef_196, Fin.addCases_right]
  exact eq_of_poly_lem_266 hw

lemma aux_eq_lem_15546 (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    polyDef_196 A T A' T' (polyDef_5 A T A' T' v) (polyDef_122 A T A' T' v) = v := by
  funext c
  refine Fin.addCases (fun k => ?_) (fun k => ?_) c <;>
    simp [polyDef_196, polyDef_5, polyDef_122, aux_eq_lem_13028]

lemma eq_of_poly_lem_86 (c : R) (u w : R[X][X]) :
    c • polyDef_196 A T A' T' u w = polyDef_196 A T A' T' (C (C c) * u) (C (C c) * w) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [polyDef_196, eq_of_poly_lem_103]

lemma poly_eq_zero_lem_2 : polyDef_196 A T A' T' (0 : R[X][X]) 0 = 0 := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [polyDef_196, poly_eq_zero_lem_22]

lemma eq_of_poly_lem_240 {u w u' w' : R[X][X]} (hu : AuxNs5388 A T u) (hw : AuxNs5388 A' T' w) (hu' : AuxNs5388 A T u')
    (hw' : AuxNs5388 A' T' w') (h : polyDef_196 A T A' T' u w = polyDef_196 A T A' T' u' w') : u = u' ∧ w = w' :=
  ⟨by rw [← eq_of_poly_lem_254 w hu, h, eq_of_poly_lem_254 w' hu'],
    by rw [← eq_of_poly_lem_17 u hw, h, eq_of_poly_lem_17 u' hw']⟩

lemma aux_lem_2795 (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    AuxNs5388 A T (polyDef_5 A T A' T' v) :=
  aux_lem_31920 _ _ _

lemma aux_lem_29885 (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    AuxNs5388 A' T' (polyDef_122 A T A' T' v) :=
  aux_lem_31920 _ _ _

end Pair

lemma matrix_eq_of_poly_lem (a N : ℕ) (G : R[X][X]) (v : Fin (auxDef_8193 a N) → R)
    (o : Fin ((3 * N + 1) * (3 * a * N + 1))) :
    (polyMatrixDef_4 a N G).mulVec v o = auxDef_1910 (polyDef_202 G (polyDef_5 (N - 1) (a * N) (2 * N) (2 * a * N) v) -
      G * polyDef_122 (N - 1) (a * N) (2 * N) (2 * a * N) v) (auxDef_8103 (3 * N) (3 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)), polyMatrixDef_4 a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [polyMatrixDef_4, Fin.addCases_left, Fin.addCases_right, polyDef_5, polyDef_122, polySumDef_2, sum_eq_of_poly_finset_lem_13,
    Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, eq_of_poly_lem_90, sum_eq_of_poly_finset_lem_7]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · rw [eq_of_poly_lem_103, mul_comm]
  · rw [mul_left_comm G, eq_of_poly_lem_142, eq_of_poly_lem_142, eq_of_poly_lem_103]
    ring

lemma matrix_eq_of_poly_lem_2 (a N : ℕ) (G : R[X][X]) (v : Fin (auxDef_12128 a N) → R)
    (o : Fin ((2 * N + 1) * (2 * a * N + 1))) :
    (polyMatrixDef_6 a N G).mulVec v o = auxDef_1910 (polyDef_5 (N - 1) (a * N) (N - 1) (a * N) v * G +
      polyDef_122 (N - 1) (a * N) (N - 1) (a * N) v * derivative G) (auxDef_8103 (2 * N) (2 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)), polyMatrixDef_6 a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [polyMatrixDef_6, Fin.addCases_left, Fin.addCases_right, polyDef_5, polyDef_122, polySumDef_2, Finset.sum_mul,
    mul_assoc, eq_of_poly_lem_90, sum_eq_of_poly_finset_lem_7]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> rw [eq_of_poly_lem_103, mul_comm]

end Ring

section Field
variable {K : Type} [Field K]

lemma iff_of_poly_lem_19 (G u w : K[X][X]) : polyDef_18 G u w ↔ polyDef_202 G u = G * w := Iff.rfl

variable {a N : ℕ} {G : K[X][X]}

lemma of_poly_lem_128 (hG : AuxNs5388 N (a * N) G) {u w : K[X][X]} (hu : AuxNs5388 (N - 1) (a * N) u)
    (hw : AuxNs5388 (2 * N) (2 * a * N) w) : AuxNs5388 (3 * N) (3 * a * N) (polyDef_202 G u - G * w) := by
  have hg := hG.aux_lem_224
  have h_step_6257 := hG.aux_decl_807
  have hgt := hg.aux_decl_807
  have hdu : AuxNs5388 (2 * N) (2 * a * N) (polyDef_73 G u) :=
    ((hg.mul hu.aux_decl_807).mono (by omega) (le_of_eq (by ring))).aux_sym_60
      ((h_step_6257.mul hu.aux_lem_224).mono (by omega) (le_of_eq (by ring)))
  have aux_sym_4448 : AuxNs5388 (2 * N) (2 * a * N) (polyDef_73 G (derivative G)) :=
    ((hg.mul hgt).mono (by omega) (le_of_eq (by ring))).aux_sym_60
      ((h_step_6257.mul hg.aux_lem_224).mono (by omega) (le_of_eq (by ring)))
  exact (((hg.mul hdu).mono (by omega) (le_of_eq (by ring))).aux_sym_60
    ((hu.mul aux_sym_4448).mono (by omega) (le_of_eq (by ring)))).aux_sym_60 ((hG.mul hw).mono (by omega) (le_of_eq (by ring)))

lemma of_poly_lem_138 (hG : AuxNs5388 N (a * N) G) {x y : K[X][X]} (hx : AuxNs5388 (N - 1) (a * N) x)
    (hy : AuxNs5388 (N - 1) (a * N) y) : AuxNs5388 (2 * N) (2 * a * N) (x * G + y * derivative G) :=
  ((hx.mul hG).mono (by omega) (le_of_eq (by ring))).add
    ((hy.mul hG.aux_lem_224).mono (by omega) (le_of_eq (by ring)))

lemma matrix_iff_lem_5 (hG : AuxNs5388 N (a * N) G) (v : Fin (auxDef_8193 a N) → K) :
    (polyMatrixDef_4 a N G).mulVec v = 0 ↔ polyDef_18 G (polyDef_5 (N - 1) (a * N) (2 * N) (2 * a * N) v)
      (polyDef_122 (N - 1) (a * N) (2 * N) (2 * a * N) v) := by
  rw [iff_of_poly_lem_19]
  constructor
  · intro h
    rw [← sub_eq_zero]
    have hu := aux_lem_2795 (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
    have hw := aux_lem_29885 (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
    have hP := of_poly_lem_128 hG hu hw
    refine eq_zero_of_poly_lem_9 hP fun o => ?_
    rw [← matrix_eq_of_poly_lem, h, Pi.zero_apply]
  · intro h
    funext o
    rw [matrix_eq_of_poly_lem, sub_eq_zero.mpr h, poly_eq_zero_lem_22, Pi.zero_apply]

lemma matrix_iff_lem_9 (hG : AuxNs5388 N (a * N) G) (v : Fin (auxDef_12128 a N) → K) :
    (polyMatrixDef_6 a N G).mulVec v = 0 ↔ polyDef_5 (N - 1) (a * N) (N - 1) (a * N) v * G +
      polyDef_122 (N - 1) (a * N) (N - 1) (a * N) v * derivative G = 0 := by
  constructor
  · intro h
    refine eq_zero_of_poly_lem_9 (of_poly_lem_138 hG (aux_lem_2795 (A' := N - 1) (T' := a * N) v)
      (aux_lem_29885 (A := N - 1) (T := a * N) v)) fun o => ?_
    rw [← matrix_eq_of_poly_lem_2, h, Pi.zero_apply]
  · intro h
    funext o
    rw [matrix_eq_of_poly_lem_2, h, poly_eq_zero_lem_22, Pi.zero_apply]

lemma finrank_linear_map_eq_of_matrix_lem {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = n := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

lemma finrank_le_of_submodule_lin_indep_lem {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (p : Submodule K V)
    {x y : V} (hx : x ∈ p) (hy : y ∈ p) (hli : LinearIndependent K ![x, y]) : 2 ≤ Module.finrank K p := by
  have aux_sym_2720 : Submodule.span K (Set.range ![x, y]) ≤ p := by
    rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have h := Submodule.finrank_mono aux_sym_2720
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at h

lemma finrank_le_of_submodule_lem {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (p : Submodule K V)
    {x : V} (hx : x ∈ p) (h0 : x ≠ 0) : 1 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  rwa [finrank_span_singleton h0] at h

end Field

theorem aux_lem_19160 : polyRingHomDef_4 := by
  intro a N R _ G K _ φ hN hG
  rw [eq_of_poly_ring_hom_lem_22, eq_of_poly_ring_hom_lem_51]
  have : FiniteDimensional K (Fin (auxDef_8193 a N) → K) := inferInstance
  have : FiniteDimensional K (Fin (auxDef_12128 a N) → K) := inferInstance
  have aux_sym_3937 : ∀ v, v ∈ LinearMap.ker (polyMatrixDef_4 a N (G.map (mapRingHom φ))).mulVecLin ↔
      polyDef_18 (G.map (mapRingHom φ)) (polyDef_5 (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (polyDef_122 (N - 1) (a * N) (2 * N) (2 * a * N) v) := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, matrix_iff_lem_5 hG]
  have aux_sym_9183 : ∀ v, v ∈ LinearMap.ker (polyMatrixDef_6 a N (G.map (mapRingHom φ))).mulVecLin ↔
      polyDef_5 (N - 1) (a * N) (N - 1) (a * N) v * G.map (mapRingHom φ) +
        polyDef_122 (N - 1) (a * N) (N - 1) (a * N) v * derivative (G.map (mapRingHom φ)) = 0 := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, matrix_iff_lem_9 hG]
  have h_step_52195 : (polyMatrixDef_4 a N (G.map (mapRingHom φ))).rank +
      Module.finrank K (LinearMap.ker (polyMatrixDef_4 a N (G.map (mapRingHom φ))).mulVecLin) = auxDef_8193 a N :=
    finrank_linear_map_eq_of_matrix_lem _
  have h_step_38917 : (polyMatrixDef_6 a N (G.map (mapRingHom φ))).rank +
      Module.finrank K (LinearMap.ker (polyMatrixDef_6 a N (G.map (mapRingHom φ))).mulVecLin) = auxDef_12128 a N :=
    finrank_linear_map_eq_of_matrix_lem _
  have hg : AuxNs5388 (N - 1) (a * N) (derivative (G.map (mapRingHom φ))) := hG.aux_lem_224
  have hg0 : (polyDef_196 (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0 :
      Fin (auxDef_8193 a N) → K) ∈ LinearMap.ker (polyMatrixDef_4 a N (G.map (mapRingHom φ))).mulVecLin := by
    refine (aux_sym_3937 _).mpr ?_
    rw [eq_of_poly_lem_254 _ hg, eq_of_poly_lem_17 _ poly_lem_67, iff_of_poly_lem_19, eq_zero_of_poly_lem_36, mul_zero]
  refine ⟨fun H => ?_, fun hd u w hu hw hR aux_sym_8036 => ?_, fun H => ?_, fun x y hx hy hxy aux_sym_8036 => ?_⟩
  · have hle : LinearMap.ker (polyMatrixDef_4 a N (G.map (mapRingHom φ))).mulVecLin ≤
        Submodule.span K {(polyDef_196 (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0 :
          Fin (auxDef_8193 a N) → K)} := by
      intro v aux_sym_6589
      rw [aux_sym_3937] at aux_sym_6589
      obtain ⟨hw0, c, hc⟩ := H _ _ (aux_lem_2795 (A' := 2 * N) (T' := 2 * a * N) v)
        (aux_lem_29885 (A := N - 1) (T := a * N) v) aux_sym_6589
      refine (Submodule.mem_span_singleton (R := K) (M := Fin (auxDef_8193 a N) → K)).mpr ⟨c, ?_⟩
      have e := aux_eq_lem_15546 (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
      rw [hc, hw0, ← mul_zero (C (C c)), ← eq_of_poly_lem_86] at e
      exact e
    have hfin : Module.Finite K (Submodule.span K {(polyDef_196 (N - 1) (a * N) (2 * N) (2 * a * N)
        (derivative (G.map (mapRingHom φ))) 0 : Fin (auxDef_8193 a N) → K)}) :=
      FiniteDimensional.finiteDimensional_submodule _
    have h1 := (@Submodule.finrank_mono _ _ _ _ _ _ _ _ hfin hle).trans (finrank_span_le_card _)
    rw [Set.toFinset_singleton, Finset.card_singleton] at h1
    have h_step_48525 : Module.finrank K (LinearMap.ker (polyMatrixDef_4 a N (G.map (mapRingHom φ))).mulVecLin) ≤ 1 := h1
    omega
  · have h1 : (polyDef_196 (N - 1) (a * N) (2 * N) (2 * a * N) u w : Fin (auxDef_8193 a N) → K) ∈
        LinearMap.ker (polyMatrixDef_4 a N (G.map (mapRingHom φ))).mulVecLin := by
      refine (aux_sym_3937 _).mpr ?_
      rw [eq_of_poly_lem_254 _ hu, eq_of_poly_lem_17 _ hw]
      exact hR
    have hli : LinearIndependent K ![(polyDef_196 (N - 1) (a * N) (2 * N) (2 * a * N) u w : Fin (auxDef_8193 a N) → K),
        polyDef_196 (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0] := by
      refine linearIndependent_fin2.mpr ⟨?_, fun c hc => ?_⟩
      · intro h0
        exact hd (eq_of_poly_lem_240 hg poly_lem_67 poly_lem_67 poly_lem_67 (h0.trans poly_eq_zero_lem_2.symm)).1
      · change c • polyDef_196 (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0 =
          polyDef_196 (N - 1) (a * N) (2 * N) (2 * a * N) u w at hc
        rw [eq_of_poly_lem_86, mul_zero] at hc
        have huw := eq_of_poly_lem_240 (hg.aux_lem_207 c) poly_lem_67 hu hw hc
        rcases aux_sym_8036 with h | h
        · exact h huw.2.symm
        · exact h c huw.1.symm
    have h2 := finrank_le_of_submodule_lin_indep_lem (V := Fin (auxDef_8193 a N) → K) _ h1 hg0 hli
    have h2' : 2 ≤ Module.finrank K (LinearMap.ker (polyMatrixDef_4 a N (G.map (mapRingHom φ))).mulVecLin) := h2
    omega
  · have hbot : LinearMap.ker (polyMatrixDef_6 a N (G.map (mapRingHom φ))).mulVecLin = ⊥ := by
      rw [eq_bot_iff]
      intro v aux_sym_6589
      rw [aux_sym_9183] at aux_sym_6589
      obtain ⟨hx0, hy0⟩ := H _ _ (aux_lem_2795 (A' := N - 1) (T' := a * N) v)
        (aux_lem_29885 (A := N - 1) (T := a * N) v) aux_sym_6589
      have hv' := aux_eq_lem_15546 (A := N - 1) (T := a * N) (A' := N - 1) (T' := a * N) v
      rw [hx0, hy0, poly_eq_zero_lem_2] at hv'
      exact (Submodule.mem_bot K).mpr hv'.symm
    rw [hbot, finrank_bot] at h_step_38917
    omega
  · have aux_sym_6589 : (polyDef_196 (N - 1) (a * N) (N - 1) (a * N) x y : Fin (auxDef_12128 a N) → K) ∈
        LinearMap.ker (polyMatrixDef_6 a N (G.map (mapRingHom φ))).mulVecLin := by
      refine (aux_sym_9183 _).mpr ?_
      rw [eq_of_poly_lem_254 _ hx, eq_of_poly_lem_17 _ hy]
      exact hxy
    have aux_sym_10642 : (polyDef_196 (N - 1) (a * N) (N - 1) (a * N) x y : Fin (auxDef_12128 a N) → K) ≠ 0 := by
      intro h0
      have hxy0 := eq_of_poly_lem_240 hx hy poly_lem_67 poly_lem_67 (h0.trans poly_eq_zero_lem_2.symm)
      rcases aux_sym_8036 with h | h
      · exact h hxy0.1
      · exact h hxy0.2
    have h1 := finrank_le_of_submodule_lem (V := Fin (auxDef_12128 a N) → K) _ aux_sym_6589 aux_sym_10642
    have h_step_48525 : 1 ≤ Module.finrank K (LinearMap.ker (polyMatrixDef_6 a N (G.map (mapRingHom φ))).mulVecLin) := h1
    omega

end aux_sym_5167.D
