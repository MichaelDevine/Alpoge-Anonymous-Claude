module
public import Proofs.MatrixLinear.CurveReductionLocalNatDegLe
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEqPart4
public import Proofs.ArtinGalois.CurveReductionCoeffNatDeg

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open NumberField AbcStatement Polynomial ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

section Triangle

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

def IsMatrixLinearLePred4 (D n : ℕ) (u v : A) (t : Fin (D + 1) × Fin n) : A :=
  if (t.1 : ℕ) + t.2 ≤ D then u ^ (t.1 : ℕ) * v ^ (t.2 : ℕ) else 0

def IsSumLePred80 (D n : ℕ) (c : Fin (D + 1) × Fin n → R) : R[X][Y] :=
  ∑ t, if (t.1 : ℕ) + t.2 ≤ D then C (C (c t) * X ^ (t.1 : ℕ)) * Y ^ (t.2 : ℕ) else 0

theorem sum_eq_lem_1400 (u v : A) (D n : ℕ) (c : Fin (D + 1) × Fin n → R) :
    aevalAeval u v (IsSumLePred80 D n c) = ∑ t, c t • IsMatrixLinearLePred4 D n u v t := by
  simp only [IsSumLePred80, IsMatrixLinearLePred4, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp [Algebra.smul_def, mul_assoc]

theorem submodule_deg_lt_lem (D n : ℕ) (c : Fin (D + 1) × Fin n → R) : (IsSumLePred80 D n c).degree < n := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun t _ => ?_
  split_ifs
  · rw [mem_degreeLT]
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast t.2.2)
  · exact Submodule.zero_mem _

theorem coeff_deg_nat_deg_lt_lem (D n : ℕ) (c : Fin (D + 1) × Fin n → R) : ArtinGaloisNs2758 D (IsSumLePred80 D n c) := by
  refine ArtinGaloisNs2758.core_arithmetic_prop_lem_8 _ fun t _ => ?_
  split_ifs with ht
  · refine ((coeff_eq_of_nat_deg_lem_2 (natDegree_C_mul_X_pow_le _ _)).mul (deriv_coeff_eq_lem_78.pow _)).mono ?_
    omega
  · intro i j hij
    simp at hij

theorem coeff_eq_of_deg_lem {D n : ℕ} {q : R[X][Y]} (hq : q.degree < n) (hD : ArtinGaloisNs2758 D q) :
    q = IsSumLePred80 D n fun t => (q.coeff t.2).coeff t.1 := by
  have hsum {T : Type} [CommRing T] {r : T[X]} {m : ℕ} (h : r.degree < m) :
      ∑ i : Fin m, C (r.coeff i) * X ^ (i : ℕ) = r :=
    (sum_fin (fun i a => C a * X ^ i) (fun _ => by simp) h).trans (sum_C_mul_X_pow_eq r)
  have hc (j : ℕ) : ((q.coeff j)).degree < (D + 1 : ℕ) :=
    degree_le_natDegree.trans_lt <| by
      have := hD.coeff_nat_deg_abs_eq_zero_lem j
      exact_mod_cast (show (q.coeff j).natDegree < D + 1 by omega)
  conv_lhs => rw [← hsum hq]
  simp only [IsSumLePred80, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← hsum (hc j)]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · have : (q.coeff j).coeff i = 0 := by
      by_contra h0
      exact h (hD _ _ h0)
    simp [this]

end Triangle

theorem submodule_eq_lem_22 {F K : Type} [Field F] [Field K] [Algebra F K] {ι : Type} (w : ι → K) (c : K) :
    Submodule.span F (Set.range fun a => w a * c) =
      (Submodule.span F (Set.range w)).map (LinearMap.mulRight F c) := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

namespace SchemesCurvesNs262

variable {g d : ℕ} {X : SchemesCurvesNs262 g d} {c : ℕ} {α : Type} [Fintype α] {e : α → X.K}
  {la la' : Fin 3 → α → Fin (c + 1)} {G G' : X.F[X][Y]}

abbrev MatrixLinearStruct348 (g k : ℕ) : Type :=
  (Fin (k * (8 * g - 8) ^ 2 + 1) × Fin (8 * g - 8)) ⊕ (Fin (k * (8 * g - 8) ^ 2 + 1) × Fin (8 * g - 8))

def derivDef_40 (e : α → X.K) (la la' : Fin 3 → α → Fin (c + 1)) (G G' : X.F[X][Y]) (k : ℕ) : MatrixLinearStruct348 g k → X.K :=
  Sum.elim
    (fun t => IsMatrixLinearLePred4 _ _ (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) t /
      aevalAeval (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) (derivative G) ^ (k * (8 * g - 8)))
    fun t => -(IsMatrixLinearLePred4 _ _ (artinGaloisDef_278 (artinGaloisDef_1340 e la')) (artinGaloisDef_1564 (artinGaloisDef_1340 e la')) t *
      (matrixLinearDef_196 X.F X.x (artinGaloisDef_278 (artinGaloisDef_1340 e la')) / matrixLinearDef_196 X.F X.x (artinGaloisDef_278 (artinGaloisDef_1340 e la))) ^ k /
      aevalAeval (artinGaloisDef_278 (artinGaloisDef_1340 e la')) (artinGaloisDef_1564 (artinGaloisDef_1340 e la')) (derivative G') ^ (k * (8 * g - 8)))

theorem submodule_sum_eq_lem_6 (hg : 2 ≤ g) (h : X.PolynomialRingsNs2092 e la G) (h' : X.PolynomialRingsNs2092 e la' G')
    (hcov : X.CoreArithmeticNs150 e la la' G G') {k : ℕ} (hk : 0 < k) {ι : Type}
    (z : ι → MatrixLinearStruct348 g k → X.F)
    (hz : ∀ c, ∑ i, c i • derivDef_40 e la la' G G' k i = 0 ↔ c ∈ Submodule.span X.F (Set.range z)) :
    Submodule.span X.F (Set.range fun a => (∑ t, z a (Sum.inl t) • derivDef_40 e la la' G G' k (Sum.inl t)) *
      matrixLinearDef_196 X.F X.x (artinGaloisDef_278 (artinGaloisDef_1340 e la)) ^ k) = X.SchemesCurvesStruct118 k := by
  obtain ⟨-, hY, hD⟩ := h.matrix_linear_ne_zero_lem_18
  obtain ⟨-, hY', hD'⟩ := h'.matrix_linear_ne_zero_lem_18
  let Φ : (MatrixLinearStruct348 g k → X.F) →ₗ[X.F] X.K := ∑ t, (LinearMap.proj (R := X.F) (φ := fun _ => X.F)
    (Sum.inl t : MatrixLinearStruct348 g k)).smulRight
    (derivDef_40 e la la' G G' k (Sum.inl t) * matrixLinearDef_196 X.F X.x (artinGaloisDef_278 (artinGaloisDef_1340 e la)) ^ k)
  have hΦ : ∀ c, Φ c = (∑ t, c (Sum.inl t) • derivDef_40 e la la' G G' k (Sum.inl t)) *
      matrixLinearDef_196 X.F X.x (artinGaloisDef_278 (artinGaloisDef_1340 e la)) ^ k := fun c => by
    simp [Φ, Finset.sum_mul]
  have hinr : ∀ c : MatrixLinearStruct348 g k → X.F, ∑ t, c (Sum.inr t) • derivDef_40 e la la' G G' k (Sum.inr t) =
      -((∑ t, c (Sum.inr t) • IsMatrixLinearLePred4 _ _ (artinGaloisDef_278 (artinGaloisDef_1340 e la')) (artinGaloisDef_1564 (artinGaloisDef_1340 e la')) t) *
        (matrixLinearDef_196 X.F X.x (artinGaloisDef_278 (artinGaloisDef_1340 e la')) / matrixLinearDef_196 X.F X.x (artinGaloisDef_278 (artinGaloisDef_1340 e la))) ^ k /
        aevalAeval (artinGaloisDef_278 (artinGaloisDef_1340 e la')) (artinGaloisDef_1564 (artinGaloisDef_1340 e la')) (derivative G') ^ (k * (8 * g - 8))) :=
    fun c => by
      simp only [derivDef_40, Sum.elim_inr, smul_neg, Finset.sum_neg_distrib, Finset.sum_div, Finset.sum_mul,
        smul_div_assoc, smul_mul_assoc]
  have hrel : ∀ c : MatrixLinearStruct348 g k → X.F, ∑ i, c i • derivDef_40 e la la' G G' k i = 0 ↔
      ∑ t, c (Sum.inl t) • derivDef_40 e la la' G G' k (Sum.inl t) =
      (∑ t, c (Sum.inr t) • IsMatrixLinearLePred4 _ _ (artinGaloisDef_278 (artinGaloisDef_1340 e la')) (artinGaloisDef_1564 (artinGaloisDef_1340 e la')) t) *
        (matrixLinearDef_196 X.F X.x (artinGaloisDef_278 (artinGaloisDef_1340 e la')) / matrixLinearDef_196 X.F X.x (artinGaloisDef_278 (artinGaloisDef_1340 e la))) ^ k /
        aevalAeval (artinGaloisDef_278 (artinGaloisDef_1340 e la')) (artinGaloisDef_1564 (artinGaloisDef_1340 e la')) (derivative G') ^ (k * (8 * g - 8)) :=
    fun c => by rw [Fintype.sum_sum_type, hinr, ← sub_eq_add_neg, sub_eq_zero]
  have hinl : ∀ c : MatrixLinearStruct348 g k → X.F, ∑ t, c (Sum.inl t) • derivDef_40 e la la' G G' k (Sum.inl t) =
      aevalAeval (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) (IsSumLePred80 _ _ fun t => c (Sum.inl t)) /
        aevalAeval (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) (derivative G) ^ (k * (8 * g - 8)) :=
    fun c => by
      simp only [derivDef_40, Sum.elim_inl, sum_eq_lem_1400, Finset.sum_div, smul_div_assoc]
  have hA : ∀ c, X.DerivInjStruct2 (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) G k (Φ c)
      (IsSumLePred80 _ _ fun t => c (Sum.inl t)) := fun c =>
    ⟨submodule_deg_lt_lem _ _ _, coeff_deg_nat_deg_lt_lem _ _ _, by rw [hΦ, hinl]; field_simp⟩
  have hB : ∀ c, ∑ i, c i • derivDef_40 e la la' G G' k i = 0 →
      X.DerivInjStruct2 (artinGaloisDef_278 (artinGaloisDef_1340 e la')) (artinGaloisDef_1564 (artinGaloisDef_1340 e la')) G' k (Φ c)
        (IsSumLePred80 _ _ fun t => c (Sum.inr t)) := fun c hc =>
    ⟨submodule_deg_lt_lem _ _ _, coeff_deg_nat_deg_lt_lem _ _ _, by
      rw [hΦ, (hrel c).1 hc, sum_eq_lem_1400]
      simp only [div_pow]
      field_simp⟩
  have h_mem_hyp_2074 : Submodule.span X.F (Set.range fun a => (∑ t, z a (Sum.inl t) • derivDef_40 e la la' G G' k (Sum.inl t)) *
      matrixLinearDef_196 X.F X.x (artinGaloisDef_278 (artinGaloisDef_1340 e la)) ^ k) = (Submodule.span X.F (Set.range z)).map Φ := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 2
    funext a
    exact (hΦ (z a)).symm
  rw [h_mem_hyp_2074]
  refine le_antisymm ?_ fun s hs => ?_
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact matrix_linear_mem_lem_2102 h h' hcov (hA (z a)) (hB (z a) ((hz _).2 (Submodule.subset_span ⟨a, rfl⟩)))
  obtain ⟨N, hN⟩ := h.matrix_linear_exists_lem_832 hg hk hs
  obtain ⟨N', hN'⟩ := h'.matrix_linear_exists_lem_832 hg hk hs
  let c : MatrixLinearStruct348 g k → X.F := Sum.elim (fun t => (N.coeff t.2).coeff t.1) fun t => (N'.coeff t.2).coeff t.1
  have e1 : aevalAeval (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) (IsSumLePred80 _ _ fun t => c (Sum.inl t)) =
      aevalAeval (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) N := by
    rw [coeff_eq_of_deg_lem (q := N) hN.degree_lt hN.coeff_nat_deg_le_lem_88]
    rfl
  have e2 : ∑ t, c (Sum.inr t) • IsMatrixLinearLePred4 _ _ (artinGaloisDef_278 (artinGaloisDef_1340 e la')) (artinGaloisDef_1564 (artinGaloisDef_1340 e la')) t =
      aevalAeval (artinGaloisDef_278 (artinGaloisDef_1340 e la')) (artinGaloisDef_1564 (artinGaloisDef_1340 e la')) N' := by
    rw [coeff_eq_of_deg_lem (q := N') hN'.degree_lt hN'.coeff_nat_deg_le_lem_88, sum_eq_lem_1400]
    rfl
  have n1 := eq_div_of_mul_eq (pow_ne_zero _ hD) hN.eq
  have polynomial_rings_not_lem_24 := eq_div_of_mul_eq (pow_ne_zero _ hD') hN'.eq
  refine ⟨c, (hz c).1 ((hrel c).2 ?_), ?_⟩
  · rw [hinl, e1, e2, n1, polynomial_rings_not_lem_24]
    simp only [div_pow]
    field_simp
  · rw [hΦ, hinl, e1, n1]
    field_simp

end SchemesCurvesNs262

namespace ArtinGaloisNs702

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o}

theorem sum_mem_lem_1558 {ι : Type} [Fintype ι] (c : ι → PolynomialRingsNs822 F H) {w : ι → ∀ o, K o}
    (hw : ∀ i, w i ∈ ArtinGaloisNs702 F H x y) :
    (fun o => ∑ i, (c i).1 o • w i o) ∈ ArtinGaloisNs702 F H x y := by
  convert sum_mem fun i (_ : i ∈ Finset.univ) => artin_galois_mem_lem_26 (c i) (hw i) using 1
  funext o
  simp [Finset.sum_apply]

end ArtinGaloisNs702

end Arithmetic2.CurveReduction
