module
public import Proofs.Measure.MeasureGaloisNumberField141
public import Proofs.Galois.GaloisNumberFieldPolyEq2
public import Proofs.MvPolynomial.MvpolyPolyMatrix161
public import Proofs.Measure.MeasurePolySubmodule2
public import Proofs.Polynomial.PolyMatrixDet46

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace aux_sym_10207.AuxNs214.aux_sym_7961

open aux_sym_4249 aux_sym_9833 aux_sym_9833.Field aux_sym_10020

namespace MeasureGaloisNs71

variable {L : Type} [Field L] [NumberField L]

theorem aux_lem_17714 (x : L) : NumberField.house (-x) = NumberField.house x := by
  simp [NumberField.house]

theorem aux_lem_4770 : NumberField.house (1 : L) = 1 := by
  simpa using NumberField.house_pow (1 : L) 0

def AuxNs2886 (c : ℝ) (F : (𝓞 L)[X]) : Prop :=
  ∀ n, NumberField.house (algebraMap (𝓞 L) L (F.coeff n)) ≤ c

theorem aux_lem_14574 : AuxNs2886 (L := L) 1 1 := by
  intro n
  rw [Polynomial.coeff_one]
  split_ifs
  · simp [aux_lem_4770]
  · simp [NumberField.house]

theorem of_number_field_alg_hom_lem_2 {c H : ℝ} {F : (𝓞 L)[X]} (hF : AuxNs2886 c F) {a b : 𝓞 L}
    (ha : NumberField.house (algebraMap (𝓞 L) L a) ≤ H) (hb : NumberField.house (algebraMap (𝓞 L) L b) ≤ H) :
    AuxNs2886 (2 * H * c) ((C a * X + C b) * F) := by
  have hc : 0 ≤ c := le_trans (NumberField.house_nonneg _) (hF 0)
  have hH : 0 ≤ H := le_trans (NumberField.house_nonneg _) ha
  have key : ∀ (x : 𝓞 L) (m : ℕ), NumberField.house (algebraMap (𝓞 L) L x) ≤ H →
      NumberField.house (algebraMap (𝓞 L) L (x * F.coeff m)) ≤ H * c := by
    intro x m hx
    rw [map_mul]
    exact (NumberField.house_mul_le _ _).trans
      (mul_le_mul hx (hF m) (NumberField.house_nonneg _) hH)
  intro n
  rcases n with _ | n
  · have e : ((C a * X + C b) * F).coeff 0 = b * F.coeff 0 := by
      simp [add_mul, mul_assoc, coeff_C_mul]
    rw [e]; nlinarith [key b 0 hb]
  · have e : ((C a * X + C b) * F).coeff (n + 1) = a * F.coeff n + b * F.coeff (n + 1) := by
      simp [add_mul, mul_assoc, coeff_C_mul, coeff_X_mul]
    rw [e, map_add]
    have h1 := key a n ha; have h2 := key b (n + 1) hb
    have := NumberField.house_add_le (algebraMap (𝓞 L) L (a * F.coeff n)) (algebraMap (𝓞 L) L (b * F.coeff (n + 1)))
    linarith

theorem of_number_field_matrix_lem_3 {c H : ℝ} {F : (𝓞 L)[X]} (hF : AuxNs2886 c F) {g : Matrix (Fin 2) (Fin 2) (𝓞 L)}
    {i : Fin 2} (hg : ∀ j, NumberField.house (algebraMap (𝓞 L) L (g i j)) ≤ H) (n : ℕ) :
    AuxNs2886 ((2 * H) ^ n * c) (aux_sym_10033.polyMatrixDef_9 g i ^ n * F) := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    have := of_number_field_alg_hom_lem_2 ih (hg 0) (hg 1)
    have e1 : (2 * H) ^ (n + 1) * c = 2 * H * ((2 * H) ^ n * c) := by ring
    have e2 : aux_sym_10033.polyMatrixDef_9 g i ^ (n + 1) * F = (C (g i 0) * X + C (g i 1)) * (aux_sym_10033.polyMatrixDef_9 g i ^ n * F) := by
      rw [pow_succ', mul_assoc]
      rfl
    rw [e1, e2]
    exact this

end MeasureGaloisNs71

namespace MeasureGaloisNs71

theorem coeff_sum_eq_of_poly_lem_4 {K : Type} [CommRing K] (Q F : K[X]) {n r : ℕ} (hr : r < n) :
    ∑ j : Fin n, (Q * X ^ (j : ℕ)).coeff r * F.coeff j = (Q * F).coeff r := by
  rw [mul_comm Q F, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => F.coeff a * Q.coeff c)]
  simp only [Fin.sum_univ_eq_sum_range (fun j => (Q * X ^ j).coeff r * F.coeff j) n]
  simp_rw [coeff_mul_X_pow', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun j => j ≤ r) = Finset.range (r + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem eq_of_poly_lem_241 {K : Type} [CommRing K] (Q R : K[X]) (n : ℕ) :
    aux_sym_10033.polyMatrixCoeffDef_3 Q n n * aux_sym_10033.polyMatrixCoeffDef_3 R n n = aux_sym_10033.polyMatrixCoeffDef_3 (Q * R) n n := by
  ext r i
  simp only [Matrix.mul_apply, aux_sym_10033.polyMatrixCoeffDef_3]
  rw [coeff_sum_eq_of_poly_lem_4 Q (R * X ^ (i : ℕ)) r.2, mul_assoc]

theorem poly_eq_of_coeff_lem_5 {K : Type} [Field K] (Q : K[X]) (hQ : Q.coeff 0 ≠ 0) (n : ℕ) :
    ∃ R : K[X], aux_sym_10033.polyMatrixCoeffDef_3 Q n n * aux_sym_10033.polyMatrixCoeffDef_3 R n n = 1 := by
  have hX : IsCoprime (X ^ n : K[X]) Q := by
    apply IsCoprime.pow_left
    rw [Irreducible.coprime_iff_not_dvd irreducible_X, X_dvd_iff]
    exact hQ
  obtain ⟨a, c, hac⟩ := hX
  refine ⟨c, ?_⟩
  rw [eq_of_poly_lem_241]
  have aux_sym_9943 : Q * c = 1 - a * X ^ n := by rw [← hac]; ring
  ext r i
  simp only [aux_sym_10033.polyMatrixCoeffDef_3, Matrix.one_apply]
  rw [aux_sym_9943, sub_mul, one_mul, coeff_sub, mul_assoc, ← pow_add, coeff_mul_X_pow', coeff_X_pow]
  have hr : ¬ (n + (i : ℕ) ≤ r) := by omega
  rw [if_neg hr, sub_zero]; simp only [Fin.ext_iff]

variable {L : Type} [Field L] {k m : ℕ}

def aux_sym_7739 (f : Fin k → Matrix (Fin m) (Fin m) L) : Matrix (Fin k × Fin m) (Fin k × Fin m) L :=
  Matrix.of fun p p' => if p.1 = p'.1 then f p.1 p.2 p'.2 else 0

theorem aux_sym_7797 (f g : Fin k → Matrix (Fin m) (Fin m) L) : aux_sym_7739 f * aux_sym_7739 g = aux_sym_7739 fun v => f v * g v := by
  ext p p'
  simp only [aux_sym_7739, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.1]
  · by_cases hp : p.1 = p'.1
    · simp [hp, Matrix.mul_apply]
    · simp [hp]
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

theorem aux_lem_2259 : aux_sym_7739 (fun _ : Fin k => (1 : Matrix (Fin m) (Fin m) L)) = 1 := by
  ext p p'
  simp only [aux_sym_7739, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : p.1 = p'.1 <;> by_cases h2 : p.2 = p'.2 <;> simp [h1, h2]

end MeasureGaloisNs71

namespace MeasureGaloisNs71

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {k : ℕ}

theorem matrix_eq_lem_60 (E : h.AuxNs4061 k) (v : Fin k) : (E.aux_sym_9587 v)⁻¹ = (E.aux_sym_9587 v).adjugate := by
  rw [Matrix.inv_def, E.one v]
  simp

theorem number_field_le_lem_16 (E : h.AuxNs4061 k) (v : Fin k) (i j : Fin 2) :
    NumberField.house (algebraMap (𝓞 L) L (E.aux_sym_9587 v i j)) ≤ (E.H : ℝ) := by
  simpa using E.bound v i j

theorem number_field_alg_hom_le_lem_2 (E : h.AuxNs4061 k) (v : Fin k) (i j : Fin 2) :
    NumberField.house (algebraMap (𝓞 L) L ((E.aux_sym_9587 v)⁻¹ i j)) ≤ (E.H : ℝ) := by
  rw [matrix_eq_lem_60, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [aux_lem_17714, number_field_le_lem_16]

theorem card_prod_mem_of_finset_lem_6 (E : h.AuxNs4061 k) (b : ℕ) (s : Finset (Fin k)) :
    AuxNs2886 ((2 * (E.H : ℝ)) ^ (2 * b * s.card)) (∏ w ∈ s, aux_sym_3447 E w ^ (2 * b)) := by
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_14574 (L := L)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have := of_number_field_matrix_lem_3 ih (g := E.aux_sym_9587 a) (i := 0) (fun j => number_field_le_lem_16 E a 0 j) (2 * b)
    rw [show 2 * b * (s.card + 1) = 2 * b + 2 * b * s.card by ring, pow_add]
    exact this

theorem aux_le_lem_683 (E : h.AuxNs4061 k) : (1 : ℝ) ≤ 2 * (E.H : ℝ) := by
  have : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  linarith

theorem number_field_alg_hom_le_lem_4 (E : h.AuxNs4061 k) (b : ℕ) (p : Fin k × Fin (2 * b)) (j : Fin (aux_sym_8738 k b)) :
    NumberField.house (algebraMap (𝓞 L) L (aux_decl_19 E b p j)) ≤ (2 * (E.H : ℝ)) ^ aux_sym_8738 k b := by
  have h1 := of_number_field_matrix_lem_3 (aux_lem_14574 (L := L)) (g := (E.aux_sym_9587 p.1)⁻¹) (i := 1)
    (fun j => number_field_alg_hom_le_lem_2 E p.1 1 j) (aux_sym_8738 k b - 1 - j)
  have h2 := of_number_field_matrix_lem_3 h1 (g := (E.aux_sym_9587 p.1)⁻¹) (i := 0) (fun j => number_field_alg_hom_le_lem_2 E p.1 0 j) j
  simp only [mul_one, ← pow_add] at h2
  refine (h2 p.2).trans (pow_le_pow_right₀ (aux_le_lem_683 E) ?_)
  have := j.2; omega

theorem number_field_alg_hom_le_lem (E : h.AuxNs4061 k) (b : ℕ) (r : Fin (aux_sym_8738 k b)) (p : Fin k × Fin (2 * b)) :
    NumberField.house (algebraMap (𝓞 L) L (aux_decl_11 E b r p)) ≤ (2 * (E.H : ℝ)) ^ aux_sym_8738 k b := by
  have h0 := card_prod_mem_of_finset_lem_6 E b (Finset.univ.erase p.1)
  have h1 := of_number_field_matrix_lem_3 h0 (g := E.aux_sym_9587 p.1) (i := 1) (fun j => number_field_le_lem_16 E p.1 1 j) (2 * b - 1 - p.2)
  have h2 := of_number_field_matrix_lem_3 h1 (g := E.aux_sym_9587 p.1) (i := 0) (fun j => number_field_le_lem_16 E p.1 0 j) p.2
  simp only [← mul_assoc, ← pow_add] at h2
  refine (h2 r).trans (pow_le_pow_right₀ (aux_le_lem_683 E) ?_)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have h2b := p.2.2; have hk := p.1.2
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold aux_sym_8738; simp only [Nat.add_sub_cancel]
  rw [show 2 * (k' + 1) * b = 2 * b * k' + 2 * b by ring]
  generalize 2 * b * k' = t; omega

theorem alg_hom_lem_139 (E : h.AuxNs4061 k) (b : ℕ) :
    (GaloisNumberFieldNs121.matrixDef_127 E b).map (algebraMap (𝓞 L) L) =
      aux_sym_7739 fun v => aux_sym_10033.polyMatrixCoeffDef_3 ((GaloisNumberFieldNs121.aux_sym_9275 E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  ext p p'
  simp only [GaloisNumberFieldNs121.matrixDef_127, aux_sym_7739, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · simp only [aux_sym_10033.polyMatrixCoeffDef_3, ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  · simp

theorem matrix_alg_hom_lem_2 (E : h.AuxNs4061 k) (b : ℕ) :
    (toF (aux_decl_19 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (aux_sym_8738 k b)) L) *
      (toF (aux_decl_11 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) L) =
      aux_sym_7739 fun v => aux_sym_10033.polyMatrixCoeffDef_3 ((GaloisNumberFieldNs121.aux_sym_9275 E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  rw [← Matrix.map_mul, GaloisNumberFieldNs121.aux_eq_lem_13850, alg_hom_lem_139]

theorem le_of_poly_lem_39 (z : Fin k → h.W.M.F) (b : ℕ) (q : Fin k → L[X]) :
    AuxStruct26.Sub.map (aux_sym_7739 fun v => aux_sym_10033.polyMatrixCoeffDef_3 (q v) (2 * b) (2 * b)) (aux_decl_228 h z b) ≤ aux_decl_228 h z b := by
  rw [AuxStruct26.Sub.iff_of_matrix_lem_7, AuxStruct26.Sub.aux_iff_lem_16]
  intro x hx
  rw [AuxStruct26.Sub.iff_of_matrix_lem]
  unfold aux_decl_228 at hx ⊢
  rw [aux_sym_10033.aux_iff_lem_857] at hx ⊢
  intro p
  rw [aux_sym_9294]
  have e : (fun _ : Unit => ∑ p', (aux_sym_7739 fun v => aux_sym_10033.polyMatrixCoeffDef_3 (q v) (2 * b) (2 * b)) p p' • x p') =
      ∑ p', (aux_sym_7739 fun v => aux_sym_10033.polyMatrixCoeffDef_3 (q v) (2 * b) (2 * b)) p p' • (fun _ : Unit => x p') := by
    funext u; simp [Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun p' _ => ?_
  by_cases hp : p.1 = p'.1 ∧ (p'.2 : ℕ) ≤ p.2
  · refine Submodule.smul_mem _ _ ?_
    have hle : (z p'.1).step ((b : ℝ) - (p'.2 : ℝ)) ≤ (z p.1).step ((b : ℝ) - (p.2 : ℝ)) := by
      rw [hp.1]
      apply (z p'.1).anti
      have : ((p'.2 : ℕ) : ℝ) ≤ (p.2 : ℕ) := by exact_mod_cast hp.2
      linarith
    exact AuxStruct26.Sub.aux_iff_lem_16.mp hle (hx p')
  · have h0 : (aux_sym_7739 fun v => aux_sym_10033.polyMatrixCoeffDef_3 (q v) (2 * b) (2 * b)) p p' = 0 := by
      simp only [aux_sym_7739, Matrix.of_apply, aux_sym_10033.polyMatrixCoeffDef_3]
      split_ifs with h1
      · rw [coeff_mul_X_pow', if_neg fun hle => hp ⟨h1, hle⟩]
      · rfl
    rw [h0, zero_smul]; exact Submodule.zero_mem _

def aux_decl_23 (k b : ℕ) : Fin k × Fin (2 * b) ≃ Fin (aux_sym_8738 k b) :=
  finProdFinEquiv.trans (finCongr (by unfold aux_sym_8738; ring))

theorem matrix_lem_4 (E : h.AuxNs4061 k) (b : ℕ) :
    ∃ D : Matrix (Fin k × Fin (2 * b)) (Fin k × Fin (2 * b)) L,
      (∀ z : Fin k → h.W.M.F, AuxStruct26.Sub.map D (aux_decl_228 h z b) ≤ aux_decl_228 h z b) ∧
      (toF (aux_decl_11 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) L) * D * (toF (aux_decl_19 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (aux_sym_8738 k b)) L) = 1 := by
  choose R hR using fun v => poly_eq_of_coeff_lem_5 ((GaloisNumberFieldNs121.aux_sym_9275 E b v).map (algebraMap (𝓞 L) L))
    (by rw [Polynomial.coeff_map]; exact NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (GaloisNumberFieldNs121.coeff_ne_zero_lem_6 E b v))
    (2 * b)
  refine ⟨aux_sym_7739 fun v => aux_sym_10033.polyMatrixCoeffDef_3 (R v) (2 * b) (2 * b), fun z => le_of_poly_lem_39 z b R, ?_⟩
  have h1 : (toF (aux_decl_19 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (aux_sym_8738 k b)) L) *
      ((toF (aux_decl_11 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) L) *
        aux_sym_7739 fun v => aux_sym_10033.polyMatrixCoeffDef_3 (R v) (2 * b) (2 * b)) = 1 := by
    rw [← Matrix.mul_assoc, matrix_alg_hom_lem_2, aux_sym_7797]
    simp only [hR]
    exact aux_lem_2259
  exact (Matrix.mul_eq_one_comm_of_equiv (aux_decl_23 k b)).mp h1

theorem alg_hom_eq_of_matrix_det_lem (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg : g.det = 1) :
    (g.map (algebraMap (𝓞 L) L))⁻¹ = g⁻¹.map (algebraMap (𝓞 L) L) := by
  have h1 : (g.map (algebraMap (𝓞 L) L)).det = 1 := by
    have := RingHom.map_det (algebraMap (𝓞 L) L) g
    rw [hg, map_one] at this
    exact this.symm
  rw [Matrix.inv_def, Matrix.inv_def, h1, hg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

theorem matrix_eq_lem_109 (E : h.AuxNs4061 k) (b : ℕ) (x : Fin (aux_sym_8738 k b) → h.W.M.W) (p : Fin k × Fin (2 * b))
    (hp : (p.2 : ℕ) < aux_sym_8738 k b) :
    aux_sym_47 _ (toF (aux_decl_19 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (aux_sym_8738 k b)) L) x p = aux_sym_47 _ (aux_sym_10033.matrixDef_277 (E.g p.1)⁻¹ (aux_sym_8738 k b)) x ⟨p.2, hp⟩ := by
  rw [aux_sym_9294, aux_sym_9294]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [E.cast p.1, alg_hom_eq_of_matrix_det_lem _ (E.one p.1), ← aux_sym_10033.AuxNs1672.eq_of_matrix_ring_hom_lem_38]
  rfl

end MeasureGaloisNs71

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)
variable {k : ℕ}

theorem number_field_le_lem_9 (E : h.AuxNs4061 k) (b : ℕ) (p : Fin k × Fin (2 * b)) (j : Fin (aux_sym_8738 k b)) :
    NumberField.house ((aux_decl_19 E b p j : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ aux_sym_8738 k b := by
  simpa using MeasureGaloisNs71.number_field_alg_hom_le_lem_4 E b p j

theorem number_field_le_lem_5 (E : h.AuxNs4061 k) (b : ℕ) (r : Fin (aux_sym_8738 k b)) (p : Fin k × Fin (2 * b)) :
    NumberField.house ((aux_decl_11 E b r p : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ aux_sym_8738 k b := by
  simpa using MeasureGaloisNs71.number_field_alg_hom_le_lem E b r p

theorem matrix_injective_lem_11 (E : h.AuxNs4061 k) (b : ℕ) : Function.Injective (toF (aux_decl_19 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (aux_sym_8738 k b)) L).mulVec := by
  obtain ⟨D, -, h_step_2221⟩ := MeasureGaloisNs71.matrix_lem_4 E b
  intro x y hxy
  have := congrArg (fun w => Matrix.mulVec ((toF (aux_decl_11 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) L) * D) w) hxy
  simpa [Matrix.mulVec_mulVec, h_step_2221] using this

theorem aux_eq_lem_3552 (E : h.AuxNs4061 k) (z : Fin k → h.W.M.F) (b : ℕ) :
    aux_sym_9676 h E z b = AuxStruct26.Sub.map (toF (aux_decl_11 E b)) (aux_decl_228 h z b) := by
  obtain ⟨D, hD, h_step_2221⟩ := MeasureGaloisNs71.matrix_lem_4 E b
  apply le_antisymm
  · calc aux_sym_9676 h E z b = AuxStruct26.Sub.map ((toF (aux_decl_11 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) L) * D * (toF (aux_decl_19 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (aux_sym_8738 k b)) L)) (aux_sym_9676 h E z b) := by
          rw [h_step_2221, AuxStruct26.Sub.aux_lem_78]
      _ = AuxStruct26.Sub.map (toF (aux_decl_11 E b)) (AuxStruct26.Sub.map D (AuxStruct26.Sub.map (toF (aux_decl_19 E b)) (aux_sym_9676 h E z b))) := by
          simp only [AuxStruct26.Sub.aux_eq_lem_195, Matrix.mul_assoc]
      _ ≤ AuxStruct26.Sub.map (toF (aux_decl_11 E b)) (AuxStruct26.Sub.map D (aux_decl_228 h z b)) :=
          AuxStruct26.Sub.aux_lem_91 _ (AuxStruct26.Sub.aux_lem_91 _ (AuxStruct26.Sub.iff_of_matrix_lem_7.mpr le_rfl))
      _ ≤ AuxStruct26.Sub.map (toF (aux_decl_11 E b)) (aux_decl_228 h z b) := AuxStruct26.Sub.aux_lem_91 _ (hD z)
  · rw [AuxStruct26.Sub.iff_of_matrix_lem_7]
    unfold aux_sym_9676
    rw [AuxStruct26.Sub.aux_eq_lem_255, ← AuxStruct26.Sub.iff_of_matrix_lem_7, MeasureGaloisNs71.matrix_alg_hom_lem_2]
    exact MeasureGaloisNs71.le_of_poly_lem_39 z b _

theorem i_inf_eq_lem_21 (E : h.AuxNs4061 k) (z : Fin k → h.W.M.F) (b : ℕ) (hz : ∀ v, aux_sym_10033.AuxNs2652 (z v) b) :
    aux_sym_9676 h E z b = ⨅ v, auxDef_3260 E z v b (aux_sym_8738 k b) := by
  have hnd : ∀ v, auxDef_3260 E z v b (aux_sym_8738 k b) = AuxStruct26.Sub.aux_sym_254 (aux_sym_10033.matrixDef_277 (E.g v)⁻¹ (aux_sym_8738 k b))
      (aux_sym_10033.aux_sym_3244 fun i : Fin (aux_sym_8738 k b) => (z v).step ((b : ℝ) - (i : ℝ))) := by
    intro v
    unfold auxDef_3260
    rw [aux_sym_10033.AuxNs6545.eq_of_det_lem_6 (E.det v)]
    simp only [Int.cast_natCast]
  have htop : ∀ v (i : Fin (aux_sym_8738 k b)), 2 * b ≤ (i : ℕ) → (z v).step ((b : ℝ) - (i : ℝ)) = ⊤ := by
    intro v i hi
    apply top_unique
    rw [← (hz v).2.1]
    apply (z v).anti
    have : ((2 * b : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hi
    push_cast at this
    linarith
  apply le_antisymm
  · refine le_iInf fun v => ?_
    rw [hnd v, AuxStruct26.Sub.aux_iff_lem_16]
    intro x hx
    unfold aux_sym_9676 aux_decl_228 at hx
    rw [AuxStruct26.Sub.iff_of_matrix_lem, aux_sym_10033.aux_iff_lem_857] at hx ⊢
    intro i
    by_cases hi : (i : ℕ) < 2 * b
    · have := hx (v, ⟨i, hi⟩)
      rw [MeasureGaloisNs71.matrix_eq_lem_109 E b x (v, ⟨i, hi⟩) i.2] at this
      simpa using this
    · rw [htop v i (by omega), AuxStruct26.Sub.aux_eq_lem_252]
      exact Submodule.mem_top
  · rw [AuxStruct26.Sub.aux_iff_lem_16]
    intro x hx
    have aux_sym_6589 : ∀ v, x ∈ (auxDef_3260 E z v b (aux_sym_8738 k b)).1 := fun v => AuxStruct26.Sub.aux_iff_lem_16.mp (iInf_le _ v) hx
    unfold aux_sym_9676 aux_decl_228
    rw [AuxStruct26.Sub.iff_of_matrix_lem, aux_sym_10033.aux_iff_lem_857]
    intro p
    have hp : (p.2 : ℕ) < aux_sym_8738 k b := by
      have := p.2.2; have := p.1.2; unfold aux_sym_8738; nlinarith
    have h3 := aux_sym_6589 p.1
    rw [hnd, AuxStruct26.Sub.iff_of_matrix_lem, aux_sym_10033.aux_iff_lem_857] at h3
    have h4 := h3 ⟨p.2, hp⟩
    rw [MeasureGaloisNs71.matrix_eq_lem_109 E b x p hp]
    simpa using h4

end aux_sym_10207.AuxNs214.aux_sym_7961
