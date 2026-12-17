import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq5
import Proofs.IntermediateField.IntermediateFieldTraceRingHomMem
import Proofs.IntermediateField.IntermediateFieldIff
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs9

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone

open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938

namespace AuxNs2176

section
variable {K Ω : Type} [Field K] [Field Ω]

theorem aux_lem_319 {O : ValuationSubring Ω} {x : Ω} (hx : x ≠ 0) (h1 : x ∈ O) (h2 : x⁻¹ ∈ O) :
    O.valuation x = 1 := by
  have a := (O.valuation_le_one_iff x).2 h1
  have b := (O.valuation_le_one_iff _).2 h2
  refine le_antisymm a ?_
  calc (1 : O.ValueGroup) = O.valuation (x * x⁻¹) := by rw [mul_inv_cancel₀ hx, map_one]
    _ = O.valuation x * O.valuation x⁻¹ := map_mul _ _ _
    _ ≤ O.valuation x * 1 := mul_le_mul_right b _
    _ = O.valuation x := mul_one _

theorem aux_ne_zero_lem_905 {O : ValuationSubring Ω} {x : Ω} (h : O.valuation x = 1) :
    x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  refine ⟨?_, (O.valuation_le_one_iff x).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
  · rintro rfl
    simp at h
  · rw [map_inv₀, h, inv_one]

theorem sum_eq_lem_15 [CharZero Ω] {ι : Type} (s : Finset ι) (D : ι → Derivation ℚ Ω Ω) (x : Ω) :
    (∑ k ∈ s, D k) x = ∑ k ∈ s, D k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Derivation.add_apply, ih]

theorem aux_sym_2687 (O : ValuationSubring Ω) (f : K →+* Ω) {w : Ω} (hw : O.valuation w = 1)
    (P : Polynomial K) {M : O.ValueGroup} (hM : ∀ i, O.valuation (f (P.coeff i)) ≤ M) :
    O.valuation (P.eval₂ f w) ≤ M := by
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow, hw, one_pow, mul_one]
  exact hM i

theorem aux_sym_3780 [CharZero Ω] (O : ValuationSubring Ω) (f : K →+* Ω) {w : Ω}
    (hw : O.valuation w = 1)
    (D : Derivation ℚ Ω Ω) {c : Ω} (hc : O.valuation c ≤ 1) (hD : D w = c * w)
    (P : Polynomial K) {M : O.ValueGroup} (hM : ∀ i, O.valuation (f (P.coeff i)) ≤ M)
    (hM' : ∀ i, O.valuation (D (f (P.coeff i))) ≤ M) :
    O.valuation (D (P.eval₂ f w)) ≤ M := by
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, hD]
  refine Valuation.map_add_le _ ?_ ?_
  · have hi : O.valuation (i : Ω) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O i)
    have h1 : O.valuation (i • w ^ (i - 1) • (c * w)) ≤ 1 := by
      rw [nsmul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul, map_pow, hw, one_pow, one_mul,
        mul_one]
      exact mul_le_one' hi hc
    rw [smul_eq_mul, map_mul]
    calc _ ≤ O.valuation (f (P.coeff i)) * 1 := mul_le_mul_right h1 _
      _ ≤ M := by rw [mul_one]; exact hM i
  · rw [smul_eq_mul, map_mul, map_pow, hw, one_pow, one_mul]
    exact hM' i

theorem aux_lem_114 {O : ValuationSubring Ω} {z : Ω} (hz : z ≠ 0) {A B : O.ValueGroup}
    (h : O.valuation z * A ≤ O.valuation z * B) : A ≤ B := by
  have aux_sym_6589 : O.valuation z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
  have := mul_le_mul_right h (O.valuation z)⁻¹
  rwa [inv_mul_cancel_left₀ aux_sym_6589, inv_mul_cancel_left₀ aux_sym_6589] at this

theorem eq_of_derivation_lem_49 [CharZero Ω] (D : Derivation ℚ Ω Ω) {y z : Ω} (hz : z ≠ 0) :
    z * D (y / z) = D y - y / z * D z := by
  obtain ⟨q, rfl⟩ : ∃ q, y = q * z := ⟨y / z, by rw [div_mul_cancel₀ _ hz]⟩
  rw [mul_div_assoc, div_self hz, mul_one, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem aux_le_lem_3150 [CharZero Ω] (O : ValuationSubring Ω) (D : Derivation ℚ Ω Ω) {y z : Ω} (hz : z ≠ 0)
    (hy : O.valuation (D y) ≤ O.valuation y) (hz' : O.valuation (D z) ≤ O.valuation z) :
    O.valuation (D (y / z)) ≤ O.valuation (y / z) := by
  have h_step_18130 : O.valuation y = O.valuation (y / z) * O.valuation z := by
    rw [← map_mul, div_mul_cancel₀ _ hz]
  refine aux_lem_114 hz ?_
  rw [← map_mul, eq_of_derivation_lem_49 D hz, mul_comm (O.valuation z), ← h_step_18130]
  refine Valuation.map_sub_le _ hy ?_
  rw [map_mul, h_step_18130]
  exact mul_le_mul_right hz' _

theorem le_of_derivation_lem_10 [CharZero Ω] (O : ValuationSubring Ω) (D : Derivation ℚ Ω Ω) {y z : Ω}
    (hz : z ≠ 0)
    (h_step_27208 : O.valuation z = 1) (hyz : O.valuation (y / z) ≤ 1)
    (hy : O.valuation (D y) ≤ 1) (hz' : O.valuation (D z) ≤ 1) :
    O.valuation (D (y / z)) ≤ 1 := by
  have : O.valuation (z * D (y / z)) ≤ 1 := by
    rw [eq_of_derivation_lem_49 D hz]
    refine Valuation.map_sub_le _ hy ?_
    rw [map_mul]
    exact mul_le_one' hyz hz'
  rwa [map_mul, h_step_27208, one_mul] at this

theorem poly_eval_eq_of_ring_hom_lem (f : K →+* Ω) (w : Ω) {ξ : Ω}
    (h : ξ ∈ Subfield.closure (insert w (Set.range f))) :
    ∃ P Q : Polynomial K, ξ = P.eval₂ f w / Q.eval₂ f w := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 h
  have hle : Subring.closure (insert w (Set.range f)) ≤ (Polynomial.eval₂RingHom f w).range := by
    rw [Subring.closure_le]
    rintro x (rfl | ⟨c, rfl⟩)
    · exact ⟨Polynomial.X, by simp⟩
    · exact ⟨Polynomial.C c, by simp⟩
  obtain ⟨P, rfl⟩ := hle hy
  obtain ⟨Q, rfl⟩ := hle hz
  exact ⟨P, Q, rfl⟩

theorem aux_le_lem_104 (O : ValuationSubring Ω) {m : ℕ} (M : Matrix (Fin m) (Fin m) Ω)
    (h : ∀ i j, O.valuation (M i j) ≤ 1) : O.valuation M.det ≤ 1 := by
  rw [O.valuation_le_one_iff]
  let M' : Matrix (Fin m) (Fin m) O := fun i j => ⟨M i j, (O.valuation_le_one_iff _).1 (h i j)⟩
  have hM : M = O.subtype.mapMatrix M' := by ext i j; rfl
  rw [hM, ← RingHom.map_det]
  exact (M'.det).2

theorem aux_sym_1586 [CharZero Ω] (O : ValuationSubring Ω) (f : K →+* Ω) {w : Ω}
    (hw : O.valuation w = 1)
    (hg : ∀ (P : Polynomial K) i, O.valuation (f (P.coeff i)) ≤ O.valuation (P.eval₂ f w))
    (D : Derivation ℚ Ω Ω) {c : Ω} (hc : O.valuation c ≤ 1) (hD : D w = c * w)
    (hf : ∀ y, O.valuation (D (f y)) ≤ O.valuation (f y))
    {ξ : Ω} (hξ : ξ ∈ Subfield.closure (insert w (Set.range f))) :
    O.valuation (D ξ / ξ) ≤ 1 := by
  obtain ⟨P, Q, rfl⟩ := poly_eval_eq_of_ring_hom_lem f w hξ
  have aux_sym_8159 : ∀ P : Polynomial K, O.valuation (D (P.eval₂ f w)) ≤ O.valuation (P.eval₂ f w) :=
    fun P => aux_sym_3780 O f hw D hc hD P (hg P) fun i => (hf _).trans (hg P i)
  by_cases hQ : Q.eval₂ f w = 0
  · simp [hQ]
  have := aux_le_lem_3150 O D hQ (aux_sym_8159 P) (aux_sym_8159 Q)
  set ξ := P.eval₂ f w / Q.eval₂ f w
  rw [map_div₀]
  by_cases h0 : O.valuation ξ = 0
  · rw [h0, div_zero]
    exact zero_le
  · calc O.valuation (D ξ) / O.valuation ξ ≤ O.valuation ξ / O.valuation ξ := by
          simp only [div_eq_mul_inv]
          exact mul_le_mul_left this _
      _ = 1 := div_self h0

theorem aux_le_lem_5583 [CharZero Ω] (O : ValuationSubring Ω) (f : K →+* Ω) {w : Ω}
    (hw : O.valuation w = 1)
    (hg : ∀ (P : Polynomial K) i, O.valuation (f (P.coeff i)) ≤ O.valuation (P.eval₂ f w))
    (D : Derivation ℚ Ω Ω) {c : Ω} (hc : O.valuation c ≤ 1) (hD : D w = c * w)
    (hf : ∀ y, O.valuation (f y) ≤ 1 → O.valuation (D (f y)) ≤ 1)
    {ξ : Ω} (hξ : ξ ∈ Subfield.closure (insert w (Set.range f))) (h1 : O.valuation ξ = 1) :
    O.valuation (D ξ / ξ) ≤ 1 := by
  obtain ⟨P, Q, rfl⟩ := poly_eval_eq_of_ring_hom_lem f w hξ
  have hQ : Q.eval₂ f w ≠ 0 := by
    intro h
    rw [h, div_zero, map_zero] at h1
    exact zero_ne_one h1
  have h_step_17208 : Q ≠ 0 := by
    rintro rfl
    exact hQ (Polynomial.eval₂_zero _ _)
  obtain ⟨k, hk, hmax⟩ := Q.support.exists_max_image (fun i => O.valuation (f (Q.coeff i)))
    (Polynomial.nonempty_support_iff.2 h_step_17208)
  have hd : Q.coeff k ≠ 0 := Polynomial.mem_support_iff.1 hk
  have hfd : f (Q.coeff k) ≠ 0 := (map_ne_zero f).2 hd
  have h_step_35170 : O.valuation (f (Q.coeff k)) ≠ 0 := (Valuation.ne_zero_iff _).2 hfd
  have aux_sym_398 : ∀ S : Polynomial K, (Polynomial.C (Q.coeff k)⁻¹ * S).eval₂ f w =
      (f (Q.coeff k))⁻¹ * S.eval₂ f w := by
    intro S
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, map_inv₀]
  have h_step_26704 : P.eval₂ f w / Q.eval₂ f w = (Polynomial.C (Q.coeff k)⁻¹ * P).eval₂ f w /
      (Polynomial.C (Q.coeff k)⁻¹ * Q).eval₂ f w := by
    rw [aux_sym_398, aux_sym_398, mul_div_mul_left _ _ (inv_ne_zero hfd)]
  rw [h_step_26704] at h1 ⊢
  have aux_sym_9943 : ∀ i, O.valuation (f ((Polynomial.C (Q.coeff k)⁻¹ * Q).coeff i)) ≤ 1 := by
    intro i
    rw [Polynomial.coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hi : i ∈ Q.support
    · calc _ ≤ (O.valuation (f (Q.coeff k)))⁻¹ * O.valuation (f (Q.coeff k)) :=
            mul_le_mul_right (hmax i hi) _
        _ = 1 := inv_mul_cancel₀ h_step_35170
    · rw [Polynomial.notMem_support_iff.1 hi, map_zero, map_zero, mul_zero]
      exact zero_le
  have h_step_8187 : O.valuation ((Polynomial.C (Q.coeff k)⁻¹ * Q).eval₂ f w) = 1 := by
    refine le_antisymm (aux_sym_2687 O f hw _ aux_sym_9943) ?_
    have := hg (Polynomial.C (Q.coeff k)⁻¹ * Q) k
    rwa [Polynomial.coeff_C_mul, inv_mul_cancel₀ hd, map_one, map_one] at this
  have h_step_33389 : (Polynomial.C (Q.coeff k)⁻¹ * Q).eval₂ f w ≠ 0 := by
    intro h
    rw [h, map_zero] at h_step_8187
    exact zero_ne_one h_step_8187
  have hP1 : O.valuation ((Polynomial.C (Q.coeff k)⁻¹ * P).eval₂ f w) = 1 := by
    rw [← div_mul_cancel₀ ((Polynomial.C (Q.coeff k)⁻¹ * P).eval₂ f w) h_step_33389, map_mul, h1, h_step_8187,
      one_mul]
  have hPc : ∀ i, O.valuation (f ((Polynomial.C (Q.coeff k)⁻¹ * P).coeff i)) ≤ 1 :=
    fun i => hP1 ▸ hg _ i
  have h_step_42762 := aux_sym_3780 O f hw D hc hD _ hPc fun i => hf _ (hPc i)
  have h_step_36950 := aux_sym_3780 O f hw D hc hD _ aux_sym_9943 fun i => hf _ (aux_sym_9943 i)
  rw [map_div₀, h1, div_one]
  exact le_of_derivation_lem_10 O D h_step_33389 h_step_8187 h1.le h_step_42762 h_step_36950

end

section
variable {n : ℕ} {X Y : aux_sym_6047 n} (ι : Y.K →+* X.K) (R : AuxNs465 X) (a : X.K)

abbrev aux_sym_240 : Y.K →+* R.Ω := (algebraMap X.K R.Ω).comp ι

def aux_decl_489 (k : Fin n) : R.Ω := algebraMap X.K R.Ω (X.D k a / a)

def aux_sym_288 (c : Matrix (Fin n) (Fin n) Y.K) : Fin (n + 1) → Derivation ℚ R.Ω R.Ω :=
  Fin.cons (α := fun _ => Derivation ℚ R.Ω R.Ω) (R.D 0) fun j =>
    ∑ k, aux_sym_240 ι R (c j k) • (R.D k.succ - aux_decl_489 R a k • R.D 0)

def change (c : Matrix (Fin n) (Fin n) Y.K) : Matrix (Fin (n + 1)) (Fin (n + 1)) R.Ω :=
  Matrix.of (Fin.cons (α := fun _ => Fin (n + 1) → R.Ω) (Fin.cons (α := fun _ => R.Ω) 1 0)
    fun j => Fin.cons (α := fun _ => R.Ω) (-∑ k, aux_sym_240 ι R (c j k) * aux_decl_489 R a k)
      fun k => aux_sym_240 ι R (c j k))

theorem sum_eq_of_matrix_lem_5 (c : Matrix (Fin n) (Fin n) Y.K) (j : Fin n) (x : R.Ω) :
    aux_sym_288 ι R a c j.succ x = ∑ k, aux_sym_240 ι R (c j k) * (R.D k.succ x - aux_decl_489 R a k * R.D 0 x) := by
  simp only [aux_sym_288, Fin.cons_succ, sum_eq_lem_15, Derivation.smul_apply, Derivation.sub_apply,
    smul_eq_mul]

theorem det_eq_of_matrix_lem_26 (c : Matrix (Fin n) (Fin n) Y.K) : (change ι R a c).det = aux_sym_240 ι R c.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, RingHom.map_det]
  simp [change, Matrix.submatrix, RingHom.mapMatrix_apply, Matrix.map]

theorem matrix_lem_127 (c : Matrix (Fin n) (Fin n) Y.K) (ξ : Fin (n + 1) → R.Ω) :
    (Matrix.of fun i l => aux_sym_288 ι R a c i (ξ l) / ξ l) =
      change ι R a c * Matrix.of fun i l => R.D i (ξ l) / ξ l := by
  ext i l
  induction i using Fin.cases with
  | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, change, aux_sym_288]
  | succ j =>
    rw [Matrix.of_apply, sum_eq_of_matrix_lem_5, Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [change, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero]
    rw [Finset.sum_div, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

theorem det_eq_of_matrix_lem_12 (c : Matrix (Fin n) (Fin n) Y.K) (ξ : Fin (n + 1) → R.Ω) :
    auxDef_13294 (aux_sym_288 ι R a c) ξ = aux_sym_240 ι R c.det * auxDef_13294 R.D ξ := by
  unfold auxDef_13294
  rw [matrix_lem_127, Matrix.det_mul, det_eq_of_matrix_lem_26]

theorem aux_decl_412 (F : Derivation ℚ Y.K Y.K) (y : Y.K) : F y = ∑ k, Y.D.repr F k * Y.D k y := by
  conv_lhs => rw [← Y.D.sum_repr F]
  rw [sum_eq_lem_15]
  simp [Derivation.smul_apply]

def aux_decl_325 (E : Fin n → Derivation ℚ Y.K Y.K) : Matrix (Fin n) (Fin n) Y.K :=
  Matrix.of fun j k => Y.D.repr (E j) k

theorem det_eq_of_derivation_lem_4 (E : Fin n → Derivation ℚ Y.K Y.K) (v : Fin n → Y.K) :
    auxDef_13294 E v = (aux_decl_325 E).det * auxDef_13294 Y.D v := by
  unfold auxDef_13294
  rw [← Matrix.det_mul]
  congr 1
  ext j i
  simp [Matrix.mul_apply, aux_decl_325, aux_decl_412 (E j), Finset.sum_div, mul_div_assoc]

end

end AuxNs2176

theorem AuxNs2176 : auxDef_9602 := by
  intro hML aux_sym_9408 n X Y ι R a O hτ ha hG aux_sym_2075
  have hD : ∀ k y, ι (Y.D k y) = X.D k (ι y) := ((hML n X).1 Y ι hτ).1
  obtain ⟨hw1, h_step_38659⟩ := hG
  have aux_sym_3533 : ∀ (P : Polynomial Y.K) i, O.valuation (AuxNs2176.aux_sym_240 ι R (P.coeff i)) ≤
      O.valuation (P.eval₂ (AuxNs2176.aux_sym_240 ι R) (R.u * algebraMap X.K R.Ω a)) := by
    intro P i
    have := h_step_38659 (P.map ι) i
    rwa [Polynomial.coeff_map, Polynomial.aeval_def, Polynomial.eval₂_map] at this
  have e0 : ∀ x : X.K, R.D 0 (algebraMap X.K R.Ω x) = 0 := R.euler.2
  have e1 : ∀ (k : Fin n) (x : X.K),
      R.D k.succ (algebraMap X.K R.Ω x) = algebraMap X.K R.Ω (X.D k x) :=
    fun k => (R.extend k).2
  have hw0 : R.D 0 (R.u * algebraMap X.K R.Ω a) = 1 * (R.u * algebraMap X.K R.Ω a) := by
    rw [Derivation.leibniz, e0, R.euler.1, smul_eq_mul, smul_eq_mul]
    ring
  have hws : ∀ (c : Matrix (Fin n) (Fin n) Y.K) (j : Fin n),
      AuxNs2176.aux_sym_288 ι R a c j.succ (R.u * algebraMap X.K R.Ω a) =
        0 * (R.u * algebraMap X.K R.Ω a) := by
    intro c j
    rw [AuxNs2176.sum_eq_of_matrix_lem_5, zero_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : AuxNs2176.aux_decl_489 R a k * algebraMap X.K R.Ω a =
        algebraMap X.K R.Ω (X.D k a) := by
      rw [AuxNs2176.aux_decl_489, ← map_mul, div_mul_cancel₀ _ ha]
    rw [Derivation.leibniz, Derivation.leibniz, e0, e1, (R.extend k).1, R.euler.1, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    linear_combination (-(AuxNs2176.aux_sym_240 ι R (c j k) * R.u)) * hk
  have aux_sym_706 : ∀ y, R.D 0 (AuxNs2176.aux_sym_240 ι R y) = 0 := fun y => e0 (ι y)
  have aux_sym_6822 : ∀ (c : Matrix (Fin n) (Fin n) Y.K) (j : Fin n) (y : Y.K),
      AuxNs2176.aux_sym_288 ι R a c j.succ (AuxNs2176.aux_sym_240 ι R y) =
        AuxNs2176.aux_sym_240 ι R (∑ k, c j k * Y.D k y) := by
    intro c j y
    rw [AuxNs2176.sum_eq_of_matrix_lem_5, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [aux_sym_706, mul_zero, sub_zero, map_mul]
    simp only [AuxNs2176.aux_sym_240, RingHom.comp_apply, e1, hD]
  obtain ⟨⟨E, u, h_step_50981, hE⟩, ⟨E', u', h_step_28441, hu', h_step_42058⟩⟩ := aux_sym_9408 n Y _ aux_sym_2075
  have h_step_7328 : ∀ (F : Fin n → Derivation ℚ Y.K Y.K) (j : Fin n) (y : Y.K),
      ∑ k, AuxNs2176.aux_decl_325 F j k * Y.D k y = F j y := by
    intro F j y
    rw [AuxNs2176.aux_decl_412 (F j) y]
    rfl
  have key : ∀ (c : Matrix (Fin n) (Fin n) Y.K) (v : Fin n → Y.K) (ξ : Fin (n + 1) → R.Ω),
      c.det * auxDef_13294 Y.D v = 1 →
      (∀ i l, O.valuation (AuxNs2176.aux_sym_288 ι R a c i (ξ l) / ξ l) ≤ 1) →
      O.valuation (auxDef_13294 R.D ξ) ≤
        O.valuation (algebraMap X.K R.Ω (ι (auxDef_13294 Y.D v))) := by
    intro c v ξ hc h_step_1308
    have h1 := AuxNs2176.det_eq_of_matrix_lem_12 ι R a c ξ
    have h2 : auxDef_13294 R.D ξ = AuxNs2176.aux_sym_240 ι R (auxDef_13294 Y.D v) *
        auxDef_13294 (AuxNs2176.aux_sym_288 ι R a c) ξ := by
      rw [h1, ← mul_assoc, ← map_mul, mul_comm (auxDef_13294 Y.D v), hc, map_one, one_mul]
    have h3 : O.valuation (auxDef_13294 (AuxNs2176.aux_sym_288 ι R a c) ξ) ≤ 1 := by
      unfold auxDef_13294
      exact AuxNs2176.aux_le_lem_104 O _ fun i l => h_step_1308 i l
    rw [h2, map_mul]
    calc _ ≤ O.valuation (AuxNs2176.aux_sym_240 ι R (auxDef_13294 Y.D v)) * 1 :=
          mul_le_mul_right h3 _
      _ = _ := mul_one _
  refine ⟨u, u', fun i => ?_, fun ξ hξ => ⟨?_, fun h1 => ?_⟩⟩
  · obtain ⟨h0, hm, hinv⟩ := AuxNs2176.aux_ne_zero_lem_905 (hu' i)
    refine AuxNs2176.aux_lem_319 ((map_ne_zero (AuxNs2176.aux_sym_240 ι R)).2 h0)
      (ValuationSubring.mem_comap.1 hm) ?_
    have := ValuationSubring.mem_comap.1 hinv
    rwa [map_inv₀] at this
  · refine key (AuxNs2176.aux_decl_325 E) u ξ ?_ fun i l => ?_
    · rw [← AuxNs2176.det_eq_of_derivation_lem_4, h_step_50981]
    induction i using Fin.cases with
    | zero =>
      refine AuxNs2176.aux_sym_1586 O _ hw1 aux_sym_3533 (R.D 0) (c := 1) (by simp) hw0 (fun y => ?_)
        (hξ l)
      rw [aux_sym_706, map_zero]
      exact zero_le
    | succ j =>
      refine AuxNs2176.aux_sym_1586 O _ hw1 aux_sym_3533 _ (c := 0) (by simp) (hws _ j) (fun y => ?_)
        (hξ l)
      rw [aux_sym_6822, h_step_7328]
      by_cases hy : y = 0
      · simp [hy]
      have h := (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (hE j y))
      rw [map_div₀, map_div₀] at h
      have aux_sym_6589 : O.valuation (AuxNs2176.aux_sym_240 ι R y) ≠ 0 :=
        (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hy)
      calc _ = O.valuation (AuxNs2176.aux_sym_240 ι R (E j y)) /
              O.valuation (AuxNs2176.aux_sym_240 ι R y) * O.valuation (AuxNs2176.aux_sym_240 ι R y) :=
            (div_mul_cancel₀ _ aux_sym_6589).symm
        _ ≤ 1 * O.valuation (AuxNs2176.aux_sym_240 ι R y) := mul_le_mul_left h _
        _ = _ := one_mul _
  · refine key (AuxNs2176.aux_decl_325 E') u' ξ ?_ fun i l => ?_
    · rw [← AuxNs2176.det_eq_of_derivation_lem_4, h_step_28441]
    induction i using Fin.cases with
    | zero =>
      refine AuxNs2176.aux_le_lem_5583 O _ hw1 aux_sym_3533 (R.D 0) (c := 1) (by simp) hw0
        (fun y _ => ?_) (hξ l) (h1 l)
      rw [aux_sym_706, map_zero]
      exact zero_le
    | succ j =>
      refine AuxNs2176.aux_le_lem_5583 O _ hw1 aux_sym_3533 _ (c := 0) (by simp) (hws _ j)
        (fun y hy => ?_) (hξ l) (h1 l)
      rw [aux_sym_6822, h_step_7328]
      have hm : y ∈ O.comap (AuxNs2176.aux_sym_240 ι R) :=
        ValuationSubring.mem_comap.2 ((O.valuation_le_one_iff _).1 hy)
      exact (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (h_step_42058 j y hm))

end aux_sym_5167.aux_sym_7962.Cone
