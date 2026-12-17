import Proofs.Matrix.MatrixDetSubmodule42
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixDetSubmoduleLe14
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.R
open Matrix Complex aux_sym_6671.L
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9036 aux_sym_1179 toR aux_sym_345 matrixDef_73 aux_sym_2941 aux_sym_2528 aux_lem_18853 aux_lem_15994)
open aux_sym_9078.AuxNs6879 (aux_sym_267)
open W (aux_sym_1830 AuxNs173 aux_sym_4831 aux_sym_1372 aux_sym_816 AuxNs5263 auxDef_194 matrixDef_334)
open aux_sym_10665 (aux_decl_156 aux_sym_6806 aux_sym_364)
open aux_sym_9078.aux_sym_7320.T (aux_eq_lem_13430 aux_eq_lem_446 aux_eq_lem_6066 up)
open aux_sym_10665.P (aux_sym_4150 det_complex_eq_lem_14 aux_sym_92 E aux_decl_406)
open AuxStruct23 (aux_sym_304)
open W (aux_sym_5458)
open aux_sym_6671.aux_sym_10278.T (aux_decl_80)
variable {D : AuxStruct54} {g B : ℕ} {q : ℚ} {l : aux_sym_5046 D.n ℚ} {r : Fin D.n → AuxNs196 g ℚ} {τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g} {x y v : aux_sym_3583 D.n ℝ} {ξ : aux_sym_3583 D.n ℂ}
  {σ : aux_sym_3628 g} {T : ℝ} {B₀ : aux_sym_2504 D.L D.y₀}
section
variable (hB : AuxNs564 D.L D.y₀ D.y₀ B₀)
include hB
end
section
variable (h : aux_sym_8690 D l r τ B q) (hB : AuxNs564 D.L D.y₀ D.y₀ B₀) {𝒥 : aux_sym_3583 D.n ℝ → ℂ} {p b : ℕ}
include h hB
end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
end
theorem aux_lem_22003 (sp : AuxNs2074) (n : ℕ) : aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n) (aux_sym_4729.aux_sym_10314.aux_sym_326 9) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q A : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℤ))
    (P P' : Matrix ι ι ℤ) (T : ℝ), Fintype.card ι ≤ n → 2 ≤ T → P * P' = 1 → Q.PosDef → A ^ 3 = -A → A ∈ Submodule.span ℝ (matrixDef_73 '' U) →
    (∀ u ∈ U, (∀ i j, |((P' * u * P) i j : ℝ)| ≤ T) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧ (matrixDef_73 u)ᵀ * Q = -(Q * matrixDef_73 u)) →
    aux_sym_10453 (T ^ c) P P' (I • aux_sym_267 A) := by
  obtain ⟨c₀, sp⟩ := aux_sym_4729.aux_sym_10314.aux_lem_30446 sp n
  refine ⟨3 * c₀ + 3, fun ι _ _ Q A U P P' T n1 t e hQ hA hs hU => ?_⟩
  obtain ⟨c, c1, sp⟩ := sp _ n1
  let ε := (Fintype.equivFin ι).symm
  have e' : matrixDef_73 P * matrixDef_73 P' = 1 := by rw [← aux_eq_lem_13430, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have k : ∀ u : Matrix ι ι ℤ, matrixDef_73 ((P' * u * P).submatrix ε ε) = (matrixDef_73 P' * matrixDef_73 u * matrixDef_73 P).submatrix ε ε := fun u => by
    rw [← aux_eq_lem_13430, ← aux_eq_lem_13430]; rfl
  have aux_sym_6568 : ∀ {X Y : Matrix ι ι ℝ}, X = -Y → X.submatrix ε ε = -Y.submatrix ε ε := fun h => h ▸ rfl
  have T1 := (Nat.floor_le (zero_le_two.trans t)).trans_eq (pow_one T).symm
  obtain ⟨d, d0, d1, d2⟩ := sp (((matrixDef_73 P)ᴴ * Q * matrixDef_73 P).submatrix ε ε) ((matrixDef_73 P' * A * matrixDef_73 P).submatrix ε ε)
    ((fun u => (P' * u * P).submatrix ε ε) '' U) ⌊T⌋₊ ((hQ.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      (IsUnit.of_mul_eq_one _ e'))).submatrix ε.injective) (by
      rw [pow_three, submatrix_mul_equiv, submatrix_mul_equiv]
      refine aux_sym_6568 ?_
      linear_combination (norm := noncomm_ring) matrixDef_73 P' * (hA + A * e' * A * matrixDef_73 P * matrixDef_73 P' * A + A * A * e' * A) * matrixDef_73 P)
    (Submodule.mem_comap (f := (reindexLinearEquiv ℝ ℝ ε.symm ε.symm).toLinearMap ∘ₗ LinearMap.mulRight ℝ (matrixDef_73 P) ∘ₗ
      LinearMap.mulLeft ℝ (matrixDef_73 P')).1 (Submodule.span_le.2 (by
        rintro _ ⟨u, m, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨u, m, rfl⟩, k u⟩) hs)) (by
      rintro _ ⟨u, m, rfl⟩
      refine ⟨fun i j => ?_, ?_, ?_⟩
      · rw [Int.natCast_floor_eq_floor (zero_le_two.trans t), Int.le_floor, Int.cast_abs]
        exact (hU u m).1 _ _
      · rintro _ ⟨u', m', rfl⟩
        rw [submatrix_mul_equiv, submatrix_mul_equiv]
        congr 1
        linear_combination (norm := noncomm_ring) P' * ((hU u m).2.1 u' m' + u * e * u' - u' * e * u) * P
      · have e2 := congrArg transpose e'
        rw [transpose_mul, transpose_one] at e2
        rw [k, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_eq_transpose_of_trivial, transpose_mul,
          transpose_mul]
        refine aux_sym_6568 ?_
        linear_combination (norm := noncomm_ring) (matrixDef_73 P)ᵀ * ((hU u m).2.2 + (matrixDef_73 u)ᵀ * e2 * Q + Q * e' * matrixDef_73 u) * matrixDef_73 P)
  have aux_sym_5555 : ∀ i j, (aux_sym_10798 P' * I • aux_sym_267 A * aux_sym_10798 P) i j = I * (matrixDef_73 P' * A * matrixDef_73 P).submatrix ε ε (ε.symm i) (ε.symm j) := fun i j => by
    rw [submatrix_apply, ε.apply_symm_apply, ε.apply_symm_apply, mul_smul_comm, smul_mul_assoc, ← aux_sym_9078.AuxNs6879.aux_eq_lem_13068, ← aux_sym_9078.AuxNs6879.aux_eq_lem_13068,
      ← map_mul, ← map_mul]
    rfl
  refine ⟨?_, d, d0, le_trans (by exact_mod_cast d1) ((up t (Nat.cast_nonneg _) T1 c).trans (aux_sym_5684 t (by omega))), fun i j => ?_⟩
  · convert ((of_matrix_subring_lem _ P).mul (show aux_sym_10343 aux_decl_411.toSubring _ from fun i j => (aux_sym_5555 i j).symm ▸ mem_of_ring_hom_complex_lem_9 (d2 _ _).2)).mul (of_matrix_subring_lem _ P') using 1
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (aux_sym_10798 P), ← map_mul, e, map_one, one_mul, mul_one]
  · rw [Matrix.smul_apply, aux_sym_5555, pow_one]
    exact W.aux_sym_3091.mono (d2 _ _).1 ((mul_le_mul_of_nonneg_left ((Real.log_le_self (by positivity)).trans ((pow_one _).ge.trans
      (up t (Nat.cast_nonneg _) T1 1))) c.cast_nonneg).trans ((aux_decl_80 _ _ t).trans (aux_sym_5684 t (by omega))))
theorem aux_lem_11906 (aux_sym_3555 : aux_sym_4729.aux_sym_10314.auxDef_12687) (nu : AuxNs3008) (aux_sym_4711 : AuxNs2779) (aux_sym_7392 : AuxNs600) (sp : AuxNs2074) : detDef_19 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 14)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c q D _ l r τ B => ∃ m V R, aux_sym_9732 l r m V R ∧
    ∀ (Z : ℕ) (T : ℝ), (B + Z + 2) ^ c ≤ T → (2 ≤ T ∧ m ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_5458 D Z y → ∃ P δ, aux_sym_5356 D τ y T P δ ∧
      aux_sym_10453 T P.1 P⁻¹.1 (aux_decl_427 D.L (aux_sym_135 y)) ∧ aux_sym_10453 T δ⁻¹.1 δ.1 (I • aux_sym_267 (aux_sym_822 (τ y))) := fun n g q => by
  obtain ⟨c, aux_sym_3588⟩ := aux_sym_3588 aux_sym_3555 aux_sym_4711 n g q
  obtain ⟨c', tr⟩ := aux_le_lem_2676 nu aux_sym_7392 n
  obtain ⟨c₁, sp⟩ := aux_lem_22003 sp (n + (g + g))
  obtain ⟨_, -, nu⟩ := nu n
  refine ⟨c * ((n + (c' + 1) * n + (c' + 2)) * c₁ + 1), fun D l r τ B n1 s1 aux_sym_5336 h => ?_⟩
  obtain ⟨m, V, R, z, aux_sym_3588⟩ := aux_sym_3588 D l r τ B n1 s1 aux_sym_5336 h
  refine ⟨m, V, R, z, fun Z T' l' => ?_⟩
  obtain ⟨⟨t, t1, t2, aux_sym_9222, aux_sym_8421⟩, aux_sym_3588⟩ := aux_sym_3588 Z
  rw [pow_mul] at l'
  generalize ((B : ℝ) + Z + 2) ^ c = T at *
  have l1 := (le_self_pow₀ (one_le_two.trans t) (Nat.add_one_ne_zero _)).trans l'
  have aux_sym_1247 := (pow_mul _ _ _).ge.trans ((aux_sym_5684 t (Nat.le_succ _)).trans l')
  have t' := t.trans (le_self_pow₀ (one_le_two.trans t) (n := n + (c' + 1) * n + (c' + 2)) (by omega))
  have aux_sym_1403 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P P' : Matrix ι ι ℤ} {H}, aux_sym_10453 ((T ^ (n + (c' + 1) * n + (c' + 2))) ^ c₁) P P' H →
      aux_sym_10453 T' P P' H := fun ⟨a, d, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ => ⟨a, d, aux_sym_8407, aux_sym_6691.trans aux_sym_1247, fun i j => W.aux_sym_3091.mono (aux_sym_5404 i j) (by rwa [pow_one, pow_one])⟩
  refine ⟨⟨t.trans l1, t2.trans l1, aux_sym_8421.trans l1⟩, fun y hy s => ?_⟩
  obtain ⟨P, δ, aux_sym_3588⟩ := aux_sym_3588 y hy s.1
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 aux_sym_9222 aux_sym_3588.hP
  obtain ⟨U', u1, aux_sym_8753⟩ := submodule_le_lem_12 h z hy u t t2 aux_sym_8421
  obtain ⟨aux_sym_7167, -, aux_sym_4350, -⟩ := (aux_lem_18853 g).1 _ (aux_sym_178 h hy)
  have cs := (nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2
  refine ⟨P, δ, aux_sym_3588.mono (by linarith) l1, ?_, aux_sym_1403 (sp _ _ _ U' _ _ _ (by simp) t' (aux_sym_9078.aux_sym_7320.T.aux_lem_84 δ) aux_sym_4350
    (by rw [pow_three, aux_sym_7167, mul_neg_one]) u1 fun A a => ⟨fun i j => ?_, (aux_sym_8753 A a).2.2.2, ?_⟩)⟩
  · rw [aux_decl_427, complex_eq_lem_106]
    refine aux_sym_1403 (sp _ _ _ (ad D.L ℤ '' U) _ _ _ (by simp; omega) t' P.mul_inv (aux_lem_13689 (aux_sym_10142 hy.1)) (aux_sym_10142 hy.1).1
      (Submodule.mem_comap (f := aux_sym_5248 D.L ℝ).1 (Submodule.span_le.2 ?_ u.1)) ?_)
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (aux_eq_lem_3001 a).symm⟩
    rintro _ ⟨a, m, rfl⟩
    obtain ⟨-, a2, a3, aux_sym_6438⟩ := u.2 a m
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · rw [mul_assoc]
      refine (aux_sym_1184 hy.1 (fun v w => (cs v w).2) t t1 (k := c' + 1) (fun i => (aux_sym_3588.hP i).trans (le_self_pow₀ (one_le_two.trans t)
        (by omega))) (w := ad D.L ℤ a *ᵥ P.1ᵀ j) ?_ i).trans (aux_sym_5684 t (by nlinarith))
      rw [aux_eq_lem_7753, show (ad D.L ℤ a).map _ = _ from (aux_eq_lem_3001 a).symm]
      exact (cs _ _).1.trans (aux_le_lem_395 t a3 ((aux_sym_3588.hP j).trans_eq (pow_one T).symm) (aux_le_lem_5219 hy.1 _))
    · rintro _ ⟨a', m', rfl⟩
      exact eq_of_matrix_lem_735 (by rw [aux_eq_lem_13430, aux_eq_lem_13430, ← aux_eq_lem_3001, ← aux_eq_lem_3001, ← sub_eq_zero, ← aux_eq_lem_5927, aux_sym_6438 a' m', aux_eq_zero_lem_1359])
    · have := aux_eq_lem_5927 (L := D.L) y (aux_sym_3459 a)
      rw [a2, aux_eq_zero_lem_1359] at this
      rw [← aux_eq_lem_3001, aux_sym_6671.L.aux_sym_9137, aux_sym_2332]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (aux_sym_9261 D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        aux_eq_lem_351 (L := D.L) (aux_sym_3459 a) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have := aux_sym_3588.hA _ (aux_sym_8753 A a).1 i j
    rw [← aux_eq_lem_13430, ← aux_eq_lem_13430, aux_eq_lem_7106 (aux_sym_178 h hy) (aux_sym_8753 A a).1 (aux_sym_8753 A a).2.1] at this
    exact aux_le_lem_7554 t (this.trans ((mul_le_mul_of_nonneg_left (aux_sym_8753 A a).2.2.1 (by linarith)).trans ((pow_succ' _ _).ge.trans (aux_sym_5684 t (by omega)))))
  · have : _ = _ := (aux_sym_8753 A a).1
    rw [aux_sym_9078.aux_sym_9137]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * aux_sym_822 (τ y) - J (Fin g) ℝ * (aux_sym_8753 A a).2.1
theorem aux_le_lem_6313 (aux_sym_5344 : AuxNs2640) (aux_sym_3546 : AuxNs1788) : detDef_19 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 33)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c _ D _ l _ _ B => ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), ∃ x ∈ aux_sym_4831 D (aux_sym_1372 l), ∃ Z ≤ (B + 2) ^ c, aux_sym_5458 D Z x :=
  fun n g q => by
  obtain ⟨c, aux_sym_5344⟩ := aux_sym_5344 n
  obtain ⟨c', aux_sym_3546⟩ := aux_sym_3546 n
  refine ⟨(2 * c + 3) * c', fun D l r τ B n1 s1 aux_sym_5336 h y hy => ?_⟩
  obtain ⟨y, hy, aux_sym_5944, -⟩ := aux_sym_5344 D B n1 s1 aux_sym_5336 B l y h.inv.1 h.inv.2.2.1 hy
  obtain ⟨x, s, -, f⟩ := aux_sym_3546 D B n1 s1 aux_sym_5336 ((B + B + 2) ^ c + B) (fun _ => l) y (by positivity)
    (fun _ => ⟨h.inv.1, h.inv.2.2.1.imp fun _ k => ⟨k.1, k.2.1.trans (by omega), k.2.2⟩, hy.2⟩)
    ⟨aux_sym_5944.1, fun a n => (aux_sym_5944.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (aux_le_lem_5219 aux_sym_5944.1 _))⟩
  refine ⟨x, ⟨s.1.1, f 0⟩, _, ?_, s⟩
  rw [pow_mul, pow_add, pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  have := Nat.pow_le_pow_left (show B + B + 2 ≤ (B + 2) ^ 2 by nlinarith) c
  have := Nat.one_le_pow c ((B + 2) ^ 2) (by positivity)
  nlinarith [Nat.zero_le (B ^ 3 * ((B + 2) ^ 2) ^ c), Nat.zero_le (B ^ 2 * ((B + 2) ^ 2) ^ c)]
end aux_sym_6671.aux_sym_10278.R
