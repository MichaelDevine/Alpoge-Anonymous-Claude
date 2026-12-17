import Proofs.Polynomial.PolyMatrixDet89
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs644
open Matrix Finset Polynomial

def aux_sym_5800 (f : ℕ → ℕ) : Prop := ∃ c, ∀ Y, 2 ≤ Y → f Y ≤ Y ^ c
theorem aux_sym_5800.const (n : ℕ) : aux_sym_5800 fun _ => n := ⟨n, fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)⟩
theorem aux_sym_5800.aux_decl_6 : aux_sym_5800 fun Y => Y := ⟨1, fun _ _ => (pow_one _).ge⟩
theorem aux_sym_5800.mul {f g : ℕ → ℕ} : aux_sym_5800 f → aux_sym_5800 g → aux_sym_5800 fun Y => f Y * g Y := fun ⟨a, ha⟩ ⟨b, hb⟩ =>
  ⟨a + b, fun Y h => pow_add Y a b ▸ Nat.mul_le_mul (ha Y h) (hb Y h)⟩
theorem aux_sym_5800.add {f g : ℕ → ℕ} : aux_sym_5800 f → aux_sym_5800 g → aux_sym_5800 fun Y => f Y + g Y := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b + 1, fun Y h => by
  have := (ha Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := (hb Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (Y ^ (a + b)) h
  simp only [pow_succ]
  omega⟩
theorem aux_sym_5800.pow {f : ℕ → ℕ} (n : ℕ) : aux_sym_5800 f → aux_sym_5800 fun Y => f Y ^ n := fun ⟨a, ha⟩ => ⟨a * n, fun Y h => pow_mul Y a n ▸ Nat.pow_le_pow_left (ha Y h) n⟩

theorem aux_sym_9828 {a b c d e : ℕ} (h : a + b + (c + d) ≤ e) : a ≤ e ∧ b ≤ e ∧ c ≤ e ∧ d ≤ e := by omega
def aux_sym_4529 {g d : ℕ} (V : ℕ) (C : Matrix (Fin d) (Fin d) ℚ) (σ : Matrix (Fin g ⊕ Fin g) (Fin d) ℚ) (σ' : Matrix (Fin d) (Fin g ⊕ Fin g) ℚ) :
    Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) := {A | ∃ (N : ℕ) (l : Fin d), N ≤ V * V ∧ A.map (algebraMap ℤ ℚ) = (N : ℚ) • (σ * AuxStruct4 C l * σ')}
theorem aux_sym_9462 {g d T V : ℕ} [NeZero d] {C : Matrix (Fin d) (Fin d) ℚ} {G u : Matrix (Fin d) (Fin d) ℝ} {σ : Matrix (Fin g ⊕ Fin g) (Fin d) ℚ}
    {σ' : Matrix (Fin d) (Fin g ⊕ Fin g) ℚ} (aux_sym_9486 : aux_sym_9049 1 C) (aux_sym_1371 : aux_sym_1921 (R C)) (hG : aux_sym_6279 G) (b : aux_sym_3866 G (R C) (-R C)) (t : -(R C * R C).trace ≤ T)
    (T1 : 1 ≤ T) (aux_sym_5670 : 2 ≤ V) (aux_sym_3480 : d ≤ V) (aux_sym_6776 : T ^ d ≤ V) (hp : Commute u (R C) ∧ u * u = -1) (y : aux_sym_5109 V (-J (Fin g) ℚ) 1 σ σ')
    (aux_sym_1112 : aux_sym_6279 (-(J (Fin g) ℝ * (R σ * u * R σ')))) (aux_sym_9946 : ∀ k, aux_sym_3866 (J (Fin g) ℚ) (σ * AuxStruct4 C k * σ') (-(σ * AuxStruct4 C k * σ'))) :
    (R σ * u * R σ' * (R σ * u * R σ') = -1 ∧ aux_sym_6279 (-(J (Fin g) ℝ * (R σ * u * R σ')))) ∧
      R σ * u * R σ' ∈ Submodule.span ℝ ((·.map (Int.cast : ℤ → ℝ)) '' aux_sym_4529 V C σ σ') ∧ ∀ A ∈ aux_sym_4529 V C σ σ',
        -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ V ^ 8 ∧ Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A = 0 ∧ ∀ A' ∈ aux_sym_4529 V C σ σ', A * A' = A' * A := by
  obtain ⟨-, w, hw⟩ := aux_sym_1371.aux_decl_120 hG b hp.1 hp.2
  have s := hp.2
  have mm : ∀ A B : Matrix (Fin d) (Fin d) ℚ, σ * A * σ' * (σ * B * σ') = σ * (A * B) * σ' := fun A B => by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc σ' σ, y.aux_sym_7281, Matrix.one_mul]
  refine ⟨⟨by simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (R σ') (R σ), aux_sym_6736 y.aux_sym_7281, Matrix.one_mul, ← Matrix.mul_assoc u, s]
              simp [aux_sym_6736 y.aux_sym_10871], aux_sym_1112⟩, ?_, ?_⟩
  · rw [hw, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_mem fun l _ => ?_
    obtain ⟨N, n0, n1, aux_sym_6544⟩ := ((y.aux_sym_6987.mul (of_matrix_lem_41 aux_sym_9486 l)).mul y.aux_sym_8322).aux_sym_5205
    obtain ⟨A, hA⟩ := aux_sym_6544.int
    have : R σ * w l • AuxStruct4 (R C) l * R σ' = (w l / N) • A.map (Int.cast : ℤ → ℝ) := by
      rw [show A.map (Int.cast : ℤ → ℝ) = R (A.map (algebraMap ℤ ℚ)) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, hA]
      simp [eq_of_matrix_lem_581, smul_smul, n0.ne']
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, ⟨N, l, by rwa [mul_one] at n1, hA⟩, rfl⟩)
  rintro A ⟨N, l, n1, hA⟩
  have inj := Matrix.map_injective (m := Fin g ⊕ Fin g) (n := Fin g ⊕ Fin g) (algebraMap ℤ ℚ).injective_int
  have aux_sym_10368 : Aᵀ * J (Fin g) ℤ = J (Fin g) ℤ * -A := inj (by
    simpa only [Matrix.map_mul, map_J, transpose_map, Matrix.map_neg _ (map_neg (algebraMap ℤ ℚ)), hA, smul_neg, aux_sym_3866] using (aux_sym_9946 l).smul (N : ℚ))
  refine ⟨?_, by rw [aux_sym_10368, mul_neg, neg_add_cancel], ?_⟩
  · have z := aux_lem_33304 hG b (by exact_mod_cast (by omega : 1 ≤ T)) t l
    have z' := (neg_le_abs _).trans (hG.aux_sym_1026 (z.mul z (by positivity)))
    have e : (((A * A).trace : ℤ) : ℚ) = N * N * (AuxStruct4 C l * AuxStruct4 C l).trace := by
      rw [show (((A * A).trace : ℤ) : ℚ) = ((A * A).map (algebraMap ℤ ℚ)).trace by simp [trace], Matrix.map_mul, hA, smul_mul_smul_comm, mm,
        trace_smul, trace_mul_cycle, y.aux_sym_7281, one_mul]; rfl
    rw [← eq_of_matrix_lem_581, ← aux_lem_500, trace_eq_lem, Fintype.card_fin] at z'
    rw [mul_assoc _ Aᵀ, aux_sym_10368, ← mul_assoc, J_squared, neg_mul_neg, one_mul]
    have l1 : N * N * (d * (1 + T ^ d * T ^ d)) ≤ V ^ 8 := by
      calc _ ≤ V * V * (V * V) * (V * (V * V + V * V)) := by gcongr <;> first | omega | nlinarith
        _ = 2 * V ^ 7 := by ring
        _ ≤ _ := by rw [pow_succ' V 7]; gcongr
    have aux_sym_1247 : -(AuxStruct4 C l * AuxStruct4 C l).trace ≤ (d * (1 + T ^ d * T ^ d) : ℕ) := by exact_mod_cast z'
    have aux_sym_2187 : (-((A * A).trace : ℤ) : ℚ) ≤ (V ^ 8 : ℕ) := by
      rw [e, ← mul_neg]; exact (mul_le_mul_of_nonneg_left aux_sym_1247 (by positivity)).trans (by exact_mod_cast l1)
    exact_mod_cast aux_sym_2187
  · rintro A' ⟨N', l', -, hA'⟩
    exact inj (by simp only [Matrix.map_mul, hA, hA', smul_mul_smul_comm, mm, mul_comm (N : ℚ), (aux_lem_15657 (aux_lem_15657 (Commute.refl C) l).symm l').eq])

theorem matrix_det_ne_zero_lem_15 (aux_sym_4960 : ∀ m, ∃ c, auxDef_5618 m c) (m d : ℕ) : ∃ c₀, ∀ c ≥ c₀, ∀ (ψ a : Matrix (Fin m) (Fin m) ℚ) (X : ℕ) (u : Fin 2 → Matrix (Fin m) (Fin m) ℝ),
    aux_sym_92 a = d → ψᵀ = -ψ → ψ.det ≠ 0 → aux_sym_3866 ψ a (-a) → Irreducible (minpoly ℚ a) → aux_sym_9049 X ψ → aux_sym_9049 X ψ⁻¹ → aux_sym_9049 1 a → -(a * a).trace ≤ X →
    (∀ i, u i ∈ Algebra.adjoin ℝ {R a} ∧ u i ^ 2 = -1) → (∃ Q, aux_sym_6279 Q ∧ aux_sym_3866 Q (R a) (-R a)) →
    ∃ g ≤ m, ∃ (U : Fin 2 → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (Z : Fin 2 → Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)),
      (∀ i, (U i * U i = -1 ∧ aux_sym_6279 (-(J (Fin g) ℝ * U i))) ∧ U i ∈ Submodule.span ℝ ((·.map (Int.cast : ℤ → ℝ)) '' Z i) ∧ ∀ A ∈ Z i,
        -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ (X + 2) ^ c ∧ Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A = 0 ∧ ∀ A' ∈ Z i, A * A' = A' * A) ∧
      ∀ Q j (e : Fin 2 → Matrix (Fin m) (Fin m) ℚ) (B : ℕ), aux_sym_6279 Q → j * R a = R a * j → aux_sym_3866 (R ψ) j (-j) → (∀ i, AuxNs176 ψ a Q j B (e i)) →
        (e 0).rank = (e 1).rank → (e 0).rank ≤ (e 1 * e 0).rank + aux_sym_92 a →
        ((u 0 = u 1 ∧ ∀ b ∈ Algebra.adjoin ℚ {a}, (R (b * (e 0 - e 1)) * j).trace = 0) ∨ (e 1 * e 0).rank < (e 0).rank ∧
          ∀ i v, R (e i) *ᵥ v = v → R (e (i + 1)) *ᵥ v = 0 → j *ᵥ v = u (i + 1) *ᵥ v) →
        AuxStruct21 ((X + B + 2) ^ c) ψ (e 0) (e 1) (-J (Fin g) ℚ) j (U 0) (U 1) := by
  obtain ⟨c₁, s1⟩ := aux_sym_4960 d
  obtain ⟨c₂, s2⟩ := aux_sym_4960 m
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ, t = fun Y => (m.factorial + 4 * m) * (Y * Y) := ⟨_, rfl⟩
  have pt : aux_sym_5800 t := ht ▸ (aux_sym_5800.const _).mul (aux_sym_5800.aux_decl_6.mul aux_sym_5800.aux_decl_6)
  obtain ⟨k, hk⟩ := (((((((pt.pow d).pow 7).pow (2 * d + 2)).add (.const 2)).pow (c₁ + 1)).pow (6 * d + 8)).add (pt.pow d)).add
    (((((((pt.pow 2).mul (.const 2)).pow m).add (.const 2)).pow (c₂ + (d + 2))).pow (6 * d + 8)).add pt)
  replace hk := fun Y h => aux_sym_9828 (hk Y h)
  refine ⟨k * 5 * 4, ?_⟩
  rintro c hc ψ a X u rfl hψ u0 aux_sym_6198 ir h_step_36976 h_step_3323 aux_sym_572 ta hu ⟨Q₀, q0, aux_sym_1323⟩
  have d0 : 0 < aux_sym_92 a := ir.natDegree_pos
  have : NeZero (aux_sym_92 a) := ⟨d0.ne'⟩
  have aux_sym_3558 : aux_sym_92 a ≤ m := (natDegree_le_of_dvd (minpoly_dvd_charpoly a) a.charpoly_monic.ne_zero).trans_eq (by simp)
  have aux_sym_1305 := m.factorial_pos
  have tb : ∀ Y, X + 2 ≤ Y → m.factorial + 4 * m ≤ t Y ∧ Y * Y ≤ t Y ∧ m * (1 + X * X) ≤ t Y := fun Y h => ht ▸
    ⟨Nat.le_mul_of_pos_right _ (by nlinarith), Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul (by omega) (by nlinarith)⟩
  have aux_sym_3724 := Nat.factorial_le aux_sym_3558
  obtain ⟨C, aux_sym_9486, aux_sym_5653⟩ := comp ir aux_sym_572
  obtain ⟨Y₀, aux_sym_3129, -⟩ := aux_sym_3240 ir (mul_one 1) (Commute.one_right a) (v := 1) (fun z => one_ne_zero (congrFun z ⟨0, by omega⟩)) (one_mulVec _)
  have aux_sym_6806 : R a * R (matrixDef_186 a 1) = R (matrixDef_186 a 1) * R C := by simpa using congrArg R (aux_sym_5653 1)
  have aux_sym_1371 : aux_sym_1921 (R C) := fun l => by
    have e : ∀ l : Fin (aux_sym_92 a), R (matrixDef_186 a 1) *ᵥ Pi.single l 1 = R a ^ l.1 *ᵥ 1 := fun l => funext fun i => by
      rw [mulVec_single_one, ← aux_lem_26723]; simp [R, matrixDef_186, mulVec, dotProduct]
    rw [← one_mulVec (Pi.single l 1), ← aux_sym_6736 aux_sym_3129, ← mulVec_mulVec, e, ← show _ = (1 : Fin m → ℝ) from (e 0).trans (one_mulVec _),
      mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, show R a ^ l.1 * R (matrixDef_186 a 1) = R (matrixDef_186 a 1) * R C ^ l.1 by
        simpa using aux_sym_1933 aux_sym_6806 (Polynomial.X ^ l.1), ← Matrix.mul_assoc,
      aux_sym_6736 aux_sym_3129, Matrix.one_mul]
  have hG := q0.pull (aux_sym_6736 aux_sym_3129)
  have b := aux_sym_1323.aux_decl_11 aux_sym_6806
  have o : AuxNs231 ((R (matrixDef_186 a 1))ᵀ * Q₀ * R (matrixDef_186 a 1)) (R C) X := fun x => by
    rw [q, q, pull, pull, mulVec_mulVec x, ← aux_sym_6806, ← mulVec_mulVec]
    exact (q0.aux_decl_381 aux_sym_1323).2.mono q0 (by rw [neg_mul, trace_neg, ← aux_lem_500, trace_eq_lem]; exact_mod_cast ta) _
  have aux_sym_6077 : ∀ T, m * (1 + X * X) ≤ T → -(R C * R C).trace ≤ T := fun T l => (neg_le_abs _).trans ((hG.aux_sym_1026 (o.mul o X.cast_nonneg)).trans (by
    rw [Fintype.card_fin]; exact_mod_cast (Nat.mul_le_mul_right _ aux_sym_3558).trans l))
  choose P hP using fun i => (Algebra.adjoin_singleton_eq_range_aeval ℝ (R a)).le (hu i).1
  have aux_sym_5271 : ∀ i, u i * R (matrixDef_186 a 1) = R (matrixDef_186 a 1) * aeval (R C) (P i) := fun i => hP i ▸ aux_sym_1933 aux_sym_6806 _
  have hp : ∀ i, Commute (aeval (R C) (P i)) (R C) ∧ aeval (R C) (P i) * aeval (R C) (P i) = -1 := fun i => ⟨aux_sym_1933 rfl _, aux_decl_336 (aux_sym_6736 aux_sym_3129) (by
    rw [← Matrix.mul_assoc, ← aux_sym_5271, Matrix.mul_assoc, ← aux_sym_5271, ← Matrix.mul_assoc, ← sq, (hu i).2]; simp)⟩
  obtain ⟨g, g2⟩ : Even (aux_sym_92 a) := Nat.not_odd_iff_even.1 fun z => by
    have := congrArg det (hp 0).2
    rw [det_mul, det_neg, Fintype.card_fin, z.neg_one_pow, det_one] at this
    nlinarith [mul_self_nonneg (aeval (R C) (P 0)).det]
  obtain ⟨t1, t2, aux_sym_9222⟩ := tb _ le_rfl
  have aux_sym_5270 := (hk (X + 2) (by omega)).2.2.2
  choose! σ σ' m1 aux_sym_1112 aux_sym_9946 using aux_decl_200 s1 (g2.trans (two_mul g).symm) aux_sym_9486 aux_sym_1371 hG b (aux_sym_6077 _ aux_sym_9222) (by omega) (by omega)
  refine ⟨g, by omega, fun i => R (σ (aeval (R C) (P i))) * aeval (R C) (P i) * R (σ' (aeval (R C) (P i))), 
    fun i => aux_sym_4529 ((X + 2) ^ k) C (σ (aeval (R C) (P i))) (σ' (aeval (R C) (P i))), fun i => ?_,
    fun Q j e B h ja sj x r r' ty => ?_⟩
  · exact (aux_sym_9462 aux_sym_9486 aux_sym_1371 hG b (aux_sym_6077 _ aux_sym_9222) (by omega) (by omega) (by omega) (hk _ (by omega)).2.1 (hp i) ((m1 _ (hp i)).mono (hk _ (by omega)).1) (aux_sym_1112 _ (hp i))
      (aux_sym_9946 _ (hp i))).imp_right (.imp_right fun z A m => (z A m).imp_left (·.trans (by
        exact_mod_cast (pow_mul (X + 2) k 8).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))))
  obtain ⟨aux_sym_8421, aux_sym_9739, aux_sym_7625⟩ := tb (X + B + 2) (by omega)
  have aux_sym_5336 := (hk (X + B + 2) (by omega)).2.2.2
  have aux_sym_5555 := Nat.pow_le_pow_left (by omega : X + 2 ≤ X + B + 2) k
  have aux_sym_1493 : t (X + B + 2) ≤ (t (X + B + 2) ^ 2 * 2) ^ m := le_trans (by nlinarith) (Nat.le_self_pow (by omega) _)
  have t8 : X ≤ t (X + B + 2) := le_trans (by nlinarith) aux_sym_9739
  obtain ⟨φ, φ', a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := aux_sym_216 (W := (X + B + 2) ^ k) (T := t (X + B + 2)) aux_sym_1371 hG b hψ u0.isUnit
    ((isUnit_iff_isUnit_det _).1 ((isUnit_iff_isUnit_det _).2 (isUnit_det_J (Fin g) ℚ)).neg) (by omega) (P 0) (P 1) ((m1 _ (hp 0)).mono ((hk _ (by omega)).1.trans aux_sym_5555))
    ((m1 _ (hp 1)).mono ((hk _ (by omega)).1.trans aux_sym_5555)) (by simp; omega) (le_trans (by nlinarith) aux_sym_9739) (by omega) (by omega) (by omega) (by simp; omega) h sj (x 0) (x 1)
    (fun π y p0 p1 => by
      rw [Fintype.card_fin] at y
      obtain ⟨K, Y, s, z, z'⟩ := aux_sym_215 s2 ir aux_sym_572 hψ u0 aux_sym_6198 (g2.trans (two_mul g).symm) aux_sym_5653 aux_sym_1371 (aux_sym_6077 _ (aux_sym_7625.trans aux_sym_1493)) (h_step_36976.mono (t8.trans aux_sym_1493))
        (h_step_3323.mono (t8.trans aux_sym_1493)) (by omega) (by omega) ja h y p0 p1
      exact ⟨K, Y, s, z.mono (hk _ (by omega)).2.2.1, z'⟩) r r' (ty.imp (fun z => ⟨by rw [aux_decl_336 (aux_sym_6736 aux_sym_3129) ((aux_sym_5271 0).symm.trans (z.1 ▸ aux_sym_5271 1))],
        fun l => z.2 _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) l)⟩) fun z => ⟨z.1, fun v a b => (z.2 0 v a b).trans (congrArg (· *ᵥ v) (hP 1).symm),
          fun v a b => (z.2 1 v a b).trans (congrArg (· *ᵥ v) (hP 0).symm)⟩) rfl rfl
  have l : (((X + B + 2) ^ k) ^ 5) ^ 4 ≤ (X + B + 2) ^ c := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨φ, φ', a1.mono l, a2, a3, aux_sym_6438, aux_sym_6135.trans (Nat.cast_le.2 l)⟩
end aux_sym_6671.aux_sym_6529.AuxNs644
