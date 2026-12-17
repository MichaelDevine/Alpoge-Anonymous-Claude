import Proofs.Measure.MeasureIntegrableIntegral114
import Proofs.Matrix.MatrixDetFinrankEq27
import Proofs.NumberField.NumberFieldMatrixDet66
import Proofs.NumberField.NumberFieldMvpolyMatrix67

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.W
open Matrix
open aux_sym_9078.N (aux_sym_27)

def aux_sym_7954 (c : ℝ) (n : ℕ) : Prop := 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
  ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), aux_sym_9078.aux_sym_7418 c ((aux_sym_9078.matrixDef_73 P.1)ᵀ * Q * aux_sym_9078.matrixDef_73 P.1) χ
open aux_sym_9078 aux_sym_6671.R in
theorem aux_lem_23451 (aux_sym_1247 : AuxNs459) {n : ℕ} {c : ℝ} (hc : 0 < c) (H : ∀ τ ∈ aux_sym_5808 n, ∃ γ : aux_sym_5458 n, AuxNs143 c (aux_sym_47 γ.1 τ)) : aux_sym_7954 c n := by
  refine ⟨hc, fun Q hQ => ?_⟩
  obtain ⟨l, hl, L⟩ := AuxNs6879.sum_le_of_matrix_lem_34 hQ
  obtain ⟨t, ht, e⟩ : ∃ t : ℝ, 0 < t ∧ c ^ 2 * (t * l) = 2 := ⟨2 / (c ^ 2 * l), by positivity, by field_simp⟩
  have aux_sym_5665 := hQ.smul ht
  have im : (Complex.I • (t • Q).map Complex.ofReal).map Complex.im = t • Q := by ext; simp
  have re : (Complex.I • (t • Q).map Complex.ofReal).map Complex.re = 0 := by ext; simp
  have hτ : Complex.I • (t • Q).map Complex.ofReal ∈ aux_sym_5808 n :=
    ⟨((show (t • Q).IsSymm from aux_sym_5665.1).map _).smul _, im.symm ▸ aux_sym_5665⟩
  obtain ⟨γ, ⟨aux_sym_4960, aux_sym_9633⟩, r1, r2, aux_sym_1252, -⟩ := H _ hτ
  have x := (AuxNs6879.aux_eq_lem_1907 aux_sym_1247 γ hτ).2
  have sp := SymplecticGroup.mem_iff.1 γ.2
  have sY : ((aux_sym_47 γ.1 (Complex.I • (t • Q).map Complex.ofReal)).map Complex.im).IsSymm := aux_sym_9633.1
  generalize aux_sym_47 γ.1 _ = τ at *
  rw [← fromBlocks_toBlocks γ.1] at x sp
  generalize γ.1.toBlocks₁₁ = A, γ.1.toBlocks₁₂ = B, γ.1.toBlocks₂₁ = C, γ.1.toBlocks₂₂ = D at x sp
  rw [show AuxNs6879.aux_sym_1372 (fromBlocks A B C D) = fromBlocks (matrixDef_73 A) (matrixDef_73 B) (matrixDef_73 C) (matrixDef_73 D) from fromBlocks_map _ _ _ _ _,
    aux_sym_822, aux_sym_822, im, re] at x
  simp only [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero, neg_zero] at x sp
  change ∀ i, c ≤ (τ.map Complex.im) i i at r1
  change ∀ i j, c * |(τ.map Complex.im) i j| ≤ (τ.map Complex.im) i i at r2
  change ∀ m : Fin n → ℝ, c * ∑ i, (τ.map Complex.im) i i * m i ^ 2 ≤ _ at aux_sym_1252
  generalize τ.map Complex.im = Y, τ.map Complex.re = X at *
  have h_step_16412 := aux_sym_9633.det_pos.ne'.isUnit
  have s1 : matrixDef_73 B * (matrixDef_73 C)ᵀ + -(matrixDef_73 A * (matrixDef_73 D)ᵀ) = -1 := by
    have := congrArg AuxNs6879.aux_sym_1372 sp.2.1
    simp only [map_add, map_neg, map_mul, map_one] at this; exact this
  have s2 : matrixDef_73 D * (matrixDef_73 C)ᵀ + -(matrixDef_73 C * (matrixDef_73 D)ᵀ) = 0 := by
    have := congrArg AuxNs6879.aux_sym_1372 sp.2.2.2
    simp only [map_add, map_neg, map_mul, map_zero] at this; exact this
  have S : matrixDef_73 D * (t • Q)⁻¹ * (matrixDef_73 D)ᵀ + matrixDef_73 C * (t • Q) * (matrixDef_73 C)ᵀ = Y⁻¹ := by
    linear_combination (norm := noncomm_ring) x.2.2.1 * (matrixDef_73 D)ᵀ - x.2.2.2 * (matrixDef_73 C)ᵀ - Y⁻¹ * s1 + Y⁻¹ * X * s2
  obtain rfl : C = 0 := by
    ext i j
    by_contra h0
    have a1 : (1 : ℝ) ≤ matrixDef_73 C i j ^ 2 := by
      simpa [matrixDef_73] using (Int.cast_le (R := ℝ)).2 (Int.one_le_abs h0)
    have a2 := (mul_le_mul_of_nonneg_left (a1.trans (Finset.single_le_sum (f := fun j => matrixDef_73 C i j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))) hl.le).trans (L (matrixDef_73 C i))
    have a3 : 0 ≤ (matrixDef_73 D * (t • Q)⁻¹ * (matrixDef_73 D)ᵀ) i i := (aux_sym_5665.inv.posSemidef.mul_mul_conjTranspose_same _).diag_nonneg
    have aux_sym_6438 : (matrixDef_73 C * (t • Q) * (matrixDef_73 C)ᵀ) i i = t * (matrixDef_73 C i ⬝ᵥ Q *ᵥ matrixDef_73 C i) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]; rfl
    have aux_sym_6135 := congrFun (congrFun S i) i
    have aux_sym_1912 := aux_sym_1252 (Y⁻¹ *ᵥ Pi.single i 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ h_step_16412, one_mulVec, dotProduct_single, mul_one, mulVec_single_one] at aux_sym_1912
    have a7 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => Y k k * Y⁻¹.col i k ^ 2)
      (fun k _ => mul_nonneg (hc.le.trans (r1 k)) (sq_nonneg _)) (Finset.mem_univ i)) hc.le).trans aux_sym_1912
    rw [Matrix.add_apply, aux_sym_6438] at aux_sym_6135
    have aux_sym_10581 : t * l ≤ Y⁻¹ i i := by nlinarith
    have aux_sym_6807 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (r1 i) (sq_nonneg (Y⁻¹ i i))) hc.le
    change c * (Y i i * Y⁻¹ i i ^ 2) ≤ Y⁻¹ i i at a7
    have := mul_pos ht hl
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_10581 (mul_nonneg (sq_nonneg c) (this.le.trans aux_sym_10581))]
  have z : matrixDef_73 (0 : Matrix (Fin n) (Fin n) ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
  have aux_sym_7635 : D * Aᵀ = 1 := by simpa using sp.2.2.1
  have aux_sym_4725 : matrixDef_73 D * (matrixDef_73 A)ᵀ = 1 := (eq_of_matrix_lem_87 D Aᵀ).symm.trans (aux_sym_7635 ▸ map_one AuxNs6879.aux_sym_1372)
  have y : matrixDef_73 A * Q * (matrixDef_73 A)ᵀ = t⁻¹ • Y := by
    have := x.2.2.1
    rw [z, Matrix.mul_zero, neg_zero, add_zero] at this
    rw [eq_inv_smul_iff₀ ht.ne', ← Matrix.smul_mul, ← Matrix.mul_smul]
    nth_rewrite 1 [← mul_nonsing_inv_cancel_left _ (matrixDef_73 A) h_step_16412]
    rw [← this, mul_assoc Y, nonsing_inv_mul_cancel_right _ _ aux_sym_5665.det_pos.ne'.isUnit, mul_assoc, aux_sym_4725, mul_one]
  have aux_sym_1530 := inv_pos.2 ht
  refine ⟨⟨Aᵀ, D, mul_eq_one_comm.1 aux_sym_7635, aux_sym_7635⟩, fun i => t⁻¹ * Y i i, (show _ = _ from y).symm ▸
    ⟨sY.smul _, fun i => mul_pos aux_sym_1530 (hc.trans_le (r1 i)), fun i j => ?_, fun m => ?_⟩⟩
  · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos aux_sym_1530, mul_left_comm]; exact mul_le_mul_of_nonneg_left (r2 i j) aux_sym_1530.le
  · simp only [mul_assoc, ← Finset.mul_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (aux_sym_1252 m) aux_sym_1530.le
theorem aux_lem_14144 (aux_sym_3555 : aux_sym_9078.N.aux_sym_7693) (aux_sym_1247 : aux_sym_9078.AuxNs459) (n : ℕ) : aux_sym_7954 (1 / aux_sym_27 n) n := aux_lem_23451 aux_sym_1247
  (one_div_pos.2 (Nat.cast_pos.2 (by unfold aux_sym_27; positivity))) fun τ m => ((aux_sym_3555 n).1 τ m).imp fun _ => (aux_sym_3555 n).2 _
open aux_sym_6671 aux_sym_6671.aux_sym_10278 in
theorem aux_sym_3325 {n : ℕ} {c₀ : ℝ} (h : aux_sym_7954 c₀ n) : AuxNs915.aux_sym_7326 (((n + 1) * (c₀⁻¹ + 1)) ^ (2 * n + 1)) n := by
  obtain ⟨hc₀, hW⟩ := h
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set a : ℝ := ((n : ℝ) + 1) * (c₀⁻¹ + 1) with ha
  have h_step_12323 : 0 < c₀⁻¹ := inv_pos.2 hc₀
  have aux_sym_4153 : 1 ≤ a := by rw [ha]; nlinarith
  have hac : c₀⁻¹ ≤ a := by rw [ha]; nlinarith
  have aux_sym_2090 : ∀ j ≤ n, (j : ℝ) / c₀ ≤ a := fun j hj => by
    have h1 : (j : ℝ) ≤ n := by exact_mod_cast hj
    rw [div_eq_mul_inv, ha]
    nlinarith
  have aux_sym_8664 : ∀ j ≤ n, (j : ℝ) / c₀ * c₀⁻¹ ≤ a ^ 2 := fun j hj => by
    calc (j : ℝ) / c₀ * c₀⁻¹ ≤ a * a := mul_le_mul (aux_sym_2090 j hj) hac (by positivity) (by linarith)
      _ = a ^ 2 := by ring
  set c : ℝ := a ^ (2 * n + 1) with hc
  have h_step_18027 : ∀ k, k ≤ 2 * n + 1 → a ^ k ≤ c := fun k hk => pow_le_pow_right₀ aux_sym_4153 hk
  have hc1 : 1 ≤ c := one_le_pow₀ aux_sym_4153
  have H1 : ∀ j ≤ n, c₀⁻¹ ^ j ≤ c := fun j hj =>
    (pow_le_pow_left₀ h_step_12323.le hac j).trans (h_step_18027 j (by omega))
  have H2 : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c := fun j hj =>
    (pow_le_pow_left₀ (by positivity) (aux_sym_2090 j hj) j).trans (h_step_18027 j (by omega))
  have aux_sym_5587 : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c₀ ^ j * c := fun j hj => by
    have h1 : ((j : ℝ) / c₀) ^ j = c₀ ^ j * ((j : ℝ) / c₀ * c₀⁻¹) ^ j := by
      rw [mul_pow, ← mul_assoc, mul_comm (c₀ ^ j), mul_assoc, ← mul_pow c₀ c₀⁻¹, mul_inv_cancel₀ hc₀.ne',
        one_pow, mul_one]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((j : ℝ) / c₀ * c₀⁻¹) ^ j ≤ (a ^ 2) ^ j := pow_le_pow_left₀ (by positivity) (aux_sym_8664 j hj) j
      _ = a ^ (2 * j) := by rw [← pow_mul]
      _ ≤ c := h_step_18027 _ (by omega)
  have hci : c⁻¹ ≤ c₀ := by
    rw [inv_le_comm₀ (by linarith) hc₀]
    exact hac.trans (by simpa using h_step_18027 1 (by omega))
  refine ⟨hc1, fun Q hQ => ?_⟩
  obtain ⟨P0, aux_sym_551, h_step_30850⟩ := hW Q hQ
  obtain ⟨P, χ, hmono, h_step_25290⟩ := aux_exists_lem_197 Q P0 aux_sym_551 h_step_30850
  exact ⟨P, χ, hmono, aux_lem_16556 (inv_nonneg.2 (by linarith)) hci h_step_25290,
    prod_le_lem_20 hc₀ hc1 H1 H2 aux_sym_5587 Q hQ P χ hmono h_step_25290⟩
def aux_sym_3979 (n : ℕ) : ℕ := ((n + 1) * (aux_sym_27 n + 1)) ^ (2 * n + 1)
theorem aux_sym_9945 (aux_sym_1573 : aux_sym_9078.N.aux_sym_7693) (aux_sym_1247 : aux_sym_9078.AuxNs459) (n : ℕ) : AuxNs915.aux_sym_7326 (aux_sym_3979 n) n := by
  have := aux_sym_3325 (aux_lem_14144 aux_sym_1573 aux_sym_1247 n)
  rw [one_div, inv_inv] at this
  exact_mod_cast this
end aux_sym_4729.W
namespace aux_sym_6671.aux_sym_4354
open Matrix Module NumberField aux_sym_6671.L aux_sym_6671.E.AuxNs2752
open W (auxDef_194 auxDef_2239)
theorem _root_.aux_sym_4729.W.aux_sym_7989 (n : ℕ) (D : AuxStruct54) (X : ℕ) (hn : D.n ≤ n) (s : auxDef_194 D) (hX : |(aux_sym_9261 D.L ℤ).det| ≤ X) :
    aux_sym_4729.AuxNs915.aux_sym_3535 ((1 + (2 * (n * n) + 2) * (n * n)) * 2) D X := by
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 s.1).nonempty
  have f : IsField (aux_decl_138 D.L ℚ) := ⟨exists_pair_ne _, fun x y => Subtype.ext (aux_eq_lem_2951 D.mem x.2 y.2), fun {a} h =>
    let ⟨b, m, e⟩ := aux_sym_9457 s a.2 fun z => h (Subtype.ext z)
    ⟨⟨b, m⟩, Subtype.ext e⟩⟩
  have e : auxDef_2239 D = aux_decl_138 D.L ℚ := Set.ext fun _ => aux_sym_3892.symm
  refine ⟨by rwa [e, Algebra.adjoin_eq], ?_⟩
  obtain ⟨K, _, ρ, h⟩ : ∃ (K : Type) (_ : Field K) (ρ : K →+* aux_sym_5046 D.n ℚ), ∀ ω, ω ∈ aux_decl_138 D.L ℚ ↔ ∃ x, ρ x = ω :=
    ⟨aux_decl_138 D.L ℚ, f.toField, (aux_decl_138 D.L ℚ).val.toRingHom, fun ω => ⟨fun h => ⟨⟨ω, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩⟩
  have : CharZero K := ρ.charZero
  have : FiniteDimensional ℚ K := Module.Finite.of_injective ρ.toRatAlgHom.toLinearMap ρ.injective
  have : NumberField K := {}
  have m : ∀ x, ρ x ∈ aux_decl_138 D.L ℚ := fun x => (h _).2 ⟨x, rfl⟩
  have rk : finrank ℚ K ≤ n * n := (LinearMap.finrank_le_finrank_of_injective (f := ρ.toRatAlgHom.toLinearMap) ρ.injective).trans
    (by rw [finrank_matrix]; simpa using Nat.mul_le_mul hn hn)
  let z : aux_sym_5046 D.n ℤ →+* aux_sym_5046 D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  have aux_sym_2279 : ∀ A, IsIntegral ℤ (z A) := fun A => (Matrix.isIntegral A).map z.toIntAlgHom
  have aux_sym_8706 : z (aux_sym_9261 D.L ℤ) = aux_sym_9261 D.L ℚ := Matrix.ext fun _ _ => rfl
  have d0 : (aux_sym_9261 D.L ℤ).det ≠ 0 := fun q => det_ne_zero_lem_7 (R := ℚ) D.mem (by rw [← aux_sym_8706, ← RingHom.map_det, q, map_zero])
  have k : ∀ ξ : K, (∀ t, IsIntegral ℤ t → ∃ z : ℤ, Algebra.trace ℚ K (ξ * t) = z) → ∃ A, z A = ρ ((aux_sym_9261 D.L ℤ).det • ξ) := fun ξ a => by
    have : ∀ i j, ∃ u : ℤ, (aux_sym_9261 D.L ℚ * ρ ξ) i j = u := fun i j => by
      have c : ∀ i, ad D.L ℚ (Pi.single i 1) = z (D.L.c i) := fun i => by simp [ad, Pi.single_apply, z]
      obtain ⟨t, t1, t2⟩ := trace_eq_of_matrix_ring_hom_lem_3 ρ (aux_sym_2279 (D.L.c i * D.L.c j)) fun x => by
        rw [map_mul, ← c, ← c, ← mul_assoc, aux_sym_3892.1 (m x), mul_assoc, aux_sym_3892.1 (m x), mul_assoc]
      refine (a t t1).imp fun u hu => Eq.trans ?_ ((t2 ξ).trans hu)
      rw [map_mul, ← c, ← c, ← mul_assoc, aux_sym_3892.1 (m ξ), mul_assoc, ← aux_eq_lem_2242 (m ξ), ← trace_eq_lem_82, mulVec_mulVec]
      simp
    choose u hu using this
    refine ⟨(aux_sym_9261 D.L ℤ).adjugate * of u, ?_⟩
    rw [map_mul, show z (of u) = z (aux_sym_9261 D.L ℤ) * ρ ξ from Matrix.ext fun i j => (hu i j).symm, ← mul_assoc, ← map_mul, adjugate_mul,
      map_zsmul, map_one, map_zsmul, smul_mul_assoc, one_mul]
  have aux_sym_3308 := Int.natAbs_le_of_dvd_ne_zero (finrank_of_trace_lem _ fun ξ a => (k ξ a).elim fun A q =>
    (isIntegral_algHom_iff ρ.toIntAlgHom ρ.injective).1 (q ▸ aux_sym_2279 A :)) (pow_ne_zero _ d0)
  rw [Int.natAbs_pow] at aux_sym_3308
  obtain ⟨b, hb⟩ := aux_sym_6929.aux_sym_1633.small K
  choose A hA using fun i => k (b i) fun t a => (IsIntegrallyClosed.isIntegral_iff.1
    (Algebra.isIntegral_trace ((hb i).1.mul a))).imp fun _ => Eq.symm
  refine ⟨Set.range A, e ▸ Set.Subset.antisymm ((Submodule.span_le (p := (aux_decl_138 D.L ℚ).toSubmodule)).2 ?_) fun ω q => ?_, ?_⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact (congrArg (· ∈ aux_decl_138 D.L ℚ) (hA i)).mpr (m _)
  · obtain ⟨x, rfl⟩ := (h ω).1 q
    rw [← b.sum_repr x, map_sum]
    refine sum_mem (S := Submodule.span ℚ (aux_sym_7836.aux_sym_3395 '' Set.range A)) fun i _ => ?_
    rw [map_rat_smul]
    refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ ((Int.cast_ne_zero (α := ℚ)).2 d0)).1 ?_)
    rw [Int.cast_smul_eq_zsmul, ← map_zsmul, ← hA]
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩
  rintro _ ⟨i, rfl⟩ y hy v
  have r : (A i).map (Int.cast : ℤ → ℝ) = (ρ ((aux_sym_9261 D.L ℤ).det • b i)).map (algebraMap ℚ ℝ) := by rw [← hA]; ext; simp [z]
  have c : (A i).map (Int.cast : ℤ → ℝ) ∈ aux_decl_138 D.L ℝ := r ▸ aux_mem_lem_1184 (m _)
  obtain ⟨P, P', d, u, q, w⟩ := aux_lem_15494 (Q := D.aux_sym_6532 y) (T := (A i).map Int.cast) (connectedComponentIn_subset _ _ hy).2 (by
    generalize (A i).map (Int.cast : ℤ → ℝ) = T at c
    have k : Tᵀ * aux_sym_9261 D.L ℝ = aux_sym_9261 D.L ℝ * T := aux_lem_10768 fun u v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, aux_eq_lem_11030 c]
    have c' := (Commute.one_right T).add_right ((Commute.pow_right (aux_sym_3892.1 c y) 2).smul_right (2 : ℝ))
    rw [AuxStruct54.aux_sym_6532, mul_neg, neg_mul, ← mul_assoc, k, mul_assoc, mul_assoc, c'.eq])
  rw [aux_sym_10278.aux_sym_8639, aux_sym_10278.aux_sym_8639, q, w, pow_mul]
  refine aux_sym_2672 u (fun j => ?_) v
  obtain ⟨φ, hφ⟩ := ring_hom_complex_eq_of_matrix_lem_2 ρ _ u (by rw [← r, w, mul_assoc, mul_eq_one_comm.1 u, mul_one]) j
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hφ, map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, ← Int.cast_abs,
    ← Nat.cast_natAbs]
  exact (mul_le_mul_of_nonneg_left ((hb i).2 φ) (Nat.cast_nonneg _)).trans (by
    exact_mod_cast aux_le_lem_107 rk (by rw [Int.abs_eq_natAbs] at hX; exact_mod_cast hX) aux_sym_3308)
end aux_sym_6671.aux_sym_4354
