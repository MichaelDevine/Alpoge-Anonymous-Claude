import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe26
import Proofs.Polynomial.PolyMatrixDetLe6
import Proofs.MvPolynomial.MvpolyMatrixFinrankEqZero5
import Proofs.Matrix.MatrixSubmoduleLinearMapMem4
import Proofs.MvPolynomial.MvpolyPolyMatrixEq77

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.AuxNs955
open Matrix aux_sym_6671.L
open aux_sym_7103.E (aux_sym_8368)
open aux_sym_7836 (aux_sym_3395)

theorem aux_eq_lem_7136 {n : ℕ} (A B : aux_sym_5046 n ℤ) : aux_sym_3395 (A * B) = aux_sym_3395 A * aux_sym_3395 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem aux_sym_8374 {n N : ℕ} {A : aux_sym_5046 n ℤ} {δ : aux_sym_5046 n ℚ} (h : aux_sym_3395 A = (N : ℚ) • δ) : aux_sym_9078.matrixDef_73 A = (N : ℝ) • aux_sym_4062 δ := Matrix.ext fun i j => by
  have : (A i j : ℚ) = N * δ i j := congrFun₂ h i j
  change (A i j : ℝ) = N * (δ i j : ℝ)
  exact_mod_cast this
theorem aux_sym_27 (bs : aux_sym_2902.aux_sym_2288) (D : AuxStruct54) (P : aux_sym_5527 D.n) {c : ℝ} (c0 : 0 < c) : ∃ b : ℕ, ∀ x (δ δ' : aux_sym_5046 D.n ℚ) (N : ℕ) A B, D.aux_sym_22 P c x →
    x ∈ D.X → D.Hom D δ → δ * δ' = 1 → 0 < N → aux_sym_3395 A = (N : ℚ) • δ → aux_sym_3395 B = (N : ℚ) • δ' → (∀ y ∈ D.X, aux_sym_4062 δ *ᵥ y = y ↔ y = x) →
    ∃ t : aux_sym_3583 D.n ℤ, E.AuxNs2409 D ⊤ t x ∧ |t ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ t| ≤ (((N + 2) ^ b : ℕ) : ℤ) := by
  obtain ⟨C, hC⟩ := bs D P P c c0
  obtain ⟨c₁, h₁⟩ := aux_sym_2902.aux_sym_5562.aux_decl_255 D.n
  obtain ⟨c₂, h₂⟩ := aux_iff_lem_1125 D
  obtain ⟨b, hb⟩ := (aux_sym_8368.c (∑ i, ∑ j, (aux_sym_9261 D.L ℤ i j).natAbs)).mul ((((((((((aux_sym_8368.c ⌈C⌉₊).mul ((aux_sym_8368.aux_decl_6.mul aux_sym_8368.aux_decl_6).mul (aux_sym_8368.c (D.n + 1)))).add
    aux_sym_8368.aux_decl_6).add (aux_sym_8368.c 2)).pow c₁).add (aux_sym_8368.c (mvpolyFinsetSumDef_4 D))).add (aux_sym_8368.c 2)).pow c₂).pow 2))
  refine ⟨b, fun x δ δ' N A B r m h i aux_sym_3759 a a' f => ?_⟩
  have i' : aux_sym_4062 δ * aux_sym_4062 δ' = 1 := by rw [← aux_eq_lem_15563, i]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have aux_sym_4182 : (aux_sym_4062 δ)ᵀ * D.aux_sym_6532 (aux_sym_4062 δ *ᵥ x) = D.aux_sym_6532 x * aux_sym_4062 δ' := by
    change _ * -(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L _) = -(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L x) * _
    rw [aux_sym_10576.aux_sym_2332 (aux_eq_lem_6556 h) i', mul_neg, neg_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, aux_sym_10576.aux_sym_9261 (aux_eq_lem_6556 h) i']
  rw [(f x m).2 rfl] at aux_sym_4182
  have aux_sym_10261 : B * A = (N * N : ℤ) • 1 := Matrix.ext fun p q => Int.cast_injective (α := ℚ) (by
    have := congrFun₂ (aux_eq_lem_7136 B A) p q
    rw [a, a', smul_mul_smul_comm, mul_eq_one_comm.1 i] at this
    refine this.trans ?_
    simp only [Matrix.smul_apply, one_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero])
  have aux_sym_2926 := hC x x A B (N * N * (D.n + 1) : ℕ) r r (by rw [aux_sym_8374 a, aux_sym_8374 a', transpose_smul, smul_mul_assoc, mul_smul_comm, aux_sym_4182])
    (by positivity) (by
      rw [aux_sym_10261, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      exact_mod_cast Nat.mul_le_mul_left _ D.n.le_succ)
  have aux_sym_1771 : aux_sym_2902.aux_sym_5562.AuxNs200 (linearMapDef_7 δ) (⌈C⌉₊ * (N * N * (D.n + 1)) + N) := by
    refine ⟨Set.range (A - (N : ℤ) • (1 : aux_sym_5046 D.n ℤ) : aux_sym_5046 D.n ℤ), ?_, fun v => ?_⟩
    · rintro _ ⟨p, rfl⟩ q
      have l : |A p q| ≤ (⌈C⌉₊ * (N * N * (D.n + 1)) : ℕ) := by
        exact_mod_cast (aux_sym_2926 p q).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
      rw [Matrix.sub_apply, Nat.cast_add]
      refine (abs_sub _ _).trans (add_le_add l ?_)
      rw [Matrix.smul_apply, one_apply]
      split_ifs <;> simp
    · rw [aux_iff_lem_1175, ← sub_eq_zero, funext_iff]
      refine (forall_congr' fun p => ?_).trans Set.forall_mem_range.symm
      have : aux_sym_7755 ((A - (N : ℤ) • (1 : aux_sym_5046 D.n ℤ) : aux_sym_5046 D.n ℤ) p) = (N : ℚ) • (δ - 1 : aux_sym_5046 D.n ℚ) p := funext fun q => by
        have : (A p q : ℚ) = N * δ p q := congrFun₂ a p q
        simp only [aux_sym_7755, Matrix.sub_apply, Matrix.smul_apply, Pi.smul_apply, one_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, this,
          Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sub]
      rw [this, dotProduct_smul, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 aux_sym_3759.ne'), dotProduct_comm]
      exact Eq.congr_left (congrFun (show δ *ᵥ v - v = (δ - 1) *ᵥ v by rw [sub_mulVec, one_mulVec]) p)
  obtain ⟨t, p, s⟩ := h₂ x δ _ h m f (h₁ _ _ aux_sym_1771)
  refine ⟨t, p, le_trans ?_ (Int.ofNat_le.2 (hb N))⟩
  beta_reduce
  rw [Nat.cast_mul, Nat.cast_pow _ 2, Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
  generalize (_ + _ + 2 : ℤ) ^ c₂ = Y at s ⊢
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, Int.natCast_natAbs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  rw [mul_left_comm, abs_mul, abs_mul, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (s i) (s j) (abs_nonneg _) ((abs_nonneg _).trans (s i))) (abs_nonneg _)
theorem aux_sym_6069 (re : auxDef_12687) (bs : aux_sym_2902.aux_sym_2288) : auxDef_5841 := fun D _ => by
  obtain ⟨c, PP, c0, aux_sym_3555⟩ := re D
  choose b hb using fun P => aux_sym_27 bs D P c0
  refine ⟨∑ P ∈ PP, b P, fun x δ N h ⟨aux_sym_3759, d, A, B, a, a'⟩ m f => ?_⟩
  obtain ⟨γ, g, P, hP, r⟩ := aux_sym_3555 x m
  have u := aux_sym_2902.aux_sym_4503.aux_decl_416 g
  have u' := aux_sym_2902.aux_sym_4503.aux_decl_416 (inv_mem g)
  have e : ∀ y, aux_sym_4062 (aux_sym_5088 γ * δ * aux_sym_5088 γ⁻¹) *ᵥ y = aux_sym_47 γ (aux_sym_4062 δ *ᵥ aux_sym_47 γ⁻¹ y) := fun y => by
    rw [aux_eq_lem_15563, aux_eq_lem_15563, ← mulVec_mulVec, ← mulVec_mulVec, congrFun (aux_sym_122.aux_eq_lem_9447 γ), congrFun (aux_sym_122.aux_eq_lem_9447 γ⁻¹)]
  have k : ∀ y, aux_sym_47 γ⁻¹ (aux_sym_47 γ y) = y := fun y => by rw [← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324]
  have k' : ∀ y, aux_sym_47 γ (aux_sym_47 γ⁻¹ y) = y := fun y => by rw [← aux_sym_122.aux_sym_10662, mul_inv_cancel, aux_sym_122.aux_sym_324]
  have z : ∀ {A ε}, aux_sym_3395 A = (N : ℚ) • ε → aux_sym_3395 (γ.1 * A * γ⁻¹.1) = (N : ℚ) • (aux_sym_5088 γ * ε * aux_sym_5088 γ⁻¹) := fun q => by
    rw [aux_eq_lem_7136, aux_eq_lem_7136, q, mul_smul_comm, smul_mul_assoc]; rfl
  have i : aux_sym_5088 γ * aux_sym_5088 γ⁻¹ = 1 ∧ aux_sym_5088 γ⁻¹ * aux_sym_5088 γ = 1 := aux_eq_lem_10532 γ
  obtain ⟨t, p, s⟩ := hb P _ (aux_sym_5088 γ * δ * aux_sym_5088 γ⁻¹) (aux_sym_5088 γ * δ⁻¹ * aux_sym_5088 γ⁻¹) N _ _ r (u.2.le ⟨x, m, rfl⟩) ⟨aux_sym_10576.mul (aux_sym_10576.mul (aux_eq_lem_13218 u) h.1) (aux_eq_lem_13218 u'), fun y w =>
    (congrArg (· ∈ D.X) (e y)).mpr (u.2.le ⟨_, h.2 _ (u'.2.le ⟨y, w, rfl⟩), rfl⟩)⟩ (by
      rw [mul_assoc, ← mul_assoc (aux_sym_5088 γ⁻¹), ← mul_assoc (aux_sym_5088 γ⁻¹), i.2, one_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ d.isUnit, i.1])
    aux_sym_3759 (z a) (z a') fun y w => by
      rw [e]
      exact ⟨fun q => (k' y).symm.trans (congrArg _ ((f _ (u'.2.le ⟨y, w, rfl⟩)).1 ((k _).symm.trans (congrArg _ q)))),
        fun q => by rw [q, k]; exact congrArg _ ((f x m).2 rfl)⟩
  refine ⟨γ⁻¹.1 *ᵥ t, ⟨trivial, fun v _ q => ?_⟩, le_of_eq_of_le (congrArg _ ?_) (s.trans (Int.ofNat_le.2
    (Nat.pow_le_pow_right (by omega) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hP))))⟩
  · have := aux_sym_10576.aux_sym_1028 (aux_eq_lem_13218 (R := ℚ) u) v (aux_sym_5088 γ⁻¹ *ᵥ aux_sym_7755 t)
    rw [mulVec_mulVec _ (aux_sym_7426 ℚ γ) (aux_sym_5088 γ⁻¹), show aux_sym_7426 ℚ γ * aux_sym_5088 γ⁻¹ = 1 from i.1, one_mulVec, show aux_sym_5088 γ⁻¹ *ᵥ aux_sym_7755 t = _ from (aux_sym_122.aux_eq_lem_11509 _ t).symm,
      q, mulVec_zero] at this
    have w := p.2 _ trivial this.symm
    rw [← eq_of_matrix_lem_481, show aux_sym_4062 (aux_sym_7426 ℚ γ) *ᵥ aux_sym_8218 v = _ from congrFun (aux_sym_122.aux_eq_lem_9447 γ) _] at w
    exact (k _).symm.trans ((congrArg _ ((aux_sym_10576.aux_sym_1028 (aux_eq_lem_13218 (R := ℝ) u) x (aux_sym_8218 v)).trans w)).trans (mulVec_zero _))
  · conv_rhs => rw [← aux_sym_10576.aux_sym_9261 u'.1 γ.inv_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

end aux_sym_6671.aux_sym_2639.AuxNs955
