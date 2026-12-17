import Proofs.Matrix.MatrixDetSubgroup6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.R
open Matrix Complex aux_sym_6671.L
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9036 aux_sym_1179 toR aux_sym_345 matrixDef_73 aux_sym_2941 aux_sym_2528 aux_lem_18853 aux_lem_15994)
open aux_sym_9078.AuxNs6879 (aux_sym_267)
open W (aux_sym_1830 AuxNs173 aux_sym_4831 aux_sym_1372 aux_sym_816 AuxNs5263 auxDef_194 matrixDef_334)
open aux_sym_10665 (aux_decl_156 aux_sym_6806 aux_sym_364)
open AuxStruct23 (aux_sym_304)
open W (aux_sym_5458)
open aux_sym_9078.aux_sym_7320.T (aux_eq_lem_13430 aux_eq_lem_446)
variable {D : AuxStruct54} {g B : ℕ} {q : ℚ} {l : aux_sym_5046 D.n ℚ} {r : Fin D.n → AuxNs196 g ℚ} {τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g} {x y : aux_sym_3583 D.n ℝ} {B₀ : aux_sym_2504 D.L D.y₀}
  {T : ℝ} {σ : aux_sym_3628 g}

abbrev aux_sym_10120 : Subring ℂ := (integralClosure ℤ ℂ).toSubring
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {P P' : Matrix ι ι ℤ} {H : Matrix ι ι ℂ}
theorem aux_lem_24476 {Q : Matrix ι ι ℝ} (h : Q.PosSemidef) (u v : ι → ℝ) : (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ u ⬝ᵥ Q *ᵥ u * v ⬝ᵥ Q *ᵥ v := by
  have s : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ v := by rw [dotProduct_mulVec, ← mulVec_transpose, show Qᵀ = Q from h.1, dotProduct_comm]
  have := discrim_le_zero (a := u ⬝ᵥ Q *ᵥ u) (b := 2 * u ⬝ᵥ Q *ᵥ v) (c := v ⬝ᵥ Q *ᵥ v) fun t => by
    have := h.dotProduct_mulVec_nonneg (t • u + v)
    simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      s] at this
    linarith
  rw [discrim] at this
  linarith
theorem det_eq_of_matrix_complex_lem_2 (F F' : Matrix ι d ℂ) (K M : Matrix ι ι ℂ) (U U' : Matrix d d ℂ) :
    ((F * U)ᴴ * K * (M * (F' * U'))).det = star U.det * (Fᴴ * K * (M * F')).det * U'.det := by
  rw [← det_conjTranspose, ← det_mul, ← det_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]
theorem aux_eq_lem_2448 (e : P * P' = 1) {M : Matrix ι d ℂ} : aux_sym_10798 P * (aux_sym_10798 P' * M) = M := by
  rw [← Matrix.mul_assoc, ← map_mul, e, map_one, Matrix.one_mul]
theorem aux_sym_3763 (s : aux_sym_10453 T P P' H) (e : P * P' = 1) : ∃ d : ℕ, 0 < d ∧ ∀ T' : ℝ, T ≤ T' → 2 ≤ T' → Fintype.card ι ≤ T' →
    AuxNs643 T' 4 ((2 * d ^ 2 : ℂ) • (aux_sym_10798 P' * complexDef_523 H * aux_sym_10798 P)) ∧ AuxNs643 T' 4 ((2 * d ^ 2 : ℂ) • (aux_sym_10798 P' * complexDef_267 H * aux_sym_10798 P)) := by
  obtain ⟨-, d, d0, d1, d2⟩ := s
  refine ⟨d, d0, fun T' k t c => ?_⟩
  replace d2 : AuxNs643 T' 1 _ := fun i j => W.aux_sym_3091.mono (d2 i j) (by rwa [pow_one, pow_one])
  have e' : aux_sym_10798 P * aux_sym_10798 P' = 1 := by rw [← map_mul, e, map_one]
  have a : ∀ n : ℤ, |(n : ℝ)| ≤ T' ^ 1 → AuxNs643 T' 4 (_ * _ + (n : ℂ) • _) := fun n h i j =>
    aux_sym_1264 t (d2.mul t c d2 i j) (aux_sym_10764 t (aux_lem_237 t (hint n h) (d2 i j)))
  rw [← aux_eq_lem_11307 e', ← aux_eq_lem_10122 e']
  generalize aux_sym_10798 P' * H * aux_sym_10798 P = X at a
  constructor
  · convert a (-d) (by simpa using d1.trans k) using 1
    rw [complexDef_523]; push_cast; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)
  · convert a d (by simpa using d1.trans k) using 1
    rw [complexDef_267]; push_cast; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)
theorem aux_sym_7649 {F : Matrix ι d ℂ} {L : Matrix d ι ℂ} (h : (L * F).det ≠ 0) (p : complexDef_523 H = F * ((L * F)⁻¹ * L)) (s : aux_sym_10453 T P P' H) (e : P * P' = 1) :
    ∃ U : Matrix d d ℂ, U.det ≠ 0 ∧ aux_sym_10343 aux_decl_411.toSubring (F * U) ∧ ∀ T' : ℝ, T ≤ T' → 2 ≤ T' → Fintype.card ι ≤ T' →
      AuxNs643 T' 4 (aux_sym_10798 P' * (F * U)) := by
  obtain ⟨d, d0, k⟩ := aux_sym_3763 s e
  obtain ⟨I, hI⟩ := aux_sym_3327 (L := L * aux_sym_10798 P) (F := aux_sym_10798 P' * F) (by rwa [Matrix.mul_assoc, aux_eq_lem_2448 e])
  have a : F * ((2 * d ^ 2 : ℂ) • ((L * F)⁻¹ * (L * aux_sym_10798 P).submatrix id I)) = (2 * d ^ 2 : ℂ) • (complexDef_523 H * aux_sym_10798 P).submatrix id I := by
    rw [Matrix.mul_smul, p, Matrix.mul_assoc, Matrix.mul_assoc]; rfl
  refine ⟨(2 * d ^ 2 : ℂ) • ((L * F)⁻¹ * (L * aux_sym_10798 P).submatrix id I), by simp [hI, h, d0.ne'], ?_, fun T' aux_sym_5336 aux_sym_5555 aux_sym_3657 i j => ?_⟩ <;> rw [a]
  · exact fun i j => mul_mem (mul_mem (ofNat_mem _ 2) (pow_mem (natCast_mem _ d) 2)) ((of_matrix_complex_lem_47 s.1).mul (of_matrix_subring_lem _ P) _ _)
  rw [Matrix.mul_smul]
  exact (Matrix.mul_assoc (aux_sym_10798 P') (complexDef_523 H) (aux_sym_10798 P) ▸ (k T' aux_sym_5336 aux_sym_5555 aux_sym_3657).1 :) i (I j)
theorem AuxNs643.aux_sym_10120 {k : ℕ} {G : Matrix ι d ℂ} (h : AuxNs643 T k (aux_sym_10798 P' * G)) (e : P * P' = 1) : aux_sym_10343 aux_sym_10120 G :=
  aux_eq_lem_2448 (M := G) e ▸ (of_matrix_subring_lem _ P).mul fun i j => (h i j).1
theorem aux_sym_352 {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {G : Matrix ι (Fin e) ℂ}
    (h : AuxNs643 T 4 (aux_sym_10798 P' * G)) {M : Matrix (Fin e) ι ℂ} (m : AuxNs643 T 6 (M * aux_sym_10798 P)) : aux_sym_1830 (T ^ 10) (M * G).det := by
  rw [← aux_eq_lem_2448 (M := G) p, ← Matrix.mul_assoc]
  exact (m.mul t c (h.up t)).det t c'
theorem aux_sym_10594 {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {G : Matrix ι (Fin e) ℂ}
    (h : AuxNs643 T 4 (aux_sym_10798 P' * G)) {K : Matrix ι ι ℤ} (k : ∀ i j, |((Pᵀ * (K * P)) i j : ℝ)| ≤ T ^ 1) : aux_sym_1830 (T ^ 19) (Gᴴ * aux_sym_10798 K * G).det :=
  aux_sym_10764 t (aux_sym_352 t c c' p h (by
    convert h.aux_sym_1771.mul t c (AuxNs643.up t (M := aux_sym_10798 (Pᵀ * (K * P))) fun i j => hint _ (k i j)) using 1
    rw [map_mul, map_mul, ← Matrix.mul_assoc, aux_sym_9078.AuxNs6879.eq_of_matrix_lem_410, ← eq_of_matrix_lem_224, ← conjTranspose_mul, aux_eq_lem_2448 p, Matrix.mul_assoc]))
end
theorem complex_eq_lem_539 : aux_sym_10798 (aux_sym_9261 D.L ℤ) = aux_sym_9261 D.L ℂ := rfl
theorem aux_decl_228 (h : σ ∈ aux_sym_5808 g) (δ : aux_sym_9078.aux_sym_5458 g) (b : ∀ i j, |aux_sym_822 (aux_sym_9078.aux_sym_47 δ.1 σ) i j| ≤ T) (i : aux_sym_6975 g) :
    |(matrixDef_73 δ⁻¹.1)ᵀ i ⬝ᵥ (J (Fin g) ℝ * aux_sym_822 σ) *ᵥ (matrixDef_73 δ⁻¹.1)ᵀ i| ≤ T ∧ ∀ s, |s ⬝ᵥ (J (Fin g) ℝ * aux_sym_822 σ) *ᵥ s| ≤ T →
      |s ⬝ᵥ J (Fin g) ℝ *ᵥ (matrixDef_73 δ⁻¹.1)ᵀ i| ≤ T := by
  obtain ⟨aux_sym_7167, aux_sym_4350, aux_sym_725, -⟩ := (aux_lem_18853 g).1 σ h
  replace aux_sym_4350 : _ = _ := aux_sym_4350
  have e := congrArg matrixDef_73 (SymplecticGroup.mem_iff'.1 δ⁻¹.2)
  rw [aux_eq_lem_13430, aux_eq_lem_13430, show matrixDef_73 (J (Fin g) ℤ) = J (Fin g) ℝ from Matrix.map_J _ (Int.castRingHom ℝ)] at e
  have a : |(matrixDef_73 δ⁻¹.1)ᵀ i ⬝ᵥ (J (Fin g) ℝ * aux_sym_822 σ) *ᵥ (matrixDef_73 δ⁻¹.1)ᵀ i| ≤ T := by
    change |(matrixDef_73 δ⁻¹.1ᵀ * (J (Fin g) ℝ * aux_sym_822 σ * matrixDef_73 δ⁻¹.1)) i i| ≤ T
    rw [show matrixDef_73 δ⁻¹.1ᵀ * (J (Fin g) ℝ * aux_sym_822 σ * matrixDef_73 δ⁻¹.1) = J (Fin g) ℝ * aux_sym_822 (aux_sym_9078.aux_sym_47 δ.1 σ) by
      rw [aux_sym_9078.aux_sym_7320.T.aux_eq_lem_16387 aux_lem_15994 δ h]
      linear_combination (norm := noncomm_ring) (e * matrixDef_73 δ.1 - matrixDef_73 δ⁻¹.1ᵀ * J (Fin g) ℝ * aux_eq_lem_446 δ) * aux_sym_822 σ * matrixDef_73 δ⁻¹.1]
    rcases i with i | i <;> simpa [J, mul_apply, one_apply] using b _ _
  refine ⟨a, fun s k => abs_le_of_sq_le_sq ?_ ((abs_nonneg _).trans a)⟩
  have := aux_lem_24476 aux_sym_725.posSemidef s (aux_sym_822 σ *ᵥ (matrixDef_73 δ⁻¹.1)ᵀ i)
  rw [mulVec_mulVec, ← vecMul_transpose (aux_sym_822 σ), ← dotProduct_mulVec, mulVec_mulVec, aux_sym_9078.aux_sym_9137, neg_mul, mul_assoc, aux_sym_7167, mul_neg_one, neg_neg,
    eq_neg_of_add_eq_zero_left aux_sym_4350, neg_mulVec, neg_mulVec, dotProduct_neg, dotProduct_neg, neg_mul_neg] at this
  exact this.trans ((le_abs_self _).trans ((abs_mul _ _).trans_le ((mul_le_mul k a (abs_nonneg _) ((abs_nonneg _).trans a)).trans_eq
    (sq T).symm)))
theorem aux_ne_zero_lem_390 (σ : aux_sym_3628 g) (δ : aux_sym_9078.aux_sym_5458 g) : ∃ I, aux_sym_6886 σ (δ⁻¹.1.submatrix id I) ≠ 0 :=
  aux_sym_3327 (L := aux_sym_9036 σ * aux_sym_10798 δ⁻¹.1) (F := aux_sym_10798 δ.1 * fromRows (1 : aux_sym_3628 g) (0 : aux_sym_3628 g)) (by
    rw [Matrix.mul_assoc, aux_eq_lem_2448 (aux_sym_9078.aux_sym_7320.T.aux_lem_84 δ), aux_sym_9036, fromCols_mul_fromRows]; simp)
theorem aux_sym_5993 (h : aux_sym_8690 D l r τ B q) {m V R} (z : aux_sym_9732 l r m V R) (hx : x ∈ aux_sym_4831 D (aux_sym_1372 l)) {P δ} (k : aux_sym_5356 D τ x T P δ)
    (s : aux_sym_10453 T P.1 P⁻¹.1 (aux_decl_427 D.L (aux_sym_135 x))) (t : 2 ≤ T) (t1 : D.n ≤ T) (t2 : m ≤ T) (aux_sym_9222 : B + q ≤ T) : ∃ Ξ : aux_sym_5046 D.n ℂ,
      (∀ ξ, (aux_decl_322 l *ᵥ ξ = ξ ∧ D.pm x *ᵥ ξ = ξ) ↔ ∃ a, Ξ *ᵥ a = ξ) ∧ (∀ a : aux_sym_3583 D.n ℕ, aux_sym_10343 aux_sym_10120 (D.e2 (Ξ *ᵥ fun i => a i))) ∧
      ∀ i, AuxNs643 T 8 (aux_sym_10798 δ.1 * aux_sym_9299 r (Ξᵀ i) * aux_sym_10798 δ⁻¹.1) := by
  obtain ⟨d, d0, a⟩ := aux_sym_3763 s P.mul_inv
  replace a := (a T le_rfl t (by simpa using t1)).2
  have e : aux_sym_10798 V * (aux_sym_10798 P.1 * ((2 * d ^ 2 : ℂ) • (aux_sym_10798 P⁻¹.1 * complexDef_267 (aux_decl_427 D.L (aux_sym_135 x)) * aux_sym_10798 P.1))) =
      (2 * d ^ 2 * m : ℂ) • ((1 + aux_decl_322 l) * D.pm x * aux_sym_10798 P.1) := by
    rw [mul_smul_comm, mul_assoc, aux_eq_lem_2448 P.mul_inv, ← aux_eq_lem_16556, ← aux_sym_9078.AuxNs6879.aux_eq_lem_13068 V, show aux_sym_9078.AuxNs6879.aux_sym_1372 V = _ from z.hV, Nat.cast_smul_eq_nsmul,
      map_nsmul, map_add, map_one, ← Nat.cast_smul_eq_nsmul ℂ, smul_mul_smul_comm, mul_comm (m : ℂ), mul_assoc (1 + aux_decl_322 l)]
    rfl
  generalize (2 * d ^ 2 : ℂ) • (aux_sym_10798 P⁻¹.1 * complexDef_267 (aux_decl_427 D.L (aux_sym_135 x)) * aux_sym_10798 P.1) = Y at a e
  have c := (aux_lem_153 h).pm (m := D.mem) (m' := D.mem) x
  have aux_sym_1247 := (aux_lem_153 h).aux_sym_4538
  have aux_sym_4725 := aux_eq_lem_10668 (aux_sym_10142 hx.1)
  rw [hx.2, A.Is.aux_lem_11961] at c
  refine ⟨(2 * m : ℂ) • (aux_sym_10798 V * (aux_sym_10798 P.1 * Y)), fun ξ => ⟨fun ⟨f1, f2⟩ => ⟨(2 * m * (2 * d ^ 2 * m) * 2 : ℂ)⁻¹ • aux_sym_10798 P⁻¹.1 *ᵥ ξ, ?_⟩, ?_⟩,
    fun a' => ?_, fun i => ?_⟩
  · rw [e, smul_smul, smul_mulVec, mulVec_smul, mulVec_mulVec, mul_assoc _ (aux_sym_10798 P.1), ← map_mul, P.mul_inv, map_one, mul_one,
      ← mulVec_mulVec, f2, add_mulVec, one_mulVec, f1, ← two_smul ℂ, smul_comm, smul_smul _ (2 : ℂ), inv_smul_smul₀]
    simp [d0.ne', z.m0.ne']
  · rintro ⟨a, rfl⟩
    rw [e, smul_smul, mulVec_mulVec, mulVec_mulVec, mul_smul_comm, mul_smul_comm]
    constructor <;> congr 2
    · linear_combination (norm := noncomm_ring) aux_sym_1247 * D.pm x * aux_sym_10798 P.1
    · linear_combination (norm := noncomm_ring) (aux_sym_4725 + c * aux_decl_322 l * D.pm x + aux_decl_322 l * D.pm x * aux_sym_1247 * D.pm x + aux_decl_322 l * aux_sym_4725) * aux_sym_10798 P.1
  · have aux_sym_2778 : aux_sym_10343 aux_sym_10120 (ad D.L ℂ (((m : ℂ) • (aux_sym_10798 V * (aux_sym_10798 P.1 * Y))) *ᵥ fun i => a' i)) := fun i j => by
      rw [ad, Matrix.sum_apply]
      refine sum_mem fun k _ => mul_mem ?_ (intCast_mem _ _)
      rw [mulVec, dotProduct]
      exact sum_mem fun s _ => mul_mem (mul_mem (natCast_mem _ m) ((of_matrix_subring_lem aux_sym_10120 V).mul ((of_matrix_subring_lem _ P.1).mul
        fun i j => (a i j).1) k s)) (natCast_mem _ _)
    rw [mul_smul, smul_mulVec, AuxStruct54.e2, aux_sym_8511]
    generalize ad D.L ℂ _ = X at aux_sym_2778
    rw [show 1 + (2 : ℂ) • X + (2 : ℂ)⁻¹ • ((2 : ℂ) • X) ^ 2 = aux_sym_10798 1 + (X + X) + (X * X + X * X) by rw [map_one]; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)]
    exact fun i j => add_mem (add_mem (of_matrix_subring_lem _ 1 i j) (add_mem (aux_sym_2778 i j) (aux_sym_2778 i j))) (add_mem (aux_sym_2778.mul aux_sym_2778 i j) (aux_sym_2778.mul aux_sym_2778 i j))
  · have y2 : aux_sym_10798 δ.1 * aux_sym_9299 r (((2 * m : ℂ) • (aux_sym_10798 V * (aux_sym_10798 P.1 * Y)))ᵀ i) * aux_sym_10798 δ⁻¹.1 =
        ∑ j, (2 * Y j i) • aux_sym_10798 (δ.1 * aux_sym_8374 R (V *ᵥ P.1ᵀ j) * δ⁻¹.1) := by
      rw [show ((2 * m : ℂ) • (aux_sym_10798 V * (aux_sym_10798 P.1 * Y)))ᵀ i = ∑ j, (2 * Y j i) • aux_sym_135 ((m : ℝ) • aux_sym_3459 (V *ᵥ P.1ᵀ j)) from funext fun s => by
        rw [← mul_assoc, ← map_mul, transpose_apply, Matrix.smul_apply, mul_apply, Finset.smul_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by
          rw [aux_sym_9078.AuxNs6879.eq_of_matrix_lem_860, show (V * P.1) s j = (V *ᵥ P.1ᵀ j) s from rfl]
          simp only [aux_sym_135, aux_sym_3459, aux_sym_8218, aux_sym_7755, Pi.smul_apply, smul_eq_mul]
          push_cast
          ring,
        map_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, ← aux_eq_lem_2764, map_smul, ← z.hR, map_mul, map_mul, mul_smul_comm, smul_mul_assoc, ← aux_sym_9078.AuxNs6879.aux_eq_lem_13068 (aux_sym_8374 _ _)]; rfl
    intro u v
    rw [y2, Matrix.sum_apply]
    refine aux_sym_10764 t (aux_decl_294 t (by simpa using t1) fun j =>
      aux_lem_237 t (aux_lem_237 t (aux_sym_10764 t (hint (k := 1) 2 (by simpa using t))) (a j i)) (hint _ (aux_le_lem_7554 t ?_)))
    obtain ⟨f1, f2⟩ := z.aux_sym_35 h hx (P.1ᵀ j)
    obtain ⟨aux_sym_2616, aux_sym_9157⟩ := z.aux_sym_225 h hx f1
    have := k.hA _ aux_sym_2616 u v
    have n0 := aux_le_lem_5219 hx.1 (aux_sym_3459 (P.1ᵀ j))
    have n1 := aux_le_lem_5219 hx.1 (aux_sym_3459 (V *ᵥ P.1ᵀ j))
    rw [← aux_eq_lem_13430, ← aux_eq_lem_13430] at this
    refine this.trans (le_trans ?_ (aux_sym_5684 t (k := 9) (by omega)))
    calc _ ≤ T * (T * (T ^ 2 * (T ^ 2 * (T ^ 2 * T)))) := by
          gcongr
          refine aux_sym_9157.trans ?_
          gcongr
          refine f2.trans ?_
          gcongr
          exacts [by nlinarith, k.hP j]
      _ = _ := by ring

theorem aux_sym_8693 (k : aux_sym_8323) (aux_sym_3555 : aux_sym_9078.auxDef_12687) : auxDef_7844 := fun nu aux_sym_4711 aux_sym_7392 aux_sym_5344 aux_sym_3546 sp _ p b n g q => by
  obtain ⟨c₁, sc⟩ := aux_sym_6591 aux_sym_3555 nu aux_sym_4711 aux_sym_7392 sp n g q
  obtain ⟨c₂, st⟩ := aux_sym_5615 aux_sym_5344 aux_sym_3546 n g q
  obtain ⟨_, -, nu⟩ := nu n
  obtain ⟨c, e1, e2, aux_sym_7858⟩ : ∃ c, (c₂ + 1 + 1) * c₁ ≤ c ∧ c₁ ≤ c ∧ n + (g + g) + p + b + (g + g) ^ g + 23 ≤ c :=
    ⟨_, Nat.le_add_right _ (c₁ + (n + (g + g) + p + b + (g + g) ^ g + 23)), by omega, by omega⟩
  refine ⟨c, fun D l r τ B n1 s1 aux_sym_5336 h 𝒥 B₀ hB ⟨⟨a, _⟩, ⟨C, C0, e⟩, _⟩ => ?_⟩
  obtain e | ⟨x, hx⟩ := (aux_sym_4831 D (aux_sym_1372 l)).eq_empty_or_nonempty
  · exact ⟨1, one_ne_zero, fun T y f s => (e.le ⟨s.1.1, f⟩).elim⟩
  obtain ⟨C, P⟩ := exists_of_det_norm_lem h hB k a C0 e
  obtain ⟨x, hx, Z, aux_sym_10725, aux_sym_10903⟩ := st D l r τ B n1 s1 aux_sym_5336 h x hx
  obtain ⟨m, V, R, z, sc⟩ := sc D l r τ B n1 s1 aux_sym_5336 h
  have g2 := fun y hy => aux_lem_28021 (aux_sym_2528 (τ y)) (τ y) ▸ det_ne_zero_lem_6 (aux_sym_178 h hy)
  obtain ⟨P', δ', k', s1', s2'⟩ := (sc Z _ le_rfl).2 x hx aux_sym_10903
  obtain ⟨U', h_step_26982, h_step_10051, h_step_19389⟩ := aux_sym_7649 (det_complex_ne_zero_lem_4 hB hx.1).1 ((aux_eq_lem_15987 D x).symm.trans (det_complex_ne_zero_lem_4 hB hx.1).2) s1' P'.mul_inv
  obtain ⟨W', h_step_31896, h_step_32168, h_step_39082⟩ := aux_sym_7649 (g2 x hx) (aux_eq_lem_10098 (aux_sym_178 h hx)) s2' (aux_sym_9078.aux_sym_7320.T.aux_lem_84 δ')
  have c0 : ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), ∀ {u w : ℂ}, u ≠ 0 → w ≠ 0 → 𝒥 y * w ^ b / u ^ p ≠ 0 := fun y hy u w u0 aux_sym_6643 => by
    simp [(P.2 y hy).1, u0, aux_sym_6643]
  refine ⟨(𝒥 x * W'.det ^ b / U'.det ^ p)⁻¹, inv_ne_zero (c0 x hx h_step_26982 h_step_31896), fun T₀ y f s T₁ l1 => ?_⟩
  have hy : y ∈ aux_sym_4831 D (aux_sym_1372 l) := ⟨s.1.1, f⟩
  have aux_sym_1247 : ((B : ℝ) + Z + 2) ^ c₁ ≤ T₁ := by
    have := Nat.le_self_pow (Nat.add_one_ne_zero c₂) (B + 2)
    have := Nat.pow_le_pow_left (show B + Z + 2 ≤ (B + 2) ^ (c₂ + 1 + 1) by
      have := aux_sym_10725.trans (Nat.pow_le_pow_right (by omega) (c₂.le_add_right 1)); rw [pow_succ, mul_add]; omega) c₁
    exact_mod_cast this.trans ((pow_mul _ _ _).ge.trans ((Nat.pow_le_pow_left (by omega) _).trans
      ((Nat.pow_le_pow_right (by omega) e1).trans l1)))
  have aux_sym_2187 : ∀ k : ℕ, k ≤ c → (k : ℝ) ≤ T₁ := fun k l => Nat.cast_le.2 (l.trans (Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left (by omega) c).trans l1)))
  obtain ⟨⟨t, t2, aux_sym_9222⟩, sc⟩ := sc T₀ T₁ (by exact_mod_cast (Nat.pow_le_pow_right (by omega) e2).trans l1)
  obtain ⟨P₁, δ, k₁, s1, s2⟩ := sc y hy s
  obtain ⟨U, u0, u1, aux_sym_8753⟩ := aux_sym_7649 (det_complex_ne_zero_lem_4 hB hy.1).1 ((aux_eq_lem_15987 D y).symm.trans (det_complex_ne_zero_lem_4 hB hy.1).2) s1 P₁.mul_inv
  obtain ⟨W, aux_sym_6643, aux_sym_3055, aux_sym_2416⟩ := aux_sym_7649 (g2 y hy) (aux_eq_lem_10098 (aux_sym_178 h hy)) s2 (aux_sym_9078.aux_sym_7320.T.aux_lem_84 δ)
  have d1 := aux_sym_2187 (Fintype.card (Fin D.n)) (by simp; omega)
  have d2 := aux_sym_2187 (Fintype.card (aux_sym_6975 g)) (by simp; omega)
  have d3 := aux_sym_2187 (aux_sym_3558 D.L D.y₀) ((Nat.div_le_self _ _).trans ((rank_le_width _).trans (by omega)))
  have aux_sym_5663 := aux_sym_2187 g (by omega)
  replace aux_sym_8753 := aux_sym_8753 _ le_rfl t d1
  replace h_step_19389 := h_step_19389 _ aux_sym_1247 t d1
  replace aux_sym_2416 := aux_sym_2416 _ le_rfl t d2
  replace h_step_39082 := h_step_39082 _ aux_sym_1247 t d2
  replace k' := k'.mono (by positivity) aux_sym_1247
  obtain ⟨Ξ, x1, aux_sym_9368, aux_sym_9616⟩ := aux_sym_5993 h z hx k' ⟨s1'.1, s1'.2.imp fun d ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ => ⟨aux_sym_8407, aux_sym_6691.trans aux_sym_1247, fun i j =>
    aux_sym_6671.W.aux_sym_3091.mono (aux_sym_5404 i j) (by rwa [pow_one, pow_one])⟩⟩ t (aux_sym_2187 _ (by omega)) t2 aux_sym_9222
  have aux_sym_6909 : ∀ x ∈ aux_sym_4831 D (aux_sym_1372 l), ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), ∀ ξ, aux_decl_322 l *ᵥ ξ = ξ ∧ D.pm x *ᵥ ξ = ξ → ∀ (U : aux_sym_5046 (aux_sym_3558 D.L D.y₀) ℂ) (W : aux_sym_3628 g)
      (U' : aux_sym_5046 (aux_sym_3558 D.L D.y₀) ℂ) (W' : aux_sym_3628 g), U.det ≠ 0 → U'.det ≠ 0 → 𝒥 x * W'.det ^ b / U'.det ^ p * star (𝒥 y * W.det ^ b / U.det ^ p) *
        ((aux_sym_304 D B₀ y * U)ᴴ * aux_sym_10798 (aux_sym_9261 D.L ℤ) * (D.e2 ξ * (aux_sym_304 D B₀ x * U'))).det ^ p =
      C * ((aux_sym_1179 (τ y) * W)ᴴ * aux_sym_10798 (J (Fin g) ℤ) * ((1 + aux_sym_9299 r ξ) * (aux_sym_1179 (τ x) * W'))).det ^ b := fun x hx y hy ξ f U W U' W' u u' => by
    have := star_ne_zero.2 u
    rw [det_eq_of_matrix_complex_lem_2, det_eq_of_matrix_complex_lem_2, complex_eq_lem_232, complex_eq_lem_539, (aux_sym_2376 (aux_sym_178 h hy).1).1, star_div₀, star_mul', star_pow, star_pow, mul_pow, mul_pow]
    field_simp
    linear_combination W'.det ^ b * star W.det ^ b * P.ext h hB hx hy f.1 f.2
  have e0 : D.e2 0 = 1 := by simp [AuxStruct54.e2, aux_eq_zero_lem_1359]
  have p0 := fun y hy => aux_sym_6909 y hy y hy 0 ⟨mulVec_zero _, mulVec_zero _⟩
  simp only [e0, map_zero, add_zero, Matrix.one_mul] at p0
  have aux_sym_6466 : ∀ {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {G G' : Matrix ι d ℂ} (K : Matrix ι ι ℤ), aux_sym_10343 aux_decl_411.toSubring G →
    aux_sym_10343 aux_decl_411.toSubring G' → (Gᴴ * aux_sym_10798 K * G').det ∈ aux_decl_411 := fun K a b => aux_sym_10343.det ((aux_sym_10343.mul (fun i j => mem_of_complex_lem_165 (a j i)) (of_matrix_subring_lem _ K)).mul b)
  have aux_sym_6887 : ∀ {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {F F' : Matrix ι d ℂ} {K : Matrix ι ι ℂ} {U U' : Matrix d d ℂ},
      (Fᴴ * K * F').det ≠ 0 → U.det ≠ 0 → U'.det ≠ 0 → ((F * U)ᴴ * K * (F' * U')).det ≠ 0 := fun {_ _ _ _ _ _ F F' K U U'} a b c => by
    have := det_eq_of_matrix_complex_lem_2 F F' K 1 U U'
    rw [Matrix.one_mul, Matrix.one_mul] at this
    exact this ▸ mul_ne_zero (mul_ne_zero (star_ne_zero.2 b) a) c
  have aux_sym_3546 : ∀ x ∈ aux_sym_4831 D (aux_sym_1372 l), ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), ((aux_sym_1179 (τ y))ᴴ * aux_sym_10798 (J (Fin g) ℤ) * aux_sym_1179 (τ x)).det ≠ 0 := fun x hx y hy => by
    rw [complex_eq_lem_232, (aux_sym_2376 (aux_sym_178 h hy).1).1, aux_lem_28021]; exact det_ne_zero_lem_38 h hx hy
  have aux_sym_1352 : ∀ y ∈ D.X, ∀ u v, aux_sym_8639 D y (aux_sym_3459 u) ≤ T₁ → aux_sym_8639 D y (aux_sym_3459 v) ≤ T₁ → |((u ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ v : ℤ) : ℝ)| ≤ T₁ ^ 1 := fun y hy u v a b =>
    aux_le_lem_7554 t ((aux_eq_lem_11333 u v ▸ ((nu D n1 y hy y hy).2.2.2.2.2.2.2 _ _).2 :).trans (aux_le_lem_395 t (a.trans_eq (pow_one _).symm)
      (b.trans_eq (pow_one _).symm) (aux_le_lem_5219 hy _)))
  have aux_sym_6384 : ∀ δ : aux_sym_9078.aux_sym_5458 g, ∀ i j, |((δ.1ᵀ * (J (Fin g) ℤ * δ.1)) i j : ℝ)| ≤ T₁ ^ 1 := fun δ i j => by
    rw [← mul_assoc, SymplecticGroup.mem_iff'.1 δ.2, pow_one]
    refine le_trans ?_ (one_le_two.trans t)
    rcases i with i | i <;> rcases j with j | j <;> simp [J, one_apply] <;> split_ifs <;> simp
  have aux_sym_10896 : ∀ a, aux_sym_10798 δ'.1 * (aux_sym_1179 (τ x) * W') + ∑ k, a k • (aux_sym_10798 δ'.1 * aux_sym_9299 r (Ξᵀ k) * aux_sym_10798 δ'⁻¹.1 * (aux_sym_10798 δ'.1 * (aux_sym_1179 (τ x) * W'))) =
      aux_sym_10798 δ'.1 * ((1 + aux_sym_9299 r (Ξ *ᵥ a)) * (aux_sym_1179 (τ x) * W')) := fun a => by
    rw [show Ξ *ᵥ a = ∑ k, a k • Ξᵀ k from funext fun i => by simp [mulVec, dotProduct, mul_comm], map_sum, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_add, Matrix.sum_mul, Matrix.mul_sum]
    simp only [Matrix.mul_assoc, aux_eq_lem_2448 (aux_sym_9078.aux_sym_7320.T.aux_lem_84 δ'), map_smul, Matrix.smul_mul, Matrix.mul_smul]
  obtain ⟨d, d0, aux_sym_6133, aux_sym_7310⟩ := AuxNs209 t (aux_sym_2187 _ (by simp; omega)) (k := 15) (x := aux_sym_877 (aux_sym_10798 δ'.1 * (aux_sym_1179 (τ y) * W)))
    (v := fun a : Fin D.n → Fin (Fintype.card (Fin g) + 1) => aux_sym_877 (aux_sym_10798 δ'.1 * ((1 + aux_sym_9299 r (Ξ *ᵥ fun i => (a i : ℕ))) * (aux_sym_1179 (τ x) * W'))))
    (fun a I => AuxNs643.det t aux_sym_5663 fun i j => by
      rw [← aux_sym_10896, submatrix_apply, Matrix.add_apply, Matrix.sum_apply]
      exact aux_sym_1264 t (aux_sym_10764 t (h_step_39082 _ _)) (aux_decl_294 t d1 fun k => aux_lem_237 t (aux_sym_10764 t (hint (k := 1) (a k : ℕ) (by
        simpa using aux_sym_2187 (a k) (by have := (a k).2; simp at this; omega)))) ((aux_sym_9616 k).mul t d2 (h_step_39082.up t) _ _))) (by
      obtain ⟨a, ha⟩ := (x1 _).1 (aux_sym_56 h hy hx)
      obtain ⟨Y, aux_sym_2778, y2⟩ := aux_sym_8472 h hy hx
      have aux_sym_3129 : (Y * W').det ≠ 0 := det_mul Y W' ▸ mul_ne_zero (right_ne_zero_of_mul (by rw [← det_mul, y2]; exact det_ne_zero_lem_6 (aux_sym_178 h hx))) h_step_31896
      rw [← mul_nonsing_inv_cancel_left _ W aux_sym_3129.isUnit, ← Matrix.mul_assoc (aux_sym_1179 _), ← Matrix.mul_assoc (aux_sym_1179 _), ← aux_sym_2778, ← ha,
        Matrix.mul_assoc (1 + _), ← Matrix.mul_assoc (aux_sym_10798 _), det_eq_of_matrix_complex_lem_20]
      simp only [← aux_sym_10896]
      exact Submodule.smul_mem _ _ (aux_sym_7090 _ _ _))
    fun I => aux_sym_10343.det (S := aux_sym_10120) fun i j => (of_matrix_subring_lem _ _).mul (aux_sym_2416.aux_sym_10120 (aux_sym_9078.aux_sym_7320.T.aux_lem_84 δ)) _ _
  obtain ⟨E, aux_sym_5432, aux_sym_10280, E2⟩ := aux_sym_177 t (aux_sym_2187 p (by omega)) (aux_sym_2187 b (by omega)) (0 : Fin D.n → Fin (Fintype.card (Fin g) + 1))
    (c0 y hy u0 aux_sym_6643) (c0 x hx h_step_26982 h_step_31896)
    ⟨aux_sym_10594 t d1 d3 P₁.mul_inv aux_sym_8753 fun i j => aux_sym_1352 y hy.1 _ _ (k₁.hP i) (k₁.hP j), aux_sym_6887 (det_complex_ne_zero_lem_4 hB hy.1).1 u0 u0, aux_sym_6466 _ u1 u1⟩
    ⟨aux_sym_10594 t d2 aux_sym_5663 (aux_sym_9078.aux_sym_7320.T.aux_lem_84 δ) aux_sym_2416 (aux_sym_6384 _), aux_sym_6466 _ aux_sym_3055 aux_sym_3055⟩
    (aux_sym_10594 t d1 d3 P'.mul_inv h_step_19389 fun i j => aux_sym_1352 x hx.1 _ _ (k'.hP i) (k'.hP j))
    ⟨aux_sym_10594 t d2 aux_sym_5663 (aux_sym_9078.aux_sym_7320.T.aux_lem_84 δ') h_step_39082 (aux_sym_6384 _), aux_sym_6887 (aux_sym_3546 x hx x hx) h_step_31896 h_step_31896⟩ ⟨aux_sym_6133, d0⟩ (p0 y hy U W U W u0 u0) (p0 x hx U' W' U' W' h_step_26982 h_step_26982)
    (fun a => ⟨aux_sym_6909 x hx y hy (Ξ *ᵥ fun i => (a i : ℕ)) ((x1 _).2 ⟨_, rfl⟩) U W U' W' u0 h_step_26982, aux_sym_10343.det (S := aux_sym_10120) ((aux_sym_10343.mul (fun i j =>
      IsIntegral.map (starRingEnd ℂ).toIntAlgHom (aux_sym_8753.aux_sym_10120 P₁.mul_inv j i)) (of_matrix_subring_lem _ _)).mul ((aux_sym_9368 _).mul (h_step_19389.aux_sym_10120 P'.mul_inv)))⟩) (by
      simp only [Pi.zero_apply, Fin.val_zero, Nat.cast_zero, ← Pi.zero_def, mulVec_zero, e0, map_zero, add_zero, Matrix.one_mul]
      exact ⟨aux_sym_6466 _ u1 h_step_10051, aux_sym_6466 _ aux_sym_3055 h_step_32168, aux_sym_6887 (aux_sym_3546 x hx y hy) aux_sym_6643 h_step_31896⟩) fun s hs => by
      have := aux_sym_7310 (s • fun I => ∏ j, ((aux_sym_1179 (τ y) * W)ᴴ * aux_sym_10798 (J (Fin g) ℤ) * aux_sym_10798 δ'⁻¹.1) j (I j))
      simp only [smul_dotProduct, ← det_prod_eq_of_matrix_lem_7, Matrix.mul_assoc _ (aux_sym_10798 δ'⁻¹.1), aux_eq_lem_2448 (aux_sym_9078.aux_sym_7320.T.aux_lem_84 δ'), smul_eq_mul] at this
      exact mul_left_comm d s _ ▸ this hs
  obtain ⟨I, hI⟩ := aux_ne_zero_lem_390 (τ y) δ
  have fin : (T₁ : ℝ) ^ 23 ≤ (T₁ + 2) ^ c := (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (aux_sym_5684 (by linarith) (by omega))
  refine ⟨Function.ne_iff.2 ⟨.inr ⟨_, fun j => (aux_decl_228 (aux_sym_178 h hy) δ k₁.aux_sym_5952 (I j)).1⟩, pow_ne_zero b hI⟩, E * W.det ^ b,
    mul_ne_zero aux_sym_5432 (pow_ne_zero _ aux_sym_6643), ?_⟩
  rintro (S | S) <;> refine aux_sym_6671.W.aux_sym_3091.mono ?_ fin
  · convert aux_lem_237 t E2 (aux_sym_10764 t (aux_sym_5406 t (aux_sym_2187 p (by omega)) (aux_sym_352 t d1 d3 P₁.mul_inv aux_sym_8753 (M := (S.1.map (Int.cast : ℤ → ℂ))ᵀ * aux_sym_9261 D.L ℂ)
      fun i j => aux_sym_10764 t (k := 1) ?_))) using 1
    · rw [Sum.elim_inl, aux_sym_8905, ← Matrix.mul_assoc, det_mul _ U, mul_pow]
      field_simp
    · convert hint _ (aux_sym_1352 y hy.1 _ _ (S.2 i) (k₁.hP j)) using 1
      rw [Matrix.mul_assoc]
      simp [mul_apply, dotProduct, mulVec, aux_sym_9261, aux_sym_9078.AuxNs6879.eq_of_matrix_lem_860]
  · convert aux_lem_237 t aux_sym_10280 (aux_sym_10764 t (aux_sym_5406 t (aux_sym_2187 b (by omega)) (aux_sym_352 t d2 aux_sym_5663 (aux_sym_9078.aux_sym_7320.T.aux_lem_84 δ) aux_sym_2416
      (M := (S.1.map (Int.cast : ℤ → ℂ))ᵀ * (J (Fin g) ℂ)ᵀ) fun i j => aux_sym_10764 t (k := 1) ?_))) using 1
    · rw [Sum.elim_inr, aux_sym_6886, ← Matrix.mul_assoc, det_mul _ W, ← (aux_sym_2376 (aux_sym_178 h hy).1).2, ← det_transpose (_ * _ * _), transpose_mul,
        transpose_mul, transpose_transpose, Matrix.mul_assoc]
      ring
    · convert hint (-(S.1ᵀ i ⬝ᵥ J (Fin g) ℤ *ᵥ δ⁻¹.1ᵀ j)) (by
        convert (aux_decl_228 (aux_sym_178 h hy) δ k₁.aux_sym_5952 j).2 _ (S.2 i) using 1
        · generalize S.1 = S
          rw [Int.cast_neg, abs_neg, ← Matrix.map_J _ (Int.castRingHom ℝ)]
          simp [dotProduct, mulVec, matrixDef_73, -Fintype.sum_sum_type, -Matrix.map_J]
        · exact pow_one _) using 1
      rw [J_transpose, ← complex_eq_lem_232, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      simp [mul_apply, dotProduct, mulVec, aux_sym_9078.AuxNs6879.eq_of_matrix_lem_860, -Fintype.sum_sum_type]

end aux_sym_6671.aux_sym_10278.R
