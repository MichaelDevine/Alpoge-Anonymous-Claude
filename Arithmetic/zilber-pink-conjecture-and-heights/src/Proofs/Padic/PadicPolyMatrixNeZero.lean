import Proofs.Padic.PadicMatrixIdealLe
import Proofs.General.AuxLemmas1507

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_8015
open Matrix AuxStruct54
open L (aux_sym_10576 aux_sym_2332 aux_lem_19859)
open R (aux_sym_1872 aux_iff_lem_423)
open aux_sym_9078 (matrixDef_73 aux_sym_7418)
open aux_sym_7836 (aux_sym_3395 aux_sym_10647)
open scoped Kronecker
variable {n : ℕ} {Λ : MatrixSumStruct n} {S S' : Type} [CommRing S] [CommRing S'] {P Q : aux_sym_5046 n S}

theorem aux_sym_6198 (aux_sym_4813 : aux_sym_9078.aux_sym_7618) (κ : Type) [Fintype κ] [DecidableEq κ] {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q A P P' : Matrix κ κ ℝ)
    (Z : Matrix κ κ ℤ) χ (ν : ℝ), P * P' = 1 → matrixDef_73 Z = P' * A * P → aux_sym_7418 c (Pᵀ * Q * P) χ → Q.det ≠ 0 → Aᵀ * Q = Q * A → 0 < ν →
      (A * A).trace ≤ ν → ∀ i j, |(Z i j : ℝ)| ≤ C * ν := (R.aux_sym_6198 aux_sym_4813 κ hc).imp fun C H Q A P P' Z χ ν e z w d s h0 t => by
  have o : matrixDef_73 (1 : Matrix κ κ ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have e2 : ∀ X, P * (P' * X) = X := fun X => by rw [← mul_assoc, e, one_mul]
  have aux_sym_7858 : ∀ X, P'ᵀ * (Pᵀ * X) = X := fun X => by rw [← mul_assoc, ← transpose_mul, e, transpose_one, one_mul]
  have := (isUnit_det_of_right_inverse e).ne_zero
  simpa only [mul_one, one_mul] using H (Pᵀ * Q * P) Z 1 1 χ ν (mul_one _) (by rwa [o, transpose_one, one_mul, mul_one])
    (by rw [det_mul, det_mul, det_transpose]; positivity) (by
      simp only [z, transpose_mul, mul_assoc, e2, aux_sym_7858]; rw [← mul_assoc _ Q, s, mul_assoc]) h0 (by
      simp only [z, mul_assoc, e2]; rwa [trace_mul_comm, mul_assoc, mul_assoc, e, mul_one])
theorem aux_lem_29620 (f : S →+* S') (h : aux_sym_10576 Λ P) : aux_sym_10576 Λ (P.map f) := aux_iff_lem_423.2 (by
  ext k p; simpa [mul_apply, aux_sym_1872] using congrArg f (congrFun (congrFun (aux_iff_lem_423.1 h) k) p))
abbrev aux_sym_7328 (n : ℕ) := (Fin n × Fin n) ⊕ Fin n
def aux_sym_2464 (P : aux_sym_5046 n S) : Matrix (aux_sym_7328 n) (aux_sym_7328 n) S := fromBlocks (P ⊗ₖ P) 0 0 P
theorem aux_eq_lem_14962 : aux_sym_2464 (P * Q) = aux_sym_2464 P * aux_sym_2464 Q := by simp [aux_sym_2464, fromBlocks_multiply, mul_kronecker_mul]
theorem aux_eq_lem_8663 (h : P * Q = 1) : aux_sym_2464 P * aux_sym_2464 Q = 1 := by rw [← aux_eq_lem_14962, h, aux_sym_2464, one_kronecker_one, fromBlocks_one]
theorem eq_of_ring_hom_lem_134 (f : S →+* S') : (aux_sym_2464 P).map f = aux_sym_2464 (P.map f) := by ext (a | a) (b | b) <;> simp [aux_sym_2464]
theorem aux_eq_lem_13351 : (aux_sym_2464 P)ᵀ = aux_sym_2464 Pᵀ := by ext (a | a) (b | b) <;> simp [aux_sym_2464]
theorem aux_mem_lem_2526 {A : Subring S} (h : P ∈ A.matrix) : aux_sym_2464 P ∈ A.matrix := by
  rintro (a | a) (b | b)
  exacts [A.mul_mem (h _ _) (h _ _), zero_mem _, zero_mem _, h _ _]
variable (Λ S) in
def aux_sym_5717 := adjugate (aux_sym_9261 Λ S ⊗ₖ aux_sym_9261 Λ S)
variable (Λ S) in
def aux_sym_998 : Matrix (aux_sym_7328 n) (aux_sym_7328 n) S := fromBlocks 0 (-(aux_sym_5717 Λ S * (aux_sym_1872 Λ S)ᵀ * aux_sym_9261 Λ S)) ((aux_sym_9261 Λ S ⊗ₖ aux_sym_9261 Λ S).det • aux_sym_1872 Λ S) 0
theorem eq_of_ring_hom_lem_200 (f : S →+* S') : (aux_sym_998 Λ S).map f = aux_sym_998 Λ S' := by
  have k : f.mapMatrix (aux_sym_9261 Λ S ⊗ₖ aux_sym_9261 Λ S) = aux_sym_9261 Λ S' ⊗ₖ aux_sym_9261 Λ S' := by ext; simp [aux_sym_9261]
  rw [aux_sym_998, aux_sym_998, aux_sym_5717, aux_sym_5717, ← k, ← f.map_adjugate, ← f.map_det]
  generalize aux_sym_9261 Λ S ⊗ₖ aux_sym_9261 Λ S = K
  generalize adjugate K = K', K.det = d
  ext (a | a) (b | b) <;> simp [aux_sym_1872, aux_sym_9261, mul_apply]
theorem mem_of_subring_lem_23 (A : Subring S) : aux_sym_998 Λ S ∈ A.matrix := eq_of_ring_hom_lem_200 (Int.castRingHom S) ▸ fun i j => intCast_mem A (aux_sym_998 Λ ℤ i j)
theorem aux_sym_2304 {F : Type} [Field F] [CharZero F] (D : AuxStruct54) : (aux_sym_9261 D.L F ⊗ₖ aux_sym_9261 D.L F).det ≠ 0 := by
  rw [det_kronecker]; exact mul_ne_zero (pow_ne_zero _ (L.det_ne_zero_lem_7 D.mem)) (pow_ne_zero _ (L.det_ne_zero_lem_7 D.mem))
theorem aux_eq_lem_7920 (u : IsUnit (aux_sym_9261 Λ S ⊗ₖ aux_sym_9261 Λ S)) (h : aux_sym_10576 Λ P) (e : P * Q = 1) : aux_sym_998 Λ S * aux_sym_2464 P = aux_sym_2464 P * aux_sym_998 Λ S := by
  have aux_sym_5336 : aux_sym_9261 Λ S * P = Qᵀ * aux_sym_9261 Λ S := by
    nth_rewrite 2 [← h.aux_sym_9261 e]
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, e, transpose_one, one_mul]
  have aux_sym_5555 : (P ⊗ₖ P) * aux_sym_5717 Λ S = aux_sym_5717 Λ S * (Q ⊗ₖ Q)ᵀ := u.mul_left_cancel (by
    rw [← mul_assoc, ← mul_assoc, ← mul_kronecker_mul, aux_sym_5336, mul_kronecker_mul, kroneckerMap_transpose, mul_assoc, aux_sym_5717, mul_adjugate,
      mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
  simp only [aux_sym_998, aux_sym_2464, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul,
    aux_iff_lem_423.1 h, Matrix.mul_neg, Matrix.neg_mul, smul_zero, neg_zero]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_5555, Matrix.mul_assoc _ _ P, aux_sym_5336, Matrix.mul_assoc _ _ (aux_sym_1872 Λ S)ᵀ, ← transpose_mul,
    ← aux_iff_lem_423.1 (h.aux_decl_130 e), transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
theorem aux_eq_lem_2843 (D : AuxStruct54) : (aux_sym_998 D.L ℝ)ᵀ * aux_sym_2464 (D.aux_sym_6532 D.y₀) = aux_sym_2464 (D.aux_sym_6532 D.y₀) * aux_sym_998 D.L ℝ := by
  have q : D.aux_sym_6532 D.y₀ = -((aux_sym_2332 D.L D.y₀)ᵀ * aux_sym_9261 D.L ℝ) := by rw [R.aux_sym_4982 D.mem]; rfl
  have aux_sym_4960 : (D.aux_sym_6532 D.y₀)ᵀ = D.aux_sym_6532 D.y₀ := D.mem.2.1
  have a1 : ((aux_sym_9261 D.L ℝ ⊗ₖ aux_sym_9261 D.L ℝ).det • aux_sym_1872 D.L ℝ)ᵀ * D.aux_sym_6532 D.y₀ =
      (D.aux_sym_6532 D.y₀ ⊗ₖ D.aux_sym_6532 D.y₀) * -(aux_sym_5717 D.L ℝ * (aux_sym_1872 D.L ℝ)ᵀ * aux_sym_9261 D.L ℝ) := by
    rw [q, show ∀ X : aux_sym_5046 D.n ℝ, (-X) ⊗ₖ (-X) = X ⊗ₖ X from fun X => by ext; simp, mul_kronecker_mul, kroneckerMap_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (aux_sym_5717 D.L ℝ),
      aux_sym_5717, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← transpose_mul (aux_sym_1872 D.L ℝ), ← aux_iff_lem_423.1 (aux_lem_19859 D.mem.1),
      transpose_mul, transpose_smul, Matrix.smul_mul]
  have a2 := congrArg transpose a1
  rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, aux_sym_4960, transpose_transpose] at a2
  simp only [aux_sym_998, aux_sym_2464, fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, a1, a2]
def aux_sym_255 (f : S →+* S') : (aux_sym_5046 n S)ˣ →* (aux_sym_5046 n S')ˣ := Units.map f.mapMatrix.toMonoidHom
variable (D : AuxStruct54)
def aux_sym_9917 (P : (aux_sym_5046 D.n ℚ)ˣ) : Prop := (∃ N, aux_sym_10647 N P.1) ∧ ∀ l : auxDef_9580 0, ∃ g k : (aux_sym_5046 D.n ℚ_[l.1.1])ˣ, aux_sym_10576 D.L g.1 ∧
  k.1 ∈ (PadicInt.subring _).matrix ∧ k⁻¹.1 ∈ (PadicInt.subring _).matrix ∧ aux_sym_255 (Rat.castHom _) P = g * k
def aux_sym_6687 (c : ℝ) := {P // aux_sym_9917 D P ∧ ∃ χ, aux_sym_7418 c ((aux_sym_255 (Rat.castHom ℝ) P).1ᵀ * D.aux_sym_6532 D.y₀ * (aux_sym_255 (Rat.castHom ℝ) P).1) χ}
variable {D}
theorem aux_decl_166 (aux_sym_7098 : aux_sym_9078.aux_sym_9301) (aux_sym_4813 : aux_sym_9078.aux_sym_7618) {c : ℝ} (hc : 0 < c) :
    (Set.range fun P : aux_sym_6687 D c => P.1⁻¹.1 * aux_sym_1872 D.L ℚ * (P.1.1 ⊗ₖ P.1.1)).Finite := by
  have m0 : 0 < min c (c ^ 2) := by positivity
  obtain ⟨C, H⟩ := aux_sym_6198 aux_sym_4813 (aux_sym_7328 D.n) m0
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (|(aux_sym_998 D.L ℝ * aux_sym_998 D.L ℝ).trace| + 1))
  refine ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-N : ℤ) N).image fun Z : Matrix (aux_sym_7328 D.n) (aux_sym_7328 D.n) ℤ =>
    (aux_sym_9261 D.L ℚ ⊗ₖ aux_sym_9261 D.L ℚ).det⁻¹ • (Z.map (Int.cast : ℤ → ℚ)).toBlocks₂₁).subset ?_
  rintro _ ⟨⟨P, ⟨_, aux_sym_10007⟩, χ, w⟩, rfl⟩
  have aux_sym_2416 := ((aux_sym_7098 _ _ c _ χ hc w).2 _ χ w).1
  have aux_sym_9490 := ((aux_sym_7098 _ _ _ _ _ m0 ((aux_sym_7098 _ Unit _ _ _ (pow_pos hc 2) aux_sym_2416).1 _ m0 (min_le_right _ _))).2 _ χ
    ((aux_sym_7098 _ Unit _ _ _ hc w).1 _ m0 (min_le_left _ _))).2
  have y : ∀ (F : Type) [Field F] [CharZero F], (aux_sym_2464 P⁻¹.1 * aux_sym_998 D.L ℚ * aux_sym_2464 P.1).map (Rat.castHom F) =
      aux_sym_2464 (aux_sym_255 (Rat.castHom F) P)⁻¹.1 * aux_sym_998 D.L F * aux_sym_2464 (aux_sym_255 (Rat.castHom F) P).1 := fun F _ _ => by
    rw [Matrix.map_mul, Matrix.map_mul, eq_of_ring_hom_lem_134, eq_of_ring_hom_lem_134, eq_of_ring_hom_lem_200]; rfl
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : Matrix _ _ ℤ, Z.map (Int.cast : ℤ → ℚ) = aux_sym_2464 P⁻¹.1 * aux_sym_998 D.L ℚ * aux_sym_2464 P.1 :=
    ⟨.map _ Rat.num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.eq_one_iff_not_exists_prime_dvd.2 fun l hl =>
      of_norm_lem_18 (q := ⟨⟨l, hl⟩, hl.ne_zero⟩) (by
        obtain ⟨g, k, a, b, b', e⟩ := aux_sym_10007 ⟨⟨l, hl⟩, hl.ne_zero⟩
        have := mul_mem (mul_mem (aux_mem_lem_2526 b') (mem_of_subring_lem_23 (Λ := D.L) _)) (aux_mem_lem_2526 b)
        rw [← one_mul (aux_sym_998 _ _), ← aux_eq_lem_8663 g.inv_mul, mul_assoc (aux_sym_2464 g⁻¹.1), ← aux_eq_lem_7920 ((isUnit_iff_isUnit_det _).2 (aux_sym_2304 D).isUnit) a g.mul_inv,
          ← mul_assoc, ← mul_assoc, mul_assoc _ (aux_sym_2464 g.1), ← aux_eq_lem_14962, ← aux_eq_lem_14962, ← Units.val_mul, ← Units.val_mul, ← _root_.mul_inv_rev,
          ← e, ← y] at this
        exact this i j))⟩
  refine ⟨Z, fun i j => abs_le.1 ?_, ?_⟩
  · exact_mod_cast (H _ _ _ _ Z _ _ (aux_eq_lem_8663 (Units.mul_inv _)) (by rw [← y, ← aux_sym_5944]; ext; simp [matrixDef_73])
      (by rw [aux_eq_lem_13351, ← aux_eq_lem_14962, ← aux_eq_lem_14962]; exact aux_sym_9490) (by
        have : 0 < (D.aux_sym_6532 D.y₀).det := D.mem.2.det_pos
        rw [aux_sym_2464, det_fromBlocks_zero₂₁, det_kronecker]; positivity) (aux_eq_lem_2843 D) (by positivity)
      ((le_abs_self _).trans (lt_add_one _).le) i j).trans hN
  · simp only [aux_sym_5944, aux_sym_2464, aux_sym_998, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, toBlocks_fromBlocks₂₁,
      Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul₀ (aux_sym_2304 (F := ℚ) D)]
theorem aux_lem_22304 (γ : aux_sym_5527 n) : aux_sym_10647 1 (aux_sym_255 (Int.castRingHom ℚ) γ).1 := ⟨one_pos, ((isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero, γ.1, γ⁻¹.1,
  by rw [Nat.cast_one, one_smul]; rfl, by rw [Nat.cast_one, one_smul, ← coe_units_inv]; rfl⟩
theorem padic_mem_of_coprime_lem {N : ℕ} {P : (aux_sym_5046 n ℚ)ˣ} (h : aux_sym_10647 N P.1) (l : auxDef_9580 0) (c : N.Coprime l.1.1) :
    (aux_sym_255 (Rat.castHom _) P).1 ∈ (PadicInt.subring l.1.1).matrix ∧ (aux_sym_255 (Rat.castHom _) P)⁻¹.1 ∈ (PadicInt.subring l.1.1).matrix := by
  have := (aux_decl_359.1 (aux_lem_11155 (p := 0) h)).2 l
  rw [← mul_one (1 : ℝ)] at this
  nth_rewrite 1 [← Padic.norm_natCast_eq_one_iff.2 c.symm] at this
  nth_rewrite 2 [← Padic.norm_natCast_eq_one_iff.2 c.symm] at this
  exact ⟨(aux_sym_8780 h.1).1 this.1, (aux_sym_8780 h.1).1 this.2⟩
theorem aux_sym_9917.mul {P} (h : aux_sym_9917 D P) (γ : aux_sym_5527 D.n) : aux_sym_9917 D (P * aux_sym_255 (Int.castRingHom ℚ) γ) :=
  ⟨h.1.elim fun _ a => ⟨_, aux_sym_10647.aux_lem_11440 a (aux_lem_22304 γ)⟩, fun l =>
    let ⟨g, k, a, b, c, d⟩ := h.2 l; let ⟨b', c'⟩ := padic_mem_of_coprime_lem (aux_lem_22304 γ) l (Nat.coprime_one_left _)
    ⟨g, k * _, a, mul_mem b b', mul_mem c' c, by rw [map_mul, d, mul_assoc]⟩⟩
theorem aux_sym_363 {p N : ℕ} (hp : p.Prime) {a : U D.n p} (h : aux_sym_10576 D.L a.1) (d : aux_sym_574 N a) : ∃ P, aux_sym_9917 D P ∧ aux_sym_574 1 (a⁻¹ * aux_sym_7971 p P) := by
  obtain ⟨N, c, d⟩ : ∃ N : ℕ, N.Coprime p ∧ aux_sym_574 N a := by
    obtain ⟨M, m0, c, -, e⟩ := K.aux_decl_365 hp d.1
    have : ∀ (q : auxDef_9580 p) (b : aux_sym_5046 D.n (aux_sym_1633 p)), aux_sym_2031 q 1 ((N : aux_sym_1633 p) • b) → aux_sym_2031 q 1 ((M : aux_sym_1633 p) • b) := fun q b k => by
      rw [← mul_inv_cancel₀ (K.aux_sym_3122 q d.1).ne', aux_sym_8780 d.1] at k
      rwa [← mul_inv_cancel₀ (K.aux_sym_3122 q m0).ne', aux_sym_8780 m0, e]
    exact ⟨M, c, aux_decl_359.2 ⟨m0, fun q => ((aux_decl_359.1 d).2 q).imp (this q _) (this q _)⟩⟩
  have n0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.1.ne'
  obtain ⟨B, hB⟩ := aux_exists_lem_20 (pow_pos d.1 2).ne' d.2.2.1
  obtain ⟨P, X, Y, X', Y', e1, e2, aux_sym_7858⟩ := aux_sym_6671.aux_sym_8015.aux_sym_5846 B (M := N ^ 2) (by exact_mod_cast (pow_pos d.1 2).ne')
  have i : (N : ℚ)⁻¹ • aux_sym_3395 P * (N : ℚ)⁻¹ • aux_sym_3395 Y' = 1 := by
    rw [smul_mul_smul_comm, ← aux_eq_lem_7136, ← aux_sym_7858, ← Nat.cast_pow, aux_sym_7850, K.aux_sym_1308, smul_smul, Nat.cast_pow, ← pow_two, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ n0), one_smul]
  let P₀ : (aux_sym_5046 D.n ℚ)ˣ := ⟨_, _, i, mul_eq_one_comm.1 i⟩
  have aux_sym_9054 : aux_sym_10647 N P₀.1 := ⟨d.1, ((isUnit_iff_isUnit_det _).1 P₀.isUnit).ne_zero, P, Y', (smul_inv_smul₀ n0 _).symm,
    coe_units_inv P₀ ▸ (smul_inv_smul₀ n0 _).symm⟩
  have ε : aux_sym_7115 p (N : ℚ)⁻¹ * N = 1 := by rw [← map_natCast (aux_sym_7115 p), ← map_mul, inv_mul_cancel₀ n0, map_one]
  have s : ∀ A : aux_sym_5046 D.n ℚ, aux_sym_4055 p ((N : ℚ)⁻¹ • A) = aux_sym_7115 p (N : ℚ)⁻¹ • aux_sym_4055 p A := fun A => Matrix.ext fun i j => map_mul (aux_sym_7115 p) _ _
  obtain ⟨E, hE⟩ : ∃ E, aux_sym_4055 p (aux_sym_3395 B) - (N : aux_sym_1633 p) • a.1 = (N : aux_sym_1633 p) ^ 2 • E :=
    ⟨aux_sym_7115 p (N : ℚ)⁻¹ ^ 2 • _, by rw [smul_smul, ← mul_pow, mul_comm, ε, one_pow, one_smul]⟩
  have h_step_38355 : ∀ q, aux_sym_2031 q 1 E := fun q => (aux_sym_8780 (pow_pos d.1 2)).1 (by rw [mul_one, Nat.cast_pow (α := aux_sym_1633 p), ← hE]; exact aux_sym_2605.1 hB q)
  let φ : aux_sym_5046 D.n ℤ →+* aux_sym_5046 D.n (aux_sym_1633 p) := (aux_sym_7115 p).mapMatrix.comp (Int.castRingHom ℚ).mapMatrix
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := aux_sym_6671.aux_sym_8015.aux_eq_lem_13090 (P := φ P) (X := φ X) (Y := φ Y) (X' := φ X') (Y' := φ Y') ε a.inv_mul
    (by rw [← eq_add_of_sub_eq' hE, e1, map_add, map_mul, map_zsmul, ← Int.cast_smul_eq_zsmul (aux_sym_1633 p), Int.cast_pow, Int.cast_natCast]; rfl)
    ((eq_add_of_sub_eq' hE).symm.trans ((congrArg φ e2).trans (map_mul φ _ _)))
    ((congrArg₂ (· * ·) (s _) (s _)).symm.trans (aux_sym_7971 p P₀).inv_mul)
  have k : aux_sym_574 1 (a⁻¹ * aux_sym_7971 p P₀) := aux_sym_5111.2 fun q =>
    ⟨aux_lem_16691 ((congrArg (a⁻¹.1 * ·) (s _)).trans aux_sym_5336) <| (aux_lem_23385 X).add (((aux_decl_359.1 d).2 q).2.aux_lem_3202 (((h_step_38355 q).aux_lem_3202 (aux_lem_23385 X)).add (aux_lem_23385 Y))),
      aux_lem_16691 ((congrArg (· * a.1) (s _)).trans (aux_sym_5555.trans (sub_eq_add_neg _ _))) <| (aux_lem_23385 X').add ((aux_lem_23385 Y').aux_lem_3202 (h_step_38355 q)).aux_sym_191⟩
  refine ⟨P₀, ⟨⟨N, aux_sym_9054⟩, fun l => ?_⟩, k⟩
  by_cases e : l.1.1 = p
  · exact ⟨1, _, fun x => by simp, (padic_mem_of_coprime_lem aux_sym_9054 l (e ▸ c)).1, (padic_mem_of_coprime_lem aux_sym_9054 l (e ▸ c)).2, (one_mul _).symm⟩
  · let f := Pi.evalRingHom (fun q : auxDef_9580 p => ℚ_[q.1.1]) ⟨l.1, e⟩
    exact ⟨aux_sym_255 f a, aux_sym_255 f (a⁻¹ * aux_sym_7971 p P₀), aux_lem_29620 f h, (aux_sym_5111.1 k ⟨l.1, e⟩).1, (aux_sym_5111.1 k ⟨l.1, e⟩).2, by
      rw [← map_mul, mul_inv_cancel_left]; rfl⟩
theorem aux_sym_2928 (aux_sym_3555 : aux_sym_9078.auxDef_12687) (aux_sym_1247 : aux_sym_9078.AuxNs459) (aux_sym_7098 : aux_sym_9078.aux_sym_9301) (aux_sym_4813 : aux_sym_9078.aux_sym_7618) : primeFinsetDef_5 := fun D => by
  obtain ⟨c, hc, H⟩ := R.aux_lem_14144 aux_sym_3555 aux_sym_1247 D.n
  let ρ := aux_sym_255 (n := D.n) (Rat.castHom ℝ)
  have ex : ∀ P, aux_sym_9917 D P → ∃ (γ : aux_sym_5527 D.n) (y : aux_sym_6687 D c), y.1 = P * aux_sym_255 (Int.castRingHom ℚ) γ := fun P h => by
    obtain ⟨γ, χ, w⟩ := H _ (D.mem.2.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (ρ P).isUnit))
    refine ⟨γ, ⟨_, h.mul γ, χ, ?_⟩, rfl⟩
    rw [map_mul, Units.val_mul, show (aux_sym_255 (Rat.castHom ℝ) (aux_sym_255 (Int.castRingHom ℚ) γ)).1 = matrixDef_73 γ.1 from
      Matrix.ext fun _ _ => Rat.cast_intCast _, transpose_mul]
    simpa only [mul_assoc, conjTranspose_eq_transpose_of_trivial, AuxStruct54.aux_sym_6532] using w
  cases isEmpty_or_nonempty (aux_sym_6687 D c)
  · refine ⟨1, ∅, by simp, fun p N a hp aux_sym_1524 d => ?_⟩
    obtain ⟨a, rfl⟩ := aux_sym_1524.1
    obtain ⟨P, g, -⟩ := aux_sym_363 hp aux_sym_1524.2 d
    exact isEmptyElim (ex P g).choose_spec.choose
  let β := fun y : aux_sym_6687 D c => y.1⁻¹.1 * aux_sym_1872 D.L ℚ * (y.1.1 ⊗ₖ y.1.1)
  have hm : ∀ a b, β a = β b → aux_sym_10576 D.L (a.1 * b.1⁻¹).1 := fun a b e => aux_iff_lem_423.2 (by
    have := congrArg (fun X => a.1.1 * X * (b.1⁻¹.1 ⊗ₖ b.1⁻¹.1)) e
    simp only [β, Matrix.mul_assoc, ← mul_kronecker_mul, Units.mul_inv, one_kronecker_one, Matrix.mul_one] at this
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Units.val_mul] using this.symm)
  have h1 : ∀ y, aux_sym_10576 D.L (ρ _).1 := fun y => aux_lem_29620 _ (hm (Function.invFun β (β y)) y (Function.invFun_eq ⟨y, rfl⟩))
  choose Y z aux_sym_7014 aux_sym_619 aux_sym_2634 using fun y => R.aux_lem_27509 _ _ _ D.mem _ ((h1 y).aux_sym_8060 (Units.mul_inv _) D.mem)
  have aux_sym_6603 := fun y => (aux_sym_2634 y).symm ▸ L.exp_mem_lem_9 (Y y) (mem_connectedComponentIn (aux_sym_7014 y))
  let f := fun y => (β y, z y)
  have fin : (Set.range f).Finite := ((aux_decl_166 aux_sym_7098 aux_sym_4813 hc).prod (R.aux_sym_818 D.mem)).subset
    (Set.range_subset_iff.2 fun y => ⟨⟨y, rfl⟩, aux_sym_7014 y, aux_sym_619 y⟩)
  choose M hM using fun y : aux_sym_6687 D c => y.2.1.1
  classical
  refine ⟨∏ t ∈ fin.toFinset, M (Function.invFun f t), fin.toFinset.image fun t => (Function.invFun f t).1.1,
    Finset.forall_mem_image.2 fun t m => ?_, fun p N a hp aux_sym_1524 d => ?_⟩
  · rw [← Finset.prod_erase_mul _ _ m]
    exact aux_sym_10647.mul (hM _) (Finset.prod_pos fun _ _ => (hM _).1)
  obtain ⟨a, rfl⟩ := aux_sym_1524.1
  obtain ⟨P, g, k⟩ := aux_sym_363 hp aux_sym_1524.2 d
  obtain ⟨γ, y, hy⟩ := ex P g
  obtain ⟨x, hx⟩ : ∃ x, x = Function.invFun f (f y) := ⟨_, rfl⟩
  obtain ⟨e1, e2⟩ : β y = β x ∧ z y = z x := Prod.mk.inj (hx ▸ Function.invFun_eq ⟨_, rfl⟩ : f x = f y).symm
  have a1 := hm _ _ e1
  have a2 : aux_sym_10576 D.L (ρ _).1 := aux_lem_29620 _ a1
  have m : (ρ (y.1 * x.1⁻¹)).1 *ᵥ D.y₀ ∈ D.X := by
    have := R.aux_mem_lem_1555 (h1 y) (Units.mul_inv _) D.mem (aux_sym_6603 y) (e2 ▸ aux_sym_6603 x)
    rwa [mulVec_mulVec, ← Units.val_mul, ← map_inv, ← map_mul, e1, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at this
  obtain ⟨d0, -, A, B, d1, d2⟩ := aux_sym_10647.aux_lem_11440 (hM y) (aux_sym_10647.aux_decl_130 (hM x) x.1.inv_mul)
  refine ⟨x.1.1, Finset.mem_image.2 ⟨_, fin.mem_toFinset.2 ⟨y, rfl⟩, hx ▸ rfl⟩, _, (y.1 * x.1⁻¹).1, K.aux_iff_lem_2089.2 ⟨d0, ?_,
    ⟨a1, fun _ => R.aux_mem_lem_1171 a2 (Units.mul_inv _) D.mem m⟩, ?_, ⟨A, d1⟩, B, d2⟩, ?_⟩
  · rw [← coe_units_inv, Units.mul_inv]
  · rw [← coe_units_inv]
    exact ⟨a1.aux_decl_130 (Units.mul_inv _), fun _ => R.aux_mem_lem_1555 a2 (Units.mul_inv _) D.mem m⟩
  · rw [← Units.val_mul, inv_mul_cancel_right, hy, ← coe_units_inv]
    exact (k.mul (aux_lem_11155 (aux_lem_22304 γ))).aux_decl_157 (y := a⁻¹ * aux_sym_7971 p (P * _)) (by rw [map_mul, mul_assoc]) (mul_one 1)

theorem aux_sym_5612 (aux_sym_499 : polyFinrankDef_3) : AuxNs1939 := fun D 𝔱 x s m i => by
  obtain ⟨t, a, b⟩ := (aux_sym_499 D 𝔱 x m).2
  obtain ⟨P, e⟩ := aux_sym_6671.aux_sym_8015.aux_decl_229 (f := toLin' (ad D.L ℚ (aux_sym_7755 t))) (s := toLin' s) (W := 𝔱) (fun z h => ⟨(m.2 z).1 h _ a, i.2.2 z h⟩)
    (by rwa [Module.finrank_fin_fun, minpoly_toLin']) (fun z h => aux_sym_122.aux_sym_5360 ⟨m.1.1, m.1.2.1, fun v k => by
      rw [aux_lem_21089 m.1.2.2 ((m.2 v).1 k)]; exact zero_mem _⟩ h fun v k => by
      rw [toLin'_apply, L.aux_eq_lem_8861, (m.2 v).1 k _ a, mulVec_zero, dotProduct_zero, neg_zero])
    (Commute.map (show Commute s _ from (i.1.1 _).trans (by rw [i.2.2 _ a])) toLinAlgEquiv')
  refine ⟨_, a, toLinAlgEquiv'.injective (e.trans (Polynomial.aeval_algHom_apply toLinAlgEquiv' _ P)) ▸ ?_⟩
  exact Polynomial.aeval_mem_adjoin_singleton _ _

end aux_sym_6671.aux_sym_4504.aux_sym_8015
