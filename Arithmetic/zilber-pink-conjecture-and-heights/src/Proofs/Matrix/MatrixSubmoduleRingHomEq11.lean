import Proofs.Matrix.MatrixDetComplex80
import Proofs.Matrix.MatrixComplexFinsetIff
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078
open aux_sym_2832.aux_sym_2594 (aux_sym_2926 Ext)
open aux_sym_2832.aux_sym_6390 (aux_sym_4484 aux_sym_10749 matrixLinearMapDef_14 aux_sym_1352 aux_decl_329 AuxNs2290 aux_sym_4033)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem aux_sym_9508 : aux_sym_345 (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [aux_sym_345, J, Matrix.one_apply]
theorem aux_lem_29001 : aux_sym_4484 1 (J (Fin g) ℚ) := ⟨J (Fin g) ℤ, by
  rintro (i | i) (j | j) <;> simp [J, Matrix.one_apply] <;> split_ifs <;> simp, aux_sym_9508⟩
theorem aux_sym_2869 (A B : AuxNs196 g ℤ) : aux_sym_345 (A * B) = aux_sym_345 A * aux_sym_345 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem aux_lem_970 {A : AuxNs196 g ℚ} (h : A ∈ symplecticGroup (Fin g) ℚ) : A⁻¹ = -(J (Fin g) ℚ * Aᵀ * J (Fin g) ℚ) := by
  rw [SymplecticGroup.inv_eq_symplectic_inv A h, neg_mul, neg_mul]
section
variable {k m n : Type} {X Y D : ℕ} {A B : Matrix m n ℚ}
def aux_sym_5701 (X : ℕ) (A : Matrix m n ℚ) : Prop := ∀ i j, |A i j| ≤ X
theorem aux_sym_5701.mul [Fintype m] {A : Matrix k m ℚ} (h : aux_sym_5701 X A) (h' : aux_sym_5701 Y B) : aux_sym_5701 (Fintype.card m * (X * Y)) (A * B) :=
  fun i j => (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((X : ℚ) * Y) fun l _ => by
    rw [abs_mul]; exact mul_le_mul (h i l) (h' l j) (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (by simp))
theorem aux_lem_20981 (h0 : 0 < D) (h : aux_sym_4484 X ((D : ℚ) • A)) : aux_sym_5701 X A := fun i j => by
  obtain ⟨z, h1, h2⟩ := aux_sym_6390.iff_of_matrix_lem_27.1 h i j
  have h3 : |(z : ℚ)| ≤ X := by exact_mod_cast h1
  rw [h2, Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast] at h3
  exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast h0)).trans h3
theorem aux_lem_15982 (h : aux_sym_4484 X ((D : ℚ) • A)) (h' : aux_sym_5701 Y A) : aux_sym_4484 (D * Y) ((D : ℚ) • A) := aux_sym_6390.iff_of_matrix_lem_27.2 fun i j => by
  obtain ⟨z, -, h2⟩ := aux_sym_6390.iff_of_matrix_lem_27.1 h i j
  refine ⟨z, ?_, h2⟩
  have : |(z : ℚ)| ≤ D * Y := by
    rw [h2, Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (h' i j) (Nat.cast_nonneg _)
  exact_mod_cast this
end
theorem aux_lem_16410 {D : ℕ} {α : AuxNs196 g ℚ} (h : aux_sym_10647 D α) (A B : AuxNs196 g ℤ) : aux_sym_10647 D (aux_sym_345 A * α * aux_sym_345 B) :=
  let ⟨h0, Z, aux_sym_5944⟩ := h
  ⟨h0, A * Z * B, (aux_sym_2869 _ _).trans (by rw [aux_sym_2869, show aux_sym_345 Z = _ from aux_sym_5944, mul_smul_comm, smul_mul_assoc])⟩
theorem aux_eq_lem_9282 : aux_sym_345 (1 : AuxNs196 g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem aux_sym_9988 (fr : aux_sym_7320.Frame) (g : ℕ) : ∃ f, aux_sym_6390.Poly f ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, ∀ D, aux_sym_10647 D α →
    ∃ γ : aux_sym_5458 g, aux_sym_5701 (f D) (aux_sym_345 γ.1 * α) := by
  obtain ⟨c₀, c0, red⟩ := fr.aux_sym_5178 g
  obtain ⟨c, hc, aux_sym_9858⟩ := fr.aux_sym_2784 g c₀ c0
  refine ⟨_, (aux_sym_6390.Poly.const (Fintype.card (aux_sym_6975 g))).mul (((aux_sym_6390.Poly.const (Fintype.card (aux_sym_6975 g))).mul ((aux_sym_6390.Poly.const 1).mul
    (aux_sym_6390.Poly.aux_decl_6.mul (aux_sym_6390.Poly.const ⌈c⁻¹⌉₊)))).mul (.const 1)), fun α hα D hD => ?_⟩
  have e1 : ((I • 1 : aux_sym_3628 g).map im) = 1 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have e2 : ((I • 1 : aux_sym_3628 g).map re) = 0 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have hi : (I • 1 : aux_sym_3628 g) ∈ aux_sym_5808 g := ⟨isSymm_one.smul I, e1 ▸ PosDef.one⟩
  obtain ⟨a1, -, a2⟩ := ((fr.hL2 g).2.2.2 α hα).2 _ hi
  obtain ⟨γ, hγ⟩ := red _ a1
  have s0 := ((fr.hL2 g).2.1 γ).1
  rw [(fr.hL2 g).1, ← a2 _ s0] at hγ
  have s1 := mul_mem s0 hα
  have s2 := aux_lem_16410 hD γ.1 1
  rw [aux_eq_lem_9282, mul_one] at s2
  refine ⟨γ, ?_⟩
  generalize aux_sym_345 γ.1 * α = A at *
  obtain ⟨aux_sym_1531, W, hW⟩ := aux_lem_16410 s2 (J _ ℤ) (J _ ℤ)
  rw [aux_sym_9508] at hW
  have tm : ∀ A B : AuxNs196 g ℚ, toR (A * B) = toR A * toR B := fun A B => Matrix.map_mul (f := Rat.castHom ℝ)
  have aux_sym_7858 : aux_sym_9137 (complexDef_601 A (I • 1)) = toR (J _ ℚ * A * J _ ℚ * (J _ ℚ * A * J _ ℚ)ᵀ) := by
    rw [aux_sym_9137, (((fr.hL2 g).2.2.2 A s1).2 _ hi).2.1, show aux_sym_822 (I • 1 : aux_sym_3628 g) = J _ ℝ by simp [aux_sym_822, e1, e2, J],
      inv_eq_right_inv (B := toR A⁻¹) (by
        rw [← tm, mul_nonsing_inv _ (SymplecticGroup.symplectic_det s1)]; exact aux_sym_7288.G.matrix_eq_lem_314), aux_lem_970 s1,
      ← show toR (J _ ℚ) = J _ ℝ from aux_sym_7288.G.aux_eq_lem_13394 g, ← tm, ← tm, ← tm]
    simp only [transpose_mul, J_transpose, mul_neg, neg_mul, neg_neg, mul_assoc]
    ext i j; simp [toR]
  obtain ⟨⟨-, aux_sym_3055, aux_sym_2416, -⟩, -⟩ := aux_sym_9858 _ hγ
  have aux_sym_9490 := fun x => ((fr.aux_sym_9303 g).1 _ hγ.1).2.2.1.diag_pos (i := x)
  rw [aux_sym_7858] at aux_sym_2416 aux_sym_9490
  have hA : A = J _ ℚ * (J _ ℚ * A * J _ ℚ) * J _ ℚ := by
    rw [← mul_assoc, ← mul_assoc, J_squared, mul_assoc, J_squared]; simp
  rw [hA]
  generalize J _ ℚ * A * J _ ℚ = N at *
  have aux_sym_6384 := aux_lem_20981 (D := 1) one_pos (by simpa using aux_lem_29001 (g := g))
  refine (aux_sym_6384.mul fun x y => ?_).mul aux_sym_6384
  have D1 : (0 : ℝ) < D := by exact_mod_cast aux_sym_1531
  have aux_sym_755 : ∀ x, toR (N * Nᵀ) x x = ∑ y, (N x y : ℝ) ^ 2 := fun x => by simp [toR, Matrix.mul_apply, sq]
  have aux_sym_8407 : ∀ x, 1 ≤ (D : ℝ) ^ 2 * toR (N * Nᵀ) x x := fun x => by
    have aux_sym_6595 : (D : ℝ) ^ 2 * toR (N * Nᵀ) x x = ((∑ y, W x y ^ 2 : ℤ) : ℝ) := by
      rw [aux_sym_755, Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : ((W x y : ℚ) : ℝ) = ((D * N x y : ℚ) : ℝ) := congrArg _ (congrFun₂ hW x y)
      push_cast at this ⊢
      rw [this, mul_pow]
    have := mul_pos (pow_pos D1 2) (aux_sym_9490 x)
    rw [aux_sym_6595] at this ⊢
    exact_mod_cast this
  have aux_sym_6691 := fun x => (le_mul_of_one_le_right hc.le (aux_sym_8407 x)).trans ((mul_left_comm _ _ _).trans_le
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (aux_sym_2416 x x)) (sq_nonneg _)))
  have aux_sym_5404 : c * (c * toR (N * Nᵀ) x x) ≤ (D : ℝ) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (aux_sym_2416 x x)) hc.le).trans ?_
    rcases x with i | i
    · exact (mul_inv_le_iff₀ (aux_sym_3055 (.inr i))).2 (aux_sym_6691 (.inr i))
    · exact (le_mul_inv_iff₀ (aux_sym_3055 (.inr i))).1 (aux_sym_6691 (.inl i))
  have aux_sym_9087 := Finset.single_le_sum (f := fun y => (N x y : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
  rw [← aux_sym_755] at aux_sym_9087
  have aux_sym_7089 : |(N x y : ℝ)| * c ≤ D := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, sq_abs]; nlinarith [mul_le_mul_of_nonneg_left aux_sym_9087 (sq_nonneg c)]) D1.le).2
  have aux_sym_4226 : |(N x y : ℝ)| ≤ D * ⌈c⁻¹⌉₊ :=
    ((le_mul_inv_iff₀ hc).2 aux_sym_7089).trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) D1.le)
  exact_mod_cast aux_sym_4226

theorem aux_le_lem_6924 {x x' y : ℚ} {K : ℕ} (h : |(x : ℝ) + x'| ≤ 1 / 2) (h' : |y| ≤ K) : |x' + x - 2⁻¹ * y| ≤ (1 + K : ℕ) := by
  rw [← Rat.cast_add, ← Rat.cast_abs, show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by simp, Rat.cast_le, abs_le] at h
  rw [abs_le] at h' ⊢
  push_cast
  constructor <;> linarith [h.1, h.2, h'.1, h'.2]
theorem aux_lem_4452 : auxDef_10830 := by
  rintro ⟨fr, -, -, ⟨m1, aux_sym_1112, -⟩, -⟩ g r
  obtain ⟨f, hf, H⟩ := aux_sym_9988 fr g
  obtain ⟨e, he⟩ := aux_sym_6390.Poly.aux_decl_6.mul ((hf.add (.const 1)).add (((aux_sym_6390.Poly.const (Fintype.card (aux_sym_6975 g))).mul
    ((aux_sym_6390.Poly.const (Fintype.card (aux_sym_6975 g) * (1 * 1))).mul hf)).add
      (.const (1 + Fintype.card (aux_sym_6975 g) * (Fintype.card (aux_sym_6975 g) * (1 * 1) * 1)))))
  refine ⟨e, fun α D hα hD => ?_⟩
  obtain ⟨a, ha, b, c, hc, rfl⟩ := (((aux_sym_1112 g r).1 ℚ).1 α).1 hα
  obtain ⟨aux_sym_1531, X, x1, aux_sym_9368⟩ := iff_of_matrix_lem_14.1 hD
  obtain ⟨γ₀, h1⟩ := H a ha D (iff_of_matrix_lem_14.2 ⟨aux_sym_1531, X, x1, ((iff_of_matrix_lem_11 x1).1 aux_sym_9368).1⟩)
  obtain ⟨b', h2⟩ : ∃ b' : aux_sym_2832.aux_sym_8656 g r ℤ, aux_sym_5701 1 (b'.map Int.cast + aux_sym_345 γ₀.1 * b) :=
    ⟨of fun i j => -round ((aux_sym_345 γ₀.1 * b) i j), fun i j => by
      rw [Matrix.add_apply, map_apply, of_apply, Int.cast_neg, neg_add_eq_sub]
      exact (abs_sub_round _).trans (by norm_num)⟩
  obtain ⟨γ, hγ, c', h3, h4⟩ := (aux_sym_1112 g r).2.2.2 γ₀ b' _ ((hc.add ((aux_sym_6390.aux_lem_19593 (m1 := m1) (v := b'.map Int.cast)
    (v' := aux_sym_345 γ₀.1 * b)).smul (2 : ℚ)⁻¹)).map (Rat.cast : ℚ → ℝ))
  refine ⟨γ, hγ, ?_⟩
  obtain ⟨-, Y, aux_sym_3129, y⟩ := iff_of_matrix_lem_14.1 (aux_lem_16410 hD γ.1 1)
  rw [aux_eq_lem_9282, mul_one] at y
  rw [h3, (((aux_sym_1112 g r).1 ℚ).2.2 _ ((fr.hL2 g).2.1 γ₀).1 _ _).2.1, add_assoc] at y ⊢
  obtain ⟨aux_sym_2778, y2, h_step_28263, aux_sym_9215⟩ := (iff_of_matrix_lem_11 aux_sym_3129).1 y
  have aux_sym_6384 := aux_sym_5701.mul (A := _ᵀ) (fun i j => h2 j i) (aux_lem_20981 (D := 1) one_pos (by simpa using aux_lem_29001 (g := g)))
  have le := fun Z (h : Z ≤ _) => (Nat.mul_le_mul_left D h).trans (he D)
  have d1 := (mul_one D).symm.trans_le (le 1 (by omega))
  refine aux_sym_8780.2 ⟨D, aux_sym_1531, d1, (iff_of_matrix_lem_11 d1).2 ⟨(aux_lem_15982 aux_sym_2778 h1).mono (le _ (by omega)), (aux_lem_15982 y2 h2).mono (le _ (by omega)),
    (aux_lem_15982 h_step_28263 fun i j => (abs_neg _).trans_le (aux_sym_6384.mul h1 i j)).mono (le _ (le_add_left (Nat.le_add_right _ _))),
    (aux_lem_15982 aux_sym_9215 fun i j => ?_).mono (le _ (le_add_left (Nat.le_add_left _ _)))⟩⟩
  exact aux_le_lem_6924 (h4 i j) (aux_sym_6384.mul h2 i j)

theorem aux_lem_13777 (aux_sym_3185 : auxDef_11251) {T T' : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) (h' : T' ∈ aux_sym_10858 g r) (e : aux_sym_8744 T = aux_sym_8744 T') : T = T' := by
  have om : ∀ T T' : aux_sym_3628 (g + r), aux_sym_9036 T * aux_sym_1179 T' = T' - T := fun T T' => by
    rw [aux_sym_9036, aux_sym_1179, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one, sub_eq_add_neg]
  have e1 : aux_sym_9036 T * aux_sym_7649 T * (fromBlocks (I • 1) 0 0 (-I • 1) : AuxNs196 (g + r) ℂ) = -I • (aux_sym_9036 T * aux_sym_7649 T) := by
    rw [aux_sym_7649, mul_fromCols, om, sub_self, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp
  have e2 : aux_sym_9036 T * aux_sym_8744 T = -I • aux_sym_9036 T := by
    rw [aux_sym_8744, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ (aux_sym_3185 g r _ h).1.isUnit]
  have aux_sym_7858 : aux_sym_8744 T' * aux_sym_1179 T' = I • aux_sym_1179 T' := (((aux_sym_3185 g r _ h').2.1 _).2 rfl).1
  have aux_sym_755 := Matrix.mul_assoc (aux_sym_9036 T) (aux_sym_8744 T) (aux_sym_1179 T')
  rw [e2, e, aux_sym_7858, Matrix.smul_mul, Matrix.mul_smul, om, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at aux_sym_755
  exact (sub_eq_zero.1 (aux_sym_755.resolve_left fun k => I_ne_zero (by linear_combination -k / 2))).symm
theorem aux_eq_lem_1489 {R : Type} [CommRing R] (A B C D : AuxNs196 (g + r) R) : aux_sym_5776 A B * aux_sym_5776 C D = aux_sym_5776 (A * C) (B * D) := by
  simp only [aux_sym_5776, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
theorem aux_eq_lem_3011 {R : Type} [CommRing R] : aux_sym_5776 (1 : AuxNs196 (g + r) R) (1 : AuxNs196 (g + r) R) = 1 := by
  simp only [aux_sym_5776, reindex_apply, fromBlocks_one, submatrix_one_equiv]
theorem eq_of_ring_hom_lem_77 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A B : AuxNs196 (g + r) R) :
    (aux_sym_5776 A B).map φ = aux_sym_5776 (A.map φ) (B.map φ) := by
  rw [aux_eq_lem_4751, aux_eq_lem_4751, Matrix.map_add _ (map_add φ), aux_eq_lem_6579, aux_eq_lem_6579]
theorem aux_lem_12138 {α α' : AuxNs196 (g + r) ℚ} (h : aux_decl_405 α) (h' : aux_decl_405 α') : aux_decl_405 (aux_sym_5776 α α') := by
  have q : ∀ {g r : ℕ} {A : AuxNs196 (g + r) ℚ}, (∀ j, A *ᵥ low ℚ g j = low ℚ g j) ↔ A * aux_sym_7288.G.aux_sym_154 g r ℚ = aux_sym_7288.G.aux_sym_154 g r ℚ := by
    intro g r A; simpa using aux_sym_7288.G.aux_sym_3911 (A := A) (c := 1)
  have aux_sym_5952 : J (Fin ((g + g) + (r + r))) ℚ = aux_sym_5776 (J _ ℚ) (J _ ℚ) := by
    rw [← mul_one (J (Fin ((g + g) + (r + r))) ℚ), ← aux_eq_lem_3011, aux_eq_lem_4751, aux_eq_lem_4751, mul_add, aux_eq_lem_14785 (aux_eq_lem_4331 _), aux_eq_lem_14785 (aux_eq_lem_4331 _),
      mul_one]
  refine ⟨SymplecticGroup.mem_iff.2 ?_, q.2 ?_⟩
  · rw [aux_sym_5952, show (aux_sym_5776 α α')ᵀ = aux_sym_5776 αᵀ α'ᵀ by rw [aux_eq_lem_4751, aux_eq_lem_4751, transpose_add, aux_lem_2742, aux_lem_2742], aux_eq_lem_1489, aux_eq_lem_1489,
      SymplecticGroup.mem_iff.1 h.1, SymplecticGroup.mem_iff.1 h'.1]
  · conv_rhs => rw [← one_mul (aux_sym_7288.G.aux_sym_154 _ _ ℚ), ← aux_eq_lem_3011]
    simp only [aux_eq_lem_4751, add_mul, aux_eq_lem_9443 (aux_lem_3359 _), q.1 h.2, q.1 h'.2, one_mul]
theorem aux_lem_23640 {α β : AuxNs196 (g + r) ℚ} (h : aux_decl_405 α) (h' : aux_decl_405 β) : aux_decl_405 (α * β) :=
  ⟨mul_mem h.1 h'.1, fun j => by rw [← mulVec_mulVec, h'.2, h.2]⟩

theorem aux_lem_31183 : auxDef_13784 := by
  rintro ⟨fr, -, -, ⟨m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, -, aux_sym_4723, -⟩, -⟩ aux_sym_629 aux_sym_6672 g r
  obtain ⟨c, aux_sym_6672⟩ := aux_sym_6672 (g + g) (r + r)
  have k := aux_sym_6390.Poly.const (Fintype.card (aux_sym_6975 ((g + g) + (r + r))))
  have p := (aux_sym_6390.Poly.aux_decl_6.add (.const 2)).pow c
  obtain ⟨e, he⟩ := k.mul ((k.mul (p.mul .aux_decl_6)).mul (k.mul ((k.mul ((aux_sym_6390.Poly.const 1).mul p)).mul (.const 1))))
  refine ⟨e, fun α α' D 𝔲 Y T T' h h' ⟨aux_sym_1531, Z, aux_sym_5944⟩ ⟨_, Z', hZ'⟩ _ ⟨𝔮, N, n1, aux_sym_6544, ⟨δ, hδ, aux_sym_1186⟩, aux_sym_9071⟩ => ?_⟩
  have hμ := aux_lem_12138 h h'
  have h_step_24211 := aux_sym_6390.det_lem_19 hμ
  have aux_sym_3191 : ∀ {A : AuxNs196 (g + r) ℚ}, aux_decl_405 A → aux_sym_2832.toC A * (aux_sym_2832.toC A)⁻¹ = 1 := fun {A} h =>
    mul_nonsing_inv _ ((Rat.castHom ℂ).map_det A ▸ (aux_sym_6390.det_lem_19 h).map (Rat.castHom ℂ))
  have act : ∀ T ∈ aux_sym_10858 g r, ∀ T' ∈ aux_sym_10858 g r, complexDef_601 (aux_sym_5776 α α') (aux_sym_2836 T T') = aux_sym_2836 (complexDef_601 α T) (complexDef_601 α' T') :=
    fun T a T' a' => by
      obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := (aux_sym_3185 g r T a).2.2.2 α h
      obtain ⟨aux_sym_5404, aux_sym_9087, -⟩ := (aux_sym_3185 g r T' a').2.2.2 α' h'
      have c1 := ((aux_sym_629 g r g r).1 _ _).1.2 ⟨a, a'⟩
      have c2 := ((aux_sym_629 g r g r).1 _ _).1.2 ⟨aux_sym_8407, aux_sym_5404⟩
      obtain ⟨aux_sym_7089, aux_sym_4226, -⟩ := (aux_sym_3185 _ _ _ c1).2.2.2 _ hμ
      refine aux_lem_13777 aux_sym_3185 aux_sym_7089 c2 ?_
      rw [aux_sym_4226, ((aux_sym_629 g r g r).1 _ _).2.2 c1, ((aux_sym_629 g r g r).1 _ _).2.2 c2, aux_sym_6691, aux_sym_9087,
        show aux_sym_2832.toC (aux_sym_5776 α α') = aux_sym_5776 (aux_sym_2832.toC α) (aux_sym_2832.toC α') from eq_of_ring_hom_lem_77 (Rat.castHom ℂ) _ _,
        inv_eq_right_inv (B := aux_sym_5776 (aux_sym_2832.toC α)⁻¹ (aux_sym_2832.toC α')⁻¹) (by rw [aux_eq_lem_1489, aux_sym_3191 h, aux_sym_3191 h', aux_eq_lem_3011]), aux_eq_lem_1489, aux_eq_lem_1489]
  obtain ⟨hT, hT'⟩ := ((aux_sym_629 g r g r).1 _ _).1.1 aux_sym_6544.1
  obtain ⟨h_step_15204, aux_sym_4629⟩ := aux_sym_6390.exists_of_det_lem_2 h_step_24211 𝔮
  have aux_sym_9054 : aux_sym_10647 D (aux_sym_5776 α α') := ⟨aux_sym_1531, aux_sym_5776 Z Z', (eq_of_ring_hom_lem_77 (Int.castRingHom ℚ) _ _).trans (by
    erw [aux_sym_5944, hZ']; rw [aux_eq_lem_4751, aux_eq_lem_4751, aux_sym_7291, aux_sym_7291, smul_add])⟩
  have hν := aux_lem_23640 hμ ((aux_sym_1112 _ _).2.2.1 _ (aux_sym_7288.G.aux_lem_7420 hδ)).1
  obtain ⟨γ, hγ, aux_sym_10448⟩ := aux_sym_6672 _ D hν (by simpa only [aux_eq_lem_9282, one_mul] using aux_lem_16410 aux_sym_9054 1 δ⁻¹.1)
  obtain ⟨E, aux_sym_5432, -, ib⟩ := aux_sym_8780.1 (aux_sym_10448.mono (Nat.pow_le_pow_left (show D + 2 ≤ D + N + 2 by omega) c))
  refine ⟨h_step_15204, (D + N + 2) ^ e, by push_cast; gcongr, act T hT T' hT' ▸ (((aux_sym_4723 _ _ _ hμ).2.2.2 _ _ aux_sym_4629).2.2 _ aux_sym_6544.1).2.1 aux_sym_6544,
    ⟨γ, hγ, fun A hA => ?_⟩, fun T₀ h0 T₁ h1 ad => ?_⟩
  · rw [← aux_sym_6390.eq_of_det_lem_62 h_step_24211 A] at hA ⊢
    show aux_sym_6390.auxDef_9545 (aux_sym_5776 α α') ((aux_sym_5776 α α')⁻¹ * A * aux_sym_5776 α α') ∈ _
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (aux_sym_1186 ((aux_sym_4629 _).2 hA)))
    rintro A ⟨a1, B, a2, a3⟩
    show aux_sym_5776 α α' * A * (aux_sym_5776 α α')⁻¹ ∈ Submodule.span ℚ _
    have aux_sym_10280 : (E : ℚ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_5432.ne'
    refine (Submodule.smul_mem_iff _ (mul_ne_zero aux_sym_10280 aux_sym_10280)).1 (Submodule.subset_span ⟨h_step_15204.smul_mem _ ((aux_sym_4629 A).1 a1), ?_⟩)
    obtain ⟨B', aux_sym_8407, aux_sym_6691⟩ := ((ib.mul (aux_sym_6390.aux_sym_4484.mono ⟨B, a2, a3⟩ (Nat.le_add_left N D))).mul
      ((aux_lem_29001.mul ib.aux_sym_79).mul aux_lem_29001).aux_sym_191).mono (he (D + N))
    refine ⟨B', aux_sym_8407, aux_sym_6691.trans ?_⟩
    have h_step_46040 := aux_sym_6390.det_lem_19 ((aux_sym_1112 _ _).2.2.1 _ hδ).1
    rw [transpose_smul, mul_smul_comm, smul_mul_assoc (E : ℚ) (J _ ℚ * _), ← smul_neg,
      ← aux_lem_970 (aux_lem_23640 ((aux_sym_1112 _ _).2.2.1 _ hγ).1 hν).1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, aux_sym_6390.aux_eq_lem_16242, aux_sym_6390.aux_eq_lem_16242, inv_inv,
      ← aux_sym_6390.aux_eq_lem_16242 δ]
    show _ = _ * ((E * E : ℚ) • (aux_sym_5776 α α' * A * (aux_sym_5776 α α')⁻¹)) * _
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, nonsing_inv_mul_cancel_left _ _ h_step_46040]
  · rw [← (((aux_sym_4723 _ _ _ h).2.2.2 _ _ ((aux_sym_4723 _ _ _ h).2.1 𝔲)).2.2 T hT).2.2.1] at h0
    obtain ⟨T₀, h0, rfl⟩ := h0
    obtain ⟨aux_sym_8407, -, aux_sym_6691⟩ := (aux_sym_3185 g r T₁ h1).2.2.2 _ (aux_sym_4723 _ _ _ h').1
    have aux_sym_5404 := aux_sym_6691 _ h'
    rw [mul_nonsing_inv _ (aux_sym_6390.det_lem_19 h'), ((fr.hL2 _).2.2.1 _).1] at aux_sym_5404
    rw [aux_sym_5404, ← (((aux_sym_4723 _ _ _ h').2.2.2 _ _ ((aux_sym_4723 _ _ _ h').2.2.1 𝔲 T' hT')).2.2 T' hT').2.2.1]
    refine ⟨_, aux_sym_9071 T₀ h0 _ aux_sym_8407 ?_, rfl⟩
    have aux_sym_9087 := (((aux_sym_4723 _ _ _ (aux_sym_4723 _ _ _ hμ).1).2.2.2 _ _ (aux_sym_6390.aux_lem_2776 h_step_24211 aux_sym_4629)).2.2 _ ad.1).2.1 ad
    rwa [aux_sym_5404, ← act _ h0.1 _ aux_sym_8407, ← ((aux_sym_3185 _ _ _ (((aux_sym_629 g r g r).1 _ _).1.2 ⟨h0.1, aux_sym_8407⟩)).2.2.2 _ hμ).2.2 _ (aux_sym_4723 _ _ _ hμ).1,
      nonsing_inv_mul _ h_step_24211, ((fr.hL2 _).2.2.1 _).1] at aux_sym_9087

end aux_sym_2832.aux_sym_6662
