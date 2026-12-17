import Proofs.Matrix.MatrixDetSubmoduleEq49
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_6390
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {k m n : Type}
theorem push {V : Type} [AddCommGroup V] [Module ℚ V] {U : Submodule ℚ (Matrix m n ℚ)} {N : ℕ} (h : AuxNs4273 U N)
    (Ψ : Matrix m n ℚ →ₗ[ℚ] V) {s : Set V} (hs : ∀ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) → aux_sym_10749 ℚ B ∈ U → Ψ (aux_sym_10749 ℚ B) ∈ s) :
    ∀ A ∈ U, Ψ A ∈ Submodule.span ℚ s := fun _ hA => Submodule.span_le (p := (Submodule.span ℚ s).comap Ψ) |>.2
  (by rintro _ ⟨hB, B, h1, rfl⟩; exact Submodule.subset_span (hs B h1 hB)) (h hA)
theorem card_le_of_matrix_lem_7 [Fintype m] {A : Matrix k m ℤ} {B : Matrix m n ℤ} {X Y : ℕ} (h : ∀ i j, |A i j| ≤ X)
    (h' : ∀ i j, |B i j| ≤ Y) (i j) : |(A * B) i j| ≤ (Fintype.card m * (X * Y) : ℕ) := aux_le_lem_5930 (h i) fun l => h' l j
theorem trace_card_le_of_matrix_lem_3 [Fintype m] [Fintype n] {A B : Matrix m n ℤ} {X Y : ℕ} (h : ∀ i j, |A i j| ≤ X)
    (h' : ∀ i j, |B i j| ≤ Y) : |(Aᵀ * B).trace| ≤ (Fintype.card (m × n) * (X * Y) : ℕ) :=
  aux_eq_lem_5330 A B ▸ aux_le_lem_5930 (fun _ => h _ _) fun _ => h' _ _
theorem card_le_of_matrix_lem_10 [Fintype m] {A : Matrix k m ℝ} {B : Matrix m n ℝ} {X Y : ℝ} (h : ∀ i j, |A i j| ≤ X)
    (h' : ∀ i j, |B i j| ≤ Y) (i j) : |(A * B) i j| ≤ Fintype.card m * (X * Y) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (X * Y) fun l _ => ?_).trans_eq (by simp))
  rw [abs_mul]
  exact mul_le_mul (h i l) (h' l j) (abs_nonneg _) ((abs_nonneg _).trans (h i l))
def matrixLinearMapDef : Matrix m n ℚ →ₗ[ℚ] Matrix m n ℝ := (Algebra.linearMap ℚ ℝ).mapMatrix
theorem eq_of_matrix_lem_533 (x : Matrix m n ℚ) : aux_sym_4062 x = matrixLinearMapDef x := rfl
theorem eq_of_matrix_lem_110 (c : ℚ) (x : Matrix m n ℚ) : matrixLinearMapDef (c • x) = (c : ℝ) • matrixLinearMapDef x := by rw [map_smul, Rat.cast_smul_eq_qsmul]
theorem mem_of_matrix_lem_39 {K : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℚ} (h : x ∈ K) : aux_sym_4062 x ∈ aux_sym_9204 ℝ K :=
  Submodule.subset_span ⟨x, h, rfl⟩
theorem of_matrix_submodule_lem_3 {K V : Type} [Field K] [AddCommGroup V] [Module K V] {U : Submodule ℚ (Matrix m n ℚ)} (N : Submodule K V)
    (T : Matrix m n K →ₗ[K] V) (h : ∀ x ∈ U, T (x.map (Rat.cast : ℚ → K)) ∈ N) : ∀ x ∈ aux_sym_9204 K U, T x ∈ N := fun _ hx =>
  Submodule.span_le (p := N.comap T) |>.2 (Set.image_subset_iff.2 h) hx
theorem mem_of_matrix_submodule_lem_4 {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℂ} (h : Y ∈ aux_sym_9204 ℂ U) (c : ℂ) : (c • Y).map re ∈ aux_sym_9204 ℝ U := by
  induction h using Submodule.span_induction generalizing c with
  | mem Y h =>
    obtain ⟨x, hx, rfl⟩ := h
    exact Set.mem_of_eq_of_mem (Matrix.ext fun i j => by simp [aux_sym_4062]) ((aux_sym_9204 ℝ U).smul_mem c.re (mem_of_matrix_lem_39 hx))
  | zero => exact Set.mem_of_eq_of_mem (Matrix.ext fun i j => by simp) (aux_sym_9204 ℝ U).zero_mem
  | add x y _ _ hx hy =>
    exact Set.mem_of_eq_of_mem (by rw [smul_add]; rfl) ((aux_sym_9204 ℝ U).add_mem (hx c) (hy c))
  | smul a x _ hx => exact smul_smul c a x ▸ hx (c * a)
theorem aux_le_lem_1097 {A : Matrix m n ℚ} {B : Matrix m n ℤ} {q Y : ℕ} (h : matrixLinearMapDef_9 ℚ B = (q : ℚ) • A)
    (hA : ∀ i j, |aux_sym_4062 A i j| ≤ Y) (i j) : |B i j| ≤ (q * Y : ℕ) := by
  have h1 : (B i j : ℚ) = q * A i j := congrFun (congrFun h i) j
  have h0 : |(A i j : ℝ)| ≤ Y := hA i j
  have h2 : |A i j| ≤ Y := by exact_mod_cast h0
  have h3 : |(B i j : ℚ)| ≤ q * Y := by
    rw [h1, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  exact_mod_cast h3
end
theorem aux_le_lem_7728 (i j) : |J (Fin g) ℤ i j| ≤ (1 : ℕ) := by
  rcases i with i | i <;> rcases j with j | j <;> simp [J, one_apply] <;> split_ifs <;> simp
theorem aux_eq_lem_13354 (K : Type) [CommRing K] : aux_sym_10749 K (J (Fin g) ℤ) = J (Fin g) K := by
  ext (i | i) (j | j) <;> simp [J, one_apply]
theorem eq_of_ring_hom_lem_183 {K K' : Type} [Field K] [Field K'] (f : K →+* K') (x y : aux_sym_8656 g r K) :
    (aux_sym_6869 x y).map f = aux_sym_6869 (x.map f) (y.map f) := by
  have aux_sym_5952 : (J (Fin g) K).map f = J (Fin g) K' := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
  simp only [aux_sym_6869, Matrix.map_sub _ (map_sub f), Matrix.map_mul, aux_sym_5952, transpose_map]
theorem aux_eq_lem_13702 (x y : aux_sym_8656 g r ℚ) : matrixLinearMapDef (aux_sym_6869 x y) = aux_sym_6869 (matrixLinearMapDef x) (matrixLinearMapDef y) := eq_of_ring_hom_lem_183 (Rat.castHom ℝ) x y
theorem mem_of_submodule_lem_44 {B : Submodule ℚ (aux_sym_8656 g r ℚ)} {L : Sub r} (h : ∀ v ∈ B, ∀ v' ∈ B, aux_sym_6869 v v' ∈ L) :
    ∀ x ∈ aux_sym_9204 ℝ B, ∀ y ∈ aux_sym_9204 ℝ B, aux_sym_6869 x y ∈ aux_sym_9204 ℝ L := fun x hx => of_matrix_submodule_lem_3 _ (matrixLinearMapDef_5 ℝ x) fun y hy =>
  of_matrix_submodule_lem_3 _ ((matrixLinearMapDef_5 ℝ).flip (aux_sym_4062 y)) (fun z hz => Set.mem_of_eq_of_mem (aux_eq_lem_13702 z y).symm (mem_of_matrix_lem_39 (h z hz y hy))) x hx

theorem aux_decl_453 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_10256 : aux_sym_3740) (s1 : AuxNs238) (aux_sym_7098 : aux_sym_9301) (aux_sym_9858 : aux_sym_448) (aux_sym_4813 : aux_sym_7618) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_6905 : finrankComplexDef_5)
    (g r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ f, Poly f ∧ ∀ (𝔨 𝔪 : Lie (g + r)) T (γ : aux_sym_5458 g) b s N, s.IsSymm →
      aux_sym_8668 (aux_sym_175 (aux_sym_345 γ.1) b s) 𝔨 𝔪 → AuxNs4273 𝔪.toSubmodule N → aux_sym_5787 𝔨 T → AuxNs143 c (aux_sym_358 T) → aux_sym_237 g r ∈ 𝔨.normalizer →
      AuxNs4273 (aux_decl_421 𝔨).toSubmodule (f N) ∧ AuxNs4273 (aux_decl_233 𝔨) (f N) ∧ AuxNs4273 (aux_decl_287 𝔨) (f N) := by
  obtain ⟨c1, hc1, h4⟩ := aux_sym_9858 g c hc
  obtain ⟨c2, aux_sym_514, h1⟩ := s1 (aux_sym_6975 g) c1 hc1
  have hc3 : 0 < min (min c1 c2) 1 := by positivity
  obtain ⟨aux_sym_6612, aux_sym_10645, hr0⟩ := aux_sym_27 s1 aux_sym_7098 aux_sym_4813 (aux_sym_6975 g) (aux_sym_6975 g) hc3
  obtain ⟨r1, aux_sym_6641, hr1⟩ := aux_sym_27 s1 aux_sym_7098 aux_sym_4813 (aux_sym_6975 g) (Fin r) hc3
  obtain ⟨aux_sym_1305, aux_sym_781, aux_sym_706⟩ := exists_of_matrix_submodule_lem (aux_sym_852 (g := g) (r := r) m1 ⊥ ⊤ ⊤)
  obtain ⟨f1, aux_sym_3516, hf1⟩ := exists_of_matrix_submodule_lem (aux_sym_852 (g := g) (r := r) m1 ⊥ ⊥ ⊤)
  obtain ⟨f2, pf2, hf2⟩ := exists_of_matrix_submodule_lem (aux_sym_852 (g := g) (r := r) m1 ⊥ ⊥ ⊥)
  have aux_sym_5270 := aux_sym_781.comp (aux_lem_31769 (aux_sym_6975 (g + r) × aux_sym_6975 (g + r)))
  have aux_sym_5336 := aux_sym_3516.comp (aux_lem_31769 (aux_sym_6975 (g + r) × aux_sym_6975 (g + r)))
  have n0 := Poly.const (Fintype.card (aux_sym_6975 g))
  refine ⟨_, ((aux_sym_10645.comp ((Poly.const (Fintype.card (aux_sym_6975 g × aux_sym_6975 g))).mul
      ((n0.mul ((n0.mul ((Poly.const 1).mul aux_sym_5270)).mul (.const 1))).mul aux_sym_5270))).add
    (aux_sym_6641.comp ((Poly.const (Fintype.card (aux_sym_6975 g × Fin r))).mul ((n0.mul ((Poly.const 1).mul aux_sym_5336)).mul aux_sym_5336)))).add
    (pf2.comp (aux_lem_31769 (aux_sym_6975 (g + r) × aux_sym_6975 (g + r)))), fun 𝔨 𝔪 T γ b s N hs aux_sym_4629 hm hN hr hw => ?_⟩
  have hγ := ((aux_sym_1247 g).2.1 γ).1
  have hu := SymplecticGroup.symplectic_det hγ
  have hp := hN.2.1
  obtain ⟨-, a2, a3, -⟩ := aux_sym_6905 g r T hN.1
  obtain ⟨t1, -, -, aux_sym_8421⟩ := a3 𝔨 hp hw
  obtain ⟨n1, aux_sym_6544, -⟩ := (a2 _ _ _ t1).2.1 (aux_sym_8421 hN).1
  have aux_sym_6643 := (h4 _ hr).1
  have aux_sym_3055 := (aux_sym_7098 _ Unit c1 _ _ hc1 aux_sym_6643).1 _ hc3 ((min_le_left _ _).trans (min_le_left _ _))
  have aux_sym_2416 := (aux_sym_7098 _ Unit c2 _ _ aux_sym_514 (h1 _ _ aux_sym_6643).2).1 _ hc3 ((min_le_left _ _).trans (min_le_right _ _))
  have aux_sym_9490 := (aux_sym_7098 (Fin r) Unit 1 1 (fun _ => 1) one_pos ⟨isSymm_one, fun _ => one_pos, fun i j => by
    rw [one_apply]; split_ifs <;> simp, fun m => by simp [dotProduct, sq]⟩).1 _ hc3 (min_le_right _ _)
  have e := aux_lem_18467 hm
  have aux_sym_7635 : γ.1 * γ⁻¹.1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
  have aux_sym_7167 := SymplecticGroup.mem_iff'.1 γ.2
  have aux_sym_4350 := SymplecticGroup.mem_iff.1 γ⁻¹.2
  have hz : aux_sym_10749 ℚ γ⁻¹.1 = (aux_sym_345 γ.1)⁻¹ := (aux_eq_lem_16242 γ).symm
  refine ⟨of_matrix_lem_315 (hr0 _ _ _ _ (J _ ℤ) (J _ ℤ) _ {z | aux_sym_10749 ℚ z ∈ aux_decl_421 𝔨 ∧ ∀ i j, |(γ.1 * z * γ⁻¹.1) i j| ≤ aux_sym_1305 (aux_sym_1352 (aux_sym_6975 (g + r) × aux_sym_6975 (g + r)) N)} _
      aux_sym_3055 aux_sym_2416 (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    of_matrix_lem_315 (hr1 _ _ _ _ (J _ ℤ) 1 _ {z | aux_sym_10749 ℚ z ∈ aux_decl_233 𝔨 ∧ ∀ i j, |(γ.1 * z) i j| ≤ f1 (aux_sym_1352 (aux_sym_6975 (g + r) × aux_sym_6975 (g + r)) N)} _
      aux_sym_3055 aux_sym_9490 (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)), of_matrix_lem_315 (fun x hx => ?_) (Nat.le_add_left _ _)⟩
  · have h2 := (aux_sym_4629 _).1 ((aux_iff_lem_178 m1 hp).1 hx)
    rw [aux_lem_19807 aux_sym_1112 hγ b hs 0 (t1.1 x hx)] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (aux_sym_706 _ _ e) (mulRightLinearMap _ ℚ (aux_sym_345 γ.1) ∘ₗ
      mulLeftLinearMap _ ℚ (aux_sym_345 γ.1)⁻¹ ∘ₗ aux_sym_7430 ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (aux_iff_lem_1656 m1).2 ⟨0, rfl, _, trivial, _, trivial, _, rfl⟩⟩)
    · show x = (aux_sym_345 γ.1)⁻¹ * aux_sym_7430 ℚ _ * aux_sym_345 γ.1
      rw [aux_eq_lem_10056, Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hu, nonsing_inv_mul_cancel_left _ _ hu]
    · obtain ⟨_, rfl, a, -, v, -, S, e1⟩ := (aux_iff_lem_1656 m1).1 hB'.2
      obtain ⟨v', S', aux_sym_8407, -⟩ := aux_decl_16 m1 aux_sym_1112 hγ b hs hp aux_sym_4629 (e1.symm ▸ hB'.1 :)
      have e2 : aux_sym_10749 ℚ (γ⁻¹.1 * aux_sym_7430 ℤ B * γ.1) = (aux_sym_345 γ.1)⁻¹ * aux_sym_7430 ℚ (aux_sym_10749 ℚ B) * aux_sym_345 γ.1 := by
        rw [eq_of_matrix_lem_329, eq_of_matrix_lem_329, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, aux_eq_lem_10056]
        exact (aux_iff_lem_178 m1 hp).2 (aux_sym_6678 m1 hp hw aux_sym_8407).1
      · rw [Matrix.mul_assoc, Matrix.mul_assoc _ γ.1, aux_sym_7635, Matrix.mul_one, ← Matrix.mul_assoc, aux_sym_7635, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x * J (Fin g) ℤ =
        γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x * γ⁻¹.1) * J (Fin g) ℤ) * γ⁻¹.1ᵀ := by
      conv_lhs => rw [← congrArg₂ (fun A B => A * x * B) aux_sym_7167 aux_sym_4350]
      simp only [Matrix.mul_assoc]
    rw [e1, transpose_mul, transpose_mul γ.1ᵀ, transpose_transpose, transpose_transpose, Matrix.mul_assoc,
      trace_mul_comm, Matrix.mul_assoc _ γ.1, Matrix.mul_assoc _ (γ.1 * y)]
    exact trace_card_le_of_matrix_lem_3 (card_le_of_matrix_lem_7 (card_le_of_matrix_lem_7 aux_le_lem_7728 hx.2) aux_le_lem_7728) hy.2
  · refine ⟨_, (aux_sym_10256 g _ _ n1).1 _ (mem_of_matrix_lem_39 hx), ?_⟩
    have e1 : (aux_sym_9137 (aux_sym_358 T))⁻¹ = -(aux_sym_822 (aux_sym_358 T) * J (Fin g) ℝ) := Matrix.inv_eq_right_inv (by
      rw [aux_sym_9137, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (aux_sym_822 _), ((l1 g).1 _ hr.1).1, neg_one_mul, mul_neg,
        J_squared, neg_neg])
    rw [e1, aux_sym_9137, aux_eq_lem_13354]
    simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
  · have h2 := (aux_sym_4629 _).1 ((aux_iff_lem_2098 m1).1 hx)
    rw [aux_lem_6682 aux_sym_1112 hγ b hs] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (hf1 _ _ e) (mulLeftLinearMap _ ℚ (aux_sym_345 γ.1)⁻¹ ∘ₗ aux_sym_9334 ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (aux_iff_lem_1656 m1).2 ⟨0, rfl, 0, rfl, _, trivial, _, rfl⟩⟩)
    · rw [LinearMap.comp_apply, aux_eq_lem_14516, zero_smul, add_zero]
      exact (nonsing_inv_mul_cancel_left _ _ hu).symm
    · obtain ⟨_, rfl, _, rfl, v, -, S, e1⟩ := (aux_iff_lem_1656 m1).1 hB'.2
      obtain ⟨v', S', aux_sym_8407, -, aux_sym_6691⟩ := aux_decl_16 m1 aux_sym_1112 hγ b hs hp aux_sym_4629 (e1.symm ▸ hB'.1 :)
      have e2 : aux_sym_10749 ℚ (γ⁻¹.1 * aux_sym_9334 ℤ B) = (aux_sym_345 γ.1)⁻¹ * aux_sym_9334 ℚ (aux_sym_10749 ℚ B) := by rw [eq_of_matrix_lem_329, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, aux_eq_lem_14516, ← (aux_sym_6691 rfl rfl).1]
        exact (aux_sym_6678 m1 hp hw aux_sym_8407).2.1
      · rw [← Matrix.mul_assoc, aux_sym_7635, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x = γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_7167]
    rw [Matrix.mul_one, e1, transpose_mul γ.1ᵀ, transpose_transpose, Matrix.mul_assoc]
    exact trace_card_le_of_matrix_lem_3 (card_le_of_matrix_lem_7 aux_le_lem_7728 hx.2) hy.2
  · refine ⟨_, Submodule.neg_mem _ (aux_sym_6544 x hx).1, ?_⟩
    rw [aux_sym_9137, aux_eq_lem_13354, aux_sym_10749, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc (J _ _)]
  · have h2 := (aux_sym_4629 _).1 ((aux_iff_lem_1600 m1).1 hx)
    rw [aux_lem_6682 aux_sym_1112 hγ b hs] at h2
    simp only [Matrix.mul_zero, zero_smul, add_zero, aux_eq_zero_lem_1303, mul_zero] at h2
    refine Set.mem_of_eq_of_mem (aux_eq_lem_6813 0 0 0 x).symm (push (hf2 _ _ e) (aux_sym_8803 ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (aux_iff_lem_1656 m1).2 ⟨0, rfl, 0, rfl, 0, rfl, _, rfl⟩⟩)
    obtain ⟨_, rfl, _, rfl, _, rfl, S, e1⟩ := (aux_iff_lem_1656 m1).1 hB'.2
    obtain ⟨v', S', aux_sym_8407, -, aux_sym_6691⟩ := aux_decl_16 m1 aux_sym_1112 hγ b hs hp aux_sym_4629 (e1.symm ▸ hB'.1 :)
    refine ⟨?_, aux_sym_8803 ℤ B, fun i j => hB _ _, rfl⟩
    rw [← e1, aux_eq_lem_6813, ← (aux_sym_6691 rfl rfl).2 rfl]
    exact (aux_sym_6678 m1 hp hw aux_sym_8407).2.2

end aux_sym_2832.aux_sym_6390
