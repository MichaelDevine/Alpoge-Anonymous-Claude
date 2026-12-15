import Proofs.MatrixLinear.MatrixLinearNs748FinrankLePred22

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs748
open Matrix MatrixLinearNs2372

def MatrixLinearNs1146 {m n : Type} (Y k : ℕ) (M : Matrix m n ℚ) : Prop := ∀ i j, ∃ z : ℤ, |z| ≤ (Y + 2) ^ k ∧ (z : ℚ) = M i j
section
variable {l m n : Type} {Y a b : ℕ} {A B : Matrix m n ℚ}
theorem MatrixLinearNs1146.mono (h : MatrixLinearNs1146 Y a A) (hab : a ≤ b) : MatrixLinearNs1146 Y b A := fun i j =>
  (h i j).imp fun _ hz => ⟨hz.1.trans (pow_le_pow_right₀ (by omega) hab), hz.2⟩
theorem MatrixLinearNs1146.mvpoly_poly_eq_lem_20 : MatrixLinearNs1146 Y a (0 : Matrix m n ℚ) := fun _ _ => ⟨0, abs_zero.trans_le (by positivity), rfl⟩
theorem MatrixLinearNs1146.mvpoly_poly_eq_lem [DecidableEq m] : MatrixLinearNs1146 Y 0 (1 : Matrix m m ℚ) := fun i j => by
  by_cases h : i = j
  · exact ⟨1, by simp, by rw [h, Matrix.one_apply_eq, Int.cast_one]⟩
  · exact ⟨0, by simp, by simp [h]⟩
theorem MatrixLinearNs1146.mvpoly_poly_eq_lem_14 (h : MatrixLinearNs1146 Y a A) : MatrixLinearNs1146 Y a (-A) := fun i j => by
  obtain ⟨z, h1, h2⟩ := h i j
  exact ⟨-z, by rwa [abs_neg], by rw [Int.cast_neg, h2, Matrix.neg_apply]⟩
theorem MatrixLinearNs1146.mvpoly_poly_eq_lem_4 (h : MatrixLinearNs1146 Y a A) : MatrixLinearNs1146 Y a Aᵀ := fun i j => h j i
theorem MatrixLinearNs1146.smul {z : ℤ} (hz : |z| ≤ (Y + 2) ^ a) (h : MatrixLinearNs1146 Y b A) : MatrixLinearNs1146 Y (a + b) ((z : ℚ) • A) := fun i j => by
  obtain ⟨y, h1, h2⟩ := h i j
  exact ⟨z * y, by rw [abs_mul, pow_add]; gcongr, by rw [Int.cast_mul, h2, Matrix.smul_apply, smul_eq_mul]⟩
theorem MatrixLinearNs1146.core_arithmetic_prop_lem_8 [Fintype l] {f : l → Matrix m n ℚ} (h : ∀ k, MatrixLinearNs1146 Y a (f k)) : MatrixLinearNs1146 Y (Fintype.card l + a) (∑ k, f k) := fun i j => by
  choose z h1 h2 using fun k => h k i j
  refine ⟨∑ k, z k, (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => h1 k).trans ?_),
    by simp only [Int.cast_sum, h2, Matrix.sum_apply]⟩
  rw [nsmul_eq_mul, pow_add]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (Nat.lt_pow_self (by omega : 1 < Y + 2)).le
theorem MatrixLinearNs1146.add (h : MatrixLinearNs1146 Y a A) (h' : MatrixLinearNs1146 Y a B) : MatrixLinearNs1146 Y (2 + a) (A + B) := by
  simpa using MatrixLinearNs1146.core_arithmetic_prop_lem_8 (f := ![A, B]) (Fin.forall_fin_two.2 ⟨h, h'⟩)
theorem MatrixLinearNs1146.mul [Fintype m] {A : Matrix l m ℚ} (h : MatrixLinearNs1146 Y a A) (h' : MatrixLinearNs1146 Y b B) : MatrixLinearNs1146 Y (Fintype.card m + (a + b)) (A * B) := by
  rw [show A * B = ∑ k, of fun i j => A i k * B k j by ext; simp [Matrix.mul_apply, Matrix.sum_apply]]
  refine MatrixLinearNs1146.core_arithmetic_prop_lem_8 fun k i j => ?_
  obtain ⟨z, h1, h2⟩ := h i k
  obtain ⟨y, h3, h4⟩ := h' k j
  exact ⟨z * y, by rw [abs_mul, pow_add]; gcongr, by rw [Int.cast_mul, h2, h4, of_apply]⟩
theorem MatrixLinearNs1146.J (g : ℕ) : MatrixLinearNs1146 Y 0 (J (Fin g) ℚ) := by
  rintro (i | i) (j | j)
  exacts [MatrixLinearNs1146.mvpoly_poly_eq_lem_20 i j, MatrixLinearNs1146.mvpoly_poly_eq_lem.mvpoly_poly_eq_lem_14 i j, MatrixLinearNs1146.mvpoly_poly_eq_lem i j, MatrixLinearNs1146.mvpoly_poly_eq_lem_20 i j]
theorem MatrixLinearNs1146.int {z : Matrix m n ℤ} (h : ∀ i j, |z i j| ≤ Y) : MatrixLinearNs1146 Y 1 (z.map Int.cast) := fun i j =>
  ⟨z i j, by have := h i j; rw [pow_one]; omega, rfl⟩
theorem MatrixLinearNs1146.core_arithmetic_eq_lem_17920 {g r : ℕ} (d : ℚ) {x : AbelianHeightsNs14 g ℚ} {v : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ} {v' S c e} (h1 : MatrixLinearNs1146 Y a (d • x)) (h2 : MatrixLinearNs1146 Y a (d • v))
    (h3 : MatrixLinearNs1146 Y a (d • v')) (h4 : MatrixLinearNs1146 Y a (d • S)) (h5 : MatrixLinearNs1146 Y a (d • c)) (core_arithmetic_eq_lem_23628 : MatrixLinearNs1146 Y a (d • e)) :
    MatrixLinearNs1146 Y a (d • core_arithmetic_eq_lem_17920 x v v' S c e) := fun i j => by
  have h0 : ∃ z : ℤ, |z| ≤ (Y + 2) ^ a ∧ (z : ℚ) = d • (0 : ℚ) := ⟨0, abs_zero.trans_le (by positivity), by simp⟩
  show ∃ z : ℤ, _ ∧ _ = d • fromBlocks x (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 e) ((matrix_linear_eq_lem_9940 g r).symm i) ((matrix_linear_eq_lem_9940 g r).symm j)
  rcases (matrix_linear_eq_lem_9940 g r).symm i with i | i | i <;> rcases (matrix_linear_eq_lem_9940 g r).symm j with j | j | j
  exacts [h1 i j, h0, h2 i j, h3 i j, h5 i j, h4 i j, h0, h0, core_arithmetic_eq_lem_23628 i j]
theorem MatrixLinearNs1146.combinatorics_graph_eq_lem_20 {g r q q' : ℕ} {v : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ} {s : MatrixLinearNs1734 r ℤ} (h0 : 0 < q) (hq : q ≤ Y) (h_deriv_hyp_28 : 0 < q') (hq' : q' ≤ Y)
    (core_arithmetic_eq_lem_15176 : ∀ i j, |v i j| ≤ Y) (hs : ∀ i j, |s i j| ≤ Y) :
    MatrixLinearNs1146 Y (2 * Fintype.card (artinGaloisDef_1040 g) + 7) ((2 * q * q * q' : ℚ) • combinatorics_graph_eq_lem_20 1 (matrixMatrixDef_222 q v) (matrixMatrixDef_222 q' s)) := by
  have e : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have e' : (q' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h_deriv_hyp_28.ne'
  have s1 : ∀ {m n : Type} {a : ℕ} {A : Matrix m n ℚ} (x : ℕ), x ≤ Y + 2 → MatrixLinearNs1146 Y a A → MatrixLinearNs1146 Y (1 + a) ((x : ℚ) • A) :=
    fun x hx h => MatrixLinearNs1146.smul (z := x) (by rw [pow_one, Nat.abs_cast]; exact_mod_cast hx) h
  have s2 : ∀ (m : Type) [DecidableEq m], MatrixLinearNs1146 Y (2 * Fintype.card (artinGaloisDef_1040 g) + 7) ((2 * q * q * q' : ℚ) • (1 : Matrix m m ℚ)) :=
    fun m _ => by
      simpa only [mul_smul, Nat.cast_ofNat] using
        (s1 2 (by omega) (s1 q (by omega) (s1 q (by omega) (s1 q' (by omega) MatrixLinearNs1146.mvpoly_poly_eq_lem)))).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)
  have witt_subspace_eq_lem_2272 : MatrixLinearNs1146 Y 4 ((2 * q * q * q' : ℚ) • matrixMatrixDef_222 q v) := by
    convert s1 2 (by omega) (s1 q (by omega) (s1 q' (by omega) (MatrixLinearNs1146.int core_arithmetic_eq_lem_15176))) using 1
    simp only [matrixMatrixDef_222, smul_smul]
    congr 1
    push_cast
    field_simp
  refine MatrixLinearNs1146.core_arithmetic_eq_lem_17920 _ (s2 _) (witt_subspace_eq_lem_2272.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)) ?_ ?_ (s2 _) (s2 _)
  · rw [Matrix.mul_one, smul_neg, ← Matrix.smul_mul, ← transpose_smul]
    exact (witt_subspace_eq_lem_2272.mvpoly_poly_eq_lem_4.mul (MatrixLinearNs1146.J g)).mvpoly_poly_eq_lem_14.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)
  · convert ((s1 2 (by omega) (s1 q (by omega) (s1 q (by omega) (MatrixLinearNs1146.int hs)))).mono
      (by omega : _ ≤ 2 * Fintype.card (artinGaloisDef_1040 g) + 5)).add
        ((s1 q' (by omega) (((MatrixLinearNs1146.int core_arithmetic_eq_lem_15176).mvpoly_poly_eq_lem_4.mul (MatrixLinearNs1146.J g)).mul (MatrixLinearNs1146.int core_arithmetic_eq_lem_15176))).mvpoly_poly_eq_lem_14.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)) using 1
    · omega
    · simp only [matrixMatrixDef_222, smul_sub, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sub_eq_add_neg]
      congr 2 <;> push_cast <;> field_simp
end

theorem sum_eq_of_finrank_submodule_lem_2 {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {X : ℕ} (h : MatrixLinearNs1724 U X) :
    ∃ f : Fin (Module.finrank ℚ (Matrix m n ℚ)) → Matrix m n ℚ, (∀ i, f i ∈ U ∧ MatrixLinearNs1146 X 1 (f i)) ∧
      ∀ w ∈ U, ∃ x : _ → ℚ, ∑ i, x i • f i = w := by
  obtain ⟨f, h1, h2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A}
  refine ⟨fun i => if h : i.1 < _ then f ⟨i, h⟩ else 0, fun i => ?_, fun w hw =>
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (Submodule.span_mono ?_ (h2.ge (h hw)))⟩
  · dsimp only
    split_ifs with hi
    · obtain ⟨h3, B, h4, h5⟩ := h1 ⟨i, hi⟩
      exact ⟨h3, h5 ▸ MatrixLinearNs1146.int h4⟩
    · exact ⟨U.zero_mem, MatrixLinearNs1146.mvpoly_poly_eq_lem_20⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨⟨i, i.2.trans_le (Submodule.finrank_le _)⟩, dif_pos i.2⟩
theorem submodule_mem_lem_84 {V M : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup M] [Module ℚ M] (W : Submodule ℚ M) (f : V → M)
    (hf : ∀ x y (t : ℚ), f x + t • f y = f (x + t • y)) {s : Set V} (h : ∀ x ∈ s, f x ∈ W) :
    ∀ x ∈ Submodule.span ℚ s, f x ∈ W := fun x hx => by
  have h0 : f 0 = 0 := by simpa using hf 0 0 1
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact h0 ▸ W.zero_mem
  | add x y _ _ hx hy => simpa only [hf, one_smul ℚ y] using W.add_mem hx (W.smul_mem 1 hy)
  | smul t x _ hx =>
    have := hf 0 x t
    rw [h0, zero_add, zero_add] at this
    exact this ▸ W.smul_mem t hx
theorem SubmoduleMatrixAbsStruct2 (matrix_linear_eq_lem_11546 : SubmoduleAbsSumStruct) (κ : Type) [Fintype κ] (k : ℕ) : ∃ c, ∀ (ε : Type) (X : ℕ) (A : Matrix ε κ ℚ), MatrixLinearNs1146 X k A →
    ∀ x, A *ᵥ x = 0 → x ∈ Submodule.span ℚ {y | A *ᵥ y = 0 ∧ ∀ i, ∃ z : ℤ, |z| ≤ (X + 2) ^ c ∧ (z : ℚ) = y i} := by
  obtain ⟨e, he⟩ := matrix_linear_eq_lem_11546 κ
  refine ⟨(k + 2) * e, fun ε X A hA x hx => ?_⟩
  choose B h1 h2 using hA
  refine Submodule.span_mono ?_ ((he ε ((X + 2) ^ k) B 0 fun i => ⟨abs_zero.trans_le (Int.natCast_nonneg _),
    fun j => by exact_mod_cast h1 i j⟩).1 x
    fun i => by simp only [h2]; exact congrFun hx i)
  rintro _ ⟨z, h3, h4, rfl⟩
  refine ⟨funext fun i => ?_, fun i => ⟨z i, (h3 i).trans ?_, rfl⟩⟩
  · simp only [mulVec, dotProduct, ← h2, Pi.zero_apply]
    exact_mod_cast h4 i
  · rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ e
    have h5 : (1 : ℤ) ≤ (X + 2) ^ k := one_le_pow₀ (by omega)
    have core_arithmetic_eq_lem_23628 : (3 : ℤ) ≤ (X + 2) ^ 2 := by nlinarith [Int.natCast_nonneg X]
    push_cast
    rw [pow_add]
    nlinarith
def core_arithmetic_exists_lem_302 {g r m n : ℕ} (β : Fin m → AbelianHeightsNs14 g ℚ) (ω : Fin n → OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) :
    Matrix ((artinGaloisDef_1040 g × artinGaloisDef_1040 g) ⊕ Fin n × artinGaloisDef_1040 g × Fin r) (Fin m ⊕ Fin n × Fin n) ℚ :=
  fromBlocks (of fun p i => ((β i)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * β i) p.1 p.2) 0 (of fun p i => (β i * ω p.1) p.2.1 p.2.2)
    (of fun p q => if p.1 = q.1 then -ω q.2 p.2.1 p.2.2 else 0)
theorem sum_iff_lem_94 {g r m n : ℕ} (β : Fin m → AbelianHeightsNs14 g ℚ) (ω : Fin n → OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) (z) : core_arithmetic_exists_lem_302 β ω *ᵥ z = 0 ↔
    PolynomialRingsNs660 (∑ i, z (.inl i) • β i) ∧ ∀ j, ∑ l, z (.inr (j, l)) • ω l = (∑ i, z (.inl i) • β i) * ω j := by
  rw [funext_iff, Sum.forall, PolynomialRingsNs660, ← Matrix.ext_iff, Prod.forall, Prod.forall]
  refine and_congr (forall₂_congr fun p q => Eq.congr_left ?_) (forall_congr' fun j => ?_)
  · simp only [core_arithmetic_exists_lem_302, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, of_apply,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, transpose_sum, transpose_smul, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, mul_comm (z _)]
  · rw [← Matrix.ext_iff, Prod.forall]
    refine forall₂_congr fun p q => ?_
    simp only [core_arithmetic_exists_lem_302, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply,
      Fintype.sum_prod_type_right, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, neg_mul,
      Finset.sum_neg_distrib, Pi.zero_apply, add_neg_eq_zero, Matrix.sum_mul, Matrix.smul_mul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, mul_comm (z _)]
    exact eq_comm
theorem submodule_abs_exists_lem_16 (matrix_linear_eq_lem_11546 : SubmoduleAbsSumStruct) (g r : ℕ) : ∃ c, ∀ (𝔩 : Submodule ℚ (AbelianHeightsNs14 g ℚ)) (U : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)) (X : ℕ),
    MatrixLinearNs1724 𝔩 X → MatrixLinearNs1724 U X → ∀ a ∈ 𝔩, PolynomialRingsNs660 a → (∀ w ∈ U, a * w ∈ U) →
      a ∈ Submodule.span ℚ {a | (a ∈ 𝔩 ∧ PolynomialRingsNs660 a ∧ ∀ w ∈ U, a * w ∈ U) ∧ MatrixLinearNs1146 X c a} := by
  obtain ⟨c, hc⟩ := SubmoduleMatrixAbsStruct2 matrix_linear_eq_lem_11546 (Fin (Module.finrank ℚ (AbelianHeightsNs14 g ℚ)) ⊕
    Fin (Module.finrank ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)) × Fin (Module.finrank ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ))) (Fintype.card (artinGaloisDef_1040 g) + 3)
  refine ⟨Fintype.card (Fin (Module.finrank ℚ (AbelianHeightsNs14 g ℚ))) + (c + 1), fun 𝔩 U X h1 h2 a ha h3 h4 => ?_⟩
  obtain ⟨β, hβ, hβ'⟩ := sum_eq_of_finrank_submodule_lem_2 h1
  obtain ⟨ω, hω, h_step_hyp_25444⟩ := sum_eq_of_finrank_submodule_lem_2 h2
  obtain ⟨x, rfl⟩ := hβ' a ha
  choose y hy using fun j => h_step_hyp_25444 _ (h4 _ (hω j).1)
  have hA := sum_iff_lem_94 β ω
  refine submodule_mem_lem_84 _ (fun z : _ ⊕ _ × _ → ℚ => ∑ i, z (.inl i) • β i) (fun z z' t => by
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc]) ?_
    (Sum.elim x fun q => y q.1 q.2) (hc _ X (core_arithmetic_exists_lem_302 β ω) ?_ _ ((hA _).2 ⟨h3, hy⟩))
  · rintro z ⟨h5, core_arithmetic_eq_lem_23628⟩
    obtain ⟨h7, h_dvd_hyp_98⟩ := (hA z).1 h5
    refine Submodule.subset_span ⟨⟨𝔩.sum_mem fun i _ => 𝔩.smul_mem _ (hβ i).1, h7, fun w hw => ?_⟩, MatrixLinearNs1146.core_arithmetic_prop_lem_8 fun i => ?_⟩
    · obtain ⟨t, rfl⟩ := h_step_hyp_25444 w hw
      rw [Matrix.mul_sum]
      refine U.sum_mem fun j _ => ?_
      rw [Matrix.mul_smul, ← h_dvd_hyp_98]
      exact U.smul_mem _ (U.sum_mem fun l _ => U.smul_mem _ (hω l).1)
    · obtain ⟨u, h_eq_hyp_32, e⟩ := core_arithmetic_eq_lem_23628 (.inl i)
      exact e ▸ MatrixLinearNs1146.smul h_eq_hyp_32 (hβ i).2
  · rintro (p | p) (i | q)
    · exact (((hβ i).2.mvpoly_poly_eq_lem_4.mul (MatrixLinearNs1146.J g)).add ((MatrixLinearNs1146.J g).mul (hβ i).2)).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega) p.1 p.2
    · exact MatrixLinearNs1146.mvpoly_poly_eq_lem_20 p q
    · exact ((hβ i).2.mul (hω p.1).2).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega) p.2.1 p.2.2
    · change ∃ z : ℤ, _ ∧ _ = if p.1 = q.1 then -ω q.2 p.2.1 p.2.2 else 0
      split_ifs
      exacts [(hω _).2.mvpoly_poly_eq_lem_14.mono (by omega) _ _, MatrixLinearNs1146.mvpoly_poly_eq_lem_20 p q]

theorem matrix_linear_eq_of_matrix_lem_990 {m n : Type} (q : ℕ) (z : Matrix m n ℤ) : matrixMatrixDef_222 q (-z) = -matrixMatrixDef_222 q z := by
  ext
  simp [matrixMatrixDef_222]

theorem matrix_linear_eq_lem_6626 (matrix_linear_eq_lem_11546 : SubmoduleAbsSumStruct) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) : IsSubmoduleAbsIffPred18 := by
  intro g r
  obtain ⟨c, hc⟩ := submodule_abs_exists_lem_16 matrix_linear_eq_lem_11546 g r
  refine ⟨Fintype.card (artinGaloisDef_1040 (g + r)) + (Fintype.card (artinGaloisDef_1040 (g + r)) + (2 * Fintype.card (artinGaloisDef_1040 g) + 7 + (Fintype.card (artinGaloisDef_1040 g) + c + 1)) +
    (2 * Fintype.card (artinGaloisDef_1040 g) + 7)), fun 𝔩 𝔢 U L X q q' v₀ s₀ 𝔥 h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 h_step_hyp_48100 _ h A hA => ?_⟩
  have g1 := MatrixLinearNs1146.combinatorics_graph_eq_lem_20 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 h_step_hyp_48100
  have g2 := MatrixLinearNs1146.combinatorics_graph_eq_lem_20 (v := -v₀) (s := -s₀) h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 (by simpa using h_eq_hyp_32) (by simpa using h_step_hyp_48100)
  have e1 : combinatorics_graph_eq_lem_20 1 (matrixMatrixDef_222 q v₀) (matrixMatrixDef_222 q' s₀) * combinatorics_graph_eq_lem_20 1 (matrixMatrixDef_222 q (-v₀)) (matrixMatrixDef_222 q' (-s₀)) = 1 := by
    rw [(((log_sum_prod_exists_lem g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((log_sum_prod_exists_lem g r).1 ℚ).2.1]
    simp [matrix_linear_eq_of_matrix_lem_990, matrixLinearDef_962]
  rw [inv_eq_right_inv e1] at h
  generalize combinatorics_graph_eq_lem_20 1 (matrixMatrixDef_222 q v₀) (matrixMatrixDef_222 q' s₀) = G at *
  generalize combinatorics_graph_eq_lem_20 1 (matrixMatrixDef_222 q (-v₀)) (matrixMatrixDef_222 q' (-s₀)) = G' at *
  have e2 : G' * G = 1 := mul_eq_one_comm.1 e1
  have d0 : (2 * q * q * q' : ℚ) ≠ 0 := by positivity
  generalize hW : Submodule.span ℚ (_ : Set (AbelianHeightsNs14 (g + r) ℚ)) = W
  clear h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 h_step_hyp_48100 matrix_linear_eq_lem_11546 log_sum_prod_exists_lem
  have lin : ∀ (t t' u : ℚ) a a' (v v' : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) S S', G' * linearRecurrenceDef t a v S * G + u • (G' * linearRecurrenceDef t' a' v' S' * G) =
      G' * linearRecurrenceDef (t + u * t') (a + u • a') (v + u • v') (S + u • S') * G := fun t t' u a a' v v' S S' => by
    rw [← ((m1 g r).1 ℚ t t' u a a' v v' S S').1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have base : ∀ (t : ℤ) (a : AbelianHeightsNs14 g ℚ), ∀ v ∈ U, ∀ S ∈ L, |t| ≤ 1 → (a ∈ 𝔩 ⊔ 𝔢 ∧ PolynomialRingsNs660 a ∧ ∀ w ∈ U, a * w ∈ U) → MatrixLinearNs1146 X c a → MatrixLinearNs1146 X 1 v →
      MatrixLinearNs1146 X 1 S → G' * linearRecurrenceDef (t : ℚ) a v S * G ∈ W := fun t a v core_arithmetic_eq_lem_15176 S hS ht ha mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 => by
    have polynomial_rings_exists_lem_690 : MatrixLinearNs1146 X (Fintype.card (artinGaloisDef_1040 g) + c + 1) ((1 : ℚ) • linearRecurrenceDef (t : ℚ) a v S) := by
      refine MatrixLinearNs1146.core_arithmetic_eq_lem_17920 1 ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [one_smul]
      exacts [mvpoly_poly_eq_lem_1986.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), polynomial_rings_eq_lem_4406.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), (polynomial_rings_eq_lem_4406.mvpoly_poly_eq_lem_4.mul (MatrixLinearNs1146.J g)).mvpoly_poly_eq_lem_14.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), polynomial_rings_eq_lem_3516.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega),
        by rw [neg_smul]; exact (MatrixLinearNs1146.smul (a := 0) ht MatrixLinearNs1146.mvpoly_poly_eq_lem).mvpoly_poly_eq_lem_14.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), (MatrixLinearNs1146.smul (a := 0) ht MatrixLinearNs1146.mvpoly_poly_eq_lem).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)]
    choose B core_arithmetic_le_lem_4402 val_fld_2500 using (g2.mul polynomial_rings_exists_lem_690).mul g1
    rw [one_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm] at val_fld_2500
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 ha.1
    rw [← W.smul_mem_iff d0, ← W.smul_mem_iff d0, ← hW]
    refine Submodule.subset_span ⟨Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ((h _).2
      ⟨t, _, v, core_arithmetic_eq_lem_15176, S, hS, ?_, ha.2.1, ⟨x, hx, by rwa [add_sub_cancel_left]⟩, ha.2.2⟩)), of B,
      fun i j => by exact_mod_cast core_arithmetic_le_lem_4402 i j, Matrix.ext val_fld_2500⟩
    rw [← mul_assoc, ← mul_assoc, e1, one_mul, mul_assoc, e1, mul_one]
  have z0 : (0 : AbelianHeightsNs14 g ℚ) ∈ 𝔩 ⊔ 𝔢 ∧ PolynomialRingsNs660 (0 : AbelianHeightsNs14 g ℚ) ∧ ∀ w ∈ U, (0 : AbelianHeightsNs14 g ℚ) * w ∈ U :=
    ⟨zero_mem _, by simp [PolynomialRingsNs660], fun w _ => by simp⟩
  obtain ⟨t, a, v, core_arithmetic_eq_lem_15176, S, hS, e, p1, ⟨b, hb, p2⟩, core_arithmetic_ne_zero_lem_70⟩ := (h A).1 hA
  have abelianHeightsDef_260 := submodule_mem_lem_84 W (fun a => G' * linearRecurrenceDef 0 a (0 : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) 0 * G) (fun x y u => by simp [lin])
    (fun x hx => by simpa using base 0 x 0 U.zero_mem 0 L.zero_mem (by simp) hx.1 hx.2 MatrixLinearNs1146.mvpoly_poly_eq_lem_20 MatrixLinearNs1146.mvpoly_poly_eq_lem_20) a
    (hc (𝔩 ⊔ 𝔢) U X (sup_le (le_trans h1 (Submodule.span_mono fun x hx => And.intro (Submodule.mem_sup_left hx.1) hx.2))
      (le_trans h2 (Submodule.span_mono fun x hx => And.intro (Submodule.mem_sup_right hx.1) hx.2))) h3 a
      (Submodule.mem_sup.2 ⟨b, hb, _, p2, add_sub_cancel _ _⟩) p1 core_arithmetic_ne_zero_lem_70)
  have complexAnalyticDef_38 := submodule_mem_lem_84 W (fun v => G' * linearRecurrenceDef 0 0 v 0 * G) (fun x y u => by simp [lin]) (by
    rintro _ ⟨hx, B, hB, rfl⟩
    simpa using base 0 0 _ hx 0 L.zero_mem (by simp) z0 MatrixLinearNs1146.mvpoly_poly_eq_lem_20 (MatrixLinearNs1146.int hB) MatrixLinearNs1146.mvpoly_poly_eq_lem_20) v (h3 core_arithmetic_eq_lem_15176)
  have complexAnalyticDef_128 := submodule_mem_lem_84 W (fun S => G' * linearRecurrenceDef 0 0 (0 : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) S * G) (fun x y u => by simp [lin]) (by
    rintro _ ⟨hx, B, hB, rfl⟩
    simpa using base 0 0 0 U.zero_mem _ hx (by simp) z0 MatrixLinearNs1146.mvpoly_poly_eq_lem_20 MatrixLinearNs1146.mvpoly_poly_eq_lem_20 (MatrixLinearNs1146.int hB)) S (h4 hS)
  have := W.add_mem (W.add_mem (W.add_mem abelianHeightsDef_260 (W.smul_mem 1 complexAnalyticDef_38)) (W.smul_mem 1 complexAnalyticDef_128))
    (W.smul_mem t (base 1 0 0 U.zero_mem 0 L.zero_mem (by simp) z0 MatrixLinearNs1146.mvpoly_poly_eq_lem_20 MatrixLinearNs1146.mvpoly_poly_eq_lem_20 MatrixLinearNs1146.mvpoly_poly_eq_lem_20))
  simp only [lin] at this
  simp only [mul_zero, add_zero, zero_add, smul_zero, one_smul, Int.cast_one, mul_one, ← e] at this
  rwa [← mul_assoc, ← mul_assoc, e2, one_mul, mul_assoc, e2, mul_one] at this

end OptimalSubvarieties.MatrixLinearNs748
