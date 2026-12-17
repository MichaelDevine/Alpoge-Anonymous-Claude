import Proofs.NumberField.NumberFieldMatrixTrace7

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_2594
open Matrix aux_sym_9078

def aux_sym_4484 {m n : Type} (Y k : ℕ) (M : Matrix m n ℚ) : Prop := ∀ i j, ∃ z : ℤ, |z| ≤ (Y + 2) ^ k ∧ (z : ℚ) = M i j
section
variable {l m n : Type} {Y a b : ℕ} {A B : Matrix m n ℚ}
theorem aux_sym_4484.mono (h : aux_sym_4484 Y a A) (hab : a ≤ b) : aux_sym_4484 Y b A := fun i j =>
  (h i j).imp fun _ hz => ⟨hz.1.trans (pow_le_pow_right₀ (by omega) hab), hz.2⟩
theorem aux_sym_4484.aux_sym_256 : aux_sym_4484 Y a (0 : Matrix m n ℚ) := fun _ _ => ⟨0, abs_zero.trans_le (by positivity), rfl⟩
theorem aux_sym_4484.aux_sym_62 [DecidableEq m] : aux_sym_4484 Y 0 (1 : Matrix m m ℚ) := fun i j => by
  by_cases h : i = j
  · exact ⟨1, by simp, by rw [h, Matrix.one_apply_eq, Int.cast_one]⟩
  · exact ⟨0, by simp, by simp [h]⟩
theorem aux_sym_4484.aux_sym_191 (h : aux_sym_4484 Y a A) : aux_sym_4484 Y a (-A) := fun i j => by
  obtain ⟨z, h1, h2⟩ := h i j
  exact ⟨-z, by rwa [abs_neg], by rw [Int.cast_neg, h2, Matrix.neg_apply]⟩
theorem aux_sym_4484.aux_sym_79 (h : aux_sym_4484 Y a A) : aux_sym_4484 Y a Aᵀ := fun i j => h j i
theorem aux_sym_4484.smul {z : ℤ} (hz : |z| ≤ (Y + 2) ^ a) (h : aux_sym_4484 Y b A) : aux_sym_4484 Y (a + b) ((z : ℚ) • A) := fun i j => by
  obtain ⟨y, h1, h2⟩ := h i j
  exact ⟨z * y, by rw [abs_mul, pow_add]; gcongr, by rw [Int.cast_mul, h2, Matrix.smul_apply, smul_eq_mul]⟩
theorem aux_sym_4484.aux_sym_39 [Fintype l] {f : l → Matrix m n ℚ} (h : ∀ k, aux_sym_4484 Y a (f k)) : aux_sym_4484 Y (Fintype.card l + a) (∑ k, f k) := fun i j => by
  choose z h1 h2 using fun k => h k i j
  refine ⟨∑ k, z k, (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => h1 k).trans ?_),
    by simp only [Int.cast_sum, h2, Matrix.sum_apply]⟩
  rw [nsmul_eq_mul, pow_add]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (Nat.lt_pow_self (by omega : 1 < Y + 2)).le
theorem aux_sym_4484.add (h : aux_sym_4484 Y a A) (h' : aux_sym_4484 Y a B) : aux_sym_4484 Y (2 + a) (A + B) := by
  simpa using aux_sym_4484.aux_sym_39 (f := ![A, B]) (Fin.forall_fin_two.2 ⟨h, h'⟩)
theorem aux_sym_4484.mul [Fintype m] {A : Matrix l m ℚ} (h : aux_sym_4484 Y a A) (h' : aux_sym_4484 Y b B) : aux_sym_4484 Y (Fintype.card m + (a + b)) (A * B) := by
  rw [show A * B = ∑ k, of fun i j => A i k * B k j by ext; simp [Matrix.mul_apply, Matrix.sum_apply]]
  refine aux_sym_4484.aux_sym_39 fun k i j => ?_
  obtain ⟨z, h1, h2⟩ := h i k
  obtain ⟨y, h3, h4⟩ := h' k j
  exact ⟨z * y, by rw [abs_mul, pow_add]; gcongr, by rw [Int.cast_mul, h2, h4, of_apply]⟩
theorem aux_sym_4484.J (g : ℕ) : aux_sym_4484 Y 0 (J (Fin g) ℚ) := by
  rintro (i | i) (j | j)
  exacts [aux_sym_4484.aux_sym_256 i j, aux_sym_4484.aux_sym_62.aux_sym_191 i j, aux_sym_4484.aux_sym_62 i j, aux_sym_4484.aux_sym_256 i j]
theorem aux_sym_4484.int {z : Matrix m n ℤ} (h : ∀ i j, |z i j| ≤ Y) : aux_sym_4484 Y 1 (z.map Int.cast) := fun i j =>
  ⟨z i j, by have := h i j; rw [pow_one]; omega, rfl⟩
theorem aux_sym_4484.aux_sym_7739 {g r : ℕ} (d : ℚ) {x : AuxNs196 g ℚ} {v : aux_sym_2832.aux_sym_8656 g r ℚ} {v' S c e} (h1 : aux_sym_4484 Y a (d • x)) (h2 : aux_sym_4484 Y a (d • v))
    (h3 : aux_sym_4484 Y a (d • v')) (h4 : aux_sym_4484 Y a (d • S)) (h5 : aux_sym_4484 Y a (d • c)) (aux_sym_10106 : aux_sym_4484 Y a (d • e)) :
    aux_sym_4484 Y a (d • aux_sym_7739 x v v' S c e) := fun i j => by
  have h0 : ∃ z : ℤ, |z| ≤ (Y + 2) ^ a ∧ (z : ℚ) = d • (0 : ℚ) := ⟨0, abs_zero.trans_le (by positivity), by simp⟩
  show ∃ z : ℤ, _ ∧ _ = d • fromBlocks x (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 e) ((aux_sym_7858 g r).symm i) ((aux_sym_7858 g r).symm j)
  rcases (aux_sym_7858 g r).symm i with i | i | i <;> rcases (aux_sym_7858 g r).symm j with j | j | j
  exacts [h1 i j, h0, h2 i j, h3 i j, h5 i j, h4 i j, h0, h0, aux_sym_10106 i j]
theorem aux_sym_4484.aux_sym_175 {g r q q' : ℕ} {v : aux_sym_2832.aux_sym_8656 g r ℤ} {s : AuxNs4330 r ℤ} (h0 : 0 < q) (hq : q ≤ Y) (h_step_51736 : 0 < q') (hq' : q' ≤ Y)
    (aux_sym_6589 : ∀ i j, |v i j| ≤ Y) (hs : ∀ i j, |s i j| ≤ Y) :
    aux_sym_4484 Y (2 * Fintype.card (aux_sym_6975 g) + 7) ((2 * q * q * q' : ℚ) • aux_sym_175 1 (aux_sym_8277 q v) (aux_sym_8277 q' s)) := by
  have e : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have e' : (q' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h_step_51736.ne'
  have s1 : ∀ {m n : Type} {a : ℕ} {A : Matrix m n ℚ} (x : ℕ), x ≤ Y + 2 → aux_sym_4484 Y a A → aux_sym_4484 Y (1 + a) ((x : ℚ) • A) :=
    fun x hx h => aux_sym_4484.smul (z := x) (by rw [pow_one, Nat.abs_cast]; exact_mod_cast hx) h
  have s2 : ∀ (m : Type) [DecidableEq m], aux_sym_4484 Y (2 * Fintype.card (aux_sym_6975 g) + 7) ((2 * q * q * q' : ℚ) • (1 : Matrix m m ℚ)) :=
    fun m _ => by
      simpa only [mul_smul, Nat.cast_ofNat] using
        (s1 2 (by omega) (s1 q (by omega) (s1 q (by omega) (s1 q' (by omega) aux_sym_4484.aux_sym_62)))).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)
  have aux_sym_7098 : aux_sym_4484 Y 4 ((2 * q * q * q' : ℚ) • aux_sym_8277 q v) := by
    convert s1 2 (by omega) (s1 q (by omega) (s1 q' (by omega) (aux_sym_4484.int aux_sym_6589))) using 1
    simp only [aux_sym_8277, smul_smul]
    congr 1
    push_cast
    field_simp
  refine aux_sym_4484.aux_sym_7739 _ (s2 _) (aux_sym_7098.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)) ?_ ?_ (s2 _) (s2 _)
  · rw [Matrix.mul_one, smul_neg, ← Matrix.smul_mul, ← transpose_smul]
    exact (aux_sym_7098.aux_sym_79.mul (aux_sym_4484.J g)).aux_sym_191.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)
  · convert ((s1 2 (by omega) (s1 q (by omega) (s1 q (by omega) (aux_sym_4484.int hs)))).mono
      (by omega : _ ≤ 2 * Fintype.card (aux_sym_6975 g) + 5)).add
        ((s1 q' (by omega) (((aux_sym_4484.int aux_sym_6589).aux_sym_79.mul (aux_sym_4484.J g)).mul (aux_sym_4484.int aux_sym_6589))).aux_sym_191.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)) using 1
    · omega
    · simp only [aux_sym_8277, smul_sub, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sub_eq_add_neg]
      congr 2 <;> push_cast <;> field_simp
end

theorem matrix_finrank_eq_of_submodule_lem {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {X : ℕ} (h : AuxNs4273 U X) :
    ∃ f : Fin (Module.finrank ℚ (Matrix m n ℚ)) → Matrix m n ℚ, (∀ i, f i ∈ U ∧ aux_sym_4484 X 1 (f i)) ∧
      ∀ w ∈ U, ∃ x : _ → ℚ, ∑ i, x i • f i = w := by
  obtain ⟨f, h1, h2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A}
  refine ⟨fun i => if h : i.1 < _ then f ⟨i, h⟩ else 0, fun i => ?_, fun w hw =>
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (Submodule.span_mono ?_ (h2.ge (h hw)))⟩
  · dsimp only
    split_ifs with hi
    · obtain ⟨h3, B, h4, h5⟩ := h1 ⟨i, hi⟩
      exact ⟨h3, h5 ▸ aux_sym_4484.int h4⟩
    · exact ⟨U.zero_mem, aux_sym_4484.aux_sym_256⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨⟨i, i.2.trans_le (Submodule.finrank_le _)⟩, dif_pos i.2⟩
theorem submodule_mem_lem_10 {V M : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup M] [Module ℚ M] (W : Submodule ℚ M) (f : V → M)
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
theorem matrix_submodule_eq_zero_lem_3 (aux_sym_9096 : submoduleSumDef_6) (κ : Type) [Fintype κ] (k : ℕ) : ∃ c, ∀ (ε : Type) (X : ℕ) (A : Matrix ε κ ℚ), aux_sym_4484 X k A →
    ∀ x, A *ᵥ x = 0 → x ∈ Submodule.span ℚ {y | A *ᵥ y = 0 ∧ ∀ i, ∃ z : ℤ, |z| ≤ (X + 2) ^ c ∧ (z : ℚ) = y i} := by
  obtain ⟨e, he⟩ := aux_sym_9096 κ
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
    have aux_sym_10106 : (3 : ℤ) ≤ (X + 2) ^ 2 := by nlinarith [Int.natCast_nonneg X]
    push_cast
    rw [pow_add]
    nlinarith
def aux_decl_567 {g r m n : ℕ} (β : Fin m → AuxNs196 g ℚ) (ω : Fin n → aux_sym_2832.aux_sym_8656 g r ℚ) :
    Matrix ((aux_sym_6975 g × aux_sym_6975 g) ⊕ Fin n × aux_sym_6975 g × Fin r) (Fin m ⊕ Fin n × Fin n) ℚ :=
  fromBlocks (of fun p i => ((β i)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * β i) p.1 p.2) 0 (of fun p i => (β i * ω p.1) p.2.1 p.2.2)
    (of fun p q => if p.1 = q.1 then -ω q.2 p.2.1 p.2.2 else 0)
theorem sum_iff_lem_29 {g r m n : ℕ} (β : Fin m → AuxNs196 g ℚ) (ω : Fin n → aux_sym_2832.aux_sym_8656 g r ℚ) (z) : aux_decl_567 β ω *ᵥ z = 0 ↔
    aux_sym_2941 (∑ i, z (.inl i) • β i) ∧ ∀ j, ∑ l, z (.inr (j, l)) • ω l = (∑ i, z (.inl i) • β i) * ω j := by
  rw [funext_iff, Sum.forall, aux_sym_2941, ← Matrix.ext_iff, Prod.forall, Prod.forall]
  refine and_congr (forall₂_congr fun p q => Eq.congr_left ?_) (forall_congr' fun j => ?_)
  · simp only [aux_decl_567, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, of_apply,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, transpose_sum, transpose_smul, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, mul_comm (z _)]
  · rw [← Matrix.ext_iff, Prod.forall]
    refine forall₂_congr fun p q => ?_
    simp only [aux_decl_567, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply,
      Fintype.sum_prod_type_right, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, neg_mul,
      Finset.sum_neg_distrib, Pi.zero_apply, add_neg_eq_zero, Matrix.sum_mul, Matrix.smul_mul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, mul_comm (z _)]
    exact eq_comm
theorem submodule_mem_lem_8 (aux_sym_9096 : submoduleSumDef_6) (g r : ℕ) : ∃ c, ∀ (𝔩 : Submodule ℚ (AuxNs196 g ℚ)) (U : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)) (X : ℕ),
    AuxNs4273 𝔩 X → AuxNs4273 U X → ∀ a ∈ 𝔩, aux_sym_2941 a → (∀ w ∈ U, a * w ∈ U) →
      a ∈ Submodule.span ℚ {a | (a ∈ 𝔩 ∧ aux_sym_2941 a ∧ ∀ w ∈ U, a * w ∈ U) ∧ aux_sym_4484 X c a} := by
  obtain ⟨c, hc⟩ := matrix_submodule_eq_zero_lem_3 aux_sym_9096 (Fin (Module.finrank ℚ (AuxNs196 g ℚ)) ⊕
    Fin (Module.finrank ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)) × Fin (Module.finrank ℚ (aux_sym_2832.aux_sym_8656 g r ℚ))) (Fintype.card (aux_sym_6975 g) + 3)
  refine ⟨Fintype.card (Fin (Module.finrank ℚ (AuxNs196 g ℚ))) + (c + 1), fun 𝔩 U X h1 h2 a ha h3 h4 => ?_⟩
  obtain ⟨β, hβ, hβ'⟩ := matrix_finrank_eq_of_submodule_lem h1
  obtain ⟨ω, hω, h_step_22505⟩ := matrix_finrank_eq_of_submodule_lem h2
  obtain ⟨x, rfl⟩ := hβ' a ha
  choose y hy using fun j => h_step_22505 _ (h4 _ (hω j).1)
  have hA := sum_iff_lem_29 β ω
  refine submodule_mem_lem_10 _ (fun z : _ ⊕ _ × _ → ℚ => ∑ i, z (.inl i) • β i) (fun z z' t => by
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc]) ?_
    (Sum.elim x fun q => y q.1 q.2) (hc _ X (aux_decl_567 β ω) ?_ _ ((hA _).2 ⟨h3, hy⟩))
  · rintro z ⟨h5, aux_sym_10106⟩
    obtain ⟨h7, h_step_21241⟩ := (hA z).1 h5
    refine Submodule.subset_span ⟨⟨𝔩.sum_mem fun i _ => 𝔩.smul_mem _ (hβ i).1, h7, fun w hw => ?_⟩, aux_sym_4484.aux_sym_39 fun i => ?_⟩
    · obtain ⟨t, rfl⟩ := h_step_22505 w hw
      rw [Matrix.mul_sum]
      refine U.sum_mem fun j _ => ?_
      rw [Matrix.mul_smul, ← h_step_21241]
      exact U.smul_mem _ (U.sum_mem fun l _ => U.smul_mem _ (hω l).1)
    · obtain ⟨u, h_step_256, e⟩ := aux_sym_10106 (.inl i)
      exact e ▸ aux_sym_4484.smul h_step_256 (hβ i).2
  · rintro (p | p) (i | q)
    · exact (((hβ i).2.aux_sym_79.mul (aux_sym_4484.J g)).add ((aux_sym_4484.J g).mul (hβ i).2)).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega) p.1 p.2
    · exact aux_sym_4484.aux_sym_256 p q
    · exact ((hβ i).2.mul (hω p.1).2).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega) p.2.1 p.2.2
    · change ∃ z : ℤ, _ ∧ _ = if p.1 = q.1 then -ω q.2 p.2.1 p.2.2 else 0
      split_ifs
      exacts [(hω _).2.aux_sym_191.mono (by omega) _ _, aux_sym_4484.aux_sym_256 p q]

theorem eq_of_matrix_lem_653 {m n : Type} (q : ℕ) (z : Matrix m n ℤ) : aux_sym_8277 q (-z) = -aux_sym_8277 q z := by
  ext
  simp [aux_sym_8277]

theorem aux_lem_15579 (aux_sym_9096 : submoduleSumDef_6) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) : submoduleDef_125 := by
  intro g r
  obtain ⟨c, hc⟩ := submodule_mem_lem_8 aux_sym_9096 g r
  refine ⟨Fintype.card (aux_sym_6975 (g + r)) + (Fintype.card (aux_sym_6975 (g + r)) + (2 * Fintype.card (aux_sym_6975 g) + 7 + (Fintype.card (aux_sym_6975 g) + c + 1)) +
    (2 * Fintype.card (aux_sym_6975 g) + 7)), fun 𝔩 𝔢 U L X q q' v₀ s₀ 𝔥 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 _ h A hA => ?_⟩
  have g1 := aux_sym_4484.aux_sym_175 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554
  have g2 := aux_sym_4484.aux_sym_175 (v := -v₀) (s := -s₀) h5 aux_sym_10106 h7 h_step_21241 (by simpa using h_step_256) (by simpa using h_step_42554)
  have e1 : aux_sym_175 1 (aux_sym_8277 q v₀) (aux_sym_8277 q' s₀) * aux_sym_175 1 (aux_sym_8277 q (-v₀)) (aux_sym_8277 q' (-s₀)) = 1 := by
    rw [(((aux_sym_1112 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((aux_sym_1112 g r).1 ℚ).2.1]
    simp [eq_of_matrix_lem_653, aux_sym_6869]
  rw [inv_eq_right_inv e1] at h
  generalize aux_sym_175 1 (aux_sym_8277 q v₀) (aux_sym_8277 q' s₀) = G at *
  generalize aux_sym_175 1 (aux_sym_8277 q (-v₀)) (aux_sym_8277 q' (-s₀)) = G' at *
  have e2 : G' * G = 1 := mul_eq_one_comm.1 e1
  have d0 : (2 * q * q * q' : ℚ) ≠ 0 := by positivity
  generalize hW : Submodule.span ℚ (_ : Set (AuxNs196 (g + r) ℚ)) = W
  clear h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 aux_sym_9096 aux_sym_1112
  have lin : ∀ (t t' u : ℚ) a a' (v v' : aux_sym_2832.aux_sym_8656 g r ℚ) S S', G' * aux_sym_241 t a v S * G + u • (G' * aux_sym_241 t' a' v' S' * G) =
      G' * aux_sym_241 (t + u * t') (a + u • a') (v + u • v') (S + u • S') * G := fun t t' u a a' v v' S S' => by
    rw [← ((m1 g r).1 ℚ t t' u a a' v v' S S').1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have base : ∀ (t : ℤ) (a : AuxNs196 g ℚ), ∀ v ∈ U, ∀ S ∈ L, |t| ≤ 1 → (a ∈ 𝔩 ⊔ 𝔢 ∧ aux_sym_2941 a ∧ ∀ w ∈ U, a * w ∈ U) → aux_sym_4484 X c a → aux_sym_4484 X 1 v →
      aux_sym_4484 X 1 S → G' * aux_sym_241 (t : ℚ) a v S * G ∈ W := fun t a v aux_sym_6589 S hS ht ha aux_sym_8407 aux_sym_6691 aux_sym_5404 => by
    have aux_sym_9087 : aux_sym_4484 X (Fintype.card (aux_sym_6975 g) + c + 1) ((1 : ℚ) • aux_sym_241 (t : ℚ) a v S) := by
      refine aux_sym_4484.aux_sym_7739 1 ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [one_smul]
      exacts [aux_sym_8407.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), aux_sym_6691.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), (aux_sym_6691.aux_sym_79.mul (aux_sym_4484.J g)).aux_sym_191.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), aux_sym_5404.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega),
        by rw [neg_smul]; exact (aux_sym_4484.smul (a := 0) ht aux_sym_4484.aux_sym_62).aux_sym_191.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), (aux_sym_4484.smul (a := 0) ht aux_sym_4484.aux_sym_62).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)]
    choose B aux_sym_7089 aux_sym_4226 using (g2.mul aux_sym_9087).mul g1
    rw [one_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm] at aux_sym_4226
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 ha.1
    rw [← W.smul_mem_iff d0, ← W.smul_mem_iff d0, ← hW]
    refine Submodule.subset_span ⟨Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ((h _).2
      ⟨t, _, v, aux_sym_6589, S, hS, ?_, ha.2.1, ⟨x, hx, by rwa [add_sub_cancel_left]⟩, ha.2.2⟩)), of B,
      fun i j => by exact_mod_cast aux_sym_7089 i j, Matrix.ext aux_sym_4226⟩
    rw [← mul_assoc, ← mul_assoc, e1, one_mul, mul_assoc, e1, mul_one]
  have z0 : (0 : AuxNs196 g ℚ) ∈ 𝔩 ⊔ 𝔢 ∧ aux_sym_2941 (0 : AuxNs196 g ℚ) ∧ ∀ w ∈ U, (0 : AuxNs196 g ℚ) * w ∈ U :=
    ⟨zero_mem _, by simp [aux_sym_2941], fun w _ => by simp⟩
  obtain ⟨t, a, v, aux_sym_6589, S, hS, e, p1, ⟨b, hb, p2⟩, aux_sym_838⟩ := (h A).1 hA
  have aux_sym_3055 := submodule_mem_lem_10 W (fun a => G' * aux_sym_241 0 a (0 : aux_sym_2832.aux_sym_8656 g r ℚ) 0 * G) (fun x y u => by simp [lin])
    (fun x hx => by simpa using base 0 x 0 U.zero_mem 0 L.zero_mem (by simp) hx.1 hx.2 aux_sym_4484.aux_sym_256 aux_sym_4484.aux_sym_256) a
    (hc (𝔩 ⊔ 𝔢) U X (sup_le (le_trans h1 (Submodule.span_mono fun x hx => And.intro (Submodule.mem_sup_left hx.1) hx.2))
      (le_trans h2 (Submodule.span_mono fun x hx => And.intro (Submodule.mem_sup_right hx.1) hx.2))) h3 a
      (Submodule.mem_sup.2 ⟨b, hb, _, p2, add_sub_cancel _ _⟩) p1 aux_sym_838)
  have aux_sym_2416 := submodule_mem_lem_10 W (fun v => G' * aux_sym_241 0 0 v 0 * G) (fun x y u => by simp [lin]) (by
    rintro _ ⟨hx, B, hB, rfl⟩
    simpa using base 0 0 _ hx 0 L.zero_mem (by simp) z0 aux_sym_4484.aux_sym_256 (aux_sym_4484.int hB) aux_sym_4484.aux_sym_256) v (h3 aux_sym_6589)
  have aux_sym_9490 := submodule_mem_lem_10 W (fun S => G' * aux_sym_241 0 0 (0 : aux_sym_2832.aux_sym_8656 g r ℚ) S * G) (fun x y u => by simp [lin]) (by
    rintro _ ⟨hx, B, hB, rfl⟩
    simpa using base 0 0 0 U.zero_mem _ hx (by simp) z0 aux_sym_4484.aux_sym_256 aux_sym_4484.aux_sym_256 (aux_sym_4484.int hB)) S (h4 hS)
  have := W.add_mem (W.add_mem (W.add_mem aux_sym_3055 (W.smul_mem 1 aux_sym_2416)) (W.smul_mem 1 aux_sym_9490))
    (W.smul_mem t (base 1 0 0 U.zero_mem 0 L.zero_mem (by simp) z0 aux_sym_4484.aux_sym_256 aux_sym_4484.aux_sym_256 aux_sym_4484.aux_sym_256))
  simp only [lin] at this
  simp only [mul_zero, add_zero, zero_add, smul_zero, one_smul, Int.cast_one, mul_one, ← e] at this
  rwa [← mul_assoc, ← mul_assoc, e2, one_mul, mul_assoc, e2, mul_one] at this

end aux_sym_2832.aux_sym_2594
