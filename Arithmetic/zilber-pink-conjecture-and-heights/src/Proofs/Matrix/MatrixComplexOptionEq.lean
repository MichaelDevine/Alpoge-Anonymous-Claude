import Proofs.Matrix.MatrixDetLinearMap20

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.B
open Matrix Complex aux_sym_9078

variable {g r : ℕ}

theorem aux_eq_lem_11662 (x y : aux_sym_6975 g → ℝ) : x ⬝ᵥ J (Fin g) ℝ *ᵥ y = -(y ⬝ᵥ J (Fin g) ℝ *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]

theorem aux_eq_lem_1178 (B : aux_sym_8656 g r ℝ) (m : Fin r → ℝ) (w : aux_sym_6975 g → ℝ) : m ⬝ᵥ Bᵀ *ᵥ w = B *ᵥ m ⬝ᵥ w := by
  rw [dotProduct_mulVec, vecMul_transpose]

theorem aux_eq_lem_5064 (B V : aux_sym_8656 g r ℝ) (m : Fin r → ℝ) :
    m ⬝ᵥ aux_sym_6869 B V *ᵥ m = -2 * (B *ᵥ m ⬝ᵥ J (Fin g) ℝ *ᵥ V *ᵥ m) := by
  rw [aux_sym_6869, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_1178, aux_eq_lem_1178,
    aux_eq_lem_11662 (V *ᵥ m)]
  ring

theorem aux_eq_lem_531 (b : aux_sym_8656 g r ℚ) (c : AuxNs4330 r ℚ) (y : aux_sym_6975 (g + r) → ℚ) :
    aux_sym_4166 (aux_sym_175 1 b c *ᵥ y) = aux_sym_4166 y - b *ᵥ aux_decl_370 y ∧ aux_decl_370 (aux_sym_175 1 b c *ᵥ y) = aux_decl_370 y ∧ aux_sym_1749 (aux_sym_175 1 b c *ᵥ y) =
      aux_sym_1749 y - bᵀ *ᵥ J (Fin g) ℚ *ᵥ aux_sym_4166 y - c *ᵥ aux_decl_370 y + (2 : ℚ)⁻¹ • bᵀ *ᵥ J (Fin g) ℚ *ᵥ b *ᵥ aux_decl_370 y := by
  have e0 : y ∘ aux_sym_7858 g r = Sum.elim (aux_sym_4166 y) (Sum.elim (aux_sym_1749 y) (-aux_decl_370 y)) := by
    funext k
    rcases k with i | j | j
    exacts [rfl, rfl, (neg_neg _).symm]
  have e : (aux_sym_175 1 b c *ᵥ y) ∘ aux_sym_7858 g r = Sum.elim (aux_sym_4166 y - b *ᵥ aux_decl_370 y) (Sum.elim (aux_sym_1749 y - bᵀ *ᵥ J (Fin g) ℚ *ᵥ aux_sym_4166 y -
      c *ᵥ aux_decl_370 y + (2 : ℚ)⁻¹ • bᵀ *ᵥ J (Fin g) ℚ *ᵥ b *ᵥ aux_decl_370 y) (-aux_decl_370 y)) := by
    rw [aux_sym_175, aux_sym_7739, reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, e0, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      fromCols_mulVec_sumElim, fromRows_mulVec, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    simp only [Matrix.mul_one, one_mulVec, zero_mulVec, zero_add, mulVec_neg, neg_mulVec, sub_mulVec, smul_mulVec,
      ← mulVec_mulVec]
    funext k
    rcases k with i | j | j
    · simp [sub_eq_add_neg]
    · simp only [Sum.elim_inr, Sum.elim_inl, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring
    · simp
  exact ⟨funext fun i => congrFun e (.inl i), funext fun j => neg_eq_iff_eq_neg.2 (congrFun e (.inr (.inr j))),
    funext fun j => congrFun e (.inr (.inl j))⟩

theorem aux_eq_lem_11367 : toR (1 : AuxNs196 g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem aux_eq_lem_1302 (h2 : AuxNs459) (h3 : auxDef_13014) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (y : aux_sym_6975 (g + r) → ℚ) (b : aux_sym_8656 g r ℚ)
    (c : AuxNs4330 r ℚ) (hc : c.IsSymm) (hb : ∀ p q : aux_sym_8656 g r ℝ, (aux_sym_6869 p q).IsSymm) :
    aux_sym_376 (complexDef_601 (aux_sym_175 1 b c) T) (aux_sym_175 1 b c *ᵥ y) = aux_sym_376 T y := by
  obtain ⟨a1, a2, -⟩ := (h3 g r).1 T hT
  have a3 := ((h3 g r).2.1 (aux_sym_358 T) hT.2 (aux_sym_4028 T) _ a2).2.2.2.2 1 (one_mem _) b c hc
  rw [a1, ((h2 g).2.2.1 _).1, aux_eq_lem_11367, Matrix.one_mul] at a3
  have aux_sym_2220 : ∀ a b c : ℂ, ex a * b * ex c = ex (a + c) * b := fun a b c => by rw [aux_lem_32162, mul_right_comm]
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, -⟩ := (h3 g r).2.1 (aux_sym_358 T) hT.2 (aux_sym_4028 T + aux_sym_4062 b)
    (aux_sym_9323 T + aux_sym_267 (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (aux_sym_4028 T)))
    (a2.add (IsSymm.map (A := aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (aux_sym_4028 T)) ((hc.map _).add ((hb _ _).smul _)) ofReal))
  obtain ⟨g1, g2, aux_sym_8244⟩ := aux_eq_lem_531 b c y
  have aux_sym_5952 : aux_sym_4062 (J (Fin g) ℚ) = J (Fin g) ℝ := by ext (i | i) (j | j) <;> simp [aux_sym_4062, J, one_apply, apply_ite]
  have aux_sym_1323 : aux_sym_9275 (aux_sym_4166 y - b *ᵥ aux_decl_370 y) = aux_sym_9275 (aux_sym_4166 y) - aux_sym_4062 b *ᵥ aux_sym_9275 (aux_decl_370 y) := by
    rw [← eq_of_matrix_lem_677]; funext i; simp [aux_sym_9275]
  have aux_sym_4257 : aux_sym_9275 (aux_sym_1749 y - bᵀ *ᵥ J (Fin g) ℚ *ᵥ aux_sym_4166 y - c *ᵥ aux_decl_370 y + (2 : ℚ)⁻¹ • bᵀ *ᵥ J (Fin g) ℚ *ᵥ b *ᵥ aux_decl_370 y) =
      aux_sym_9275 (aux_sym_1749 y) - (aux_sym_4062 b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ aux_sym_9275 (aux_sym_4166 y) - aux_sym_4062 c *ᵥ aux_sym_9275 (aux_decl_370 y) +
        (2 : ℝ)⁻¹ • (aux_sym_4062 b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ aux_sym_4062 b *ᵥ aux_sym_9275 (aux_decl_370 y) := by
    rw [← aux_sym_5952, show (aux_sym_4062 b)ᵀ = aux_sym_4062 bᵀ from rfl]
    simp only [← eq_of_matrix_lem_677]
    funext i; simp only [aux_sym_9275, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [a3, aux_eq_lem_15451 aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_eq_lem_15451 hT, g1, g2, aux_sym_8244, aux_sym_1323, aux_sym_4257, aux_sym_117, aux_sym_117, add_mulVec, sub_add_add_cancel, aux_sym_2220, aux_sym_2220]
  generalize aux_sym_9275 (aux_sym_4166 y) = x
  generalize aux_sym_9275 (aux_decl_370 y) = m
  generalize aux_sym_9275 (aux_sym_1749 y) = β
  refine congrArg (ex · * _) ?_
  have k : -((x - aux_sym_4062 b *ᵥ m) ⬝ᵥ J (Fin g) ℝ *ᵥ (aux_sym_4028 T *ᵥ m + aux_sym_4062 b *ᵥ m)) +
      (m ⬝ᵥ (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (aux_sym_4028 T)) *ᵥ m + m ⬝ᵥ (β - (aux_sym_4062 b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ x - aux_sym_4062 c *ᵥ m +
        (2 : ℝ)⁻¹ • (aux_sym_4062 b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ aux_sym_4062 b *ᵥ m)) = -(x ⬝ᵥ J (Fin g) ℝ *ᵥ aux_sym_4028 T *ᵥ m) + m ⬝ᵥ β := by
    simp only [add_mulVec, smul_mulVec, mulVec_add, dotProduct_add, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      aux_eq_lem_5064, aux_eq_lem_1178, smul_eq_mul]
    linarith [aux_eq_lem_11662 (aux_sym_4062 b *ᵥ m) x, aux_eq_lem_11662 (aux_sym_4062 b *ᵥ m) (aux_sym_4062 b *ᵥ m)]
  have k' := congrArg ofReal k
  rw [ofReal_add, ofReal_add, ofReal_add, ofReal_neg, ofReal_neg, aux_eq_lem_6689 m, aux_eq_lem_6689 m, aux_eq_lem_6689 m, eq_of_matrix_lem_905] at k'
  rw [add_mulVec, dotProduct_add, dotProduct_add, dotProduct_add]
  linear_combination (1 / 2 : ℂ) * k'

def aux_sym_7281 {M : ℕ} (k : aux_sym_3063 g r M) : aux_sym_6975 (g + r) → ℚ := Sum.elim
  (Fin.addCases (fun i => ((k.2 (.inl i) : ℕ) : ℚ) / M) fun _ => 0)
  (Fin.addCases (fun i => ((k.2 (.inr i) : ℕ) : ℚ) / M) fun j => -aux_sym_317 k.1 j)

theorem aux_eq_lem_8960 {M : ℕ} (T : aux_sym_3628 (g + r)) (k : aux_sym_3063 g r M) : co M T k = aux_sym_376 T (aux_sym_7281 k) := by
  rw [co, aux_sym_7281]
  congr 3
  funext j
  refine Fin.addCases (fun i => by simp) (fun i => ?_) j
  rcases k with ⟨_ | p, c⟩
  · simp [aux_sym_317]
  · simp only [Fin.addCases_right, aux_sym_317, Option.elim]; split_ifs <;> simp

theorem aux_eq_zero_lem_1223 {M : ℕ} (k : aux_sym_3063 g r M) : aux_sym_9275 (aux_sym_4166 (aux_sym_7281 k)) = (fun i => ((k.2 i : ℕ) : ℝ) / M) ∧ aux_decl_370 (aux_sym_7281 k) = aux_sym_317 k.1 ∧
    aux_decl_24 (aux_sym_9275 (aux_sym_1749 (aux_sym_7281 k))) = 0 := by
  refine ⟨funext ?_, funext fun j => by simp [aux_decl_370, aux_sym_7281], funext fun j => by simp [aux_decl_24, aux_sym_9275, aux_sym_1749, aux_sym_7281]⟩
  rintro (i | i)
  · show ((aux_sym_7281 k (.inl (Fin.castAdd r i)) : ℚ) : ℝ) = _; simp [aux_sym_7281]
  · show ((aux_sym_7281 k (.inr (Fin.castAdd r i)) : ℚ) : ℝ) = _; simp [aux_sym_7281]

theorem aux_sym_2649 {M : ℕ} {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (k : aux_sym_3063 g r M) : co M T k =
    aux_sym_347 M (aux_sym_358 T) (aux_sym_4028 T *ᵥ aux_sym_9275 (aux_sym_317 k.1)) k.2 * ex (aux_decl_24 (aux_sym_9275 (aux_sym_317 k.1)) ⬝ᵥ aux_sym_9323 T *ᵥ aux_decl_24 (aux_sym_9275 (aux_sym_317 k.1)) / 2) := by
  rw [aux_eq_lem_8960, aux_eq_lem_15451 hT, (aux_eq_zero_lem_1223 k).1, (aux_eq_zero_lem_1223 k).2.1, (aux_eq_zero_lem_1223 k).2.2, add_zero]; rfl

theorem aux_lem_30556 {M : ℕ} {T : aux_sym_3628 (g + r)} (hT : T.IsSymm) (k : aux_sym_3063 g r M) : co M T k =
    aux_sym_3879 (aux_sym_358 T) (fun i => ((k.2 i : ℕ) : ℝ) / M) (aux_sym_5578 T *ᵥ aux_decl_24 (aux_sym_9275 (aux_sym_317 k.1))) *
      ex (aux_decl_24 (aux_sym_9275 (aux_sym_317 k.1)) ⬝ᵥ T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ aux_decl_24 (aux_sym_9275 (aux_sym_317 k.1)) / 2) := by
  rw [aux_eq_lem_8960, sum_eq_lem_161, tsum_congr (aux_eq_lem_8424 hT _), tsum_mul_right, (aux_eq_zero_lem_1223 k).1, (aux_eq_zero_lem_1223 k).2.1,
    (aux_eq_zero_lem_1223 k).2.2, add_zero]; rfl

theorem aux_eq_lem_9709 {M : ℕ} (τ : aux_sym_3628 g) (c : aux_sym_6119 g M) : aux_sym_9136 M τ c = auxDef_4665 τ fun i => ((c i : ℕ) : ℝ) / M := by
  rw [aux_sym_9136, AuxNs6879.aux_eq_lem_7111, complex_eq_lem_632]
  congr 1
  funext i; simp

theorem aux_lem_23205 {M : ℕ} (τ : aux_sym_3628 g) : aux_sym_347 M τ 0 = aux_sym_9136 M τ := funext fun c => by
  rw [aux_sym_347, aux_sym_117, aux_eq_lem_9709, add_zero]; simp [aux_eq_lem_5043]

theorem aux_eq_lem_8891 {M : ℕ} {T : aux_sym_3628 (g + r)} (hT : T.IsSymm) (c : aux_sym_6119 g M) : co M T (none, c) = aux_sym_9136 M (aux_sym_358 T) c := by
  have : aux_decl_24 (aux_sym_9275 (aux_sym_317 (none : aux_sym_6554 r))) = 0 := funext fun j => by simp [aux_decl_24, aux_sym_9275, aux_sym_317]
  rw [aux_lem_30556 hT, this, mulVec_zero, zero_dotProduct, zero_div, aux_eq_lem_5043, mul_one, aux_eq_lem_9709, aux_eq_lem_7025]

section Prod
variable {g₁ r₁ : ℕ}

theorem aux_lem_21696 {s : aux_sym_3628 (g₁ + r₁)} {T : aux_sym_3628 (g + r)} (hs : s ∈ aux_sym_10858 g₁ r₁) (hT : T ∈ aux_sym_10858 g r)
    (y : aux_sym_6975 ((g₁ + g) + (r₁ + r)) → ℚ) : aux_sym_376 (aux_sym_2836 s T) y =
      aux_sym_376 s (y ∘ Sum.map (aux_sym_6586 g₁ r₁ g r ∘ .inl) (aux_sym_6586 g₁ r₁ g r ∘ .inl)) *
        aux_sym_376 T (y ∘ Sum.map (aux_sym_6586 g₁ r₁ g r ∘ .inr) (aux_sym_6586 g₁ r₁ g r ∘ .inr)) := by
  rw [sum_eq_lem_161, sum_eq_lem_161, sum_eq_lem_161, tsum_mul_tsum_of_summable_norm (norm_lem_15 hs _) (norm_lem_15 hT _),
    ← (Fin.appendEquiv g₁ g).tsum_eq]
  refine tsum_congr fun n => ?_
  have d : ∀ {R : Type} [CommRing R] (u v : Fin ((g₁ + g) + (r₁ + r)) → R), u ⬝ᵥ v =
      (u ∘ aux_sym_6586 g₁ r₁ g r ∘ .inl) ⬝ᵥ (v ∘ aux_sym_6586 g₁ r₁ g r ∘ .inl) +
        (u ∘ aux_sym_6586 g₁ r₁ g r ∘ .inr) ⬝ᵥ (v ∘ aux_sym_6586 g₁ r₁ g r ∘ .inr) := fun u v =>
    ((aux_sym_6586 g₁ r₁ g r).sum_comp fun k => u k * v k).symm.trans (Fintype.sum_sum_type _)
  have u1 : aux_sym_10153 y (Fin.appendEquiv g₁ g n) ∘ aux_sym_6586 g₁ r₁ g r ∘ .inl =
      aux_sym_10153 (y ∘ Sum.map (aux_sym_6586 g₁ r₁ g r ∘ .inl) (aux_sym_6586 g₁ r₁ g r ∘ .inl)) n.1 := by
    funext j
    refine congrArg (· - _) ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [aux_sym_6586]
  have aux_sym_8753 : aux_sym_10153 y (Fin.appendEquiv g₁ g n) ∘ aux_sym_6586 g₁ r₁ g r ∘ .inr =
      aux_sym_10153 (y ∘ Sum.map (aux_sym_6586 g₁ r₁ g r ∘ .inr) (aux_sym_6586 g₁ r₁ g r ∘ .inr)) n.2 := by
    funext j
    refine congrArg (· - _) ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [aux_sym_6586]
  have m : ∀ u : Fin ((g₁ + g) + (r₁ + r)) → ℂ, (aux_sym_2836 s T *ᵥ u) ∘ aux_sym_6586 g₁ r₁ g r =
      Sum.elim (s *ᵥ (u ∘ aux_sym_6586 g₁ r₁ g r ∘ .inl)) (T *ᵥ (u ∘ aux_sym_6586 g₁ r₁ g r ∘ .inr)) := fun u => by
    rw [aux_sym_2836, reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
    rfl
  rw [complexDef_418, complexDef_418, complexDef_418, ← aux_lem_32162, d, d (aux_sym_10153 _ _), d (aux_sym_9275 _), ← Function.comp_assoc (aux_sym_2836 s T *ᵥ _),
    ← Function.comp_assoc (aux_sym_2836 s T *ᵥ _), m, Sum.elim_comp_inl, Sum.elim_comp_inr, ← u1, ← aux_sym_8753]
  congr 1
  simp only [ofReal_add, ofReal_div, ofReal_ofNat]
  have k : ∀ a b c d e f : ℂ, (a + b) / 2 + (c + d + (e + f) / 2) = a / 2 + (c + e / 2) + (b / 2 + (d + f / 2)) :=
    fun a b c d e f => by ring
  exact k _ _ _ _ _ _

theorem aux_lem_494 : Function.Injective (aux_sym_317 : aux_sym_6554 r → Fin r → ℚ) := by
  have k : ∀ p q : {p : Fin r × Fin r // p.1 ≤ p.2}, aux_sym_317 (some p) = aux_sym_317 (some q) → ∀ j,
      j = p.1.1 ∨ j = p.1.2 → j = q.1.1 ∨ j = q.1.2 := fun p q h j hj => by
    by_contra hc
    simpa only [aux_sym_317, Option.elim, if_pos hj, if_neg hc, one_ne_zero] using congrFun h j
  rintro (_ | p) (_ | q) h
  · rfl
  · simpa [aux_sym_317] using congrFun h q.1.1
  · simpa [aux_sym_317] using congrFun h p.1.1
  · have h1 := k p q h _ (.inl rfl)
    have h2 := k p q h _ (.inr rfl)
    have h3 := k q p h.symm _ (.inl rfl)
    have h4 := k q p h.symm _ (.inr rfl)
    have h5 := p.2
    have aux_sym_10106 := q.2
    simp only [Fin.ext_iff, Fin.le_def] at h1 h2 h3 h4 h5 aux_sym_10106
    exact congrArg some (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

theorem aux_eq_lem_2464 {R : ℕ} {f : Fin r → Fin R} (hf : StrictMono f) (o : aux_sym_6554 R) : ∃ o' : aux_sym_6554 r, aux_sym_317 o' = aux_sym_317 o ∘ f := by
  rcases o with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, rfl⟩
  have hi := fun j k => hf.injective.eq_iff (a := j) (b := k)
  by_cases ha : ∃ i, f i = a <;> by_cases hb : ∃ i, f i = b
  · obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨some ⟨(a, b), hf.le_iff_le.1 h⟩, funext fun j => by simp [aux_sym_317, hi]⟩
  · obtain ⟨a, rfl⟩ := ha
    exact ⟨some ⟨(a, a), le_rfl⟩, funext fun j => by simp [aux_sym_317, hi, not_exists.1 hb j]⟩
  · obtain ⟨b, rfl⟩ := hb
    exact ⟨some ⟨(b, b), le_rfl⟩, funext fun j => by simp [aux_sym_317, hi, not_exists.1 ha j]⟩
  · exact ⟨none, funext fun j => by simp [aux_sym_317, not_exists.1 ha j, not_exists.1 hb j]⟩

theorem aux_lem_26423 {R r' : ℕ} {f : Fin r → Fin R} (hf : StrictMono f) {f' : Fin r' → Fin R} (hd : ∀ j i, f' j ≠ f i)
    (o' : aux_sym_6554 r) : ∃ o : aux_sym_6554 R, aux_sym_317 o ∘ f = aux_sym_317 o' ∧ aux_sym_317 o ∘ f' = aux_sym_317 none := by
  rcases o' with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, rfl, rfl⟩
  · exact ⟨some ⟨(f a, f b), hf.monotone h⟩, funext fun j => by simp [aux_sym_317, hf.injective.eq_iff],
      funext fun j => by simp [aux_sym_317, hd]⟩

end Prod

theorem aux_lem_19614 (h2 : AuxNs459) (hA : aux_sym_5475.complexAnalyticDerivDef_4) (h1 : auxDef_11792) (h3 : auxDef_13014) : aux_sym_10729 := by
  have hc : ∀ {κ : Type} (m : κ → ℚ), aux_decl_24 (aux_sym_9275 m) = fun j => (m j : ℂ) := fun m => funext fun j => by simp [aux_decl_24, aux_sym_9275]
  refine fun g r => ⟨fun T hT => ⟨fun x b m => ?_, fun y b c hc => aux_eq_lem_1302 h2 h3 hT y b c hc fun p q =>
    ((h1 g r).1 ℝ 0 0 0 0 0 p q 0 0).2.2.2.1, matrix_complex_lem_7 hA hT, fun M k => ⟨?_, aux_eq_lem_8891 hT.1 _⟩⟩, fun g₁ r₁ M => ?_⟩
  · have e : ∀ k, (Sum.elim x (Sum.elim b (-m)) ∘ (aux_sym_7858 g r).symm) (aux_sym_7858 g r k) = Sum.elim x (Sum.elim b (-m)) k :=
      fun k => by simp
    generalize Sum.elim x (Sum.elim b (-m)) ∘ (aux_sym_7858 g r).symm = Y at e ⊢
    rw [aux_eq_lem_15451 hT, show aux_sym_4166 Y = x from funext fun i => e (.inl i), show aux_sym_1749 Y = b from funext fun j => e (.inr (.inl j)),
      show aux_decl_370 Y = m from funext fun j => neg_eq_iff_eq_neg.2 (e (.inr (.inr j))), hc, hc]
    rfl
  · rw [aux_sym_2649 hT, hc]; rfl
  · have s1 : StrictMono (Fin.castAdd r : Fin r₁ → _) := Fin.strictMono_castAdd r
    have s2 : StrictMono (Fin.natAdd r₁ : Fin r → _) := Fin.strictMono_natAdd r₁
    have hd : ∀ (j : Fin r) (i : Fin r₁), Fin.natAdd r₁ j ≠ Fin.castAdd r i := fun j i h => by
      have := congrArg Fin.val h
      have := i.2
      simp only [Fin.val_natAdd, Fin.val_castAdd] at *
      omega
    choose ρ₁ h_step_44265 using aux_eq_lem_2464 s1
    choose ρ₂ h_step_49900 using aux_eq_lem_2464 s2
    refine ⟨fun k => (ρ₁ k.1, k.2 ∘ Sum.map (Fin.castAdd g) (Fin.castAdd g)),
      fun k => (ρ₂ k.1, k.2 ∘ Sum.map (Fin.natAdd g₁) (Fin.natAdd g₁)), fun s hs T hT k => ?_, fun k₁ k₂ h => ?_⟩
    · rw [aux_eq_lem_8960, aux_eq_lem_8960, aux_eq_lem_8960, aux_lem_21696 hs hT]
      congr 2 <;> funext j <;> rcases j with j | j <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
        simp [aux_sym_7281, aux_sym_6586, h_step_44265, h_step_49900]
    · obtain ⟨o, aux_sym_9003, aux_sym_6212⟩ : ∃ o : aux_sym_6554 (r₁ + r), aux_sym_317 o ∘ Fin.castAdd r = aux_sym_317 k₁.1 ∧ aux_sym_317 o ∘ Fin.natAdd r₁ = aux_sym_317 k₂.1 := by
        rcases h with h | h <;> rw [h]
        exacts [(aux_lem_26423 s2 (fun j i => (hd i j).symm) _).imp fun _ => And.symm, aux_lem_26423 s1 hd _]
      refine ⟨(o, Sum.elim (Fin.append (k₁.2 ∘ .inl) (k₂.2 ∘ .inl)) (Fin.append (k₁.2 ∘ .inr) (k₂.2 ∘ .inr))),
        Prod.ext (aux_lem_494 ((h_step_44265 o).trans aux_sym_9003)) (funext ?_), Prod.ext (aux_lem_494 ((h_step_49900 o).trans aux_sym_6212)) (funext ?_)⟩ <;>
        rintro (i | i) <;> simp

end aux_sym_2832.B
