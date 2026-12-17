import Proofs.Matrix.MatrixTraceSubmodule32
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.G
open Matrix Complex aux_sym_9078 Filter Topology
open aux_sym_9078.aux_sym_5475 (aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_4569 AuxStruct302 auxDef_6169 aux_decl_677 aux_sym_7674 submoduleDef_133 aux_sym_4596 auxDef_6215 aux_sym_192 aux_sym_907 AuxNs457)
open aux_sym_9078.aux_sym_6091.G hiding aux_decl_215 aux_sym_216
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem aux_le_lem_9453 (C k : ℕ) : ∃ c : ℕ, ∀ N : ℕ, C * (N + 2) ^ k ≤ (N + 2) ^ c := ⟨C + k, fun N => by
  rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le⟩
theorem aux_iff_lem_1129 {m n : Type} {x : Matrix m n ℤ} {N : ℕ} : aux_sym_5701 (N : ℝ) x ↔ ∀ i j, |x i j| ≤ N := by
  simp only [aux_sym_5701, Int.norm_eq_abs]; norm_cast
theorem row {R : Type} [CommRing R] (A : AuxNs196 g ℤ) (x : aux_sym_6975 g × aux_sym_6975 g → R) (p : aux_sym_6975 g × aux_sym_6975 g) :
    ∑ k, ((aux_decl_677 A p k : ℤ) : R) * x k = (A.map (Int.cast : ℤ → R) * aux_sym_6091.G.aux_decl_215 x - aux_sym_6091.G.aux_decl_215 x * A.map (Int.cast : ℤ → R)) p.1 p.2 := by
  rw [← aux_eq_lem_14541, ← show (aux_decl_677 A).map (Int.cast : ℤ → R) = aux_decl_677 (A.map (Int.cast : ℤ → R)) from eq_of_ring_hom_lem_130 (Int.castRingHom R) A]; rfl
theorem aux_sym_2228 {R : Type} [CommRing R] (A : AuxNs196 g ℤ) (x : aux_sym_6975 g × aux_sym_6975 g → R) :
    ∑ k : aux_sym_6975 g × aux_sym_6975 g, ((A k.2 k.1 : ℤ) : R) * x k = (A.map (Int.cast : ℤ → R) * aux_sym_6091.G.aux_decl_215 x).trace := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
theorem trace_card_le_lem (l1 : AuxNs382) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) {ε φ : AuxNs196 g ℝ} {b : ℝ} (e1 : ε * ε = ε)
    (e2 : εᵀ * J (Fin g) ℝ = J (Fin g) ℝ * ε) (c1 : ε * aux_sym_822 τ = aux_sym_822 τ * ε) (c2 : φ * aux_sym_822 τ = aux_sym_822 τ * φ) (hb : aux_sym_5701 b φ) :
    2 * |(φ * ε).trace| ≤ Fintype.card (aux_sym_6975 g) + Fintype.card (aux_sym_6975 g) * (Fintype.card (aux_sym_6975 g) * (b * b)) := by
  have t1 : ∀ y, (εᵀ * J (Fin g) ℝ * y * J (Fin g) ℝ).trace = -(y * ε).trace := fun y => by
    rw [e2, mul_assoc (J (Fin g) ℝ) ε y, trace_eq_lem_16, trace_mul_comm]
  have t2 : ∀ y, (yᵀ * J (Fin g) ℝ * ε * J (Fin g) ℝ).trace = -(y * ε).trace := fun y => by
    rw [mul_assoc yᵀ, ← e2, ← mul_assoc, mul_assoc, J_squared, ← transpose_mul, mul_neg, mul_one, trace_neg,
      trace_transpose, trace_mul_comm]
  have a := (trace_eq_zero_lem_6 l1 hτ (z := ε + φ) (by rw [add_mul, mul_add, c1, c2])).1
  have b' := (trace_eq_zero_lem_6 l1 hτ (z := ε - φ) (by rw [sub_mul, mul_sub, c1, c2])).1
  have c := (trace_eq_zero_lem_6 l1 hτ (z := ε - 1) (by rw [sub_mul, mul_sub, c1, one_mul, mul_one])).1
  simp only [transpose_add, transpose_sub, add_mul, mul_add, sub_mul, mul_sub, trace_add, trace_sub, t1, t2, e1] at a b' c
  simp only [transpose_one, one_mul, mul_one, J_squared, trace_neg, trace_one] at c
  have d := abs_le.1 (trace_card_le_of_matrix_lem_8 (aux_lem_9406 (aux_lem_30968 (of_matrix_lem_127 hb)) (aux_lem_30968 hb)))
  rw [← mul_assoc _ φ] at d
  cases abs_cases (φ * ε).trace <;> linarith [d.1]

theorem aux_le_lem_7057 (l1 : AuxNs382) (aux_sym_9096 : submoduleSumDef_6) (g : ℕ) : ∃ c : ℕ, ∀ (𝔥 : Lie g) τ (N : ℕ) (ε : AuxNs196 g ℚ), aux_sym_9078.aux_sym_7570 𝔥 τ →
    AuxNs4273 𝔥.toSubmodule N → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → (∀ A ∈ 𝔥, A * ε = ε * A) →
    (∀ φ : AuxNs196 g ℚ, (∀ A ∈ 𝔥, A * φ = φ * A) → φ * ε = ε * φ) → ∃ (q : ℕ) (e : AuxNs196 g ℤ), 0 < q ∧ q ≤ (N + 2) ^ c ∧
      aux_sym_5701 ((N + 2) ^ c : ℕ) e ∧ aux_sym_345 e = (q : ℚ) • ε := by
  obtain ⟨c₁, aux_sym_9096⟩ := aux_sym_9096 (aux_sym_6975 g × aux_sym_6975 g)
  set n := Fintype.card (aux_sym_6975 g)
  obtain ⟨c₂, h2⟩ := aux_le_lem_9453 (n + n * n + 4) (2 * (2 * c₁ + 2))
  refine ⟨c₂ * c₁, fun 𝔥 τ N ε ad sp e1 e2 aux_sym_7858 aux_sym_755 => ?_⟩
  let ι := {A : AuxNs196 g ℤ // aux_sym_5701 N A ∧ aux_sym_345 A ∈ 𝔥} × (aux_sym_6975 g × aux_sym_6975 g)
  have cm : ∀ X : AuxNs196 g ℚ, (∀ i : ι, (aux_sym_345 i.1.1 * X - X * aux_sym_345 i.1.1) i.2.1 i.2.2 = 0) → ∀ A ∈ 𝔥, A * X = X * A :=
    fun X h A hA => sub_eq_zero.1 ((Submodule.span_le (p := LinearMap.ker (LinearMap.mulRight ℚ X - LinearMap.mulLeft ℚ X))).2
      (by rintro _ ⟨a, B, b, rfl⟩; exact Matrix.ext fun i j => h (⟨B, aux_iff_lem_1129.2 b, a⟩, (i, j))) (sp hA))
  have aux_sym_2291 : ∀ X : AuxNs196 g ℚ, (∀ A ∈ 𝔥, A * X = X * A) → aux_sym_3549 ℝ X * aux_sym_822 τ = aux_sym_822 τ * aux_sym_3549 ℝ X := fun X h =>
    sub_eq_zero.1 (aux_mem_lem_1350 (U := ⊥) (fun A hA => by
      change aux_sym_3549 ℝ X * aux_sym_3549 ℝ A - aux_sym_3549 ℝ A * aux_sym_3549 ℝ X = 0
      rw [← aux_sym_9370, ← aux_sym_9370, h A hA, sub_self]) _ ad.2.2)
  have aux_sym_8407 : ∀ (i : ι) k, |aux_decl_677 i.1.1 i.2 k| ≤ (2 * N : ℕ) := fun i k =>
    aux_iff_lem_1129.1 (by push_cast; exact aux_lem_29361 i.1.2.1) _ _
  set P := (N + 2) ^ (2 * c₁ + 2) with hP
  have p1 : 2 * N + 2 ≤ (N + 2) ^ 2 := by nlinarith
  have p2 : (2 * N + 2) ^ c₁ ≤ P := by
    rw [hP, pow_add, pow_mul]
    exact (Nat.pow_le_pow_left p1 _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have aux_sym_838 : 2 * N + 2 ≤ P := p1.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have aux_sym_2364 : n + n * (n * (P * P)) + P + 2 ≤ (N + 2) ^ c₂ := by
    have := h2 N
    rw [mul_comm 2, pow_mul, ← hP] at this
    have aux_sym_7726 : P ≤ P * P := Nat.le_mul_self P
    nlinarith [Nat.mul_le_mul_left n (show 1 ≤ P * P by omega)]
  let ι' := {φ : AuxNs196 g ℤ // aux_sym_5701 P φ ∧ ∀ A ∈ 𝔥, A * aux_sym_345 φ = aux_sym_345 φ * A}
  have aux_sym_10280 : aux_sym_3549 ℝ ε * aux_sym_3549 ℝ ε = aux_sym_3549 ℝ ε := by rw [← aux_sym_9370, e1]
  have ex : ∀ φ : ι', ∃ y : ℤ, (y : ℝ) = (φ.1.map (Int.cast : ℤ → ℝ) * aux_sym_3549 ℝ ε).trace := fun φ =>
    AuxNs1214.trace_lem_8 φ.1 (aux_sym_3549 ℝ ε) (aux_sym_345 φ.1 * ε).trace (by
      rw [← aux_eq_lem_6066]; change _ * (aux_sym_3549 ℝ _ * _) = aux_sym_3549 ℝ _ * _
      rw [← aux_sym_9370, ← aux_sym_9370, ← mul_assoc, ← aux_sym_755 _ φ.2.2, mul_assoc, e1]) (by rw [← trace_eq_of_matrix_lem_5, aux_sym_9370, ← aux_eq_lem_6066]; rfl)
  choose y hy using ex
  obtain ⟨q, z, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ := (aux_sym_9096 (ι ⊕ ι') (n + n * (n * (P * P)) + P)
    (Sum.elim (fun i => aux_decl_677 i.1.1 i.2) fun φ k => φ.1 k.2 k.1) (Sum.elim 0 y) (by
      rintro (i | φ)
      · exact ⟨by simp; positivity, fun k => (aux_sym_8407 i k).trans (by exact_mod_cast (by omega))⟩
      · refine ⟨?_, fun k => (aux_iff_lem_1129.1 φ.2.1 _ _).trans (by exact_mod_cast (by omega))⟩
        have := trace_card_le_lem l1 ad.1 aux_sym_10280 (by rw [← aux_eq_lem_13394, ← aux_sym_9370, ← e2, aux_sym_9370]; rfl) (aux_sym_2291 ε aux_sym_7858)
          (aux_eq_lem_6066 φ.1 ▸ aux_sym_2291 _ φ.2.2) (iff_of_matrix_lem_4.2 φ.2.1)
        rw [← hy] at this
        have k : 2 * |y φ| ≤ n + n * (n * (P * P)) := by exact_mod_cast this
        have := abs_nonneg (y φ)
        change |y φ| ≤ _
        push_cast; linarith [Int.natCast_nonneg P])).2 ⟨aux_sym_5049 (aux_sym_3549 ℝ ε), by
      rintro (i | φ)
      · refine (row i.1.1 _ i.2).trans ?_
        rw [← aux_eq_lem_6066]; change (aux_sym_3549 ℝ (aux_sym_345 i.1.1) * aux_sym_3549 ℝ ε - aux_sym_3549 ℝ ε * aux_sym_3549 ℝ (aux_sym_345 i.1.1)) _ _ = _
        rw [← aux_sym_9370, ← aux_sym_9370, aux_sym_7858 _ i.1.2.2]; simp
      · exact (aux_sym_2228 φ.1 _).trans (hy φ).symm⟩
  have aux_sym_7755 : ∀ z : aux_sym_6975 g × aux_sym_6975 g → ℤ, (∀ i : ι, ∑ k, aux_decl_677 i.1.1 i.2 k * z k = 0) →
      ∀ A ∈ 𝔥, A * aux_sym_345 (aux_sym_6091.G.aux_decl_215 z) = aux_sym_345 (aux_sym_6091.G.aux_decl_215 z) * A := fun z h => cm _ fun i =>
    (row i.1.1 (fun k => (z k : ℚ)) i.2).symm.trans (by exact_mod_cast h i)
  have le : (n + n * (n * (P * P)) + P + 2) ^ c₁ ≤ (N + 2) ^ (c₂ * c₁) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left aux_sym_2364 _
  refine ⟨q, aux_sym_6091.G.aux_decl_215 z, aux_sym_1323, aux_sym_1492.trans le, aux_iff_lem_1129.2 fun i j => (aux_sym_4257 (i, j)).trans (by exact_mod_cast le), sub_eq_zero.1 ?_⟩
  have d1 : ∀ A ∈ 𝔥, A * (aux_sym_345 (aux_sym_6091.G.aux_decl_215 z) - (q : ℚ) • ε) = (aux_sym_345 (aux_sym_6091.G.aux_decl_215 z) - (q : ℚ) • ε) * A := fun A hA => by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, aux_sym_7858 A hA, aux_sym_7755 z (fun i => by simpa using aux_sym_9620 (.inl i)) A hA]
  have d2 : ∀ φ : ι', (aux_sym_345 φ.1 * (aux_sym_345 (aux_sym_6091.G.aux_decl_215 z) - (q : ℚ) • ε)).trace = 0 := fun φ => by
    have aux_sym_5336 : (aux_sym_345 φ.1 * aux_sym_345 (aux_sym_6091.G.aux_decl_215 z)).trace = q * y φ :=
      (aux_sym_2228 φ.1 fun k => (z k : ℚ)).symm.trans (by exact_mod_cast aux_sym_9620 (.inr φ))
    have aux_sym_5555 : (aux_sym_345 φ.1 * ε).trace = y φ := Rat.cast_injective (α := ℝ) (by
      rw [← trace_eq_of_matrix_lem_5, aux_sym_9370, Rat.cast_intCast, hy, ← aux_eq_lem_6066]; rfl)
    rw [mul_sub, mul_smul_comm, trace_sub, trace_smul, aux_sym_5336, aux_sym_5555, smul_eq_mul, sub_self]
  generalize aux_sym_345 (aux_sym_6091.G.aux_decl_215 z) - (q : ℚ) • ε = δ at *
  let f : (aux_sym_6975 g × aux_sym_6975 g → ℚ) →ₗ[ℚ] ℚ := traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulRight ℚ δ ∘ₗ
    ⟨⟨aux_sym_6091.G.aux_decl_215, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have d3 : (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * δ).trace = 0 := (Submodule.span_le (p := LinearMap.ker f)).2
    (by rintro _ ⟨w, aux_sym_3055, aux_sym_2416, rfl⟩
        exact d2 ⟨aux_sym_6091.G.aux_decl_215 w, aux_iff_lem_1129.2 fun i j => (aux_sym_3055 (i, j)).trans (by exact_mod_cast p2), aux_sym_7755 w aux_sym_2416⟩)
    ((aux_sym_9096 ι (2 * N) (fun i => aux_decl_677 i.1.1 i.2) 0 fun i => ⟨by simp, aux_sym_8407 i⟩).1 (aux_sym_5049 (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ)) fun i => by
      refine (row i.1.1 _ i.2).trans ?_
      have s := ad.2.1 _ i.1.2.2
      have k := congrArg transpose (d1 _ i.1.2.2)
      have aux_sym_5952 := J_squared (Fin g) ℚ
      rw [transpose_mul, transpose_mul] at k
      unfold aux_sym_2941 at s
      change (aux_sym_345 i.1.1 * (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ) - J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * aux_sym_345 i.1.1) _ _ = 0
      generalize aux_sym_345 i.1.1 = A at *
      generalize J (Fin g) ℚ = j at *
      rw [show A * (j * δᵀ * j) - j * δᵀ * j * A = 0 by
        linear_combination (norm := noncomm_ring) j * k * j - j * δᵀ * s - j * s * j * δᵀ * j + aux_sym_5952 * A * j * δᵀ * j
          + j * Aᵀ * aux_sym_5952 * δᵀ * j]
      rfl)
  refine aux_lem_11776 (K := ℝ) (((trace_eq_zero_lem_6 l1 ad.1 (aux_sym_2291 δ d1)).2 ?_).trans matrix_eq_zero_lem_22.symm)
  have := trace_eq_of_matrix_lem_5 (K := ℝ) (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * δ)
  rw [d3, aux_sym_9370, aux_sym_9370, aux_sym_9370, aux_eq_lem_13394, Rat.cast_zero] at this
  rw [trace_mul_comm, ← mul_assoc, ← mul_assoc]; exact this

end aux_sym_2832.aux_sym_7288.G
