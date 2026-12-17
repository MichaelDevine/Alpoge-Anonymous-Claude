import Proofs.Matrix.MatrixTraceSubmodule14
import Proofs.NumberField.NumberFieldMvpolyMatrix67
import Proofs.MvPolynomial.MvpolyMatrixTrace6
import Proofs.Matrix.MatrixTraceSubmoduleLe3
import Proofs.Matrix.MatrixDetSubmodule62
import Proofs.Matrix.MatrixSubmoduleLinearMapLe15
import Proofs.Matrix.MatrixSubmoduleLinearMap93
import Proofs.Matrix.MatrixTraceFinrankNeZero
set_option autoImplicit false
noncomputable section

section
namespace aux_sym_2832.aux_sym_7288.G
open Matrix Complex aux_sym_9078 Filter Topology
open aux_sym_9078.aux_sym_5475 (aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_4569 AuxStruct302 auxDef_6169 aux_decl_677 aux_sym_7674 submoduleDef_133 aux_sym_4596 auxDef_6215 aux_sym_192 aux_sym_907 AuxNs457)
open aux_sym_9078.aux_sym_6091.G hiding aux_decl_215 aux_sym_216
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem aux_le_lem_10003 (l1 : AuxNs382) (aux_sym_9096 : submoduleCardSumDef) (g : ℕ) (R₀ : ℕ) (hB₀ : aux_sym_3620.aux_sym_6058 R₀) (hg₀ : g ≤ R₀) : ∃ c : ℕ, c ≤ aux_sym_3620.E 7 R₀ ∧
    ∀ (𝔥 : Lie g) τ (N : ℕ) (ε : AuxNs196 g ℚ), aux_sym_9078.aux_sym_7570 𝔥 τ →
    AuxNs4273 𝔥.toSubmodule N → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → (∀ A ∈ 𝔥, A * ε = ε * A) →
    (∀ φ : AuxNs196 g ℚ, (∀ A ∈ 𝔥, A * φ = φ * A) → φ * ε = ε * φ) → ∃ (q : ℕ) (e : AuxNs196 g ℤ), 0 < q ∧ q ≤ (N + 2) ^ c ∧
      aux_sym_5701 ((N + 2) ^ c : ℕ) e ∧ aux_sym_345 e = (q : ℚ) • ε := by
  obtain ⟨c₁, h_step_38429, aux_sym_9096⟩ := aux_sym_9096 (aux_sym_6975 g × aux_sym_6975 g) _ (hB₀.E 1) (AuxNs893.R.card_le_lem_379 hB₀ hg₀)
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_38429
  have h_step_31910 := AuxNs893.R.card_le_lem_119 hB₀ hg₀
  set n := Fintype.card (aux_sym_6975 g)
  obtain ⟨c₂, h_step_51111, h2⟩ := AuxNs893.R.aux_le_lem_9453 (n + n * n + 4) (2 * (2 * c₁ + 2))
  refine ⟨c₂ * c₁, (by refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 6) hB₀ ?_) (by norm_num); rw [h_step_51111]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.max) | (apply aux_sym_3620.Le.aux_lem_283; decide)),
    fun 𝔥 τ N ε ad sp e1 e2 aux_sym_7858 aux_sym_755 => ?_⟩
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
end
section
namespace aux_sym_2832.aux_sym_7288.G
open Matrix Complex aux_sym_9078 Filter Topology
open aux_sym_9078.aux_sym_5475 (aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_4569 AuxStruct302 auxDef_6169 aux_decl_677 aux_sym_7674 submoduleDef_133 aux_sym_4596 auxDef_6215 aux_sym_192 aux_sym_907 AuxNs457)
open aux_sym_9078.aux_sym_6091.G hiding aux_decl_215 aux_sym_216
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem aux_sym_2504.aux_lem_24215 (F : aux_sym_2504) (aux_sym_3029 : traceSubmoduleComplexDef_2) (g r : ℕ) {c : ℝ} (hc : 0 < c) (R₀ : ℕ) (hB₀ : aux_sym_3620.aux_sym_6058 R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀)
    (hc₀ : c⁻¹ ≤ aux_sym_3620.E 1 R₀) : ∃ e : ℕ, e ≤ aux_sym_3620.E 11 R₀ ∧ ∀ (a : Bool → aux_sym_3628 (g + r)) (N : ℕ), (∀ j, auxDef_12497 c (a j)) →
    aux_sym_1601 (aux_sym_10014 ⊥ (aux_sym_151 a)) N → ∃ 𝔮, aux_sym_1601 𝔮 ((N + 2) ^ e) ∧ aux_sym_2832.aux_decl_364 (a true) ≤ 𝔮 ∧ 𝔮 ≤ aux_sym_10014 ⊥ (a true) ∧
      ∀ T : Bool → aux_sym_3628 (g + r), (∀ j, T j ∈ aux_sym_10858 g r) → aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ (aux_sym_151 a)) (aux_sym_151 T) → aux_sym_8744 (T true) ∈ aux_sym_2832.aux_sym_13 (aux_sym_2832.aux_decl_364 (a true)) := by
  obtain ⟨e, h_step_51834, aux_sym_3029⟩ := aux_sym_3029 (g + g) (r + r) c hc _ (hB₀.E 1) (AuxNs893.R.aux_sym_5847 hB₀ hg₀ hg₀) (AuxNs893.R.aux_sym_5847 hB₀ hr₀ hr₀) hc₀
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_51834
  refine ⟨e, h_step_51834, fun a N ha sz => ?_⟩
  obtain ⟨m, gb⟩ := F.aux_eq_lem_12623 fun j => (ha j).1
  have ad := F.aux_lem_18207 m aux_lem_21913
  obtain ⟨h, _, h1, h2, -⟩ := aux_sym_3029 _ _ N (((F.aux_sym_629 g r g r).1 _ _).2.1 c (ha false) (ha true)) ad sz
  have aux_sym_8407 : aux_sym_8744 (aux_sym_151 a) ∈ aux_sym_2832.aux_sym_13 (auxDef_9037 (aux_sym_2832.aux_decl_364 (a true))) := complex_iff_lem_91.2 fun l => by
    rw [gb, aux_lem_7538 _ (map_zero l)]
    exact ⟨aux_eq_lem_1508 _ _ _, aux_eq_lem_1508 _ _ _, by rw [aux_eq_lem_1508, if_pos rfl]; exact complex_iff_lem_91.1 (F.aux_lem_32166 (ha true).1).2.2 l⟩
  have aux_sym_6691 : aux_sym_2974 ⊥ (aux_sym_151 a) ≤ auxDef_9037 (aux_sym_2832.aux_decl_364 (a true)) := sup_le (F.aux_le_lem_7911 m aux_sym_8407) (aux_le_lem_1857 _)
  let 𝔮 : Lie (g + r) := aux_decl_596 (fun A => ∃ Y ∈ aux_sym_10014 ⊥ (aux_sym_151 a) ⊓ auxDef_9037 ⊤, aux_sym_6682 true true Y = A) ⟨0, zero_mem _, rfl⟩
    (by rintro _ _ ⟨Y, h, rfl⟩ ⟨Z, k, rfl⟩; exact ⟨_, add_mem h k, rfl⟩)
    (by rintro c _ ⟨Y, h, rfl⟩; exact ⟨_, LieSubalgebra.smul_mem _ c h, rfl⟩) (by
      rintro _ _ ⟨Y, h, rfl⟩ ⟨Z, k, rfl⟩
      exact ⟨_, aux_sym_10238 h k, by rw [aux_eq_lem_6907, aux_eq_lem_12757, aux_eq_lem_12757, h.2.1, k.2.1]; simp⟩)
  have aux_sym_1323 : ∀ Y ∈ aux_sym_10014 ⊥ (aux_sym_151 a), aux_sym_6682 true true Y ∈ 𝔮 := fun Y hY => by
    obtain ⟨aux_sym_2778, y2⟩ := aux_lem_25848.1 hY
    obtain ⟨d, y2⟩ := aux_iff_lem_698.1 y2
    refine ⟨aux_decl_170 fun j => aux_sym_6682 j j Y, ⟨aux_lem_25848.2 ⟨fun b hb => ?_, aux_iff_lem_698.2 ⟨d, aux_lem_14277 y2.aux_sym_6682⟩⟩, aux_eq_lem_1508 _ _ _, aux_eq_lem_1508 _ _ _,
      trivial⟩, aux_eq_lem_1508 _ _ _⟩
    obtain ⟨aux_sym_5336, aux_sym_5555, -⟩ := aux_sym_6691 hb
    obtain ⟨aux_sym_3657, aux_sym_9236, -⟩ := aux_sym_6691 (aux_sym_2778 b hb)
    refine (congrArg (· ∈ aux_sym_2974 ⊥ (aux_sym_151 a)) (aux_eq_lem_9982 fun s t => ?_)).mpr (aux_sym_2778 b hb)
    rw [aux_eq_lem_6907, aux_eq_lem_13399, aux_eq_lem_11354]
    cases s <;> cases t
    · rw [aux_eq_lem_6907, aux_eq_lem_12757, aux_eq_lem_12757, aux_sym_5336, aux_sym_5555]; simp
    · rw [aux_sym_5336, aux_sym_3657]; simp
    · rw [aux_sym_5555, aux_sym_9236]; simp
    · rw [aux_eq_lem_6907, aux_eq_lem_12757, aux_eq_lem_12757, aux_sym_5336, aux_sym_5555]; simp
  refine ⟨𝔮, ⟨1, aux_sym_9937, ?_⟩, F.aux_le_lem_7911 (ha true).1 (complex_iff_lem_91.2 fun l => ?_), ?_, fun T hT k => ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩
    have aux_sym_2778 : Y ∈ Submodule.span ℚ (Set.range fun k => aux_sym_345 (h k)) := mem_of_matrix_submodule_lem_8 (K := ℂ) (Submodule.span_le.2
      (by rintro _ ⟨k, rfl⟩; exact aux_sym_8489 (Submodule.subset_span ⟨k, rfl⟩)) (h2.le (aux_sym_4536 hY.1)))
    refine (Submodule.mem_comap (f := linearMapDef_38 true true)).1 (Submodule.span_le.2 ?_ aux_sym_2778)
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨aux_sym_1323 _ (mem_of_matrix_submodule_lem_8 (K := ℂ) (U := (aux_sym_10014 ⊥ (aux_sym_151 a)).toSubmodule)
      (h2.ge (Submodule.subset_span ⟨k, rfl⟩))), aux_sym_6682 true true (h k), fun i j => by exact_mod_cast (h1 k _ _).1,
      (aux_sym_10022 _).symm⟩
  · have := aux_sym_1323 _ (complex_iff_lem_91.1 ad.2.2 l)
    rwa [gb, aux_lem_7538 _ (map_zero l), aux_eq_lem_1508, if_pos rfl] at this
  · rintro _ ⟨Y, hY, rfl⟩
    have := aux_mem_lem_1590 (aux_lem_4604 aux_sym_6691 (F.mem_of_complex_lem_176 m aux_lem_21913 (aux_sym_4536 hY.1)))
    rw [gb, aux_eq_lem_6907, aux_eq_lem_13399, aux_eq_lem_11354] at this
    exact F.mem_of_complex_lem_134 (ha true).1 aux_lem_21913 (aux_iff_lem_698.2 ((aux_iff_lem_698.1 (aux_lem_25848.1 hY.1).2).imp fun _ h => h.aux_sym_6682 true))
      (aux_lem_4604 (le_sup_left.trans (F.aux_le_lem_6824 (ha true).1 aux_lem_21913)) this)
  · have := aux_mem_lem_1590 (F.aux_sym_94 m k aux_sym_8407)
    rwa [(F.aux_eq_lem_12623 hT).2, aux_eq_lem_1508, if_pos rfl] at this
end aux_sym_2832.aux_sym_7288.G
end
section
namespace aux_sym_2832.aux_sym_7288.G
open Matrix Complex aux_sym_9078 Filter Topology
open aux_sym_9078.aux_sym_5475 (aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_4569 AuxStruct302 auxDef_6169 aux_decl_677 aux_sym_7674 submoduleDef_133 aux_sym_4596 auxDef_6215 aux_sym_192 aux_sym_907 AuxNs457)
open aux_sym_9078.aux_sym_6091.G hiding aux_decl_215 aux_sym_216
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem aux_sym_2504.aux_le_lem_6740 (F : aux_sym_2504) (aux_sym_6905 : finrankComplexDef_5) (ms : auxDef_723) (g r : ℕ) {c : ℝ} (hc : 0 < c) (R₀ : ℕ) (hB₀ : aux_sym_3620.aux_sym_6058 R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀)
    (hc₀ : c⁻¹ ≤ aux_sym_3620.E 1 R₀) : ∃ e : ℕ, e ≤ aux_sym_3620.E 11 R₀ ∧ ∀ (𝔮 : Lie (g + r)) a N,
    auxDef_12497 c a → aux_sym_2832.aux_sym_7570 𝔮 a → aux_sym_1601 𝔮 N → ∃ (q : ℕ) (v₀ : aux_sym_2832.aux_sym_8656 g r ℤ) (𝔥 : Lie g) (B : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)), 0 < q ∧
      q ≤ (N + 2) ^ e ∧ aux_sym_5701 ((N + 2) ^ e : ℕ) v₀ ∧ AuxNs4273 𝔥.toSubmodule ((N + 2) ^ e) ∧ AuxNs4273 B ((N + 2) ^ e) ∧
      (∀ A ∈ 𝔥, ∀ b ∈ B, A * b ∈ B) ∧ (∀ A ∈ 𝔥, ∃ A' ∈ 𝔮, aux_sym_8626 A' = A) ∧ (∀ b ∈ B, ∃ S, aux_sym_241 0 0 b S ∈ 𝔮) ∧
      ∀ T, aux_sym_2832.aux_sym_7570 𝔮 T → aux_sym_9078.aux_sym_7570 𝔥 (aux_sym_358 T) ∧ aux_sym_4028 T - aux_sym_3549 ℝ ((q : ℚ)⁻¹ • v₀.map Int.cast) ∈ aux_sym_9204 ℝ B := by
  obtain ⟨e, h_step_51834, ms⟩ := ms g r c hc _ (hB₀.E 1) (aux_sym_3620.aux_sym_8093 1 hg₀) (aux_sym_3620.aux_sym_8093 1 hr₀) hc₀
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_51834
  refine ⟨e, h_step_51834, fun 𝔮 a N red ad sz => ?_⟩
  obtain ⟨q, v₀, s₀, 𝔩, aux_sym_1323, aux_sym_1492, s1, v1, -, aux_sym_4629, aux_sym_3055, aux_sym_2416, h_step_50053, p1', -⟩ := ms 𝔮 a N red (F.aux_sym_9307 ad) sz
  obtain ⟨p, d, aux_sym_2105, aux_sym_8380⟩ := F.aux_sym_6713 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((s1.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have tr := fun T (h : aux_sym_2832.aux_sym_7570 𝔮 T) => (((F.aux_sym_4723 g r _ (F.aux_sym_4723 g r _ p).1).2.2.2 _ _ (of_det_lem_28 d aux_sym_4629)).2.2 T h.1).2.1 h
  obtain ⟨aux_sym_9805, le, eq, -⟩ := (aux_sym_6905 g r a ad.1).2.2.1 𝔩 (tr a ad).2.1 aux_sym_3055
  have mem : ∀ A ∈ aux_decl_421 𝔩, ∀ v ∈ aux_decl_233 𝔩, _ ∈ 𝔮 := fun A hA v aux_sym_6589 => aux_sym_2105 A v 0 (aux_sym_9805.1 A hA) ▸
    (aux_sym_4629 _).1 (le ((((F.m1 g r).2.2.2 false _ _ _ aux_sym_9805).1 _).2 ⟨0, fun _ => rfl, A, hA, v, aux_sym_6589, 0, zero_mem _, rfl⟩))
  refine ⟨q, v₀, _, _, aux_sym_1323, aux_sym_1492, aux_iff_lem_1129.2 (by exact_mod_cast v1), h_step_50053, p1', aux_sym_9805.2.2.1,
    fun A hA => ⟨_, mem A hA 0 (zero_mem _), F.aux_eq_lem_15271 _ _ _ _⟩, fun b hb => ?_, fun T h => ?_⟩
  · have := mem 0 (zero_mem _) b hb
    rw [Matrix.zero_mul, sub_zero] at this
    exact ⟨_, this⟩
  · obtain ⟨t1, -, aux_sym_9222, aux_sym_8421⟩ := aux_sym_8380 T h.1
    have := ((aux_sym_6905 g r _ t1).2.1 _ _ _ aux_sym_9805).1.1 ((congrArg (aux_sym_2832.aux_sym_7570 · _) (eq (aux_sym_2416 ad))).mp (tr T h))
    rw [aux_sym_9222, aux_sym_8421] at this
    exact ⟨this.1, this.2.1⟩
theorem aux_ne_zero_lem_711 (F : aux_sym_2504) (aux_sym_3490 : aux_sym_1764) (aux_sym_10256 : aux_sym_3740) (aux_sym_5791 : aux_sym_10759) (aux_sym_6905 : finrankComplexDef_5) (ms : auxDef_723) (aux_sym_3029 : traceSubmoduleComplexDef_2) (aux_sym_9096 : submoduleCardSumDef) (g r : ℕ) {c₀ : ℝ}
    (hc : 0 < c₀) (R₀ : ℕ) (hB₀ : aux_sym_3620.aux_sym_6058 R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀) (hc₀ : c₀⁻¹ ≤ aux_sym_3620.E 1 R₀) : ∃ c : ℕ, c ≤ aux_sym_3620.E 20 R₀ ∧
    ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 (g + r)) π 𝒯 (R : G) (N : ℕ), ComplexSumStruct ρ π 𝒯 →
    (aux_sym_2041 ℚ (ρ true R) - 1) * (aux_sym_2041 ℚ (ρ true R) - 1) = 0 → aux_sym_2941 (aux_sym_2041 ℚ (ρ true R) - 1) → aux_sym_8626 (aux_sym_2041 ℚ (ρ true R) - 1) ≠ 0 →
    ∀ a ∈ 𝒯, (∀ j, auxDef_12497 c₀ (a j)) → aux_sym_1601 (aux_sym_10014 ⊥ (aux_sym_151 a)) N → (∀ T ∈ 𝒯, aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ (aux_sym_151 a)) (aux_sym_151 T)) → ∀ s ∈ 𝒯,
    (∀ γ, aux_sym_2041 ℚ (ρ true (γ * R * γ⁻¹)) - 1 ∈ aux_sym_10014 (submoduleDef_146 r) (s true)) → ∃ N' ≤ (N + 2) ^ c, AuxNs200 N' (s true) := by
  obtain ⟨c₁, h_step_38429, aux_sym_3763⟩ := F.aux_lem_24215 aux_sym_3029 g r hc R₀ hB₀ hg₀ hr₀ hc₀
  obtain ⟨c₂, h_step_9344, aux_sym_5325⟩ := F.aux_le_lem_6740 aux_sym_6905 ms g r hc R₀ hB₀ hg₀ hr₀ hc₀
  obtain ⟨c₃, h_step_13976, h_step_40615⟩ := aux_le_lem_10003 F.l1 aux_sym_9096 g R₀ hB₀ hg₀
  have h_step_31910 := AuxNs893.R.card_le_lem_119 hB₀ hg₀
  obtain ⟨c₄, h_step_8842, aux_sym_10535⟩ := AuxNs893.R.aux_le_lem_9453 (Fintype.card (aux_sym_6975 g) + 1) (((c₁ + 2) * c₂ + 2) * (c₃ + 1) * 4)
  refine ⟨c₄, (by refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 11) hB₀ ?_) (by norm_num); rw [h_step_8842]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.max) | (apply aux_sym_3620.Le.aux_lem_283; decide)),
    fun G _ ρ π 𝒯 R N D r1 r2 aux_sym_1252 a ha red sz ad s hs nu => ?_⟩
  have m := D.mem
  obtain ⟨𝔮, aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603⟩ := aux_sym_3763 a N red sz
  have aux_sym_6480 : ∀ T ∈ 𝒯, aux_sym_2832.aux_sym_7570 𝔮 (T true) := fun T h =>
    ⟨m T h _, fun A hA => (aux_lem_25848.1 (aux_sym_2634 hA)).2, aux_lem_4604 aux_sym_619 (aux_sym_6603 T (m T h) (ad T h))⟩
  obtain ⟨q, v₀, 𝔥, B, q0, aux_sym_1323, bv, s1, s2, hb, h1, h2, h3⟩ := aux_sym_5325 𝔮 _ _ (red true) (aux_sym_6480 a ha) aux_sym_7014
  have aux_sym_5420 : ∀ γ δ, auxDef_13176 ℚ (ρ true γ) (aux_sym_2041 ℚ (ρ true δ) - 1) = aux_sym_2041 ℚ (ρ true (γ * δ * γ⁻¹)) - 1 := fun γ δ => by
    rw [aux_eq_lem_6241, map_mul, map_mul, map_inv]
  have aux_sym_2030 : ∀ δ, aux_sym_8626 (aux_sym_2041 ℚ (ρ true δ) - 1) = aux_sym_2041 ℚ (π true δ) - 1 := fun δ => by
    rw [aux_eq_lem_6739, aux_eq_lem_10130, aux_sym_2041, aux_sym_2041, (D.aux_sym_5410 true δ).2]; rfl
  have aux_sym_8905 : ∀ γ, aux_sym_7290 0 (aux_sym_2041 ℚ (ρ true (γ * R * γ⁻¹)) - 1) := fun γ => aux_sym_5420 γ R ▸ aux_sym_7290.aux_sym_7833
    ⟨r2, by rw [sub_mul, aux_eq_lem_14449 (D.aux_sym_5410 true R).1]; simp⟩ (D.aux_sym_5410 true γ).1
  have aux_sym_9368 : ∀ γ, (aux_sym_2041 ℚ (π true (γ * R * γ⁻¹)) - 1) * (aux_sym_2041 ℚ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← aux_sym_2030, ← aux_eq_lem_16476 (aux_sym_8905 γ) (aux_sym_8905 γ), ← aux_sym_5420, ← aux_eq_lem_8543, r1, aux_eq_zero_lem_2173]; rfl
  have h_step_3677 : ∀ γ, (aux_sym_2041 ℝ (π true (γ * R * γ⁻¹)) - 1) * (aux_sym_2041 ℝ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← aux_eq_lem_9669, ← aux_sym_9370, aux_sym_9368, matrix_eq_zero_lem_22]
  have xs : ∀ γ, aux_sym_2941 (aux_sym_2041 ℚ (π true (γ * R * γ⁻¹)) - 1) := fun γ => by
    obtain ⟨_, _, h, -⟩ := F.aux_lem_3344 (aux_sym_8905 γ)
    rwa [aux_sym_2030] at h
  obtain ⟨𝒰, u1, aux_sym_8753⟩ := submodule_mem_lem_22 D.pure R aux_sym_9368 xs
  have aux_sym_9735 : ∀ T ∈ 𝒯, aux_sym_822 (aux_sym_358 (T true)) ∈ aux_sym_4713 (aux_sym_9078.aux_decl_364 (aux_sym_358 (a true))) := fun T h =>
    mem_of_complex_lem_198 (aux_lem_4604 (le_sup_left.trans (F.aux_le_lem_4968 aux_sym_3490 (m a ha _) aux_lem_21913)) (aux_sym_6603 T (m T h) (ad T h))) (F.aux_eq_lem_12134 (m T h _))
  have ja : ∀ δ, auxDef_13176 ℝ (π true δ) (aux_sym_822 (aux_sym_358 (a true))) ∈ aux_sym_4713 (aux_sym_9078.aux_decl_364 (aux_sym_358 (a true))) := fun δ => by
    have := aux_sym_9735 _ (D.aux_sym_472 δ a ha)
    rwa [F.aux_eq_lem_10667 (m a ha _) (D.aux_sym_5410 true δ).1 (D.aux_sym_5410 true δ).2, (aux_eq_lem_16387 F.aux_sym_1247 _ (τ := aux_sym_358 _) (m a ha _).2).2] at this
  have aux_sym_2268 : aux_sym_9078.aux_sym_5787 𝒰 (aux_sym_358 (a true)) := aux_sym_8753 _ ⟨a, ha, rfl⟩
  have aux_sym_1793 : aux_sym_9078.aux_sym_5787 𝒰 (aux_sym_358 (s true)) := aux_sym_8753 _ ⟨s, hs, rfl⟩
  obtain ⟨ε, 𝔨, E, aux_sym_5336, aux_sym_5555, aux_sym_7858, aux_sym_755, hk, sk, aux_sym_7353, aux_sym_3055⟩ := aux_sym_1766 F.l1 aux_sym_3490 aux_sym_10256 aux_sym_5791 u1 (by rintro _ ⟨γ, rfl⟩; exact aux_sym_9368 γ) aux_sym_2268 aux_sym_1793
    (by rintro _ ⟨γ, rfl⟩
        refine aux_sym_2804 aux_sym_3490 aux_sym_2268.1 (aux_sym_5236 ?_)
        rw [aux_eq_lem_9669, (aux_sym_8482 (h_step_3677 γ) _).1, ← map_inv]; exact sub_mem (ja _) (ja _))
    (by rintro _ ⟨γ, rfl⟩; have := F.aux_mem_lem_2246 aux_sym_3490 (m s hs _) aux_lem_11128 (nu γ); rwa [aux_sym_2030] at this) (aux_sym_9735 s hs) (h3 _ (aux_sym_6480 a ha)).1
    fun A hA => by obtain ⟨A', x, rfl⟩ := h1 A hA; exact F.aux_mem_lem_2246 aux_sym_3490 (m a ha _) aux_lem_21913 (aux_sym_2634 x)
  obtain ⟨q₁, e, p0, p1, be, he⟩ := h_step_40615 𝔥 _ _ ε (h3 _ (aux_sym_6480 a ha)).1 (of_matrix_submodule_lem_12 s1 (aux_sym_6826 N c₁ c₂)) E.idem E.adj aux_sym_7858 aux_sym_755
  have K1 := aux_sym_6826 N ((c₁ + 2) * c₂) (c₃ + 1)
  have K2 := (Nat.pow_le_pow_right (n := (N + 2) ^ ((c₁ + 2) * c₂) + 2) (by omega) (Nat.le_succ c₃)).trans K1
  have aux_sym_5953 := (aux_sym_6826 N c₁ c₂).trans ((Nat.le_add_right _ 2).trans ((Nat.le_self_pow (Nat.succ_ne_zero c₃) _).trans K1))
  have aux_sym_10644 := aux_sym_10535 N
  rw [pow_mul] at aux_sym_10644
  have K0 : 0 < (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) := by positivity
  generalize (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) = K at K1 K2 aux_sym_5953 aux_sym_10644 K0
  refine ⟨_, le_trans ?_ aux_sym_10644, aux_lem_14664 q0 p0 K0 (aux_lem_804 be (Nat.cast_le.2 K2)) (aux_lem_804 bv (Nat.cast_le.2 aux_sym_5953)) he
    (of_matrix_submodule_lem_12 s1 aux_sym_5953) (of_matrix_submodule_lem_12 s2 aux_sym_5953) E.idem E.adj aux_sym_7858 hb hk sk (fun b h => ?_) aux_sym_7353 (h3 _ (aux_sym_6480 s hs)).2 aux_sym_3055 ?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (p1.trans K2) (aux_sym_1323.trans aux_sym_5953))).trans_eq (by ring)
  · obtain ⟨b₁, aux_sym_2778, y2⟩ := aux_decl_456 F.l1 aux_sym_2268 (fun x hx => hb x (aux_sym_5336 hx))
      (fun w hw => mem_of_matrix_submodule_lem_12 (U := 𝔥.toSubmodule) hb _ (h3 _ (aux_sym_6480 a ha)).1.2.2 _ (aux_sym_8489 hw)) b h
    have h_step_28263 := E.kill _ (aux_sym_3549 ℝ (b - b₁)) fun x hx => by rw [← aux_sym_9370, y2 x hx, matrix_eq_zero_lem_22]
    have aux_sym_9215 : aux_sym_3549 ℝ ε * aux_sym_3549 ℝ b₁ - aux_sym_3549 ℝ b₁ = 0 := submodule_mem_of_matrix_linear_map_lem (aux_sym_3102 (aux_sym_3549 ℝ ε) - LinearMap.id) ⊥ (by
      rintro _ ⟨x, hx, w, -, rfl⟩
      change aux_sym_3549 ℝ ε * aux_sym_3549 ℝ (x * w) - aux_sym_3549 ℝ (x * w) = 0
      rw [aux_sym_9370, ← Matrix.mul_assoc, E.unit (aux_sym_3549 ℝ x) (aux_sym_7332 hx), sub_self]) b₁ aux_sym_2778
    rw [eq_of_matrix_lem_234, Matrix.mul_sub, sub_eq_zero.1 aux_sym_9215, ← aux_sym_9370, sub_eq_zero] at h_step_28263
    rw [aux_lem_11776 h_step_28263]
    have z0 : aux_sym_241 0 0 (0 : aux_sym_2832.aux_sym_8656 g r ℚ) 0 = 0 := by simpa using (F.aux_eq_lem_4391 (-1) 0 0 (0 : aux_sym_2832.aux_sym_8656 g r ℚ) 0 0 0).symm
    let f : aux_sym_2832.aux_sym_8656 g r ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ := ⟨⟨fun v => aux_sym_241 0 0 v 0, fun v v' => by
      simpa using (F.aux_eq_lem_4391 1 0 0 v v' 0 0).symm⟩, fun t v => by simpa [z0] using (F.aux_eq_lem_4391 t 0 0 0 v 0 0).symm⟩
    refine (Submodule.span_le (p := (aux_sym_2974 (submoduleDef_146 r) (s true)).toSubmodule.comap f)).2 ?_ aux_sym_2778
    rintro _ ⟨x, hx, w, hw, rfl⟩
    refine (Submodule.span_le (p := (aux_sym_2974 (submoduleDef_146 r) (s true)).toSubmodule.comap (f ∘ₗ aux_sym_6506 w))).2 ?_ (u1.le hx)
    rintro _ ⟨γ, rfl⟩
    obtain ⟨S, t1⟩ := h2 w hw
    obtain ⟨S', t2⟩ := F.aux_mem_lem_1561 (m a ha _) (aux_sym_2634 t1)
    have aux_sym_6833 := aux_lem_22895 F D aux_lem_11128 hs a ha
    have aux_sym_9222 := neg_mem (aux_iff_lem_2036.1 (sup_le ((F.aux_iff_lem_1782 aux_sym_6833.1 aux_sym_6833.2.1).1 aux_sym_6833) (aux_le_lem_1857 _) t2) _ fun δ => by
      rw [aux_sym_5420 δ (γ * R * γ⁻¹), show δ * (γ * R * γ⁻¹) * δ⁻¹ = δ * γ * R * (δ * γ)⁻¹ by group]; exact nu _) 1
    obtain ⟨v, S'', -, -, aux_sym_8421⟩ := F.aux_lem_3344 (aux_sym_8905 γ)
    rw [map_one, aux_sym_10022, neg_sub, aux_sym_8421, aux_sym_2030, F.aux_lem_16282 _ _ _ _ _ _ (xs γ) aux_lem_26010] at aux_sym_9222
    simp only [mul_zero, zero_mul, sub_zero, Matrix.zero_mul, zero_smul, add_zero, neg_zero] at aux_sym_9222
    obtain ⟨_, aux_sym_9739⟩ := F.aux_mem_lem_1561 (m s hs _) aux_sym_9222
    exact F.aux_mem_lem_1593 (m s hs _) aux_sym_9739
  · obtain ⟨aux_sym_2778, y2⟩ := aux_eq_lem_16387 F.aux_sym_1247 (π true (1 * R * 1⁻¹)) aux_sym_1793.1
    have h_step_28263 : aux_sym_2041 ℝ (π true (1 * R * 1⁻¹)) - 1 ∈ aux_sym_4713 𝒰 := aux_eq_lem_9669 (K := ℝ) _ ▸ aux_sym_7332 (u1.ge (Submodule.subset_span ⟨1, rfl⟩))
    have aux_sym_9215 := neg_mem (aux_mem_lem_1350 aux_sym_1793.2.2 _ h_step_28263)
    rw [neg_sub] at aux_sym_9215
    refine ⟨_, ⟨aux_sym_2778, aux_sym_7129 aux_sym_5555 (aux_sym_5236 ?_)⟩, fun h => aux_sym_1252 ?_⟩
    · rw [y2, (aux_sym_8482 (h_step_3677 1) _).2]
      exact add_mem (nsmul_mem aux_sym_9215 2) (aux_mem_lem_37 (fun _ a _ b => aux_sym_10238 a b) _ h_step_28263 _ aux_sym_9215)
    · rw [h, auxDef_13176] at y2
      have h_step_20990 := (trace_eq_zero_lem_6 F.l1 aux_sym_1793.1 (z := aux_sym_2041 ℝ (π true (1 * R * 1⁻¹)) - 1) (by
        have i := aux_eq_lem_7315 (R := ℝ) (π true (1 * R * 1⁻¹))
        generalize aux_sym_2041 ℝ (π true (1 * R * 1⁻¹))⁻¹ = t' at y2 i
        generalize aux_sym_2041 ℝ (π true (1 * R * 1⁻¹)) = t at y2 i
        linear_combination (norm := noncomm_ring) -(y2 * t) - t * aux_sym_822 (aux_sym_358 (s true)) * i)).2 (by
          rw [eq_neg_of_add_eq_zero_left (aux_lem_9645 aux_sym_3490 aux_sym_1793.2.1 h_step_28263), neg_mul, mul_assoc (J (Fin g) ℝ), h_step_3677]; simp)
      rw [← aux_eq_lem_9669, ← matrix_eq_zero_lem_22] at h_step_20990
      rw [aux_sym_2030]; simpa using aux_lem_11776 h_step_20990
theorem aux_lem_11022 (F : aux_sym_2504) (aux_sym_3490 : aux_sym_1764) (aux_sym_10256 : aux_sym_3740) (aux_sym_5791 : aux_sym_10759) (red : N.aux_sym_7693) (aux_sym_6905 : finrankComplexDef_5) (ms : auxDef_723) (aux_sym_3029 : traceSubmoduleComplexDef_2) (aux_sym_9096 : submoduleCardSumDef) : auxDef_1224 :=
  fun g r R₀ hB₀ hg₀ hr₀ => by
  obtain ⟨c₀, hc, hc₀, red⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀⁻¹ ≤ aux_sym_3620.E 1 R₀ ∧ ∀ τ ∈ aux_sym_5808 g, ∃ γ : aux_sym_5458 g, AuxNs143 c₀ (aux_sym_47 γ.1 τ) :=
    ⟨1 / N.aux_sym_27 g, by unfold N.aux_sym_27; positivity, by
      rw [one_div, inv_inv]; exact Nat.cast_le.2 (by refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 0) hB₀ ?_) (by norm_num); unfold N.aux_sym_27; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.max) | (apply aux_sym_3620.Le.aux_lem_283; decide)),
      fun τ h => ((red g).1 τ h).imp fun _ => (red g).2 _⟩
  obtain ⟨c, h_step_12990, e0⟩ := aux_ne_zero_lem_711 F aux_sym_3490 aux_sym_10256 aux_sym_5791 aux_sym_6905 ms aux_sym_3029 aux_sym_9096 g r hc R₀ hB₀ hg₀ hr₀ hc₀
  refine ⟨c, h_step_12990, fun G _ ρ π 𝒯 R N D r1 r2 aux_sym_1252 a ha sz ad s hs nu => ?_⟩
  choose α hα hr using fun j => (F.aux_sym_9946 g r).2.2.2.2.2.2 c₀ red (a j) (D.mem a ha j)
  obtain ⟨π', D'⟩ := F.aux_lem_9394 D hα
  obtain ⟨δ, d1, -, -, aux_sym_5663⟩ := F.aux_sym_3228 hα
  have c := F.aux_lem_32856 (𝔲 := ⊥) (F.aux_eq_lem_12623 (D.mem a ha)).1 d1
  rw [aux_sym_5663 a (D.mem a ha)] at c
  have e : ∀ x : aux_sym_5458 (g + r), aux_sym_345 (x.1 - 1) = aux_sym_2041 ℚ x - 1 := fun x => by
    have := map_sub (Int.castRingHom ℚ).mapMatrix x.1 1
    rw [map_one] at this; exact this
  have aux_sym_8905 : aux_sym_7290 0 (aux_sym_2041 ℚ (ρ true R) - 1) := ⟨by
    have h := congrArg (Int.castRingHom ℚ).mapMatrix r2
    rw [map_add, map_mul, map_mul, map_zero, show (Int.castRingHom ℚ).mapMatrix (J _ ℤ) = J _ ℚ by
      ext (i | i) (j | j) <;> simp [J, one_apply]] at h
    rw [← e]; exact h, by rw [sub_mul, aux_eq_lem_14449 (D.aux_sym_5410 true R).1]; simp⟩
  obtain ⟨N', n1, aux_sym_6544⟩ := e0 G _ π' _ R N D' (by
      rw [aux_eq_lem_8186, ← aux_eq_lem_6241, ← aux_eq_lem_8543, ← e, ← aux_sym_6091.G.aux_sym_2869, r1, show aux_sym_345 0 = 0 from Matrix.map_zero _ Int.cast_zero,
        aux_eq_zero_lem_2173]) (by rw [aux_eq_lem_8186, ← aux_eq_lem_6241]; exact aux_lem_31153 _ _ aux_sym_8905.1) (fun h => aux_sym_1252 (by
      obtain ⟨α₀, e0⟩ := F.aux_eq_lem_10512 (hα true)
      rw [aux_eq_lem_8186, ← aux_eq_lem_6241, aux_eq_lem_3118 aux_sym_8905 (hα true) e0] at h
      have := congrArg (auxDef_13176 ℚ α₀⁻¹) h
      rw [aux_eq_lem_3584, aux_eq_zero_lem_2173, ← e] at this
      rw [← sub_eq_zero, ← aux_eq_lem_10130 (r := r)]
      ext i j
      exact Int.cast_eq_zero.1 (congrFun (congrFun this i) j))) _ ⟨a, ha, rfl⟩ hr ((F.aux_sym_79 d1 c).1 _ sz)
    (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (aux_sym_2832.aux_sym_7570 _) (aux_sym_5663 P (D.mem P hP))).mp (((F.aux_sym_79 d1 c).2 _).2 (ad P hP)))
    _ ⟨s, hs, rfl⟩ fun γ => by
      rw [aux_eq_lem_8186, ← aux_eq_lem_6241]
      refine (aux_iff_lem_2104 (F.aux_lem_32856 (D.mem s hs true) (hα true)) _).1 (F.aux_mem_lem_2343 (D.mem s hs true) aux_lem_11128
        (aux_iff_lem_698.2 ⟨0, ?_⟩) (e _ ▸ nu γ))
      rw [map_mul, map_mul, map_inv, ← aux_eq_lem_6241]; exact aux_sym_8905.aux_sym_7833 (D.aux_sym_5410 true γ).1
  exact ⟨α true, N', hα true, by exact_mod_cast n1, aux_sym_6544⟩
end aux_sym_2832.aux_sym_7288.G
end
section
namespace aux_sym_2832.aux_sym_7288.G
open Matrix Complex aux_sym_9078 Filter Topology
open aux_sym_9078.aux_sym_5475 (aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_4569 AuxStruct302 auxDef_6169 aux_decl_677 aux_sym_7674 submoduleDef_133 aux_sym_4596 auxDef_6215 aux_sym_192 aux_sym_907 AuxNs457)
open aux_sym_9078.aux_sym_6091.G hiding aux_decl_215 aux_sym_216
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem aux_lem_8000 (F : aux_sym_2504) (aux_sym_3490 : aux_sym_1764) (aux_sym_6905 : finrankComplexDef_5) : auxDef_1689 := fun g r R₀ hB₀ hg₀ _ => by
  have h_step_31910 := AuxNs893.R.card_le_lem_119 hB₀ hg₀
  obtain ⟨c, h_step_26022, hc⟩ := AuxNs893.R.aux_le_lem_9453 ((Fintype.card (aux_sym_6975 g) + 2) ^ 10) (2 * 10)
  refine ⟨c, (by refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 1) hB₀ ?_) (by norm_num); rw [h_step_26022]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.max) | (apply aux_sym_3620.Le.aux_lem_283; decide)),
    fun X 𝔲 u T h ⟨γ, N, hγ, hN, e, 𝔨, B, v₀, aux_sym_3759, e1, e2, _, bv, sk, s1, s2, aux_sym_5336, aux_sym_5555, aux_sym_7353, aux_sym_6589, aux_sym_3055, aux_sym_2416⟩ => ?_⟩
  have m := (F.aux_sym_3423 h hγ).1
  have ii := F.aux_eq_lem_4093 h hγ
  generalize aux_sym_47 γ.1 T = T₁ at aux_sym_5555 aux_sym_7353 aux_sym_6589 aux_sym_3055 aux_sym_2416 m ii
  have aux_sym_9805 : AuxNs2322 𝔨 B (submoduleDef_139 B) := ⟨sk, fun S hS => aux_lem_11128 S (Submodule.span_mono (by
      rintro _ ⟨b, -, b', -, rfl⟩; exact ((F.m1 g r).1 ℚ 0 0 0 0 0 b b' 0 0).2.2.2.1) hS),
    fun a ha => (aux_sym_5336 a ha).2, fun b hb b' hb' => Submodule.subset_span ⟨b, hb, b', hb', rfl⟩⟩
  obtain ⟨p, d, aux_sym_2105, aux_sym_8380⟩ := F.aux_sym_6713 ((N : ℚ)⁻¹ • v₀.map Int.cast) (c := 0) isSymm_zero
  obtain ⟨t1, t2, aux_sym_9222, aux_sym_8421⟩ := aux_sym_8380 T₁ m
  obtain ⟨𝔫, c1⟩ := exists_of_det_lem d (aux_sym_2832.mk false 𝔨 B (submoduleDef_139 B))
  obtain ⟨h_step_31483, c2⟩ := aux_exists_lem_379 γ⁻¹ 𝔫
  have aux_sym_10678 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_3759.ne'
  have un : ∀ {κ : Type} (b : Matrix (aux_sym_6975 g) κ ℚ), aux_sym_345 e * b = N • b → ((N : ℝ)⁻¹ • aux_sym_3549 ℝ (aux_sym_345 e)) * aux_sym_3549 ℝ b - aux_sym_3549 ℝ b = 0 :=
    fun b k => by
      rw [Matrix.smul_mul, ← aux_sym_9370, k, ← Nat.cast_smul_eq_nsmul ℚ, eq_of_matrix_lem_400, Rat.cast_natCast, smul_smul,
        inv_mul_cancel₀ aux_sym_10678, one_smul, sub_self]
  have aux_sym_8753 : ∀ b ∈ aux_sym_9204 ℝ B, ((N : ℝ)⁻¹ • aux_sym_3549 ℝ (aux_sym_345 e)) * b = b := fun b hb =>
    sub_eq_zero.1 (mem_of_matrix_submodule_lem_21 (aux_sym_3102 _ - LinearMap.id) ⊥ (fun b hb => un b (aux_sym_5555 b hb).1) b hb)
  have i0 := F.aux_sym_7068 aux_sym_3490 aux_sym_6905 t1 u aux_sym_9805 (ε := (N : ℝ)⁻¹ • aux_sym_3549 ℝ (aux_sym_345 e)) (by
      have := congrArg (fun M => aux_sym_3549 ℝ (aux_sym_345 M)) e2
      simp only [aux_sym_6091.G.aux_sym_2869, aux_sym_9370, show aux_sym_345 (J (Fin g) ℤ) = J (Fin g) ℚ by
        ext (i | i) (j | j) <;> simp [aux_sym_345, J, one_apply], aux_eq_lem_13394] at this
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this)
    (fun Y hY => sub_eq_zero.1 (mem_of_submodule_linear_map_lem_3 (aux_sym_3102 _ - LinearMap.id) ⊥ (fun b hb => un b (aux_sym_5336 b hb).1) Y hY)) aux_sym_8753
    (fun b hb => by
      rw [(F.aux_sym_4723 g r _ p).2.2.1 _ _ t1, t2, aux_sym_2105 _ _ _ aux_lem_26010]
      have := add_mem (aux_sym_5555 b hb).2 (LieSubalgebra.smul_mem _ 1 ((le_sup_right : aux_sym_2832.aux_decl_215 g _ ≤ aux_sym_2974 (submoduleDef_146 r) T₁)
        (((F.m1 g r).2.2.1 _ _).2 ⟨_, Submodule.subset_span
          ((F.m1 g r).1 ℚ 0 0 0 0 0 ((N : ℚ)⁻¹ • v₀.map Int.cast) b 0 0).2.2.2.1, rfl⟩)))
      rw [F.aux_eq_lem_4391] at this
      generalize (N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) = b₀ at this ⊢
      simpa [show aux_sym_6869 b₀ 0 = 0 by simp [aux_sym_6869]] using this)
    (by rw [aux_sym_9222, smul_mul_assoc]; exact Submodule.smul_mem _ _ aux_sym_7353) (by
      have k := Submodule.smul_mem _ (N : ℝ)⁻¹ aux_sym_6589
      have k' := sub_eq_zero.1 (un (aux_sym_345 e) (by
        rw [← aux_sym_6091.G.aux_sym_2869, e1]; exact map_nsmul (Int.castRingHom ℚ).mapMatrix N e))
      rw [← aux_sym_8753 _ k, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, show toR (aux_sym_345 e) = aux_sym_3549 ℝ (aux_sym_345 e) from rfl, k',
        smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_sub] at k
      rw [aux_sym_8421]
      convert k using 3
      ext; simp [aux_sym_4062]) (aux_sym_9222 ▸ aux_sym_3055) (aux_sym_9222 ▸ aux_sym_2416)
  have aux_sym_7635 := F.aux_lem_31109 (F.aux_sym_9366 (aux_lem_7420 hγ)) c2 (F.aux_lem_31109 p c1 i0)
  rw [t2, ← F.aux_sym_4863, ii] at aux_sym_7635
  have sp := F.aux_lem_31897 aux_sym_9805 (P := (Fintype.card (aux_sym_6975 g) + 2) * (N + 2) ^ 2) aux_sym_3759 (by nlinarith [Nat.zero_le (Fintype.card (aux_sym_6975 g) * (N + 2) ^ 2)])
    ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
    (by nlinarith [Nat.zero_le (Fintype.card (aux_sym_6975 g) * (N + 2) ^ 2)])
    (aux_sym_4484.up (a := N ^ 2) ⟨v₀, aux_iff_lem_1129.1 (by exact_mod_cast bv), rfl⟩
      (by nlinarith [Nat.zero_le (Fintype.card (aux_sym_6975 g) * (N + 2) ^ 2)])) s1 s2 c1
  refine ⟨h_step_31483, aux_sym_7635.1, aux_sym_7635.2.1, aux_sym_7635.2.2, (F.aux_sym_79 (aux_lem_7420 hγ) c2).1 _ (aux_lem_27392 ⟨1, aux_sym_9937, sp.trans (Submodule.span_mono
    fun A ⟨a, Z, aux_sym_7014, aux_sym_619⟩ => ⟨a, Z, aux_sym_7014, aux_sym_619.trans (aux_sym_10022 A).symm⟩)⟩ (Nat.le_floor ?_))⟩
  rw [mul_pow, ← pow_mul]
  refine (Nat.cast_le.2 (hc N)).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith) c
end aux_sym_2832.aux_sym_7288.G
end
section
namespace aux_sym_2832.aux_sym_7288.G
open Matrix Complex aux_sym_9078 Filter Topology
open aux_sym_9078.aux_sym_5475 (aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_4569 AuxStruct302 auxDef_6169 aux_decl_677 aux_sym_7674 submoduleDef_133 aux_sym_4596 auxDef_6215 aux_sym_192 aux_sym_907 AuxNs457)
open aux_sym_9078.aux_sym_6091.G hiding aux_decl_215 aux_sym_216
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem submonoid_le_lem (aux_sym_4680 : aux_sym_6091.linIndepSubmonoidDef) (gp : submonoidPrimeCardDef) (G R₀ : ℕ) (hB₀ : aux_sym_3620.aux_sym_6058 R₀) (hg₀ : G ≤ R₀) : ∃ c : ℕ, c ≤ aux_sym_3620.E 5 R₀ ∧
    ∀ (Γ : Type) [Group Γ] (σ σ' : Γ →* aux_sym_5458 G) (α α' : aux_sym_5458 G) (A : Set Γ)
    (y : aux_decl_822 G ℤ) (K : ℕ) (B : ℝ), Submonoid.closure A = ⊤ → (∀ γ, AuxNs1940 4 (σ γ).1 1) → (∀ γ, AuxNs1940 4 (σ' γ).1 1) → 2 ≤ B →
    aux_sym_5701 B (auxDef_6169 α * y * auxDef_6169 α'⁻¹) → aux_sym_6091.AuxStruct242 (auxDef_6215 α σ) A B → aux_sym_6091.AuxStruct242 (auxDef_6215 α' σ') A B → ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧
      (aux_sym_2733 : ℝ) ≤ B ^ (K + 2) ^ c ∧ AuxNs1384 K c aux_sym_2733 fun γ => auxDef_6169 (σ γ) * y * auxDef_6169 (σ' γ)⁻¹ := by
  obtain ⟨c₃, h_step_13976, aux_sym_4680⟩ := aux_sym_4680 G R₀ hB₀ hg₀
  obtain ⟨c₄, h_step_46675, gp⟩ := gp ((aux_sym_6975 G × aux_sym_6975 G) × (aux_sym_6975 G × aux_sym_6975 G)) _ (hB₀.E 1) (AuxNs893.R.card_le_lem_155 hB₀ hg₀)
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_46675
  refine ⟨c₃ + 1 + c₄, (by refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 4) hB₀ ?_) (by norm_num); repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.max) | (apply aux_sym_3620.Le.aux_lem_283; decide)),
    fun Γ _ σ σ' α α' A y K B gen f f' hB hy s s' => ?_⟩
  obtain ⟨b, -⟩ := aux_sym_4680 Γ _ _ A _ _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  let e : aux_decl_822 G ℤ →+ ((aux_sym_6975 G × aux_sym_6975 G) × (aux_sym_6975 G × aux_sym_6975 G) → ℤ) := AddMonoidHom.mk' (fun y q => y q.1 q.2) fun _ _ => rfl
  let e' : ((aux_sym_6975 G × aux_sym_6975 G) × (aux_sym_6975 G × aux_sym_6975 G) → ℤ) →+ aux_decl_822 G ℤ :=
    AddMonoidHom.mk' (fun y => of fun a b => y (a, b)) fun _ _ => rfl
  have z : ∀ γ, auxDef_6169 (auxDef_6215 α σ γ) * (auxDef_6169 α * y * auxDef_6169 α'⁻¹) * auxDef_6169 (auxDef_6215 α' σ' γ)⁻¹ =
      auxDef_6169 α * (auxDef_6169 (σ γ) * y * auxDef_6169 (σ' γ)⁻¹) * auxDef_6169 α'⁻¹ := fun γ => by
    rw [aux_eq_lem_8186, aux_eq_lem_8186, _root_.conj_inv, aux_eq_lem_740, aux_eq_lem_740, aux_eq_lem_740, aux_eq_lem_740]
    linear_combination (norm := noncomm_ring) auxDef_6169 α * auxDef_6169 (σ γ) * aux_eq_lem_2144 α * y * auxDef_6169 α'⁻¹ * auxDef_6169 α' * auxDef_6169 (σ' γ)⁻¹ * auxDef_6169 α'⁻¹
      + auxDef_6169 α * auxDef_6169 (σ γ) * y * aux_eq_lem_2144 α' * auxDef_6169 (σ' γ)⁻¹ * auxDef_6169 α'⁻¹
  obtain ⟨aux_sym_2733, n1, aux_sym_6544, aux_sym_1186⟩ := gp Γ (fun γ => e (auxDef_6169 (auxDef_6215 α σ γ) * (auxDef_6169 α * y * auxDef_6169 α'⁻¹) * auxDef_6169 (auxDef_6215 α' σ' γ)⁻¹)) A K
    (B ^ (c₃ + 1)) gen (fun γ => by
      obtain ⟨M, h⟩ := aux_decl_635 (auxDef_6215 α σ) (auxDef_6215 α' σ') (fun γ => aux_lem_7557 α (f γ)) (fun γ => aux_lem_7557 α' (f' γ))
        (auxDef_6169 α * y * auxDef_6169 α'⁻¹) γ
      exact ⟨e.comp (M.comp e'), fun δ => congrArg e (h δ)⟩) (hB.trans (aux_le_lem_10351 hB _)) fun k γ hw i =>
      ((b k γ hw).1 i.1 i.2).trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  have aux_sym_4725 : ∀ x, auxDef_6169 α⁻¹ * (auxDef_6169 α * x * auxDef_6169 α'⁻¹) * auxDef_6169 α' = x := fun x => by
    linear_combination (norm := noncomm_ring) aux_eq_lem_2144 α * x * auxDef_6169 α'⁻¹ * auxDef_6169 α' + x * aux_eq_lem_2144 α'
  refine ⟨aux_sym_2733, n1, aux_sym_6544.trans ?_, fun l hl hd φ ⟨γ, h⟩ => ?_⟩
  · rw [← pow_mul, pow_add (K + 2)]
    exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le)
  · simp only [z] at aux_sym_1186
    have := aux_sym_1186 l hl hd (φ.comp (((AddMonoidHom.mulRight (auxDef_6169 α')).comp (AddMonoidHom.mulLeft (auxDef_6169 α⁻¹))).comp e'))
    obtain ⟨j, k⟩ := this.resolve_left fun k => h ((congrArg φ (aux_sym_4725 _)).symm.trans (k γ))
    refine ⟨j, aux_lem_26520 (fun γ ⟨γ', s, aux_sym_5336, aux_sym_5555⟩ => ⟨γ', s, fun i => ?_, aux_sym_5555.trans (congrArg φ (aux_sym_4725 _)).symm.dvd⟩) (by omega) k⟩
    have := of_matrix_lem_129 (of_matrix_lem_354 (auxDef_6169 α) aux_sym_5336) (auxDef_6169 α'⁻¹) i.1 i.2
    rwa [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at this
theorem aux_lem_33437 (F : aux_sym_2504) (aux_sym_2187 : aux_sym_6390) (aux_sym_4680 : aux_sym_6091.linIndepSubmonoidDef) (gp : submonoidPrimeCardDef) (e1 : auxDef_2241) (e2 : auxDef_1224) (aux_sym_5862 : mvpolySubmonoidCardDef) : mvpolyFinrankPrimeDef :=
  fun g r M c₀ d _ R₀ hB₀ hg₀ hr₀ h_step_7816 hc₀ hd₀ => by
  obtain ⟨c₁, h_step_38429, aux_sym_5862⟩ := aux_sym_5862 g r c₀ d R₀ hB₀ hg₀ hr₀ hc₀ hd₀
  obtain ⟨c₂, h_step_9344, aux_sym_3750⟩ := submonoid_le_lem aux_sym_4680 gp (g + r) _ (hB₀.E 1) (AuxNs893.R.aux_sym_5847 hB₀ hg₀ hr₀)
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_9344
  obtain ⟨c₃, h_step_13976, e2⟩ := e2 g r R₀ hB₀ hg₀ hr₀
  obtain ⟨c₄, h_step_8842, pb⟩ := aux_sym_3620.aux_le_lem_373 3 (c₁ + c₂ + 1)
  refine ⟨c₁ + c₂ + (c₁ + 2) * c₃ + c₄, (by refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 40) hB₀ ?_) (by norm_num); rw [h_step_8842, Nat.ceil_ofNat]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.max) | (apply aux_sym_3620.Le.aux_lem_283; decide)),
    fun X hX => ?_⟩
  obtain ⟨B, h_step_20034, e1⟩ := e1 g r M (2 ^ X ^ c₁) (R₀ + 2 ^ X ^ c₁) (hB₀.mono (Nat.le_add_right _ _)) (le_add_right hg₀)
    (le_add_right hr₀) (le_add_right h_step_7816) (Nat.le_add_left _ _)
  refine ⟨B, AuxNs893.R.shift (hB₀.E 42) (aux_sym_3620.aux_le_lem_6896 _ _) (aux_sym_3620.up h_step_38429) le_rfl h_step_20034, fun e _ h S Γ ρ hd aux_sym_3836 => ?_⟩
  clear h_step_20034 h_step_38429 h_step_9344 h_step_13976 h_step_8842
  obtain ⟨s, y, n, β, aux_sym_5201, T, π, A, α, aux_sym_2030, D, gen, aux_sym_8407, aux_sym_6691, a, ha, s1, s2, ad⟩ := aux_sym_5862 X e h S Γ ρ hX hd aux_sym_3836
  refine ⟨s, y, n, β, aux_sym_5201, T, aux_sym_2030, fun K κ t => ?_⟩
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hE : (2 : ℝ) ≤ 2 ^ X ^ c₁ := le_self_pow₀ (by norm_num) (by positivity)
  have aux_sym_3652 : (2 : ℝ) ^ X ^ c₁ ≤ (2 ^ X ^ c₁) ^ 3 := aux_le_lem_10351 hE 2
  have aux_sym_9157 : ∀ j γ, AuxNs1940 4 (ρ j γ).1 1 := fun j γ p q => by
    have := (aux_sym_3836.grp γ).2.1 (aux_sym_1143 j p) (aux_sym_1143 j q)
    rw [(aux_sym_3836.grp γ).1, ← aux_eq_lem_8418] at this
    change _ ∣ (aux_sym_6682 j j (aux_decl_170 fun j => (ρ j γ).1) - aux_sym_6682 j j (aux_decl_170 fun _ => 1) : AuxNs196 (g + r) ℤ) p q at this
    rwa [aux_eq_lem_1508, aux_eq_lem_1508, if_pos rfl, if_pos rfl] at this
  have sh : ∀ j, aux_sym_6091.AuxStruct242 (auxDef_6215 (α j) (ρ j)) A ((2 ^ X ^ c₁) ^ 3) := fun j γ k =>
    ⟨aux_lem_804 ((aux_sym_8407 j).2 γ (.inl k)).1 aux_sym_3652, aux_lem_804 (aux_lem_32661 ((aux_sym_8407 j).2 γ (.inl k)).1) aux_sym_3652⟩
  have hW : (1 : ℝ) ≤ ((2 ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂ := one_le_pow₀ (by linarith)
  have aux_sym_4440 : ((((2 : ℝ) ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂) ^ n ≤ Real.exp ((X + K) ^ (c₁ + c₂ + (c₁ + 2) * c₃ + c₄)) := by
    have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have := aux_sym_2030.card
    simp only [← pow_mul]
    refine (pow_le_pow_left₀ (by norm_num) (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) _).trans ?_
    rw [← Real.exp_nat_mul, mul_one]
    refine Real.exp_le_exp.2 (le_trans ?_ ((pb _ (by linarith)).trans
      (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c₄ _))))
    push_cast
    calc _ ≤ ((X : ℝ) + K) ^ c₁ * 3 * (X + K) ^ c₂ * (X + K) := by
          have h1 : (X : ℝ) ≤ X + K := by linarith
          have h2 : (K : ℝ) + 2 ≤ X + K := by linarith
          have h3 : (n : ℝ) ≤ X + K := by linarith
          gcongr
      _ = _ := by ring
  have hα := fun j => (aux_sym_8407 j).1
  rcases t with t | t
  · obtain ⟨aux_sym_2733, n1, aux_sym_6544, aux_sym_1186⟩ := aux_lem_721 hW (fun i => aux_sym_10325 ρ (fun u => (β i u).1) (κ i) (T i) (.inl t : aux_sym_7292 g r M)) _
      fun i ⟨st, b, l1, aux_sym_1247⟩ => aux_sym_3750 Γ (ρ true) (ρ false) (α true) (α false) A (auxDef_6169 (κ i)) K _ gen (aux_sym_9157 _) (aux_sym_9157 _)
        (hE.trans aux_sym_3652) (by
          have := aux_sym_6691 i _ b (aux_lem_13991 st.1) l1 aux_sym_1247
          rw [← aux_eq_lem_740, ← aux_eq_lem_740]
          exact aux_lem_804 (of_matrix_lem_266 this (of_matrix_lem_127 (aux_lem_32661 this))) (aux_sym_8728 hE).1) (sh _) (sh _)
    refine ⟨aux_sym_2733, n1, aux_sym_6544.trans aux_sym_4440, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    refine (aux_sym_1186 (fun L z => ∀ A, aux_sym_345 A ∈ aux_sym_10014 𝔲 (aux_sym_2646 false p.2.1) → ∃ B, aux_sym_345 B ∈ aux_sym_10014 𝔲 (aux_sym_2646 true p.2.1) ∧ AuxNs1940 L (aux_sym_387 z A) B)
      (fun i ⟨st, b, l1, aux_sym_1247⟩ => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i aux_sym_1028 => aux_lem_26520
        (fun γ ⟨γ', ⟨s, _, s1, s2⟩, hh⟩ => ⟨γ', 1, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i aux_sym_1028)⟩
    · by_contra ne
      have aux_sym_4629 : ∀ γ, aux_sym_9078.aux_sym_8668 (aux_sym_345 (ρ true γ * κ i * (ρ false γ)⁻¹).1) (aux_sym_10014 𝔲 (aux_sym_2646 false p.2.1)) (aux_sym_10014 𝔲 (aux_sym_2646 true p.2.1)) :=
        fun γ => of_finrank_lem_8 (fun A hA => by_contra fun k => ne ((aux_ne_zero_lem_1145 aux_sym_2187 hA (by rwa [aux_eq_lem_3244])).imp fun φ k =>
          ⟨⟨γ, by rw [← aux_eq_lem_740, ← aux_eq_lem_740]; exact k.1⟩, k.2⟩)) rk
      obtain ⟨π', D'⟩ := F.aux_lem_9394 D hα
      obtain ⟨δ, d1, -, -, aux_sym_5663⟩ := F.aux_sym_3228 hα
      have hκ := aux_lem_13991 st.1
      have m := D.mem _ ⟨p, hp, rfl⟩
      have c := F.aux_lem_32856 (𝔲 := ⊥) (F.aux_eq_lem_12623 (D.mem a ha)).1 d1
      rw [aux_sym_5663 a (D.mem a ha)] at c
      have cl : (fun j => cond j (aux_sym_47 (κ i).1 b) b) ∈ closure (aux_sym_9431 S) :=
        mem_closure_of_tendsto (f := fun x : ℝ => fun j => aux_sym_2646 j (β i (x * I)).1) (b := atTop)
          (tendsto_pi_nhds.2 (by rintro (_ | _); exacts [l1.2, aux_sym_1247.2]))
          ((eventually_gt_atTop 0).mono fun x hx => ⟨_, (aux_sym_2030.aux_sym_1028 i).2 _ (by simpa [aux_sym_5475.AuxNs14] using hx), rfl⟩)
      have := e1 Γ _ π' _ 𝔲 (aux_sym_47 (α false).1 b) (α true * κ i * (α false)⁻¹) (X ^ c₁) t D' u
        (aux_sym_7901 (aux_sym_7901 (hα _) hκ) (aux_lem_7420 (hα _))) (by exact_mod_cast aux_sym_6691 i _ b hκ l1 aux_sym_1247) (F.aux_sym_3423 l1.1 (hα _)).1
        (by
          convert F.aux_mem_lem_79 hα D.mem (by rintro (_ | _); exacts [l1.1, aux_sym_1247.1]) cl using 1
          funext j; cases j
          · rfl
          · change aux_sym_47 _ (aux_sym_47 _ _) = aux_sym_47 _ (aux_sym_47 _ _)
            rw [← F.aux_eq_lem_6882 l1.1 (aux_sym_7901 (aux_sym_7901 (hα _) hκ) (aux_lem_7420 (hα _))) (hα _), inv_mul_cancel_right,
              F.aux_eq_lem_6882 l1.1 (hα _) hκ]) _ ⟨a, ha, rfl⟩ ((F.aux_sym_79 d1 c).1 _ s1) s2
        (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (aux_sym_2832.aux_sym_7570 _) (aux_sym_5663 P (D.mem P hP))).mp (((F.aux_sym_79 d1 c).2 _).2 (ad P hP))) _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        (fun γ => by
          refine aux_lem_11961 (aux_lem_9933 (aux_lem_9933 (F.aux_lem_32856 (m true) (hα true)) (aux_sym_4629 γ)) (aux_lem_9174 (F.aux_lem_32856 (m false) (hα false)))) ?_
          simp only [aux_eq_lem_8186]; group) α hα
        (by rw [show (α true)⁻¹ * (α true * κ i * (α false)⁻¹) * α false = κ i by group]; exact st.1)
      simp only [aux_sym_192, F.aux_eq_lem_4093 (m _) (hα _)] at this
      obtain ⟨⟨𝔮, N, aux_sym_1323, aux_sym_1492⟩, aux_sym_4257⟩ := this
      exact no ⟨⟨𝔮, N, aux_sym_1323.trans (by rw [Nat.cast_pow]; exact pow_le_pow_right₀ (by linarith) (by omega)), aux_sym_1492⟩, aux_sym_4257⟩
    · rw [s1 rfl, one_smul] at s2
      simp only [one_smul, ← aux_eq_lem_740]
      exact aux_lem_12402 s2
    · have := of_matrix_lem_129 k.2 ((ρ true γ' * κ i * (ρ false γ')⁻¹)⁻¹).1
      simp only [aux_sym_7835] at this
      rw [sub_mul, mul_assoc B, aux_eq_lem_12303, mul_one] at this
      simp only [← aux_eq_lem_740, aux_eq_lem_15436]
      exact this
  · obtain ⟨aux_sym_2733, n1, aux_sym_6544, aux_sym_1186⟩ := aux_lem_721 hW (fun i => aux_sym_10325 ρ (fun u => (β i u).1) (κ i) (T i) (.inr t : aux_sym_7292 g r M)) _
      fun i _ => aux_sym_3750 Γ (ρ true) (ρ true) (α true) (α true) A (aux_decl_677 ((ρ true (T i)).1 - 1)) K _ gen (aux_sym_9157 _) (aux_sym_9157 _)
        (hE.trans aux_sym_3652) (by
          rw [aux_eq_lem_4824, mul_sub, sub_mul, mul_one, aux_eq_lem_12303]
          exact aux_lem_804 (aux_lem_29361 (aux_lem_3376 ((aux_sym_8407 true).2 _ (.inr ⟨i, rfl⟩)).1 aux_lem_5066)) (aux_sym_8728 hE).2) (sh _) (sh _)
    refine ⟨aux_sym_2733, n1, aux_sym_6544.trans aux_sym_4440, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    simp only [aux_eq_lem_11791] at aux_sym_1186
    refine (aux_sym_1186 (fun L z => ∀ A, aux_sym_345 A ∈ aux_sym_10014 (submoduleDef_146 r) (aux_sym_2646 true p.2.1) → ∃ B, aux_sym_345 B ∈ aux_sym_10014 (submoduleDef_146 r) (aux_sym_2646 true p.2.1) ∧
      AuxNs1940 L (aux_sym_387 z A) B) (fun i aux_sym_1028 => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i aux_sym_1028 => aux_lem_26520
        (fun γ ⟨γ', ⟨s, _, _, s2⟩, hh⟩ => ⟨γ', s, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i aux_sym_1028)⟩
    · by_contra ne
      obtain ⟨γ, N, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := e2 Γ ρ π _ (T i) _ D (aux_sym_2030.aux_sym_3790 i true).1 (aux_sym_2030.aux_sym_3790 i true).2 aux_sym_1028 a ha s1 ad _ ⟨p, hp, rfl⟩
        fun γ => aux_iff_lem_2036.2 fun A hA => by_contra fun k => ne ((aux_ne_zero_lem_1145 aux_sym_2187 (z := aux_decl_677 ((ρ true (γ * T i * γ⁻¹)).1 - 1)) hA (by
          rwa [show Matrix.map _ (Int.cast : ℤ → ℚ) = _ from eq_of_ring_hom_lem_130 (Int.castRingHom ℚ) _, aux_eq_lem_14541])).imp
            fun φ k => ⟨⟨γ, k.1⟩, k.2⟩)
      refine no ⟨γ, N, aux_sym_1323, aux_sym_1492.trans (le_trans ?_ (pow_le_pow_right₀ (by linarith)
        (show (c₁ + 2) * c₃ ≤ _ by omega))), aux_sym_4257⟩
      have h5 : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
      have aux_sym_10106 : (4 : ℝ) ≤ X ^ 2 := by nlinarith
      rw [pow_mul, pow_add, Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    · rw [← aux_eq_lem_1125, ← aux_eq_lem_11355]; exact aux_lem_2342 s2
    · rw [aux_eq_lem_14541]; exact k.2
end aux_sym_2832.aux_sym_7288.G
end
