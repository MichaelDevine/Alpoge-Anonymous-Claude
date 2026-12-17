module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace65
public import Proofs.NumberField.NumberFieldPlaceFinrankLe41
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe21
public import Proofs.NumberField.NumberFieldMvpolyPoly53

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain aux_sym_4157
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

open AuxNs2579 in
theorem AuxNs6782.number_field_matrix_le_lem_4 (m d : ℕ) : ∃ c : ℕ,
    ∀ (Φ : Type) [Finite Φ] (n D B k : ℕ) (Ω : Type) (F K : Ω → Type) [∀ o, Field (F o)] [∀ o, NumberField (F o)]
      [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] (J : Ω → ℝ) (S : ∀ o, AuxNs6782 (F o) (K o) Φ)
      (E : ∀ o, Submodule (F o) (K o)) (b : ∀ o, Fin m → K o) (C₀ : ℝ), n * D ≤ B →
      (∀ o, finrank ℚ (F o) = d) → (∀ o, Real.log (discr (F o)).natAbs ≤ C₀ * max 1 (J o)) →
      (∀ o, (S o).SubmoduleStruct (E o) k n D) → (∀ o, LinearIndependent (F o) (b o)) →
      (∀ o, Submodule.span (F o) (Set.range (b o)) = E o) →
      (∀ c₀ (γ : Fin m → ℕ), ∑ a, γ a ≤ n → ∀ i,
        (fun o => (((S o).frame c₀).polyTraceDef (∏ a, ((S o).frame c₀).triv k (b o a) ^ γ a)).coeff i) ∈
          AuxNs2579 F J) →
      ∃ (f : ∀ o, Fin m → K o) (lam : Ω → Fin m → ℝ) (P P' : Matrix (Fin m) (Fin m) (AuxNs2579 F J)) (C : ℝ),
        P' * P = 1 ∧ ∀ o,
          AuxStruct253 (E o) ((S o).aux_decl_422 (E o) k) ((S o).norm B k)
            (c * ((discr (F o)).natAbs : ℝ) ^ c) (f o) (lam o) ∧
          (∀ a, f o a = ∑ i, aux_sym_42 o (P a i) • b o i) ∧ ∀ a, 0 < lam o a ∧ |Real.log (lam o a)| ≤ C * max 1 (J o) := by
  obtain ⟨cf, hcf⟩ := aux_lem_14362
  obtain ⟨c, hc⟩ : ∃ c, c = cf m d := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro Φ _ n D B k Ω F K _ _ _ _ J S E b C₀ hB hd hdisc h_step_34073 hli h_step_26873 aux_sym_6778
  classical
  have hL : ∀ o, 1 ≤ max 1 (J o) := fun o => le_max_left _ _
  obtain ⟨C₁, h_step_12040, hC₁⟩ := aux_sym_385 (F := F) (H := J)
    (α := {t : Φ × (Fin m → Fin (n + 1)) × Fin (n * D + 1) // ∑ a, (t.2.1 a : ℕ) ≤ n})
    fun t => ⟨_, aux_sym_6778 t.1.1 (fun a => t.1.2.1 a) t.2 t.1.2.2⟩
  have h_step_36039 : ∀ o a, b o a ∈ E o := fun o a => h_step_26873 o ▸ Submodule.subset_span ⟨a, rfl⟩
  have h_step_2570 : ∀ o c₀ (γ : Fin m → ℕ), ∑ a, γ a ≤ n → ∀ i,
      ht ((((S o).frame c₀).polyTraceDef (∏ a, ((S o).frame c₀).triv k (b o a) ^ γ a)).coeff i) ≤
        C₁ * max 1 (J o) := by
    intro o c₀ γ hγ i
    by_cases hi : i ≤ n * D
    · have hγ' : ∀ a, γ a < n + 1 := fun a => Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans hγ)
      exact hC₁ ⟨(c₀, fun a => ⟨γ a, hγ' a⟩, ⟨i, Nat.lt_succ_of_le hi⟩), hγ⟩ o
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, aux_sym_2091]
      · exact mul_nonneg h_step_12040 (zero_le_one.trans (hL o))
      · have h1 := (Frame.sum_prod_lem_13 (fun a => (h_step_34073 o).isBounded c₀ _ (h_step_36039 o a)) γ).poly_le_lem_68
        have h2 : (∑ a, γ a) * D ≤ n * D := Nat.mul_le_mul_right D hγ
        omega
  obtain ⟨C, aux_sym_9176, hCs⟩ := AuxNs6782.number_field_finrank_le_lem_14 Φ m n D B d hB
  have key : ∀ o, ∃ (f : Fin m → K o) (lam : Fin m → ℝ) (P P' : Matrix (Fin m) (Fin m) (F o)),
      AuxStruct253 (E o) ((S o).aux_decl_422 (E o) k) ((S o).norm B k) (c * ((discr (F o)).natAbs : ℝ) ^ c) f lam ∧
      (∀ a, f a = ∑ i, P a i • b o i) ∧ P' * P = 1 ∧
      (∀ a i, ht (P a i) ≤ (5 * (C * (C₁ + 1)) + 3 * (Real.log c + c * C₀)) * max 1 (J o)) ∧
      (∀ a i, ht (P' a i) ≤ (5 * (C * (C₁ + 1)) + 3 * (Real.log c + c * C₀)) * max 1 (J o)) ∧
      ∀ a, 0 < lam a ∧ |Real.log (lam a)| ≤ (2 * (C * (C₁ + 1)) + 2 * (Real.log c + c * C₀)) * max 1 (J o) := by
    intro o
    obtain ⟨M, hM, h_step_12413⟩ := hCs (F o) (K o) (S o) (E o) k (b o) (C₁ * max 1 (J o)) (hd o)
      (mul_nonneg h_step_12040 (zero_le_one.trans (hL o))) (h_step_34073 o) (hli o) (h_step_26873 o) (h_step_2570 o)
    obtain ⟨f, lam, hf⟩ := hcf (F o) (K o) m M (E o) _ _ (b o) h_step_12413 (fun v s t => AuxNs6782.norm_le_lem_8 s t)
      (fun v a s => AuxNs6782.aux_eq_lem_118 a s)
    rw [hd o, ← hc] at hf
    obtain ⟨P, P', hP, hPP', h_step_35345, h_step_51688⟩ := h_step_12413.aux_lem_1217 hf
    obtain ⟨N₀, hN₀, h_step_5103, -⟩ := hf.index
    have h_step_8187 : (1 : ℝ) ≤ c * ((discr (F o)).natAbs : ℝ) ^ c := le_trans (by exact_mod_cast hN₀) h_step_5103
    have hc0 : c ≠ 0 := by
      rintro h
      rw [h] at h_step_8187
      norm_num at h_step_8187
    have h_step_804 : ((discr (F o)).natAbs : ℝ) ≠ 0 := by
      exact_mod_cast Int.natAbs_ne_zero.mpr (discr_ne_zero (F o))
    have h_step_6634 : Real.log (c * ((discr (F o)).natAbs : ℝ) ^ c) ≤ (Real.log c + c * C₀) * max 1 (J o) := by
      rw [Real.log_mul (by exact_mod_cast hc0) (pow_ne_zero _ h_step_804), Real.log_pow]
      have h1 := le_mul_of_one_le_right (Real.log_natCast_nonneg c) (hL o)
      have h2 := mul_le_mul_of_nonneg_left (hdisc o) (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
      linarith
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast h_step_12413.pos
    have h_step_14570 : Real.log M ≤ C * (C₁ + 1) * max 1 (J o) :=
      hM.trans (by nlinarith [mul_le_mul_of_nonneg_left (hL o) aux_sym_9176])
    have h_step_17208 := Real.log_nonneg h_step_8187
    have aux_sym_7333 := Real.log_nonneg hM1
    refine ⟨f, lam, P, P', hf, hP, hPP', fun a i => (h_step_35345 a i).trans (by linarith),
      fun a i => (h_step_51688 a i).trans (by linarith), fun a => ?_⟩
    have hlo := h_step_12413.aux_le_lem_3057 hf a
    have hhi := h_step_12413.aux_le_lem_67 hf a
    have hpos : 0 < lam a := lt_of_lt_of_le (by positivity) hlo
    refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩⟩
    · have := Real.log_le_log (by positivity) hlo
      rw [Real.log_inv, Real.log_pow] at this
      push_cast at this
      linarith
    · have := Real.log_le_log hpos hhi
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
      push_cast at this
      linarith
  choose f lam P P' hf hfP hPP' h_step_35345 h_step_51688 aux_sym_6910 using key
  refine ⟨f, lam, Matrix.of fun a i => ⟨fun o => P o a i, aux_iff_lem_47.mpr ⟨_, fun o => h_step_35345 o a i⟩⟩,
    Matrix.of fun a i => ⟨fun o => P' o a i, aux_iff_lem_47.mpr ⟨_, fun o => h_step_51688 o a i⟩⟩, _, ?_,
    fun o => ⟨hf o, hfP o, aux_sym_6910 o⟩⟩
  ext a i o
  have h := congrFun (congrFun (hPP' o) a) i
  rw [Matrix.mul_apply] at h
  change aux_sym_42 o _ = aux_sym_42 o _
  rw [Matrix.mul_apply, map_sum]
  simpa [Matrix.one_apply, apply_ite (aux_sym_42 o)] using h

open AuxNs2579 in
theorem Frame.coeff_mem_of_number_field_lem {Ω : Type} {F K : Ω → Type} [∀ o, Field (F o)]
    [∀ o, NumberField (F o)] [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {J : Ω → ℝ}
    (η : ∀ o, Frame (F o) (K o)) {n : ℕ} (hn : ∀ o, (η o).aux_sym_327 = n) {u : ∀ o, K o}
    (hu : ∀ o, (η o).AuxNs19 (u o))
    (h : ∀ j, j < n → ∀ i, (fun o => ((η o).polyTraceDef (u o ^ (j + 1))).coeff i) ∈ AuxNs2579 F J) (i j : ℕ) :
    (fun o => (((η o).polyFinsetCoeffDef (u o)).coeff j).coeff i) ∈ AuxNs2579 F J := by
  classical
  set S := AuxNs2579 F J
  have hr : ∀ r : ℕ, 0 < r → (fun o => -((r : F o))⁻¹) ∈ S := fun r _ =>
    neg_mem (aux_lem_242 (aux_lem_297 (fun _ => r) (Real.log r) fun o =>
      le_mul_of_one_le_right (Real.log_natCast_nonneg r) (le_max_left _ _)))
  have key : ∀ r, r ≤ n → ∀ i, (fun o => (((η o).polyFinsetCoeffDef (u o)).coeff (n - r)).coeff i) ∈ S := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
    intro hrn i
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · have h1 : ∀ o, ((η o).polyFinsetCoeffDef (u o)).coeff (n - 0) = 1 := fun o => by
        rw [Nat.sub_zero, ← hn o, ← (η o).poly_eq_lem_191 (u o)]
        exact ((η o).poly_lem_139 (u o)).leadingCoeff
      simp only [h1, Polynomial.coeff_one]
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]
        exact S.one_mem
      · simp only [hi, ↓reduceIte]
        exact S.zero_mem
    have hc : ∀ o, ((η o).polyFinsetCoeffDef (u o)).coeff (n - r) = Polynomial.C (-((r : F o))⁻¹) *
        ∑ k ∈ Finset.range r, ((η o).polyFinsetCoeffDef (u o)).coeff (n - k) * (η o).polyTraceDef (u o ^ (r - k)) := fun o => by
      have e := (hu o).poly_finset_mem_lem_10 (j := r) (by rw [hn o]; exact hrn)
      rw [hn o] at e
      rw [e, ← Polynomial.C_eq_natCast, ← mul_assoc, ← Polynomial.C_neg, ← Polynomial.C_mul]
      have : (r : F o) ≠ 0 := Nat.cast_ne_zero.mpr hr0.ne'
      field_simp
      simp
    have : (fun o => (((η o).polyFinsetCoeffDef (u o)).coeff (n - r)).coeff i) = (fun o => -((r : F o))⁻¹) *
        ∑ k ∈ Finset.range r, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i,
          (fun o => (((η o).polyFinsetCoeffDef (u o)).coeff (n - k)).coeff x.1) *
            (fun o => ((η o).polyTraceDef (u o ^ (r - k - 1 + 1))).coeff x.2) := by
      funext o
      rw [hc o, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      simp only [Pi.mul_apply, Finset.sum_apply, Polynomial.coeff_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Nat.sub_add_cancel (Nat.sub_pos_of_lt (Finset.mem_range.mp hk))]
    rw [this]
    refine mul_mem (hr r hr0) (sum_mem fun k hk => sum_mem fun x _ => mul_mem ?_ ?_)
    · exact ih k (Finset.mem_range.mp hk) (by have := Finset.mem_range.mp hk; omega) x.1
    · exact h _ (by have := Finset.mem_range.mp hk; omega) x.2
  by_cases hj : j ≤ n
  · simpa [Nat.sub_sub_self hj] using key (n - j) (Nat.sub_le n j) i
  · have h0 : ∀ o, ((η o).polyFinsetCoeffDef (u o)).coeff j = 0 := fun o =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(η o).poly_eq_lem_191, hn o]; omega)
    simp only [h0, Polynomial.coeff_zero]
    exact S.zero_mem

end aux_sym_5167.aux_sym_3096
