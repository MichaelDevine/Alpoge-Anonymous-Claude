import Proofs.NumberField.NumberFieldFinrankSubmodule2
import Proofs.NumberField.NumberFieldMatrixFinrankEq12
import Proofs.Matrix.MatrixSubmoduleFinset

open scoped Kronecker
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module Matrix AuxNs2956

namespace AuxNs5887

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))

theorem matrix_eq_lem_142 {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝓞 𝔽) :
    aux_sym_9362 K (aux_decl_46 ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) = (1 : Matrix ι ι K) ⊗ₖ matrixFinrankDef_2 ω c := by
  ext ⟨k, a⟩ ⟨i, j⟩
  by_cases h : k = i
  · subst h
    simp [aux_decl_46, aux_sym_9362, matrixFinrankDef_2, Matrix.one_apply]
  · simp [aux_decl_46, aux_sym_9362, matrixFinrankDef_2, Matrix.one_apply, h]

theorem eq_of_matrix_lem_38 {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) {ι κ : Type} [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : aux_decl_46 b (aux_sym_137 t) = aux_sym_9362 ℚ (aux_decl_46 ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [aux_decl_46, aux_sym_137, aux_sym_9362, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, hb]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, hb, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]

theorem sum_eq_of_ring_hom_lem_3 {K : Type} [Field K] (τ : 𝓞 𝔽 →+* K) (x : 𝓞 𝔽) :
    τ x = ∑ l, ((ω.repr x l : ℤ) : K) * τ (ω l) := by
  conv_lhs => rw [← ω.sum_repr x]
  simp [map_sum, zsmul_eq_mul]

theorem of_ring_hom_prime_lem_11 {K : Type} [Field K] (P : ℕ) [Fact P.Prime] [CharP K P] (τ : 𝓞 𝔽 →+* K) (f : ℕ)
    (c : 𝓞 𝔽) : matrixFinrankRingHomDef_2 P ω τ f * matrixFinrankDef_2 (K := K) ω c =
      diagonal (fun i : Fin f => τ c ^ P ^ (i : ℕ)) * matrixFinrankRingHomDef_2 P ω τ f := by
  refine Matrix.ext fun i j => ?_
  rw [diagonal_mul, Matrix.mul_apply]
  simp only [matrixFinrankRingHomDef_2, matrixFinrankDef_2, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← mul_pow, ← map_mul, sum_eq_of_ring_hom_lem_3 ω τ (c * ω j)]
  rw [← iterateFrobenius_def (R := K) (p := P), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RingHom.map_mul (iterateFrobenius K P i), map_intCast, iterateFrobenius_def, mul_comm]

end AuxNs5887

open AuxNs5887 in
theorem aux_lem_26049 : auxDef_6173 := by
  intro hprime aux_sym_9897 A 𝔽 _ _ ω E h_step_34589 π ι _ S
  classical
  obtain ⟨P, h_step_47148⟩ := π
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set τ : 𝓞 𝔽 →+* aux_sym_7243 P := Pair.aux_sym_81 ⟨P, h_step_47148⟩ with hτ
  have hP : ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2 := (hprime 𝔽 P).1 h_step_47148
  obtain ⟨f, aux_sym_706, hf⟩ := ring_hom_card_lt_lem (P : ℕ) τ
  obtain ⟨a, b, ha0, aux_sym_989, h_step_1968, hva, hvb, h_step_36208⟩ := finrank_ideal_ne_zero_of_card_lem (P : ℕ) τ hf hP
  obtain ⟨C, hC⟩ := matrix_finrank_eq_of_ideal_lem (P : ℕ) ω τ hf h_step_36208
  set V := matrixFinrankRingHomDef_2 (P : ℕ) ω τ f with hV
  set X := A.red P (E.st.e ι S) with hX
  have smul_le : ∀ c : 𝓞 𝔽, S.map (aux_sym_137 (c • (1 : Matrix ι ι (𝓞 𝔽)))) ≤ S := by
    intro c
    rintro _ ⟨x, hx, rfl⟩
    have e : aux_sym_137 (c • (1 : Matrix ι ι (𝓞 𝔽))) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [aux_sym_137, h]
    rw [e, aux_eq_lem_12521, aux_sym_324]
    exact Submodule.smul_mem _ _ hx
  have smul_eq : ∀ c : 𝓞 𝔽, c ≠ 0 → S.map (aux_sym_137 (c • (1 : Matrix ι ι (𝓞 𝔽)))) = S := by
    intro c hc
    refine le_antisymm (smul_le c) fun x hx => ?_
    have hc' : algebraMap (𝓞 𝔽) 𝔽 c ≠ 0 := by simpa using hc
    have e : aux_sym_137 (c • (1 : Matrix ι ι (𝓞 𝔽))) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [aux_sym_137, h]
    refine ⟨(algebraMap (𝓞 𝔽) 𝔽 c)⁻¹ • x, Submodule.smul_mem _ _ hx, ?_⟩
    rw [e, aux_eq_lem_12521, aux_sym_324, smul_smul, mul_inv_cancel₀ hc', one_smul]
  have aux_sym_2628 : ∀ c : 𝓞 𝔽, A.red P ((E.st.e ι S).map (aux_sym_9362 ℚ (aux_decl_46 ω (c • (1 : Matrix ι ι (𝓞 𝔽)))))) =
      A.red P (E.st.e ι (S.map (aux_sym_137 (c • (1 : Matrix ι ι (𝓞 𝔽)))))) := by
    intro c
    rw [E.st.map, eq_of_matrix_lem_38 ω E.b_eq]
  have hstab : ∀ c, AuxNs99 X (matrixFinrankDef_2 ω c) := by
    intro c
    rw [AuxNs99, ← matrix_eq_lem_142]
    refine (A.aux_sym_8319 P _ _).1.trans ?_
    rw [aux_sym_2628]
    exact (A.red P).monotone (OrderHomClass.mono (E.st.e ι) (smul_le c))
  have h_step_32430 : ∀ c : 𝓞 𝔽, c ≠ 0 → aux_sym_3844.aux_sym_6360 X - aux_sym_3844.aux_sym_6360 (X.map ((1 : Matrix ι ι (aux_sym_7243 P)) ⊗ₖ matrixFinrankDef_2 ω c)) ≤
      (padicValInt P (Algebra.norm ℤ c) : ℝ) * aux_sym_3844.aux_sym_6360 S := by
    intro c hc
    have h2 := (A.aux_sym_8319 P (aux_decl_46 ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S)).2
    rw [aux_sym_2628, smul_eq c hc, matrix_eq_lem_142] at h2
    have hidx := aux_sym_9897 A 𝔽 ω E P ι S c trivial hc
    have h3 : (A.res P).M.rel X (X.map ((1 : Matrix ι ι (aux_sym_7243 P)) ⊗ₖ matrixFinrankDef_2 ω c)) ≤
        ENNReal.ofReal ((padicValInt P (Algebra.norm ℤ c) : ℝ) * aux_sym_3844.aux_sym_6360 S) := h2.trans hidx.le
    have hsplit := (A.res P).M.rel_add (A := X) (B := X.map ((1 : Matrix ι ι (aux_sym_7243 P)) ⊗ₖ matrixFinrankDef_2 ω c))
      (C := ⊥) bot_le (hstab c)
    have hlg : aux_sym_3844.aux_sym_6360 X = ((A.res P).M.rel X (X.map ((1 : Matrix ι ι (aux_sym_7243 P)) ⊗ₖ matrixFinrankDef_2 ω c))).toReal +
        aux_sym_3844.aux_sym_6360 (X.map ((1 : Matrix ι ι (aux_sym_7243 P)) ⊗ₖ matrixFinrankDef_2 ω c)) := by
      rw [aux_sym_3844.aux_sym_6360, hsplit, ENNReal.toReal_add (aux_sym_3844.aux_ne_lem_71 _ _) (aux_sym_3844.aux_ne_lem_71 _ _)]
      rfl
    have hnn : 0 ≤ (padicValInt P (Algebra.norm ℤ c) : ℝ) * aux_sym_3844.aux_sym_6360 S :=
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    linarith [ENNReal.toReal_le_of_le_ofReal hnn h3]
  have h_step_28955 : aux_sym_3844.aux_sym_6360 X = (finrank ℚ 𝔽 : ℝ) * aux_sym_3844.aux_sym_6360 S := by
    rw [hX, A.aux_sym_9838, E.st.aux_sym_6360, Fintype.card_fin]
  have h_step_37247 : 0 ≤ aux_sym_3844.aux_sym_6360 S := ENNReal.toReal_nonneg
  have aux_sym_10077 : ∀ i : ℕ, aux_sym_3844.aux_sym_6360 (X.map (matrixDef_116 ι (fun j => τ (ω j) ^ (P : ℕ) ^ i))) =
      aux_sym_3844.aux_sym_6360 (X.map (matrixDef_132 ω ⟨P, h_step_47148⟩ ι)) := by
    intro i
    induction i with
    | zero =>
      congr 2
      ext k p
      simp [matrixDef_116, matrixDef_132, hτ]
    | succ i ih =>
      rw [← ih, ← h_step_34589 P (matrixDef_116 ι (fun j => τ (ω j) ^ (P : ℕ) ^ i)) (E.st.e ι S)]
      congr 2
      ext k p
      simp only [matrixDef_116, Matrix.of_apply, Matrix.map_apply]
      split_ifs <;> simp [pow_succ, pow_mul, (Fact.out : (P : ℕ).Prime).ne_zero]
  set L := aux_sym_3844.aux_sym_6360 (X.map (matrixDef_132 ω ⟨P, h_step_47148⟩ ι)) with hL
  let c : Fin f → Fin f → 𝓞 𝔽 := fun i j =>
    if h : i ≠ j then Classical.choose (ne_of_ring_hom_card_lem (P : ℕ) τ hf i.2 j.2 (Fin.val_ne_of_ne h)) else 0
  have hc : ∀ i j, i ≠ j → τ (c i j) ^ (P : ℕ) ^ (i : ℕ) ≠ τ (c i j) ^ (P : ℕ) ^ (j : ℕ) := by
    intro i j h
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (ne_of_ring_hom_card_lem (P : ℕ) τ hf i.2 j.2 (Fin.val_ne_of_ne h))
  have hsum := matrix_sum_eq_lem_8 (matrixFinrankDef_2 (K := aux_sym_7243 P) ω) V (fun i r => τ r ^ (P : ℕ) ^ (i : ℕ)) c X hstab
    (of_ring_hom_prime_lem_11 ω (P : ℕ) τ f) hc
  have hrows : ∀ i : Fin f, aux_sym_3844.aux_sym_6360 (X.map (matrixDef_116 ι (V i))) = L := fun i => aux_sym_10077 i
  rw [Finset.sum_congr rfl fun i _ => hrows i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have aux_sym_9141 : V * matrixFinrankDef_2 (K := aux_sym_7243 P) ω a = 0 := by
    rw [hV, of_ring_hom_prime_lem_11, h_step_1968]
    refine Matrix.ext fun i j => ?_
    simp [zero_pow (pow_ne_zero _ (Fact.out : (P : ℕ).Prime).ne_zero)]
  have aux_sym_10764 := matrix_le_lem_30 V X aux_sym_9141 (hstab a)
  have hca := h_step_32430 a ha0
  have aux_sym_8976 := matrix_le_lem_9 X C V hC
  have hcb := h_step_32430 b aux_sym_989
  have h_step_30672 : (padicValInt P (Algebra.norm ℤ a) : ℝ) ≤ f := by exact_mod_cast hva
  have h_step_36569 : (padicValInt P (Algebra.norm ℤ b) : ℝ) + f ≤ finrank ℚ 𝔽 := by exact_mod_cast hvb
  have hf' : (0 : ℝ) < f := by exact_mod_cast aux_sym_706
  show aux_sym_3844.aux_sym_6360 (X.map (matrixDef_132 ω ⟨P, h_step_47148⟩ ι)) = aux_sym_3844.aux_sym_6360 S
  rw [← hL]
  have h1 : (f : ℝ) * L ≤ f * aux_sym_3844.aux_sym_6360 S := by nlinarith
  have h2 : (f : ℝ) * aux_sym_3844.aux_sym_6360 S ≤ f * L := by nlinarith
  exact le_antisymm (le_of_mul_le_mul_left h1 hf') (le_of_mul_le_mul_left h2 hf')

end aux_sym_5167.aux_sym_10058
