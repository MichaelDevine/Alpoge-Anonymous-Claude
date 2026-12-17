import Proofs.NumberField.NumberFieldMatrixRingHom4
import Proofs.Measure.MeasureFilterEnnrealNonempty12

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

variable {A : aux_sym_279} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : AuxNs3692 A.toAuxStruct53 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

theorem aux_eq_lem_15462 {a : 𝓞 𝔽} (ha : a ≠ 0) : aux_sym_279.aux_sym_4418 (matrixDef_164 ω ι a) (E.st.e ι S) = E.st.e ι S := by
  have ha' : (a : 𝔽) ≠ 0 := by exact_mod_cast ha
  rw [aux_sym_279.aux_sym_4418, matrix_eq_lem_114 ω E.b E.b_eq (ι := ι), ← E.st.map, AuxStruct26.Sub.eq_of_matrix_lem_555 (IsUnit.mk0 _ ha'),
    AuxStruct26.Sub.aux_lem_78]

private theorem finrank_eq_lem_35 {a : 𝓞 𝔽} (ha : a ≠ 0) :
    AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ (matrixDef_164 ω ι a)) (⊥ : A.M.Sub (ι × Fin (finrank ℚ 𝔽))) = ⊥ := by
  obtain ⟨b, hb⟩ : a ∣ ((Algebra.norm ℤ a : ℤ) : 𝓞 𝔽) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 𝔽) a
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hN : ((Algebra.norm ℤ a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.2 ha
  have hinv : aux_sym_9362 ℚ (matrixDef_164 ω ι b) * aux_sym_9362 ℚ (matrixDef_164 ω ι a) =
      ((Algebra.norm ℤ a : ℤ) : ℚ) • (1 : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℚ) := by
    have hm : aux_sym_9362 ℚ (matrixDef_164 ω ι b * matrixDef_164 ω ι a) =
        aux_sym_9362 ℚ (matrixDef_164 ω ι b) * aux_sym_9362 ℚ (matrixDef_164 ω ι a) := Matrix.map_mul (f := Int.castRingHom ℚ)
    rw [← hm, ← aux_lem_19799, mul_comm, ← hb, matrix_lem_37]
    ext i j
    simp only [aux_sym_9362, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  refine le_bot_iff.1 ?_
  calc AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ (matrixDef_164 ω ι a)) (⊥ : A.M.Sub (ι × Fin (finrank ℚ 𝔽)))
      ≤ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ (matrixDef_164 ω ι a)) (AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ (matrixDef_164 ω ι b)) ⊥) :=
        AuxStruct26.Sub.aux_lem_427 _ bot_le
    _ = ⊥ := by
        rw [AuxStruct26.Sub.aux_eq_lem_255, hinv, AuxStruct26.Sub.eq_of_matrix_lem_911 (IsUnit.mk0 _ hN), AuxStruct26.Sub.aux_lem_27450]

theorem aux_lem_2499 (ℓ : Nat.Primes) {a b : 𝓞 𝔽} (ha : a ≠ 0) (hb : b ≠ 0) :
    A.matrixEnnrealNnrealDef_2 ℓ (matrixDef_164 ω ι (a * b)) (E.st.e ι S) =
      A.matrixEnnrealNnrealDef_2 ℓ (matrixDef_164 ω ι a) (E.st.e ι S) + A.matrixEnnrealNnrealDef_2 ℓ (matrixDef_164 ω ι b) (E.st.e ι S) := by
  have h := aux_sym_279.of_matrix_lem_37 ℓ (matrixDef_164 ω ι a) (matrixDef_164 ω ι b) (E.st.e ι S)
  rw [aux_eq_lem_15462 E S hb, aux_sym_279.aux_decl_255, finrank_eq_lem_35 ha, inf_bot_eq, aux_sym_279.aux_eq_lem_7196,
    (A.pl ℓ).T.aux_sym_7315 bot_le, add_zero, ← aux_lem_19799] at h
  exact h

theorem finrank_ennreal_lem_2 (ℓ : Nat.Primes) {q : ℤ} (hq : q ≠ 0) :
    A.matrixEnnrealNnrealDef_2 ℓ (matrixDef_164 ω ι (q : 𝓞 𝔽)) (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ q * (finrank ℚ 𝔽 * aux_sym_3844.aux_sym_6360 S)) := by
  have h1 : aux_sym_9362 ℚ (1 : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ) = 1 := by
    ext i j
    simp [aux_sym_9362, Matrix.one_apply]
  rw [matrix_lem_37, aux_sym_279.ennreal_eq_of_matrix_lem ℓ hq, aux_sym_279.eq_zero_of_matrix_lem_19 ℓ (Matrix.one_mul 1), zero_add, aux_sym_279.aux_sym_4418, h1,
    AuxStruct26.Sub.aux_lem_78, E.st.aux_sym_6360, Fintype.card_fin]

theorem aux_ne_lem_130 (hS : A.AuxNs457 (E.st.e ι S)) (ℓ : Nat.Primes) (a : 𝓞 𝔽) :
    A.matrixEnnrealNnrealDef_2 ℓ (matrixDef_164 ω ι a) (E.st.e ι S) ≠ ⊤ := by
  obtain ⟨d⟩ := aux_nonempty_lem_42 A
  exact aux_sym_279.aux_ne_lem_227 ℓ (d.summable _ _ hS)

theorem finrank_eq_lem_42 (char : numberFieldDef_226) (hS : A.AuxNs457 (E.st.e ι S)) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    A.aux_sym_358 (matrixDef_164 ω ι a) (E.st.e ι S) = finrank ℚ 𝔽 * aux_sym_3844.aux_sym_6360 S * aux_sym_4393 a := by
  obtain ⟨d⟩ := aux_nonempty_lem_42 A
  have hlg : aux_sym_3844.aux_sym_6360 (E.st.e ι S) = finrank ℚ 𝔽 * aux_sym_3844.aux_sym_6360 S := by rw [E.st.aux_sym_6360, Fintype.card_fin]
  obtain ⟨C₁, hC₁⟩ := log_ne_zero_lem_2 ω (ι := ι)
  set κ := ι × Fin (finrank ℚ 𝔽)
  set C : ℝ := aux_sym_3844.aux_sym_6360 (E.st.e ι S) * C₁ + Fintype.card κ * Real.log (1 + Fintype.card κ)
  rw [← hlg]
  refine char 𝔽 (fun x => A.aux_sym_358 (matrixDef_164 ω ι x) (E.st.e ι S)) (aux_sym_3844.aux_sym_6360 (E.st.e ι S)) C (aux_sym_3844.aux_le_lem_9167 _) ?_ ?_ ?_ a ha
  · intro x y hx hy
    simp only [aux_sym_279.aux_sym_358]
    rw [← (aux_sym_279.log_of_matrix_lem (d.summable _ _ hS)).tsum_add (aux_sym_279.log_of_matrix_lem (d.summable _ _ hS))]
    refine tsum_congr fun p => ?_
    rw [aux_sym_279.eq_of_matrix_lem_838, aux_sym_279.eq_of_matrix_lem_838, aux_sym_279.eq_of_matrix_lem_838, aux_lem_2499 E S p hx hy,
      ENNReal.toReal_add (aux_ne_lem_130 E S hS p x) (aux_ne_lem_130 E S hS p y), mul_add]
  · intro x hx
    refine ⟨tsum_nonneg fun p => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg, ?_⟩
    have h_step_5657 := d.aux_sym_4418 (matrixDef_164 ω ι x) (E.st.e ι S) hS (matrix_injective_lem_16 ω hx)
    rw [aux_eq_lem_15462 E S hx] at h_step_5657
    have h1 := hC₁ x hx
    have h2 := card_le_of_matrix_lem_2 (matrixDef_164 ω ι x)
    have h3 : aux_sym_3844.aux_sym_6360 (E.st.e ι S) * Real.log (aux_sym_109 (matrixDef_164 ω ι x)) ≤ aux_sym_3844.aux_sym_6360 (E.st.e ι S) * (aux_sym_2211 x + C₁) :=
      mul_le_mul_of_nonneg_left h1 (aux_sym_3844.aux_le_lem_9167 _)
    simp only [C]
    nlinarith
  · intro q hq
    have h1 : aux_sym_9362 ℚ (1 : Matrix κ κ ℤ) = 1 := by
      ext i j
      simp [aux_sym_9362, Matrix.one_apply]
    have h0 : A.auxDef_10820 (1 : Matrix κ κ ℤ) (E.st.e ι S) = 0 := by
      simp [aux_sym_279.auxDef_10820, aux_sym_279.eq_zero_of_matrix_lem_19 _ (Matrix.one_mul (1 : Matrix κ κ ℤ))]
    have aux_sym_1386 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
    show A.aux_sym_358 (matrixDef_164 ω ι (q : 𝓞 𝔽)) (E.st.e ι S) = _
    rw [aux_sym_279.aux_eq_lem_10292 (d.summable _ _ hS), matrix_lem_37, aux_sym_279.log_ennreal_eq_of_matrix_lem_2 hq, h0, zero_add, aux_sym_279.aux_sym_4418, h1,
      AuxStruct26.Sub.aux_lem_78, ENNReal.toReal_ofReal (mul_nonneg (aux_sym_3844.aux_le_lem_9167 _) (Real.log_nonneg aux_sym_1386)), aux_sym_17,
      max_eq_right aux_sym_1386]

end aux_sym_5167.aux_sym_10058
