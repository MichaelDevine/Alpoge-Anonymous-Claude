import Proofs.NumberField.NumberFieldMatrixFinrank20

open scoped BigOperators ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

namespace AuxNs3692
variable {A : aux_sym_279} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : AuxNs3692 A.toAuxStruct53 𝔽 ω) (ℓ : Nat.Primes) {T' : aux_sym_223}
  (h : AuxNs1018 (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽)))

private theorem matrix_eq_lem_16 (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (E.st.e Unit S).map (aux_sym_9362 ℚ (aux_decl_46 ω (Matrix.of fun _ _ : Unit => c))) = E.st.e Unit S := by
  have hc' : (algebraMap (𝓞 𝔽) 𝔽 c) ≠ 0 := by simpa using hc
  have ht : aux_sym_137 (Matrix.of fun _ _ : Unit => c) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix Unit Unit 𝔽) := by
    ext i j
    simp [aux_sym_137]
  rw [← eq_of_matrix_lem_38 E.b_eq, ← E.st.map, ht, matrix_eq_lem_203 hc']

private theorem matrix_le_lem_38 (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (A.aux_sym_2528 ℓ (E.st.e Unit S)).map (aux_decl_46 ω (Matrix.of fun _ _ : Unit => c)) ≤ A.aux_sym_2528 ℓ (E.st.e Unit S) := by
  have key := A.aux_sym_6195 ℓ (aux_decl_46 ω (Matrix.of fun _ _ : Unit => c)) (E.st.e Unit S)
  rwa [matrix_eq_lem_16 E c hc S] at key

private theorem matrix_finrank_lem (a : 𝓞 𝔽) (ha : a ≠ 0) (S : E.B.M.Sub Unit) :
    A.aux_sym_2528 ℓ (E.st.e Unit S) ⊓ ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map (aux_decl_46 ω (Matrix.of fun _ _ : Unit => a)) =
      (A.aux_sym_2528 ℓ (E.st.e Unit S)).map (aux_decl_46 ω (Matrix.of fun _ _ : Unit => a)) := by
  classical
  set T := (A.pl ℓ).T
  set aux_sym_5898 := A.aux_sym_2528 ℓ (E.st.e Unit S)
  set O := T.o.pow (Unit × Fin (finrank ℚ 𝔽))
  set R := aux_decl_46 ω (Matrix.of fun _ _ : Unit => a)
  have hpure := (A.fld_288 ℓ (E.st.e Unit S)).1
  have hC : aux_sym_5898 ∈ T.C _ := hpure.1
  have h_step_39400 : O ∈ T.C _ := aux_sym_223.aux_mem_lem_2553
  refine le_antisymm ?_ (le_inf (matrix_le_lem_38 E ℓ a ha S) (AuxStruct26.Sub.aux_lem_91 _ hpure.2.1))
  set Y := aux_sym_5898 ⊓ O.map R
  have hY : Y ∈ T.C _ := (T.C _).inf_mem hC (T.matrix_fld_28 R O h_step_39400)
  set Z := O ⊓ Y.aux_sym_254 R
  have aux_sym_5944 : Z ∈ T.C _ := T.aux_sym_1331 R O h_step_39400 Y hY
  have h_step_4428 : Z.map R = Y := by
    rw [AuxStruct26.Sub.eq_of_matrix_lem_378]
    exact inf_eq_right.2 inf_le_right
  obtain ⟨a', ha'⟩ : a ∣ (((Algebra.norm ℤ a).natAbs : ℕ) : 𝓞 𝔽) := by
    have key := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton] at key
    exact Ideal.mem_span_singleton.1 key
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ)
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [q] using hN
  have h_step_51665 : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero, Nat.cast_eq_zero, Int.natAbs_eq_zero] at ha'
    exact hN ha'
  set R' := aux_decl_46 ω (Matrix.of fun _ _ : Unit => a')
  have h_step_10213 : R' * R = q • (1 : Matrix (Unit × Fin (finrank ℚ 𝔽)) (Unit × Fin (finrank ℚ 𝔽)) ℤ) := by
    have e1 : (Matrix.of fun _ _ : Unit => a') * (Matrix.of fun _ _ : Unit => a) =
        aux_sym_9362 (𝓞 𝔽) (q • (1 : Matrix Unit Unit ℤ)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, aux_sym_9362,
        Matrix.map_apply, Matrix.smul_apply, Subsingleton.elim i j, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [mul_comm, ← ha']
      exact (Int.cast_natCast _).symm
    show aux_decl_46 ω _ * aux_decl_46 ω _ = _
    rw [← eq_of_matrix_lem_824, e1, eq_of_matrix_lem_702, matrix_lem_101]
    exact Matrix.ext fun i j => by simp only [aux_sym_9362, Matrix.map_apply, Int.cast_id]
  have h1 : Z.map (q • 1) = T.aux_sym_9569 (padicValInt ℓ q) Z := A.aux_lem_13515 ℓ Z aux_sym_5944 q hq
  have h2 : aux_sym_5898 ⊓ O.map (q • 1) = T.aux_sym_9569 (padicValInt ℓ q) aux_sym_5898 := by
    rw [A.aux_lem_13515 ℓ O h_step_39400 q hq]
    exact hpure.2.2 _ (Nat.cast_nonneg _)
  have h3 : Z.map (q • 1) ≤ aux_sym_5898 ⊓ O.map (q • 1) := by
    rw [← h_step_10213, ← AuxStruct26.Sub.aux_eq_lem_195, ← AuxStruct26.Sub.aux_eq_lem_195, h_step_4428]
    exact le_inf ((AuxStruct26.Sub.aux_lem_91 _ inf_le_left).trans (matrix_le_lem_38 E ℓ a' h_step_51665 S))
      (AuxStruct26.Sub.aux_lem_91 _ inf_le_right)
  rw [h1, h2] at h3
  rw [← h_step_4428]
  exact AuxStruct26.Sub.aux_lem_91 _ ((aux_sym_223.aux_sym_4375 _ aux_sym_5944 hC).1 h3)

theorem matrix_finrank_lem_2 (hs : E.matrixNormEnnrealDef fun _ _ _ => True) (a : 𝓞 𝔽) (S : E.B.M.Sub Unit) (ha : a ≠ 0) :
    T'.rel (E.auxDef_5041 ℓ h Unit S) (h.matrixDef_42 ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * aux_sym_3844.aux_sym_6360 S) := by
  classical
  have hidx := hs ℓ Unit S a trivial ha
  have e1 : (a • (1 : Matrix Unit Unit (𝓞 𝔽))) = Matrix.of fun _ _ => a := by
    ext i j
    simp
  rw [e1] at hidx
  simp only [aux_sym_279.matrixEnnrealNnrealDef_2] at hidx
  rw [matrix_eq_lem_16 E a ha S] at hidx
  have hrel := h.rel (E.auxDef_5041 ℓ h Unit S) (h.matrixDef_42 ω (Matrix.of fun _ _ : Unit => a) T'.o)
  have aux_sym_9255 : h.e Unit (h.matrixDef_42 ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map (aux_decl_46 ω (Matrix.of fun _ _ : Unit => a)) := by
    rw [AuxNs1018.matrixDef_42, OrderIso.apply_symm_apply, h.aux_eq_lem_11988]
  rw [E.aux_eq_lem_7506, aux_sym_9255, ← (A.pl ℓ).T.fld_2898,
    matrix_finrank_lem E ℓ a ha S, hidx, Fintype.card_fin] at hrel
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  rw [show (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / finrank ℚ 𝔽 * aux_sym_3844.aux_sym_6360 S =
      padicValInt ℓ (Algebra.norm ℤ a) * aux_sym_3844.aux_sym_6360 S / finrank ℚ 𝔽 by ring, ENNReal.ofReal_div_of_pos hd,
    ENNReal.ofReal_natCast, ENNReal.eq_div_iff (by exact_mod_cast hd.ne') (ENNReal.natCast_ne_top _)]
  exact hrel

end AuxNs3692
end aux_sym_5167.aux_sym_10058
