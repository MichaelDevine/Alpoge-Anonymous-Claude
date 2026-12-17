import Proofs.NumberField.NumberFieldMatrixFinrank3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs5535
variable {A : AuxStruct6}

theorem log_le_lem_576 {s : A.AuxStruct4} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) (j : ℕ) (i : Fin (j + 1)) :
    aux_sym_2211 (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1) () i) ≤ j * Real.log Q := by
  have h_step_8187 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have aux_sym_7731 : house ((Q : A.AuxStruct4) : A.F) = Q := by
    rw [show ((Q : A.AuxStruct4) : A.F) = ((Q : ℤ) : A.F) by push_cast; rfl, house_intCast]
    simp
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have key : house ((aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1) () i : A.AuxStruct4) : A.F) ≤ (Q : ℝ) ^ j := by
    simp only [aux_sym_10033.aux_sym_8762, map_mul, map_pow]
    calc house ((s : A.F) ^ (i : ℕ) * ((Q : A.AuxStruct4) : A.F) ^ (j + 1 - 1 - i))
        ≤ house (s : A.F) ^ (i : ℕ) * house ((Q : A.AuxStruct4) : A.F) ^ (j + 1 - 1 - i) :=
          (house_mul_le _ _).trans (mul_le_mul (house_pow _ _).le (house_pow _ _).le
            (house_nonneg _) (pow_nonneg (house_nonneg _) _))
      _ ≤ (Q : ℝ) ^ (i : ℕ) * (Q : ℝ) ^ (j - i) := by
          rw [aux_sym_7731, show j + 1 - 1 - (i : ℕ) = j - i by omega]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (house_nonneg _) hs _) (by positivity)
      _ = (Q : ℝ) ^ j := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [aux_sym_2211, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ h_step_8187) key)

theorem aux_lem_13661 {ι κ μ : Type} [Fintype κ] (a : Matrix μ κ A.AuxStruct4) (b : Matrix κ ι A.AuxStruct4) :
    aux_sym_137 (a * b) = aux_sym_137 a * aux_sym_137 b :=
  Matrix.map_mul

theorem eq_of_matrix_lem_939 {ι κ : Type} (t : Matrix κ ι ℤ) : aux_sym_137 (aux_sym_9362 A.AuxStruct4 t) = aux_sym_9362 A.F t := by
  ext k i
  simp [aux_sym_9362, aux_sym_137]

theorem aux_lem_18182 (e : ℕ) : aux_sym_10033.aux_sym_8762 ((0 : A.AuxStruct4), (1 : A.AuxStruct4)) e = aux_sym_9362 A.AuxStruct4 (aux_sym_10033.aux_sym_8762 ((0 : ℤ), (1 : ℤ)) e) := by
  ext k i
  simp [aux_sym_10033.aux_sym_8762, aux_sym_9362]

theorem aux_le_lem_2191 (aux_sym_4717 : matrixDef_96) (h_step_43446 : AuxNs4581 A) {q : Nat.Primes} {n : A.X q}
    (h_step_20424 : A.B.aux_decl_355 q n) {s : A.AuxStruct4} {Q j : ℕ} (hc : IsCoprime s (Q : A.AuxStruct4)) (S : A.M.Sub (Fin (j + 1)))
    (hfin : A.B.matrixEnnrealNnrealDef_3 q (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1)) S ≠ ∞) :
    A.B.aux_sym_7820 q S n ≤ A.B.aux_sym_7820 q (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_137 (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1))) (⊥ : A.M.Sub Unit)) n +
      A.B.aux_sym_7820 q (S.map (aux_sym_137 (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1))) : A.M.Sub Unit) n +
      (A.B.matrixEnnrealNnrealDef_3 q (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1)) S).toReal := by
  obtain ⟨m, m', hm⟩ := aux_sym_4717 A.AuxStruct4 s Q hc
  obtain ⟨hinv, aux_sym_398, -⟩ := hm (j + 1)
  set e₀ : Matrix Unit (Fin (j + 1)) ℤ := aux_sym_10033.aux_sym_8762 ((0 : ℤ), (1 : ℤ)) (j + 1)
  set t := aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1)
  set S₁ : A.M.Sub (Fin (j + 1)) := S.map (aux_sym_137 (m (j + 1)))
  have ht' : t = aux_sym_9362 A.AuxStruct4 e₀ * m (j + 1) := by rw [aux_sym_398, aux_lem_18182]
  have h_step_16375 : aux_sym_137 t = aux_sym_9362 A.F e₀ * aux_sym_137 (m (j + 1)) := by rw [ht', aux_lem_13661, eq_of_matrix_lem_939]
  have himage : (S.map (aux_sym_137 t) : A.M.Sub Unit) = S₁.map (aux_sym_9362 A.F e₀) := by
    rw [h_step_16375, AuxStruct26.Sub.aux_eq_lem_195]
  have h_step_49839 : (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_137 t) (⊥ : A.M.Sub Unit)).map (aux_sym_137 (m (j + 1))) =
      S₁ ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F e₀) (⊥ : A.M.Sub Unit) := by
    rw [h_step_16375, ← AuxStruct26.Sub.aux_eq_lem_255, AuxStruct26.Sub.eq_of_matrix_lem_378]
  have hS := h_step_43446.1.fld_1968 q (m (j + 1)) (m' (j + 1)) S n hinv h_step_20424
  have hK := h_step_43446.1.fld_1968 q (m (j + 1)) (m' (j + 1)) (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_137 t) (⊥ : A.M.Sub Unit)) n
    hinv h_step_20424
  rw [h_step_49839] at hK
  rw [← hS, ← hK, himage]
  have hbot : A.B.aux_sym_2528 q (⊥ : A.M.Sub Unit) = ⊥ := by rw [A.B.fld_2772, (A.aux_sym_68 q).aux_eq_lem_7196]
  have h_step_30392 : A.B.aux_sym_2528 q (S₁ ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F e₀) (⊥ : A.M.Sub Unit)) =
      A.B.aux_sym_2528 q S₁ ⊓ AuxStruct26.Sub.aux_sym_254 e₀ ⊥ := by
    rw [A.B.aux_sym_4424, hbot]
  have hle : (A.B.aux_sym_2528 q S₁).map e₀ ≤ A.B.aux_sym_2528 q (S₁.map (aux_sym_9362 A.F e₀)) := by
    have h := A.B.matrix_fld_13 q (aux_sym_9362 A.AuxStruct4 e₀) S₁
    rwa [A.B.matrix_fld_17, eq_of_matrix_lem_939] at h
  have aux_sym_9255 : A.B.op q t (A.B.aux_sym_2528 q S) ≤ (A.B.aux_sym_2528 q S₁).map e₀ := by
    rw [ht', A.B.op_mul, A.B.matrix_fld_17]
    exact AuxStruct26.Sub.aux_lem_91 _ (A.B.matrix_fld_13 q _ S)
  have hrel : (A.aux_sym_68 q).T.rel (A.B.aux_sym_2528 q (S₁.map (aux_sym_9362 A.F e₀))) ((A.B.aux_sym_2528 q S₁).map e₀) ≤
      A.B.matrixEnnrealNnrealDef_3 q t S := by
    rw [AuxNs4244.matrixEnnrealNnrealDef_3, himage]
    exact AuxNs2399.aux_le_lem_9646 _ _ aux_sym_9255
  have h_step_7688 := aux_sym_223.le_of_matrix_lem_123 e₀ (A.B.fld_288 q S₁).1 (h_step_30392 ▸ (A.B.fld_288 q _).1)
    (A.B.fld_288 q (S₁.map (aux_sym_9362 A.F e₀))).1 hle (ne_top_of_le_ne_top hfin hrel) n.pt.2
  simp only [AuxNs4244.aux_sym_7820]
  rw [h_step_30392]
  linarith [ENNReal.toReal_mono hfin hrel]

end AuxNs5535

open AuxNs5535 in
theorem aux_lem_22435 : AuxNs5535 := by
  intro aux_sym_4717 A q n s Q j S 𝔓 h_step_43446 h_step_20424 hQ hc hs h_step_33896 hq t
  obtain ⟨aux_sym_8036, hvol⟩ := h_step_43446.2 t S (j * Real.log Q) (insert q 𝔓) h_step_33896
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg Q)) fun _ i => log_le_lem_576 hQ hs j i
  rw [Finset.sum_insert hq] at hvol
  have hb := aux_le_lem_2191 aux_sym_4717 h_step_43446 h_step_20424 hc S (aux_sym_8036 q)
  have hlg : aux_sym_3844.aux_sym_6360 (S.map (aux_sym_137 t) : A.M.Sub Unit) ≤ 1 := by
    have h := aux_sym_3844.aux_sym_4351.monotone (le_top : (S.map (aux_sym_137 t) : A.M.Sub Unit) ≤ ⊤)
    rwa [aux_sym_3844.aux_eq_lem_930, Fintype.card_unit, Nat.cast_one, one_mul, A.aux_sym_127] at h
  have h_step_19785 : 0 ≤ numberFieldFinrankLogDef_17 A.F := by unfold numberFieldFinrankLogDef_17; positivity
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hb hlq
  have h2 := mul_le_of_le_one_left h_step_19785 hlg
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  simp only [auxDef_9464, numberFieldFinrankLogDef_81]
  push_cast at hvol ⊢
  nlinarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
