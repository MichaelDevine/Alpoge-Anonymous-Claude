module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs2
public import Proofs.Galois.GaloisNumberFieldLogLe3

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3401
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs316

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_le_lem_9 : ∀ c : ℕ, ∃ c' : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c' →
    ∀ (m r : ℕ) (aux_sym_5829 : ℕ → (L ≃ₐ[ℚ] L)), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      ∃ G : AuxNs6046 (E.w.aux_decl_33 1) E.w.aux_sym_9065, (G.q₀ : ℕ) = E.P ∧ G.n = r ∧ G.N = 2 ∧
        (∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) ∧ G.M 0 = E.top ∧
        AlgHomLogCardStruct E.w G c (AuxStruct286.depth E.sc m) E.g E.p aux_sym_5829 ∧
        ∀ k < G.n, aux_sym_7570 E.w E.sc m (G.aux_sym_10933 k) ∧ aux_sym_7570 E.w E.sc m (G.M k) := by
  intro c
  refine ⟨c + 12, ?_⟩
  intro E h_step_1921 m r aux_sym_5829 hm1 h_step_38147 hmn hr1 h_step_25315
  obtain ⟨hcR, hZT, -⟩ := h_step_1921
  have h_step_46835 : 1 ≤ E.aux_sym_2847 := by omega
  have hcc : c ≤ E.aux_sym_2847 := by omega
  obtain ⟨aux_sym_5944, h_step_25930, h_step_8033, aux_sym_1538, h_step_29461, h_step_34428⟩ := GaloisNumberFieldNs100.aux_decl_217 E
  obtain ⟨h_step_33409, h_step_7320, h_step_344, h_step_13296⟩ := GaloisNumberFieldNs100.aux_le_lem_6652 E h_step_46835
  obtain ⟨h_step_40926, hY⟩ := GaloisNumberFieldNs100.aux_sym_3345 E h_step_46835
  obtain ⟨hN1, hN2⟩ := GaloisNumberFieldNs100.aux_decl_961 E h_step_46835 h_step_38147 h_step_25315
  have hT : E.Z ^ 12 ≤ E.sc.T := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hZT
  obtain ⟨h_step_3958, h_step_4407, hu⟩ := GaloisNumberFieldNs100.card_le_lem_76 E h_step_46835 hcc h_step_25315 hT
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have h_step_22978 : E.P ≠ 0 := (E.p.1.P).2.ne_zero
  have h_step_29841 : 4 * E.υ * r = 4 * (E.υ * r) := by ring
  rw [h_step_29841] at hN1
  have h_step_48422 : 2 * E.υ * r = 2 * (E.υ * r) := by ring
  have h_step_38853 : (⌈E.Z ^ 5⌉₊ : ℝ) < E.Z ^ 5 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h_step_50396 : E.Z ^ 5 + 1 ≤ E.Z ^ 5 * 3 / 2 := by
    have : (100 : ℝ) ≤ E.Z ^ 5 := le_trans aux_sym_5944 (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  have hB0 : NeZero (E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r)) := ⟨pow_ne_zero _ h_step_22978⟩
  have hR' : NeZero (E.P ^ ⌈E.Z ^ 2⌉₊) := ⟨pow_ne_zero _ h_step_22978⟩
  have h_step_6378 : ∀ k, NumberField.house ((((fun _ : ℕ => ((E.P : ℕ) : 𝓞 L)) k : 𝓞 L)) : L) ≤ (E.P : ℝ) := by
    intro k
    have : ((((E.P : ℕ) : 𝓞 L)) : L) = (((E.P : ℕ) : ℤ) : L) := by push_cast; rfl
    simp only [this, NumberField.house_intCast]
    simp
  have h_step_25347 : E.w.aux_sym_9065 ^ 4 * (E.P : ℝ) ≤ ((((E.p.1.P : ℕ)) ^ E.υ : ℕ) : ℝ) := by
    push_cast
    exact hu
  have h_step_20870 : E.w.aux_sym_9065 ^ 4 * (E.P : ℝ) * ((((E.p.1.P : ℕ)) ^ (2 * E.υ * r) * E.P ^ ⌈E.Z ^ 2⌉₊ : ℕ) : ℝ) ≤
      ((E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) : ℕ) : ℝ) := by
    push_cast
    calc E.w.aux_sym_9065 ^ 4 * (E.P : ℝ) * ((E.P : ℝ) ^ (2 * E.υ * r) * (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊)
        ≤ (E.P : ℝ) ^ E.υ * ((E.P : ℝ) ^ (2 * E.υ * r) * (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊) := by gcongr
      _ = (E.P : ℝ) ^ (E.υ + 2 * E.υ * r + ⌈E.Z ^ 2⌉₊) := by ring
      _ ≤ _ := pow_le_pow_right₀ hP1 (by rw [h_step_48422]; omega)
  have hdvd : (E.p.1.P : ℕ) ^ E.υ ∣ E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) :=
    pow_dvd_pow _ (by rw [h_step_48422]; omega)
  obtain ⟨G, hq, he, hn, hN, hB, hR, hπ, -, -⟩ := AuxNs6046.aux_lem_9289 (b := E.w.aux_decl_33 1) (c := E.w.aux_sym_9065)
    E.p.1.P E.υ r 2 (E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r)) (E.P ^ ⌈E.Z ^ 2⌉₊)
    (fun _ => ((E.P : ℕ) : 𝓞 L)) (E.P : ℝ) (E.w.fld_2853.of_galois_number_field_lem_11 1) h_step_33409 (by linarith) h_step_6378 h_step_25347 h_step_20870 hdvd
    (fun _ : aux_sym_1797 => ()) ⟨∅, fun _ _ _ => rfl⟩
  have h_step_446 : (AuxStruct286.depth E.sc m).n = m := by
    simp [AuxStruct286.depth, min_eq_left hmn, max_eq_right hm1]
  have hQ : (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ ≤ ((G.aux_sym_447 : ℕ) : ℝ) := by
    simp only [AuxNs6046.aux_sym_447, hq, he, hn, hR]
    push_cast
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hP1)
  have hadm : ∀ a ≤ 2 * (E.υ * r), aux_sym_7570 E.w E.sc m (E.P ^ a * E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r)) := by
    intro a ha
    refine ⟨?_, ?_⟩
    · push_cast
      calc E.sc.Y ^ m * E.sc.lo ≤ (E.P : ℝ) ^ ((E.υ + 1) * m) * (E.P : ℝ) ^ E.υ := by
            have h_step_31370 : E.sc.Y ^ m ≤ (E.P : ℝ) ^ ((E.υ + 1) * m) := by
              rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hY m
            exact mul_le_mul h_step_31370 h_step_344 (by linarith) (by positivity)
        _ = (E.P : ℝ) ^ ((E.υ + 1) * m + E.υ) := by ring
        _ ≤ (E.P : ℝ) ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) := pow_le_pow_right₀ hP1 (by rw [h_step_48422]; omega)
        _ ≤ (E.P : ℝ) ^ a * (E.P : ℝ) ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) :=
            le_mul_of_one_le_left (by positivity) (one_le_pow₀ hP1)
    · have h1 := GaloisNumberFieldNs100.log_card_le_lem_50 E (a := 1) (by norm_num) (by nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ E.Z) 3])
        (k := ⌈E.Z ^ 5⌉₊) (q := E.P ^ a * E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r)) (by linarith)
        (Nat.pos_of_ne_zero (by simp [h_step_22978])) (by
          push_cast
          rw [← pow_add]
          exact pow_le_pow_right₀ hP1 (by rw [h_step_48422] at *; omega))
      linarith
  refine ⟨G, by rw [hq], hn, hN, fun k => by rw [hπ, hq], ?_, ?_, ?_⟩
  · simp only [AuxNs6046.M, hq, he, hn, hB, Nat.sub_zero]
    show _ = E.P ^ ⌈E.Z ^ 5⌉₊
    rw [← pow_add]
    congr 1
    rw [h_step_48422]
    omega
  · refine
      { aux_sym_7415 := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs3444.aux_lem_8318 E.w (aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs3444.mono E.w hcc E.aux_sym_7415)
          rfl rfl rfl rfl rfl rfl
        fld_14 := hq.symm
        fld_2202 := ?_
        fld_2985 := ?_
        card_le := ?_
        fld_2973 := ?_
        fld_1346 := ?_
        aux_sym_1041 := ?_
        aux_sym_7128 := ?_
        size_le := ?_ }
    · intro k _
      rw [hπ]
      have hs : aux_sym_5829 (G.n - 1 - k) • ((E.P : ℕ) : 𝓞 L) = ((E.P : ℕ) : 𝓞 L) :=
        map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) (aux_sym_5829 (G.n - 1 - k))) E.P
      rw [hs, map_natCast]
      exact CharP.cast_eq_zero _ _
    · rw [hq]
      show (E.P : ℝ) ≤ E.sc.T
      have : E.Z ≤ E.Z ^ 12 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    · rw [hn]
      show ((r : ℝ) + 2) * (Fintype.card E.w.D : ℝ) ≤ E.sc.T
      have h_step_52626 : 2 ≤ E.Z ^ 3 := le_trans (by norm_num) (le_trans aux_sym_5944 (le_self_pow₀ (by linarith) (by norm_num)))
      have h1 : ((r : ℝ) + 2) * (Fintype.card E.w.D : ℝ) ≤ (2 * E.Z ^ 3) * E.Z := by
        gcongr
        linarith
      have h2 : (2 * E.Z ^ 3) * E.Z ≤ E.Z ^ 12 := by
        have h_step_21241 : 2 ≤ E.Z ^ 8 := le_trans (by norm_num) (le_trans aux_sym_5944 (le_self_pow₀ (by linarith) (by norm_num)))
        calc (2 * E.Z ^ 3) * E.Z ≤ E.Z ^ 8 * E.Z ^ 4 := by
              rw [show (2 * E.Z ^ 3) * E.Z = 2 * E.Z ^ 4 by ring]
              gcongr
          _ = E.Z ^ 12 := by ring
      linarith
    · simp only [AuxNs6046.u, hq, he]
      push_cast
      exact h_step_3958
    · simp only [AuxNs6046.u, hq, he, hn]
      push_cast
      exact h_step_4407
    · intro P' hP'
      rw [h_step_446, hn]
      exact GaloisNumberFieldNs100.card_le_lem_289 E h_step_46835 h_step_38147 h_step_25315 hQ (by positivity) (E.sc.aux_sym_7862 P' hP').2
    · rw [h_step_446]
      exact GaloisNumberFieldNs100.aux_le_lem_4381 E h_step_46835 hcc h_step_38147 h_step_25315 hQ
    · simp only [AuxNs6046.S, AuxNs6046.u, AuxNs6046.aux_sym_447, hq, he, hn, hB, hR]
      show ((r : ℝ) + 2) * (Fintype.card E.w.D : ℝ) * Real.log
        (((E.P ^ (2 * E.υ * r) * E.P ^ E.υ * E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) *
          (E.P ^ (2 * E.υ * r) * E.P ^ ⌈E.Z ^ 2⌉₊) : ℕ) : ℝ)) ≤ E.sc.T
      have hk : 2 * E.υ * r + E.υ + (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) + (2 * E.υ * r + ⌈E.Z ^ 2⌉₊) ≤
          2 * ⌈E.Z ^ 5⌉₊ := by rw [h_step_48422]; omega
      have h_step_20869 : ((2 * E.υ * r + E.υ + (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) + (2 * E.υ * r + ⌈E.Z ^ 2⌉₊) : ℕ) : ℝ) ≤
          3 * E.Z ^ 5 := by
        have : ((2 * E.υ * r + E.υ + (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) + (2 * E.υ * r + ⌈E.Z ^ 2⌉₊) : ℕ) : ℝ) ≤
            2 * (⌈E.Z ^ 5⌉₊ : ℝ) := by exact_mod_cast hk
        linarith
      have h1 := GaloisNumberFieldNs100.log_card_le_lem_50 E (a := (r : ℝ) + 2) (by positivity) (by linarith) h_step_20869
        (q := E.P ^ (2 * E.υ * r) * E.P ^ E.υ * E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) *
          (E.P ^ (2 * E.υ * r) * E.P ^ ⌈E.Z ^ 2⌉₊))
        (Nat.pos_of_ne_zero (by simp [h_step_22978])) (by push_cast; apply le_of_eq; ring)
      linarith
  · intro k hk
    rw [hn] at hk
    refine ⟨?_, ?_⟩
    · simp only [AuxNs6046.aux_sym_10933, hq, he, hn, hB]
      apply hadm
      have : 1 + 2 * (r - k - 1) ≤ 2 * r := by omega
      calc E.υ + 2 * E.υ * (r - k - 1) = E.υ * (1 + 2 * (r - k - 1)) := by ring
        _ ≤ E.υ * (2 * r) := Nat.mul_le_mul_left _ this
        _ = 2 * (E.υ * r) := by ring
    · simp only [AuxNs6046.M, hq, he, hn, hB]
      apply hadm
      calc 2 * E.υ * (r - k) ≤ 2 * E.υ * r := Nat.mul_le_mul_left _ (Nat.sub_le r k)
        _ = 2 * (E.υ * r) := by ring

end aux_sym_10207.AuxNs3401

end
