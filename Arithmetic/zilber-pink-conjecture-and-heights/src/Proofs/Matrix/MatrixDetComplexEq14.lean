import Proofs.Matrix.MatrixDetComplexEq34

namespace AuxNs4304

open AuxNs2092.K Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)} {a a' : V (Fin g)}
  {χ : aux_sym_6119 (Fin g) 2 → aux_sym_6119 (Fin g) M} {γ : AuxNs4456 (Fin g)}

private theorem card_eq_lem_47 (g M : ℕ) : Fintype.card (aux_sym_6119 (Fin g) M) = M ^ (2 * g) := by
  simp [two_mul, pow_add]

theorem card_eq_lem_72 (g : ℕ) : Fintype.card (aux_sym_6119 (Fin g) 2) = 4 ^ g := by
  rw [card_eq_lem_47, pow_mul]; norm_num

theorem aux_lem_13716 (hM : M ≠ 0) (hN : N ∣ M) (b : aux_sym_6119 (Fin g) N) : AuxNs56 M (aux_sym_283 b) 0 := by
  simpa using (aux_lem_21876 0 b).aux_sym_339 hM hN

theorem eq_of_complex_option_lem_7 {ρ ρ' : V (Fin g) → Option (Fin g) → ℂ} (h : ∀ b : aux_sym_6119 (Fin g) M, ρ (aux_sym_283 b) = ρ' (aux_sym_283 b))
    (h' : ∀ b : aux_sym_6119 (Fin g) N, ρ (a + aux_sym_283 b) = ρ' (a + aux_sym_283 b)) : aux_sym_104 N M a χ ρ = aux_sym_104 N M a χ ρ' := by
  funext i
  rcases i with b | b | ⟨I, b⟩ <;> simp only [aux_sym_104, h, h']

theorem AuxNs4456.aux_sym_9908.complex_ne_zero_lem_18 (hP : matrixComplexDef_175) (h_step_54887 : aux_sym_4990 Ω) (h_step_27742 : aux_sym_4990 Ω') (h : γ.aux_sym_9908 Ω Ω') :
    ∃ c : ℂ, c ≠ 0 ∧ aux_sym_104 N M a χ (aux_sym_3864 Ω) = c • aux_sym_104 N M a χ (γ.auxDef_10582 Ω') := by
  obtain ⟨c, hc, hT, hW⟩ := h
  have h₀ (a : V (Fin g)) : aux_sym_3864 Ω a none = c * γ.auxDef_10582 Ω' a none := by
    rw [(hP g Ω h_step_54887 a).1, hT, AuxNs4456.auxDef_10582, (hP g Ω' h_step_27742 _).1, mul_assoc]
  refine ⟨c ^ auxDef_8194 g, pow_ne_zero _ hc, funext fun i => ?_⟩
  rcases i with b | b | ⟨I, b⟩
  · simp only [aux_sym_104, h₀, Pi.smul_apply, smul_eq_mul, mul_pow]
  · simp only [aux_sym_104, h₀, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, card_eq_lem_72, auxDef_8194, aux_sym_2368]
    ring
  · have h₁ : (of fun i j => ex (sym (aux_sym_283 (I i)) a) * γ.auxDef_10582 Ω' (a + aux_sym_283 (I i)) j).det =
        (∏ i, ex (sym (aux_sym_283 (I i)) a)) * ((∏ i, γ.phase (a + aux_sym_283 (I i))) *
          aux_decl_280 Ω' fun i => γ.map (a + aux_sym_283 (I i))) := by
      rw [← mul_assoc, ← Finset.prod_mul_distrib, ← det_prod_eq_of_matrix_lem_5]
      simp only [AuxNs4456.auxDef_10582, mul_assoc]
    have h₂ := congrArg (· ^ 4 ^ g) (hW fun i => a + aux_sym_283 (I i))
    simp only [← pow_mul, Fintype.card_fin] at h₂
    simp only [aux_sym_104, Pi.smul_apply, smul_eq_mul]
    rw [h₁, det_prod_eq_of_matrix_lem_5 Ω (fun i => ex (sym (aux_sym_283 (I i)) a)) fun i => a + aux_sym_283 (I i), h₀, auxDef_8194, aux_sym_2368]
    simp only [mul_pow, h₂]
    ring

theorem AuxNs4456.aux_eq_lem_1766 (hP : matrixComplexDef_175) (γ : AuxNs4456 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) (ha : AuxNs56 M a 0) :
    ∃ (b : aux_sym_6119 (Fin g) M) (η : ℂ), η ^ (4 * M) = 1 ∧ ∀ Ω, aux_sym_4990 Ω → ∀ j, γ.auxDef_10582 Ω a j = η * aux_sym_3864 Ω (aux_sym_283 b) j := by
  obtain ⟨l, rfl⟩ := aux_iff_lem_286.1 ha
  obtain ⟨b, hb⟩ := (((γ.fld_2461 _ _ _).2 ha).trans (γ.map_zero.aux_sym_339 hM h₂.two_dvd)).aux_lem_27891 hM
  rw [zero_add] at hb
  obtain ⟨η, -, hη, h⟩ := hb.complex_norm_eq_lem_9 hP
  refine ⟨b, γ.phase (aux_decl_185 M l) * η, ?_, fun Ω h_step_54887 j => by rw [AuxNs4456.auxDef_10582, h Ω h_step_54887, mul_assoc]⟩
  rw [mul_pow, γ.aux_sym_757 M l h₂, one_mul, show 4 * M = 2 * M * 2 by ring, pow_mul,
    hη M (aux_lem_13716 hM dvd_rfl b), one_pow]

theorem aux_lem_1074 (hP : matrixComplexDef_175) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M) (ha : AuxNs56 M a 0)
    (χ : aux_sym_6119 (Fin g) 2 → aux_sym_6119 (Fin g) M) : ∃ (S : Type) (_ : Fintype S) (δ : S → AuxNs4456 (Fin g)),
      Fintype.card S ≤ aux_decl_630 g M ∧ (∀ s, (δ s).AuxNs90) ∧ ∀ γ : AuxNs4456 (Fin g), γ.AuxNs90 → ∃ s, ∀ Ω, aux_sym_4990 Ω →
        aux_sym_104 N M a χ (γ.auxDef_10582 Ω) = aux_sym_104 N M a χ ((δ s).auxDef_10582 Ω) := by
  classical
  have h₄ : 4 * M ≠ 0 := by omega
  have : NeZero (4 * M) := ⟨h₄⟩
  have hζ := Complex.isPrimitiveRoot_exp _ h₄
  set ζ := Complex.exp (2 * Real.pi * Complex.I / ((4 * M : ℕ) : ℂ))
  let p : aux_sym_6119 (Fin g) M ⊕ aux_sym_6119 (Fin g) N → V (Fin g) := Sum.elim aux_sym_283 fun b => a + aux_sym_283 b
  have hp : ∀ x, AuxNs56 M (p x) 0 := by
    rintro (b | b)
    · exact aux_lem_13716 hM dvd_rfl b
    · exact ((aux_lem_21876 a b).aux_sym_339 hM hN).trans ha
  let h_step_36344 (γ : AuxNs4456 (Fin g)) (κ : aux_sym_6119 (Fin g) M ⊕ aux_sym_6119 (Fin g) N → aux_sym_6119 (Fin g) M × Fin (4 * M)) : Prop :=
    ∀ x Ω, aux_sym_4990 Ω → ∀ j, γ.auxDef_10582 Ω (p x) j = ζ ^ ((κ x).2 : ℕ) * aux_sym_3864 Ω (aux_sym_283 (κ x).1) j
  have hc (γ : AuxNs4456 (Fin g)) : ∃ κ, h_step_36344 γ κ := by
    choose b η hη h using fun x => γ.aux_eq_lem_1766 hP hM h₂ (hp x)
    choose k hk hk' using fun x => hζ.eq_pow_of_pow_eq_one (hη x)
    exact ⟨fun x => (b x, ⟨k x, hk x⟩), fun x Ω h_step_54887 j => by rw [h x Ω h_step_54887, ← hk' x]⟩
  refine ⟨{κ // ∃ γ : AuxNs4456 (Fin g), γ.AuxNs90 ∧ h_step_36344 γ κ}, inferInstance, fun s => s.2.choose, ?_,
    fun s => s.2.choose_spec.1, fun γ hγ => ?_⟩
  · refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_sum, card_eq_lem_47, card_eq_lem_47, Fintype.card_fin, aux_decl_630]
    refine Nat.pow_le_pow_right (by positivity) ?_
    have := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN) (2 * g)
    omega
  · obtain ⟨κ, hκ⟩ := hc γ
    have he : ∃ γ : AuxNs4456 (Fin g), γ.AuxNs90 ∧ h_step_36344 γ κ := ⟨γ, hγ, hκ⟩
    have key (Ω) (h_step_54887 : aux_sym_4990 Ω) (x) : γ.auxDef_10582 Ω (p x) = he.choose.auxDef_10582 Ω (p x) :=
      funext fun j => (hκ x Ω h_step_54887 j).trans (he.choose_spec.2 x Ω h_step_54887 j).symm
    exact ⟨⟨κ, he⟩, fun Ω h_step_54887 => eq_of_complex_option_lem_7 (fun b => key Ω h_step_54887 (.inl b)) fun b => key Ω h_step_54887 (.inr b)⟩

theorem norm_le_lem_254 (hB : auxDef_6611) (hM : M ≠ 0) (hR : R ≠ 0) (h : AuxNs734 (1 / R) Ω) :
    ‖aux_sym_104 N M a χ (γ.auxDef_10582 Ω)‖ ≤ aux_sym_4085 g M R := by
  set B : ℝ := (10 * R) ^ (g + 1) with h_step_18648
  have hR₁ : (1 : ℝ) ≤ R := by exact_mod_cast Nat.pos_of_ne_zero hR
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have hf : (1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hB₁ : 1 ≤ B := one_le_pow₀ (by linarith)
  have aux_sym_10077 (a j) : ‖γ.auxDef_10582 Ω a j‖ ≤ B := by
    rw [AuxNs4456.auxDef_10582, norm_mul, γ.aux_sym_9126, one_mul]
    exact hB g R Ω hR h _ j
  set T : ℝ := (g + 1).factorial * (M * B) ^ (g + 1) with hT
  have aux_sym_9596 : 1 ≤ (M : ℝ) * B := one_le_mul_of_one_le_of_one_le hM₁ hB₁
  have h_step_34827 : B ≤ T :=
    ((le_mul_of_one_le_left (by linarith) hM₁).trans (le_self_pow₀ aux_sym_9596 (by omega))).trans
      (le_mul_of_one_le_left (by positivity) hf)
  have aux_sym_6589 : (aux_sym_4085 g M R : ℝ) = T ^ auxDef_8194 g := by
    rw [aux_sym_4085, hT, h_step_18648]
    push_cast
    rfl
  rw [aux_sym_6589]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rcases i with b | b | ⟨I, b⟩
  · rw [aux_sym_104, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((aux_sym_10077 _ _).trans h_step_34827) _
  · have hp : ‖∏ c, γ.auxDef_10582 Ω (aux_sym_283 (χ c)) none‖ ≤ T ^ 4 ^ g := by
      rw [norm_prod, ← card_eq_lem_72, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => (aux_sym_10077 _ _).trans h_step_34827
    rw [aux_sym_104, norm_mul, norm_pow, norm_pow]
    calc _ ≤ (T ^ 4 ^ g) ^ 4 * T ^ ((g + 2) * aux_sym_2368 g + 1) := by
          gcongr
          exact (aux_sym_10077 _ _).trans h_step_34827
      _ = _ := by rw [auxDef_8194, aux_sym_2368]; ring
  · have hd : ‖(of fun i j => ex (sym (aux_sym_283 (I i)) a) * γ.auxDef_10582 Ω (a + aux_sym_283 (I i)) j).det‖ ≤
        (g + 1).factorial * B ^ (g + 1) := by
      have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (x := B)
        (A := of fun i j => ex (sym (aux_sym_283 (I i)) a) * γ.auxDef_10582 Ω (a + aux_sym_283 (I i)) j) fun i j => by
          change ‖ex (sym (aux_sym_283 (I i)) a) * γ.auxDef_10582 Ω (a + aux_sym_283 (I i)) j‖ ≤ B
          rw [norm_mul, norm_eq_lem_121, one_mul]
          exact aux_sym_10077 _ _
      rwa [Fintype.card_option, Fintype.card_fin, nsmul_eq_mul] at this
    have hT₁ : 1 ≤ T := hB₁.trans h_step_34827
    have hd' : ‖(M : ℂ) ^ g * (of fun i j => ex (sym (aux_sym_283 (I i)) a) * γ.auxDef_10582 Ω (a + aux_sym_283 (I i)) j).det‖ ≤ T := by
      rw [norm_mul, norm_pow, Complex.norm_natCast, hT, mul_pow]
      calc _ ≤ (M : ℝ) ^ (g + 1) * ((g + 1).factorial * B ^ (g + 1)) := by
            gcongr
            omega
        _ = _ := by ring
    rw [aux_sym_104, norm_mul, norm_pow]
    calc _ ≤ T ^ aux_sym_2368 g * T := by
          gcongr
          exact (aux_sym_10077 _ _).trans h_step_34827
      _ ≤ _ := by
          rw [← pow_succ, auxDef_8194]
          exact pow_le_pow_right₀ hT₁ (by nlinarith [Nat.zero_le (aux_sym_2368 g)])

theorem AuxNs5445.norm_le_lem_155 (hP : matrixComplexDef_175) (h : AuxNs5445 N R F) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (h_step_54887 : Ω ∈ F) (γ : AuxNs4456 (Fin g)) : ∃ b : aux_sym_6119 (Fin g) M, 1 / 2 ≤ ‖γ.auxDef_10582 Ω (aux_sym_283 b) none‖ := by
  obtain ⟨b₀, hb₀⟩ := h.null Ω h_step_54887
  obtain ⟨b, hb⟩ := γ.aux_exists_lem_553 hM h₂ (aux_lem_13716 hM hN b₀)
  obtain ⟨η, hη, -, hj⟩ := hb.complex_norm_eq_lem_9 hP
  refine ⟨b, ?_⟩
  rwa [AuxNs4456.auxDef_10582, norm_mul, γ.aux_sym_9126, one_mul, hj Ω (h.aux_sym_5808 Ω h_step_54887), norm_mul, hη, one_mul,
    (hP g Ω (h.aux_sym_5808 Ω h_step_54887) _).1]

theorem AuxNs5445.norm_le_lem_150 (hP : matrixComplexDef_175) (h : AuxNs5445 N R F) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (h_step_54887 : Ω ∈ F) : 1 ≤ 2 ^ auxDef_8194 g * ‖aux_sym_104 N M a χ (γ.auxDef_10582 Ω)‖ := by
  obtain ⟨b, hb⟩ := h.norm_le_lem_155 hP hM h₂ hN h_step_54887 γ
  have h₁ := norm_le_pi_norm (aux_sym_104 N M a χ (γ.auxDef_10582 Ω)) (.inl b)
  rw [aux_sym_104, norm_pow] at h₁
  calc (1 : ℝ) = 2 ^ auxDef_8194 g * (1 / 2) ^ auxDef_8194 g := by rw [← mul_pow]; norm_num
    _ ≤ _ := by
        gcongr
        exact (pow_le_pow_left₀ (by norm_num) hb _).trans h₁

end AuxNs4304
