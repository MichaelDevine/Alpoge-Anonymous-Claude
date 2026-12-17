import Proofs.Matrix.MatrixDetComplex60

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}
    {a a' : auxDef_5114 (Fin g)}
  {χ : auxDef_246 (Fin g) 2 → auxDef_246 (Fin g) M} {γ : AuxNs4456 (Fin g)}

private theorem aux_eq_lem_7707 (n : ℕ) (l l' : (Fin g → ℤ) × (Fin g → ℤ)) :
    aux_decl_185 n (l + l') = aux_decl_185 n l + aux_decl_185 n l' := by
  rw [aux_decl_185, aux_eq_lem_5877, smul_add, aux_decl_185, aux_decl_185]

private theorem aux_eq_lem_9673 (n : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    aux_decl_185 n (-l) = -aux_decl_185 n l := by
  ext <;> simp [aux_decl_185, aux_sym_1429]

private theorem aux_eq_lem_10251 (hN : N ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (b : auxDef_246 (Fin g) N) (l' : (Fin g → ℤ) × (Fin g → ℤ)),
      l = auxDef_12637 b + (N : ℤ) • l' := by
  have := NeZero.mk hN
  obtain ⟨r, hr⟩ := aux_eq_lem_2996 (m := N) l
  obtain ⟨l', hl⟩ := hr 0
  exact ⟨r, l', by
    rw [zero_add] at hl; rw [← hl, show auxDef_12637 (0 : auxDef_246 (Fin g) N) = 0 by
      ext <;> simp [auxDef_12637], zero_add]⟩

theorem AuxNs56.symm (h : AuxNs56 N a a') : AuxNs56 N a' a := by
  obtain ⟨l, hl⟩ := h
  exact ⟨-l, by rw [aux_eq_lem_9673, ← hl, neg_sub]⟩

theorem AuxNs56.aux_sym_339 (hM : M ≠ 0) (hN : N ∣ M) (h : AuxNs56 N a a') : AuxNs56 M a a' := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hN
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, aux_decl_185, aux_decl_185, aux_eq_lem_14980, smul_smul, Nat.cast_mul, mul_inv, Int.cast_natCast,
    inv_mul_cancel_right₀ hk]

theorem aux_lem_24609 (a : auxDef_5114 (Fin g)) (b : auxDef_246 (Fin g) N) :
    AuxNs56 N (a + auxDef_9866 b) a := by
  exact ⟨auxDef_12637 b, by
    rw [add_sub_cancel_left, aux_eq_lem_14743, aux_decl_185]⟩

theorem aux_iff_lem_286 : AuxNs56 N a 0 ↔ ∃ l, a = aux_decl_185 N l := by
  simp only [AuxNs56, sub_zero]

theorem AuxNs56.aux_exists_lem_26 (hN : N ≠ 0) (h : AuxNs56 N a' a) :
    ∃ b : auxDef_246 (Fin g) N, AuxNs56 1 a' (a + auxDef_9866 b) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨b, l', rfl⟩ := aux_eq_lem_10251 hN l
  refine ⟨b, l', ?_⟩
  rw [← sub_sub, hl, aux_eq_lem_14743, aux_decl_185, aux_decl_185, aux_eq_lem_5877,
    aux_eq_lem_14980, smul_add, add_sub_cancel_left, Int.cast_natCast,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 hN), Nat.cast_one, inv_one, one_smul]

theorem AuxNs4456.aux_exists_lem_26 (γ : AuxNs4456 (Fin g)) (a : auxDef_5114 (Fin g)) (hN : N ≠ 0)
    (b : auxDef_246 (Fin g) N) :
    ∃ b' : auxDef_246 (Fin g) N, AuxNs56 1 (γ.map (a + auxDef_9866 b'))
      (γ.map a + auxDef_9866 b) := by
  have h : AuxNs56 N (γ.map (γ.map.symm (γ.map a + auxDef_9866 b))) (γ.map a) := by
    rw [Equiv.apply_symm_apply]
    exact aux_lem_24609 _ _
  obtain ⟨b', hb⟩ := ((γ.fld_2461 _ _ _).1 h).aux_exists_lem_26 hN
  exact ⟨b', by simpa only [Equiv.apply_symm_apply] using (γ.fld_2461 _ _ _).2 hb.symm⟩

theorem AuxNs4456.aux_exists_lem_447 (γ : AuxNs4456 (Fin g)) (hM : M ≠ 0) (h₂ : Even M)
    (h : AuxNs56 M a 0) :
    ∃ b : auxDef_246 (Fin g) M, AuxNs56 1 (γ.map (auxDef_9866 b)) a := by
  have h' : AuxNs56 M (γ.map (γ.map.symm a)) (γ.map 0) := by
    rw [Equiv.apply_symm_apply]
    exact h.trans (γ.map_zero.aux_sym_339 hM h₂.two_dvd).symm
  obtain ⟨b, hb⟩ := ((γ.fld_2461 _ _ _).1 h').aux_exists_lem_26 hM
  exact ⟨b, by simpa only [Equiv.apply_symm_apply, zero_add] using (γ.fld_2461 _ _ _).2 hb.symm⟩

theorem AuxNs56.complex_norm_eq_lem_44 (hP : matrixComplexDef_175) (h : AuxNs56 1 a' a) : ∃ η : ℂ, ‖η‖ = 1 ∧
    (∀ M, AuxNs56 M a 0 → η ^ (2 * M) = 1) ∧ ∀ Ω, AuxNs628 Ω → ∀ j,
      matrixComplexOptionDef_12 Ω a' j = η * matrixComplexOptionDef_12 Ω a j := by
  obtain ⟨m, hm⟩ := h
  rw [aux_decl_185, Nat.cast_one, inv_one, one_smul, sub_eq_iff_eq_add'] at hm
  refine ⟨_, ?_, fun M hM => ?_, fun Ω h_step_54887 j => hm ▸ (hP g Ω h_step_54887 a).2 m j⟩
  · rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, complexExpDef_7, mul_right_comm,
      ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I]
  · obtain ⟨l, rfl⟩ := aux_iff_lem_286.1 hM
    rcases eq_or_ne M 0 with rfl | h0
    · simp
    have h_step_51736 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0
    rw [complexExpDef_7, ← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I
      (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1 + M * (m.1 ⬝ᵥ m.2)), aux_decl_185, aux_eq_lem_8181,
        aux_eq_lem_11825]
    congr 1
    push_cast
    field_simp

theorem norm_eq_of_option_lem_3 (hP : matrixComplexDef_175) (h_step_54887 : AuxNs628 Ω) {A A' : Option (Fin g) →
    auxDef_5114 (Fin g)}
    (h : ∀ i, AuxNs56 1 (A i) (A' i)) : ‖aux_decl_280 Ω A‖ = ‖aux_decl_280 Ω A'‖ := by
  choose η h1 _ h2 using fun i => (h i).complex_norm_eq_lem_44 hP
  have h3 : aux_decl_280 Ω A = (∏ i, η i) * aux_decl_280 Ω A' := by
    simp only [aux_decl_280, h2 _ Ω h_step_54887]
    exact det_mul_column η _
  simp [h3, h1]

theorem det_prod_eq_of_matrix_lem_4 (Ω : Matrix (Fin g) (Fin g) ℂ) (η : Option (Fin g) →
    ℂ) (A : Option (Fin g) → auxDef_5114 (Fin g)) :
    (of fun i j => η i * matrixComplexOptionDef_12 Ω (A i) j).det = (∏ i, η i) * aux_decl_280 Ω A := by
  exact det_mul_column η _

theorem norm_eq_lem_106 (t : ℝ) : ‖complexExpDef_7 t‖ = 1 := by
  rw [complexExpDef_7, mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

theorem AuxNs5445.option_ne_zero_lem_2 (hP : matrixComplexDef_175) (hA : matrixComplexDef_11) (h : AuxNs5445 N R F)
    (hN : N ≠ 0)
    (h_step_54887 : AuxNs628 Ω) (a : auxDef_5114 (Fin g)) :
      ∃ I : Option (Fin g) → auxDef_246 (Fin g) N, (aux_decl_280 Ω fun i =>
      a + auxDef_9866 (I i)) ≠ 0 := by
  obtain ⟨Ω', hF, hs⟩ := h.reduce Ω h_step_54887
  obtain ⟨γ, -, c, hc, -, hw⟩ := hA g Ω Ω' h_step_54887 hs
  obtain ⟨c', C, s, t, hc', -, hd⟩ := h.decay
  obtain ⟨I, hI⟩ := (hd Ω' hF).1 (γ.map a)
  choose I' hI' using fun i => γ.aux_exists_lem_26 a hN (I i)
  rw [← norm_eq_of_option_lem_3 hP (h.aux_sym_5808 Ω' hF) hI'] at hI
  refine ⟨I', fun h0 => ?_⟩
  have h1 := hw fun i => a + auxDef_9866 (I' i)
  rw [h0, zero_pow four_ne_zero] at h1
  exact pow_ne_zero 4 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc)
    (Finset.prod_ne_zero_iff.2 fun i _ =>
    norm_ne_zero_iff.1 ((γ.aux_sym_9126 _).trans_ne one_ne_zero)))
    (norm_pos_iff.1 ((mul_pos hc' (Real.exp_pos _)).trans_le hI))) h1.symm

theorem AuxNs5445.aux_lem_25421 (hP : matrixComplexDef_175) (hA : matrixComplexDef_11) (h : AuxNs5445 N R F)
    (hN : N ≠ 0) :
    matrixComplexDef_2 g N := by
  intro Ω h_step_54887 a h0
  obtain ⟨I, hI⟩ := h.option_ne_zero_lem_2 hP hA hN h_step_54887 a
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ne_zero_of_complex_lem_14 _) hI
    ((det_prod_eq_of_matrix_lem_4 Ω (fun i => complexExpDef_7 (auxDef_850 (auxDef_9866 (I i)) a)) fun i =>
      a + auxDef_9866 (I i)).symm.trans (congrFun h0 I))

theorem aux_ne_zero_lem_614 (hP : matrixComplexDef_175) (hC : matrixComplexDef_169) (hM : M ≠ 0) (h₄ : 4 ∣ M)
    (h_step_54887 : AuxNs628 Ω) :
    ∃ χ : auxDef_246 (Fin g) 2 → auxDef_246 (Fin g) M, AuxNs1392 χ ∧ ∀ c,
      matrixComplexDef_110 Ω (auxDef_9866 (χ c)) ≠ 0 := by
  have key (c : auxDef_246 (Fin g) 2) :
    ∃ b : auxDef_246 (Fin g) M, AuxNs56 2 (auxDef_9866 b) (aux_decl_185 4 (auxDef_12637 c)) ∧
    matrixComplexDef_110 Ω (auxDef_9866 b) ≠ 0 := by
    obtain ⟨a, ha, h0⟩ := hC g Ω h_step_54887 (aux_decl_185 4 (auxDef_12637 c))
    obtain ⟨b, hb⟩ := ((ha.aux_sym_339 hM (Dvd.dvd.trans (by norm_num) h₄)).trans
      ((aux_iff_lem_286.2 ⟨_, rfl⟩).aux_sym_339 hM h₄)).aux_exists_lem_26 hM
    rw [zero_add] at hb
    obtain ⟨η, -, -, hη⟩ := hb.complex_norm_eq_lem_44 hP
    refine ⟨b, (hb.symm.aux_sym_339 two_ne_zero (one_dvd 2)).trans ha, fun h => h0 ?_⟩
    rw [← (hP g Ω h_step_54887 a).1, hη Ω h_step_54887, (hP g Ω h_step_54887 _).1, h, mul_zero]
  choose χ h1 h2 using key
  refine ⟨χ, fun q hq => ?_, h2⟩
  obtain ⟨l, rfl⟩ := aux_iff_lem_286.1 hq
  obtain ⟨c, l', rfl⟩ := aux_eq_lem_10251 two_ne_zero l
  refine ⟨c, (h1 c).trans (AuxNs56.symm ⟨l', ?_⟩)⟩
  rw [aux_eq_lem_7707, add_sub_cancel_left, aux_decl_185, aux_decl_185, aux_eq_lem_14980, smul_smul]
  norm_num

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}
    {a a' : auxDef_5114 (Fin g)}
  {χ : auxDef_246 (Fin g) 2 → auxDef_246 (Fin g) M} {γ : AuxNs4456 (Fin g)}

private theorem card_eq_lem_47 (g M : ℕ) : Fintype.card (auxDef_246 (Fin g) M) = M ^ (2 * g) := by
  simp [two_mul, pow_add]

private theorem card_eq_lem_72 (g : ℕ) : Fintype.card (auxDef_246 (Fin g) 2) = 4 ^ g := by
  rw [card_eq_lem_47, pow_mul]; norm_num

theorem aux_lem_1633 (hM : M ≠ 0) (hN : N ∣ M) (b : auxDef_246 (Fin g) N) :
    AuxNs56 M (auxDef_9866 b) 0 := by
  simpa using (aux_lem_24609 0 b).aux_sym_339 hM hN

theorem eq_of_complex_option_lem_7 {ρ ρ' : auxDef_5114 (Fin g) → Option (Fin g) →
    ℂ} (h : ∀ b : auxDef_246 (Fin g) M, ρ (auxDef_9866 b) = ρ' (auxDef_9866 b))
    (h' : ∀ b : auxDef_246 (Fin g) N,
      ρ (a + auxDef_9866 b) = ρ' (a + auxDef_9866 b)) :
      aux_sym_104 N M a χ ρ = aux_sym_104 N M a χ ρ' := by
  funext i
  rcases i with b | b | ⟨I, b⟩ <;> simp only [aux_sym_104, h, h']

theorem AuxNs4456.aux_sym_9908.complex_ne_zero_lem_18 (hP : matrixComplexDef_175) (h_step_54887 : AuxNs628 Ω) (h_step_27742 : AuxNs628 Ω')
    (h : γ.aux_sym_9908 Ω Ω') :
    ∃ c : ℂ, c ≠ 0 ∧ aux_sym_104 N M a χ (matrixComplexOptionDef_12 Ω) = c • aux_sym_104 N M a χ (γ.auxDef_10582 Ω') := by
  obtain ⟨c, hc, hT, hW⟩ := h
  have h₀ (a : auxDef_5114 (Fin g)) : matrixComplexOptionDef_12 Ω a none = c * γ.auxDef_10582 Ω' a none := by
    rw [(hP g Ω h_step_54887 a).1, hT, AuxNs4456.auxDef_10582, (hP g Ω' h_step_27742 _).1, mul_assoc]
  refine ⟨c ^ auxDef_8194 g, pow_ne_zero _ hc, funext fun i => ?_⟩
  rcases i with b | b | ⟨I, b⟩
  · simp only [aux_sym_104, h₀, Pi.smul_apply, smul_eq_mul, mul_pow]
  · simp only [aux_sym_104, h₀, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_const,
      Finset.card_univ, card_eq_lem_72, auxDef_8194, aux_sym_2368]
    ring
  · have h₁ : (of fun i j => complexExpDef_7 (auxDef_850 (auxDef_9866 (I i)) a) * γ.auxDef_10582 Ω'
      (a + auxDef_9866 (I i)) j).det =
        (∏ i, complexExpDef_7 (auxDef_850 (auxDef_9866 (I i)) a)) * ((∏ i,
          γ.phase (a + auxDef_9866 (I i))) *
          aux_decl_280 Ω' fun i => γ.map (a + auxDef_9866 (I i))) := by
      rw [← mul_assoc, ← Finset.prod_mul_distrib, ← det_prod_eq_of_matrix_lem_4]
      simp only [AuxNs4456.auxDef_10582, mul_assoc]
    have h₂ := congrArg (· ^ 4 ^ g) (hW fun i => a + auxDef_9866 (I i))
    simp only [← pow_mul, Fintype.card_fin] at h₂
    simp only [aux_sym_104, Pi.smul_apply, smul_eq_mul]
    rw [h₁, det_prod_eq_of_matrix_lem_4 Ω (fun i =>
      complexExpDef_7 (auxDef_850 (auxDef_9866 (I i)) a)) fun i => a + auxDef_9866 (I i),
        h₀, auxDef_8194, aux_sym_2368]
    simp only [mul_pow, h₂]
    ring

theorem AuxNs4456.aux_eq_lem_1766 (hP : matrixComplexDef_175) (γ : AuxNs4456 (Fin g)) (hM : M ≠ 0) (h₂ : Even M)
    (ha : AuxNs56 M a 0) :
    ∃ (b : auxDef_246 (Fin g) M) (η : ℂ), η ^ (4 * M) = 1 ∧ ∀ Ω, AuxNs628 Ω → ∀ j,
      γ.auxDef_10582 Ω a j = η * matrixComplexOptionDef_12 Ω (auxDef_9866 b) j := by
  obtain ⟨l, rfl⟩ := aux_iff_lem_286.1 ha
  obtain ⟨b, hb⟩ :=
    (((γ.fld_2461 _ _ _).2 ha).trans (γ.map_zero.aux_sym_339 hM h₂.two_dvd)).aux_exists_lem_26
    hM
  rw [zero_add] at hb
  obtain ⟨η, -, hη, h⟩ := hb.complex_norm_eq_lem_44 hP
  refine ⟨b, γ.phase (aux_decl_185 M l) * η, ?_, fun Ω h_step_54887 j => by rw [AuxNs4456.auxDef_10582, h Ω h_step_54887, mul_assoc]⟩
  rw [mul_pow, γ.aux_sym_757 M l h₂, one_mul, show 4 * M = 2 * M * 2 by ring, pow_mul,
    hη M (aux_lem_1633 hM dvd_rfl b), one_pow]

theorem aux_lem_1074 (hP : matrixComplexDef_175) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (ha : AuxNs56 M a 0)
    (χ : auxDef_246 (Fin g) 2 → auxDef_246 (Fin g) M) :
      ∃ (S : Type) (_ : Fintype S) (δ : S → AuxNs4456 (Fin g)),
      Fintype.card S ≤ aux_decl_630 g M ∧ (∀ s, (δ s).AuxNs90) ∧ ∀ γ : AuxNs4456 (Fin g), γ.AuxNs90 →
        ∃ s, ∀ Ω, AuxNs628 Ω →
        aux_sym_104 N M a χ (γ.auxDef_10582 Ω) = aux_sym_104 N M a χ ((δ s).auxDef_10582 Ω) := by
  classical
  have h₄ : 4 * M ≠ 0 := by omega
  have : NeZero (4 * M) := ⟨h₄⟩
  have hζ := Complex.isPrimitiveRoot_exp _ h₄
  set ζ := Complex.exp (2 * Real.pi * Complex.I / ((4 * M : ℕ) : ℂ))
  let p : auxDef_246 (Fin g) M ⊕ auxDef_246 (Fin g) N → auxDef_5114 (Fin g) :=
    Sum.elim auxDef_9866 fun b => a + auxDef_9866 b
  have hp : ∀ x, AuxNs56 M (p x) 0 := by
    rintro (b | b)
    · exact aux_lem_1633 hM dvd_rfl b
    · exact ((aux_lem_24609 a b).aux_sym_339 hM hN).trans ha
  let h_step_36344 (γ : AuxNs4456 (Fin g)) (κ : auxDef_246 (Fin g) M ⊕ auxDef_246 (Fin g) N →
    auxDef_246 (Fin g) M × Fin (4 * M)) : Prop :=
    ∀ x Ω, AuxNs628 Ω → ∀ j, γ.auxDef_10582 Ω (p x) j = ζ ^ ((κ x).2 : ℕ) * matrixComplexOptionDef_12 Ω
      (auxDef_9866 (κ x).1) j
  have hc (γ : AuxNs4456 (Fin g)) : ∃ κ, h_step_36344 γ κ := by
    choose b η hη h using fun x => γ.aux_eq_lem_1766 hP hM h₂ (hp x)
    choose k hk hk' using fun x => hζ.eq_pow_of_pow_eq_one (hη x)
    exact ⟨fun x => (b x, ⟨k x, hk x⟩), fun x Ω h_step_54887 j => by rw [h x Ω h_step_54887, ← hk' x]⟩
  refine ⟨{κ // ∃ γ : AuxNs4456 (Fin g), γ.AuxNs90 ∧ h_step_36344 γ κ}, inferInstance, fun s => s.2.choose, ?_,
    fun s => s.2.choose_spec.1, fun γ hγ => ?_⟩
  · refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_sum, card_eq_lem_47, card_eq_lem_47,
      Fintype.card_fin, aux_decl_630]
    refine Nat.pow_le_pow_right (by positivity) ?_
    have := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN) (2 * g)
    omega
  · obtain ⟨κ, hκ⟩ := hc γ
    have he : ∃ γ : AuxNs4456 (Fin g), γ.AuxNs90 ∧ h_step_36344 γ κ := ⟨γ, hγ, hκ⟩
    have key (Ω) (h_step_54887 : AuxNs628 Ω) (x) : γ.auxDef_10582 Ω (p x) = he.choose.auxDef_10582 Ω (p x) :=
      funext fun j => (hκ x Ω h_step_54887 j).trans (he.choose_spec.2 x Ω h_step_54887 j).symm
    exact ⟨⟨κ, he⟩, fun Ω h_step_54887 => eq_of_complex_option_lem_7 (fun b => key Ω h_step_54887 (.inl b)) fun b =>
      key Ω h_step_54887 (.inr b)⟩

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
  · have hp : ‖∏ c, γ.auxDef_10582 Ω (auxDef_9866 (χ c)) none‖ ≤ T ^ 4 ^ g := by
      rw [norm_prod, ← card_eq_lem_72, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => (aux_sym_10077 _ _).trans h_step_34827
    rw [aux_sym_104, norm_mul, norm_pow, norm_pow]
    calc _ ≤ (T ^ 4 ^ g) ^ 4 * T ^ ((g + 2) * aux_sym_2368 g + 1) := by
          gcongr
          exact (aux_sym_10077 _ _).trans h_step_34827
      _ = _ := by rw [auxDef_8194, aux_sym_2368]; ring
  · have hd : ‖(of fun i j => complexExpDef_7 (auxDef_850 (auxDef_9866 (I i)) a) * γ.auxDef_10582 Ω
      (a + auxDef_9866 (I i)) j).det‖ ≤
        (g + 1).factorial * B ^ (g + 1) := by
      have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (x := B)
        (A := of fun i j => complexExpDef_7 (auxDef_850 (auxDef_9866 (I i)) a) * γ.auxDef_10582 Ω
          (a + auxDef_9866 (I i)) j) fun i j => by
          change ‖complexExpDef_7 (auxDef_850 (auxDef_9866 (I i)) a) * γ.auxDef_10582 Ω
            (a + auxDef_9866 (I i)) j‖ ≤ B
          rw [norm_mul, norm_eq_lem_106, one_mul]
          exact aux_sym_10077 _ _
      rwa [Fintype.card_option, Fintype.card_fin, nsmul_eq_mul] at this
    have hT₁ : 1 ≤ T := hB₁.trans h_step_34827
    have hd' : ‖(M : ℂ) ^ g * (of fun i j =>
      complexExpDef_7 (auxDef_850 (auxDef_9866 (I i)) a) * γ.auxDef_10582 Ω (a + auxDef_9866
        (I i)) j).det‖ ≤ T := by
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

theorem AuxNs5445.norm_le_lem_155 (hP : matrixComplexDef_175) (h : AuxNs5445 N R F) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M)
    (h_step_54887 : Ω ∈ F) (γ : AuxNs4456 (Fin g)) :
      ∃ b : auxDef_246 (Fin g) M, 1 / 2 ≤ ‖γ.auxDef_10582 Ω (auxDef_9866 b) none‖ := by
  obtain ⟨b₀, hb₀⟩ := h.null Ω h_step_54887
  obtain ⟨b, hb⟩ :=
    γ.aux_exists_lem_447 hM h₂ (aux_lem_1633 hM hN b₀)
  obtain ⟨η, hη, -, hj⟩ := hb.complex_norm_eq_lem_44 hP
  refine ⟨b, ?_⟩
  rwa [AuxNs4456.auxDef_10582, norm_mul, γ.aux_sym_9126, one_mul, hj Ω (h.aux_sym_5808 Ω h_step_54887), norm_mul, hη, one_mul,
    (hP g Ω (h.aux_sym_5808 Ω h_step_54887) _).1]

theorem AuxNs5445.norm_le_lem_150 (hP : matrixComplexDef_175) (h : AuxNs5445 N R F) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M)
    (h_step_54887 : Ω ∈ F) : 1 ≤ 2 ^ auxDef_8194 g * ‖aux_sym_104 N M a χ (γ.auxDef_10582 Ω)‖ := by
  obtain ⟨b, hb⟩ := h.norm_le_lem_155 hP hM h₂ hN h_step_54887 γ
  have h₁ := norm_le_pi_norm (aux_sym_104 N M a χ (γ.auxDef_10582 Ω)) (.inl b)
  rw [aux_sym_104, norm_pow] at h₁
  calc (1 : ℝ) = 2 ^ auxDef_8194 g * (1 / 2) ^ auxDef_8194 g := by rw [← mul_pow]; norm_num
    _ ≤ _ := by
        gcongr
        exact (pow_le_pow_left₀ (by norm_num) hb _).trans h₁

end AuxNs4304

end
