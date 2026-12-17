import Proofs.Matrix.MatrixDetComplex7
import Proofs.Matrix.MatrixComplexFinset8

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)} {a a' : V (Fin g)}
  {χ : aux_sym_6119 (Fin g) 2 → aux_sym_6119 (Fin g) M} {γ : AuxNs4456 (Fin g)}

private theorem aux_eq_lem_7707 (n : ℕ) (l l' : (Fin g → ℤ) × (Fin g → ℤ)) :
    aux_decl_185 n (l + l') = aux_decl_185 n l + aux_decl_185 n l' := by
  rw [aux_decl_185, aux_lem_8507, smul_add, aux_decl_185, aux_decl_185]

private theorem aux_eq_lem_9673 (n : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) : aux_decl_185 n (-l) = -aux_decl_185 n l := by
  ext <;> simp [aux_decl_185, aux_sym_5846]

private theorem aux_eq_lem_10833 (hN : N ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (b : aux_sym_6119 (Fin g) N) (l' : (Fin g → ℤ) × (Fin g → ℤ)), l = up b + (N : ℤ) • l' := by
  have := NeZero.mk hN
  obtain ⟨r, hr⟩ := aux_sym_27 (m := N) l
  obtain ⟨l', hl⟩ := hr 0
  exact ⟨r, l', by rw [zero_add] at hl; rw [← hl, show up (0 : aux_sym_6119 (Fin g) N) = 0 by ext <;> simp [up], zero_add]⟩

theorem AuxNs56.symm (h : AuxNs56 N a a') : AuxNs56 N a' a := by
  obtain ⟨l, hl⟩ := h
  exact ⟨-l, by rw [aux_eq_lem_9673, ← hl, neg_sub]⟩

theorem AuxNs56.aux_sym_339 (hM : M ≠ 0) (hN : N ∣ M) (h : AuxNs56 N a a') : AuxNs56 M a a' := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hN
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, aux_decl_185, aux_decl_185, aux_eq_lem_10001, smul_smul, Nat.cast_mul, mul_inv, Int.cast_natCast, inv_mul_cancel_right₀ hk]

theorem aux_lem_21876 (a : V (Fin g)) (b : aux_sym_6119 (Fin g) N) : AuxNs56 N (a + aux_sym_283 b) a := by
  exact ⟨up b, by rw [add_sub_cancel_left, aux_sym_10726, aux_decl_185]⟩

theorem aux_iff_lem_286 : AuxNs56 N a 0 ↔ ∃ l, a = aux_decl_185 N l := by
  simp only [AuxNs56, sub_zero]

theorem AuxNs56.aux_lem_27891 (hN : N ≠ 0) (h : AuxNs56 N a' a) : ∃ b : aux_sym_6119 (Fin g) N, AuxNs56 1 a' (a + aux_sym_283 b) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨b, l', rfl⟩ := aux_eq_lem_10833 hN l
  refine ⟨b, l', ?_⟩
  rw [← sub_sub, hl, aux_sym_10726, aux_decl_185, aux_decl_185, aux_lem_8507, aux_eq_lem_10001, smul_add, add_sub_cancel_left, Int.cast_natCast,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 hN), Nat.cast_one, inv_one, one_smul]

theorem AuxNs4456.aux_lem_27891 (γ : AuxNs4456 (Fin g)) (a : V (Fin g)) (hN : N ≠ 0) (b : aux_sym_6119 (Fin g) N) :
    ∃ b' : aux_sym_6119 (Fin g) N, AuxNs56 1 (γ.map (a + aux_sym_283 b')) (γ.map a + aux_sym_283 b) := by
  have h : AuxNs56 N (γ.map (γ.map.symm (γ.map a + aux_sym_283 b))) (γ.map a) := by
    rw [Equiv.apply_symm_apply]
    exact aux_lem_21876 _ _
  obtain ⟨b', hb⟩ := ((γ.fld_2461 _ _ _).1 h).aux_lem_27891 hN
  exact ⟨b', by simpa only [Equiv.apply_symm_apply] using (γ.fld_2461 _ _ _).2 hb.symm⟩

theorem AuxNs4456.aux_exists_lem_553 (γ : AuxNs4456 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) (h : AuxNs56 M a 0) :
    ∃ b : aux_sym_6119 (Fin g) M, AuxNs56 1 (γ.map (aux_sym_283 b)) a := by
  have h' : AuxNs56 M (γ.map (γ.map.symm a)) (γ.map 0) := by
    rw [Equiv.apply_symm_apply]
    exact h.trans (γ.map_zero.aux_sym_339 hM h₂.two_dvd).symm
  obtain ⟨b, hb⟩ := ((γ.fld_2461 _ _ _).1 h').aux_lem_27891 hM
  exact ⟨b, by simpa only [Equiv.apply_symm_apply, zero_add] using (γ.fld_2461 _ _ _).2 hb.symm⟩

theorem AuxNs56.complex_norm_eq_lem_9 (hP : matrixComplexDef_175) (h : AuxNs56 1 a' a) : ∃ η : ℂ, ‖η‖ = 1 ∧
    (∀ M, AuxNs56 M a 0 → η ^ (2 * M) = 1) ∧ ∀ Ω, aux_sym_4990 Ω → ∀ j, aux_sym_3864 Ω a' j = η * aux_sym_3864 Ω a j := by
  obtain ⟨m, hm⟩ := h
  rw [aux_decl_185, Nat.cast_one, inv_one, one_smul, sub_eq_iff_eq_add'] at hm
  refine ⟨_, ?_, fun M hM => ?_, fun Ω h_step_54887 j => hm ▸ (hP g Ω h_step_54887 a).2 m j⟩
  · rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, ex, mul_right_comm, ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I]
  · obtain ⟨l, rfl⟩ := aux_iff_lem_286.1 hM
    rcases eq_or_ne M 0 with rfl | h0
    · simp
    have h_step_51736 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0
    rw [ex, ← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I
      (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1 + M * (m.1 ⬝ᵥ m.2)), aux_decl_185, aux_eq_lem_6377, aux_eq_lem_5543]
    congr 1
    push_cast
    field_simp

theorem norm_eq_of_option_lem_3 (hP : matrixComplexDef_175) (h_step_54887 : aux_sym_4990 Ω) {A A' : Option (Fin g) → V (Fin g)}
    (h : ∀ i, AuxNs56 1 (A i) (A' i)) : ‖aux_decl_280 Ω A‖ = ‖aux_decl_280 Ω A'‖ := by
  choose η h1 _ h2 using fun i => (h i).complex_norm_eq_lem_9 hP
  have h3 : aux_decl_280 Ω A = (∏ i, η i) * aux_decl_280 Ω A' := by
    simp only [aux_decl_280, h2 _ Ω h_step_54887]
    exact det_mul_column η _
  simp [h3, h1]

theorem det_prod_eq_of_matrix_lem_5 (Ω : Matrix (Fin g) (Fin g) ℂ) (η : Option (Fin g) → ℂ) (A : Option (Fin g) → V (Fin g)) :
    (of fun i j => η i * aux_sym_3864 Ω (A i) j).det = (∏ i, η i) * aux_decl_280 Ω A := by
  exact det_mul_column η _

theorem norm_eq_lem_121 (t : ℝ) : ‖ex t‖ = 1 := by
  rw [ex, mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

theorem AuxNs5445.option_ne_zero_lem_2 (hP : matrixComplexDef_175) (hA : matrixComplexDef_11) (h : AuxNs5445 N R F) (hN : N ≠ 0)
    (h_step_54887 : aux_sym_4990 Ω) (a : V (Fin g)) : ∃ I : Option (Fin g) → aux_sym_6119 (Fin g) N, (aux_decl_280 Ω fun i => a + aux_sym_283 (I i)) ≠ 0 := by
  obtain ⟨Ω', hF, hs⟩ := h.reduce Ω h_step_54887
  obtain ⟨γ, -, c, hc, -, hw⟩ := hA g Ω Ω' h_step_54887 hs
  obtain ⟨c', C, s, t, hc', -, hd⟩ := h.decay
  obtain ⟨I, hI⟩ := (hd Ω' hF).1 (γ.map a)
  choose I' hI' using fun i => γ.aux_lem_27891 a hN (I i)
  rw [← norm_eq_of_option_lem_3 hP (h.aux_sym_5808 Ω' hF) hI'] at hI
  refine ⟨I', fun h0 => ?_⟩
  have h1 := hw fun i => a + aux_sym_283 (I' i)
  rw [h0, zero_pow four_ne_zero] at h1
  exact pow_ne_zero 4 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (Finset.prod_ne_zero_iff.2 fun i _ =>
    norm_ne_zero_iff.1 ((γ.aux_sym_9126 _).trans_ne one_ne_zero)))
    (norm_pos_iff.1 ((mul_pos hc' (Real.exp_pos _)).trans_le hI))) h1.symm

theorem AuxNs5445.aux_lem_25421 (hP : matrixComplexDef_175) (hA : matrixComplexDef_11) (h : AuxNs5445 N R F) (hN : N ≠ 0) :
    matrixComplexDef_2 g N := by
  intro Ω h_step_54887 a h0
  obtain ⟨I, hI⟩ := h.option_ne_zero_lem_2 hP hA hN h_step_54887 a
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => aux_ne_zero_lem_866 _) hI
    ((det_prod_eq_of_matrix_lem_5 Ω (fun i => ex (sym (aux_sym_283 (I i)) a)) fun i => a + aux_sym_283 (I i)).symm.trans (congrFun h0 I))

theorem aux_ne_zero_lem_614 (hP : matrixComplexDef_175) (hC : matrixComplexDef_169) (hM : M ≠ 0) (h₄ : 4 ∣ M) (h_step_54887 : aux_sym_4990 Ω) :
    ∃ χ : aux_sym_6119 (Fin g) 2 → aux_sym_6119 (Fin g) M, AuxNs1392 χ ∧ ∀ c, aux_sym_4578 Ω (aux_sym_283 (χ c)) ≠ 0 := by
  have key (c : aux_sym_6119 (Fin g) 2) : ∃ b : aux_sym_6119 (Fin g) M, AuxNs56 2 (aux_sym_283 b) (aux_decl_185 4 (up c)) ∧ aux_sym_4578 Ω (aux_sym_283 b) ≠ 0 := by
    obtain ⟨a, ha, h0⟩ := hC g Ω h_step_54887 (aux_decl_185 4 (up c))
    obtain ⟨b, hb⟩ := ((ha.aux_sym_339 hM (Dvd.dvd.trans (by norm_num) h₄)).trans
      ((aux_iff_lem_286.2 ⟨_, rfl⟩).aux_sym_339 hM h₄)).aux_lem_27891 hM
    rw [zero_add] at hb
    obtain ⟨η, -, -, hη⟩ := hb.complex_norm_eq_lem_9 hP
    refine ⟨b, (hb.symm.aux_sym_339 two_ne_zero (one_dvd 2)).trans ha, fun h => h0 ?_⟩
    rw [← (hP g Ω h_step_54887 a).1, hη Ω h_step_54887, (hP g Ω h_step_54887 _).1, h, mul_zero]
  choose χ h1 h2 using key
  refine ⟨χ, fun q hq => ?_, h2⟩
  obtain ⟨l, rfl⟩ := aux_iff_lem_286.1 hq
  obtain ⟨c, l', rfl⟩ := aux_eq_lem_10833 two_ne_zero l
  refine ⟨c, (h1 c).trans (AuxNs56.symm ⟨l', ?_⟩)⟩
  rw [aux_eq_lem_7707, add_sub_cancel_left, aux_decl_185, aux_decl_185, aux_eq_lem_10001, smul_smul]
  norm_num

end AuxNs4304
