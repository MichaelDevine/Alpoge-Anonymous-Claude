import Proofs.Matrix.MatrixComplexDerivEq12
import Proofs.Measure.MeasureMatrixDet12

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex aux_sym_5167.aux_sym_6953

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : matrixComplexDef_67 g}

private theorem complex_eq_lem_743 (hM : M ≠ 0) (f : auxDef_5114 (Fin g) → auxDef_5114 (Fin g))
    (h₁ : ∀ b : auxDef_246 (Fin g) M, AuxNs56 M (f (auxDef_9866 b)) 0)
    (h₂ : ∀ b : auxDef_246 (Fin g) M, ∃ b' : auxDef_246 (Fin g) M,
      AuxNs56 1 (f (auxDef_9866 b')) (auxDef_9866 b)) :
    ∃ (σ : auxDef_246 (Fin g) M → auxDef_246 (Fin g) M) (η : auxDef_246 (Fin g) M → ℂ),
      Function.Surjective σ ∧
      (∀ b, η b ^ (4 * M ^ 2) = 1) ∧
        (∀ b, AuxNs56 1 (f (auxDef_9866 b)) (auxDef_9866 (σ b))) ∧ ∀ e Ω z b,
        complexDef_561 b • matrixComplexSumDef_10 e Ω z (f (auxDef_9866 b)) = η b • complexDef_561
          (σ b) • matrixComplexSumDef_10 e Ω z (auxDef_9866 (σ b)) := by
  have h₃ (b : auxDef_246 (Fin g) M) :
    ∃ (b' : auxDef_246 (Fin g) M) (l : _),
    f (auxDef_9866 b) = auxDef_9866 b' + aux_sym_1429 l := by
    obtain ⟨b', l, e⟩ := (h₁ b).aux_exists_lem_26 hM
    exact ⟨b', l, by simpa [aux_decl_185, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₃
  have h₄ (b) : AuxNs56 1 (f (auxDef_9866 b)) (auxDef_9866 (σ b)) :=
    ⟨l b, by simp [hσ, aux_decl_185]⟩
  refine ⟨σ, fun b =>
    complexDef_561 b * complexExpDef_7 (((l b).1 ⬝ᵥ (l b).2 : ℤ) + auxDef_850 (auxDef_9866 (σ b))
      (aux_sym_1429 (l b))) / complexDef_561 (σ b),
    fun b => (h₂ b).imp fun b' e => aux_eq_lem_4883 ((h₄ b').symm.trans e),
      fun b => ?_, h₄, fun e Ω z b => ?_⟩
  · have k (b : auxDef_246 (Fin g) M) : complexDef_561 b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, aux_eq_lem_14490, one_pow]
    rw [div_pow, mul_pow, k, k, show 4 * M ^ 2 = 2 * M * (2 * M) by
      ring, pow_mul, aux_lem_30497 hM]
    simp
  · rw [hσ, eq_of_complex_lem_675, smul_smul, smul_smul,
      div_mul_cancel₀ _ (show complexDef_561 (σ b) ≠ 0 from ne_zero_of_complex_lem_14 _)]

theorem AuxNs393.aux_exists_lem_389 (T : AuxNs393 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : AuxNs3304 g M, ∀ Ω W κ a, AuxNs628 Ω → AuxNs628 W → T.AuxNs4634 Ω W κ →
      s.aux_sym_9908 (Ω, matrixComplexDef_131 Ω a) (W, matrixComplexDef_131 W (T.map a)) := by
  obtain ⟨γ, hγ, hφ⟩ := T.aux_eq_lem_14220
  obtain ⟨σ, η, hσ, hη, hc, aux_sym_10077⟩ := complex_eq_lem_743 hM γ.map (fun b => ((γ.fld_2461 M _ _).2
    (aux_lem_1633 hM dvd_rfl b)).trans (γ.map_zero.aux_lem_32055 h₂ hM))
    fun b => γ.aux_exists_lem_447 hM h₂ (aux_lem_1633 hM dvd_rfl b)
  have k (b : auxDef_246 (Fin g) M) : (γ.phase (auxDef_9866 b) * η b) ^ (4 * M ^ 2) = 1 := by
    rw [mul_pow, hη, show 4 * M ^ 2 = 4 * M * M by
      ring, pow_mul, aux_eq_lem_14743, ← aux_decl_185, γ.aux_sym_757 M _ h₂,
        one_pow,
      one_mul]
  refine ⟨⟨σ, σ, Sum.elim (fun b => γ.phase (auxDef_9866 b) * η b) fun b =>
    γ.phase (auxDef_9866 b) * η b, hσ, hσ,
    fun r => by cases r <;> exact k _, fun χ hχ q hq => ?_⟩, fun Ω W κ a h_step_54887 hW h => ?_⟩
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc'⟩ :=
      hχ q ((γ.fld_2461 4 _ _).1 (hq.trans (γ.map_zero.aux_lem_32055 (by decide) four_ne_zero).symm))
    exact ⟨c, ((hc _).symm.aux_sym_339 two_ne_zero (one_dvd 2)).trans ((γ.fld_2461 2 _ _).2 hc')⟩
  obtain ⟨d₁, B₁, d₁₀, t₁, e₁⟩ := matrix_complex_ne_zero_lem_3 h_step_54887 0 a
  obtain ⟨B₂, t₂, e₂⟩ := h.exists_of_matrix_complex_lem_10 h_step_54887 hW
  obtain ⟨d₃, B₃, h_step_37419, t₃, e₃⟩ := matrix_complex_ne_zero_lem_3 hW (matrixComplexDef_131 W (T.map a)) (-T.map a)
  have z₃ : matrixComplexDef_131 W (T.map a) + matrixComplexDef_131 W (-T.map a) = 0 := by
    rw [← neg_one_smul ℝ (T.map a), complex_eq_lem_556]
    simp
  rw [zero_add] at e₁
  rw [z₃] at e₃
  refine ⟨κ, d₁ * κ * d₃, h.1, mul_ne_zero (mul_ne_zero d₁₀ h.1) h_step_37419, B₃ * B₂ * B₁, by
    simpa using (t₃.mul t₂).mul t₁,
    fun r => ?_⟩
  rcases r with b | b
  · change _ = κ • ((γ.phase (auxDef_9866 b) * η b) • complexDerivDef_40 M _ (.inl (σ b))) ᵥ* _
    rw [aux_eq_lem_1515 h_step_54887, aux_eq_lem_1515 hW, mul_smul, ← aux_sym_10077, (e₁ _).1, e₂, (e₃ _).1, hφ, hγ]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring
  · change _ = (d₁ * κ * d₃) • ((γ.phase (auxDef_9866 b) * η b) • complexDerivDef_40 M _ (.inr (σ b)))
      ᵥ* _
    rw [aux_eq_lem_3299 h_step_54887, aux_eq_lem_3299 hW, mul_smul (γ.phase _), ← aux_sym_10077, (e₁ _).2, e₂, (e₃ _).2, hφ,
      hγ, map_add,
      add_assoc, neg_add_cancel_left]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    have e : complexExpDef_7 (auxDef_850 (auxDef_9866 b) a) * complexExpDef_7
      (auxDef_850 (aux_decl_185 2 T.aux_sym_8482) (T.map a + T.map (auxDef_9866 b))) *
        complexExpDef_7 (auxDef_850 (T.map a + (T.map (auxDef_9866 b) + aux_decl_185 2 T.aux_sym_8482))
          (-T.map a)) =
        complexExpDef_7 (auxDef_850 (aux_decl_185 2 T.aux_sym_8482) (T.map (auxDef_9866 b))) := by
      rw [← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045, ← ofReal_add, ← ofReal_add,
        ← T.sym_map (auxDef_9866 b)]
      congr 2
      simp only [auxDef_850, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
        add_dotProduct, dotProduct_add,
        dotProduct_neg, dotProduct_comm (T.map a).2]
      ring
    linear_combination complexDef_561 b * d₁ * κ * d₃ * e

theorem aux_lem_14754 (hM : M ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ s : AuxNs3304 g M,
    ∀ Ω z, AuxNs628 Ω → s.aux_sym_9908 (Ω, z + matrixComplexDef_131 Ω (aux_decl_185 M l)) (Ω, z) := by
  have h₀ : AuxNs56 M (aux_decl_185 M l) 0 := ⟨l, sub_zero _⟩
  obtain ⟨σ, η, hσ, hη, -, aux_sym_10077⟩ :=
    complex_eq_lem_743 hM (aux_decl_185 M l + ·) (fun b => (aux_lem_24609 _ b).trans h₀)
    fun b => (((aux_lem_1633 hM dvd_rfl b).trans
      h₀.symm).aux_exists_lem_26 hM).imp fun _ => AuxNs56.symm
  refine ⟨⟨id, σ, Sum.elim (fun _ => 1) fun b =>
    complexExpDef_7 (auxDef_850 (auxDef_9866 b) (aux_decl_185 M l)) * η b, Function.surjective_id, hσ,
    fun r => ?_, fun _ h => h⟩, fun Ω z h_step_54887 => ?_⟩
  · rcases r with b | b
    · exact one_pow _
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [Sum.elim_inr, mul_pow, hη, mul_one, aux_eq_lem_14743, aux_decl_185,
      aux_eq_lem_8181, aux_eq_lem_14144, aux_eq_lem_11825]
    generalize (auxDef_12637 b).1 ⬝ᵥ l.2 - (auxDef_12637 b).2 ⬝ᵥ l.1 = k
    rw [complexExpDef_7, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (2 * k)]
    congr 1
    push_cast
    field_simp
    ring
  obtain ⟨d, B, d₀, t, e⟩ := matrix_complex_ne_zero_lem_3 h_step_54887 z (aux_decl_185 M l)
  refine ⟨1, d, one_ne_zero, d₀, B, t, fun r => ?_⟩
  rcases r with b | b
  · change _ = (1 : ℂ) • ((1 : ℂ) • complexDerivDef_40 M _ (.inl b)) ᵥ* _
    rw [aux_eq_lem_1515 h_step_54887, aux_eq_lem_1515 h_step_54887, one_smul, one_smul, smul_vecMul, ← (e _).1]
  · change _ = d • ((complexExpDef_7 (auxDef_850 (auxDef_9866 b) (aux_decl_185 M l)) * η b) • complexDerivDef_40
      M _ (.inr (σ b))) ᵥ* _
    rw [aux_eq_lem_3299 h_step_54887, aux_eq_lem_3299 h_step_54887, mul_smul, ← aux_sym_10077, (e _).2]
    simp only [smul_vecMul, smul_smul]
    congr 1
    ring

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex aux_sym_5167.aux_sym_6953

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : matrixComplexDef_67 g}

theorem AuxNs3304.aux_lem_9833 :
    ∃ s : AuxNs3304 g M, s.AuxNs90 ∧ s.aux_sym_6674 = complexDerivDef_40 M := by
  let s : AuxNs3304 g M :=
    ⟨id, id, fun _ => 1, Function.surjective_id, Function.surjective_id, fun _ => one_pow _,
      fun _ h => h⟩
  have h : s.aux_sym_6674 = complexDerivDef_40 M := by
    funext P r
    simp [AuxNs3304.aux_sym_6674, s]
  have k (P) : s.aux_sym_9908 P P := ⟨1, 1, one_ne_zero, one_ne_zero, 1, AuxNs6727.aux_sym_62, fun r => by
    simp [h]⟩
  exact ⟨s, ⟨fun P hP => ⟨P, hP, k P⟩, fun P hP => ⟨P, hP, k P⟩⟩, h⟩

theorem AuxNs3304.aux_exists_lem_533 (r s : AuxNs3304 g M) :
    ∃ u : AuxNs3304 g M, ∀ P Q R, r.aux_sym_9908 P Q → s.aux_sym_9908 Q R → u.aux_sym_9908 P R := by
  refine ⟨⟨s.left ∘ r.left, s.right ∘ r.right, fun x => r.phase x * s.phase (x.map r.left r.right),
    s.fld_289.comp r.fld_289, s.fld_493.comp r.fld_493,
    fun x => by rw [mul_pow, r.aux_sym_757, s.aux_sym_757,
      one_mul], fun χ h => s.aux_sym_6206 _ (r.aux_sym_6206 χ h)⟩, ?_⟩
  rintro P Q R ⟨c, d, c0, d0, B, hB, h⟩ ⟨c', d', h_step_5013, h_step_42966, B', hB', h'⟩
  refine ⟨c' * c, d' * d, mul_ne_zero h_step_5013 c0, mul_ne_zero h_step_42966 d0, B' * B, hB'.mul hB, fun x => ?_⟩
  rw [h, AuxNs3304.aux_sym_6674, h', AuxNs3304.aux_sym_6674, AuxNs3304.aux_sym_6674, Sum.map_map,
    Sum.isRight_map]
  simp only [smul_vecMul, vecMul_vecMul, smul_smul]
  congr 1
  split_ifs <;> ring

theorem AuxNs3304.AuxNs90.aux_exists_lem_533 {r s : AuxNs3304 g M} (hr : r.AuxNs90)
    (hs : s.AuxNs90) :
    ∃ u : AuxNs3304 g M, u.AuxNs90 ∧ ∀ P Q R, r.aux_sym_9908 P Q → s.aux_sym_9908 Q R →
      u.aux_sym_9908 P R := by
  obtain ⟨u, hu⟩ := r.aux_exists_lem_533 s
  refine ⟨u, ⟨fun X hX => ?_, fun Z aux_sym_5944 => ?_⟩, hu⟩
  · obtain ⟨Y, hY, e⟩ := hr.1 X hX
    obtain ⟨Z, aux_sym_5944, e'⟩ := hs.1 Y hY
    exact ⟨Z, aux_sym_5944, hu _ _ _ e e'⟩
  · obtain ⟨Y, hY, e'⟩ := hs.2 Z aux_sym_5944
    obtain ⟨X, hX, e⟩ := hr.2 Y hY
    exact ⟨X, hX, hu _ _ _ e e'⟩

theorem aux_le_lem_5554 {K : ℕ} (h : AuxNs4698 K P.1) (hM : M ≠ 0) :
    ∃ n : Fin g → ℤ, ∀ l : Fin g → ℤ, sumDef_36 P (fun i => n i / M) ≤ sumDef_36 P fun i =>
      l i / M := by
  let b : Fin g → ℝ := fun i => K * (P.2 i).im
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  obtain ⟨R, hR⟩ := exists_nat_ge (M * (2 * ∑ i, b i ^ 2 + 2))
  have fin : {n : Fin g → ℤ | sumDef_36 P (fun i => n i / M) ≤ 0}.Finite := by
    refine (Set.Finite.pi' fun _ => Set.finite_Icc (-R : ℤ) R).subset fun n hn i => ?_
    set x : Fin g → ℝ := fun i => n i / M with hx
    have h1 := h x
    have h2 : K * sumDef_36 P x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg K) hn
    have h3 : ∑ i, (x i + b i) ^ 2 = ∑ i, x i ^ 2 + K * (2 * ∑ i, x i * (P.2 i).im) + ∑ i,
      b i ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, b]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h4 : (x i + b i) ^ 2 ≤ ∑ i, (x i + b i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (x i + b i) ^ 2) (fun _ _ =>
        sq_nonneg _) (Finset.mem_univ i)
    have h5 : b i ^ 2 ≤ ∑ i, b i ^ 2 :=
      Finset.single_le_sum (f := fun i => b i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [sumDef_36, mul_add] at h2
    have aux_sym_10106 : |x i| ≤ 2 * ∑ i, b i ^ 2 + 2 := abs_le.2
      ⟨by nlinarith [sq_nonneg (x i + b i + 1), sq_nonneg (b i - 1)],
        by nlinarith [sq_nonneg (x i + b i - 1), sq_nonneg (b i + 1)]⟩
    have h7 : |(n i : ℝ)| ≤ R := by
      rw [hx, abs_div, abs_of_pos M0, div_le_iff₀' M0] at aux_sym_10106
      exact aux_sym_10106.trans hR
    exact abs_le.1 (by exact_mod_cast h7)
  have zero : sumDef_36 P (fun i => ((0 : Fin g → ℤ) i : ℝ) / M) = 0 := by
    simp [sumDef_36, matrixComplexDef_105]
  obtain ⟨n, hn, min⟩ :=
    Set.exists_min_image _ (fun n : Fin g → ℤ => sumDef_36 P fun i => n i / M) fin
    ⟨0, zero.le⟩
  refine ⟨n, fun l => ?_⟩
  by_cases hl : sumDef_36 P (fun i => l i / M) ≤ 0
  · exact min l hl
  · exact hn.trans (not_le.1 hl).le

theorem eq_of_complex_lem_245 (h : Ω.IsSymm) (z : Fin g → ℂ) (a : auxDef_5114 (Fin g))
    (x : Fin g → ℝ) :
    sumDef_36 (Ω, z + matrixComplexDef_131 Ω a) x = sumDef_36 (Ω, z) (x + a.1) - sumDef_36 (Ω,
      z) a.1 := by
  have e (i) : (matrixComplexDef_131 Ω a i).im = (Ω.map im *ᵥ a.1) i := by
    rw [← aux_eq_lem_7457]; simp [matrixComplexDef_131, complexDef_592]
  have s : a.1 ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ a.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  simp only [sumDef_36, matrixComplexDef_105, Pi.add_apply, add_im, e, mul_add, add_mul, Finset.sum_add_distrib,
    mulVec_add,
    dotProduct_add, add_dotProduct, s]
  rw [show ∑ i, x i * (Ω.map im *ᵥ a.1) i = x ⬝ᵥ Ω.map im *ᵥ a.1 from rfl]
  ring

theorem AuxNs143.aux_lem_27341 (h : AuxNs143 Ω) (hM : M ≠ 0) (z : Fin g → ℂ) :
    ∃ l w, AuxNs5380 M (Ω, w) ∧ z = w + matrixComplexDef_131 Ω (aux_decl_185 M l) := by
  obtain ⟨n, hn⟩ := aux_le_lem_5554 (P := (Ω, z)) h.aux_sym_325 hM
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let x : Fin g → ℝ := fun i => n i / M
  let m : Fin g → ℤ := fun i => round ((z + Ω *ᵥ complexDef_592 x) i).re
  refine ⟨(-n, fun i => M * m i), z + matrixComplexDef_131 Ω (x, fun i => -m i), ⟨h, fun i => ?_, fun l =>
    ?_⟩, ?_⟩
  · have : ((z + matrixComplexDef_131 Ω (x, fun i => -m i)) i).re = ((z + Ω *ᵥ complexDef_592 x) i).re - m
      i := by
      simp [matrixComplexDef_131, complexDef_592]; ring
    rw [this]
    exact (abs_sub_round _).trans (by norm_num)
  · rw [eq_of_complex_lem_245 h.symm, sub_nonneg]
    convert hn (l + n) using 2
    funext i
    simp [x, add_div]
  · have : aux_decl_185 M (-n, fun i => M * m i) = -(x, fun i => -(m i : ℝ)) := by
      ext i <;> simp [aux_decl_185, aux_sym_1429, x] <;> field_simp
    obtain ⟨E, hE⟩ := h.aux_sym_5808.complex_eq_lem_496
    rw [this, ← hE, map_neg, add_neg_cancel_right]

theorem aux_exists_lem_389 (hM : M ≠ 0) (h₂ : Even M) (h : AuxNs628 Ω)
    {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen AuxNs57 Ω W) (z : Fin g → ℂ) :
    ∃ (s : AuxNs3304 g M) (w : Fin g → ℂ), s.AuxNs90 ∧ s.aux_sym_9908 (Ω, z) (W, w) := by
  have aux_sym_625 {Z : Matrix (Fin g) (Fin g) ℂ} (k : AuxNs628 Z) (w) :
    ∃ a, matrixComplexDef_131 Z a = w := by
    obtain ⟨E, hE⟩ := k.complex_eq_lem_496
    exact hE ▸ E.surjective w
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := AuxNs3304.aux_lem_9833 (g := g) (M := M)
    exact ⟨s, z, hs, 1, 1, one_ne_zero, one_ne_zero, 1, AuxNs6727.aux_sym_62, fun r => by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, w, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.matrix_complex_eq_lem_49
    obtain ⟨s, hs⟩ := T.aux_exists_lem_389 hM h₂
    have k (Z) (aux_sym_5944 : AuxNs628 Z) (a) :
      s.aux_sym_9908 (Z, matrixComplexDef_131 Z a) (f Z, matrixComplexDef_131 (f Z) (T.map a)) :=
      (hf Z aux_sym_5944).2.2.elim fun κ => hs _ _ κ a aux_sym_5944 (hf Z aux_sym_5944).1
    have mod : s.AuxNs90 := by
      constructor
      · rintro ⟨Z, v⟩ aux_sym_5944
        obtain ⟨a, rfl⟩ := aux_sym_625 (Z := Z) aux_sym_5944 v
        exact ⟨_, (hf Z aux_sym_5944).1, k Z aux_sym_5944 a⟩
      · rintro ⟨Z, v⟩ aux_sym_5944
        obtain ⟨a, rfl⟩ := aux_sym_625 (Z := Z) aux_sym_5944 v
        obtain ⟨Y, hY, rfl⟩ := (hf Z aux_sym_5944).2.1
        obtain ⟨a, rfl⟩ := T.map.surjective a
        exact ⟨_, hY, k Y hY a⟩
    obtain ⟨u, u₁, hu⟩ := r₁.aux_exists_lem_533 mod
    obtain ⟨a, rfl⟩ := aux_sym_625 (aux_lem_30932 c h) w
    exact ⟨u, _, u₁, hu _ _ _ r₂ (k _ (aux_lem_30932 c h) a)⟩

theorem aux_lem_27341 (hM : M ≠ 0) (h₂ : Even M) (h : AuxNs628 P.1) :
    ∃ (s : AuxNs3304 g M) (Q : matrixComplexDef_67 g), s.AuxNs90 ∧ AuxNs5380 M Q ∧
      s.aux_sym_9908 P Q := by
  obtain ⟨W, hW, c⟩ := aux_lem_15611 h
  obtain ⟨r, v, r₁, r₂⟩ := aux_exists_lem_389 hM h₂ h c P.2
  obtain ⟨l, w, red, rfl⟩ := hW.aux_lem_27341 hM v
  obtain ⟨s, hs⟩ := aux_lem_14754 (g := g) hM l
  have mod : s.AuxNs90 := by
    refine ⟨fun X hX => ⟨(X.1, X.2 - matrixComplexDef_131 X.1 (aux_decl_185 M l)), hX, ?_⟩,
      fun X hX => ⟨(X.1, X.2 + matrixComplexDef_131 X.1 (aux_decl_185 M l)), hX, hs X.1 X.2 hX⟩⟩
    simpa using hs X.1 (X.2 - matrixComplexDef_131 X.1 (aux_decl_185 M l)) hX
  obtain ⟨u, u₁, hu⟩ := r₁.aux_exists_lem_533 mod
  exact ⟨u, _, u₁, red, hu _ _ _ r₂ (hs W w hW.aux_sym_5808)⟩

end AuxNs4304

end
