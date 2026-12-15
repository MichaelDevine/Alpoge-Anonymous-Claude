import Proofs.PolynomialRings.CoreArithmeticNs4000CoreArithmeticEq
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs4000
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {Θ witt_fld : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}

def witt_subspace_eq_lem_2366 {a b : Type} (X : Matrix a b ℤ) : Matrix a b ℂ := X.map Int.cast
def CoreArithmeticNs918 {a b : Type} (X : Matrix a b ℂ) : Prop := ∀ i j, (X i j).im = 0
def IsMatrixMatrixMemPred {a b : Type} (N : ℕ) (X Y : Matrix a b ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (X - Y) i j
theorem core_arithmetic_mem_of_matrix_lem_18 {a b : Type} [Fintype b] (X : Matrix a b ℤ) {c : ℂ} {v : b → ℂ} (h : c • v ∈ complexAnalyticDef_22 b) : c • witt_subspace_eq_lem_2366 X *ᵥ v ∈ complexAnalyticDef_22 a := by
  obtain ⟨m, hm⟩ := h
  exact ⟨X *ᵥ m, by rw [← mulVec_smul, ← hm]; ext i; simp [witt_subspace_eq_lem_2366, mulVec, dotProduct, complex_analytic_eq_lem_268]⟩
theorem CoreArithmeticNs918.suppCoeffDef {a b : Type} [Fintype b] {X : Matrix a b ℂ} (h : CoreArithmeticNs918 X) {v : b → ℂ} (core_arithmetic_eq_lem_15176 : PolynomialRingsNs1248 v) : PolynomialRingsNs1248 (X *ᵥ v) :=
  fun i => by simp [mulVec, dotProduct, h i, core_arithmetic_eq_lem_15176 _]
theorem matrix_eq_lem_3004 {a b : Type} (X : Matrix a b ℤ) : CoreArithmeticNs918 (witt_subspace_eq_lem_2366 X) := fun _ _ => by simp [witt_subspace_eq_lem_2366]
theorem CoreArithmeticNs918.core_arithmetic_prop_lem_12 {a b : Type} {X Y : Matrix a b ℂ} (h : CoreArithmeticNs918 X) (h' : CoreArithmeticNs918 Y) : CoreArithmeticNs918 (X - Y) := fun i j => by simp [h i j, h' i j]
def CombinatoricsGraphNs392 (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ witt_fld : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (κ : ℂ) (v v' : Matrix ι ρ ℂ)
    (s s' : Matrix ρ ρ ℂ) (B : ℕ → Matrix ι ρ ℤ) (C : ℕ → Matrix ρ ρ ℤ) : Prop :=
  ∀ N K : ℕ, 0 < K → 2 * N ^ 2 ∣ K → ∀ m, (N : ℂ) • m ∈ complexAnalyticDef_22 ρ → PolynomialRingsRingNs Ω σ Θ witt_fld u N (v *ᵥ m) ((v' - witt_subspace_eq_lem_2366 (B K)) *ᵥ m)
    (κ * ex ((m ⬝ᵥ (s' - witt_subspace_eq_lem_2366 (C K)) *ᵥ m + artinGaloisDef_26 Ω (witt_subspace_eq_lem_2366 (B K) *ᵥ m) (v' *ᵥ m)) / 2) / σ (ex (m ⬝ᵥ s *ᵥ m / 2)))
theorem core_arithmetic_eq_of_matrix_lem_832 {S : Matrix ρ ρ ℂ} {K : ℕ} (hK : 0 < K) (h : ∀ m, (K : ℂ) • m ∈ complexAnalyticDef_22 ρ → ex (m ⬝ᵥ S *ᵥ m / 2) = 1)
    (i j : ρ) : ∃ z : ℤ, S i j + S j i = 2 * K * z := by
  have h0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have h1 : ∀ n : ρ → ℤ, ∃ z : ℤ, submoduleDef_248 n ⬝ᵥ S *ᵥ submoduleDef_248 n = 2 * K ^ 2 * z := fun n => by
    obtain ⟨z, hz⟩ := complex_analytic_eq_lem_138 (h ((K : ℂ)⁻¹ • submoduleDef_248 n) (by rw [smul_inv_smul₀ h0]; exact matrix_mem_lem_242 n))
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hz
    exact ⟨z, by field_simp at hz; linear_combination hz⟩
  have h2 : ∀ i : ρ, submoduleDef_248 (Pi.single i 1 : ρ → ℤ) = Pi.single i 1 := fun i => by ext; simp [complex_analytic_eq_lem_268, Pi.single_apply]
  obtain ⟨a, ha⟩ := h1 (Pi.single i 1)
  obtain ⟨b, hb⟩ := h1 (Pi.single j 1)
  obtain ⟨c, hc⟩ := h1 (Pi.single i 1 + Pi.single j 1)
  simp only [map_add, h2, mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single_one, one_mul,
    col_apply] at ha hb hc
  exact ⟨K * (c - a - b), by push_cast; linear_combination hc - ha - hb⟩
theorem core_arithmetic_eq_zero_of_matrix_lem_8 (F : PolynomialRingsNs232 Ω) (X : Matrix ι ρ ℤ) (m : ρ → ℂ) : m ⬝ᵥ witt_subspace_eq_lem_2366 (Xᵀ * Ω * X) *ᵥ m = 0 := by
  have : witt_subspace_eq_lem_2366 (Xᵀ * Ω * X) = (witt_subspace_eq_lem_2366 X)ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * witt_subspace_eq_lem_2366 X := by ext; simp [witt_subspace_eq_lem_2366, mul_apply, matrix_eq_lem_2764]
  rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose]; exact F.self _

theorem CoreArithmeticNs1928.lift (S : CoreArithmeticNs1928 Ω σ Θ witt_fld u κ) {v : Matrix ι ρ ℂ} (core_arithmetic_eq_lem_15176 : CoreArithmeticNs918 v) (s : Matrix ρ ρ ℂ) {L₀ : ℕ} (hL : 0 < L₀) :
    ∃ (v' : Matrix ι ρ ℂ) (s' : Matrix ρ ρ ℂ) (B : ℕ → Matrix ι ρ ℤ) (C : ℕ → Matrix ρ ρ ℤ), CoreArithmeticNs918 v' ∧ s'.IsSymm ∧
      B L₀ = 0 ∧ C L₀ = 0 ∧ (∀ N N', 0 < N' → N ∣ N' → IsMatrixMatrixMemPred N (B N) (B N') ∧ IsMatrixMatrixMemPred N (C N) (C N')) ∧
      (∀ N, 0 < N → C N - (C N)ᵀ = -((B N)ᵀ * Ω * B N)) ∧ CombinatoricsGraphNs392 Ω σ Θ witt_fld u κ v v' s s' B C := by
  obtain ⟨χ', J', D'⟩ := S.D'
  have : ∀ K j, ∃ w, PolynomialRingsNs1248 w ∧ ∀ hK : 0 < K, (v.col j, w) ∈ S.combinatorics_graph_eq_lem_20 hK := fun K j => by
    rcases K.eq_zero_or_pos with rfl | hK
    · exact ⟨0, fun _ => rfl, by simp⟩
    obtain ⟨w, c, a, b⟩ := S.polynomial_rings_exists_lem_618 hK (y := v.col j) fun i => core_arithmetic_eq_lem_15176 i j
    exact ⟨w, a, fun _ => ⟨fun i => core_arithmetic_eq_lem_15176 i j, a, c, b⟩⟩
  choose w wr hw using this
  let W : ℕ → Matrix ι ρ ℂ := fun K => (Matrix.of (w K))ᵀ
  have ArtinGaloisNs2734 : ∀ K, CoreArithmeticNs918 (W K) := fun K i j => wr K j i
  have CoreArithmeticNs1616 : ∀ K K', 0 < K' → K ∣ K' → ∃ Δ, W K = W K' + (2 * K : ℂ) • witt_subspace_eq_lem_2366 Δ := fun K K' h hd => by
    have hK := Nat.pos_of_dvd_of_pos hd h
    have : ∀ j, ∃ m, w K j = w K' j + (2 * K : ℂ) • submoduleDef_248 m := fun j => by
      obtain ⟨a, b, c, p⟩ := hw K j hK
      obtain ⟨-, b', c', p'⟩ := hw K' j h
      obtain ⟨_, ⟨m, rfl⟩, e, -⟩ := S.matrix_linear_eq_of_mvpoly_poly_lem_8 hK a b' b (p'.discr_finrank_dvd_lem S.h D' (by omega) (Nat.mul_dvd_mul_left 2 hd)) p
      exact ⟨m, e⟩
    choose m hm using this
    exact ⟨(Matrix.of m)ᵀ, by ext i j; exact congrFun (hm j) i⟩
  have CoreArithmeticNs3740 : ∀ K, ∃ X, 0 < K → W K = W L₀ - witt_subspace_eq_lem_2366 ((2 : ℤ) • X) := fun K => by
    rcases K.eq_zero_or_pos with rfl | hK
    · simp
    obtain ⟨a, ha⟩ := CoreArithmeticNs1616 K (K * L₀) (by positivity) (Dvd.intro _ rfl)
    obtain ⟨b, hb⟩ := CoreArithmeticNs1616 L₀ (K * L₀) (by positivity) (Dvd.intro_left _ rfl)
    exact ⟨(L₀ : ℤ) • b - (K : ℤ) • a, fun _ => by rw [ha, hb]; ext; simp [witt_subspace_eq_lem_2366, -zsmul_eq_mul]; ring⟩
  choose X hX using CoreArithmeticNs3740
  let Q : ℕ → ℕ → (ρ → ℂ) → ℂ → Prop := fun N K m e => PolynomialRingsRingNs Ω σ Θ witt_fld u (2 * N) (v *ᵥ m) (W K *ᵥ m)
    (κ * e * ex (-artinGaloisDef_26 Ω (W K *ᵥ m) (W L₀ *ᵥ m) / 2) / σ (ex (m ⬝ᵥ s *ᵥ m / 2)))
  have s0 : ∀ a, σ (ex a) ≠ 0 := fun a => (map_ne_zero σ).2 (torus_fourier_ne_zero_lem_4 a)
  have linear_recurrence_eq_lem_476 := S.v.1
  have CoreArithmeticNs1878 : ∀ N K : ℕ, 0 < N → 0 < K → N * N ∣ K → ∀ m, (N : ℂ) • m ∈ complexAnalyticDef_22 ρ → ∃ e, Q N K m e := by
    rintro N K hN hK hd m ⟨n, hn⟩
    have h0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have h1 : (v *ᵥ submoduleDef_248 n, W K *ᵥ submoduleDef_248 n) ∈ S.combinatorics_graph_eq_lem_20 hK := by
      convert (S.combinatorics_graph_eq_lem_20 hK).sum_mem fun j (_ : j ∈ Finset.univ) => (S.combinatorics_graph_eq_lem_20 hK).zsmul_mem (hw K j hK) (n j) using 1
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, mulVec, dotProduct, complex_analytic_eq_lem_268, W, mul_comm]
    obtain ⟨-, -, c, p⟩ := S.core_arithmetic_mem_lem_34 hN hK hd h1
    simp only [hn, mulVec_smul, inv_smul_smul₀ h0] at p
    refine ⟨c * σ (ex (m ⬝ᵥ s *ᵥ m / 2)) / κ / ex (-artinGaloisDef_26 Ω (W K *ᵥ m) (W L₀ *ᵥ m) / 2), ?_⟩
    convert p using 1
    have := s0 (m ⬝ᵥ s *ᵥ m / 2)
    have := torus_fourier_ne_zero_lem_4 (-(artinGaloisDef_26 Ω (W K *ᵥ m) (W L₀ *ᵥ m) / 2))
    field_simp
  have IsValProdExistsPred : ∀ {N K m e e'}, PolynomialRingsNs1248 m → Q N K m e → Q N K m e' → e ≠ 0 ∧ e = e' := fun {N K m e e'} hm p p' => by
    obtain ⟨a, b⟩ := p.const p' (S.F.matrix_linear_ne_zero_of_matrix_lem_2 N (core_arithmetic_eq_lem_15176.suppCoeffDef hm))
    exact ⟨fun h => a (by simp [h]), mul_left_cancel₀ linear_recurrence_eq_lem_476 (mul_right_cancel₀ (torus_fourier_ne_zero_lem_4 _) ((div_left_inj' (s0 _)).1 b))⟩
  have CoreArithmeticNs3668 : ∀ {N K N₁ K₁ : ℕ} {m e}, 0 < N₁ → 0 < K₁ → N ∣ N₁ → K ∣ K₁ → N * N ∣ K → (N : ℂ) • m ∈ complexAnalyticDef_22 ρ → Q N₁ K₁ m e →
      Q N K m e := by
    rintro N _ N₁ K₁ m e h1 h2 d1 d2 ⟨t, rfl⟩ hm p
    obtain ⟨Δ, hΔ⟩ := CoreArithmeticNs1616 _ _ h2 d2
    have hl := complex_analytic_mem_lem_140 t (core_arithmetic_mem_of_matrix_lem_18 Δ hm)
    obtain ⟨n, hn⟩ := complex_analytic_eq_of_matrix_lem_16 Ω hl (core_arithmetic_mem_of_matrix_lem_18 ((2 : ℤ) • X K₁) hm)
    have e1 : W (N * N * t) *ᵥ m = W K₁ *ᵥ m + (2 * N : ℂ) • (t : ℂ) • (N : ℂ) • witt_subspace_eq_lem_2366 Δ *ᵥ m := by
      rw [hΔ, add_mulVec, smul_mulVec, smul_smul, smul_smul]; congr 2; push_cast; ring
    have e2 : W L₀ *ᵥ m = W K₁ *ᵥ m + witt_subspace_eq_lem_2366 ((2 : ℤ) • X K₁) *ᵥ m := by rw [hX K₁ h2, ← add_mulVec, sub_add_cancel]
    have := (p.discr_finrank_dvd_lem S.h D' (by omega) (Nat.mul_dvd_mul_left 2 d1)).shift D' hl
    rw [div_mul_eq_mul_div, mul_assoc (κ * e), ← artin_galois_eq_lem_10166, complex_analytic_exists_lem_2 n (b := -artinGaloisDef_26 Ω (W (N * N * t) *ᵥ m) (W L₀ *ᵥ m) / 2) (by
      rw [e1, complex_analytic_eq_lem_564, complex_analytic_eq_lem_218 _ _ _ (2 * N), ← hn, complex_analytic_eq_zero_lem_10, e2, complex_analytic_eq_lem_866, complex_analytic_eq_lem_866]; ring), ← e1] at this
    exact this
  have CoreArithmeticNs1234 : ∀ {N K N' K' : ℕ} {m e}, 0 < N → 0 < K → 0 < N' → 0 < K' → N * N ∣ K → N' * N' ∣ K' → (N : ℂ) • m ∈ complexAnalyticDef_22 ρ →
      (N' : ℂ) • m ∈ complexAnalyticDef_22 ρ → Q N K m e → Q N' K' m e := fun {N K N' K' m e} a b c d f f' g g' p => by
    obtain ⟨e', p'⟩ := CoreArithmeticNs1878 (N * N') (K * K') (by positivity) (by positivity)
      (by rw [mul_mul_mul_comm]; exact Nat.mul_dvd_mul f f') m (complex_analytic_mem_lem_70 (Dvd.intro _ rfl) g)
    rw [(IsValProdExistsPred (ComplexAnalyticNs62.core_arithmetic_le_lem_14 ⟨N, a, g⟩) p (CoreArithmeticNs3668 (by positivity) (by positivity) (Dvd.intro _ rfl) (Dvd.intro _ rfl) f g p')).2]
    exact CoreArithmeticNs3668 (by positivity) (by positivity) (Dvd.intro_left _ rfl) (Dvd.intro_left _ rfl) f' g' p'
  have MatrixLinearNs2578 : ∀ N : ℕ, ∃ A : Matrix ρ ρ ℂ, A.IsSymm ∧ (0 < N → ∀ N' K' : ℕ, 0 < N' → 0 < K' → N' * N' ∣ K' → ∀ m,
      (N : ℂ) • m ∈ complexAnalyticDef_22 ρ → (N' : ℂ) • m ∈ complexAnalyticDef_22 ρ → Q N' K' m (ex (m ⬝ᵥ A *ᵥ m / 2))) := fun N => by
    rcases N.eq_zero_or_pos with rfl | hN
    · exact ⟨0, isSymm_zero, by simp⟩
    have h4 : 0 < 4 * N := by omega
    have h0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hz : ∀ n : ρ → ℤ, ((4 * N : ℕ) : ℂ) • ((4 * N : ℕ) : ℂ)⁻¹ • submoduleDef_248 n ∈ complexAnalyticDef_22 ρ := fun n => by
      rw [smul_inv_smul₀ (by exact_mod_cast h4.ne')]; exact matrix_mem_lem_242 n
    have hr := fun n => ComplexAnalyticNs62.core_arithmetic_le_lem_14 ⟨_, h4, hz n⟩
    choose f hf using fun n => CoreArithmeticNs1878 _ _ h4 (by positivity) dvd_rfl _ (hz n)
    obtain ⟨a, as, ha⟩ := convexMeasureDef_116 (f := f) (fun n => (IsValProdExistsPred (hr n) (hf n) (hf n)).1)
      (IsValProdExistsPred (hr 0) (hf 0) (by simpa [Q, complex_analytic_eq_zero_lem_70, torus_fourier_ne_zero_lem] using S.v.pm (Ω := Ω) (N := 2 * (4 * N)) (by omega))).2
      fun x y => by
        obtain ⟨c, d, p1, p2, e⟩ := S.matrix_linear_eq_of_matrix_lem_4 h4 (core_arithmetic_eq_lem_15176.suppCoeffDef (hr x)) (core_arithmetic_eq_lem_15176.suppCoeffDef (hr y)) ((ArtinGaloisNs2734 _).suppCoeffDef (hr x)) ((ArtinGaloisNs2734 _).suppCoeffDef (hr y))
          (hf x) (hf y)
        have witt_subspace_eq_lem_336 := hf (x + y)
        have core_arithmetic_exists_lem_182 := hf (x - y)
        have r1 := core_arithmetic_eq_lem_15176.suppCoeffDef (hr (x + y))
        have r2 := core_arithmetic_eq_lem_15176.suppCoeffDef (hr (x - y))
        simp only [Q, map_add, map_sub, smul_add, smul_sub] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 r1 r2
        rw [← mulVec_add, ← mulVec_add] at p1
        rw [← mulVec_sub, ← mulVec_sub] at p2
        rw [(p1.const witt_subspace_eq_lem_336 (S.F.matrix_linear_ne_zero_of_matrix_lem_2 _ r1)).2, (p2.const core_arithmetic_exists_lem_182 (S.F.matrix_linear_ne_zero_of_matrix_lem_2 _ r2)).2] at e
        generalize ((4 * N : ℕ) : ℂ)⁻¹ • submoduleDef_248 x = p at e
        generalize ((4 * N : ℕ) : ℂ)⁻¹ • submoduleDef_248 y = q at e
        generalize W (4 * N * (4 * N)) = Y at e
        have e1 : σ (ex ((p + q) ⬝ᵥ s *ᵥ (p + q) / 2)) * σ (ex ((p - q) ⬝ᵥ s *ᵥ (p - q) / 2)) =
            σ (ex (p ⬝ᵥ s *ᵥ p / 2)) ^ 2 * σ (ex (q ⬝ᵥ s *ᵥ q / 2)) ^ 2 := by
          simp only [sq, ← map_mul, ← artin_galois_eq_lem_10166, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
            dotProduct_sub]
          congr 2; ring
        have e2 : ex (-artinGaloisDef_26 Ω (Y *ᵥ (p + q)) (W L₀ *ᵥ (p + q)) / 2) * ex (-artinGaloisDef_26 Ω (Y *ᵥ (p - q)) (W L₀ *ᵥ (p - q)) / 2) =
            ex (-artinGaloisDef_26 Ω (Y *ᵥ p) (W L₀ *ᵥ p) / 2) ^ 2 * ex (-artinGaloisDef_26 Ω (Y *ᵥ q) (W L₀ *ᵥ q) / 2) ^ 2 := by
          simp only [sq, ← artin_galois_eq_lem_10166, artinGaloisDef_26, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
            dotProduct_sub]
          congr 1; ring
        rw [div_mul_div_comm, e1, mul_mul_mul_comm, e2] at e
        have := s0 (p ⬝ᵥ s *ᵥ p / 2)
        have := s0 (q ⬝ᵥ s *ᵥ q / 2)
        have := torus_fourier_ne_zero_lem_4 (-(artinGaloisDef_26 Ω (Y *ᵥ p) (W L₀ *ᵥ p) / 2))
        have := torus_fourier_ne_zero_lem_4 (-(artinGaloisDef_26 Ω (Y *ᵥ q) (W L₀ *ᵥ q) / 2))
        field_simp at e
        linear_combination e
    refine ⟨(2 * N ^ 2 : ℂ) • a, as.smul _, fun _ N' K' c d f' m ⟨n, hn⟩ g' => ?_⟩
    have e : ((4 * N : ℕ) : ℂ)⁻¹ • submoduleDef_248 ((4 : ℤ) • n) = m := by
      rw [matrix_eq_lem_2930, hn, smul_smul, smul_smul]; convert one_smul ℂ m; push_cast; field_simp
    have p := hf ((4 : ℤ) • n)
    rw [e, ha, hn] at p
    convert CoreArithmeticNs1234 h4 (by positivity) c d dvd_rfl f' (e ▸ hz _) g' p using 2
    simp only [smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  choose A As hA using MatrixLinearNs2578
  have A1 : ∀ K K', 0 < K' → K ∣ K' → ∀ i j, ∃ z : ℤ, A K i j - A K' i j = K * z := fun K K' h hd i j => by
    have hK := Nat.pos_of_dvd_of_pos hd h
    obtain ⟨z, hz⟩ := core_arithmetic_eq_of_matrix_lem_832 (S := A K - A K') hK (fun m hm => by
      have := (IsValProdExistsPred (ComplexAnalyticNs62.core_arithmetic_le_lem_14 ⟨K, hK, hm⟩) (hA K hK K _ hK (by positivity) dvd_rfl m hm hm)
        (hA K' h K _ hK (by positivity) dvd_rfl m (complex_analytic_mem_lem_70 hd hm) hm)).2
      refine mul_right_cancel₀ (torus_fourier_ne_zero_lem_4 (m ⬝ᵥ A K' *ᵥ m / 2)) ?_
      rw [← artin_galois_eq_lem_10166, one_mul, ← this, sub_mulVec, dotProduct_sub]; congr 1; ring) i j
    simp only [Matrix.sub_apply, (As K).apply i j, (As K').apply i j] at hz
    exact ⟨z, by linear_combination hz / 2⟩
  have A2 : ∀ K i j, ∃ z : ℤ, 0 < K → A L₀ i j - A K i j = z := fun K i j => by
    rcases K.eq_zero_or_pos with rfl | hK
    · simp
    obtain ⟨a, ha⟩ := A1 K (K * L₀) (by positivity) (Dvd.intro _ rfl) i j
    obtain ⟨b, hb⟩ := A1 L₀ (K * L₀) (by positivity) (Dvd.intro_left _ rfl) i j
    exact ⟨L₀ * b - K * a, fun _ => by push_cast; linear_combination hb - ha⟩
  choose T hT using A2
  have MatrixLinearNs766 : X L₀ = 0 := by
    ext i j; simpa [witt_subspace_eq_lem_2366, -zsmul_eq_mul] using congrFun (congrFun (sub_eq_self.1 (hX L₀ hL).symm) i) j
  refine ⟨W L₀, A L₀, fun K => (2 : ℤ) • X K, fun K => Matrix.of (T K) - (2 : ℤ) • ((X K)ᵀ * Ω * X K), ArtinGaloisNs2734 _, As _,
    by simp [MatrixLinearNs766], ?_, fun N N' h hd => ?_, fun N hN => ?_, fun N K hK hd m hm => ?_⟩
  · ext i j; have := hT L₀ i j hL; simpa [MatrixLinearNs766] using this.symm
  · have hN := Nat.pos_of_dvd_of_pos hd h
    obtain ⟨Δ, e⟩ := CoreArithmeticNs1616 N N' h hd
    have e1 : X N' = X N + (N : ℤ) • Δ := by
      ext i j
      have := congrFun (congrFun e i) j
      rw [hX N hN, hX N' h] at this
      simp only [witt_subspace_eq_lem_2366, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul] at this ⊢
      refine Int.cast_injective (α := ℂ) ?_
      push_cast at this ⊢; linear_combination this / 2
    refine ⟨fun i j => ⟨-2 * Δ i j, by simp [e1, -zsmul_eq_mul]; ring⟩, fun i j => ?_⟩
    obtain ⟨z, hz⟩ := A1 N N' h hd i j
    have e2 : T N i j - T N' i j = N * -z := Int.cast_injective (α := ℂ) (by
      push_cast; linear_combination hT N' i j h - hT N i j hN - hz)
    refine ⟨-z + 2 * (Δᵀ * Ω * X N + (X N)ᵀ * Ω * Δ + (N : ℤ) • (Δᵀ * Ω * Δ)) i j, ?_⟩
    simp only [e1, transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul]
    linear_combination e2
  · have e1 : (Matrix.of (T N))ᵀ = Matrix.of (T N) := by
      ext i j
      exact Int.cast_injective (α := ℂ) ((hT N j i hN).symm.trans (by rw [(As _).apply i j, (As N).apply i j]; exact hT N i j hN))
    simp only [transpose_sub, e1, transpose_smul, transpose_mul, transpose_transpose, D'.form.mvpolyPolySumDef_28, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    module
  · have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hd; omega)
    have d : N * N ∣ K := Dvd.dvd.trans ⟨2, by ring⟩ hd
    have p := (hA K hK N K hN hK d m (complex_analytic_mem_lem_70 ((Dvd.intro _ rfl).trans d) hm) hm).discr_finrank_dvd_lem S.h D' (by omega)
      (Dvd.intro_left 2 rfl)
    have e : A L₀ - witt_subspace_eq_lem_2366 (Matrix.of (T K) - (2 : ℤ) • ((X K)ᵀ * Ω * X K)) = A K + (2 : ℂ) • witt_subspace_eq_lem_2366 ((X K)ᵀ * Ω * X K) := by
      ext i j
      simp only [witt_subspace_eq_lem_2366, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul, of_apply]
      push_cast; linear_combination hT K i j hK
    rw [mul_assoc, ← artin_galois_eq_lem_10166, hX K hK] at p
    convert p using 4
    rw [e, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, core_arithmetic_eq_zero_of_matrix_lem_8 D'.form, sub_mulVec, artinGaloisDef_26, artinGaloisDef_26, sub_dotProduct,
      ← artinGaloisDef_26, ← artinGaloisDef_26, D'.form.self]
    simp only [smul_zero]; ring

end MatrixLinearNs2372.CoreArithmeticNs4000
