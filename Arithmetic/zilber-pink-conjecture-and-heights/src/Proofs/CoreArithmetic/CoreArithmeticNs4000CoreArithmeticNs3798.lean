import Proofs.CoreArithmetic.CoreArithmeticNs4000CoreArithmetic2008
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs4000
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}

def CoreArithmeticNs3798 {a b : Type} (X : ℕ → Matrix a b ℂ) : Prop :=
  ∀ N : ℕ, 0 < N → ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K, 0 < K → K₀ ∣ K → ∃ Z, X K = (N : ℂ) • witt_subspace_eq_lem_2366 Z
def AbelianHeightsNs314 {a b : Type} (X : ℕ → Matrix a b ℂ) : Prop := ∃ D : ℕ, 0 < D ∧ ∀ K, ∃ Z, (D : ℂ) • X K = witt_subspace_eq_lem_2366 Z
section
variable {a b c : Type} {X X' : ℕ → Matrix a b ℂ} {Y : ℕ → Matrix b c ℂ}
theorem matrix_eq_lem_1928 (A B : Matrix a b ℤ) : witt_subspace_eq_lem_2366 (A + B) = witt_subspace_eq_lem_2366 A + witt_subspace_eq_lem_2366 B := by ext; simp [witt_subspace_eq_lem_2366]
theorem matrix_eq_lem_290 (A B : Matrix a b ℤ) : witt_subspace_eq_lem_2366 (A - B) = witt_subspace_eq_lem_2366 A - witt_subspace_eq_lem_2366 B := by ext; simp [witt_subspace_eq_lem_2366]
theorem matrix_eq_lem_1700 (A : Matrix a b ℤ) : witt_subspace_eq_lem_2366 (-A) = -witt_subspace_eq_lem_2366 A := by ext; simp [witt_subspace_eq_lem_2366]
theorem matrix_eq_lem_602 (n : ℤ) (A : Matrix a b ℤ) : witt_subspace_eq_lem_2366 (n • A) = (n : ℂ) • witt_subspace_eq_lem_2366 A := by ext; simp [witt_subspace_eq_lem_2366, -zsmul_eq_mul]
theorem matrix_mem_lem_22 [Fintype b] (A : Matrix a b ℤ) (B : Matrix b c ℤ) : witt_subspace_eq_lem_2366 (A * B) = witt_subspace_eq_lem_2366 A * witt_subspace_eq_lem_2366 B := by ext; simp [witt_subspace_eq_lem_2366, mul_apply]
theorem core_arithmetic_lt_of_matrix_lem_4 (A : Matrix a b ℤ) : witt_subspace_eq_lem_2366 Aᵀ = (witt_subspace_eq_lem_2366 A)ᵀ := rfl
theorem CoreArithmeticNs3798.congr (h : CoreArithmeticNs3798 X) (e : ∀ K, 0 < K → X' K = X K) : CoreArithmeticNs3798 X' := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN; ⟨K₀, h0, fun K p q => e K p ▸ h K p q⟩
theorem CoreArithmeticNs3798.add (h : CoreArithmeticNs3798 X) (h' : CoreArithmeticNs3798 X') : CoreArithmeticNs3798 fun K => X K + X' K := fun N hN => by
  obtain ⟨K₀, h0, h⟩ := h N hN
  obtain ⟨K₁, h1, h'⟩ := h' N hN
  refine ⟨K₀ * K₁, by positivity, fun K p q => ?_⟩
  obtain ⟨Z, e⟩ := h K p ((Dvd.intro _ rfl).trans q)
  obtain ⟨Z', e'⟩ := h' K p ((Dvd.intro_left _ rfl).trans q)
  exact ⟨Z + Z', by rw [matrix_eq_lem_1928, smul_add, ← e, ← e']⟩
theorem CoreArithmeticNs3798.mvpoly_poly_eq_lem_14 (h : CoreArithmeticNs3798 X) : CoreArithmeticNs3798 fun K => -X K := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN
  ⟨K₀, h0, fun K p q => let ⟨Z, e⟩ := h K p q; ⟨-Z, by rw [matrix_eq_lem_1700, smul_neg, ← e]⟩⟩
theorem CoreArithmeticNs3798.core_arithmetic_prop_lem_12 (h : CoreArithmeticNs3798 X) (h' : CoreArithmeticNs3798 X') : CoreArithmeticNs3798 fun K => X K - X' K := (h.add h'.mvpoly_poly_eq_lem_14).congr fun _ _ => sub_eq_add_neg _ _
theorem CoreArithmeticNs3798.matrix_linear_le_lem_2338 {a' b' : Type} (h : CoreArithmeticNs3798 X) (f : a' → b' → a) (f' : a' → b' → b) :
    CoreArithmeticNs3798 fun K => Matrix.of fun i j => X K (f i j) (f' i j) := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN
  ⟨K₀, h0, fun K p q => let ⟨Z, e⟩ := h K p q; ⟨Matrix.of fun i j => Z (f i j) (f' i j), by simp only [e]; rfl⟩⟩
theorem CoreArithmeticNs3798.T (h : CoreArithmeticNs3798 X) : CoreArithmeticNs3798 fun K => (X K)ᵀ := h.matrix_linear_le_lem_2338 (fun _ j => j) fun i _ => i
theorem CoreArithmeticNs3798.core_arithmetic_eq_lem_300 (h : CoreArithmeticNs3798 X) {D : ℕ} (hD : 0 < D) : CoreArithmeticNs3798 fun K => (D : ℂ)⁻¹ • X K := fun N hN => by
  obtain ⟨K₀, h0, h⟩ := h (D * N) (by positivity)
  refine ⟨K₀, h0, fun K p q => (h K p q).imp fun Z e => ?_⟩
  beta_reduce
  rw [e, Nat.cast_mul, mul_smul, inv_smul_smul₀ (by exact_mod_cast hD.ne')]
theorem CoreArithmeticNs3798.mul [Fintype b] (h : CoreArithmeticNs3798 X) (h' : AbelianHeightsNs314 Y) : CoreArithmeticNs3798 fun K => X K * Y K := fun N hN => by
  obtain ⟨D, hD, h'⟩ := h'
  obtain ⟨K₀, h0, h⟩ := h (N * D) (by positivity)
  refine ⟨K₀, h0, fun K p q => ?_⟩
  obtain ⟨Z, e⟩ := h K p q
  obtain ⟨Z', e'⟩ := h' K
  exact ⟨Z * Z', by simp only [e, matrix_mem_lem_22, ← e', Matrix.smul_mul, Matrix.mul_smul, Nat.cast_mul, mul_smul]⟩
theorem AbelianHeightsNs314.matrix_linear_le_lem_2338 {a' b' : Type} (h : AbelianHeightsNs314 X) (f : a' → b' → a) (f' : a' → b' → b) :
    AbelianHeightsNs314 fun K => Matrix.of fun i j => X K (f i j) (f' i j) :=
  let ⟨D, h0, h⟩ := h
  ⟨D, h0, fun K => let ⟨Z, e⟩ := h K; ⟨Matrix.of fun i j => Z (f i j) (f' i j), by
    ext i j; exact congrFun (congrFun e _) _⟩⟩
theorem AbelianHeightsNs314.T (h : AbelianHeightsNs314 X) : AbelianHeightsNs314 fun K => (X K)ᵀ := h.matrix_linear_le_lem_2338 (fun _ j => j) fun i _ => i
theorem AbelianHeightsNs314.submodule_mem_of_ideal_lem_20 [Fintype b] (h : AbelianHeightsNs314 X) (h' : CoreArithmeticNs3798 Y) : CoreArithmeticNs3798 fun K => X K * Y K :=
  (h'.T.mul h.T).T.congr fun K _ => by simp
theorem core_arithmetic_eq_of_matrix_lem_532 (Z : ℕ → Matrix a b ℤ) : AbelianHeightsNs314 fun K => witt_subspace_eq_lem_2366 (Z K) := ⟨1, one_pos, fun K => ⟨Z K, by simp⟩⟩
theorem AbelianHeightsNs314.add (h : AbelianHeightsNs314 X) (h' : AbelianHeightsNs314 X') : AbelianHeightsNs314 fun K => X K + X' K := by
  obtain ⟨D, h0, h⟩ := h
  obtain ⟨D', h1, h'⟩ := h'
  refine ⟨D * D', by positivity, fun K => ?_⟩
  obtain ⟨Z, e⟩ := h K
  obtain ⟨Z', e'⟩ := h' K
  exact ⟨(D' : ℤ) • Z + (D : ℤ) • Z', by rw [matrix_eq_lem_1928, matrix_eq_lem_602, matrix_eq_lem_602, ← e, ← e']; push_cast; module⟩
theorem AbelianHeightsNs314.combinatorics_graph_prop_lem (h : AbelianHeightsNs314 X) (k : ℕ → ℤ) : AbelianHeightsNs314 fun K => (k K : ℂ) • X K :=
  let ⟨D, h0, h⟩ := h
  ⟨D, h0, fun K => let ⟨Z, e⟩ := h K; ⟨k K • Z, by rw [matrix_eq_lem_602, ← e, smul_comm]⟩⟩
theorem AbelianHeightsNs314.mvpoly_poly_eq_lem_14 (h : AbelianHeightsNs314 X) : AbelianHeightsNs314 fun K => -X K := by simpa using h.combinatorics_graph_prop_lem fun _ => -1
theorem AbelianHeightsNs314.core_arithmetic_prop_lem_12 (h : AbelianHeightsNs314 X) (h' : AbelianHeightsNs314 X') : AbelianHeightsNs314 fun K => X K - X' K := by simpa only [sub_eq_add_neg] using h.add h'.mvpoly_poly_eq_lem_14
theorem AbelianHeightsNs314.core_arithmetic_eq_lem_300 (h : AbelianHeightsNs314 X) {E : ℕ} (hE : 0 < E) : AbelianHeightsNs314 fun K => (E : ℂ)⁻¹ • X K :=
  let ⟨D, h0, h⟩ := h
  ⟨D * E, by positivity, fun K => (h K).imp fun Z e => by
    rw [Nat.cast_mul, mul_smul, smul_inv_smul₀ (by exact_mod_cast hE.ne'), e]⟩
theorem AbelianHeightsNs314.mul [Fintype b] (h : AbelianHeightsNs314 X) (h' : AbelianHeightsNs314 Y) : AbelianHeightsNs314 fun K => X K * Y K := by
  obtain ⟨D, h0, h⟩ := h
  obtain ⟨D', h1, h'⟩ := h'
  refine ⟨D * D', by positivity, fun K => ?_⟩
  obtain ⟨Z, e⟩ := h K
  obtain ⟨Z', e'⟩ := h' K
  exact ⟨Z * Z', by simp only [matrix_mem_lem_22, ← e, ← e', Matrix.smul_mul, Matrix.mul_smul, Nat.cast_mul, smul_smul, mul_comm]⟩
theorem core_arithmetic_eq_of_matrix_lem_526 {A : Matrix a b ℂ} (h : CoreArithmeticNs3798 fun K => A - X K) (h' : AbelianHeightsNs314 X) : AbelianHeightsNs314 fun _ => A := by
  obtain ⟨K, h0, h⟩ := h 1 one_pos
  obtain ⟨Z, e⟩ := h K h0 dvd_rfl
  obtain ⟨D, hD, h⟩ := h'.add (core_arithmetic_eq_of_matrix_lem_532 fun _ => Z)
  refine ⟨D, hD, fun _ => (h K).imp fun Z' e' => ?_⟩
  rw [← e', show A = X K + witt_subspace_eq_lem_2366 Z by simpa [sub_eq_iff_eq_add'] using e]
theorem witt_subspace_exists_lem_34 {A B : ℕ → Matrix a b ℤ} (h : ∀ K, 0 < K → IsMatrixMatrixMemPred K (A K) (B K)) : CoreArithmeticNs3798 fun K => witt_subspace_eq_lem_2366 (A K) - witt_subspace_eq_lem_2366 (B K) :=
  fun N hN => ⟨N, hN, fun K p q => by
    choose Z IsConvexMeasureExistsPred82 using fun i j => (Int.natCast_dvd_natCast.2 q).trans (h K p i j)
    exact ⟨Matrix.of Z, by beta_reduce; rw [← matrix_eq_lem_290]; ext i j; simp [witt_subspace_eq_lem_2366, IsConvexMeasureExistsPred82, -Matrix.sub_apply]⟩⟩
theorem core_arithmetic_eq_of_matrix_lem_762 {A B Z : Matrix a b ℤ} {N : ℕ} (h : witt_subspace_eq_lem_2366 A - witt_subspace_eq_lem_2366 B = (N : ℂ) • witt_subspace_eq_lem_2366 Z) : IsMatrixMatrixMemPred N A B := fun i j =>
  ⟨Z i j, Int.cast_injective (α := ℂ) (by simpa [witt_subspace_eq_lem_2366] using congrFun (congrFun h i) j)⟩
theorem CoreArithmeticNs3798.mvpoly_poly_eq_lem_20 {A : Matrix a b ℂ} (h : CoreArithmeticNs3798 fun _ => A) : A = 0 := by
  obtain ⟨K, h0, h1⟩ := h 1 one_pos
  obtain ⟨Z, rfl⟩ := h1 K h0 dvd_rfl
  ext i j
  have : Z i j = 0 := matrix_eq_zero_lem_14 fun N hN => by
    obtain ⟨K, h0, h1⟩ := h N hN
    obtain ⟨Z', e⟩ := h1 K h0 dvd_rfl
    exact ⟨Z' i j, Int.cast_injective (α := ℂ) (by simpa [witt_subspace_eq_lem_2366] using congrFun (congrFun e i) j)⟩
  simp [witt_subspace_eq_lem_2366, this]
end

def TensorLiouvilleNs176 (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ witt_fld : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) : Prop :=
  ∀ (N : ℕ) (y p q : ι → ℂ) (a b : ℂ), 0 < N → PolynomialRingsNs1248 y → PolynomialRingsNs1248 p → PolynomialRingsNs1248 q → PolynomialRingsRingNs Ω σ Θ witt_fld u (2 * N) y p a →
    PolynomialRingsRingNs Ω σ Θ witt_fld u (2 * N) y q b → ∃ v ∈ complexAnalyticDef_22 ι, q = p + (2 * N : ℂ) • v ∧ b = a * ex (-(N * artinGaloisDef_26 Ω v p))
omit [DecidableEq ρ] in
theorem matrix_eq_lem_730 (p q : Matrix ι ρ ℂ) (m : ρ → ℂ) : m ⬝ᵥ (pᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * q) *ᵥ m = artinGaloisDef_26 Ω (p *ᵥ m) (q *ᵥ m) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose, artinGaloisDef_26]
theorem norm_le_lem_310 {χ₁ χ₂ h_step_hyp_27192 h_step_hyp_37410 : (ι → ℤ) → ℂ} {J₁ J₂ J₁' h_matrix_hyp_26 : Matrix ι ι ℝ} {h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_2392 h_step_hyp_3756 : (ι → ℂ) → ℂ}
    {u₁ tensorLiouvilleDef_56 : ℕ → Matrix ι ι ℤ} (D₁ : SchemesCurvesNs262 Ω χ₁ J₁ h_step_hyp_44734) (D₂ : SchemesCurvesNs262 Ω χ₂ J₂ h_step_hyp_59700) (D₁' : SchemesCurvesNs262 Ω h_step_hyp_27192 J₁' h_step_hyp_2392)
    (D₂' : SchemesCurvesNs262 Ω h_step_hyp_37410 h_matrix_hyp_26 h_step_hyp_3756) (h₁ : MatrixLinearNs1674 Ω σ h_step_hyp_44734 h_step_hyp_2392 u₁) (h₂ : MatrixLinearNs1674 Ω σ h_step_hyp_59700 h_step_hyp_3756 tensorLiouvilleDef_56) {κ₁ κ₂ : ℂ}
    (v₁ : Val σ h_step_hyp_44734 h_step_hyp_2392 u₁ κ₁) (v₂ : Val σ h_step_hyp_59700 h_step_hyp_3756 tensorLiouvilleDef_56 κ₂) (cont_eq_zero_lem : TensorLiouvilleNs176 Ω σ h_step_hyp_59700 h_step_hyp_3756 tensorLiouvilleDef_56) {A A' : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D)
    (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (matrix_eq_zero_lem_168 : artin_galois_iff_lem_86 A * J₁ = J₂ * artin_galois_iff_lem_86 A) (hB : A'ᵀ * Ω * A' = ((D : ℤ) ^ 2) • Ω)
    (link : ∀ N, 0 < N → MatrixLinearNs774 N (tensorLiouvilleDef_56 N * A) (A' * u₁ N)) {v v' w w' b : Matrix ι ρ ℂ} {s s' t t' c : Matrix ρ ρ ℂ}
    {γ β : Matrix ι ι ℂ} (hγ : γ = (D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A) (hβ : β = (D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A') (h_step_hyp_12536 : CoreArithmeticNs918 v') (h_step_hyp_17708 : CoreArithmeticNs918 w) (core_arithmetic_iff_lem_702 : CoreArithmeticNs918 w')
    (hb : AbelianHeightsNs314 fun _ => b) (hc : AbelianHeightsNs314 fun _ => c) (hw : w = γ * v + b)
    (ht : ∀ m, m ⬝ᵥ t *ᵥ m = m ⬝ᵥ (s + c - bᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * (γ * v)) *ᵥ m) {k : ℕ → ℤ}
    (hk : ∀ K : ℕ, 0 < K → σ (ex (1 / K)) = ex (k K / K)) {B B' : ℕ → Matrix ι ρ ℤ} {C C' : ℕ → Matrix ρ ρ ℤ}
    (l₁ : CombinatoricsGraphNs392 Ω σ h_step_hyp_44734 h_step_hyp_2392 u₁ κ₁ v v' s s' B C) (l₂ : CombinatoricsGraphNs392 Ω σ h_step_hyp_59700 h_step_hyp_3756 tensorLiouvilleDef_56 κ₂ w w' t t' B' C') {Δ : ℕ → Matrix ρ ρ ℂ}
    (hΔ : ∀ K, Δ K = t' - s' + (w' - β * v')ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * (β * (v' - witt_subspace_eq_lem_2366 (B K))) + witt_subspace_eq_lem_2366 (C K) +
      (witt_subspace_eq_lem_2366 (B' K))ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * (polynomial_rings_eq_of_matrix_lem_166 (tensorLiouvilleDef_56 K) * b) - (k K : ℂ) • c - witt_subspace_eq_lem_2366 (C' K)) :
    (CoreArithmeticNs3798 fun K => w' - β * v' - (witt_subspace_eq_lem_2366 (B' K) + polynomial_rings_eq_of_matrix_lem_166 (tensorLiouvilleDef_56 K) * b - β * witt_subspace_eq_lem_2366 (B K))) ∧ CoreArithmeticNs3798 fun K => Δ K + (Δ K)ᵀ := by
  obtain ⟨N₀, h0, H⟩ := matrix_linear_prop_of_prime_lem_12 D₁ D₂ D₁' D₂' h₁ h₂ v₁ v₂ hD hA matrix_eq_zero_lem_168 hB link
  obtain ⟨d, hd, hb⟩ := hb
  obtain ⟨d', hd', hc⟩ := hc
  obtain ⟨b₀, hb⟩ := hb 0
  obtain ⟨c₀, hc⟩ := hc 0
  have F := D₁.form
  have sβ := linear_recurrence_eq_of_matrix_lem_2 hD hB
  rw [← hβ] at sβ
  have rβ : CoreArithmeticNs918 β := fun i j => by simp [hβ, matrix_eq_lem_2764]
  have main : ∀ N K : ℕ, 0 < N → 0 < K → 2 * (2 * (N * (d * d')) * N₀) ^ 2 ∣ K → ∀ m, (N : ℂ) • m ∈ complexAnalyticDef_22 ρ →
      (∃ l ∈ complexAnalyticDef_22 ι, (w' - β * v' - (witt_subspace_eq_lem_2366 (B' K) + polynomial_rings_eq_of_matrix_lem_166 (tensorLiouvilleDef_56 K) * b - β * witt_subspace_eq_lem_2366 (B K))) *ᵥ m = (N : ℂ) • l) ∧
        ex (m ⬝ᵥ Δ K *ᵥ m / 2) = 1 := fun N K hN hK h_step_hyp_42908 m hm => by
    have z : ∀ {a : Type} (x : Matrix a ρ ℂ) (x₀) (e e' : ℕ), (e : ℂ) • x = witt_subspace_eq_lem_2366 x₀ →
        ((N * (e * e') : ℕ) : ℂ) • x *ᵥ m ∈ complexAnalyticDef_22 a := fun x x₀ e e' h => by
      have := complex_analytic_mem_lem_140 e' (core_arithmetic_mem_of_matrix_lem_18 x₀ hm)
      rw [← h, smul_mulVec, smul_smul, smul_smul] at this
      convert this using 2; push_cast; ring
    have surjDef_24 := z b b₀ d d' hb
    have zc := z c c₀ d' d hc
    rw [mul_comm d'] at zc
    have hM : 0 < N * (d * d') := by positivity
    have cont_eq_lem_108 : N ∣ N * (d * d') := Dvd.intro _ rfl
    generalize N * (d * d') = M at *
    replace hm := complex_analytic_mem_lem_70 cont_eq_lem_108 hm
    have d2 : 2 * (2 * M) ^ 2 ∣ K := (polynomial_rings_dvd_of_prime_lem_6 (Dvd.intro _ rfl)).trans h_step_hyp_42908
    have d1 : M ∣ 2 * M := Dvd.intro_left _ rfl
    have core_arithmetic_eq_lem_13686 := ComplexAnalyticNs62.core_arithmetic_le_lem_14 ⟨M, hM, hm⟩
    have p1 := (H (2 * M) _ _ _ (by omega) (l₁ _ K hK h_step_hyp_42908 m (complex_analytic_mem_lem_70 (d1.mul_right _) hm))).mvpoly_poly_eq_lem_4 h₂ F (by omega)
      (complex_analytic_mem_lem_70 d1 surjDef_24)
    obtain ⟨ν, hν, h_step_hyp_30360⟩ := (h₂.core_arithmetic_ne_zero_lem_468 _ _ hK d2).matrix_linear_exists_of_matrix_lem_40 (polynomial_rings_dvd_of_prime_lem_6 d1) surjDef_24
    have submoduleDef_176 := complex_analytic_mem_of_matrix_lem_2 (tensorLiouvilleDef_56 (2 * (2 * M) ^ 2)) surjDef_24
    rw [← smul_mulVec, ← smul_mulVec, ← hγ, ← hβ, mulVec_mulVec m γ, ← add_mulVec, ← hw] at p1
    obtain ⟨l, hl, e1, e2⟩ := cont_eq_zero_lem M _ _ _ _ _ hM (h_step_hyp_17708.suppCoeffDef core_arithmetic_eq_lem_13686) ((rβ.suppCoeffDef ((h_step_hyp_12536.core_arithmetic_prop_lem_12 (matrix_eq_lem_3004 _)).suppCoeffDef core_arithmetic_eq_lem_13686)).add (ComplexAnalyticNs62.core_arithmetic_le_lem_14 ⟨M, hM, submoduleDef_176⟩))
      ((core_arithmetic_iff_lem_702.core_arithmetic_prop_lem_12 (matrix_eq_lem_3004 _)).suppCoeffDef core_arithmetic_eq_lem_13686) p1 (l₂ _ K hK d2 m (complex_analytic_mem_lem_70 d1 hm))
    have h_step_hyp_57978 := core_arithmetic_mem_of_matrix_lem_18 (B' K) hm
    obtain ⟨n₁, h1⟩ := complex_analytic_eq_of_matrix_lem_16 Ω hl h_step_hyp_57978
    obtain ⟨n₂, h2⟩ := complex_analytic_eq_of_matrix_lem_16 Ω hl submoduleDef_176
    obtain ⟨n₃, h3⟩ := complex_analytic_eq_of_matrix_lem_16 Ω hν h_step_hyp_57978
    have s1 : σ (ex (m ⬝ᵥ t *ᵥ m / 2)) = σ (ex (m ⬝ᵥ s *ᵥ m / 2)) * ex (k K * (m ⬝ᵥ c *ᵥ m) / 2) *
        σ (ex (-artinGaloisDef_26 Ω (b *ᵥ m) ((γ * v) *ᵥ m) / 2)) := by
      rw [← core_arithmetic_eq_lem_1150 hK ((polynomial_rings_dvd_of_prime_lem_6 d1).trans d2) (hk K hK) hm zc, ← map_mul, ← map_mul, ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166, ht, sub_mulVec,
        add_mulVec, dotProduct_sub, dotProduct_add, matrix_eq_lem_730]
      congr 2; ring
    have alg : ∀ {E E' G H I a a' : ℂ}, a ≠ 0 → a' ≠ 0 →
        κ₂ * ex E / (a * ex I * a') = κ₁ * ex E' / a * κ₂ / κ₁ * ex G / a' * ex H → ex E = ex (E' + G + H + I) :=
      fun {E E' G H I a a'} p q h => by
        have := torus_fourier_ne_zero_lem_4 I
        have := v₁.1
        have := v₂.1
        simp only [artin_galois_eq_lem_10166]; field_simp at h; linear_combination h
    rw [s1] at e2
    obtain ⟨n, hn⟩ := complex_analytic_eq_lem_660 (alg ((map_ne_zero σ).2 (torus_fourier_ne_zero_lem_4 _)) ((map_ne_zero σ).2 (torus_fourier_ne_zero_lem_4 _)) e2)
    have matrix_linear_le_lem_2040 : artinGaloisDef_26 Ω (witt_subspace_eq_lem_2366 (B K) *ᵥ m) (v' *ᵥ m) = artinGaloisDef_26 Ω (β *ᵥ witt_subspace_eq_lem_2366 (B K) *ᵥ m) (β *ᵥ v' *ᵥ m) := by rw [matrix_exists_lem_178, sβ, artinGaloisDef_26]
    rw [matrix_linear_le_lem_2040] at hn
    simp only [hΔ, add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, matrix_eq_lem_730] at hn e1 ⊢
    simp only [← mulVec_mulVec, sub_mulVec, mulVec_sub] at hn e1 ⊢
    rw [sub_eq_iff_eq_add.1 e1] at hn ⊢
    rw [h_step_hyp_30360] at hn h2 ⊢
    generalize β *ᵥ v' *ᵥ m = V at *
    generalize β *ᵥ witt_subspace_eq_lem_2366 (B K) *ᵥ m = X at *
    generalize witt_subspace_eq_lem_2366 (B' K) *ᵥ m = Y at *
    generalize polynomial_rings_eq_of_matrix_lem_166 (tensorLiouvilleDef_56 K) *ᵥ b *ᵥ m = Z at *
    obtain ⟨e, rfl⟩ := cont_eq_lem_108
    refine ⟨⟨_, complex_analytic_mem_lem_140 (2 * e) (add_mem hl hν), by push_cast; module⟩, (complex_analytic_exists_lem_2 (n + n₁ - n₂ + n₃) ?_).trans torus_fourier_ne_zero_lem⟩
    have c1 := F.matrix_linear_mem_lem_14 Y l
    have c2 := F.matrix_linear_mem_lem_14 Y ν
    have matrix_linear_eq_lem_12938 := F.self Y
    have combinatoricsGraphDef_634 := F.self X
    simp only [artinGaloisDef_26, mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at hn h1 h2 h3 c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 ⊢
    push_cast at hn h1 h2 h3 ⊢
    linear_combination hn + h1 - h2 + h3 - N * e * c1 - N * e * c2 - matrix_linear_eq_lem_12938 / 2 + combinatoricsGraphDef_634 / 2
  refine ⟨fun N hN => ⟨2 * (2 * (N * (d * d')) * N₀) ^ 2, by positivity, fun K hK hd => ?_⟩,
    fun N hN => ⟨2 * (2 * (N * (d * d')) * N₀) ^ 2, by positivity, fun K hK hd => ?_⟩⟩
  · choose l hl e using fun j => (main N K hN hK hd _ (complex_analytic_mem_lem_140 N (matrix_mem_lem_242 (Pi.single j 1)))).1
    choose z hz using hl
    refine ⟨(Matrix.of z)ᵀ, ?_⟩
    ext i j
    have := congrFun (e j) i
    rw [← hz] at this
    simpa [mulVec, dotProduct, complex_analytic_eq_lem_268, Pi.single_apply, witt_subspace_eq_lem_2366] using this
  · choose z hz using core_arithmetic_eq_of_matrix_lem_832 hN fun m hm => (main N K hN hK hd m hm).2
    exact ⟨(2 : ℤ) • Matrix.of z, by ext i j; simp [witt_subspace_eq_lem_2366, hz, -zsmul_eq_mul]; ring⟩

def ArtinGaloisNs2546 (Ω : Matrix ι ι ℤ) (γ : Matrix ι ι ℂ) (b : Matrix ι ρ ℂ) (c : Matrix ρ ρ ℂ) : LinearRecurrenceNs110 ι ρ ℂ :=
  CoreArithmeticNs626 γ b (-(bᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * γ)) 1 (c - (2 : ℂ)⁻¹ • (bᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * b))
omit [DecidableEq ι] in
theorem core_arithmetic_eq_of_matrix_lem_586 {R : Type} [CommRing R] (a a' : Matrix ι ι R) (b b' : Matrix ι ρ R) (q q' : Matrix ρ ι R) (k k' : R)
    (c c' : Matrix ρ ρ R) : CoreArithmeticNs626 a b q k c * CoreArithmeticNs626 a' b' q' k' c' =
      CoreArithmeticNs626 (a * a') (a * b' + b) (q * a' + k • q') (k * k') (q * b' + k • c' + c) := by
  ext (i | i | i) (j | j | j) <;> simp [CoreArithmeticNs626, mul_apply, one_apply, add_assoc]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem core_arithmetic_eq_of_matrix_lem_808 {a a' : ℕ → Matrix ι ι ℂ} {b b' : ℕ → Matrix ι ρ ℂ} {q q' : ℕ → Matrix ρ ι ℂ} {k : ℕ → ℂ}
    {c c' : ℕ → Matrix ρ ρ ℂ} (h1 : CoreArithmeticNs3798 fun K => a K - a' K) (h2 : CoreArithmeticNs3798 fun K => b K - b' K) (h3 : CoreArithmeticNs3798 fun K => q K - q' K)
    (h4 : CoreArithmeticNs3798 fun K => c K - c' K) :
    CoreArithmeticNs3798 fun K => CoreArithmeticNs626 (a K) (b K) (q K) (k K) (c K) - CoreArithmeticNs626 (a' K) (b' K) (q' K) (k K) (c' K) := fun N hN => by
  obtain ⟨K₁, p1, h1⟩ := h1 N hN
  obtain ⟨K₂, p2, h2⟩ := h2 N hN
  obtain ⟨K₃, core_arithmetic_ne_zero_lem_70, h3⟩ := h3 N hN
  obtain ⟨val_fld_1698, matrix_linear_le_lem_512, h4⟩ := h4 N hN
  refine ⟨K₁ * K₂ * (K₃ * val_fld_1698), by positivity, fun K p d => ?_⟩
  obtain ⟨Z₁, e1⟩ := h1 K p (((Dvd.intro _ rfl).mul_right _).trans d)
  obtain ⟨Z₂, e2⟩ := h2 K p (((Dvd.intro_left _ rfl).mul_right _).trans d)
  obtain ⟨Z₃, matrix_linear_eq_lem_9940⟩ := h3 K p (((Dvd.intro _ rfl).mul_left _).trans d)
  obtain ⟨h_step_hyp_2916, matrix_linear_eq_lem_662⟩ := h4 K p (((Dvd.intro_left _ rfl).mul_left _).trans d)
  refine ⟨fromBlocks Z₁ (fromCols 0 Z₂) (fromRows Z₃ 0) (fromBlocks 0 h_step_hyp_2916 0 0), ?_⟩
  ext (i | i | i) (j | j | j) <;> first
    | exact congrFun (congrFun e1 i) j | exact congrFun (congrFun e2 i) j | exact congrFun (congrFun matrix_linear_eq_lem_9940 i) j
    | exact congrFun (congrFun matrix_linear_eq_lem_662 i) j | simp [CoreArithmeticNs626, witt_subspace_eq_lem_2366]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem core_arithmetic_eq_of_matrix_lem_188 {a : ℕ → Matrix ι ι ℂ} {b : ℕ → Matrix ι ρ ℂ} {q : ℕ → Matrix ρ ι ℂ} {c : ℕ → Matrix ρ ρ ℂ}
    (h1 : AbelianHeightsNs314 a) (h2 : AbelianHeightsNs314 b) (h3 : AbelianHeightsNs314 q) (h4 : AbelianHeightsNs314 c) : AbelianHeightsNs314 fun K => CoreArithmeticNs626 (a K) (b K) (q K) 1 (c K) := by
  obtain ⟨K₁, p1, h1⟩ := h1
  obtain ⟨K₂, p2, h2⟩ := h2
  obtain ⟨K₃, core_arithmetic_ne_zero_lem_70, h3⟩ := h3
  obtain ⟨val_fld_1698, matrix_linear_le_lem_512, h4⟩ := h4
  refine ⟨K₁ * K₂ * K₃ * val_fld_1698, by positivity, fun K => ?_⟩
  obtain ⟨Z₁, e1⟩ := h1 K
  obtain ⟨Z₂, e2⟩ := h2 K
  obtain ⟨Z₃, matrix_linear_eq_lem_9940⟩ := h3 K
  obtain ⟨h_step_hyp_2916, matrix_linear_eq_lem_662⟩ := h4 K
  simp only [← Matrix.ext_iff, witt_subspace_eq_lem_2366, map_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
  refine ⟨fromBlocks ((K₂ * K₃ * val_fld_1698 : ℤ) • Z₁) (fromCols 0 ((K₁ * K₃ * val_fld_1698 : ℤ) • Z₂)) (fromRows ((K₁ * K₂ * val_fld_1698 : ℤ) • Z₃) 0)
    (fromBlocks (diagonal fun _ => K₁ * K₂ * K₃ * val_fld_1698) ((K₁ * K₂ * K₃ : ℤ) • h_step_hyp_2916) 0 (diagonal fun _ => K₁ * K₂ * K₃ * val_fld_1698)), ?_⟩
  ext (i | i | i) (j | j | j) <;> simp [CoreArithmeticNs626, witt_subspace_eq_lem_2366, -zsmul_eq_mul, ← e1, ← e2, ← matrix_linear_eq_lem_9940, ← matrix_linear_eq_lem_662, one_apply, diagonal_apply] <;> ring
theorem matrix_eq_lem_2286 (Z : ℕ → Matrix ι ι ℤ) : AbelianHeightsNs314 fun K => polynomial_rings_eq_of_matrix_lem_166 (Z K) := core_arithmetic_eq_of_matrix_lem_532 Z
theorem core_arithmetic_eq_of_matrix_lem_562 {γ : ℕ → Matrix ι ι ℂ} {b : ℕ → Matrix ι ρ ℂ} {c : ℕ → Matrix ρ ρ ℂ} (h1 : AbelianHeightsNs314 γ) (h2 : AbelianHeightsNs314 b) (h3 : AbelianHeightsNs314 c) :
    AbelianHeightsNs314 fun K => ArtinGaloisNs2546 Ω (γ K) (b K) (c K) :=
  core_arithmetic_eq_of_matrix_lem_188 h1 h2 ((h2.T.mul (matrix_eq_lem_2286 fun _ => Ω)).mul h1).mvpoly_poly_eq_lem_14
    (h3.core_arithmetic_prop_lem_12 (by simpa using ((h2.T.mul (matrix_eq_lem_2286 fun _ => Ω)).mul h2).core_arithmetic_eq_lem_300 two_pos))
theorem CoreArithmeticNs3660.matrix_linear_le_lem_2338 {Θ witt_fld : (ι → ℂ) → ℂ} {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ} {U : ℕ → LinearRecurrenceNs110 ι ρ ℤ}
    (M : CoreArithmeticNs3660 Ω σ Θ witt_fld v v' s s' U) (F : PolynomialRingsNs232 Ω) {k : ℕ → ℤ} (hk : ∀ K : ℕ, 0 < K → σ (ex (1 / K)) = ex (k K / K)) :
    (CoreArithmeticNs3798 fun K => polynomial_rings_eq_of_matrix_lem_166 (U K) - CoreArithmeticNs626 (polynomial_rings_eq_of_matrix_lem_166 (U K).toBlocks₁₁) (witt_subspace_eq_lem_2366 (matrixDef_610 (U K)))
      (-((witt_subspace_eq_lem_2366 (matrixDef_610 (U K)))ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * polynomial_rings_eq_of_matrix_lem_166 (U K).toBlocks₁₁)) (k K) (witt_subspace_eq_lem_2366 (IsMatrixIffPred2 (U K)))) ∧
    (CoreArithmeticNs3798 fun K => (polynomial_rings_eq_of_matrix_lem_166 (U K).toBlocks₁₁)ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * polynomial_rings_eq_of_matrix_lem_166 (U K).toBlocks₁₁ - (k K : ℂ) • polynomial_rings_eq_of_matrix_lem_166 Ω) ∧
    CoreArithmeticNs3798 fun K => witt_subspace_eq_lem_2366 (IsMatrixIffPred2 (U K)) - (witt_subspace_eq_lem_2366 (IsMatrixIffPred2 (U K)))ᵀ + (witt_subspace_eq_lem_2366 (matrixDef_610 (U K)))ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * witt_subspace_eq_lem_2366 (matrixDef_610 (U K)) := by
  choose! l a b c d using fun K (hK : 0 < K) => M.sum_exists_of_lin_indep_lem F hK
  have e := fun K hK => zmod_eq_lem_1032 hK ((a K hK).symm.trans (hk K hK))
  refine ⟨(witt_subspace_exists_lem_34 (B := fun K => MatrixLinearNs1366 Ω _ _ (k K) _) fun K hK => matrix_zmod_iff_lem_18.2 ((matrix_zmod_iff_lem_18.1 (b K hK)).trans ?_)).congr
    fun K _ => by rw [← core_arithmetic_eq_of_matrix_lem_50]; rfl, (witt_subspace_exists_lem_34 (B := fun K => k K • Ω) fun K hK =>
      matrix_zmod_iff_lem_18.2 ((matrix_zmod_iff_lem_18.1 (c K hK)).trans ?_)).congr fun K _ => by rw [matrix_mem_lem_22, matrix_mem_lem_22, matrix_eq_lem_602]; rfl,
    (witt_subspace_exists_lem_34 d).congr fun K _ => by rw [matrix_eq_lem_290, matrix_eq_lem_1700, matrix_mem_lem_22, matrix_mem_lem_22, sub_neg_eq_add]; rfl⟩
  · simp only [MatrixLinearNs1366, artin_galois_eq_lem_2758, core_arithmetic_eq_of_matrix_lem_284, eq_intCast, e K hK]
  · rw [matrix_zmod_iff_lem, matrix_zmod_iff_lem, e K hK]
theorem core_arithmetic_prop_of_matrix_lem_20 {χ₁ χ₂ h_step_hyp_27192 h_step_hyp_37410 : (ι → ℤ) → ℂ} {J₁ J₂ J₁' h_matrix_hyp_26 : Matrix ι ι ℝ} {h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_2392 h_step_hyp_3756 : (ι → ℂ) → ℂ}
    (D₁ : SchemesCurvesNs262 Ω χ₁ J₁ h_step_hyp_44734) (D₂ : SchemesCurvesNs262 Ω χ₂ J₂ h_step_hyp_59700) (D₁' : SchemesCurvesNs262 Ω h_step_hyp_27192 J₁' h_step_hyp_2392) (D₂' : SchemesCurvesNs262 Ω h_step_hyp_37410 h_matrix_hyp_26 h_step_hyp_3756)
    (F₂ : PolynomialRingsNs2170 Ω h_step_hyp_59700) (F₂' : PolynomialRingsNs2170 Ω h_step_hyp_3756) {v v' w w' b b' : Matrix ι ρ ℂ} {s s' t t' c c' : Matrix ρ ρ ℂ}
    {U₁ U₂ : ℕ → LinearRecurrenceNs110 ι ρ ℤ} (M₁ : CoreArithmeticNs3660 Ω σ h_step_hyp_44734 h_step_hyp_2392 v v' s s' U₁) (M₂ : CoreArithmeticNs3660 Ω σ h_step_hyp_59700 h_step_hyp_3756 w w' t t' U₂)
    {A A' : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (matrix_eq_zero_lem_168 : artin_galois_iff_lem_86 A * J₁ = J₂ * artin_galois_iff_lem_86 A)
    (hB : A'ᵀ * Ω * A' = ((D : ℤ) ^ 2) • Ω)
    (link : ∀ N, 0 < N → MatrixLinearNs774 N ((U₂ N).toBlocks₁₁ * A) (A' * (U₁ N).toBlocks₁₁)) {γ β : Matrix ι ι ℂ}
    (hγ : γ = (D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A) (hβ : β = (D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A') (h_step_hyp_12536 : CoreArithmeticNs918 v') (h_step_hyp_17708 : CoreArithmeticNs918 w) (core_arithmetic_iff_lem_702 : CoreArithmeticNs918 w')
    (hb : AbelianHeightsNs314 fun _ => b) (hc : AbelianHeightsNs314 fun _ => c) (sc : c.IsSymm) (sc' : c'.IsSymm) (hw : w = γ * v + b)
    (ht : t = s + (c + (2 : ℂ)⁻¹ • ((γ * v)ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * b - bᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * (γ * v)))) (hw' : w' = β * v' + b')
    (ht' : t' = s' + (c' + (2 : ℂ)⁻¹ • ((β * v')ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * b' - b'ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * (β * v')))) :
    (AbelianHeightsNs314 fun _ => b') ∧ (AbelianHeightsNs314 fun _ => c') ∧ CoreArithmeticNs3798 fun K => polynomial_rings_eq_of_matrix_lem_166 (U₂ K) * ArtinGaloisNs2546 Ω γ b c - ArtinGaloisNs2546 Ω β b' c' * polynomial_rings_eq_of_matrix_lem_166 (U₁ K) := by
  have F := D₁.form
  obtain ⟨κ₁, V₁⟩ := M₁.am.val
  obtain ⟨κ₂, V₂⟩ := M₂.am.val
  obtain ⟨v₁, h₁, l₁⟩ := M₁.artinGaloisDef_58 D₁' V₁
  obtain ⟨v₂, h₂, l₂⟩ := M₂.artinGaloisDef_58 D₂' V₂
  choose! k hk using fun K (hK : 0 < K) => matrix_linear_eq_lem_5910 σ hK
  have S : CoreArithmeticNs1928 Ω σ h_step_hyp_59700 h_step_hyp_3756 _ κ₂ := ⟨⟨_, _, D₂⟩, ⟨_, _, D₂'⟩, h₂, v₂, F₂, F₂'⟩
  obtain ⟨e₃, h_eq_hyp_5196⟩ := norm_le_lem_310 D₁ D₂ D₁' D₂' h₁ h₂ v₁ v₂ (fun N _ _ _ _ _ hN => S.matrix_linear_eq_of_mvpoly_poly_lem_8 hN) hD hA matrix_eq_zero_lem_168 hB link hγ hβ h_step_hyp_12536 h_step_hyp_17708 core_arithmetic_iff_lem_702
    hb hc hw (fun m => by
      simp only [ht, add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, matrix_eq_lem_730,
        smul_eq_mul]
      linear_combination (1 / 2) * F.matrix_linear_mem_lem_14 (b *ᵥ m) ((γ * v) *ᵥ m)) hk l₁ l₂ fun _ => rfl
  obtain ⟨n₁, -, f₁⟩ := M₁.matrix_linear_le_lem_2338 F hk
  obtain ⟨n₂, e₄, f₂⟩ := M₂.matrix_linear_le_lem_2338 F hk
  have e₁ : CoreArithmeticNs3798 fun K => polynomial_rings_eq_of_matrix_lem_166 (U₂ K).toBlocks₁₁ * γ - β * polynomial_rings_eq_of_matrix_lem_166 (U₁ K).toBlocks₁₁ :=
    ((witt_subspace_exists_lem_34 link).core_arithmetic_eq_lem_300 hD).congr fun K _ => by rw [hγ, hβ, matrix_mem_lem_22, matrix_mem_lem_22, smul_sub, mul_smul_comm, smul_mul_assoc]; rfl
  have h_step_hyp_63118 : AbelianHeightsNs314 fun _ : ℕ => γ := hγ ▸ (matrix_eq_lem_2286 fun _ => A).core_arithmetic_eq_lem_300 hD
  have h_eq_hyp_5792 : AbelianHeightsNs314 fun _ : ℕ => β := hβ ▸ (matrix_eq_lem_2286 fun _ => A').core_arithmetic_eq_lem_300 hD
  have sβ : ∀ {a : Type} (Z : Matrix ι a ℂ), βᵀ * (polynomial_rings_eq_of_matrix_lem_166 Ω * (β * Z)) = polynomial_rings_eq_of_matrix_lem_166 Ω * Z := fun Z => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hβ, linear_recurrence_eq_of_matrix_lem_2 hD hB]
  have hO : (polynomial_rings_eq_of_matrix_lem_166 Ω)ᵀ = -polynomial_rings_eq_of_matrix_lem_166 Ω := by rw [← matrix_eq_lem_1354, F.mvpolyPolySumDef_28, map_neg]
  have IsCoreArithmeticLePred324 := matrix_eq_lem_2286 fun _ => Ω
  have bu := matrix_eq_lem_2286 fun K => (U₁ K).toBlocks₁₁
  have h_step_hyp_5776 := matrix_eq_lem_2286 fun K => (U₂ K).toBlocks₁₁
  have mvpoly_poly_eq_lem_126 := core_arithmetic_eq_of_matrix_lem_532 fun K => matrixDef_610 (U₁ K)
  have coreArithmeticDef_1234 := core_arithmetic_eq_of_matrix_lem_532 fun K => matrixDef_610 (U₂ K)
  have coreArithmeticDef_2754 := core_arithmetic_eq_of_matrix_lem_532 fun K => IsMatrixIffPred2 (U₁ K)
  have card_ne_zero_lem_14 := core_arithmetic_eq_of_matrix_lem_532 fun K => IsMatrixIffPred2 (U₂ K)
  simp only [hw', ht', add_sub_cancel_left] at e₃ h_eq_hyp_5196
  have IsConvexMeasureLtPred50 := coreArithmeticDef_1234.add (h_step_hyp_5776.mul hb)
  have prop_fld_1236 := core_arithmetic_eq_of_matrix_lem_526 e₃ (IsConvexMeasureLtPred50.core_arithmetic_prop_lem_12 (h_eq_hyp_5792.mul mvpoly_poly_eq_lem_126))
  have h_le_hyp_9602 := prop_fld_1236.add (h_eq_hyp_5792.mul mvpoly_poly_eq_lem_126)
  have h_step_hyp_39452 : CoreArithmeticNs3798 fun K => (-((witt_subspace_eq_lem_2366 (matrixDef_610 (U₂ K)))ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * polynomial_rings_eq_of_matrix_lem_166 (U₂ K).toBlocks₁₁) * b +
      (k K : ℂ) • (c - (2 : ℂ)⁻¹ • (bᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * b)) + witt_subspace_eq_lem_2366 (IsMatrixIffPred2 (U₂ K))) -
      (-(b'ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * β) * witt_subspace_eq_lem_2366 (matrixDef_610 (U₁ K)) + (1 : ℂ) • witt_subspace_eq_lem_2366 (IsMatrixIffPred2 (U₁ K)) + (c' - (2 : ℂ)⁻¹ • (b'ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * b'))) :=
    ((((((h_eq_hyp_5196.core_arithmetic_prop_lem_12 ((e₃.T.mul IsCoreArithmeticLePred324).mul h_le_hyp_9602)).core_arithmetic_prop_lem_12 ((IsConvexMeasureLtPred50.T.mul IsCoreArithmeticLePred324).submodule_mem_of_ideal_lem_20 e₃)).add f₁).core_arithmetic_prop_lem_12 f₂).core_arithmetic_prop_lem_12
      ((hb.T.submodule_mem_of_ideal_lem_20 e₄).mul hb)).core_arithmetic_eq_lem_300 two_pos).mvpoly_poly_eq_lem_14.congr fun K _ => by
      simp only [transpose_add, transpose_sub, transpose_mul, transpose_smul, transpose_transpose, hO, sc.eq, sc'.eq,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_assoc, sβ, Nat.cast_ofNat]
      module
  have det_eq_lem_278 : ∀ {X : ℕ → Matrix ρ ρ ℂ}, AbelianHeightsNs314 X → AbelianHeightsNs314 fun K => (2 : ℂ)⁻¹ • X K := fun h => by simpa using h.core_arithmetic_eq_lem_300 two_pos
  have h_eq_hyp_7434 : AbelianHeightsNs314 fun _ : ℕ => c' := core_arithmetic_eq_of_matrix_lem_526 (h_step_hyp_39452.mvpoly_poly_eq_lem_14.congr fun K _ => by module)
    (((((((coreArithmeticDef_1234.T.mul IsCoreArithmeticLePred324).mul h_step_hyp_5776).mvpoly_poly_eq_lem_14.mul hb).add ((hc.core_arithmetic_prop_lem_12 (det_eq_lem_278 ((hb.T.mul IsCoreArithmeticLePred324).mul hb))).combinatorics_graph_prop_lem k)).add card_ne_zero_lem_14).core_arithmetic_prop_lem_12
      ((((prop_fld_1236.T.mul IsCoreArithmeticLePred324).mul h_eq_hyp_5792).mvpoly_poly_eq_lem_14.mul mvpoly_poly_eq_lem_126).add coreArithmeticDef_2754)).add (det_eq_lem_278 ((prop_fld_1236.T.mul IsCoreArithmeticLePred324).mul prop_fld_1236)))
  refine ⟨prop_fld_1236, h_eq_hyp_7434, (((n₂.mul (core_arithmetic_eq_of_matrix_lem_562 h_step_hyp_63118 hb hc)).core_arithmetic_prop_lem_12 ((core_arithmetic_eq_of_matrix_lem_562 h_eq_hyp_5792 prop_fld_1236 h_eq_hyp_7434).submodule_mem_of_ideal_lem_20 n₁)).add (core_arithmetic_eq_of_matrix_lem_808 (k := fun K => k K) e₁
    (e₃.mvpoly_poly_eq_lem_14.congr fun K _ => ?_) ((((((e₃.T.mul IsCoreArithmeticLePred324).mul h_eq_hyp_5792).mul bu).core_arithmetic_prop_lem_12 ((IsConvexMeasureLtPred50.T.mul IsCoreArithmeticLePred324).submodule_mem_of_ideal_lem_20 e₁)).add
      ((hb.T.submodule_mem_of_ideal_lem_20 e₄).mul h_step_hyp_63118)).congr fun K _ => ?_) h_step_hyp_39452)).congr fun K _ => by
      rw [sub_mul, mul_sub, ArtinGaloisNs2546, ArtinGaloisNs2546, core_arithmetic_eq_of_matrix_lem_586, core_arithmetic_eq_of_matrix_lem_586, mul_one, one_mul, sub_sub_sub_comm, sub_add_cancel]⟩
  · module
  · simp only [transpose_add, transpose_sub, transpose_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, sβ]
    module

end MatrixLinearNs2372.CoreArithmeticNs4000
