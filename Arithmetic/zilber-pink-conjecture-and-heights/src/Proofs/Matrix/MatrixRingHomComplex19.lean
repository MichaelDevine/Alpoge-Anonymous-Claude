import Proofs.Matrix.MatrixRingHomZmod6
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.AuxNs6879
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}

def aux_sym_10453 {a b : Type} (X : ℕ → Matrix a b ℂ) : Prop :=
  ∀ N : ℕ, 0 < N → ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K, 0 < K → K₀ ∣ K → ∃ Z, X K = (N : ℂ) • aux_sym_7331 Z
def aux_sym_5701 {a b : Type} (X : ℕ → Matrix a b ℂ) : Prop := ∃ D : ℕ, 0 < D ∧ ∀ K, ∃ Z, (D : ℂ) • X K = aux_sym_7331 Z
section
variable {a b c : Type} {X X' : ℕ → Matrix a b ℂ} {Y : ℕ → Matrix b c ℂ}
theorem eq_of_matrix_lem_582 (A B : Matrix a b ℤ) : aux_sym_7331 (A + B) = aux_sym_7331 A + aux_sym_7331 B := by ext; simp [aux_sym_7331]
theorem eq_of_matrix_lem_92 (A B : Matrix a b ℤ) : aux_sym_7331 (A - B) = aux_sym_7331 A - aux_sym_7331 B := by ext; simp [aux_sym_7331]
theorem eq_of_matrix_lem_512 (A : Matrix a b ℤ) : aux_sym_7331 (-A) = -aux_sym_7331 A := by ext; simp [aux_sym_7331]
theorem complex_eq_of_matrix_lem_22 (n : ℤ) (A : Matrix a b ℤ) : aux_sym_7331 (n • A) = (n : ℂ) • aux_sym_7331 A := by ext; simp [aux_sym_7331, -zsmul_eq_mul]
theorem aux_lem_4235 [Fintype b] (A : Matrix a b ℤ) (B : Matrix b c ℤ) : aux_sym_7331 (A * B) = aux_sym_7331 A * aux_sym_7331 B := by ext; simp [aux_sym_7331, mul_apply]
theorem eq_of_matrix_lem_948 (A : Matrix a b ℤ) : aux_sym_7331 Aᵀ = (aux_sym_7331 A)ᵀ := rfl
theorem aux_sym_10453.congr (h : aux_sym_10453 X) (e : ∀ K, 0 < K → X' K = X K) : aux_sym_10453 X' := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN; ⟨K₀, h0, fun K p q => e K p ▸ h K p q⟩
theorem aux_sym_10453.add (h : aux_sym_10453 X) (h' : aux_sym_10453 X') : aux_sym_10453 fun K => X K + X' K := fun N hN => by
  obtain ⟨K₀, h0, h⟩ := h N hN
  obtain ⟨K₁, h1, h'⟩ := h' N hN
  refine ⟨K₀ * K₁, by positivity, fun K p q => ?_⟩
  obtain ⟨Z, e⟩ := h K p ((Dvd.intro _ rfl).trans q)
  obtain ⟨Z', e'⟩ := h' K p ((Dvd.intro_left _ rfl).trans q)
  exact ⟨Z + Z', by rw [eq_of_matrix_lem_582, smul_add, ← e, ← e']⟩
theorem aux_sym_10453.aux_sym_191 (h : aux_sym_10453 X) : aux_sym_10453 fun K => -X K := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN
  ⟨K₀, h0, fun K p q => let ⟨Z, e⟩ := h K p q; ⟨-Z, by rw [eq_of_matrix_lem_512, smul_neg, ← e]⟩⟩
theorem aux_sym_10453.aux_sym_60 (h : aux_sym_10453 X) (h' : aux_sym_10453 X') : aux_sym_10453 fun K => X K - X' K := (h.add h'.aux_sym_191).congr fun _ _ => sub_eq_add_neg _ _
theorem aux_sym_10453.aux_sym_10448 {a' b' : Type} (h : aux_sym_10453 X) (f : a' → b' → a) (f' : a' → b' → b) :
    aux_sym_10453 fun K => Matrix.of fun i j => X K (f i j) (f' i j) := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN
  ⟨K₀, h0, fun K p q => let ⟨Z, e⟩ := h K p q; ⟨Matrix.of fun i j => Z (f i j) (f' i j), by simp only [e]; rfl⟩⟩
theorem aux_sym_10453.T (h : aux_sym_10453 X) : aux_sym_10453 fun K => (X K)ᵀ := h.aux_sym_10448 (fun _ j => j) fun i _ => i
theorem aux_sym_10453.aux_decl_448 (h : aux_sym_10453 X) {D : ℕ} (hD : 0 < D) : aux_sym_10453 fun K => (D : ℂ)⁻¹ • X K := fun N hN => by
  obtain ⟨K₀, h0, h⟩ := h (D * N) (by positivity)
  refine ⟨K₀, h0, fun K p q => (h K p q).imp fun Z e => ?_⟩
  beta_reduce
  rw [e, Nat.cast_mul, mul_smul, inv_smul_smul₀ (by exact_mod_cast hD.ne')]
theorem aux_sym_10453.mul [Fintype b] (h : aux_sym_10453 X) (h' : aux_sym_5701 Y) : aux_sym_10453 fun K => X K * Y K := fun N hN => by
  obtain ⟨D, hD, h'⟩ := h'
  obtain ⟨K₀, h0, h⟩ := h (N * D) (by positivity)
  refine ⟨K₀, h0, fun K p q => ?_⟩
  obtain ⟨Z, e⟩ := h K p q
  obtain ⟨Z', e'⟩ := h' K
  exact ⟨Z * Z', by simp only [e, aux_lem_4235, ← e', Matrix.smul_mul, Matrix.mul_smul, Nat.cast_mul, mul_smul]⟩
theorem aux_sym_5701.aux_sym_10448 {a' b' : Type} (h : aux_sym_5701 X) (f : a' → b' → a) (f' : a' → b' → b) :
    aux_sym_5701 fun K => Matrix.of fun i j => X K (f i j) (f' i j) :=
  let ⟨D, h0, h⟩ := h
  ⟨D, h0, fun K => let ⟨Z, e⟩ := h K; ⟨Matrix.of fun i j => Z (f i j) (f' i j), by
    ext i j; exact congrFun (congrFun e _) _⟩⟩
theorem aux_sym_5701.T (h : aux_sym_5701 X) : aux_sym_5701 fun K => (X K)ᵀ := h.aux_sym_10448 (fun _ j => j) fun i _ => i
theorem aux_sym_5701.aux_lem_33492 [Fintype b] (h : aux_sym_5701 X) (h' : aux_sym_10453 Y) : aux_sym_10453 fun K => X K * Y K :=
  (h'.T.mul h.T).T.congr fun K _ => by simp
theorem of_matrix_lem_231 (Z : ℕ → Matrix a b ℤ) : aux_sym_5701 fun K => aux_sym_7331 (Z K) := ⟨1, one_pos, fun K => ⟨Z K, by simp⟩⟩
theorem aux_sym_5701.add (h : aux_sym_5701 X) (h' : aux_sym_5701 X') : aux_sym_5701 fun K => X K + X' K := by
  obtain ⟨D, h0, h⟩ := h
  obtain ⟨D', h1, h'⟩ := h'
  refine ⟨D * D', by positivity, fun K => ?_⟩
  obtain ⟨Z, e⟩ := h K
  obtain ⟨Z', e'⟩ := h' K
  exact ⟨(D' : ℤ) • Z + (D : ℤ) • Z', by rw [eq_of_matrix_lem_582, complex_eq_of_matrix_lem_22, complex_eq_of_matrix_lem_22, ← e, ← e']; push_cast; module⟩
theorem aux_sym_5701.aux_sym_128 (h : aux_sym_5701 X) (k : ℕ → ℤ) : aux_sym_5701 fun K => (k K : ℂ) • X K :=
  let ⟨D, h0, h⟩ := h
  ⟨D, h0, fun K => let ⟨Z, e⟩ := h K; ⟨k K • Z, by rw [complex_eq_of_matrix_lem_22, ← e, smul_comm]⟩⟩
theorem aux_sym_5701.aux_sym_191 (h : aux_sym_5701 X) : aux_sym_5701 fun K => -X K := by simpa using h.aux_sym_128 fun _ => -1
theorem aux_sym_5701.aux_sym_60 (h : aux_sym_5701 X) (h' : aux_sym_5701 X') : aux_sym_5701 fun K => X K - X' K := by simpa only [sub_eq_add_neg] using h.add h'.aux_sym_191
theorem aux_sym_5701.aux_decl_448 (h : aux_sym_5701 X) {E : ℕ} (hE : 0 < E) : aux_sym_5701 fun K => (E : ℂ)⁻¹ • X K :=
  let ⟨D, h0, h⟩ := h
  ⟨D * E, by positivity, fun K => (h K).imp fun Z e => by
    rw [Nat.cast_mul, mul_smul, smul_inv_smul₀ (by exact_mod_cast hE.ne'), e]⟩
theorem aux_sym_5701.mul [Fintype b] (h : aux_sym_5701 X) (h' : aux_sym_5701 Y) : aux_sym_5701 fun K => X K * Y K := by
  obtain ⟨D, h0, h⟩ := h
  obtain ⟨D', h1, h'⟩ := h'
  refine ⟨D * D', by positivity, fun K => ?_⟩
  obtain ⟨Z, e⟩ := h K
  obtain ⟨Z', e'⟩ := h' K
  exact ⟨Z * Z', by simp only [aux_lem_4235, ← e, ← e', Matrix.smul_mul, Matrix.mul_smul, Nat.cast_mul, smul_smul, mul_comm]⟩
theorem of_matrix_complex_lem_73 {A : Matrix a b ℂ} (h : aux_sym_10453 fun K => A - X K) (h' : aux_sym_5701 X) : aux_sym_5701 fun _ => A := by
  obtain ⟨K, h0, h⟩ := h 1 one_pos
  obtain ⟨Z, e⟩ := h K h0 dvd_rfl
  obtain ⟨D, hD, h⟩ := h'.add (of_matrix_lem_231 fun _ => Z)
  refine ⟨D, hD, fun _ => (h K).imp fun Z' e' => ?_⟩
  rw [← e', show A = X K + aux_sym_7331 Z by simpa [sub_eq_iff_eq_add'] using e]
theorem aux_lem_5135 {A B : ℕ → Matrix a b ℤ} (h : ∀ K, 0 < K → matrixDef_18 K (A K) (B K)) : aux_sym_10453 fun K => aux_sym_7331 (A K) - aux_sym_7331 (B K) :=
  fun N hN => ⟨N, hN, fun K p q => by
    choose Z aux_sym_5944 using fun i j => (Int.natCast_dvd_natCast.2 q).trans (h K p i j)
    exact ⟨Matrix.of Z, by beta_reduce; rw [← eq_of_matrix_lem_92]; ext i j; simp [aux_sym_7331, aux_sym_5944, -Matrix.sub_apply]⟩⟩
theorem of_matrix_complex_lem_113 {A B Z : Matrix a b ℤ} {N : ℕ} (h : aux_sym_7331 A - aux_sym_7331 B = (N : ℂ) • aux_sym_7331 Z) : matrixDef_18 N A B := fun i j =>
  ⟨Z i j, Int.cast_injective (α := ℂ) (by simpa [aux_sym_7331] using congrFun (congrFun h i) j)⟩
theorem aux_sym_10453.aux_sym_256 {A : Matrix a b ℂ} (h : aux_sym_10453 fun _ => A) : A = 0 := by
  obtain ⟨K, h0, h1⟩ := h 1 one_pos
  obtain ⟨Z, rfl⟩ := h1 K h0 dvd_rfl
  ext i j
  have : Z i j = 0 := aux_eq_zero_lem_106 fun N hN => by
    obtain ⟨K, h0, h1⟩ := h N hN
    obtain ⟨Z', e⟩ := h1 K h0 dvd_rfl
    exact ⟨Z' i j, Int.cast_injective (α := ℂ) (by simpa [aux_sym_7331] using congrFun (congrFun e i) j)⟩
  simp [aux_sym_7331, this]
end

def aux_sym_9228 (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ aux_sym_2771 : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) : Prop :=
  ∀ (N : ℕ) (y p q : ι → ℂ) (a b : ℂ), 0 < N → aux_sym_5734 y → aux_sym_5734 p → aux_sym_5734 q → aux_sym_5904 Ω σ Θ aux_sym_2771 u (2 * N) y p a →
    aux_sym_5904 Ω σ Θ aux_sym_2771 u (2 * N) y q b → ∃ v ∈ aux_sym_1357 ι, q = p + (2 * N : ℂ) • v ∧ b = a * ex (-(N * aux_sym_165 Ω v p))
omit [DecidableEq ρ] in
theorem eq_of_matrix_complex_lem_78 (p q : Matrix ι ρ ℂ) (m : ρ → ℂ) : m ⬝ᵥ (pᵀ * aux_sym_9701 Ω * q) *ᵥ m = aux_sym_165 Ω (p *ᵥ m) (q *ᵥ m) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose, aux_sym_165]
theorem aux_lem_8010 {χ₁ χ₂ h_step_24045 h_step_33022 : (ι → ℤ) → ℂ} {J₁ J₂ J₁' h_step_24015 : Matrix ι ι ℝ} {h_step_39495 h_step_52831 h_step_2049 h_step_3305 : (ι → ℂ) → ℂ}
    {u₁ aux_sym_2424 : ℕ → Matrix ι ι ℤ} (D₁ : aux_sym_2482 Ω χ₁ J₁ h_step_39495) (D₂ : aux_sym_2482 Ω χ₂ J₂ h_step_52831) (D₁' : aux_sym_2482 Ω h_step_24045 J₁' h_step_2049)
    (D₂' : aux_sym_2482 Ω h_step_33022 h_step_24015 h_step_3305) (h₁ : AuxNs4148 Ω σ h_step_39495 h_step_2049 u₁) (h₂ : AuxNs4148 Ω σ h_step_52831 h_step_3305 aux_sym_2424) {κ₁ κ₂ : ℂ}
    (v₁ : Val σ h_step_39495 h_step_2049 u₁ κ₁) (v₂ : Val σ h_step_52831 h_step_3305 aux_sym_2424 κ₂) (aux_sym_1952 : aux_sym_9228 Ω σ h_step_52831 h_step_3305 aux_sym_2424) {A A' : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D)
    (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (aux_sym_5952 : aux_sym_1372 A * J₁ = J₂ * aux_sym_1372 A) (hB : A'ᵀ * Ω * A' = ((D : ℤ) ^ 2) • Ω)
    (link : ∀ N, 0 < N → aux_sym_2711 N (aux_sym_2424 N * A) (A' * u₁ N)) {v v' w w' b : Matrix ι ρ ℂ} {s s' t t' c : Matrix ρ ρ ℂ}
    {γ β : Matrix ι ι ℂ} (hγ : γ = (D : ℂ)⁻¹ • aux_sym_9701 A) (hβ : β = (D : ℂ)⁻¹ • aux_sym_9701 A') (h_step_11071 : aux_sym_2331 v') (h_step_15613 : aux_sym_2331 w) (aux_sym_7274 : aux_sym_2331 w')
    (hb : aux_sym_5701 fun _ => b) (hc : aux_sym_5701 fun _ => c) (hw : w = γ * v + b)
    (ht : ∀ m, m ⬝ᵥ t *ᵥ m = m ⬝ᵥ (s + c - bᵀ * aux_sym_9701 Ω * (γ * v)) *ᵥ m) {k : ℕ → ℤ}
    (hk : ∀ K : ℕ, 0 < K → σ (ex (1 / K)) = ex (k K / K)) {B B' : ℕ → Matrix ι ρ ℤ} {C C' : ℕ → Matrix ρ ρ ℤ}
    (l₁ : aux_sym_3872 Ω σ h_step_39495 h_step_2049 u₁ κ₁ v v' s s' B C) (l₂ : aux_sym_3872 Ω σ h_step_52831 h_step_3305 aux_sym_2424 κ₂ w w' t t' B' C') {Δ : ℕ → Matrix ρ ρ ℂ}
    (hΔ : ∀ K, Δ K = t' - s' + (w' - β * v')ᵀ * aux_sym_9701 Ω * (β * (v' - aux_sym_7331 (B K))) + aux_sym_7331 (C K) +
      (aux_sym_7331 (B' K))ᵀ * aux_sym_9701 Ω * (aux_sym_9701 (aux_sym_2424 K) * b) - (k K : ℂ) • c - aux_sym_7331 (C' K)) :
    (aux_sym_10453 fun K => w' - β * v' - (aux_sym_7331 (B' K) + aux_sym_9701 (aux_sym_2424 K) * b - β * aux_sym_7331 (B K))) ∧ aux_sym_10453 fun K => Δ K + (Δ K)ᵀ := by
  obtain ⟨N₀, h0, H⟩ := aux_lem_14999 D₁ D₂ D₁' D₂' h₁ h₂ v₁ v₂ hD hA aux_sym_5952 hB link
  obtain ⟨d, hd, hb⟩ := hb
  obtain ⟨d', hd', hc⟩ := hc
  obtain ⟨b₀, hb⟩ := hb 0
  obtain ⟨c₀, hc⟩ := hc 0
  have F := D₁.form
  have sβ := complex_eq_of_matrix_lem_8 hD hB
  rw [← hβ] at sβ
  have rβ : aux_sym_2331 β := fun i j => by simp [hβ, eq_of_matrix_lem_860]
  have main : ∀ N K : ℕ, 0 < N → 0 < K → 2 * (2 * (N * (d * d')) * N₀) ^ 2 ∣ K → ∀ m, (N : ℂ) • m ∈ aux_sym_1357 ρ →
      (∃ l ∈ aux_sym_1357 ι, (w' - β * v' - (aux_sym_7331 (B' K) + aux_sym_9701 (aux_sym_2424 K) * b - β * aux_sym_7331 (B K))) *ᵥ m = (N : ℂ) • l) ∧
        ex (m ⬝ᵥ Δ K *ᵥ m / 2) = 1 := fun N K hN hK h_step_37899 m hm => by
    have z : ∀ {a : Type} (x : Matrix a ρ ℂ) (x₀) (e e' : ℕ), (e : ℂ) • x = aux_sym_7331 x₀ →
        ((N * (e * e') : ℕ) : ℂ) • x *ᵥ m ∈ aux_sym_1357 a := fun x x₀ e e' h => by
      have := complex_mem_lem_73 e' (mem_of_matrix_complex_lem_5 x₀ hm)
      rw [← h, smul_mulVec, smul_smul, smul_smul] at this
      convert this using 2; push_cast; ring
    have aux_sym_10669 := z b b₀ d d' hb
    have zc := z c c₀ d' d hc
    rw [mul_comm d'] at zc
    have hM : 0 < N * (d * d') := by positivity
    have aux_sym_2809 : N ∣ N * (d * d') := Dvd.intro _ rfl
    generalize N * (d * d') = M at *
    replace hm := aux_sym_5266 aux_sym_2809 hm
    have d2 : 2 * (2 * M) ^ 2 ∣ K := (aux_lem_32310 (Dvd.intro _ rfl)).trans h_step_37899
    have d1 : M ∣ 2 * M := Dvd.intro_left _ rfl
    have aux_sym_5985 := aux_sym_3382.aux_sym_74 ⟨M, hM, hm⟩
    have p1 := (H (2 * M) _ _ _ (by omega) (l₁ _ K hK h_step_37899 m (aux_sym_5266 (d1.mul_right _) hm))).aux_sym_79 h₂ F (by omega)
      (aux_sym_5266 d1 aux_sym_10669)
    obtain ⟨ν, hν, h_step_26797⟩ := (h₂.aux_sym_6375 _ _ hK d2).complex_eq_of_matrix_lem_55 (aux_lem_32310 d1) aux_sym_10669
    have aux_sym_5578 := mem_of_matrix_complex_lem_14 (aux_sym_2424 (2 * (2 * M) ^ 2)) aux_sym_10669
    rw [← smul_mulVec, ← smul_mulVec, ← hγ, ← hβ, mulVec_mulVec m γ, ← add_mulVec, ← hw] at p1
    obtain ⟨l, hl, e1, e2⟩ := aux_sym_1952 M _ _ _ _ _ hM (h_step_15613.aux_sym_317 aux_sym_5985) ((rβ.aux_sym_317 ((h_step_11071.aux_sym_60 (of_matrix_lem_384 _)).aux_sym_317 aux_sym_5985)).add (aux_sym_3382.aux_sym_74 ⟨M, hM, aux_sym_5578⟩))
      ((aux_sym_7274.aux_sym_60 (of_matrix_lem_384 _)).aux_sym_317 aux_sym_5985) p1 (l₂ _ K hK d2 m (aux_sym_5266 d1 hm))
    have h_step_51291 := mem_of_matrix_complex_lem_5 (B' K) hm
    obtain ⟨n₁, h1⟩ := eq_of_matrix_complex_lem_115 Ω hl h_step_51291
    obtain ⟨n₂, h2⟩ := eq_of_matrix_complex_lem_115 Ω hl aux_sym_5578
    obtain ⟨n₃, h3⟩ := eq_of_matrix_complex_lem_115 Ω hν h_step_51291
    have s1 : σ (ex (m ⬝ᵥ t *ᵥ m / 2)) = σ (ex (m ⬝ᵥ s *ᵥ m / 2)) * ex (k K * (m ⬝ᵥ c *ᵥ m) / 2) *
        σ (ex (-aux_sym_165 Ω (b *ᵥ m) ((γ * v) *ᵥ m) / 2)) := by
      rw [← eq_of_complex_lem_52 hK ((aux_lem_32310 d1).trans d2) (hk K hK) hm zc, ← map_mul, ← map_mul, ← aux_lem_32162, ← aux_lem_32162, ht, sub_mulVec,
        add_mulVec, dotProduct_sub, dotProduct_add, eq_of_matrix_complex_lem_78]
      congr 2; ring
    have alg : ∀ {E E' G H I a a' : ℂ}, a ≠ 0 → a' ≠ 0 →
        κ₂ * ex E / (a * ex I * a') = κ₁ * ex E' / a * κ₂ / κ₁ * ex G / a' * ex H → ex E = ex (E' + G + H + I) :=
      fun {E E' G H I a a'} p q h => by
        have := aux_ne_zero_lem_866 I
        have := v₁.1
        have := v₂.1
        simp only [aux_lem_32162]; field_simp at h; linear_combination h
    rw [s1] at e2
    obtain ⟨n, hn⟩ := aux_eq_lem_10596 (alg ((map_ne_zero σ).2 (aux_ne_zero_lem_866 _)) ((map_ne_zero σ).2 (aux_ne_zero_lem_866 _)) e2)
    have aux_sym_9003 : aux_sym_165 Ω (aux_sym_7331 (B K) *ᵥ m) (v' *ᵥ m) = aux_sym_165 Ω (β *ᵥ aux_sym_7331 (B K) *ᵥ m) (β *ᵥ v' *ᵥ m) := by rw [eq_of_matrix_complex_lem_173, sβ, aux_sym_165]
    rw [aux_sym_9003] at hn
    simp only [hΔ, add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, eq_of_matrix_complex_lem_78] at hn e1 ⊢
    simp only [← mulVec_mulVec, sub_mulVec, mulVec_sub] at hn e1 ⊢
    rw [sub_eq_iff_eq_add.1 e1] at hn ⊢
    rw [h_step_26797] at hn h2 ⊢
    generalize β *ᵥ v' *ᵥ m = V at *
    generalize β *ᵥ aux_sym_7331 (B K) *ᵥ m = X at *
    generalize aux_sym_7331 (B' K) *ᵥ m = Y at *
    generalize aux_sym_9701 (aux_sym_2424 K) *ᵥ b *ᵥ m = Z at *
    obtain ⟨e, rfl⟩ := aux_sym_2809
    refine ⟨⟨_, complex_mem_lem_73 (2 * e) (add_mem hl hν), by push_cast; module⟩, (eq_of_complex_lem_13 (n + n₁ - n₂ + n₃) ?_).trans aux_eq_lem_5043⟩
    have c1 := F.aux_lem_290 Y l
    have c2 := F.aux_lem_290 Y ν
    have aux_sym_10146 := F.self Y
    have aux_sym_10046 := F.self X
    simp only [aux_sym_165, mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at hn h1 h2 h3 c1 c2 aux_sym_10146 aux_sym_10046 ⊢
    push_cast at hn h1 h2 h3 ⊢
    linear_combination hn + h1 - h2 + h3 - N * e * c1 - N * e * c2 - aux_sym_10146 / 2 + aux_sym_10046 / 2
  refine ⟨fun N hN => ⟨2 * (2 * (N * (d * d')) * N₀) ^ 2, by positivity, fun K hK hd => ?_⟩,
    fun N hN => ⟨2 * (2 * (N * (d * d')) * N₀) ^ 2, by positivity, fun K hK hd => ?_⟩⟩
  · choose l hl e using fun j => (main N K hN hK hd _ (complex_mem_lem_73 N (aux_mem_lem_2402 (Pi.single j 1)))).1
    choose z hz using hl
    refine ⟨(Matrix.of z)ᵀ, ?_⟩
    ext i j
    have := congrFun (e j) i
    rw [← hz] at this
    simpa [mulVec, dotProduct, aux_eq_lem_4516, Pi.single_apply, aux_sym_7331] using this
  · choose z hz using eq_of_matrix_complex_lem_282 hN fun m hm => (main N K hN hK hd m hm).2
    exact ⟨(2 : ℤ) • Matrix.of z, by ext i j; simp [aux_sym_7331, hz, -zsmul_eq_mul]; ring⟩

def aux_sym_8878 (Ω : Matrix ι ι ℤ) (γ : Matrix ι ι ℂ) (b : Matrix ι ρ ℂ) (c : Matrix ρ ρ ℂ) : aux_sym_7414 ι ρ ℂ :=
  aux_sym_1455 γ b (-(bᵀ * aux_sym_9701 Ω * γ)) 1 (c - (2 : ℂ)⁻¹ • (bᵀ * aux_sym_9701 Ω * b))
omit [DecidableEq ι] in
theorem of_matrix_lem_253 {R : Type} [CommRing R] (a a' : Matrix ι ι R) (b b' : Matrix ι ρ R) (q q' : Matrix ρ ι R) (k k' : R)
    (c c' : Matrix ρ ρ R) : aux_sym_1455 a b q k c * aux_sym_1455 a' b' q' k' c' =
      aux_sym_1455 (a * a') (a * b' + b) (q * a' + k • q') (k * k') (q * b' + k • c' + c) := by
  ext (i | i | i) (j | j | j) <;> simp [aux_sym_1455, mul_apply, one_apply, add_assoc]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem of_matrix_complex_lem_118 {a a' : ℕ → Matrix ι ι ℂ} {b b' : ℕ → Matrix ι ρ ℂ} {q q' : ℕ → Matrix ρ ι ℂ} {k : ℕ → ℂ}
    {c c' : ℕ → Matrix ρ ρ ℂ} (h1 : aux_sym_10453 fun K => a K - a' K) (h2 : aux_sym_10453 fun K => b K - b' K) (h3 : aux_sym_10453 fun K => q K - q' K)
    (h4 : aux_sym_10453 fun K => c K - c' K) :
    aux_sym_10453 fun K => aux_sym_1455 (a K) (b K) (q K) (k K) (c K) - aux_sym_1455 (a' K) (b' K) (q' K) (k K) (c' K) := fun N hN => by
  obtain ⟨K₁, p1, h1⟩ := h1 N hN
  obtain ⟨K₂, p2, h2⟩ := h2 N hN
  obtain ⟨K₃, aux_sym_838, h3⟩ := h3 N hN
  obtain ⟨aux_sym_2985, aux_sym_2364, h4⟩ := h4 N hN
  refine ⟨K₁ * K₂ * (K₃ * aux_sym_2985), by positivity, fun K p d => ?_⟩
  obtain ⟨Z₁, e1⟩ := h1 K p (((Dvd.intro _ rfl).mul_right _).trans d)
  obtain ⟨Z₂, e2⟩ := h2 K p (((Dvd.intro_left _ rfl).mul_right _).trans d)
  obtain ⟨Z₃, aux_sym_7858⟩ := h3 K p (((Dvd.intro _ rfl).mul_left _).trans d)
  obtain ⟨h_step_2510, aux_sym_755⟩ := h4 K p (((Dvd.intro_left _ rfl).mul_left _).trans d)
  refine ⟨fromBlocks Z₁ (fromCols 0 Z₂) (fromRows Z₃ 0) (fromBlocks 0 h_step_2510 0 0), ?_⟩
  ext (i | i | i) (j | j | j) <;> first
    | exact congrFun (congrFun e1 i) j | exact congrFun (congrFun e2 i) j | exact congrFun (congrFun aux_sym_7858 i) j
    | exact congrFun (congrFun aux_sym_755 i) j | simp [aux_sym_1455, aux_sym_7331]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem of_matrix_complex_lem_23 {a : ℕ → Matrix ι ι ℂ} {b : ℕ → Matrix ι ρ ℂ} {q : ℕ → Matrix ρ ι ℂ} {c : ℕ → Matrix ρ ρ ℂ}
    (h1 : aux_sym_5701 a) (h2 : aux_sym_5701 b) (h3 : aux_sym_5701 q) (h4 : aux_sym_5701 c) : aux_sym_5701 fun K => aux_sym_1455 (a K) (b K) (q K) 1 (c K) := by
  obtain ⟨K₁, p1, h1⟩ := h1
  obtain ⟨K₂, p2, h2⟩ := h2
  obtain ⟨K₃, aux_sym_838, h3⟩ := h3
  obtain ⟨aux_sym_2985, aux_sym_2364, h4⟩ := h4
  refine ⟨K₁ * K₂ * K₃ * aux_sym_2985, by positivity, fun K => ?_⟩
  obtain ⟨Z₁, e1⟩ := h1 K
  obtain ⟨Z₂, e2⟩ := h2 K
  obtain ⟨Z₃, aux_sym_7858⟩ := h3 K
  obtain ⟨h_step_2510, aux_sym_755⟩ := h4 K
  simp only [← Matrix.ext_iff, aux_sym_7331, map_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 aux_sym_7858 aux_sym_755
  refine ⟨fromBlocks ((K₂ * K₃ * aux_sym_2985 : ℤ) • Z₁) (fromCols 0 ((K₁ * K₃ * aux_sym_2985 : ℤ) • Z₂)) (fromRows ((K₁ * K₂ * aux_sym_2985 : ℤ) • Z₃) 0)
    (fromBlocks (diagonal fun _ => K₁ * K₂ * K₃ * aux_sym_2985) ((K₁ * K₂ * K₃ : ℤ) • h_step_2510) 0 (diagonal fun _ => K₁ * K₂ * K₃ * aux_sym_2985)), ?_⟩
  ext (i | i | i) (j | j | j) <;> simp [aux_sym_1455, aux_sym_7331, -zsmul_eq_mul, ← e1, ← e2, ← aux_sym_7858, ← aux_sym_755, one_apply, diagonal_apply] <;> ring
theorem aux_sym_8341 (Z : ℕ → Matrix ι ι ℤ) : aux_sym_5701 fun K => aux_sym_9701 (Z K) := of_matrix_lem_231 Z
theorem of_matrix_complex_lem_80 {γ : ℕ → Matrix ι ι ℂ} {b : ℕ → Matrix ι ρ ℂ} {c : ℕ → Matrix ρ ρ ℂ} (h1 : aux_sym_5701 γ) (h2 : aux_sym_5701 b) (h3 : aux_sym_5701 c) :
    aux_sym_5701 fun K => aux_sym_8878 Ω (γ K) (b K) (c K) :=
  of_matrix_complex_lem_23 h1 h2 ((h2.T.mul (aux_sym_8341 fun _ => Ω)).mul h1).aux_sym_191
    (h3.aux_sym_60 (by simpa using ((h2.T.mul (aux_sym_8341 fun _ => Ω)).mul h2).aux_decl_448 two_pos))
theorem aux_sym_10006.aux_sym_10448 {Θ aux_sym_2771 : (ι → ℂ) → ℂ} {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ} {U : ℕ → aux_sym_7414 ι ρ ℤ}
    (M : aux_sym_10006 Ω σ Θ aux_sym_2771 v v' s s' U) (F : AuxNs781 Ω) {k : ℕ → ℤ} (hk : ∀ K : ℕ, 0 < K → σ (ex (1 / K)) = ex (k K / K)) :
    (aux_sym_10453 fun K => aux_sym_9701 (U K) - aux_sym_1455 (aux_sym_9701 (U K).toBlocks₁₁) (aux_sym_7331 (aux_sym_6889 (U K)))
      (-((aux_sym_7331 (aux_sym_6889 (U K)))ᵀ * aux_sym_9701 Ω * aux_sym_9701 (U K).toBlocks₁₁)) (k K) (aux_sym_7331 (aux_sym_2387 (U K)))) ∧
    (aux_sym_10453 fun K => (aux_sym_9701 (U K).toBlocks₁₁)ᵀ * aux_sym_9701 Ω * aux_sym_9701 (U K).toBlocks₁₁ - (k K : ℂ) • aux_sym_9701 Ω) ∧
    aux_sym_10453 fun K => aux_sym_7331 (aux_sym_2387 (U K)) - (aux_sym_7331 (aux_sym_2387 (U K)))ᵀ + (aux_sym_7331 (aux_sym_6889 (U K)))ᵀ * aux_sym_9701 Ω * aux_sym_7331 (aux_sym_6889 (U K)) := by
  choose! l a b c d using fun K (hK : 0 < K) => M.aux_sym_1319 F hK
  have e := fun K hK => zmod_eq_lem_229 hK ((a K hK).symm.trans (hk K hK))
  refine ⟨(aux_lem_5135 (B := fun K => aux_sym_5246 Ω _ _ (k K) _) fun K hK => aux_iff_lem_1224.2 ((aux_iff_lem_1224.1 (b K hK)).trans ?_)).congr
    fun K _ => by rw [← eq_of_matrix_lem_55]; rfl, (aux_lem_5135 (B := fun K => k K • Ω) fun K hK =>
      aux_iff_lem_1224.2 ((aux_iff_lem_1224.1 (c K hK)).trans ?_)).congr fun K _ => by rw [aux_lem_4235, aux_lem_4235, complex_eq_of_matrix_lem_22]; rfl,
    (aux_lem_5135 d).congr fun K _ => by rw [eq_of_matrix_lem_92, eq_of_matrix_lem_512, aux_lem_4235, aux_lem_4235, sub_neg_eq_add]; rfl⟩
  · simp only [aux_sym_5246, aux_eq_lem_4576, eq_of_matrix_ring_hom_lem_16, eq_intCast, e K hK]
  · rw [aux_eq_lem_2107, aux_eq_lem_2107, e K hK]
theorem of_matrix_complex_lem_17 {χ₁ χ₂ h_step_24045 h_step_33022 : (ι → ℤ) → ℂ} {J₁ J₂ J₁' h_step_24015 : Matrix ι ι ℝ} {h_step_39495 h_step_52831 h_step_2049 h_step_3305 : (ι → ℂ) → ℂ}
    (D₁ : aux_sym_2482 Ω χ₁ J₁ h_step_39495) (D₂ : aux_sym_2482 Ω χ₂ J₂ h_step_52831) (D₁' : aux_sym_2482 Ω h_step_24045 J₁' h_step_2049) (D₂' : aux_sym_2482 Ω h_step_33022 h_step_24015 h_step_3305)
    (F₂ : AuxNs6468 Ω h_step_52831) (F₂' : AuxNs6468 Ω h_step_3305) {v v' w w' b b' : Matrix ι ρ ℂ} {s s' t t' c c' : Matrix ρ ρ ℂ}
    {U₁ U₂ : ℕ → aux_sym_7414 ι ρ ℤ} (M₁ : aux_sym_10006 Ω σ h_step_39495 h_step_2049 v v' s s' U₁) (M₂ : aux_sym_10006 Ω σ h_step_52831 h_step_3305 w w' t t' U₂)
    {A A' : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (aux_sym_5952 : aux_sym_1372 A * J₁ = J₂ * aux_sym_1372 A)
    (hB : A'ᵀ * Ω * A' = ((D : ℤ) ^ 2) • Ω)
    (link : ∀ N, 0 < N → aux_sym_2711 N ((U₂ N).toBlocks₁₁ * A) (A' * (U₁ N).toBlocks₁₁)) {γ β : Matrix ι ι ℂ}
    (hγ : γ = (D : ℂ)⁻¹ • aux_sym_9701 A) (hβ : β = (D : ℂ)⁻¹ • aux_sym_9701 A') (h_step_11071 : aux_sym_2331 v') (h_step_15613 : aux_sym_2331 w) (aux_sym_7274 : aux_sym_2331 w')
    (hb : aux_sym_5701 fun _ => b) (hc : aux_sym_5701 fun _ => c) (sc : c.IsSymm) (sc' : c'.IsSymm) (hw : w = γ * v + b)
    (ht : t = s + (c + (2 : ℂ)⁻¹ • ((γ * v)ᵀ * aux_sym_9701 Ω * b - bᵀ * aux_sym_9701 Ω * (γ * v)))) (hw' : w' = β * v' + b')
    (ht' : t' = s' + (c' + (2 : ℂ)⁻¹ • ((β * v')ᵀ * aux_sym_9701 Ω * b' - b'ᵀ * aux_sym_9701 Ω * (β * v')))) :
    (aux_sym_5701 fun _ => b') ∧ (aux_sym_5701 fun _ => c') ∧ aux_sym_10453 fun K => aux_sym_9701 (U₂ K) * aux_sym_8878 Ω γ b c - aux_sym_8878 Ω β b' c' * aux_sym_9701 (U₁ K) := by
  have F := D₁.form
  obtain ⟨κ₁, V₁⟩ := M₁.am.val
  obtain ⟨κ₂, V₂⟩ := M₂.am.val
  obtain ⟨v₁, h₁, l₁⟩ := M₁.aux_decl_389 D₁' V₁
  obtain ⟨v₂, h₂, l₂⟩ := M₂.aux_decl_389 D₂' V₂
  choose! k hk using fun K (hK : 0 < K) => eq_of_ring_hom_complex_lem_43 σ hK
  have S : AuxNs3281 Ω σ h_step_52831 h_step_3305 _ κ₂ := ⟨⟨_, _, D₂⟩, ⟨_, _, D₂'⟩, h₂, v₂, F₂, F₂'⟩
  obtain ⟨e₃, h_step_30130⟩ := aux_lem_8010 D₁ D₂ D₁' D₂' h₁ h₂ v₁ v₂ (fun N _ _ _ _ _ hN => S.aux_lem_361 hN) hD hA aux_sym_5952 hB link hγ hβ h_step_11071 h_step_15613 aux_sym_7274
    hb hc hw (fun m => by
      simp only [ht, add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, eq_of_matrix_complex_lem_78,
        smul_eq_mul]
      linear_combination (1 / 2) * F.aux_lem_290 (b *ᵥ m) ((γ * v) *ᵥ m)) hk l₁ l₂ fun _ => rfl
  obtain ⟨n₁, -, f₁⟩ := M₁.aux_sym_10448 F hk
  obtain ⟨n₂, e₄, f₂⟩ := M₂.aux_sym_10448 F hk
  have e₁ : aux_sym_10453 fun K => aux_sym_9701 (U₂ K).toBlocks₁₁ * γ - β * aux_sym_9701 (U₁ K).toBlocks₁₁ :=
    ((aux_lem_5135 link).aux_decl_448 hD).congr fun K _ => by rw [hγ, hβ, aux_lem_4235, aux_lem_4235, smul_sub, mul_smul_comm, smul_mul_assoc]; rfl
  have h_step_55896 : aux_sym_5701 fun _ : ℕ => γ := hγ ▸ (aux_sym_8341 fun _ => A).aux_decl_448 hD
  have h_step_33307 : aux_sym_5701 fun _ : ℕ => β := hβ ▸ (aux_sym_8341 fun _ => A').aux_decl_448 hD
  have sβ : ∀ {a : Type} (Z : Matrix ι a ℂ), βᵀ * (aux_sym_9701 Ω * (β * Z)) = aux_sym_9701 Ω * Z := fun Z => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hβ, complex_eq_of_matrix_lem_8 hD hB]
  have hO : (aux_sym_9701 Ω)ᵀ = -aux_sym_9701 Ω := by rw [← eq_of_matrix_lem_410, F.aux_sym_3752, map_neg]
  have aux_sym_7225 := aux_sym_8341 fun _ => Ω
  have bu := aux_sym_8341 fun K => (U₁ K).toBlocks₁₁
  have h_step_5063 := aux_sym_8341 fun K => (U₂ K).toBlocks₁₁
  have aux_sym_768 := of_matrix_lem_231 fun K => aux_sym_6889 (U₁ K)
  have aux_sym_4699 := of_matrix_lem_231 fun K => aux_sym_6889 (U₂ K)
  have aux_sym_10347 := of_matrix_lem_231 fun K => aux_sym_2387 (U₁ K)
  have aux_sym_2622 := of_matrix_lem_231 fun K => aux_sym_2387 (U₂ K)
  simp only [hw', ht', add_sub_cancel_left] at e₃ h_step_30130
  have aux_sym_9583 := aux_sym_4699.add (h_step_5063.mul hb)
  have aux_sym_6002 := of_matrix_complex_lem_73 e₃ (aux_sym_9583.aux_sym_60 (h_step_33307.mul aux_sym_768))
  have h_step_34200 := aux_sym_6002.add (h_step_33307.mul aux_sym_768)
  have h_step_34857 : aux_sym_10453 fun K => (-((aux_sym_7331 (aux_sym_6889 (U₂ K)))ᵀ * aux_sym_9701 Ω * aux_sym_9701 (U₂ K).toBlocks₁₁) * b +
      (k K : ℂ) • (c - (2 : ℂ)⁻¹ • (bᵀ * aux_sym_9701 Ω * b)) + aux_sym_7331 (aux_sym_2387 (U₂ K))) -
      (-(b'ᵀ * aux_sym_9701 Ω * β) * aux_sym_7331 (aux_sym_6889 (U₁ K)) + (1 : ℂ) • aux_sym_7331 (aux_sym_2387 (U₁ K)) + (c' - (2 : ℂ)⁻¹ • (b'ᵀ * aux_sym_9701 Ω * b'))) :=
    ((((((h_step_30130.aux_sym_60 ((e₃.T.mul aux_sym_7225).mul h_step_34200)).aux_sym_60 ((aux_sym_9583.T.mul aux_sym_7225).aux_lem_33492 e₃)).add f₁).aux_sym_60 f₂).aux_sym_60
      ((hb.T.aux_lem_33492 e₄).mul hb)).aux_decl_448 two_pos).aux_sym_191.congr fun K _ => by
      simp only [transpose_add, transpose_sub, transpose_mul, transpose_smul, transpose_transpose, hO, sc.eq, sc'.eq,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_assoc, sβ, Nat.cast_ofNat]
      module
  have aux_sym_8482 : ∀ {X : ℕ → Matrix ρ ρ ℂ}, aux_sym_5701 X → aux_sym_5701 fun K => (2 : ℂ)⁻¹ • X K := fun h => by simpa using h.aux_decl_448 two_pos
  have h_step_42661 : aux_sym_5701 fun _ : ℕ => c' := of_matrix_complex_lem_73 (h_step_34857.aux_sym_191.congr fun K _ => by module)
    (((((((aux_sym_4699.T.mul aux_sym_7225).mul h_step_5063).aux_sym_191.mul hb).add ((hc.aux_sym_60 (aux_sym_8482 ((hb.T.mul aux_sym_7225).mul hb))).aux_sym_128 k)).add aux_sym_2622).aux_sym_60
      ((((aux_sym_6002.T.mul aux_sym_7225).mul h_step_33307).aux_sym_191.mul aux_sym_768).add aux_sym_10347)).add (aux_sym_8482 ((aux_sym_6002.T.mul aux_sym_7225).mul aux_sym_6002)))
  refine ⟨aux_sym_6002, h_step_42661, (((n₂.mul (of_matrix_complex_lem_80 h_step_55896 hb hc)).aux_sym_60 ((of_matrix_complex_lem_80 h_step_33307 aux_sym_6002 h_step_42661).aux_lem_33492 n₁)).add (of_matrix_complex_lem_118 (k := fun K => k K) e₁
    (e₃.aux_sym_191.congr fun K _ => ?_) ((((((e₃.T.mul aux_sym_7225).mul h_step_33307).mul bu).aux_sym_60 ((aux_sym_9583.T.mul aux_sym_7225).aux_lem_33492 e₁)).add
      ((hb.T.aux_lem_33492 e₄).mul h_step_55896)).congr fun K _ => ?_) h_step_34857)).congr fun K _ => by
      rw [sub_mul, mul_sub, aux_sym_8878, aux_sym_8878, of_matrix_lem_253, of_matrix_lem_253, mul_one, one_mul, sub_sub_sub_comm, sub_add_cancel]⟩
  · module
  · simp only [transpose_add, transpose_sub, transpose_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, sβ]
    module

end aux_sym_9078.AuxNs6879
