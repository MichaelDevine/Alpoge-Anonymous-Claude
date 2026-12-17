import Proofs.Polynomial.PolyMatrixDetEq6
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.AuxNs6879
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ aux_sym_2771 : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ}

theorem aux_sym_2482.eq_of_complex_lem_873 (D : aux_sym_2482 Ω χ J Θ) (x : ι → ℂ) (m : ι → ℤ) :
    L Ω (x + aux_sym_7755 m) Θ = (ex (-aux_sym_165 Ω x (aux_sym_7755 m) / 2) * χ m) • L Ω x Θ := by
  have := eq_of_matrix_complex_lem_171 D.form x (aux_sym_7755 m) Θ
  rw [D.law, map_smul] at this
  rw [mul_smul, this, smul_smul, ← aux_lem_32162, neg_div, neg_add_cancel, aux_eq_lem_5043, one_smul]
theorem aux_sym_2482.complex_eq_lem_270 (D : aux_sym_2482 Ω χ J Θ) {N : ℕ} {x v : ι → ℂ} (hx : (N : ℂ) • x ∈ aux_sym_1357 ι) (aux_sym_6589 : v ∈ aux_sym_1357 ι) :
    L Ω (x + (2 * N : ℂ) • v) Θ = L Ω x Θ := by
  obtain ⟨n, hn⟩ := eq_of_matrix_complex_lem_115 Ω hx aux_sym_6589
  obtain ⟨m, hm⟩ := complex_mem_lem_73 N aux_sym_6589
  rw [mul_smul, two_smul, ← hm, ← map_add, D.eq_of_complex_lem_873, D.aux_eq_lem_14586, map_add, aux_eq_lem_13934, hm, aux_eq_lem_3091, ← aux_eq_lem_3684, hn,
    eq_of_complex_lem_13 (b := 0) (-n) (by push_cast; ring), aux_eq_lem_5043, one_mul, one_smul]
theorem aux_sym_2482.eq_of_matrix_complex_lem_83 (D : aux_sym_2482 Ω χ J Θ) {N N' : ℕ} {X Y : Matrix ι ι ℤ} (h : aux_sym_2711 N' X Y) (hd : 2 * N ^ 2 ∣ N')
    {x : ι → ℂ} (hx : (N : ℂ) • x ∈ aux_sym_1357 ι) : L Ω (aux_sym_9701 X *ᵥ x) Θ = L Ω (aux_sym_9701 Y *ᵥ x) Θ := by
  obtain ⟨v, aux_sym_6589, e⟩ := h.complex_eq_of_matrix_lem_55 hd hx
  rw [e, D.complex_eq_lem_270 (mem_of_matrix_complex_lem_14 Y hx) aux_sym_6589]
theorem aux_lem_32310 {N N' : ℕ} (h : N ∣ N') : 2 * N ^ 2 ∣ 2 * N' ^ 2 := Nat.mul_dvd_mul_left 2 (pow_dvd_pow_of_dvd h 2)
theorem mem_of_complex_lem_132 {c : ℂ} {x y : ι → ℂ} (hx : c • x ∈ aux_sym_1357 ι) (hy : c • y ∈ aux_sym_1357 ι) : c • (x + y) ∈ aux_sym_1357 ι := by
  rw [smul_add]; exact add_mem hx hy
def Val (σ : ℂ ≃+* ℂ) (Θ aux_sym_2771 : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (κ : ℂ) : Prop :=
  κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y, (N : ℂ) • y ∈ aux_sym_1357 ι → σ (Θ y) = κ * aux_sym_2771 (aux_sym_9701 (u N') *ᵥ y)
def aux_sym_5904 (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ aux_sym_2771 : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (N : ℕ) (y y' : ι → ℂ) (c : ℂ) : Prop :=
  ∀ x, (N : ℂ) • x ∈ aux_sym_1357 ι → σ (L Ω x Θ y) = c * L Ω (aux_sym_9701 (u (2 * N ^ 2)) *ᵥ x) aux_sym_2771 y'
variable {N : ℕ} {y y' : ι → ℂ} {c κ : ℂ}
theorem Val.pm (h : Val σ Θ aux_sym_2771 u κ) (hN : 0 < N) : aux_sym_5904 Ω σ Θ aux_sym_2771 u N 0 0 κ := fun x hx => by
  simpa [eq_of_matrix_complex_lem, aux_lem_22036, aux_eq_lem_5043] using h.2 N _ (by positivity) dvd_rfl x hx
theorem aux_sym_5904.at (p : aux_sym_5904 Ω σ Θ aux_sym_2771 u N y y' c) (h : AuxNs4148 Ω σ Θ aux_sym_2771 u) (D' : aux_sym_2482 Ω χ' J' aux_sym_2771) (hN : 0 < N) {M M' : ℕ}
    (hd : M ∣ N) (h0 : 0 < M') (hd' : 2 * M ^ 2 ∣ M') {x : ι → ℂ} (hx : (M : ℂ) • x ∈ aux_sym_1357 ι) :
    σ (L Ω x Θ y) = c * L Ω (aux_sym_9701 (u M') *ᵥ x) aux_sym_2771 y' := by
  rw [p x (aux_sym_5266 hd hx), ← D'.eq_of_matrix_complex_lem_83 (h.aux_sym_6375 _ _ (by positivity) (aux_lem_32310 hd)) dvd_rfl hx,
    D'.eq_of_matrix_complex_lem_83 (h.aux_sym_6375 _ _ h0 hd') dvd_rfl hx]
theorem aux_sym_5904.aux_sym_148 (p : aux_sym_5904 Ω σ Θ aux_sym_2771 u N y y' c) (h : AuxNs4148 Ω σ Θ aux_sym_2771 u) (D' : aux_sym_2482 Ω χ' J' aux_sym_2771) (hN : 0 < N) {M : ℕ}
    (hd : M ∣ N) : aux_sym_5904 Ω σ Θ aux_sym_2771 u M y y' c := fun _ hx =>
  p.at h D' hN hd (by have := Nat.pos_of_dvd_of_pos hd hN; positivity) dvd_rfl hx
theorem aux_sym_5904.aux_sym_2217 (p : aux_sym_5904 Ω σ Θ aux_sym_2771 u N y y' c) (h : AuxNs4148 Ω σ Θ aux_sym_2771 u) (F : AuxNs781 Ω) (hN : 0 < N) {t x : ι → ℂ}
    (ht : (N : ℂ) • t ∈ aux_sym_1357 ι) (hx : (N : ℂ) • x ∈ aux_sym_1357 ι) : σ (L Ω t (L Ω x Θ) y) =
      c * L Ω (aux_sym_9701 (u (2 * N ^ 2)) *ᵥ t) (L Ω (aux_sym_9701 (u (2 * N ^ 2)) *ᵥ x) aux_sym_2771) y' := by
  have e : ∀ a b, aux_sym_165 Ω a b = -aux_sym_165 Ω b a := fun a b => eq_neg_of_add_eq_zero_left (F.aux_lem_290 a b)
  rw [eq_of_matrix_complex_lem_171 F, eq_of_matrix_complex_lem_171 F, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, p _ (mem_of_complex_lem_132 ht hx), e t, e (_ *ᵥ t),
    h.eq_of_complex_lem_746 (by positivity) dvd_rfl hx ht, mulVec_add, mul_left_comm]
theorem aux_sym_5904.aux_sym_79 (p : aux_sym_5904 Ω σ Θ aux_sym_2771 u N y y' c) (h : AuxNs4148 Ω σ Θ aux_sym_2771 u) (F : AuxNs781 Ω) (hN : 0 < N) {t : ι → ℂ}
    (ht : (N : ℂ) • t ∈ aux_sym_1357 ι) : aux_sym_5904 Ω σ Θ aux_sym_2771 u N (y + t) (y' + aux_sym_9701 (u (2 * N ^ 2)) *ᵥ t)
      (c * ex (-aux_sym_165 Ω (aux_sym_9701 (u (2 * N ^ 2)) *ᵥ t) y' / 2) / σ (ex (-aux_sym_165 Ω t y / 2))) := fun x hx => by
  have := p.aux_sym_2217 h F hN ht hx
  rw [eq_of_matrix_complex_lem, eq_of_matrix_complex_lem _ (_ *ᵥ t), map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((map_ne_zero σ).2 (aux_ne_zero_lem_866 _)), mul_comm, this, mul_assoc]
theorem aux_sym_5904.shift (p : aux_sym_5904 Ω σ Θ aux_sym_2771 u (2 * N) y y' c) (D' : aux_sym_2482 Ω χ' J' aux_sym_2771) {v : ι → ℂ} (aux_sym_6589 : v ∈ aux_sym_1357 ι) :
    aux_sym_5904 Ω σ Θ aux_sym_2771 u (2 * N) y (y' + (2 * N : ℂ) • v) (c * ex (-(N * aux_sym_165 Ω v y'))) := fun x hx => by
  obtain ⟨n, hn⟩ := eq_of_matrix_complex_lem_115 Ω aux_sym_6589 (mem_of_matrix_complex_lem_14 (u (2 * (2 * N) ^ 2)) hx)
  rw [p x hx]
  generalize aux_sym_9701 _ *ᵥ x = z at hn
  rw [eq_of_matrix_complex_lem, eq_of_matrix_complex_lem, add_right_comm, mul_smul, D'.aux_decl_825 (complex_mem_lem_73 N aux_sym_6589), mul_assoc c, ← mul_assoc (ex _) (ex _),
    ← mul_assoc (_ * _) (ex _), ← aux_lem_32162, ← aux_lem_32162]
  congr 2
  refine eq_of_complex_lem_13 (-n) ?_
  simp only [aux_eq_lem_13934, aux_eq_lem_3684, aux_eq_lem_3091] at hn ⊢
  push_cast at hn ⊢
  linear_combination -hn + N * D'.form.aux_lem_290 z v

def matrixRingHomComplexDef_9 (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ aux_sym_2771 : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) : Prop :=
  ∃ f', aux_sym_10343 f' ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ∣ N → 0 < N → (∀ y y' c, aux_sym_5904 Ω σ Θ aux_sym_2771 u N y y' c → aux_sym_5904 Ω σ f f' u N y y' c) ∧
    ∀ y, (N : ℂ) • y ∈ aux_sym_1357 ι → ∀ v ∈ aux_sym_1357 ι, f' (y + (2 * N : ℂ) • v) = f' y
theorem AuxNs4148.aux_sym_8888 (h : AuxNs4148 Ω σ Θ aux_sym_2771 u) (D : aux_sym_2482 Ω χ' J' aux_sym_2771) {f : (ι → ℂ) → ℂ}
    (hf : f ∈ Submodule.span ℂ {f | ∃ x, aux_sym_3382 x ∧ f = L Ω x Θ}) : matrixRingHomComplexDef_9 Ω σ Θ aux_sym_2771 u f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x, ⟨d, hd, hx⟩, rfl⟩ := hf
    have hx' := mem_of_matrix_complex_lem_14 (u (2 * d ^ 2)) hx
    refine ⟨_, (mem_of_matrix_complex_lem_19 D.form D.aux_sym_5811 (aux_sym_9701 (u (2 * d ^ 2)) *ᵥ x)).1, d, hd, fun N h1 hN =>
      ⟨fun y y' c p t ht => ?_, fun y hy v aux_sym_6589 => ?_⟩⟩
    · rw [p.aux_sym_2217 h D.form hN ht (aux_sym_5266 h1 hx), D.eq_of_matrix_complex_lem_83 (h.aux_sym_6375 _ _ (by positivity) (aux_lem_32310 h1)) dvd_rfl hx]
    · obtain ⟨n, hn⟩ := eq_of_matrix_complex_lem_115 Ω (aux_sym_5266 h1 hx') aux_sym_6589
      rw [eq_of_matrix_complex_lem, eq_of_matrix_complex_lem, add_right_comm, D.aux_sym_5201 (mem_of_complex_lem_132 hy (aux_sym_5266 h1 hx')) aux_sym_6589]
      congr 1
      refine (eq_of_complex_lem_13 n ?_).symm
      simp only [aux_eq_lem_13934, aux_eq_lem_3684, aux_eq_lem_3091] at hn ⊢
      linear_combination hn
  | zero => exact ⟨0, complex_lem_36 0, 1, one_pos, fun N _ _ => ⟨fun _ _ _ _ _ _ => by simp, by simp⟩⟩
  | add f g _ _ h h' =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    obtain ⟨g', hg', N₁, h1, h'⟩ := h'
    refine ⟨f' + g', hf'.add hg', N₀ * N₁, by positivity, fun N a b => ?_⟩
    obtain ⟨p, q⟩ := h N ((Dvd.intro _ rfl).trans a) b
    obtain ⟨p', q'⟩ := h' N ((Dvd.intro_left _ rfl).trans a) b
    exact ⟨fun y y' c r x hx => by simp only [Pi.add_apply, map_add, p y y' c r x hx, p' y y' c r x hx, mul_add],
      fun y hy v aux_sym_6589 => by simp only [Pi.add_apply, q y hy v aux_sym_6589, q' y hy v aux_sym_6589]⟩
  | smul a f _ h =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    refine ⟨σ a • f', (complex_lem_36 _).mul hf', N₀, h0, fun N a b => ?_⟩
    obtain ⟨p, q⟩ := h N a b
    exact ⟨fun y y' c r x hx => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, p y y' c r x hx, mul_left_comm],
      fun y hy v aux_sym_6589 => by simp only [Pi.smul_apply, q y hy v aux_sym_6589]⟩

theorem aux_lem_14999 {χ₁ χ₂ h_step_24045 h_step_33022 : (ι → ℤ) → ℂ} {J₁ J₂ J₁' h_step_24015 : Matrix ι ι ℝ} {h_step_39495 h_step_52831 h_step_2049 h_step_3305 : (ι → ℂ) → ℂ}
    {u₁ aux_sym_2424 : ℕ → Matrix ι ι ℤ} (D₁ : aux_sym_2482 Ω χ₁ J₁ h_step_39495) (D₂ : aux_sym_2482 Ω χ₂ J₂ h_step_52831) (D₁' : aux_sym_2482 Ω h_step_24045 J₁' h_step_2049)
    (D₂' : aux_sym_2482 Ω h_step_33022 h_step_24015 h_step_3305) (h₁ : AuxNs4148 Ω σ h_step_39495 h_step_2049 u₁) (h₂ : AuxNs4148 Ω σ h_step_52831 h_step_3305 aux_sym_2424) {κ₁ κ₂ : ℂ}
    (v₁ : Val σ h_step_39495 h_step_2049 u₁ κ₁) (v₂ : Val σ h_step_52831 h_step_3305 aux_sym_2424 κ₂) {A B : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D)
    (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (aux_sym_5952 : aux_sym_1372 A * J₁ = J₂ * aux_sym_1372 A) (hB : Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω)
    (link : ∀ N, 0 < N → aux_sym_2711 N (aux_sym_2424 N * A) (B * u₁ N)) : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N : ℕ) y y' c, 0 < N →
      aux_sym_5904 Ω σ h_step_39495 h_step_2049 u₁ (N * N₀) y y' c →
      aux_sym_5904 Ω σ h_step_52831 h_step_3305 aux_sym_2424 N ((D : ℂ)⁻¹ • aux_sym_9701 A *ᵥ y) ((D : ℂ)⁻¹ • aux_sym_9701 B *ᵥ y') (c * κ₂ / κ₁) := by
  have hF := D₁.form
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha := complex_eq_of_matrix_lem_8 hD hA
  have hβ := complex_eq_of_matrix_lem_8 hD hB
  simp only [← smul_mulVec]
  set a := (D : ℂ)⁻¹ • aux_sym_9701 A with aux_sym_5150
  set β := (D : ℂ)⁻¹ • aux_sym_9701 B with h_step_38061
  obtain ⟨aux_sym_7635, aux_sym_4725⟩ := aux_lem_970 hF ha
  have h_step_54974 : -(aux_sym_9701 Ω * aᵀ * aux_sym_9701 Ω) = (D : ℂ)⁻¹ • aux_sym_9701 (-(Ω * Aᵀ * Ω)) := by simp [aux_sym_5150, eq_of_matrix_lem_410]
  rw [h_step_54974] at aux_sym_7635 aux_sym_4725
  generalize -(Ω * Aᵀ * Ω) = A' at aux_sym_7635 aux_sym_4725
  set a' := (D : ℂ)⁻¹ • aux_sym_9701 A' with h_step_47459
  have ha' : a'ᵀ * aux_sym_9701 Ω * a' = aux_sym_9701 Ω := by
    calc a'ᵀ * aux_sym_9701 Ω * a' = (a * a')ᵀ * aux_sym_9701 Ω * (a * a') := by
          conv_lhs => rw [← ha]
          rw [transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [aux_sym_4725]; simp
  have h_step_6214 : a * aux_sym_267 J₁ = aux_sym_267 J₂ * a := by
    rw [aux_sym_5150, smul_mul_assoc, mul_smul_comm, ← aux_eq_lem_13068, ← map_mul, ← map_mul, aux_sym_5952]
  have h_step_25875 : a' * aux_sym_267 J₂ = aux_sym_267 J₁ * a' := by
    rw [← mul_one (a' * _), ← aux_sym_4725, ← mul_assoc, mul_assoc a', ← h_step_6214, ← mul_assoc, aux_sym_7635, one_mul]
  have hp := D₂.proj (mem_of_matrix_complex_lem_15 ha' h_step_25875 D₁.aux_sym_5811) (fun h => D₁.ne (funext fun y => by
      simpa [aux_sym_7635] using congrFun h (a *ᵥ y))) hD (fun m => funext fun y => by
    have : a' *ᵥ aux_sym_7755 (((2 * D : ℕ) : ℤ) • m) = aux_sym_7755 (A' *ᵥ m + A' *ᵥ m) := by
      rw [complex_eq_lem_731, h_step_47459, mulVec_smul, smul_mulVec, smul_smul, eq_of_matrix_lem_315, map_add, ← two_smul ℂ]
      congr 1; push_cast; field_simp
    rw [eq_of_matrix_complex_lem_94 ha', this, D₁.law, D₁.aux_eq_lem_14586, one_smul])
  obtain ⟨G, hG, N₀, hN₀, hrel⟩ := h₁.aux_sym_8888 D₁' (f := fun y => h_step_52831 (a *ᵥ y)) (by
    have := Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft ℂ ℂ fun y => a *ᵥ y) hp
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨a' *ᵥ x, by rw [h_step_47459, smul_mulVec]; exact (hx.mul _).aux_decl_448 hD, funext fun y => ?_⟩
    rw [LinearMap.funLeft_apply, eq_of_matrix_complex_lem_94 ha', mulVec_mulVec, aux_sym_7635, one_mulVec])
  obtain ⟨w, -, hw⟩ := h₁.aux_decl_130 D₁'
  have aux_sym_3246 : G = (κ₂ / κ₁) • fun y => h_step_3305 (β *ᵥ y) := by
    refine funext (aux_sym_10343.aux_lem_537 hG ((complex_lem_36 _).mul (by simpa using D₂'.aux_sym_5811.1.comp β.mulVecLin 0)) fun t ht => ?_)
    obtain ⟨N, hN, ht⟩ := ht.aux_decl_448 hD
    replace ht := aux_sym_5266 (Dvd.intro N₀ rfl) ht
    have hN' : 0 < N * N₀ := by positivity
    have c : 0 < 2 * (N * N₀) ^ 2 := by positivity
    have ht' : ((N * N₀ : ℕ) : ℂ) • t ∈ aux_sym_1357 ι := by
      have := complex_mem_lem_73 D ht; rwa [smul_comm, smul_inv_smul₀ h0] at this
    obtain ⟨r1, r2⟩ := hrel _ (Dvd.intro_left _ rfl) hN'
    have e1 := r1 _ _ _ (v₁.pm hN') _ (mem_of_matrix_complex_lem_14 (w (2 * (N * N₀) ^ 2)) ht')
    obtain ⟨v, aux_sym_6589, e⟩ := (aux_iff_lem_1224.2 (by simpa using (hw _ c).2) : aux_sym_2711 _ (u₁ _ * w _) 1).complex_eq_of_matrix_lem_55 dvd_rfl ht'
    obtain ⟨v', hv', e'⟩ := (aux_iff_lem_1224.2 (by
      rw [map_mul, aux_iff_lem_1224.1 (link _ c), map_mul, mul_assoc, (hw _ c).2, mul_one]) :
        aux_sym_2711 (2 * (N * N₀) ^ 2) (aux_sym_2424 (2 * (N * N₀) ^ 2) * A * w (2 * (N * N₀) ^ 2)) B).complex_eq_of_matrix_lem_55 dvd_rfl ht
    have e2 := v₂.2 _ _ c dvd_rfl _ (mem_of_matrix_complex_lem_14 A (mem_of_matrix_complex_lem_14 (w (2 * (N * N₀) ^ 2)) ht))
    rw [mulVec_mulVec _ (aux_sym_9701 (aux_sym_2424 _)), mulVec_mulVec _ (_ * _), ← map_mul, ← map_mul, e', D₂'.aux_sym_5201 (mem_of_matrix_complex_lem_14 _ ht) hv',
      mulVec_smul, mulVec_smul, mulVec_smul, ← smul_mulVec, ← smul_mulVec] at e2
    simp only [eq_of_matrix_complex_lem, aux_lem_22036, neg_zero, zero_div, aux_eq_lem_5043, one_mul, zero_add] at e1
    rw [mulVec_mulVec _ (aux_sym_9701 (u₁ _)), ← map_mul, e, map_one, one_mulVec, r2 _ ht' v aux_sym_6589, e2] at e1
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v₁.1, e1, mul_comm]
  refine ⟨D * D * N₀, by positivity, fun N y y' c hN p x hx => ?_⟩
  have hN' : 0 < N * (D * D * N₀) := by positivity
  have hz : ((N * (D * D * N₀) : ℕ) : ℂ) • (D : ℂ)⁻¹ • a' *ᵥ x ∈ aux_sym_1357 ι := by
    have := complex_mem_lem_73 N₀ (mem_of_matrix_complex_lem_14 A' hx)
    rw [h_step_47459, smul_mulVec]; simp only [smul_smul] at this ⊢
    convert this using 2; push_cast; field_simp
  have hz' : ((N * (D * D * N₀) : ℕ) : ℂ) • a' *ᵥ x ∈ aux_sym_1357 ι := by
    have := complex_mem_lem_73 D hz; rwa [smul_comm, smul_inv_smul₀ h0] at this
  have e1 := (hrel _ ((Dvd.intro_left _ rfl).mul_left _) hN').1 _ _ _ p _ hz'
  have e2 := D₂'.eq_of_matrix_complex_lem_83 (link _ (by positivity)) dvd_rfl hz
  rw [map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_smul (aux_sym_9701 A), mulVec_smul (aux_sym_9701 (u₁ _)),
    mulVec_smul (aux_sym_9701 B), ← smul_mulVec, ← smul_mulVec, mulVec_mulVec x a, aux_sym_4725, one_mulVec] at e2
  rw [eq_of_matrix_complex_lem_94 ha, mulVec_mulVec, aux_sym_4725, one_mulVec, aux_sym_3246, map_smul, Pi.smul_apply, eq_of_matrix_complex_lem_94 hβ, ← e2,
    ← D₂'.eq_of_matrix_complex_lem_83 (h₂.aux_sym_6375 _ _ (by positivity) (aux_lem_32310 (Dvd.intro _ rfl))) dvd_rfl hx] at e1
  rw [e1, smul_eq_mul]; ring

theorem of_complex_lem_590 (f f' : (ι → ℂ) → ℂ) (x y : ι ⊕ ι → ℂ) :
    L (fromBlocks Ω 0 0 Ω) x (fun y => f (y ∘ .inl) * f' (y ∘ .inr)) y =
      L Ω (x ∘ .inl) f (y ∘ .inl) * L Ω (x ∘ .inr) f' (y ∘ .inr) := by
  rw [eq_of_matrix_complex_lem, eq_of_matrix_complex_lem, eq_of_matrix_complex_lem, eq_of_complex_lem_372, neg_add, add_div, aux_lem_32162, mul_mul_mul_comm]; rfl
theorem eq_of_matrix_lem_542 (a b c d : Matrix ι ι ℤ) : aux_sym_9701 (fromBlocks a b c d) = fromBlocks (aux_sym_9701 a) (aux_sym_9701 b) (aux_sym_9701 c) (aux_sym_9701 d) := by
  ext (i | i) (j | j) <;> rfl
theorem complex_iff_lem_70 {p p' q q' : ι → ℂ} : aux_sym_5904 (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr))
    (fun y => aux_sym_2771 (y ∘ .inl) * aux_sym_2771 (y ∘ .inr)) (fun N => fromBlocks (u N) 0 0 (u N)) N (Sum.elim p q) (Sum.elim p' q') c ↔
    ∀ x z, (N : ℂ) • x ∈ aux_sym_1357 ι → (N : ℂ) • z ∈ aux_sym_1357 ι → σ (L Ω x Θ p) * σ (L Ω z Θ q) =
      c * (L Ω (aux_sym_9701 (u (2 * N ^ 2)) *ᵥ x) aux_sym_2771 p' * L Ω (aux_sym_9701 (u (2 * N ^ 2)) *ᵥ z) aux_sym_2771 q') := by
  simp only [aux_sym_5904, of_complex_lem_590, eq_of_matrix_lem_542, map_zero, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, map_mul,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  refine ⟨fun h x z ⟨m, hm⟩ ⟨n, hn⟩ => h (Sum.elim x z) ⟨Sum.elim m n, ?_⟩, fun h x ⟨m, hm⟩ =>
    h _ _ ⟨m ∘ .inl, funext fun i => congrFun hm (.inl i)⟩ ⟨m ∘ .inr, funext fun i => congrFun hm (.inr i)⟩⟩
  ext (i | i)
  exacts [congrFun hm i, congrFun hn i]
theorem aux_sym_5904.aux_decl_100 {q q' : ι → ℂ} {d : ℂ} (h : aux_sym_5904 Ω σ Θ aux_sym_2771 u N y y' c) (h' : aux_sym_5904 Ω σ Θ aux_sym_2771 u N q q' d) :
    aux_sym_5904 (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr)) (fun y => aux_sym_2771 (y ∘ .inl) * aux_sym_2771 (y ∘ .inr))
      (fun N => fromBlocks (u N) 0 0 (u N)) N (Sum.elim y q) (Sum.elim y' q') (c * d) :=
  complex_iff_lem_70.2 fun x z hx hz => by rw [h x hx, h' z hz]; ring
theorem eq_of_complex_lem_633 {p p' q q' : ι → ℂ} (h : aux_sym_5904 (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr))
    (fun y => aux_sym_2771 (y ∘ .inl) * aux_sym_2771 (y ∘ .inr)) (fun N => fromBlocks (u N) 0 0 (u N)) N (Sum.elim p q) (Sum.elim p' q') c)
    (h1 : ∃ x, (N : ℂ) • x ∈ aux_sym_1357 ι ∧ L Ω x Θ p ≠ 0) (h2 : ∃ x, (N : ℂ) • x ∈ aux_sym_1357 ι ∧ L Ω x Θ q ≠ 0) :
    ∃ a b, aux_sym_5904 Ω σ Θ aux_sym_2771 u N p p' a ∧ aux_sym_5904 Ω σ Θ aux_sym_2771 u N q q' b ∧ a * b = c := by
  obtain ⟨x₀, hx, h1⟩ := h1
  obtain ⟨z₀, hz, h2⟩ := h2
  rw [← map_ne_zero σ] at h1 h2
  replace h := complex_iff_lem_70.1 h
  refine ⟨c * L Ω (aux_sym_9701 (u (2 * N ^ 2)) *ᵥ z₀) aux_sym_2771 q' / σ (L Ω z₀ Θ q), c * L Ω (aux_sym_9701 (u (2 * N ^ 2)) *ᵥ x₀) aux_sym_2771 p' / σ (L Ω x₀ Θ p),
    fun x a => ?_, fun z a => ?_, ?_⟩ <;> field_simp
  · linear_combination h x z₀ a hz
  · linear_combination h x₀ z hx a
  · linear_combination -c * h x₀ z₀ hx hz
theorem aux_sym_5904.const {c' : ℂ} (h : aux_sym_5904 Ω σ Θ aux_sym_2771 u N y y' c) (h' : aux_sym_5904 Ω σ Θ aux_sym_2771 u N y y' c')
    (h1 : ∃ x, (N : ℂ) • x ∈ aux_sym_1357 ι ∧ L Ω x Θ y ≠ 0) : c ≠ 0 ∧ c = c' := by
  obtain ⟨x, hx, h1⟩ := h1
  rw [← map_ne_zero σ, h x hx] at h1
  exact ⟨left_ne_zero_of_mul h1, mul_right_cancel₀ (right_ne_zero_of_mul h1) ((h x hx).symm.trans (h' x hx))⟩

end aux_sym_9078.AuxNs6879
