import Proofs.Calculus.ComplexDerivCompactDefs
import Proofs.Matrix.MatrixDetComplex18

namespace AuxNs2315

variable {σ α β γ S : Type} [Fintype σ] [Fintype α] [Fintype β] [Fintype γ] [Fintype S] {k m : ℕ}
  (X : AuxNs4684 σ α β γ S k m)

private theorem ne_zero_of_complex_lem_46 (d : σ →₀ ℕ) (ξ : σ → ℂ) : auxDef_10911 d ξ ≠ 0 := Complex.exp_ne_zero _

private theorem prod_exists_of_complex_lem {ι : Type} [Fintype ι] {H : Set (σ → ℂ)} {F : ι → (σ → ℂ) → ℂ}
    (h : ∀ i, ∃ B, AuxNs5558 H B (F i)) : ∃ B, AuxNs5558 H B fun ξ => ∏ i, F i ξ := by
  choose B hB using h
  obtain ⟨A, hA⟩ := Finite.exists_le B
  exact ⟨_, AuxNs5558.aux_decl_100 fun i _ => (hB i).mono (hA i)⟩

private theorem norm_exp_le_of_complex_lem_3 (d : σ →₀ ℕ) (ξ : σ → ℂ) {B : ℕ} (hB : 0 < B) {t : ℂ} (ht : t.im = -1 / B) :
    ‖auxDef_10911 d fun j => ξ j + t‖ ≤ ‖auxDef_10911 d ξ‖ * Real.exp Real.pi ^ d.degree := by
  have b : (1 : ℝ) ≤ B := by exact_mod_cast hB
  rw [exp_eq_of_complex_lem_11, norm_mul, norm_pow, Complex.norm_exp]
  gcongr
  have : (Real.pi * Complex.I * t).re = Real.pi / B := by simp [ht]; ring
  rw [this]
  exact div_le_self Real.pi_pos.le b

private theorem AuxNs5558.complex_deriv_lem_3 {H : Set (σ → ℂ)} {B : ℕ} {F : (σ → ℂ) → ℂ} (h : AuxNs5558 H B F)
    (hH : IsOpen H) {ξ : σ → ℂ} (hξ : ξ ∈ H) (v : σ → ℂ) : DifferentiableAt ℂ (fun t : ℂ => F (ξ + t • v)) 0 := by
  obtain ⟨a, ha, -⟩ := h
  exact DifferentiableAt.comp (g := F) 0 (by simpa using (ha.complex_lem_5 hH ξ hξ).differentiableAt) (by fun_prop)

private theorem deriv_of_complex_lem_8 {G f : ℂ → ℂ} {c : ℂ} (hG : DifferentiableAt ℂ G 0) (aux_sym_4746 : G 0 ≠ 0)
    (hf : DifferentiableAt ℂ f 0) (h : HasDerivAt (fun t => G t * f t) (c * (G 0 * f 0)) 0) :
    HasDerivAt f ((c - deriv G 0 / G 0) * f 0) 0 := by
  have e := (hG.hasDerivAt.fun_mul hf.hasDerivAt).unique h
  convert hf.hasDerivAt using 1
  field_simp
  linear_combination -e

omit [Fintype γ] [Fintype S] in
private theorem AuxNs4684.aux_lem_7332 (e : ℕ) (s : S) (o) :
    ∃ B, AuxNs5558 X.domain B fun ξ => X.aux_sym_10970 (k * e) (m * e) e s ξ o := by
  cases o with
  | none =>
    obtain ⟨B, h⟩ := X.aux_sym_4736 s
    exact ⟨_, (h.pow e).congr fun ξ _ => by simp [AuxNs4684.aux_sym_10970, mul_pow, pow_mul]⟩
  | some u =>
    obtain ⟨A, h₁⟩ := prod_exists_of_complex_lem fun i => X.fld_326 s (u.1 i)
    obtain ⟨B, h₂⟩ := prod_exists_of_complex_lem fun i => X.fld_516 s (u.2 i)
    exact ⟨_, (h₁.mul h₂).congr fun ξ _ => by simp [AuxNs4684.aux_sym_10970, Finset.prod_mul_distrib, mul_left_comm]⟩

omit [Fintype γ] [Fintype S] in
private theorem AuxNs4684.complex_ne_zero_lem_89 (e : ℕ) {s s' : S} {ξ aux_sym_444 : σ → ℂ} (h : ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
    X.base s ξ = c • X.base s' aux_sym_444 ∧ X.fibre s ξ = d • X.fibre s' aux_sym_444 ∧ X.form s ξ = c ^ k * d ^ m * X.form s' aux_sym_444) :
    ∃ c : ℂ, c ≠ 0 ∧ X.aux_sym_10970 (k * e) (m * e) e s ξ = c • X.aux_sym_10970 (k * e) (m * e) e s' aux_sym_444 := by
  obtain ⟨c, d, hc, hd, h₁, h₂, h₃⟩ := h
  have n := ne_zero_of_complex_lem_46 X.denominator ξ
  have n' := ne_zero_of_complex_lem_46 X.denominator aux_sym_444
  refine ⟨(auxDef_10911 X.denominator ξ / auxDef_10911 X.denominator aux_sym_444) ^ (m * e) * c ^ (k * e) * d ^ (m * e),
    by positivity, funext fun o => ?_⟩
  cases o <;>
  · simp only [AuxNs4684.aux_sym_10970, h₁, h₂, h₃, Option.elim, Pi.smul_apply, smul_eq_mul, mul_pow, div_pow,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    field_simp

omit [Fintype γ] [Fintype S] in
private theorem AuxNs4684.norm_le_of_complex_lem_64 (K L e : ℕ) (s : S) {ξ : σ → ℂ} {C : ℝ} (hC : 1 ≤ C)
    (h₁ : ∀ a, ‖X.base s ξ a‖ ≤ C) (h₂ : ∀ b, ‖X.fibre s ξ b‖ ≤ C) (h₃ : ‖X.form s ξ‖ ≤ C) :
    ‖X.aux_sym_10970 K L e s ξ‖ ≤ ‖auxDef_10911 X.denominator ξ‖ ^ L * C ^ (K + L + e) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun o => ?_
  rw [AuxNs4684.aux_sym_10970, norm_mul, norm_pow]
  gcongr
  cases o with
  | none =>
    rw [Option.elim, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) h₃ e).trans (pow_le_pow_right₀ hC (by omega))
  | some u =>
    rw [Option.elim, norm_mul, norm_prod, norm_prod]
    calc _ ≤ (∏ _i : Fin K, C) * ∏ _i : Fin L, C := by gcongr <;> simp [h₁, h₂]
      _ = C ^ (K + L) := by simp [pow_add]
      _ ≤ _ := pow_le_pow_right₀ hC (by omega)

omit [Fintype γ] [Fintype S] in
theorem AuxNs4684.norm_le_of_complex_lem_168 (K L e : ℕ) (s : S) {ξ : σ → ℂ} (hξ : ξ ∈ X.reduced) :
    ‖auxDef_10911 X.denominator ξ‖ ^ L ≤ 2 ^ (K + L) * ‖X.aux_sym_10970 K L e s ξ ∘ some‖ := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := X.lower s ξ hξ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (fun _ => a, fun _ => b)) (by positivity))
  simp only [Function.comp, AuxNs4684.aux_sym_10970, Option.elim, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    norm_mul, norm_pow]
  calc _ = 2 ^ (K + L) * (‖auxDef_10911 X.denominator ξ‖ ^ L * ((1 / 2) ^ K * (1 / 2) ^ L)) := by
        rw [← pow_add, mul_left_comm, ← mul_pow]
        simp
    _ ≤ _ := by gcongr

omit [Fintype γ] in
theorem AuxNs4684.aux_lem_6967 (e A : ℕ) : ∃ B, A ≤ B ∧ ∃ Y : System σ _ S B, Y.domain = X.domain ∧
    Y.reduced = X.reduced ∧ Y.value = X.aux_sym_10970 (k * e) (m * e) e := by
  obtain ⟨R, C, U, -, hU, hR, hC⟩ := X.upper
  choose E hE using fun p : S × _ => X.aux_lem_7332 e p.1 p.2
  obtain ⟨E₀, h_step_35869⟩ := Finite.exists_le E
  obtain ⟨T, hT⟩ := exists_nat_ge
    ((Real.exp Real.pi ^ X.denominator.degree) ^ (m * e) * max C 1 ^ (k * e + m * e + e) * 2 ^ (k * e + m * e))
  refine ⟨A + 1 + Fintype.card σ + Fintype.card S + R + E₀ + T, by omega,
    { domain := X.domain
      reduced := X.reduced
      value := X.aux_sym_10970 (k * e) (m * e) e
      pos := by omega
      aux_sym_5335 := by omega
      aux_sym_3852 := by omega
      isOpen := X.isOpen
      isPreconnected := X.isPreconnected
      fld_1919 := X.fld_1919
      aux_sym_3319 := X.aux_sym_3319
      aux_sym_1989 := fun s o => (hE (s, o)).mono ((h_step_35869 _).trans (by omega))
      conjugate := fun s s' ξ hξ => (X.conjugate s s' ξ hξ).imp fun _ h => ⟨h.1, X.complex_ne_zero_lem_89 e h.2⟩
      reduce := fun s ξ hξ => (X.reduce s ξ hξ).imp fun _ h => h.imp fun _ h => ⟨h.1, X.complex_ne_zero_lem_89 e h.2⟩
      lower := fun ξ hξ t ht => ?_ }, rfl, rfl, rfl⟩
  have mem := hR ξ hξ _ (by omega) t ht
  refine ⟨hU mem, fun s => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hC s _ mem
  have l₁ := X.norm_le_of_complex_lem_64 (k * e) (m * e) e s (le_max_right C 1) (fun a => le_max_of_le_left (h₁ a))
    (fun b => le_max_of_le_left (h₂ b)) (le_max_of_le_left h₃)
  have l₂ := norm_exp_le_of_complex_lem_3 X.denominator ξ (by omega) ht
  have l₃ := X.norm_le_of_complex_lem_168 (k * e) (m * e) e s hξ
  have l₄ : ‖X.aux_sym_10970 (k * e) (m * e) e s ξ ∘ some‖ ≤ ‖X.aux_sym_10970 (k * e) (m * e) e s ξ‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun u => norm_le_pi_norm _ (some u)
  calc _ ≤ (‖auxDef_10911 X.denominator ξ‖ * Real.exp Real.pi ^ X.denominator.degree) ^ (m * e) *
        max C 1 ^ (k * e + m * e + e) := l₁.trans (by gcongr)
    _ ≤ 2 ^ (k * e + m * e) * ‖X.aux_sym_10970 (k * e) (m * e) e s ξ‖ *
        (Real.exp Real.pi ^ X.denominator.degree) ^ (m * e) * max C 1 ^ (k * e + m * e + e) := by
      rw [mul_pow]
      gcongr
      exact l₃.trans (by gcongr)
    _ = _ * ‖X.aux_sym_10970 (k * e) (m * e) e s ξ‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hT.trans (Nat.cast_le.2 (by omega))) (norm_nonneg _)

omit [Fintype γ] [Fintype S] in
theorem AuxNs4684.eq_zero_of_complex_deriv_lem_16 {K L : ℕ} (hK : K ≠ 0) (hL : L ≠ 0) (e : ℕ) (s : S) {ξ v : σ → ℂ}
    (hξ : ξ ∈ X.reduced) {c : ℂ} (h : ∀ u, HasDerivAt (fun t : ℂ => X.aux_sym_10970 K L e s (ξ + t • v) (some u))
      (c * X.aux_sym_10970 K L e s ξ (some u)) 0) : v = 0 := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
  obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL
  obtain ⟨⟨a₀, ha⟩, b₀, hb⟩ := X.lower s ξ hξ
  have mem := X.fld_1919 hξ
  have a0 : X.base s ξ a₀ ≠ 0 := norm_pos_iff.1 (one_half_pos.trans_le ha)
  have aux_sym_3389 : X.fibre s ξ b₀ ≠ 0 := norm_pos_iff.1 (one_half_pos.trans_le hb)
  have n := ne_zero_of_complex_lem_46 X.denominator
  have aux_sym_6275 : DifferentiableAt ℂ (fun t : ℂ => auxDef_10911 X.denominator (ξ + t • v)) 0 := by
    unfold auxDef_10911
    fun_prop
  have dA (a) : DifferentiableAt ℂ (fun t : ℂ => X.base s (ξ + t • v) a) 0 :=
    (X.fld_326 s a).choose_spec.complex_deriv_lem_3 X.isOpen mem v
  have h_step_10505 (b) : DifferentiableAt ℂ (fun t : ℂ => X.fibre s (ξ + t • v) b) 0 := by
    simpa only [mul_div_cancel_left₀ _ (n _)] using
      ((X.fld_516 s b).choose_spec.complex_deriv_lem_3 X.isOpen mem v).fun_div aux_sym_6275 (n _)
  have key (i j : ℕ) {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0) := deriv_of_complex_lem_8 (c := c)
    (((aux_sym_6275.fun_pow (L + 1)).fun_mul ((dA a₀).fun_pow i)).fun_mul ((h_step_10505 b₀).fun_pow j)) (by simp [n, a0, aux_sym_3389]) hf
  have hA (a) := key K (L + 1) (dA a) (by
    convert h (Fin.cons a fun _ => a₀, fun _ => b₀) using 2 <;>
    · simp [AuxNs4684.aux_sym_10970, Fin.prod_univ_succ]
      ring)
  have hB (b) := key (K + 1) L (h_step_10505 b) (by
    convert h (fun _ => a₀, Fin.cons b fun _ => b₀) using 2 <;>
    · simp [AuxNs4684.aux_sym_10970, Fin.prod_univ_succ]
      ring)
  simp only [zero_smul, add_zero] at hA hB
  exact X.complex_fld_3 s ξ hξ _ _ v hA hB

end AuxNs2315
