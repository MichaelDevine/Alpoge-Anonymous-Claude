import Proofs.NumberField.NumberFieldMatrixDet14
import Proofs.Matrix.MatrixComplexFinsetDefs

namespace AuxNs4304

open AuxNs2092.K

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : aux_sym_280 g k C Γ}
  {F F' F'' G G' : V (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem aux_eq_lem_2505 (n : ℕ) (a b : V (Fin g)) : sym (n • a) b = n * sym a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, aux_sym_6445.aux_eq_lem_6377]

theorem aux_eq_lem_1436 (n : ℕ) (a b : V (Fin g)) : sym a (n • b) = n * sym a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, aux_sym_6445.aux_eq_lem_9227]

theorem aux_eq_lem_1453 {n : ℕ} (h : n ≠ 0) (a : V (Fin g)) : n • (n : ℝ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]

namespace aux_sym_280

theorem aux_eq_lem_3360 {a b : V (Fin g)} (ha : X.map a = 0) (hb : X.map b = 0) : ∃ z : ℤ, sym a b = z := by
  obtain ⟨l, rfl⟩ := X.integral a ha
  obtain ⟨l', rfl⟩ := X.integral b hb
  exact ⟨_, aux_sym_6445.aux_eq_lem_5543 l l'⟩

theorem aux_eq_zero_lem_683 {m n : ℕ} {a : V (Fin g)} (h : X.map (m • a) = 0) (hn : m ∣ n) : X.map (n • a) = 0 := by
  obtain ⟨c, rfl⟩ := hn
  rw [mul_comm, mul_smul, map_nsmul, h, smul_zero]

theorem aux_iff_lem_1313 {a a' : V (Fin g)} (h : X.action σ (X.map a) = X.map a') (n : ℕ) :
    X.map (n • a') = 0 ↔ X.map (n • a) = 0 := by
  rw [map_nsmul, ← h, ← map_nsmul, ← map_nsmul]
  refine ⟨fun z => ?_, fun z => by rw [z, map_zero]⟩
  simpa [← Module.End.mul_apply, ← map_mul] using congrArg (X.action σ⁻¹) z

theorem aux_eq_lem_6875 (σ : Γ) (a' : V (Fin g)) : ∃ a, X.action σ (X.map a) = X.map a' :=
  (X.surjective (X.action σ⁻¹ (X.map a'))).imp fun a e => by simp [e, ← Module.End.mul_apply, ← map_mul]

theorem AuxNs431.smul (h : X.AuxNs431 F) (c : ℂ) : X.AuxNs431 (c • F) :=
  ⟨h.1.smul c, fun l hl => by rw [aux_sym_6445.aux_eq_lem_401, h.2 l hl]⟩

theorem AuxNs431.aux_sym_79 (h : X.AuxNs431 F) {b : V (Fin g)} (hb : ∀ l, X.map l = 0 → ∃ z : ℤ, 16 * sym b l = z) :
    X.AuxNs431 (aux_sym_79 1 b F) := by
  refine ⟨h.1.aux_sym_79 X.aux_sym_5808 b, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := hb l hl
  conv_rhs => rw [← h.2 l hl]
  rw [eq_of_complex_lem_1000, eq_of_complex_lem_1000, add_comm, aux_sym_6445.aux_eq_lem_2536 _ b, aux_eq_lem_1436, Nat.cast_ofNat, hz, aux_sym_6445.eq_of_complex_lem_13 z]
  push_cast
  ring

theorem AuxNs431.aux_eq_lem_5051 (h : X.AuxNs431 F) {l y : V (Fin g)} (hl : X.map l = 0) {z : ℤ} (hz : 8 * sym l y = z) :
    F (y + 16 • l) = F y := by
  have e := congrFun (h.2 l hl) y
  rwa [AuxNs2092.K.aux_sym_79, aux_eq_lem_2505, aux_sym_6445.eq_of_complex_lem_13 (t := 0) z (by norm_cast; push_cast; linarith), aux_sym_6445.aux_eq_lem_5043, one_mul] at e

theorem aux_lem_26013 : X.AuxNs431 (aux_sym_4578 X.Ω) := by
  refine ⟨X.aux_sym_5808.aux_sym_5811, fun l hl => ?_⟩
  obtain ⟨l, rfl⟩ := X.integral l hl
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_natCast, ← aux_sym_6445.aux_eq_lem_10001, X.aux_sym_5808.complex_eq_lem_402, Even.neg_one_zpow, one_smul]
  rw [Prod.smul_fst, smul_dotProduct]
  exact Even.mul_right (by decide) _

theorem AuxNs431.aux_lem_157 (h : X.AuxNs431 F) : AuxNs6166 (16 * k) X.Ω 1 F := by
  refine ⟨by simpa using h.1, fun l => ?_⟩
  rw [Nat.cast_smul_eq_nsmul, mul_smul, Nat.cast_one]
  exact h.2 _ (X.exponent l)

theorem aux_lem_14317 (b) : X.AuxNs431 (X.aux_decl_183 b) := by
  unfold aux_decl_183
  split_ifs with h
  · exact aux_lem_26013.aux_sym_79 fun l hl => aux_sym_6445.aux_eq_lem_6377 _ l 16 ▸ h l hl
  · simpa using (aux_lem_26013 (X := X)).smul 0

theorem aux_eq_zero_lem_1783 {r : ℕ} (h : AuxNs6166 (16 * k) X.Ω r F) (M₀ : M ≠ 0) (hM : 16 * k * r * k ∣ M)
    (z : ∀ x, X.map (M • x) = 0 → F x = 0) : F = 0 := by
  obtain ⟨c, rfl⟩ := hM
  by_contra F₀
  have h₀ : 16 * k * r ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  obtain ⟨l, hl⟩ := h.aux_ne_zero_lem_225 X.aux_sym_5808 (Even.mul_right (by decide) k) h₀ dvd_rfl F₀
  refine hl (z _ (aux_eq_zero_lem_683 ?_ (dvd_mul_right _ c)))
  rw [mul_comm, mul_smul, aux_decl_185, aux_eq_lem_1453 h₀, X.exponent]

theorem aux_lem_25906 (σ : Γ) (M₀ : M ≠ 0) {x' : V (Fin g)} (h : X.map (M • x') = 0) : ∃ x, X.map (M • x) = 0 ∧
    ∀ F F', X.AuxNs2408 σ F F' → F' x' = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  obtain ⟨a, ha⟩ := X.aux_eq_lem_6875 σ (((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x')
  have e : (16 * M) ^ 2 = M * (16 * (16 * M)) := by ring
  have h₁ : X.map ((16 * M) ^ 2 • a) = 0 := by rw [← aux_iff_lem_1313 ha, e, mul_smul, aux_eq_lem_1453 h₀, h]
  refine ⟨(16 * (16 * M)) • a, by rw [← mul_smul, ← e, h₁], fun F F' k => ?_⟩
  rw [k _ a _ (by omega) h₁ ha, aux_eq_lem_1453 h₀]

theorem AuxNs2408.aux_sym_3559 (h : X.AuxNs2408 σ F F') (M₀ : M ≠ 0)
    (fixed : ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y) {x} (hx : X.map (M • x) = 0) : F' x = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  have h₁ : X.map ((16 * M) ^ 2 • ((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x) = 0 := by
    rw [show (16 * M) ^ 2 = M * (16 * (16 * M)) by ring, mul_smul, aux_eq_lem_1453 h₀, hx]
  simpa only [aux_eq_lem_1453 h₀] using (h _ _ _ (by omega) h₁ (fixed _ (map_nsmul X.map _ _ ▸ h₁))).symm

theorem AuxNs2408.trans (h : X.AuxNs2408 σ F F') (h' : X.AuxNs2408 τ F' F'') : X.AuxNs2408 (τ * σ) F F'' := by
  intro n a a'' n₀ ha e
  obtain ⟨a', ha'⟩ := X.surjective (X.action σ (X.map a))
  rw [map_mul, Module.End.mul_apply, ← ha'] at e
  rw [← h' n a' a'' n₀ ((aux_iff_lem_1313 ha'.symm _).2 ha) e, ← h n a a' n₀ ha ha'.symm]
  rfl

theorem eq_zero_of_linear_map_complex_lem_10 (hF : X.AuxNs431 F) {n : ℕ} (n₀ : n ≠ 0) {U : V (Fin g) →ₗ[ℝ] V (Fin g)} {d : ℂ}
    (hU : ∀ a, X.map (n • a) = 0 → X.action σ (X.map a) = X.map (U a) ∧ σ.1 (aux_sym_4578 X.Ω (4 • a)) = d * F (4 • U a) ∧
      ∀ b, X.map (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b)))
    {β β' : V (Fin g)} (hβ : X.map (n • β) = 0) (e : X.action σ (X.map β) = X.map β')
    (dual : ∀ l, X.map l = 0 → ∃ z : ℤ, 16 * sym (32 • β) l = z) :
    (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * sym (32 • β') l = z) ∧ ∀ (m : ℕ) a a', m ^ 2 ∣ n → X.map (m ^ 2 • a) = 0 →
      X.action σ (X.map a) = X.map a' →
        σ.1 (AuxNs2092.K.aux_sym_79 1 (32 • β) (aux_sym_4578 X.Ω) ((16 * m) • a)) = d * AuxNs2092.K.aux_sym_79 1 (32 • β') F ((16 * m) • a') := by
  have mul {a} (ha : X.map (n • a) = 0) (c : ℕ) : X.map (n • c • a) = 0 := by rw [smul_comm, map_nsmul, ha, smul_zero]
  have sub {a a'} (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') : ∃ l, X.map l = 0 ∧ U a = a' + l :=
    ⟨U a - a', by rw [map_sub, ← (hU a ha).1, e, sub_self], by simp⟩
  obtain ⟨μ, μ₀, hμ⟩ := sub hβ e
  have aux_sym_1516 (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * sym (32 • β') l = z := by
    obtain ⟨y, hy⟩ := X.aux_eq_lem_6875 σ ((n : ℝ)⁻¹ • l)
    have y₀ : X.map (n • y) = 0 := by rw [← aux_iff_lem_1313 hy, aux_eq_lem_1453 n₀, hl]
    obtain ⟨ν, h_step_20693, hν⟩ := sub y₀ hy
    obtain ⟨z, hz⟩ := dual _ y₀
    have h₁ := (hU _ (mul (mul hβ 32) 2)).2.2 _ (mul y₀ n)
    rw [aux_eq_lem_2505, aux_sym_6445.eq_of_complex_lem_13 (t := 0) z (by norm_cast; push_cast; linarith), aux_sym_6445.aux_eq_lem_5043, map_one] at h₁
    obtain ⟨z₁, h₂⟩ := eq_of_complex_lem_481 (r := 8 * sym (U (2 • 32 • β)) (U (n • y))) (by rw [h₁]; congr 1; push_cast; ring)
    obtain ⟨z₂, h₃⟩ := aux_eq_lem_3360 ((aux_iff_lem_1313 e n).2 hβ) h_step_20693
    obtain ⟨z₃, h₄⟩ := aux_eq_lem_3360 μ₀ hl
    obtain ⟨h_step_5260, h₅⟩ := aux_eq_lem_3360 μ₀ h_step_20693
    simp only [map_nsmul, hμ, hν, smul_add, aux_eq_lem_1453 n₀, aux_sym_6445.aux_eq_lem_12285, aux_sym_6445.aux_eq_lem_11325, aux_eq_lem_2505,
      aux_eq_lem_1436, h₄, h₅] at h₂ h₃ ⊢
    exact ⟨z₁ - 512 * (z₂ + z₃ + n * h_step_5260), by push_cast at h₂ ⊢; linear_combination h₂ - 512 * h₃⟩
  refine ⟨aux_sym_1516, fun m a a' hm ha e' => ?_⟩
  have a₀ := aux_eq_zero_lem_683 ha hm
  obtain ⟨ν, h_step_20693, hν⟩ := sub a₀ e'
  obtain ⟨z, hz⟩ := aux_sym_1516 μ μ₀
  obtain ⟨w, hw⟩ := aux_eq_lem_3360 h_step_20693 ((aux_iff_lem_1313 e' _).2 ha)
  have h₁ : AuxNs2092.K.aux_sym_79 1 (32 • β') F = AuxNs2092.K.aux_sym_79 1 (32 • U β) F := by
    conv_lhs => rw [← hF.2 (2 • μ) (by rw [map_nsmul, μ₀, smul_zero])]
    rw [eq_of_complex_lem_1000, aux_sym_6445.aux_eq_lem_2536, aux_eq_lem_1436, aux_eq_lem_1436, aux_sym_6445.eq_of_complex_lem_13 (t := 0) (-z) (by norm_cast; push_cast; linarith),
      aux_sym_6445.aux_eq_lem_5043, one_smul, hμ, smul_add, smul_smul]
    rfl
  have h₂ := (hU ((4 * m) • a + 8 • β) (by rw [smul_add, map_add, mul a₀, mul hβ, add_zero])).2.1
  have h₃ := (hU _ (mul hβ 32)).2.2 _ (mul a₀ m)
  rw [← (hF.aux_sym_79 aux_sym_1516).aux_eq_lem_5051 (l := m • ν) (z := 128 * w) (by rw [map_nsmul, h_step_20693, smul_zero])
    (by rw [aux_eq_lem_1436] at hw ⊢; rw [aux_eq_lem_2505]; push_cast at hw ⊢; linear_combination 128 * hw),
    smul_smul, ← smul_add, ← hν, h₁]
  simp only [map_add, map_nsmul, smul_add, smul_smul, ← mul_assoc, Nat.reduceMul] at h₂ h₃
  simp only [AuxNs2092.K.aux_sym_79, map_mul, mul_smul 16 m, aux_eq_lem_1436 16, Complex.ofReal_one, one_mul, Complex.ofReal_mul,
    Nat.cast_ofNat, Complex.ofReal_ofNat, h₃]
  rw [← mul_smul, ← mul_smul, h₂]
  ring

theorem aux_exists_lem_503 (σ : Γ) (b) : ∃ F', X.AuxNs431 F' ∧ X.AuxNs2408 σ (X.aux_decl_183 b) F' := by
  unfold aux_decl_183
  split_ifs with hb
  swap
  · exact ⟨0, by simpa using (aux_lem_26013 (X := X)).smul 0, fun _ _ _ _ _ _ => map_zero _⟩
  simp only [AuxNs1177, aux_sym_6445.aux_eq_lem_6377] at hb
  obtain ⟨F, h₁, h₂, hF⟩ := X.conjugate σ
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (aux_ne_zero_lem_1156 X.aux_sym_5808 even_two two_ne_zero 0)
  have k₀ := X.ne_zero
  have order {N : ℕ} (b : aux_sym_6119 (Fin g) N) (N₀ : N ≠ 0) : X.map ((k * N * 32) • ((32 : ℕ) : ℝ)⁻¹ • aux_sym_283 b) = 0 := by
    rw [mul_smul, aux_eq_lem_1453 (by omega), mul_smul, aux_sym_6445.aux_sym_10726, aux_eq_lem_1453 N₀, X.exponent]
  have dual (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * sym (aux_sym_283 c) l = z := by
    simpa only [aux_sym_6445.aux_eq_lem_6377] using aux_lem_17919 (Λ := X.map.ker) X.integral c l hl
  obtain ⟨β, hβ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • aux_sym_283 b)))
  obtain ⟨γ, hγ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • aux_sym_283 c)))
  have key (m : ℕ) (m₀ : m ≠ 0) : (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * sym (32 • β) l = z) ∧ ∀ a a',
      X.map (m ^ 2 • a) = 0 → X.action σ (X.map a) = X.map a' → σ.1 (AuxNs2092.K.aux_sym_79 1 (aux_sym_283 b) (aux_sym_4578 X.Ω) ((16 * m) • a)) =
        σ.1 (aux_sym_296 2 X.Ω 0 c) / AuxNs2092.K.aux_sym_79 1 (32 • γ) F 0 * AuxNs2092.K.aux_sym_79 1 (32 • β) F ((16 * m) • a') := by
    have n₀ : k * (16 * k) * 32 * m ^ 2 ≠ 0 := by positivity
    obtain ⟨U, d, hU⟩ := hF _ n₀
    have u := eq_zero_of_linear_map_complex_lem_10 ⟨h₁, h₂⟩ n₀ hU (aux_eq_zero_lem_683 (order b (by omega)) (dvd_mul_right _ _)) hβ.symm
      (by rwa [aux_eq_lem_1453 (by omega)])
    have v := (eq_zero_of_linear_map_complex_lem_10 ⟨h₁, h₂⟩ n₀ hU (aux_eq_zero_lem_683 (order c two_ne_zero) ⟨8 * k * m ^ 2, by ring⟩) hγ.symm
      (by rwa [aux_eq_lem_1453 (by omega)])).2 1 0 0 (by simp) (by simp) (by simp)
    rw [aux_eq_lem_1453 (by omega)] at u v
    rw [smul_zero, ← aux_eq_lem_13289 X.aux_sym_5808] at v
    rw [v, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (v ▸ (map_ne_zero σ.1).2 hc))]
    exact ⟨u.1, fun a a' => u.2 m a a' (dvd_mul_left _ _)⟩
  exact ⟨_, (AuxNs431.aux_sym_79 ⟨h₁, h₂⟩ (key 1 one_ne_zero).1).smul _, fun m a a' m₀ => (key m m₀).2 a a'⟩

end aux_sym_280

end AuxNs4304
