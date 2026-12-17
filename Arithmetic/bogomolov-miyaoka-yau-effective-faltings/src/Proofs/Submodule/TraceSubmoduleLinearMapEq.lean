import Proofs.MvPolynomial.MvpolyPolyMatrixLe6
import Proofs.Scheme.SchemeIntermediateFieldNumberField35

section

open aux_sym_4781 aux_sym_4781.AuxNs5210
namespace AuxNs4304

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : aux_sym_280 g k C Γ}
  {F F' F'' G G' : auxDef_5114 (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → auxDef_5114 (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem aux_eq_lem_15744 (n : ℕ) (a b : auxDef_5114 (Fin g)) :
    auxDef_850 (n • a) b = n * auxDef_850 a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, aux_eq_lem_8181]

theorem aux_eq_lem_9137 (n : ℕ) (a b : auxDef_5114 (Fin g)) :
    auxDef_850 a (n • b) = n * auxDef_850 a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, aux_eq_lem_14144]

theorem aux_eq_lem_1453 {n : ℕ} (h : n ≠ 0) (a : auxDef_5114 (Fin g)) : n • (n : ℝ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]

namespace aux_sym_280

theorem aux_eq_lem_15245 {a b : auxDef_5114 (Fin g)} (ha : X.map a = 0) (hb : X.map b = 0) :
    ∃ z : ℤ, auxDef_850 a b = z := by
  obtain ⟨l, rfl⟩ := X.integral a ha
  obtain ⟨l', rfl⟩ := X.integral b hb
  exact ⟨_, aux_eq_lem_11825 l l'⟩

theorem aux_eq_zero_lem_683 {m n : ℕ} {a : auxDef_5114 (Fin g)} (h : X.map (m • a) = 0) (hn : m ∣ n) :
    X.map (n • a) = 0 := by
  obtain ⟨c, rfl⟩ := hn
  rw [mul_comm, mul_smul, map_nsmul, h, smul_zero]

theorem aux_iff_lem_1313 {a a' : auxDef_5114 (Fin g)} (h : X.action σ (X.map a) = X.map a') (n : ℕ) :
    X.map (n • a') = 0 ↔ X.map (n • a) = 0 := by
  rw [map_nsmul, ← h, ← map_nsmul, ← map_nsmul]
  refine ⟨fun z => ?_, fun z => by rw [z, map_zero]⟩
  simpa [← Module.End.mul_apply, ← map_mul] using congrArg (X.action σ⁻¹) z

theorem aux_eq_lem_6875 (σ : Γ) (a' : auxDef_5114 (Fin g)) : ∃ a, X.action σ (X.map a) = X.map a' :=
  (X.surjective (X.action σ⁻¹ (X.map a'))).imp fun a e => by
    simp [e, ← Module.End.mul_apply, ← map_mul]

theorem AuxNs431.smul (h : X.AuxNs431 F) (c : ℂ) : X.AuxNs431 (c • F) :=
  ⟨h.1.smul c, fun l hl => by rw [eq_of_complex_lem_14, h.2 l hl]⟩

theorem AuxNs431.aux_decl_655 (h : X.AuxNs431 F) {b : auxDef_5114 (Fin g)} (hb : ∀ l, X.map l = 0 →
    ∃ z : ℤ, 16 * auxDef_850 b l = z) :
    X.AuxNs431 (AuxNs5210.aux_decl_655 1 b F) := by
  refine ⟨h.1.aux_decl_655 X.aux_sym_5808 b, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := hb l hl
  conv_rhs => rw [← h.2 l hl]
  rw [eq_of_complex_lem_118, eq_of_complex_lem_118, add_comm,
    aux_eq_lem_15463 _ b, aux_eq_lem_9137, Nat.cast_ofNat, hz, eq_of_complex_lem_233 z]
  push_cast
  ring

theorem AuxNs431.aux_eq_lem_5051 (h : X.AuxNs431 F) {l y : auxDef_5114 (Fin g)} (hl : X.map l = 0) {z : ℤ}
    (hz : 8 * auxDef_850 l y = z) :
    F (y + 16 • l) = F y := by
  have e := congrFun (h.2 l hl) y
  rwa [AuxNs5210.aux_decl_655, aux_eq_lem_15744, eq_of_complex_lem_233 (t := 0) z (by
    norm_cast; push_cast; linarith), aux_eq_lem_15405, one_mul] at e

theorem aux_lem_8813 : X.AuxNs431 (matrixComplexDef_110 X.Ω) := by
  refine ⟨X.aux_sym_5808.aux_lem_17611, fun l hl => ?_⟩
  obtain ⟨l, rfl⟩ := X.integral l hl
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_natCast, ← aux_eq_lem_14980,
    X.aux_sym_5808.complex_eq_lem_72, Even.neg_one_zpow, one_smul]
  rw [Prod.smul_fst, smul_dotProduct]
  exact Even.mul_right (by decide) _

theorem AuxNs431.aux_lem_157 (h : X.AuxNs431 F) : AuxNs6166 (16 * k) X.Ω 1 F := by
  refine ⟨by simpa using h.1, fun l => ?_⟩
  rw [Nat.cast_smul_eq_nsmul, mul_smul, Nat.cast_one]
  exact h.2 _ (X.exponent l)

theorem aux_lem_14317 (b) : X.AuxNs431 (X.aux_decl_183 b) := by
  unfold aux_decl_183
  split_ifs with h
  · exact aux_sym_280.aux_lem_8813.aux_decl_655 fun l hl => aux_eq_lem_8181 _ l 16 ▸ h l hl
  · simpa using (aux_sym_280.aux_lem_8813 (X := X)).smul 0

theorem aux_eq_zero_lem_1783 {r : ℕ} (h : AuxNs6166 (16 * k) X.Ω r F) (M₀ : M ≠ 0)
    (hM : 16 * k * r * k ∣ M)
    (z : ∀ x, X.map (M • x) = 0 → F x = 0) : F = 0 := by
  obtain ⟨c, rfl⟩ := hM
  by_contra F₀
  have h₀ : 16 * k * r ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  obtain ⟨l, hl⟩ := h.aux_ne_zero_lem_225 X.aux_sym_5808 (Even.mul_right (by decide) k) h₀ dvd_rfl F₀
  refine hl (z _ (aux_eq_zero_lem_683 ?_ (dvd_mul_right _ c)))
  rw [mul_comm, mul_smul, aux_decl_185, aux_eq_lem_1453 h₀, X.exponent]

theorem aux_lem_25906 (σ : Γ) (M₀ : M ≠ 0) {x' : auxDef_5114 (Fin g)} (h : X.map (M • x') = 0) :
    ∃ x, X.map (M • x) = 0 ∧
    ∀ F F', X.AuxNs2408 σ F F' → F' x' = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  obtain ⟨a, ha⟩ := X.aux_eq_lem_6875 σ (((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x')
  have e : (16 * M) ^ 2 = M * (16 * (16 * M)) := by ring
  have h₁ : X.map ((16 * M) ^ 2 • a) = 0 := by
    rw [← aux_iff_lem_1313 ha, e, mul_smul, aux_eq_lem_1453 h₀, h]
  refine ⟨(16 * (16 * M)) • a, by rw [← mul_smul, ← e, h₁], fun F F' k => ?_⟩
  rw [k _ a _ (by omega) h₁ ha, aux_eq_lem_1453 h₀]

theorem AuxNs2408.aux_sym_3559 (h : X.AuxNs2408 σ F F') (M₀ : M ≠ 0)
    (fixed : ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y) {x} (hx : X.map (M • x) = 0) :
      F' x = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  have h₁ : X.map ((16 * M) ^ 2 • ((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x) = 0 := by
    rw [show (16 * M) ^ 2 = M * (16 * (16 * M)) by ring, mul_smul, aux_eq_lem_1453 h₀, hx]
  simpa only [aux_eq_lem_1453 h₀] using (h _ _ _ (by
    omega) h₁ (fixed _ (map_nsmul X.map _ _ ▸ h₁))).symm

theorem AuxNs2408.trans (h : X.AuxNs2408 σ F F') (h' : X.AuxNs2408 τ F' F'') :
    X.AuxNs2408 (τ * σ) F F'' := by
  intro n a a'' n₀ ha e
  obtain ⟨a', ha'⟩ := X.surjective (X.action σ (X.map a))
  rw [map_mul, Module.End.mul_apply, ← ha'] at e
  rw [← h' n a' a'' n₀ ((aux_iff_lem_1313 ha'.symm _).2 ha) e, ← h n a a' n₀ ha ha'.symm]
  rfl

theorem eq_zero_of_linear_map_complex_lem_4 (hF : X.AuxNs431 F) {n : ℕ} (n₀ : n ≠ 0)
    {U : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114 (Fin g)} {d : ℂ}
    (hU : ∀ a, X.map (n • a) = 0 → X.action σ (X.map a) = X.map (U a) ∧
      σ.1 (matrixComplexDef_110 X.Ω (4 • a)) = d * F (4 • U a) ∧
      ∀ b, X.map (n • b) = 0 → σ.1 (complexExpDef_7 (16 * auxDef_850 a b)) = complexExpDef_7 (16 * auxDef_850
        (U a) (U b)))
    {β β' : auxDef_5114 (Fin g)} (hβ : X.map (n • β) = 0) (e : X.action σ (X.map β) = X.map β')
    (dual : ∀ l, X.map l = 0 → ∃ z : ℤ, 16 * auxDef_850 (32 • β) l = z) :
    (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * auxDef_850 (32 • β') l = z) ∧ ∀ (m : ℕ) a a', m ^ 2 ∣ n →
      X.map (m ^ 2 • a) = 0 →
      X.action σ (X.map a) = X.map a' →
        σ.1 (aux_decl_655 1 (32 • β) (matrixComplexDef_110 X.Ω) ((16 * m) • a)) = d * aux_decl_655 1
          (32 • β') F ((16 * m) • a') := by
  have mul {a} (ha : X.map (n • a) = 0) (c : ℕ) : X.map (n • c • a) = 0 := by
    rw [smul_comm, map_nsmul, ha, smul_zero]
  have sub {a a'} (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') :
    ∃ l, X.map l = 0 ∧ U a = a' + l :=
    ⟨U a - a', by rw [map_sub, ← (hU a ha).1, e, sub_self], by simp⟩
  obtain ⟨μ, μ₀, hμ⟩ := sub hβ e
  have aux_sym_1516 (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * auxDef_850 (32 • β') l = z := by
    obtain ⟨y, hy⟩ := X.aux_eq_lem_6875 σ ((n : ℝ)⁻¹ • l)
    have y₀ : X.map (n • y) = 0 := by rw [← aux_iff_lem_1313 hy, aux_eq_lem_1453 n₀, hl]
    obtain ⟨ν, h_step_20693, hν⟩ := sub y₀ hy
    obtain ⟨z, hz⟩ := dual _ y₀
    have h₁ := (hU _ (mul (mul hβ 32) 2)).2.2 _ (mul y₀ n)
    rw [aux_eq_lem_15744, eq_of_complex_lem_233 (t := 0) z (by norm_cast; push_cast; linarith),
      aux_eq_lem_15405, map_one] at h₁
    obtain ⟨z₁, h₂⟩ :=
      eq_of_complex_lem_823 (r := 8 * auxDef_850 (U (2 • 32 • β)) (U (n • y))) (by
        rw [h₁]; congr 1; push_cast; ring)
    obtain ⟨z₂, h₃⟩ := aux_sym_280.aux_eq_lem_15245 ((aux_iff_lem_1313 e n).2 hβ) h_step_20693
    obtain ⟨z₃, h₄⟩ := aux_sym_280.aux_eq_lem_15245 μ₀ hl
    obtain ⟨h_step_5260, h₅⟩ := aux_sym_280.aux_eq_lem_15245 μ₀ h_step_20693
    simp only [map_nsmul, hμ, hν, smul_add, aux_eq_lem_1453 n₀, aux_eq_lem_10640,
      aux_eq_lem_11614, aux_eq_lem_15744,
      aux_eq_lem_9137, h₄, h₅] at h₂ h₃ ⊢
    exact ⟨z₁ - 512 * (z₂ + z₃ + n * h_step_5260), by push_cast at h₂ ⊢; linear_combination h₂ - 512 * h₃⟩
  refine ⟨aux_sym_1516, fun m a a' hm ha e' => ?_⟩
  have a₀ := aux_eq_zero_lem_683 ha hm
  obtain ⟨ν, h_step_20693, hν⟩ := sub a₀ e'
  obtain ⟨z, hz⟩ := aux_sym_1516 μ μ₀
  obtain ⟨w, hw⟩ := aux_sym_280.aux_eq_lem_15245 h_step_20693 ((aux_iff_lem_1313 e' _).2 ha)
  have h₁ : aux_decl_655 1 (32 • β') F = aux_decl_655 1 (32 • U β) F := by
    conv_lhs => rw [← hF.2 (2 • μ) (by rw [map_nsmul, μ₀, smul_zero])]
    rw [eq_of_complex_lem_118, aux_eq_lem_15463, aux_eq_lem_9137,
      aux_eq_lem_9137, eq_of_complex_lem_233 (t := 0) (-z) (by norm_cast; push_cast; linarith),
      aux_eq_lem_15405, one_smul, hμ, smul_add, smul_smul]
    rfl
  have h₂ := (hU ((4 * m) • a + 8 • β) (by rw [smul_add, map_add, mul a₀, mul hβ, add_zero])).2.1
  have h₃ := (hU _ (mul hβ 32)).2.2 _ (mul a₀ m)
  rw [← (hF.aux_decl_655 aux_sym_1516).aux_eq_lem_5051 (l := m • ν) (z := 128 * w) (by
    rw [map_nsmul, h_step_20693, smul_zero])
    (by
      rw [aux_eq_lem_9137] at hw ⊢
      rw [aux_eq_lem_15744]
      push_cast at hw ⊢
      linear_combination 128 * hw),
    smul_smul, ← smul_add, ← hν, h₁]
  simp only [map_add, map_nsmul, smul_add, smul_smul, ← mul_assoc, Nat.reduceMul] at h₂ h₃
  simp only [aux_decl_655, map_mul, mul_smul 16 m, aux_eq_lem_9137 16,
    Complex.ofReal_one, one_mul, Complex.ofReal_mul,
    Nat.cast_ofNat, Complex.ofReal_ofNat, h₃]
  rw [← mul_smul, ← mul_smul, h₂]
  ring

theorem aux_exists_lem_503 (σ : Γ) (b) :
    ∃ F', X.AuxNs431 F' ∧ X.AuxNs2408 σ (X.aux_decl_183 b) F' := by
  unfold aux_decl_183
  split_ifs with hb
  swap
  · exact ⟨0, by simpa using (aux_sym_280.aux_lem_8813
      (X := X)).smul 0, fun _ _ _ _ _ _ => map_zero _⟩
  simp only [AuxNs1177, aux_eq_lem_8181] at hb
  obtain ⟨F, h₁, h₂, hF⟩ := X.conjugate σ
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (aux_ne_zero_lem_1156 X.aux_sym_5808 even_two two_ne_zero 0)
  have k₀ := X.ne_zero
  have order {N : ℕ} (b : auxDef_246 (Fin g) N) (N₀ : N ≠ 0) :
    X.map ((k * N * 32) • ((32 : ℕ) : ℝ)⁻¹ • auxDef_9866 b) = 0 := by
    rw [mul_smul, aux_eq_lem_1453 (by omega), mul_smul, aux_eq_lem_14743,
      aux_eq_lem_1453 N₀, X.exponent]
  have dual (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * auxDef_850 (auxDef_9866 c) l = z := by
    simpa only [aux_eq_lem_8181] using aux_lem_7457
      (Λ := X.map.ker) X.integral c l hl
  obtain ⟨β, hβ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • auxDef_9866 b)))
  obtain ⟨γ, hγ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • auxDef_9866 c)))
  have key (m : ℕ) (m₀ : m ≠ 0) : (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * auxDef_850 (32 • β) l = z) ∧
    ∀ a a',
      X.map (m ^ 2 • a) = 0 → X.action σ (X.map a) = X.map a' →
        σ.1 (aux_decl_655 1 (auxDef_9866 b) (matrixComplexDef_110 X.Ω) ((16 * m) • a)) =
        σ.1 (aux_sym_296 2 X.Ω 0 c) / aux_decl_655 1 (32 • γ) F 0 * aux_decl_655 1 (32 • β) F
          ((16 * m) • a') := by
    have n₀ : k * (16 * k) * 32 * m ^ 2 ≠ 0 := by positivity
    obtain ⟨U, d, hU⟩ := hF _ n₀
    have u := aux_sym_280.eq_zero_of_linear_map_complex_lem_4 ⟨h₁, h₂⟩ n₀ hU (aux_eq_zero_lem_683 (order b (by
      omega)) (dvd_mul_right _ _)) hβ.symm
      (by rwa [aux_eq_lem_1453 (by omega)])
    have v := (aux_sym_280.eq_zero_of_linear_map_complex_lem_4 ⟨h₁, h₂⟩ n₀ hU (aux_eq_zero_lem_683 (order c two_ne_zero)
      ⟨8 * k * m ^ 2, by ring⟩) hγ.symm
      (by rwa [aux_eq_lem_1453 (by omega)])).2 1 0 0 (by simp) (by simp) (by simp)
    rw [aux_eq_lem_1453 (by omega)] at u v
    rw [smul_zero, ← aux_eq_lem_15779 X.aux_sym_5808] at v
    rw [v, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (v ▸ (map_ne_zero σ.1).2 hc))]
    exact ⟨u.1, fun a a' => u.2 m a a' (dvd_mul_left _ _)⟩
  exact ⟨_, (AuxNs431.aux_decl_655 ⟨h₁, h₂⟩ (key 1 one_ne_zero).1).smul _, fun m a a' m₀ =>
    (key m m₀).2 a a'⟩

end aux_sym_280

end AuxNs4304

end

section

open aux_sym_4781 aux_sym_4781.AuxNs5210
namespace AuxNs4304

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : aux_sym_280 g k C Γ}
  {F F' F'' G G' : auxDef_5114 (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → auxDef_5114 (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

namespace aux_sym_280

theorem AuxNs431.add (h : X.AuxNs431 F) (h' : X.AuxNs431 G) : X.AuxNs431 (F + G) :=
  ⟨h.1.add h'.1, fun l hl => funext fun a => by
    have e := congrFun (h.2 l hl) a
    have e' := congrFun (h'.2 l hl) a
    simp only [AuxNs5210.aux_decl_655, Pi.add_apply] at e e' ⊢
    rw [mul_add, e, e']⟩

theorem AuxNs2408.add (h : X.AuxNs2408 σ F F') (h' : X.AuxNs2408 σ G G') :
    X.AuxNs2408 σ (F + G) (F' + G') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.add_apply, Pi.add_apply, map_add, h n a a' h₀ h₁ h₂, h' n a a' h₀ h₁ h₂]

theorem AuxNs2408.smul (h : X.AuxNs2408 σ F F') (c : ℂ) :
    X.AuxNs2408 σ (c • F) (σ.1 c • F') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, h n a a' h₀ h₁ h₂]

theorem AuxNs2408.symm (h : X.AuxNs2408 σ F F') : X.AuxNs2408 σ⁻¹ F' F :=
  fun n a' a h₀ h₁ h₂ => by
    have e₁ : X.map (n ^ 2 • a) = 0 := by
      rw [map_nsmul, ← h₂, ← map_nsmul, ← map_nsmul, h₁, map_zero]
    have e₂ : X.action σ (X.map a) = X.map a' := by
      rw [← h₂, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [← h n a a' h₀ e₁ e₂]
    exact σ.1.symm_apply_apply _

theorem AuxNs431.ext (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.AuxNs431 F) (h' : X.AuxNs431 G)
    (e : ∀ x, X.map (M • x) = 0 → F x = G x) : F = G := by
  have z := aux_eq_zero_lem_1783 (h.add (h'.smul (-1))).aux_lem_157 M₀ (by rwa [mul_one]) fun x hx => by
    simp [e x hx]
  rwa [neg_one_smul, add_neg_eq_zero] at z

theorem AuxNs2408.aux_lem_392 (h : X.AuxNs2408 σ F F') (h' : X.AuxNs2408 σ F F'')
    (t : X.AuxNs431 F') (t' : X.AuxNs431 F'') : F' = F'' := by
  have M₀ : 16 * k * k ≠ 0 := by simp [X.ne_zero]
  refine t.ext M₀ dvd_rfl t' fun x hx => ?_
  obtain ⟨y, -, e⟩ := aux_lem_25906 σ M₀ hx
  rw [e _ _ h, e _ _ h']

variable (X) in
def submoduleComplexDef_21 : Submodule ℂ (auxDef_5114 (Fin g) → ℂ) where
  carrier := {F | X.AuxNs431 F ∧ ∀ σ : Γ, ∃ F', X.AuxNs431 F' ∧ X.AuxNs2408 σ F F'}
  add_mem' := fun ⟨t, h⟩ ⟨t', h'⟩ => ⟨t.add t', fun σ =>
    let ⟨_, u, v⟩ := h σ
    let ⟨_, u', v'⟩ := h' σ
    ⟨_, u.add u', v.add v'⟩⟩
  zero_mem' := by
    have t : X.AuxNs431 0 :=
      ⟨by simpa using X.aux_sym_5808.aux_lem_17611.smul 0,
        fun l _ => funext fun a => by simp [aux_decl_655]⟩
    exact ⟨t, fun σ => ⟨0, t, fun _ _ _ _ _ _ => by simp⟩⟩
  smul_mem' := fun c _ ⟨t, h⟩ => ⟨t.smul c, fun σ =>
    let ⟨_, u, v⟩ := h σ
    ⟨_, u.smul _, v.smul c⟩⟩

private theorem aux_exists_lem_429 (σ : Γ) (w : X.submoduleComplexDef_21) :
    ∃ w' : X.submoduleComplexDef_21, X.AuxNs2408 σ w.1 w'.1 := by
  obtain ⟨F, t, h⟩ := w.2.2 σ
  refine ⟨⟨F, t, fun τ => ?_⟩, h⟩
  obtain ⟨G, u, v⟩ := w.2.2 (τ * σ)
  exact ⟨G, u, by simpa using h.symm.trans v⟩

theorem complex_eq_lem_703 :
    ∃ a : Γ → X.submoduleComplexDef_21 →+ X.submoduleComplexDef_21, (∀ σ w, X.AuxNs2408 σ w.1 (a σ w).1) ∧
    (∀ σ τ w, a (σ * τ) w = a σ (a τ w)) ∧ ∀ σ (c : ℂ) w, a σ (c • w) = σ.1 c • a σ w := by
  choose a ha using aux_exists_lem_429 (X := X)
  have u : ∀ σ (w w' : X.submoduleComplexDef_21), X.AuxNs2408 σ w.1 w'.1 → a σ w = w' := fun σ w w' h =>
    Subtype.ext ((ha σ w).aux_lem_392 h (a σ w).2.1 w'.2.1)
  exact ⟨fun σ => AddMonoidHom.mk' (a σ) fun w w' => u _ _ _ ((ha σ w).add (ha σ w')), ha,
    fun σ τ w => u _ _ _ ((ha τ w).trans (ha σ _)), fun σ c w => u _ _ _ ((ha σ w).smul c)⟩

theorem AuxNs5471.aux_sym_114 (M₀ : M ≠ 0) (h : X.AuxNs5471 M B F)
    (e : X.AuxNs2408 σ F F') :
    X.AuxNs5471 M B F' where
  aux_sym_4310 n x n₀ hx := by
    obtain ⟨y, hy, e'⟩ := aux_lem_25906 σ n₀ hx
    rw [e' _ _ e]
    exact (h.aux_sym_4310 n y n₀ hy).algHom σ.1.toRingHom.toRatAlgHom
  low x hx := by
    obtain ⟨y, hy, e'⟩ := aux_lem_25906 σ M₀ hx
    rw [e' _ _ e]
    exact (h.low y hy).map _

end aux_sym_280

theorem aux_sym_280.complex_le_lem_25 (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.AuxNs55 M B ω) {c : ℂ}
    (c₀ : c ≠ 0)
    (low : ∀ b, X.AuxNs5471 M B (c • X.aux_decl_183 b))
    (fixed : ∀ b (σ : Γ), σ.1 ω = ω → ∀ x, X.map (M • x) = 0 →
      σ.1 (c * X.aux_decl_183 b x) = c * X.aux_decl_183 b x) :
    ∃ m ≤ (16 * k) ^ (2 * g) * B, ∃ ψ : Fin m → auxDef_5114 (Fin g) → ℂ, X.AuxNs3886 ψ ∧
      ∀ i, X.AuxNs5471 M (aux_decl_888 B B) (ψ i) := by
  obtain ⟨r, hr, s, hs⟩ := submodule_complex_le_of_subgroup_lem h.orbit
  obtain ⟨a, ha, mul, lin⟩ := complex_eq_lem_703 (X := X)
  let w : auxDef_246 (Fin g) (16 * k) → X.submoduleComplexDef_21 := fun b =>
    c • ⟨X.aux_decl_183 b, aux_lem_14317 b, fun σ => aux_exists_lem_503 σ b⟩
  have hw : ∀ b (σ : Γ), σ.1 ω = ω → a σ (w b) = w b := fun b σ e =>
    Subtype.ext ((a σ (w b)).2.1.ext M₀ hM (w b).2.1 fun x hx =>
      ((ha σ (w b)).aux_sym_3559 M₀ (h.fixed σ e) hx).trans (fixed b σ e x hx))
  let φ : auxDef_246 (Fin g) (16 * k) × Fin r → X.submoduleComplexDef_21 := fun p =>
    ∑ j, (s j).1 ω ^ (p.2 : ℕ) • a (s j) (w p.1)
  let e := (Fintype.equivFin (auxDef_246 (Fin g) (16 * k) × Fin r)).symm
  have lw : ∀ b j, X.AuxNs5471 M B (a (s j) (w b)).1 :=
    fun b j => (low b).aux_sym_114 M₀ (ha (s j) (w b))
  have val : ∀ p x, (φ p).1 x = ∑ j, (s j).1 ω ^ (p.2 : ℕ) * (a (s j) (w p.1)).1 x := fun p x => by
    simp [φ]
  refine ⟨_, ?_, fun i => (φ (e i)).1, ⟨fun i => (φ (e i)).2.1, fun σ i => ?_, fun b => ?_⟩,
    fun i => ⟨fun n x n₀ hx => ?_, fun x hx => ?_⟩⟩
  · simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ]
    rw [← pow_add, ← two_mul]
    exact Nat.mul_le_mul_left _ hr
  · have k₁ := ha σ (φ (e i))
    rwa [show a σ (φ (e i)) = φ (e i) from (hs _ a mul lin _ (hw _)).1 _ σ] at k₁
  · have k₁ := Submodule.mem_map_of_mem (f := X.submoduleComplexDef_21.subtype) (hs _ a mul lin _ (hw b)).2
    rw [Submodule.map_span] at k₁
    have k₂ : X.aux_decl_183 b = c⁻¹ • X.submoduleComplexDef_21.subtype (w b) := (inv_smul_smul₀ c₀ _).symm
    rw [k₂]
    refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ k₁)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨e.symm (b, i), by simp only [Equiv.apply_symm_apply]; rfl⟩
  · beta_reduce
    rw [val]
    exact Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((h.low.map _).aux_lem_21.pow _).mul ((lw _ j).aux_sym_4310 n x n₀ hx)
  · beta_reduce
    rw [val]
    exact AuxNs4488.trace hr ((e i).2.2.le.trans hr) (fun j => h.low.map _) fun j => (lw _ j).low x hx

end AuxNs4304

end
