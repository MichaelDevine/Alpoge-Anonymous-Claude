import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixLinearMapSubgroupIff

namespace AuxNs4304.AuxNs98

open AuxNs2092.K aux_sym_1701 Matrix NumberField Height Module AuxNs3983

namespace AuxNs2969

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ}

theorem of_complex_lem_504 {r : ℕ} {F : V (Fin g) → ℂ} (h : AuxNs3529 X.Ω X.lattice (r ^ 2) F) (ν : ℕ) :
    AuxNs3529 X.Ω X.lattice ((r * ν) ^ 2) fun x => F ((ν : ℝ) • x) := by
  have e : (((r * ν) ^ 2 : ℕ) : ℝ) = (ν : ℝ) ^ 2 * ((r ^ 2 : ℕ) : ℝ) := by push_cast; ring
  exact ⟨e ▸ aux_lem_1884 h.1 _, fun l hl => by rw [e, eq_of_complex_lem_800, ← aux_eq_lem_14763, h.2 _ (nsmul_mem hl ν)]⟩

theorem aux_lem_19277 {σ : Γ} {a : V (Fin g)} (h : X.auxDef_8468 σ a a) {ν : ℕ} (h_step_20693 : ν ≠ 0) :
    X.auxDef_8468 σ (ν • a) (ν • a) := by
  intro r r₀ hr
  obtain ⟨κ, aux_sym_6518, e⟩ := h (r * ν) (mul_ne_zero r₀ h_step_20693) (hr.mul_right ν)
  refine ⟨κ, aux_sym_6518, fun F F' hF hF' c => ?_⟩
  have c' : AuxNs2310 σ.1 (X.action σ) (fun x => F ((ν : ℝ) • x)) fun x => F' ((ν : ℝ) • x) := by
    simpa only [Nat.cast_one, div_one] using c.aux_sym_226 ν one_ne_zero
  have := e _ _ (of_complex_lem_504 hF ν) (of_complex_lem_504 hF' ν) c'
  simpa only [Nat.cast_smul_eq_nsmul] using this

theorem aux_lem_30479 {a : V (Fin g)} (h : X.AuxNs5938 a) {ν : ℕ} (h_step_20693 : ν ≠ 0) : X.AuxNs5938 (ν • a) :=
  fun σ => aux_lem_19277 (h σ) h_step_20693

theorem aux_lem_5932 (hU : AuxNs3325) {a a' : V (Fin g)} (h : X.AuxNs5938 a) {ν : ℕ} (h_step_20693 : ν ≠ 0)
    (hp : ν • a - a' ∈ X.auxDef_170) : X.AuxNs5938 a' := fun σ => by
  have m : a' - ν • a ∈ X.auxDef_170 := by rw [← neg_sub]; exact neg_mem hp
  exact ((hU g k Γ X σ).1 _ _ a' a' (aux_lem_19277 (h σ) h_step_20693) m).2 m

theorem of_ring_hom_complex_lem_3 {r : ℕ} {ι L : Type} [Field L] {G : ι → V (Fin g) → ℂ}
    (hG : ∀ l, AuxNs3529 X.Ω X.lattice (r ^ 2) (G l)) {x p : V (Fin g)} (hp : p ∈ X.auxDef_170)
    {i : L →+* ℂ} {y : ι → L} (h : AuxNs352 i y (G · x)) : AuxNs352 i y (G · (x + p)) := by
  obtain ⟨l, hl, rfl⟩ := AuxNs3983.aux_iff_lem_123.1 hp
  obtain ⟨κ, aux_sym_6518, e⟩ := h
  obtain ⟨c, c₀, hc⟩ : ∃ c : ℂ, c ≠ 0 ∧ ∀ m, G m x = c * G m (x + aux_sym_152 l) := by
    refine ⟨ex (((r ^ 2 : ℕ) : ℝ) * sym (aux_sym_152 l) x), aux_sym_6445.aux_ne_zero_lem_866 _, fun m => ?_⟩
    have t := congrFun ((hG m).2 l hl) x
    rw [aux_sym_79] at t
    exact t.symm
  refine ⟨c⁻¹ * κ, mul_ne_zero (inv_ne_zero c₀) aux_sym_6518, funext fun m => ?_⟩
  have e' := congrFun e m
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at e' ⊢
  rw [hc m] at e'
  rw [mul_assoc, ← e', ← mul_assoc, inv_mul_cancel₀ c₀, one_mul]

theorem eventually_filter_le_lem_73 (c : ℝ) {K : ℝ} (K₀ : 0 < K) : ∀ᶠ j : ℕ in Filter.atTop, c ≤ K * (j : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (c / K)
  filter_upwards [Filter.eventually_ge_atTop (N + 1)] with j hj
  have h1 : (N : ℝ) + 1 ≤ j := by exact_mod_cast hj
  have h2 : c ≤ K * N := by rw [div_le_iff₀ K₀] at hN; linarith
  have h3 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
  calc c ≤ K * N := h2
    _ ≤ K * j := by gcongr; linarith
    _ ≤ K * j ^ 2 := by gcongr

theorem le_of_complex_lem_44 (hC : AuxNs303) {a : V (Fin g)} {η : ℝ} (ha : X.AuxNs5938 a) {r : ℕ} {ι : Type} [Fintype ι]
    {F : ι → V (Fin g) → ℂ} (hΓ : Γ.index ≠ 0) (hF : X.AuxNs5205 r F) (hz : ∀ x, ∃ l, F l x ≠ 0)
    (hg : numberFieldFinrankRingHomDef_26 F a (r ^ 2 * η)) : 0 ≤ η := by
  obtain ⟨L, _, _, i, c, hc⟩ := hC g k Γ X r r ι ι F F hΓ hF hF hz
  by_contra! hη
  have r₀ : (0 : ℝ) < r ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hF.ne_zero)) 2
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have ε₀ : 0 < -(r ^ 2 * η) / 2 := by nlinarith
  obtain ⟨j, hj, j₁⟩ := ((hg _ ε₀).and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨x, -, hx, -, -⟩ := hc (j • a) (aux_lem_30479 ha (by omega))
  have b := hj L i x hx
  have j₀ : (1 : ℝ) ≤ j := by exact_mod_cast j₁
  have n : (r ^ 2 * η + -(r ^ 2 * η) / 2) * (j : ℝ) ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have := mul_neg_of_pos_of_neg d₀ n
  linarith [logHeight_nonneg x]

theorem of_complex_lem_709 (hH : AuxNs1969) (hC : AuxNs303) {a : V (Fin g)} {η : ℝ} (ha : X.AuxNs5938 a)
    {r s : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {F : ι → V (Fin g) → ℂ} {G : κ → V (Fin g) → ℂ}
    (hΓ : Γ.index ≠ 0) (hF : X.AuxNs5205 r F) (hG : X.AuxNs5205 s G) (hz : ∀ x, ∃ l, F l x ≠ 0)
    (hg : numberFieldFinrankRingHomDef_26 F a (r ^ 2 * η)) : numberFieldFinrankRingHomDef_26 G a (s ^ 2 * η) := by
  obtain ⟨L, _, _, i, c, hc⟩ := hC g k Γ X r s ι κ F G hΓ hF hG hz
  intro ε ε₀
  have r₀ : (0 : ℝ) < r ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hF.ne_zero)) 2
  have s₀ : (0 : ℝ) < s ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hG.ne_zero)) 2
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have δ₀ : 0 < r ^ 2 * ε / (2 * s ^ 2) := by positivity
  have K₀ : 0 < r ^ 2 * finrank ℚ L * (ε / 2) := by positivity
  filter_upwards [hg _ δ₀, eventually_filter_le_lem_73 c K₀, Filter.eventually_ge_atTop 1] with j hj hb j₁ L' _ _ i' y' hy'
  obtain ⟨x, y, hx, hy, hxy⟩ := hc (j • a) (aux_lem_30479 ha (by omega))
  have e := hH κ L L' i i' (G · (j • a)) y y' hy hy'
  have aux_sym_3409 := hj L i x hx
  have h_step_54267 : r ^ 2 * logHeight y ≤ r ^ 2 * (finrank ℚ L * ((s ^ 2 * η + ε) * j ^ 2)) :=
    calc r ^ 2 * logHeight y ≤ s ^ 2 * logHeight x + c := hxy
      _ ≤ s ^ 2 * (finrank ℚ L * ((r ^ 2 * η + r ^ 2 * ε / (2 * s ^ 2)) * j ^ 2)) +
          r ^ 2 * finrank ℚ L * (ε / 2) * j ^ 2 := by gcongr
      _ = r ^ 2 * (finrank ℚ L * ((s ^ 2 * η + ε) * j ^ 2)) := by
        have s₁ : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hG.ne_zero
        field_simp
        ring
  have h_step_7200 := le_of_mul_le_mul_left h_step_54267 r₀
  have h_step_16849 : (0 : ℝ) < finrank ℚ L' := Nat.cast_pos.2 finrank_pos
  have : logHeight y' / finrank ℚ L' ≤ (s ^ 2 * η + ε) * j ^ 2 := by
    rw [← e, div_le_iff₀ d₀]
    linarith
  rw [div_le_iff₀ h_step_16849] at this
  linarith

theorem of_complex_lem_168 (hH : AuxNs1969) (hC : AuxNs303) {a : V (Fin g)} {η : ℝ} (ha : X.AuxNs5938 a) {r : ℕ}
    {ι : Type} [Fintype ι] {F : ι → V (Fin g) → ℂ} (hΓ : Γ.index ≠ 0) (hF : X.AuxNs5205 r F)
    (hz : ∀ x, ∃ l, F l x ≠ 0) (hg : numberFieldFinrankRingHomDef_26 F a (r ^ 2 * η)) : X.AuxNs6367 a η :=
  ⟨le_of_complex_lem_44 hC ha hΓ hF hz hg, fun _ _ _ _ hG => of_complex_lem_709 hH hC ha hΓ hF hG hz hg⟩

theorem aux_lem_12768 {a a' : V (Fin g)} {η : ℝ} {ν : ℕ} (h_step_20693 : ν ≠ 0) (hp : ν • a - a' ∈ X.auxDef_170)
    (h : X.AuxNs6367 a η) : X.AuxNs6367 a' (ν ^ 2 * η) := by
  have v₀ : (0 : ℝ) < ν ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero h_step_20693)) 2
  refine ⟨mul_nonneg v₀.le h.1, fun r ι _ G hG ε ε₀ => ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h.2 r ι G hG (ε / ν ^ 2) (div_pos ε₀ v₀))
  refine Filter.eventually_atTop.2 ⟨N, fun j hj L _ _ i y hy => ?_⟩
  have h_step_24282 : N ≤ j * ν := le_trans hj (Nat.le_mul_of_pos_right j (Nat.pos_of_ne_zero h_step_20693))
  have e : j • a' + j • (ν • a - a') = (j * ν) • a := by rw [← smul_add, add_sub_cancel, mul_smul]
  have := hN _ h_step_24282 L i y (e ▸ of_ring_hom_complex_lem_3 hG.form (nsmul_mem hp j) hy)
  calc logHeight y ≤ finrank ℚ L * ((r ^ 2 * η + ε / ν ^ 2) * ((j * ν : ℕ) : ℝ) ^ 2) := this
    _ = finrank ℚ L * ((r ^ 2 * (ν ^ 2 * η) + ε) * j ^ 2) := by push_cast; field_simp

end AuxNs2969

open AuxNs2969 in
theorem aux_sym_981 : AuxNs3325 → AuxNs1969 → AuxNs303 → AuxNs2969 := by
  intro hU hH hC g k Γ X a η ha
  exact ⟨fun _ _ _ _ hΓ hF hz hg => of_complex_lem_168 hH hC ha hΓ hF hz hg,
    fun _ _ h_step_20693 hp => ⟨aux_lem_5932 hU ha h_step_20693 hp, aux_lem_12768 h_step_20693 hp⟩⟩

end AuxNs4304.AuxNs98
