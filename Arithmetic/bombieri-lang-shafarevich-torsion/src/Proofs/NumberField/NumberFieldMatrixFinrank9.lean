import Proofs.NumberField.NumberFieldMatrixFinrankExists3

namespace AuxNs4304.AuxNs98

open AuxNs2092.K aux_sym_1701 Matrix SchemeGaloisNs NumberField Height Module CategoryTheory AlgebraicGeometry AuxNs3983 Filter MonObj
open AuxNs4536 (aux_decl_563 AuxNs6036)
open AuxNs4536.AuxNs6036

namespace AuxNs1812

variable {K : aux_decl_563} [NumberField K] {A : AuxNs6036 K} {m : ℕ}

private def aux_sym_10633 (c : A.AuxNs6103 m) : AuxNs6103 A.auxDef_7647.auxDef_13534.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private def auxDef_3596 (P : A.aux_sym_309) : aux_sym_3628 A.auxDef_7647.auxDef_13534 (RingHom.id K) := Additive.ofMul P

private theorem aux_lem_26162 (A : AuxNs6036 K) : ∃ (ε : aux_sym_4014 →+* ℂ) (U : _) (t : Fin (dim A.auxDef_7647.auxDef_13534) → _)
    (u : _ →+ aux_sym_3628 _ (ε.comp (algebraMap K aux_sym_4014))), RingHomComplexDerivStruct (X := A.auxDef_7647.auxDef_13534) (U := U) t u := by
  have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨ε⟩ : Nonempty (aux_sym_4014 →+* ℂ) := ⟨(IsAlgClosed.lift : aux_sym_4014 →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨_, u, U, t, -, h₁, h₂, h₃, h₄⟩ := ((AuxNs4536.aux_sym_4681.1 K).2 A).2.2.2.1 (ε.comp (algebraMap K aux_sym_4014))
  exact ⟨ε, U, t, u, h₁, h₂, h₃, h₄⟩

private theorem aux_le_lem_3527 {x c d : ℝ} (hd : 1 ≤ d) (h : x * d ≤ c) : x ≤ |c| := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (abs_nonneg c)
  · nlinarith [le_abs_self c]

private theorem aux_lem_30479 (un : AuxNs3325) (rules : AuxNs2969) {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}
    {Y : AuxNs3983 g k Γ} {a : V (Fin g)} (fixed : Y.AuxNs5938 a) (j : ℕ) : Y.AuxNs5938 (j • a) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [zero_smul]
    intro σ
    have := (un _ _ _ Y σ).2.1 0 0 (by simp)
    have e : aux_sym_152 (0 : aux_sym_9092 (Fin g)) = 0 := by ext <;> simp [aux_sym_152]
    rwa [e] at this
  · exact ((rules _ _ _ Y a 0 fixed).2 j (j • a) hj.ne' (by simp)).1

theorem aux_exists_lem_177 (un : AuxNs3325) (field : AuxNs6624) (free : AuxNs1969) (compare : AuxNs303)
    (rules : AuxNs2969) (lift : AuxNs6016) (law : AuxNs6242) (aux_sym_9975 : AuxNs1616) (point : AuxNs792)
    (limit : AuxNs560) (X : A.AuxNs6103 m) (P : A.aux_sym_309) : ∃ q, X.numberFieldTendstoNhdsDef P q := by
  obtain ⟨ε, U, t, u, hu⟩ := aux_lem_26162 A
  obtain ⟨k, ⟨Z⟩⟩ := lift K _ ε m (aux_sym_10633 X) U t u hu
  obtain ⟨Y, hY⟩ := law K _ ε m _ U t u hu k Z
  obtain ⟨aux_sym_1762, ne, -⟩ := aux_sym_9975 K _ ε m _ U t u hu k Z Y hY
  obtain ⟨a, fixed, ha⟩ := point K _ ε m _ U t u hu k Z Y (auxDef_3596 P) hY
  have index := finrank_ne_zero_lem_3 (K := K) (e := ε)
  have aux_sym_5096 := aux_lem_30479 un rules fixed
  have key (j : ℕ) : ∃ w : (Fin 4 → Fin m) → K, AuxNs352 (ε.comp (algebraMap K aux_sym_4014)) w (Z.aux_decl_263 · (j • a)) ∧
      X.aux_decl_136 (P ^ j) + X.aux_decl_136 (P ^ j)⁻¹ = logHeight w / (2 * finrank ℚ K) := by
    obtain ⟨x, hx⟩ := aux_exists_lem_137 X (P ^ j)
    obtain ⟨x', hx'⟩ := aux_exists_lem_137 X (P ^ j)⁻¹
    obtain ⟨w, hw, e⟩ := (ha j).2.2 x x' (by
      rw [natCast_zsmul]
      exact hx.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩) (by
      rw [natCast_zsmul]
      exact hx'.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩)
    rw [natCast_zsmul] at hw
    refine ⟨w, hw, ?_⟩
    rw [finrank_eq_of_number_field_lem_6 X hx, finrank_eq_of_number_field_lem_6 X hx', e]
    field_simp
  choose w hw h_step_16362 using key
  obtain ⟨aux_sym_8942, aux_sym_8229, aux_sym_4565⟩ := field _ _ _ Y 4 (by norm_num) ⟨2, rfl⟩
  obtain ⟨L, _, _, i, -, hL⟩ := aux_sym_4565 _ index.1 le_rfl
  choose y hy using fun j : ℕ => hL (j • a) (aux_sym_5096 j)
  obtain ⟨ℓ, hℓ⟩ := limit _ 4 Y.Ω (((4 : ℕ) : ℝ) • a) L i y Y.aux_sym_5808 (by norm_num) dvd_rfl fun j => by
    convert hy j using 1
    funext b
    simp only [matrixComplexDef_182]
    rw [smul_comm]
  obtain ⟨L₁, _, _, i₁, c₁, h₁⟩ := compare _ _ _ Y 2 4 _ _ Z.aux_decl_263 (matrixComplexDef_182 4 Y.Ω) index.1 aux_sym_1762 aux_sym_8942 ne
  obtain ⟨L₂, _, _, i₂, c₂, h₂⟩ := compare _ _ _ Y 4 2 _ _ (matrixComplexDef_182 4 Y.Ω) Z.aux_decl_263 index.1 aux_sym_8942 aux_sym_1762 aux_sym_8229
  have d₁ : (1 : ℝ) ≤ finrank ℚ L₁ := Nat.one_le_cast.2 finrank_pos
  have d₂ : (1 : ℝ) ≤ finrank ℚ L₂ := Nat.one_le_cast.2 finrank_pos
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, ∀ j,
      D j = 16 * (logHeight (w j) / finrank ℚ K) - 4 * (logHeight (y j) / finrank ℚ L) := ⟨_, fun _ => rfl⟩
  have bound (j : ℕ) : |D j| ≤ |c₁| + |c₂| := by
    obtain ⟨x₁, y₁, hx₁, hy₁, le₁⟩ := h₁ _ (aux_sym_5096 j)
    obtain ⟨x₂, y₂, hx₂, hy₂, le₂⟩ := h₂ _ (aux_sym_5096 j)
    have e₁ := (div_eq_iff (by positivity)).1 (free _ L₁ K i₁ _ _ x₁ (w j) hx₁ (hw j))
    have e₂ := (div_eq_iff (by positivity)).1 (free _ L₁ L i₁ i _ y₁ (y j) hy₁ (hy j))
    have e₃ := (div_eq_iff (by positivity)).1 (free _ L₂ L i₂ i _ x₂ (y j) hx₂ (hy j))
    have e₄ := (div_eq_iff (by positivity)).1 (free _ L₂ K i₂ _ _ y₂ (w j) hy₂ (hw j))
    rw [e₁, e₂] at le₁
    rw [e₃, e₄] at le₂
    push_cast at le₁ le₂
    have a₁ := aux_le_lem_3527 d₁ (x := - D j) (c := c₁) (by rw [hD]; linarith)
    have a₂ := aux_le_lem_3527 d₂ (x := D j) (c := c₂) (by rw [hD]; linarith)
    rw [abs_le]
    constructor <;> linarith [abs_nonneg c₁, abs_nonneg c₂]
  have t₁ : Tendsto (fun j : ℕ => logHeight (y j) / (j : ℝ) ^ 2 / (16 * finrank ℚ L)) atTop
      (nhds (ℓ / (16 * finrank ℚ L))) :=
    hℓ.div_const _
  have t₂ : Tendsto (fun j : ℕ => D j / (64 * (j : ℝ) ^ 2)) atTop (nhds 0) := by
    have sq : Tendsto (fun j : ℕ => 64 * (j : ℝ) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm (fun j => ?_) ((tendsto_const_nhds (x := |c₁| + |c₂|)).div_atTop sq)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 64 * (j : ℝ) ^ 2)]
    exact div_le_div_of_nonneg_right (bound j) (by positivity)
  refine ⟨_, (t₁.add t₂).congr fun j => ?_⟩
  rw [h_step_16362 j, hD]
  ring

end AuxNs1812

theorem aux_sym_4681 : AuxNs3325 → AuxNs6624 → AuxNs1969 → AuxNs303 → AuxNs2969 → AuxNs6016 → AuxNs6242 → AuxNs1616 →
    AuxNs792 → AuxNs560 → AuxNs4536.AuxNs1812 :=
  fun un field free compare rules lift law aux_sym_9975 point limit =>
    ⟨fun _ _ A => ⟨AuxNs1812.aux_lem_15981 A, fun P => ⟨AuxNs1812.aux_subset_lem_123 P, fun _ X =>
      ⟨AuxNs1812.aux_exists_lem_137 X P, fun _ hy => AuxNs1812.finrank_eq_of_number_field_lem_6 X hy,
        AuxNs1812.aux_exists_lem_177 un field free compare rules lift law aux_sym_9975 point limit X P⟩⟩⟩,
      AuxNs1812.aux_lem_12282⟩

end AuxNs4304.AuxNs98
