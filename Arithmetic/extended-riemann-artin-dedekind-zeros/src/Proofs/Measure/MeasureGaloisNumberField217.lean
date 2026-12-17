module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.General.AuxModule153
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureGaloisNumberField170
public import Proofs.Measure.MeasureGaloisNumberFieldLe40
public import Proofs.Measure.MeasureGaloisNumberFieldLe24

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field
open aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624.MeasureGaloisNs101 aux_sym_10207.AuxNs4780

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

abbrev auxDef_2800 {ι : Type} (x y : ι) : Type := {z : ι // z ≠ x ∧ z ≠ y}

def auxDef_7475 {ι : Type} (q : ι → ℕ) (x y : ι) : auxDef_2800 x y ⊕ Unit → ℕ := Sum.elim (fun z => q z.1) (fun _ => q y)

instance h_step_24023 {ι : Type} (q : ι → ℕ) [∀ z, NeZero (q z)] (x y : ι) (γ : auxDef_2800 x y ⊕ Unit) :
    NeZero (auxDef_7475 q x y γ) := by
  cases γ <;> simp only [auxDef_7475, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

def auxDef_211 {ι : Type} [DecidableEq ι] (a : ι → aux_sym_4209 L) (x y : ι) : ι → aux_sym_4209 L :=
  fun z => if z = x then a y else if z = y then a x else a z

open Classical in
theorem number_field_ring_hom_eq_zero_lem_4 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m i₀ : ℕ) (F : ℕ → AuxNs2220 L) (a : ι → aux_sym_4209 L) (x y : ι)
      (Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z)) (τ : L ≃ₐ[ℚ] L) (j₁ : ℕ)
      (C : Type) [Fintype C] [DecidableEq C] (c₀ : C) (ul : C → 𝓞 L) (Fs : Finset (𝓞 L)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → x ≠ y → j₁ < E.aux_sym_7328 →
      F (i₀ + 1) = Function.update (F i₀) τ (Function.update (F i₀ τ) j₁ (F i₀ τ j₁ + 1)) →
      (∀ τ' j, F (i₀ + 1) τ' j ≤ m) → a x = E.aux_sym_205 (F (i₀ + 1)) → a y = E.aux_sym_205 (F i₀) →
      (∃ e, Q = E.P ^ e) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) → E.AuxNs421 m 0 Q →
      (∀ z, E.AuxNs2627 m (a z) (q z)) → E.AuxNs2627 m (a y) (q x) → E.AuxNs2627 m (a x) (q y) → E.auxDef_4480 X →
      Fs.card ≤ 2 → ul c₀ = 0 → Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) = Fintype.card C →
      (Fintype.card C : ℝ) ≤ E.sc.T → Function.Injective (fun v => E.p.1.ι (τ • ul v)) →
      (∀ v (n : ℤ), n < 0 → τ • ul v ≠ (n : 𝓞 L)) → (∀ v, NumberField.house (ul v : L) ≤ E.sc.T ^ 62) →
      ∃ D : AuxNs316.aux_sym_2505 E.w (AuxStruct286.depth E.sc m) E.g E.aux_sym_2847 (auxDef_2800 x y) (∀ z : auxDef_2800 x y, aux_sym_8728 E.w.D (q z.1))
          (aux_sym_8728 E.w.D (q y)) (q x) (auxDef_7475 q x y) C E.S,
        D.aux_sym_7877.X = X x ∧ D.Y = X y ∧ D.aux_sym_7877.T₀ = (fun o (z : auxDef_2800 x y) => X z.1 o) ∧ D.aux_sym_7877.T₁ = X y ∧
        D.aux_sym_7877.aux_sym_998 = E.g.β ∧ D.aux_sym_7877.τ = τ ∧ D.lo = E.expDef_32 j₁ ∧ D.hi = E.expDef_32 j₁ * Real.exp E.auxDef_5233 ∧
        D.c₀ = c₀ ∧ D.ul = ul ∧ D.F = Fs ∧ D.sumDef_92 = sumDef_210 m (E.aux_sym_205 (F (i₀ + 1))) ∧
        D.aux_sym_1612 = sumDef_210 m (E.aux_sym_205 (F i₀)) ∧
        D.aux_sym_1718 = sumDef_210 m (a x) + ∑ z : auxDef_2800 x y, sumDef_210 m (a z.1) ∧
        (∀ u : 𝓞 L, NumberField.house (u : L) ≤ E.sc.T ^ 62 →
          D.aux_sym_7087 u (E.finsetDef_88 a q (Function.update X x (E.w.auxDef_6287 1 (X x) fun o => u * E.w.algHomDef_175 1 (X y) o)))) ∧
        D.auxDef_1186 (E.finsetDef_88 (auxDef_211 a x y) q X) := by
  intro κ
  obtain ⟨c₂, hc₂, h_step_14993⟩ := aux_sym_10207.AuxNs316.number_field_ring_hom_eq_zero_lem_6 hH
  refine ⟨c₂ + κ + 8, ?_⟩
  intro E h_step_1921 ι _ _ m i₀ F a x y Q q _ X τ j₁ C _ _ c₀ ul Fs hι hm1 h_step_38147 hmn hxy hj hF h_step_6425 hax hay h_step_50266 h_step_14307
    hqz h_step_51285 h_step_34073 h_step_54655 hfxy aux_sym_5952 hFs aux_sym_4223 h_step_35666 h_step_20556 hinj hneg h_step_6378
  obtain ⟨hcR, hZc, -⟩ := h_step_1921
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := by linarith
  have h_step_10079 : ∀ k, k ≤ c₂ + κ + 8 → E.Z ^ k ≤ E.sc.T := fun k hk =>
    (pow_le_pow_right₀ aux_sym_1266 hk).trans hZc
  have hZT : E.Z ≤ E.sc.T := by simpa using h_step_10079 1 (by omega)
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (card_le_lem_24 E).trans hZT
  have h_step_24039 : (Fintype.card ι : ℝ) ≤ E.sc.T := hι.trans (h_step_10079 κ (by omega))
  have hcard : (Fintype.card E.w.D : ℝ) * Fintype.card ι ≤ E.sc.T := by
    calc (Fintype.card E.w.D : ℝ) * Fintype.card ι ≤ E.Z * E.Z ^ κ :=
          mul_le_mul (card_le_lem_24 E) hι (Nat.cast_nonneg _) (by positivity)
      _ = E.Z ^ (κ + 1) := by ring
      _ ≤ E.sc.T := h_step_10079 _ (by omega)
  have hn' : (AuxStruct286.depth E.sc m).n = m := AuxStruct286.aux_eq_lem_8452 hm1 hmn
  have h_step_34429 : E.w.AuxNs3444 E.aux_sym_2847 (AuxStruct286.depth E.sc m) E.g := E.aux_sym_7415
  have h_step_16776 : 2 ≤ E.aux_sym_2847 := by omega
  have h_step_53485 : c₂ ≤ E.aux_sym_2847 := by omega
  have h_step_10953 : 1 ≤ E.g.β := (one_le_pow₀ aux_sym_9572).trans E.aux_sym_7415.1.2.2.2.1
  have h_step_45916 : 0 < E.g.β := by linarith
  have h_step_17974 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have h_step_38957 : (E.g.β * E.sc.T) ^ E.aux_sym_2847 ≤ E.sc.lo := E.aux_sym_7415.1.2.2.2.2.1
  have h_step_11548 : 1 ≤ E.sc.lo := (one_le_pow₀ h_step_17974).trans h_step_38957
  have h_step_2954 : E.sc.lo ≤ (E.Υ : ℝ) := by
    have h := E.fld_1571
    have hc : (E.Υ : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ E.υ := by
      unfold AuxNs3964.Υ AuxNs3964.P; push_cast; rfl
    rw [hc]
    nlinarith
  have h_step_42166 : (1 : ℝ) ≤ E.Υ := h_step_11548.trans h_step_2954
  have h_step_51132 : (E.g.β * E.sc.T) ^ E.aux_sym_2847 ≤ (E.Υ : ℝ) ^ 2 := h_step_38957.trans (h_step_2954.trans (by nlinarith))
  have h_step_33655 := aux_sym_7105 E
  have h_step_30814 : E.sc.Y ^ m * (E.g.β * E.sc.T) ^ E.aux_sym_2847 ≤ Q :=
    (mul_le_mul_of_nonneg_left h_step_51132 (pow_nonneg h_step_33655 _)).trans h_step_51285.1
  have h_step_3981 : ∀ z, (Q : ℝ) ≤ q z := by
    intro z
    by_cases hz : z = x
    · rw [hz, h_step_14307]; push_cast
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ h_step_42166)
    · rw [hqz z hz]
  have aux_sym_2965 : ∀ z, (AuxStruct286.depth E.sc m).Y ^ (AuxStruct286.depth E.sc m).n * (E.g.β * (AuxStruct286.depth E.sc m).T) ^ E.aux_sym_2847 ≤ q z ∧
      (Fintype.card E.w.D : ℝ) * Real.log (q z) ≤ (AuxStruct286.depth E.sc m).T := by
    intro z
    rw [hn']
    exact ⟨h_step_30814.trans (h_step_3981 z), (h_step_34073 z).2.2.2.2.2⟩
  have h_step_22081 : E.sc.T ^ E.aux_sym_2847 ≤ (E.Υ : ℝ) ^ 2 :=
    (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) h_step_10953) _).trans h_step_51132
  have hN : (q y : ℝ) * (AuxStruct286.depth E.sc m).T ^ E.aux_sym_2847 ≤ q x := by
    rw [hqz y hxy.symm, h_step_14307]; push_cast
    exact mul_le_mul_of_nonneg_left h_step_22081 (Nat.cast_nonneg _)
  have h_step_23016 : ∀ z, aux_sym_4209.aux_sym_7508 E.g (AuxStruct286.depth E.sc m).n (a z) := fun z => by
    rw [hn']; exact (h_step_34073 z).2.2.2.1
  have h_step_43862 : ∀ j : ℕ, E.g.β ≤ E.expDef_32 j := aux_le_lem_10248 E
  have hint : ∀ k μ, a y τ k μ ≤ a x τ k μ ∧ a x τ (k + 1) μ ≤ a y τ k μ := by
    intro k μ; rw [hax, hay]; exact aux_sym_1115 E hj hF k μ
  have aux_sym_3898 : ∀ k μ, (a x τ k μ : ℝ) - a y τ k μ ≠ 0 →
      E.g.β / (AuxStruct286.depth E.sc m).T ^ 2 ≤ E.g.β * ((a x τ k μ : ℝ) - a y τ k μ) ∧
        E.g.β * ((a x τ k μ : ℝ) - a y τ k μ) ≤ μ := by
    intro k μ h
    rw [hax, hay] at h ⊢
    obtain ⟨hμ, h1⟩ := eq_of_alg_hom_lem_53 E hj hF h
    rw [h1, mul_one]
    exact ⟨div_le_self h_step_45916.le (one_le_pow₀ aux_sym_9572), (h_step_43862 j₁).trans (exp_le_lem_330 E hμ).1⟩
  have heq : ∀ τ', τ' ≠ τ → a x τ' = a y τ' := by
    intro τ' h; rw [hax, hay]; exact aux_sym_3196 E hF h
  have h_step_49716 : (Fintype.card (auxDef_5664 E.w q x y) : ℝ) ≤ Real.exp (AuxStruct286.depth E.sc m).T :=
    exp_card_le_lem_10 E h_step_51285 hqz hι (h_step_10079 _ (by omega))
  have h_step_33525 : (Fintype.card (aux_sym_8728 E.w.D (q y)) : ℝ) ≤ Real.exp (AuxStruct286.depth E.sc m).T :=
    exp_card_le_of_log_lem_3 (h_step_34073 y).2.2.2.2.2
  let aux_sym_7877 := algHomExpLogDef_2 E.w (AuxStruct286.depth E.sc m) E.g E.aux_sym_2847 q X x y hxy a τ E.g.β h_step_34429 h_step_16776 hcard h_step_23016 le_rfl
    (le_mul_of_one_le_right h_step_45916.le (one_le_pow₀ aux_sym_9572)) hint aux_sym_3898 heq aux_sym_5952 h_step_49716 h_step_33525 aux_sym_2965 hN
  have h_step_54627 : 0 < E.expDef_32 j₁ := by linarith [h_step_43862 j₁]
  have h_step_26770 : E.expDef_32 j₁ ≤ E.expDef_32 j₁ * Real.exp E.auxDef_5233 :=
    le_mul_of_one_le_right h_step_54627.le (Real.one_le_exp (aux_le_lem_4251 E).1.le)
  have hhi : E.expDef_32 j₁ * Real.exp E.auxDef_5233 ≤ E.g.β * (AuxStruct286.depth E.sc m).T ^ 2 := aux_sym_6003 E hj hZT
  have h_step_3053 : aux_sym_7877.AuxNs6111 (E.expDef_32 j₁) (E.expDef_32 j₁ * Real.exp E.auxDef_5233) := by
    intro k μ h
    change (a x τ k μ : ℝ) - a y τ k μ ≠ 0 at h
    rw [hax, hay] at h
    exact exp_le_lem_330 E (eq_of_alg_hom_lem_53 E hj hF h).1
  have aux_sym_2752 : (2 : ℝ) ≤ Fintype.card C := by
    have aux_sym_9197 : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨c₀⟩
    have : Finite (𝓞 L ⧸ RingHom.ker E.p.1.ι) := Nat.finite_of_card_ne_zero (by omega)
    have : Nontrivial (𝓞 L ⧸ RingHom.ker E.p.1.ι) := Ideal.Quotient.nontrivial_iff.mpr (RingHom.ker_ne_top _)
    have h1 := Finite.one_lt_card (α := 𝓞 L ⧸ RingHom.ker E.p.1.ι)
    have h2 : 2 ≤ Fintype.card C := by omega
    exact_mod_cast h2
  have h_step_28292 : E.expDef_32 j₁ * Real.exp E.auxDef_5233 / E.expDef_32 j₁ ≤
      Fintype.card C * (1 - 1 / (AuxStruct286.depth E.sc m).T) := by
    rw [mul_div_cancel_left₀ _ h_step_54627.ne']
    exact exp_le_lem_189 E aux_sym_2752
  have h_step_24768 : (q y : ℝ) * (8 * E.sc.T ^ 66 * E.g.β) ≤ q x := by
    have h_step_40069 : 8 * E.sc.T ^ 66 * E.g.β ≤ (E.g.β * E.sc.T) ^ E.aux_sym_2847 := by
      have h_step_1384 := pow_pos (by linarith : (0 : ℝ) < E.sc.T) 66
      have h_step_21241 : 8 * E.sc.T ^ 66 ≤ E.sc.T ^ 67 := by rw [pow_succ]; nlinarith
      have hb : E.g.β ≤ E.g.β ^ 67 := le_self_pow₀ h_step_10953 (by norm_num)
      calc 8 * E.sc.T ^ 66 * E.g.β ≤ E.sc.T ^ 67 * E.g.β ^ 67 :=
            mul_le_mul h_step_21241 hb h_step_45916.le (by positivity)
        _ = (E.g.β * E.sc.T) ^ 67 := by ring
        _ ≤ (E.g.β * E.sc.T) ^ E.aux_sym_2847 := pow_le_pow_right₀ h_step_17974 (by omega)
    rw [hqz y hxy.symm, h_step_14307]; push_cast
    exact mul_le_mul_of_nonneg_left (h_step_40069.trans h_step_51132) (Nat.cast_nonneg _)
  obtain ⟨D, h_step_12970, hDF, h_step_44928, h_step_5325, h_step_22218, h_step_18569⟩ := h_step_14993 E.aux_sym_2847 h_step_53485 E.w (AuxStruct286.depth E.sc m) E.g h_step_34429
    (aux_sym_1782 x y) (auxDef_5664 E.w q x y) (aux_sym_8728 E.w.D (q y)) (q x) (auxDef_7490 q x y) aux_sym_7877 Fs hFs E.cp E.p E.S
    (E.expDef_32 j₁) (E.expDef_32 j₁ * Real.exp E.auxDef_5233) (h_step_43862 j₁) h_step_26770 hhi h_step_3053 C h_step_28292 c₀ ul aux_sym_4223 h_step_35666 h_step_20556 hinj
    hneg h_step_6378
  refine ⟨D, ?_, ?_, ?_, ?_, ?_, ?_, h_step_44928, h_step_5325, h_step_22218, h_step_18569, hDF, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_step_12970]; rfl
  · show D.aux_sym_7877.U (.inr ()) = X y
    rw [h_step_12970]; rfl
  · rw [h_step_12970]; rfl
  · rw [h_step_12970]; rfl
  · rw [h_step_12970]; rfl
  · rw [h_step_12970]; rfl
  · unfold AuxNs316.aux_sym_2505.sumDef_92
    rw [h_step_12970, hn', ← hax]
    rfl
  · unfold AuxNs316.aux_sym_2505.aux_sym_1612
    rw [h_step_12970, hn', ← hay]
    rfl
  · unfold AuxNs316.aux_sym_2505.aux_sym_1718 AuxNs316.aux_sym_2505.sumDef_92
    rw [h_step_12970, hn']
    rfl
  · intro u hu
    have hU := aux_lem_19588 E aux_sym_5952 hxy u
    have hUx := hU x
    rw [Function.update_self] at hUx
    refine ⟨E.w.algHomDef_175 1 (E.w.auxDef_6287 1 (X x) fun o => u * E.w.algHomDef_175 1 (X y) o), hUx.1.comp (aux_sym_1850 (E.w.aux_decl_33 1)), ?_, ?_⟩
    · rw [h_step_12970]
      exact le_of_number_field_card_lem_2 E aux_sym_5952 hxy u hu hd h_step_24768
    · have h1 := of_card_lem_74 E a q _ h_step_24039 h_step_34073 hU
      have h2 := aux_lem_31303 E hm1 hmn hxy a (fun z => (h_step_34073 z).2.2.2.1) h1
      have hV : (fun α : Option (aux_sym_1782 x y ⊕ Unit) =>
          α.elim (E.w.algHomDef_175 1 (E.w.auxDef_6287 1 (X x) fun o => u * E.w.algHomDef_175 1 (X y) o)) fun γ => E.w.algHomDef_175 1 (aux_sym_7877.U γ)) =
          fun β => E.w.algHomDef_175 1 (Function.update X x (E.w.auxDef_6287 1 (X x) fun o => u * E.w.algHomDef_175 1 (X y) o)
            (aux_sym_6703 x y hxy β)) := by
        funext α
        rcases α with _ | (γ | u')
        · simp [aux_sym_6703]
        · simp [aux_sym_6703, aux_sym_7877, algHomExpLogDef_2, auxDef_1704, Function.update_of_ne γ.2.1]
        · cases u'; simp [aux_sym_6703, aux_sym_7877, algHomExpLogDef_2, auxDef_1704, Function.update_of_ne hxy.symm]
      rw [h_step_12970]
      convert h2 using 2
      all_goals first | rfl | exact congrFun hV _
  · unfold AuxNs316.aux_sym_2505.auxDef_1186
    rw [h_step_12970]
    have h_step_9430 : ∀ z, E.AuxNs2627 m (auxDef_211 a x y z) (q z) := by
      intro z
      unfold auxDef_211
      split_ifs with hzx hzy
      · rw [hzx]; exact h_step_54655
      · rw [hzy]; exact hfxy
      · exact h_step_34073 z
    have h_step_45997 : ∀ z, AuxNs2909 (X z) := fun z => AuxNs634.MeasureGaloisNs79.aux_lem_20924 E.w X aux_sym_5952 z
    have h1 := of_card_lem_74 E (auxDef_211 a x y) q X h_step_24039 h_step_9430 h_step_45997
    have h2 := aux_lem_31303 E hm1 hmn hxy (auxDef_211 a x y) (fun z => (h_step_9430 z).2.2.2.1) h1
    have ha : aux_sym_7877.a ∘ @Equiv.swap _ (Classical.decEq _) (none, aux_sym_7877.τ) (some (.inr ()), aux_sym_7877.τ) =
        fun i => auxDef_211 a x y (aux_sym_6703 x y hxy i.1) i.2 := by
      funext p
      exact eq_of_alg_hom_option_lem a hxy τ heq p
    have hV : aux_sym_7877.V = fun β => E.w.algHomDef_175 1 (X (aux_sym_6703 x y hxy β)) := by
      funext α
      rcases α with _ | (γ | u')
      · rfl
      · rfl
      · cases u'; rfl
    rw [ha]
    convert h2 using 2
    all_goals first | rfl | exact congrFun hV _

end aux_sym_10207.AuxNs3964

end
