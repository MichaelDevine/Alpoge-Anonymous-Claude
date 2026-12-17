module

public import Proofs.Measure.MeasureGaloisNumberField154
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureGaloisNumberFieldLe226
public import Proofs.Measure.MeasurableMeasureGalois3
public import Proofs.Topology.TendstoNhdsFilter33
public import Proofs.Measure.MeasureGaloisNumberFieldEq60

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : AuxNs3964 L)

theorem finset_sum_mem_of_alg_hom_lem_2 {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → AuxNs2220 L} {n m F : ℕ} {Λ : ℝ}
    (h : E.AlgHomStruct2 f n m F Λ) (g : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℕ → ℝ) :
    ∑ a, ∑ τ, ∑ j ∈ Finset.range E.aux_sym_7328, ∑ l ∈ Finset.range (f a τ j), g (E.auxDef_12773 (τ, j)) (E.auxDef_2186 j) l =
      ∑ V ∈ E.auxDef_252, ∑ k ∈ Finset.range (E.aux_sym_1039 V), ∑ l ∈ Finset.range (E.aux_sym_6684 (sumDef_185 f) V k), g V k l := by
  classical
  have h_step_17317 : ∀ x : (L ≃ₐ[ℚ] L) × ℕ,
      ∑ a, ∑ l ∈ Finset.range (f a x.1 x.2), g (E.auxDef_12773 x) (E.auxDef_2186 x.2) l =
        ∑ l ∈ Finset.range (sumDef_185 f x.1 x.2), g (E.auxDef_12773 x) (E.auxDef_2186 x.2) l := by
    intro x
    by_cases h0 : ∀ a, f a x.1 x.2 = 0
    · simp [sumDef_185, h0]
    · push_neg at h0
      obtain ⟨a₀, ha₀⟩ := h0
      have hz : ∀ b, b ≠ a₀ → f b x.1 x.2 = 0 := fun b hb => (h.disjoint b a₀ hb x.1 x.2).resolve_right ha₀
      rw [Finset.sum_eq_single a₀ (fun b _ hb => by rw [hz b hb]; simp) (by simp)]
      have hs : sumDef_185 f x.1 x.2 = f a₀ x.1 x.2 :=
        Finset.sum_eq_single a₀ (fun b _ hb => hz b hb) (by simp)
      rw [hs]
  have e1 : ∑ a, ∑ τ, ∑ j ∈ Finset.range E.aux_sym_7328, ∑ l ∈ Finset.range (f a τ j), g (E.auxDef_12773 (τ, j)) (E.auxDef_2186 j) l =
      ∑ x ∈ Finset.univ ×ˢ Finset.range E.aux_sym_7328,
        ∑ l ∈ Finset.range (sumDef_185 f x.1 x.2), g (E.auxDef_12773 x) (E.auxDef_2186 x.2) l := by
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => h_step_17317 (τ, j)
  rw [e1]
  conv_rhs => rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x : (L ≃ₐ[ℚ] L) × ℕ => (⟨E.auxDef_12773 x, E.auxDef_2186 x.2⟩ : Σ _ : (L ≃ₐ[ℚ] L) × ℕ, ℕ))
    (fun p : (Σ _ : (L ≃ₐ[ℚ] L) × ℕ, ℕ) => E.auxDef_11666 p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hx2 : x.2 < E.aux_sym_7328 := Finset.mem_range.1 (Finset.mem_product.1 hx).2
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
    exact ⟨Finset.mem_image_of_mem _ hx, (E.lt_of_alg_hom_lem_10 x hx2).2⟩
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
    exact (E.lt_of_alg_hom_lem_13 hp.1 hp.2).2
  · intro x hx
    have hx2 : x.2 < E.aux_sym_7328 := Finset.mem_range.1 (Finset.mem_product.1 hx).2
    exact (E.lt_of_alg_hom_lem_10 x hx2).1
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨V, k⟩ := p
    obtain ⟨hT, hlt⟩ := E.lt_of_alg_hom_lem_13 hp.1 hp.2
    have h2 := E.lt_of_alg_hom_lem_10 (E.auxDef_11666 V k) hlt
    rw [hT] at h2
    obtain ⟨h_step_30231, h2b⟩ := h2
    have aux_sym_6640 : k * E.m₁ ≤ V.2 := (Nat.le_div_iff_mul_le (by linarith [E.fld_423])).1
      (Nat.lt_succ_iff.1 hp.2)
    have aux_sym_969 : E.auxDef_2186 (E.auxDef_11666 V k).2 * E.m₁ ≤ V.2 :=
      (Nat.le_div_iff_mul_le (by linarith [E.fld_423])).1 (Nat.lt_succ_iff.1 h2b)
    have hsnd := congrArg Prod.snd h_step_30231
    simp only [auxDef_11666] at hsnd aux_sym_969
    have hmul : E.auxDef_2186 (V.2 - k * E.m₁) * E.m₁ = k * E.m₁ := by omega
    have hk : E.auxDef_2186 (V.2 - k * E.m₁) = k :=
      Nat.eq_of_mul_eq_mul_right (by linarith [E.fld_423]) hmul
    simp only [auxDef_11666, Sigma.mk.injEq, heq_eq_eq]
    exact ⟨hT, hk⟩
  · intro x hx
    have hx2 : x.2 < E.aux_sym_7328 := Finset.mem_range.1 (Finset.mem_product.1 hx).2
    obtain ⟨h1, h2⟩ := E.lt_of_alg_hom_lem_10 x hx2
    simp only [aux_sym_6684, if_pos h2, h1]

theorem aux_lem_27419 (g : AuxNs2220 L) {m q : ℕ} (hg : ∀ τ j, g τ j ≤ m) (h1 : 1 ≤ m) (h2 : m ≤ E.sc.n)
    (h3 : (m : ℝ) ≤ E.Z) (hq : aux_sym_7570 E.w E.sc m q) : E.AuxNs2627 m (E.aux_sym_205 g) q := ⟨h1, h2, h3, AuxNs3630.aux_sym_7704 E hg, hq⟩

theorem aux_lem_6145 {m F q : ℕ} (h : E.auxDef_6628 m (2 * F) q) : E.AuxNs421 m F q := by
  obtain ⟨h1, h2, h3⟩ := h
  have h_step_2954 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_step_44419 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast h_step_2954
  have hP : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have aux_sym_2439 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  refine ⟨?_, ?_, h3⟩
  · have hu : (E.Υ : ℝ) ^ 2 ≤ (E.Υ : ℝ) ^ 4 := pow_le_pow_right₀ h_step_44419 (by norm_num)
    rcases le_or_gt 0 (E.sc.Y ^ m) with hy | hy
    · exact le_trans (mul_le_mul_of_nonneg_left hu hy) h1
    · have : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 < 0 := mul_neg_of_neg_of_pos hy (by positivity)
      linarith
  · calc E.P ^ F * E.Υ ^ 2 ≤ E.P ^ (2 * F) * E.Υ ^ 4 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hP (by omega)) (Nat.pow_le_pow_right h_step_2954 (by norm_num))
      _ ≤ q := h2

theorem le_of_alg_hom_lem_14 {g g' : AuxNs2220 L} (h : ∀ τ j, g τ j ≤ g' τ j) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    E.algHomFinsetSumDef_4 g V ≤ E.algHomFinsetSumDef_4 g' V := by
  unfold algHomFinsetSumDef_4
  exact Finset.sum_le_sum fun x _ => h x.1 x.2

theorem eq_zero_of_alg_hom_lem_21 (τ : L ≃ₐ[ℚ] L) (j q : ℕ) [NeZero q] (X : aux_sym_1797 → aux_sym_8728 E.w.D q) :
    E.ℛ.aux_sym_3555 (E.aux_sym_205 (aux_sym_7240 τ j 0)) q X = 0 := by
  have h0 : E.aux_sym_205 (aux_sym_7240 τ j 0) = 0 := by
    funext τ' k μ
    simp [aux_sym_205, aux_sym_7240]
  rw [h0]
  exact E.ℛ.zero q X

theorem aux_eq_zero_lem_1145 : aux_sym_2804 (0 : E.w.W.M.F) = 0 := dist_self _

theorem aux_eq_zero_lem_975 (x : E.S.X) : E.S.b 0 x = 0 := by
  simp only [AuxNs2966.b, AuxNs2966.aux_sym_195, aux_sym_9762.b, aux_sym_10020.eq_zero_of_nnreal_lem]
  exact aux_sym_4249.AuxNs355.aux_eq_zero_lem_143 _ _

theorem alg_hom_card_le_lem_2 {ι : Type} [Fintype ι] (κ : ℕ) (hι : (Fintype.card ι : ℝ) ≤ E.Z ^ κ) :
    (Fintype.card ι : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.aux_sym_7328 ≤ E.Z ^ (κ + 2) ∧
      (E.auxDef_252.card : ℝ) ≤ E.Z ^ 2 ∧ 0 ≤ E.auxDef_5233 ∧ E.auxDef_5233 ≤ 1 := by
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_43967 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z := by
    have hc : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
      rw [E.w.finrank_card_eq_lem, ← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank ℚ L
    rw [hc]
    have hP2 : (2 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast (le_trans (by norm_num) E.aux_sym_10850)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ 2 ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_two_pow_self).le
    calc ((Fintype.card E.w.D : ℕ) : ℝ) ≤ 2 ^ Fintype.card E.w.D := h2
      _ ≤ (E.P : ℝ) ^ Fintype.card E.w.D := pow_le_pow_left₀ (by norm_num) hP2 _
      _ ≤ E.Z := E.pow_le
  have h_step_19372 : (E.aux_sym_7328 : ℝ) ≤ E.Z := by
    have hK : (E.aux_sym_7328 : ℝ) ≤ E.g.K := by
      rw [E.aux_sym_8422]
      push_cast
      have : (1 : ℝ) ≤ E.N₁ := by exact_mod_cast (le_trans (by norm_num) E.fld_1473)
      nlinarith [(Nat.cast_nonneg E.aux_sym_7328 : (0 : ℝ) ≤ E.aux_sym_7328)]
    exact hK.trans E.aux_sym_8480
  have hη := E.g.fld_2681
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.fld_1473
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (Fintype.card ι : ℝ) * Fintype.card (L ≃ₐ[ℚ] L) * E.aux_sym_7328 ≤ E.Z ^ κ * E.Z * E.Z := by
          gcongr
      _ = E.Z ^ (κ + 2) := by ring
  · classical
    calc (E.auxDef_252.card : ℝ) ≤ ((Finset.univ ×ˢ Finset.range E.aux_sym_7328 : Finset ((L ≃ₐ[ℚ] L) × ℕ)).card : ℝ) := by
          unfold auxDef_252
          exact_mod_cast Finset.card_image_le
      _ = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.aux_sym_7328 := by
          rw [Finset.card_product, Finset.card_univ, Finset.card_range]; push_cast; ring
      _ ≤ E.Z * E.Z := by gcongr
      _ = E.Z ^ 2 := by ring
  · unfold auxDef_5233
    nlinarith
  · unfold auxDef_5233
    nlinarith [E.fld_1624]

end aux_sym_10207.AuxNs3964

end
