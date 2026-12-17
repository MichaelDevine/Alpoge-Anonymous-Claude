module

public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasureZmodDistLe70
public import Proofs.Metric.DistNnrealFinsetMem
public import Proofs.Finset.NnrealFinsetListMem
public import Proofs.Metric.DistLogNnrealLe13
public import Proofs.ZMod.ZmodNnreal9
public import Proofs.Measure.MeasurableMeasureIntegrableLe53

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3800

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

private theorem aux_lem_21887 {c c' : ℕ} (hcc : c ≤ c') {sc : AuxStruct286} {g : aux_sym_6503} {S z : ℝ}
    (h : aux_sym_7899 c' sc g S z) : aux_sym_7899 c sc g S z := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have hS1 : (1 : ℝ) ≤ S := le_trans (by norm_num) (h.fld_935.trans h.aux_sym_7790)
  have h_step_10953 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h.aux_sym_7415.2.2.2.1
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  exact ⟨AuxNs1240.mono hcc h.aux_sym_7415, h.fld_935, h.aux_sym_7790, le_trans (pow_le_pow_right₀ hS1 hcc) h.fld_767, h.aux_sym_9024,
    h.log_fld_46, h.aux_sym_8480, h.aux_sym_4968, h.fld_1681, le_trans (pow_le_pow_right₀ h_step_17974 hcc) h.fld_2759⟩

private theorem finset_eq_lem_41 (w : AuxNs1686) {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
    [DecidableEq ι] {Γ : σ × ι → Type} {Z : ∀ k, aux_sym_1797 → Γ k} (aux_sym_5944 : AuxNs2970 Z) (u : σ × ι → w.A.M.F)
    (hu : ∀ k, (u k).aux_sym_181 = 0 ∧ aux_sym_34 (Z k) (u k)) :
    aux_sym_4518 Finset.univ u = aux_sym_4518 Finset.univ fun i => aux_sym_4518 Finset.univ fun α => u (α, i) := by
  obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 aux_sym_5944 (x := u) fun k => ⟨aux_lem_25551 w.A.prod (hu k).1, (hu k).2⟩
  exact finset_eq_lem_45 hK u hmem

private theorem aux_eq_zero_lem_2168 (A : aux_sym_279) : AuxNs5943 {x : A.M.F | x.aux_sym_181 = 0} :=
  ⟨aux_sym_6440.aux_sym_8397, fun c u hu => by
    show (c • u).aux_sym_181 = 0
    rw [aux_sym_6440.aux_sym_1080, show u.aux_sym_181 = 0 from hu, mul_zero], fun u hu v aux_sym_6589 => by
    show (u ⊞₂ v).aux_sym_181 = 0
    rw [aux_sym_6440.aux_eq_lem_2289, show u.aux_sym_181 = 0 from hu, show v.aux_sym_181 = 0 from aux_sym_6589, add_zero]⟩

private theorem log_le_lem_691 {T S β : ℝ} {N c₁ c₂ c : ℕ} (hT : 100 ≤ T) (hS : 100 ≤ S) (hST : S ^ c ≤ T)
    (hβ : T ^ c ≤ β) (hcc : c₁ + c₂ + 8 ≤ c) (hN1 : 1 ≤ N) (h_step_38920 : (N : ℝ) ≤ T) :
    0 < (T ^ 2)⁻¹ / 4 ∧ (T ^ 2)⁻¹ / 4 ≤ 1 ∧ 4 * N * ((T ^ 2)⁻¹ / 4) ≤ √N * (S ^ c₁)⁻¹ ∧
      2 * (N * (S ^ c₂ + 2)) ≤ 2 * N * S ^ (c₂ + 1) ∧
      N * (β * S ^ c₂) + N * 2000 * (N * (S ^ c₂ + 2)) *
        Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤ 2 * N * β * S ^ (c₂ + 1) := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : 1 ≤ T := by linarith
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have aux_sym_6804 : (0 : ℝ) < N := by linarith
  have hc1 : 1 ≤ c := by omega
  have h_step_49971 : S ≤ T := le_trans (by simpa using pow_le_pow_right₀ hS1 hc1) hST
  have h_step_40353 : S ^ c₁ ≤ T := le_trans (pow_le_pow_right₀ hS1 (by omega)) hST
  have h_step_49271 : 0 < S ^ c₁ := pow_pos hS0 _
  have h_step_45712 : 1 ≤ S ^ c₂ := one_le_pow₀ hS1
  have h_step_35369 : S ^ c₂ + 2 ≤ S ^ (c₂ + 1) := by
    rw [pow_succ]
    nlinarith
  have aux_sym_10464 : 0 < T ^ 2 := by positivity
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · have : (T ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    linarith
  · have h1 : 4 * N * ((T ^ 2)⁻¹ / 4) = N / T ^ 2 := by ring
    have h2 : (N : ℝ) / T ^ 2 ≤ T⁻¹ := by
      rw [div_le_iff₀ aux_sym_10464, pow_two, ← mul_assoc, inv_mul_cancel₀ aux_sym_4786.ne', one_mul]
      exact h_step_38920
    have h3 : T⁻¹ ≤ (S ^ c₁)⁻¹ := inv_anti₀ h_step_49271 h_step_40353
    have h4 : (S ^ c₁)⁻¹ ≤ √N * (S ^ c₁)⁻¹ :=
      le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr hN)
    rw [h1]
    linarith
  · nlinarith
  ·
    have hA : 0 < 2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4) := by positivity
    have hA' : 2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4) = 8 * N * (S ^ c₂ + 2) * T ^ 2 := by
      field_simp
      ring
    have hSc : S ^ (c₂ + 1) ≤ T ^ (c₂ + 1) := pow_le_pow_left₀ hS0.le h_step_49971 _
    have aux_sym_5417 : Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤ 8 * T ^ (c₂ + 4) := by
      have h1 := Real.log_le_sub_one_of_pos hA
      rw [hA'] at h1 ⊢
      have h2 : 8 * N * (S ^ c₂ + 2) * T ^ 2 ≤ 8 * T * T ^ (c₂ + 1) * T ^ 2 := by
        have := mul_le_mul h_step_38920 (h_step_35369.trans hSc) (by positivity) aux_sym_4786.le
        nlinarith [pow_pos aux_sym_4786 2]
      have h3 : 8 * T * T ^ (c₂ + 1) * T ^ 2 = 8 * T ^ (c₂ + 4) := by ring
      linarith
    have aux_sym_5406 : 16000 * T ^ (c₂ + 5) ≤ T ^ c := by
      have h1 : T ^ (c₂ + 8) ≤ T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
      have h2 : T ^ (c₂ + 8) = T ^ (c₂ + 5) * T ^ 3 := by ring
      have h3 : (10 : ℝ) ^ 6 ≤ T ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
        norm_num at this ⊢
        linarith
      have h4 : 0 < T ^ (c₂ + 5) := by positivity
      nlinarith
    have h_step_2030 : 2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤ β := by
      have h5 : 2000 * (N : ℝ) * (8 * T ^ (c₂ + 4)) ≤ 16000 * T ^ (c₂ + 5) := by
        have : T ^ (c₂ + 5) = T * T ^ (c₂ + 4) := by ring
        rw [this]
        nlinarith [pow_pos aux_sym_4786 (c₂ + 4)]
      have aux_sym_10106 : 2000 * (N : ℝ) * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤
          2000 * N * (8 * T ^ (c₂ + 4)) := mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity)
      linarith
    have h_step_45916 : 0 ≤ β := le_trans (by positivity) hβ
    have e1 : N * (β * S ^ c₂) ≤ N * β * S ^ (c₂ + 1) := by
      have : S ^ c₂ ≤ S ^ (c₂ + 1) := pow_le_pow_right₀ hS1 (by omega)
      have := mul_le_mul_of_nonneg_left this (mul_nonneg aux_sym_6804.le h_step_45916)
      nlinarith
    have e2 : N * 2000 * (N * (S ^ c₂ + 2)) * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤
        N * β * S ^ (c₂ + 1) := by
      have h7 : N * 2000 * (N * (S ^ c₂ + 2)) * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) =
          (N * (S ^ c₂ + 2)) * (2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4))) := by ring
      rw [h7]
      have h_step_21241 : (N : ℝ) * (S ^ c₂ + 2) ≤ N * S ^ (c₂ + 1) := mul_le_mul_of_nonneg_left h_step_35369 aux_sym_6804.le
      calc (N * (S ^ c₂ + 2)) * (2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)))
          ≤ (N * S ^ (c₂ + 1)) * β := by
            rcases le_or_gt 0 (2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4))) with h | h
            · exact mul_le_mul h_step_21241 h_step_2030 h (by positivity)
            · nlinarith [mul_pos aux_sym_6804 (by positivity : (0:ℝ) < S ^ c₂ + 2)]
        _ = N * β * S ^ (c₂ + 1) := by ring
    linarith

theorem zmod_log_le_lem_2 (hH : expNnrealDef_4) : ∀ c₁ : ℕ, ∃ c₂ c : ℕ, ∀ (w : AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503) (S z : ℝ),
    aux_sym_7899 c sc g S z → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ S →
    ∀ (a : σ → ℕ → ℝ → ℝ≥0), (∀ α, g.AuxNs4445 (a α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) →
    ∀ (J : ∀ α, w.AuxNs3805 sc (q α) (a α)) (N : ℕ), 1 ≤ N → (N : ℝ) ≤ sc.T →
    ∀ X : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1), AuxNs2909 (fun ω k => X k ω) →
      w.aux_sym_49 (w.zmodNnrealDef_11 N J X) (2 * N * S ^ c₂) (2 * N * g.β * S ^ c₂) (2 * Real.sqrt N * (S ^ c₁)⁻¹) := by
  intro c₁
  obtain ⟨c₂, c₀, hC⟩ := aux_sym_10207.zmod_log_le_lem hH c₁
  refine ⟨c₂ + 1, max c₀ (c₁ + c₂ + 8), ?_⟩
  intro w sc g S z hM σ _ _ hσ a ha q _ hq hqz J N hN1 h_step_38920 X hX
  have hc0 : c₀ ≤ max c₀ (c₁ + c₂ + 8) := le_max_left _ _
  have hcc : c₁ + c₂ + 8 ≤ max c₀ (c₁ + c₂ + 8) := le_max_right _ _
  have aux_sym_7333 : aux_sym_7899 c₀ sc g S z := aux_lem_21887 hc0 hM
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_4953 : (100 : ℝ) ≤ S := hM.fld_935.trans hM.aux_sym_7790
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_step_54648 : sc.T ^ max c₀ (c₁ + c₂ + 8) ≤ g.β := hM.aux_sym_7415.2.2.2.1
  have h_step_10953 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_54648
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have aux_sym_2439 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := by
    intro α
    have aux_sym_5406 : (g.β * sc.T) ^ c₀ ≤ (g.β * sc.T) ^ max c₀ (c₁ + c₂ + 8) := pow_le_pow_right₀ h_step_17974 hc0
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left aux_sym_5406 hY) (hq α)
    · have h0 : sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hY.le (by positivity)
      exact le_trans h0 (Nat.cast_nonneg _)
  let aux_sym_7616 : (aux_sym_1797 → ∀ α : σ, ZMod (q α)) → w.A.M.F := fun E => w.nnrealFinsetDef J fun α ω => E ω α
  have h_step_51467 : Eqv aux_sym_7616 := by
    intro g' E hE
    show g' • aux_sym_4518 Finset.univ _ = aux_sym_4518 Finset.univ _
    rw [eq_of_finset_lem_52]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) (of_zmod_lem_169 (X := fun α ω => E ω α) hE α)]
    rfl
  have h_step_34274 : ∀ E, AuxNs2909 E → (aux_sym_7616 E).aux_sym_181 = 0 := fun E hE =>
    (aux_eq_zero_lem_2168 w.A).aux_sym_4518 fun α _ => (J α).mean _ (of_zmod_lem_169 (X := fun α ω => E ω α) hE α)
  have hy₀ : ∀ E, AuxNs2909 E → ∃ y₀, IsRat w.d y₀ (S ^ c₂) (g.β * S ^ c₂) ∧ dist y₀ (aux_sym_7616 E) ≤ (S ^ c₁)⁻¹ :=
    fun E hE => hC w sc g S z aux_sym_7333 σ hσ a ha q aux_sym_2439 hqz J (fun α ω => E ω α) hE
  have h_step_45997 : ∀ k, AuxNs2909 (X k) := (aux_iff_lem_1763.mp hX).1
  have hXI : AuxNs2970 X := (aux_iff_lem_1763.mp hX).2
  let aux_sym_1001 : (∀ k : σ × Fin N, ZMod (q k.1)) ≃ (Fin N → ∀ α : σ, ZMod (q α)) :=
    { toFun := fun F i α => F (α, i), invFun := fun G k => G k.2 k.1,
      left_inv := fun F => rfl, right_inv := fun G => rfl }
  let aux_sym_2741 : Fin N → aux_sym_1797 → ∀ α : σ, ZMod (q α) := fun i ω α => X (α, i) ω
  have hXs : AuxNs2909 fun ω i => aux_sym_2741 i ω := hX.comp (aux_lem_18682 aux_sym_1001)
  have h_step_9699 : ∀ i, AuxNs2909 (aux_sym_2741 i) := (aux_iff_lem_1763.mp hXs).1
  obtain ⟨aux_sym_8744, I, hId, h_step_32633⟩ := AuxNs2970.aux_lem_24768 (aux_iff_lem_1763.mp hXs).2
  let h_step_26552 : Fin N → aux_sym_1797 → ∀ α : σ, ZMod (q α) := fun i => aux_decl_574 aux_sym_8744 (aux_sym_2741 i)
  let h_step_16142 : Fin N → aux_sym_1797 → Unit := fun _ _ => ()
  let aux_sym_8635 : (Fin N → ∀ α : σ, ZMod (q α)) ≃ (Fin N → (∀ α : σ, ZMod (q α)) × Unit) :=
    { toFun := fun G i => (G i, ()), invFun := fun G i => (G i).1,
      left_inv := fun G => rfl, right_inv := fun G => rfl }
  have h_step_14359 : AuxNs2909 fun ω i => h_step_26552 i ω := hXs.aux_decl_574 aux_sym_8744
  have hU : AuxNs2909 fun ω i => (h_step_26552 i ω, h_step_16142 i ω) := h_step_14359.comp (aux_lem_18682 aux_sym_8635)
  have hIn : ∀ i, DependsOn (aux_sym_352 (h_step_26552 i) (h_step_16142 i)) (I i : Set aux_sym_247) := fun i ω ω' h =>
    Prod.ext (h_step_32633 i h) rfl
  obtain ⟨y, hyR, -, h_step_33282, -⟩ := dist_finset_eq_zero_lem w aux_sym_7616 h_step_51467 h_step_34274 hy₀ hN1 h_step_26552 h_step_16142 hU I hIn hId
  have h_step_20499 : w.zmodNnrealDef_11 N J X = aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i) :=
    finset_eq_lem_41 w hXI (fun k => (J k.1).Y (X k))
      (fun k => ⟨(J k.1).mean _ (h_step_45997 k), (J k.1).fix _ (h_step_45997 k)⟩)
  have hg : (aux_sym_4518 Finset.univ fun i => aux_sym_7616 (h_step_26552 i)) = aux_sym_8744 • aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i) := by
    rw [eq_of_finset_lem_52]
    congr 1
    funext i
    exact (h_step_51467 aux_sym_8744 (aux_sym_2741 i) (h_step_9699 i)).symm
  have hST : S ^ max c₀ (c₁ + c₂ + 8) ≤ sc.T := hM.fld_767
  obtain ⟨aux_sym_6035, hδ1, hdist, hrange, h_step_13691⟩ :=
    log_le_lem_691 (N := N) (c₁ := c₁) (c₂ := c₂) h_step_49552 h_step_4953 hST h_step_54648 hcc hN1 h_step_38920
  have hR1 : (1 : ℝ) ≤ S ^ c₂ := one_le_pow₀ hS1
  obtain ⟨v, aux_sym_6589, h_step_35170, -⟩ := dist_log_le_of_finset_lem_2 w (Finset.univ : Finset (Fin N)) (N := N) (by simp) y
    (fun i _ => (hyR i).mean) (fun _ => g.β * S ^ c₂) (fun _ => 0)
    (fun i _ => ⟨y i, hyR i, by simp⟩) aux_sym_6035 hδ1 hR1 rfl rfl
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero, zero_add] at aux_sym_6589 h_step_35170
  refine ⟨aux_sym_8744⁻¹ • v, (IsRat.g w.aux_sym_8186 aux_sym_6589 aux_sym_8744⁻¹).mono hrange h_step_13691, ?_⟩
  rw [h_step_20499]
  calc dist (aux_sym_8744⁻¹ • v) (aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i))
      = dist v (aux_sym_8744 • aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i)) := by
        rw [← dist_smul aux_sym_8744, smul_inv_smul]
    _ = dist v (aux_sym_4518 Finset.univ fun i => aux_sym_7616 (h_step_26552 i)) := by rw [hg]
    _ ≤ dist v (aux_sym_4518 Finset.univ y) + dist (aux_sym_4518 Finset.univ y) (aux_sym_4518 Finset.univ fun i => aux_sym_7616 (h_step_26552 i)) :=
        dist_triangle _ _ _
    _ ≤ √N * (S ^ c₁)⁻¹ + √N * (S ^ c₁)⁻¹ := add_le_add (h_step_35170.trans hdist) h_step_33282
    _ = 2 * √N * (S ^ c₁)⁻¹ := by ring

end aux_sym_10207.AuxNs3800

end
