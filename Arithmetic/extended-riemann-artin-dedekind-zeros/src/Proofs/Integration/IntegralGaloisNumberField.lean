module

public import Proofs.Galois.GaloisNumberFieldAlgHomDefs
public import Proofs.Galois.GaloisNumberFieldAlgHom21
public import Proofs.Measure.MeasurableIntegralGalois

@[expose] public section

namespace aux_sym_10207.AuxNs404

open aux_sym_9833 aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs404.MeasurableIntegralNs

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def algHomDef_151 (D : AuxNs6532 F) (h_step_9047 : ℕ) (η : ℝ) (aux_sym_5829 : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) : (L ≃ₐ[ℚ] L) → ℝ → ℝ :=
  aux_decl_779 η (cardOptionSumDef_2 (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D h_step_9047) D.ρ) aux_sym_5829 num start

structure LogStruct10 (D : AuxNs6532 F) (h_step_9047 K0 : ℕ) (η β₀ : ℝ) : Prop where
  fld_2681 : 0 < η
  aux_sym_1786 : ∀ n t k, D.g n t k ≤ n
  fld_324 : ∀ n t b k, D.g' n t b k ≤ n
  g_supp : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < h_step_9047
  fld_141 : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < h_step_9047
  aux_sym_6851 : (h_step_9047 : ℝ) * η ≤ β₀
  fld_10 : β₀ ≤ Real.log 2
  fld_786 : β₀ ≤ 1

theorem card_sum_of_alg_hom_lem (D : AuxNs6532 F) (e : ι → F) (he : Function.Injective e)
    (aux_sym_5829 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {h_step_9047 K0 : ℕ} {η β₀ T : ℝ}
    (h_step_6258 : LogStruct10 D h_step_9047 K0 η β₀) (sh : (L ≃ₐ[ℚ] L) → ℕ → ℝ) :
    ∑ b, integralPrimeLogDef_2 sh K0 T (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) b) =
      (Fintype.card F : ℝ) ^ 2 * integralPrimeLogDef_2 sh K0 T (algHomDef_151 L D h_step_9047 η aux_sym_5829 num start) := by
  classical
  rw [Fintype.sum_sum_type]
  have hball : ∀ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.aux_sym_7990 (num k))),
      integralPrimeLogDef_2 sh K0 T (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047)
        (.inr x)) = 0 := by
    rintro ⟨k, a, r, t⟩
    rw [eq_of_alg_hom_lem_70, aux_eq_lem_12458]
    have hz := fun τ : L ≃ₐ[ℚ] L => measurable_ne_zero_lem h_step_6258.fld_2681 h_step_6258.aux_sym_6851
      (h_step_6258.fld_141 (num k) t (decide (τ = aux_sym_5829 k))) (h_step_6258.fld_324 (num k) t (decide (τ = aux_sym_5829 k)))
      (start k)
    exact eq_zero_of_log_lem sh T h_step_6258.fld_10 (fun τ u hu => (hz τ).2.2.2 u hu)
      (fun τ u hu => (hz τ).2.2.2 u hu)
  rw [Finset.sum_eq_zero (fun x _ => hball x), add_zero]
  have key := of_log_option_lem sh K0 T h_step_6258.fld_2681 h_step_6258.fld_10 (fun n => Fin (D.aux_sym_2312 n))
    (auxDef_1281 D h_step_9047) D.ρ (fun n t j hj => aux_eq_zero_lem_2062 h_step_6258.fld_2681 h_step_6258.aux_sym_6851 (h_step_6258.g_supp n t) j hj)
    (fun n t j => by
      show |(aux_decl_442 h_step_9047 (D.g n t) j : ℝ)| ≤ n
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast h_step_6258.aux_sym_1786 n t ((h_step_9047 : ℤ) - 1 - j)) aux_sym_5829 num start e he
  calc ∑ aux_sym_1303 : F × F, integralPrimeLogDef_2 sh K0 T
        (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) (.inl aux_sym_1303))
      = ∑ aux_sym_1303 : F × F, integralPrimeLogDef_2 sh K0 T (sumDef_107 e
          (auxDef_5417 η (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D h_step_9047) D.ρ aux_sym_5829 num start) aux_sym_1303) := by
        refine Finset.sum_congr rfl fun aux_sym_1303 _ => ?_
        obtain ⟨a, b⟩ := aux_sym_1303
        rw [of_alg_hom_lem_183 L D e he aux_sym_5829 num start h_step_9047 η a b]
    _ = _ := by rw [card_sum_eq_lem_6, key]; rfl

theorem alg_hom_exp_le_lem_3 (D : AuxNs6532 F) (e : ι → F) (he : Function.Injective e)
    (aux_sym_5829 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {h_step_9047 K0 : ℕ} {η β₀ T : ℝ}
    (h_step_6258 : LogStruct10 D h_step_9047 K0 η β₀) (hT : 0 ≤ T) :
    ∃ E : ℝ, 0 ≤ E ∧
      E ≤ ∑ k, (Fintype.card F * D.Q (num k) * D.aux_sym_7990 (num k) : ℕ) * (num k : ℝ) * β₀ *
        Real.exp (-((start k : ℝ) * η)) * Fintype.card (L ≃ₐ[ℚ] L) ∧
      ∑ b, integralSumDef_3 T (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) b) =
        (Fintype.card F : ℝ) ^ 2 * integralSumDef_3 T (algHomDef_151 L D h_step_9047 η aux_sym_5829 num start) + E := by
  classical
  have hL := fun i => sum_le_of_alg_hom_lem L D h_step_6258.fld_2681 h_step_6258.aux_sym_6851 h_step_6258.aux_sym_1786 h_step_6258.g_supp aux_sym_5829 num start T i
  have hB := alg_hom_card_le_lem L D e aux_sym_5829 num start h_step_6258.fld_2681 h_step_6258.aux_sym_6851 h_step_6258.fld_324 h_step_6258.fld_141 T
  refine ⟨∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.aux_sym_7990 (num k))),
      integralSumDef_3 T (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) (.inr x)),
    Finset.sum_nonneg fun x _ => (hB x).1 hT, ?_, ?_⟩
  · calc _ ≤ ∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.aux_sym_7990 (num k))),
          (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (num x.1 * β₀ * Real.exp (-((start x.1 : ℝ) * η))) :=
          Finset.sum_le_sum fun x _ => (le_abs_self _).trans (hB x).2.1
      _ = _ := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  · rw [Fintype.sum_sum_type]
    congr 1
    calc ∑ aux_sym_1303 : F × F, integralSumDef_3 T
          (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) (.inl aux_sym_1303))
        = ∑ aux_sym_1303 : F × F, integralSumDef_3 T (sumDef_107 e
            (auxDef_5417 η (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D h_step_9047) D.ρ aux_sym_5829 num start) aux_sym_1303) := by
          refine Finset.sum_congr rfl fun aux_sym_1303 _ => ?_
          obtain ⟨a, b⟩ := aux_sym_1303
          rw [of_alg_hom_lem_183 L D e he aux_sym_5829 num start h_step_9047 η a b]
      _ = _ := by
          rw [card_sum_lem_9 T e _ fun i u => (hL i).1 u, sum_of_option_lem_3]
          rfl

theorem alg_hom_exp_le_lem_7 (D : AuxNs6532 F) (e : ι → F) (he : Function.Injective e)
    (aux_sym_5829 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {h_step_9047 K0 : ℕ} {η β₀ T : ℝ}
    (h_step_6258 : LogStruct10 D h_step_9047 K0 η β₀) (hT : 0 ≤ T) :
    ∑ b, integralSumDef_3 T (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) b) *
        aux_sym_127 T (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) b) ≤
      (Fintype.card F : ℝ) ^ 2 * (integralSumDef_3 T (algHomDef_151 L D h_step_9047 η aux_sym_5829 num start) *
          aux_sym_127 T (algHomDef_151 L D h_step_9047 η aux_sym_5829 num start)) +
        ∑ k, (Fintype.card F * D.Q (num k) *
            (D.aux_sym_2312 (num k) + Fintype.card (L ≃ₐ[ℚ] L) ^ 2 * D.aux_sym_7990 (num k)) : ℕ) *
          (num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)) := by
  classical
  have hL := fun i => sum_le_of_alg_hom_lem L D h_step_6258.fld_2681 h_step_6258.aux_sym_6851 h_step_6258.aux_sym_1786 h_step_6258.g_supp aux_sym_5829 num start T i
  have hB := alg_hom_card_le_lem L D e aux_sym_5829 num start h_step_6258.fld_2681 h_step_6258.aux_sym_6851 h_step_6258.fld_324 h_step_6258.fld_141 T
  set cG := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with aux_sym_4071
  set cF := (Fintype.card F : ℝ) with hcF
  have hc : cF ≠ 0 := by rw [hcF]; exact_mod_cast Fintype.card_ne_zero
  have hw : 0 ≤ β₀ := le_trans (mul_nonneg (Nat.cast_nonneg _) h_step_6258.fld_2681.le) h_step_6258.aux_sym_6851
  rw [Fintype.sum_sum_type]
  have h_step_39849 : ∑ aux_sym_1303 : F × F, integralSumDef_3 T
        (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) (.inl aux_sym_1303)) *
        aux_sym_127 T (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) (.inl aux_sym_1303)) ≤
      cF ^ 2 * (integralSumDef_3 T (algHomDef_151 L D h_step_9047 η aux_sym_5829 num start) * aux_sym_127 T (algHomDef_151 L D h_step_9047 η aux_sym_5829 num start)) +
        ∑ k, cF * ((D.aux_sym_2312 (num k) * D.Q (num k) : ℕ) *
          ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) := by
    have hm := card_sum_le_lem_65 T hT e he
      (auxDef_5417 η (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D h_step_9047) D.ρ aux_sym_5829 num start)
      (fun i u => (hL i).1 u) (fun i u => (hL i).2.1 u)
    rw [sum_of_option_lem_3] at hm
    calc _ = ∑ aux_sym_1303 : F × F, integralSumDef_3 T (sumDef_107 e
            (auxDef_5417 η (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D h_step_9047) D.ρ aux_sym_5829 num start) aux_sym_1303) *
          aux_sym_127 T (sumDef_107 e
            (auxDef_5417 η (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D h_step_9047) D.ρ aux_sym_5829 num start) aux_sym_1303) := by
          refine Finset.sum_congr rfl fun aux_sym_1303 _ => ?_
          obtain ⟨a, b⟩ := aux_sym_1303
          rw [of_alg_hom_lem_183 L D e he aux_sym_5829 num start h_step_9047 η a b]
      _ = cF ^ 2 * cardSumDef_10 (fun aux_sym_1303 => integralSumDef_3 T (sumDef_107 e
            (auxDef_5417 η (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D h_step_9047) D.ρ aux_sym_5829 num start) aux_sym_1303) *
          aux_sym_127 T (sumDef_107 e
            (auxDef_5417 η (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D h_step_9047) D.ρ aux_sym_5829 num start) aux_sym_1303)) :=
          card_sum_eq_lem_6 _
      _ ≤ cF ^ 2 * (integralSumDef_3 T (algHomDef_151 L D h_step_9047 η aux_sym_5829 num start) *
            aux_sym_127 T (algHomDef_151 L D h_step_9047 η aux_sym_5829 num start) +
          ∑ i, cF⁻¹ * ∑ u, integralSumDef_3 T (auxDef_5417 η (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D h_step_9047) D.ρ
              aux_sym_5829 num start i u) * aux_sym_127 T (auxDef_5417 η (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D h_step_9047)
              D.ρ aux_sym_5829 num start i u)) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ _ := by
          rw [mul_add, Finset.mul_sum]
          refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
          rw [sq, mul_assoc, mul_inv_cancel_left₀ hc]
          exact mul_le_mul_of_nonneg_left (hL i).2.2 (by positivity)
  have hball : ∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.aux_sym_7990 (num k))),
        integralSumDef_3 T (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) (.inr x)) *
        aux_sym_127 T (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) (.inr x)) ≤
      ∑ k, ((Fintype.card F * D.Q (num k) * D.aux_sym_7990 (num k) : ℕ) : ℝ) *
        (cG ^ 2 * ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) := by
    calc _ ≤ ∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.aux_sym_7990 (num k))),
          cG ^ 2 * ((num x.1 : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start x.1 : ℝ) * η))) := by
          refine Finset.sum_le_sum fun x _ => ?_
          obtain ⟨-, h1, h2⟩ := hB x
          calc _ ≤ |integralSumDef_3 T (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1)
                  (algHomDef_137 L D num aux_sym_5829 h_step_9047) (.inr x)) * aux_sym_127 T (algHomFinsetSumDef_9 L η (auxDef_4218 D e num)
                  (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) (.inr x))| := le_abs_self _
            _ = _ := abs_mul _ _
            _ ≤ (cG * (num x.1 * β₀ * Real.exp (-((start x.1 : ℝ) * η)))) * (cG * (num x.1 * β₀)) :=
                mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
                  (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hw) (Real.exp_pos _).le))
            _ = _ := by ring
      _ = _ := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  have heq : ∑ k, ((Fintype.card F * D.Q (num k) *
        (D.aux_sym_2312 (num k) + Fintype.card (L ≃ₐ[ℚ] L) ^ 2 * D.aux_sym_7990 (num k)) : ℕ) : ℝ) *
        (num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)) =
      ∑ k, cF * ((D.aux_sym_2312 (num k) * D.Q (num k) : ℕ) *
          ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) +
        ∑ k, ((Fintype.card F * D.Q (num k) * D.aux_sym_7990 (num k) : ℕ) : ℝ) *
          (cG ^ 2 * ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcF, aux_sym_4071]
    push_cast
    ring
  rw [heq]
  linarith

theorem integral_alg_hom_lem_2 (D : AuxNs6532 F) (e : ι → F) (aux_sym_5829 : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) {h_step_9047 K0 : ℕ} {η β₀ T : ℝ} (h_step_6258 : LogStruct10 D h_step_9047 K0 η β₀) :
    ∑ b, integralSumDef_3 T (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) b) =
      ∑ k, ∑ a : F, ∑ r : Fin (D.Q (num k)), ∑ ν : Fin (D.aux_sym_2312 (num k)) ⊕ Fin (D.aux_sym_7990 (num k)),
        ∑ τ' : L ≃ₐ[ℚ] L, ∫ u in (0 : ℝ)..T,
          aux_sym_7892 η (fun j => (algHomDef_137 L D num aux_sym_5829 h_step_9047 ⟨k, a, r, ν⟩ τ' j : ℝ)) (start k) u *
            Real.exp (-u) := by
  classical
  rw [sum_of_alg_hom_lem L T η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047)
    (of_alg_hom_lem_98 L D num aux_sym_5829 start h_step_6258.fld_2681 h_step_6258.aux_sym_6851 h_step_6258.aux_sym_1786 h_step_6258.fld_324 h_step_6258.g_supp h_step_6258.fld_141)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

theorem exp_card_lem (D : AuxNs6532 F) (num start : ι → ℕ) (η : ℝ) :
    ∑ n : auxDef_5289 D num, (num n.1 : ℝ) ^ 2 * Real.exp (-((start n.1 : ℝ) * η)) =
      ∑ k, (Fintype.card F * D.Q (num k) * (D.aux_sym_2312 (num k) + D.aux_sym_7990 (num k)) : ℕ) *
        ((num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η))) := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  push_cast
  ring

open Classical in
theorem integral_alg_hom_lem (D : AuxNs6532 F) (aux_sym_5829 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {h_step_9047 K0 K : ℕ}
    {η β₀ h x : ℝ} (h_step_6258 : LogStruct10 D h_step_9047 K0 η β₀) (hx : 0 < x) (hK : (K : ℝ) * η = Real.log x)
    (hs : ∀ k, start k + h_step_9047 ≤ K) (k : ι) (a : F) (r : Fin (D.Q (num k))) :
    expDef_44 h η K (start k) h_step_9047 * ∑ ν : Fin (D.aux_sym_2312 (num k)) ⊕ Fin (D.aux_sym_7990 (num k)),
        ∑ τ' : L ≃ₐ[ℚ] L, aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (algHomDef_45 L (D.g (num k)) (D.g' (num k)) (aux_sym_5829 k) ν τ'))
          η (num k) 0 h_step_9047 =
      h * x * ∑ ν : Fin (D.aux_sym_2312 (num k)) ⊕ Fin (D.aux_sym_7990 (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
        ∫ u in (0 : ℝ)..Real.log x,
          aux_sym_7892 η (fun j => (algHomDef_137 L D num aux_sym_5829 h_step_9047 ⟨k, a, r, ν⟩ τ' j : ℝ)) (start k) u *
            Real.exp (-u) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  obtain ⟨hle, hsupp⟩ := ne_zero_of_alg_hom_lem L D h_step_6258.aux_sym_1786 h_step_6258.fld_324 h_step_6258.g_supp h_step_6258.fld_141 (num k)
    (aux_sym_5829 k) ν τ'
  rw [of_alg_hom_lem_37, expDef_44, mul_assoc, integral_exp_lem hx h_step_6258.fld_2681 hK (hs k) _ hsupp hle, mul_assoc]

end aux_sym_10207.AuxNs404

