module

public import Proofs.Measure.MeasureGaloisNumberField154
public import Proofs.Measure.MeasurableMeasureGalois2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : AuxNs3964 L)

namespace MeasureGaloisNs33

open Classical

theorem le_of_alg_hom_lem_68 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.auxDef_252) : V.2 < E.aux_sym_7328 ∧ E.aux_sym_7328 ≤ V.2 + E.m₁ := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hV
  have hx2 : x.2 < E.aux_sym_7328 := Finset.mem_range.mp (Finset.mem_product.mp hx).2
  have hm := E.fld_423
  have h1 := Nat.div_add_mod' (E.aux_sym_7328 - 1 - x.2) E.m₁
  have h2 := Nat.mod_lt (E.aux_sym_7328 - 1 - x.2) (show E.m₁ > 0 by omega)
  simp only [auxDef_12773]
  omega

theorem le_of_alg_hom_lem_61 {V : (L ≃ₐ[ℚ] L) × ℕ} {k : ℕ} (hk : k < E.aux_sym_1039 V) : k * E.m₁ ≤ V.2 := by
  have h : k ≤ V.2 / E.m₁ := by unfold aux_sym_1039 at hk; omega
  exact (Nat.mul_le_mul h le_rfl).trans (Nat.div_mul_le_self _ _)

theorem eq_of_alg_hom_lem_107 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.auxDef_252) {k : ℕ} (hk : k < E.aux_sym_1039 V) :
    (E.aux_sym_7328 - 1 - (V.2 - k * E.m₁)) / E.m₁ = k := by
  obtain ⟨h1, h2⟩ := le_of_alg_hom_lem_68 E hV
  have h3 := le_of_alg_hom_lem_61 E hk
  have hm := E.fld_423
  have e : E.aux_sym_7328 - 1 - (V.2 - k * E.m₁) = (E.aux_sym_7328 - 1 - V.2) + k * E.m₁ := by omega
  rw [e, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

theorem eq_of_alg_hom_lem_258 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.auxDef_252) {k : ℕ} (hk : k < E.aux_sym_1039 V) :
    E.auxDef_12773 (E.auxDef_11666 V k) = V := by
  have h3 := le_of_alg_hom_lem_61 E hk
  have hq := eq_of_alg_hom_lem_107 E hV hk
  show (E.aux_sym_2504⁻¹ ^ ((E.aux_sym_7328 - 1 - (V.2 - k * E.m₁)) / E.m₁) * (E.aux_sym_2504 ^ k * V.1),
      V.2 - k * E.m₁ + (E.aux_sym_7328 - 1 - (V.2 - k * E.m₁)) / E.m₁ * E.m₁) = V
  rw [hq]
  refine Prod.ext ?_ ?_
  · simp only [inv_pow, inv_mul_cancel_left]
  · exact Nat.sub_add_cancel h3

theorem le_of_alg_hom_lem_25 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.auxDef_252) (f : AuxNs2220 L) :
    aux_sym_141.aux_sym_239.aux_sym_7782 (E.aux_sym_6684 f V) (E.aux_sym_1039 V) ≤ E.algHomFinsetSumDef_4 f V := by
  have hm := E.fld_423
  have hT := le_of_alg_hom_lem_68 E hV
  have e1 : aux_sym_141.aux_sym_239.aux_sym_7782 (E.aux_sym_6684 f V) (E.aux_sym_1039 V) =
      ∑ k ∈ Finset.range (E.aux_sym_1039 V), f (E.auxDef_11666 V k).1 (E.auxDef_11666 V k).2 := by
    unfold aux_sym_141.aux_sym_239.aux_sym_7782
    refine Finset.sum_congr rfl fun k hk => ?_
    unfold aux_sym_6684
    exact if_pos (Finset.mem_range.mp hk)
  have hinj : ∀ a ∈ Finset.range (E.aux_sym_1039 V), ∀ b ∈ Finset.range (E.aux_sym_1039 V),
      E.auxDef_11666 V a = E.auxDef_11666 V b → a = b := by
    intro a ha b hb hab
    have ha' := le_of_alg_hom_lem_61 E (Finset.mem_range.mp ha)
    have hb' := le_of_alg_hom_lem_61 E (Finset.mem_range.mp hb)
    have h2 : V.2 - a * E.m₁ = V.2 - b * E.m₁ := congrArg Prod.snd hab
    have h4 : a * E.m₁ = b * E.m₁ := by omega
    exact Nat.eq_of_mul_eq_mul_right (show 0 < E.m₁ by omega) h4
  rw [e1]
  calc ∑ k ∈ Finset.range (E.aux_sym_1039 V), f (E.auxDef_11666 V k).1 (E.auxDef_11666 V k).2
      = ∑ x ∈ (Finset.range (E.aux_sym_1039 V)).image (E.auxDef_11666 V), f x.1 x.2 := (Finset.sum_image (f := fun x => f x.1 x.2) hinj).symm
    _ ≤ E.algHomFinsetSumDef_4 f V := by
      unfold algHomFinsetSumDef_4
      apply Finset.sum_le_sum_of_subset
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hk' := Finset.mem_range.mp hk
      have h1 := le_of_alg_hom_lem_61 E hk'
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩,
        eq_of_alg_hom_lem_258 E hV hk'⟩
      show V.2 - k * E.m₁ < E.aux_sym_7328
      omega

def algHomFinsetDef_8 : Finset ((L ≃ₐ[ℚ] L) × ℕ × ℕ) :=
  (Finset.univ ×ˢ (Finset.range E.aux_sym_7328 ×ˢ Finset.Icc 1 E.aux_sym_7328)).filter (fun x => x.2.1 + x.2.2 * E.m₁ < E.aux_sym_7328)

def algHomDef_202 (f : AuxNs2220 L) (x : (L ≃ₐ[ℚ] L) × ℕ × ℕ) : ℝ :=
  E.expDef_32 x.2.1 * (f (E.aux_sym_2504 ^ x.2.2 * x.1) x.2.1 : ℝ) * f x.1 (x.2.1 + x.2.2 * E.m₁)

theorem sum_eq_lem_573 (f : AuxNs2220 L) : E.AuxStruct7 f = E.auxDef_5233 * ∑ x ∈ algHomFinsetDef_8 E, algHomDef_202 E f x := by
  unfold AuxStruct7 algHomFinsetDef_8 algHomDef_202
  simp only [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> ring

theorem aux_mem_lem_1287 : ∀ x ∈ algHomFinsetDef_8 E, E.auxDef_12773 (x.1, x.2.1 + x.2.2 * E.m₁) ∈ E.auxDef_252 := by
  intro x hx
  simp only [algHomFinsetDef_8, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
    Finset.mem_Icc, true_and] at hx
  exact Finset.mem_image.mpr ⟨(x.1, x.2.1 + x.2.2 * E.m₁),
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hx.2⟩, rfl⟩

theorem finset_sum_eq_of_alg_hom_lem_4 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.auxDef_252) (f : AuxNs2220 L) :
    ∑ k ∈ Finset.range (E.aux_sym_1039 V),
        (E.aux_sym_6684 f V k : ℝ) * E.algHomDef_72 f V k * (aux_sym_141.aux_sym_239.aux_sym_7782 (E.aux_sym_6684 f V) k : ℝ) =
      ∑ x ∈ (algHomFinsetDef_8 E).filter (fun x => E.auxDef_12773 (x.1, x.2.1 + x.2.2 * E.m₁) = V), algHomDef_202 E f x := by
  have hm := E.fld_423
  have hT := le_of_alg_hom_lem_68 E hV
  have step : ∀ k ∈ Finset.range (E.aux_sym_1039 V),
      (E.aux_sym_6684 f V k : ℝ) * E.algHomDef_72 f V k * (aux_sym_141.aux_sym_239.aux_sym_7782 (E.aux_sym_6684 f V) k : ℝ) =
        ∑ k' ∈ Finset.range k, (E.aux_sym_6684 f V k : ℝ) * E.expDef_32 (V.2 - k * E.m₁) * E.aux_sym_6684 f V k' := by
    intro k _
    simp only [aux_sym_141.aux_sym_239.aux_sym_7782, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' hk' => ?_
    by_cases hz : E.aux_sym_6684 f V k' = 0
    · simp [hz]
    · have aux_sym_8119 : E.algHomDef_72 f V k = E.expDef_32 (V.2 - k * E.m₁) := by
        unfold algHomDef_72
        exact if_neg fun h => hz (h k' (Finset.mem_range.mp hk'))
      rw [aux_sym_8119]
  rw [Finset.sum_congr rfl step, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p : (_ : ℕ) × ℕ => (E.aux_sym_2504 ^ p.2 * V.1, V.2 - p.1 * E.m₁, p.1 - p.2))
    (fun x : (L ≃ₐ[ℚ] L) × ℕ × ℕ => (⟨(E.aux_sym_7328 - 1 - (x.2.1 + x.2.2 * E.m₁)) / E.m₁ + x.2.2,
      (E.aux_sym_7328 - 1 - (x.2.1 + x.2.2 * E.m₁)) / E.m₁⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, k'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨hk, hk'⟩ := hp
    have h1 := le_of_alg_hom_lem_61 E hk
    have h2 : k' * E.m₁ ≤ k * E.m₁ := Nat.mul_le_mul hk'.le le_rfl
    have h3 : k * 1 ≤ k * E.m₁ := Nat.mul_le_mul le_rfl hm
    have hs : V.2 - k * E.m₁ + (k - k') * E.m₁ = V.2 - k' * E.m₁ := by rw [Nat.sub_mul]; omega
    have ht := eq_of_alg_hom_lem_258 E hV (show k' < E.aux_sym_1039 V by omega)
    unfold auxDef_11666 at ht
    rw [← hs] at ht
    simp only [algHomFinsetDef_8, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
      Finset.mem_Icc, true_and]
    exact ⟨⟨⟨by omega, by omega, by omega⟩, by omega⟩, ht⟩
  · rintro ⟨τ, j, d⟩ hx
    simp only [algHomFinsetDef_8, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
      Finset.mem_Icc, true_and] at hx
    obtain ⟨⟨⟨hj, aux_sym_1538, aux_sym_5488⟩, hc⟩, rfl⟩ := hx
    simp only [Finset.mem_sigma, Finset.mem_range, aux_sym_1039, auxDef_12773]
    generalize (E.aux_sym_7328 - 1 - (j + d * E.m₁)) / E.m₁ = q
    have e : j + d * E.m₁ + q * E.m₁ = j + (d + q) * E.m₁ := by ring
    rw [e, Nat.add_mul_div_right _ _ (by omega)]
    generalize j / E.m₁ = r
    omega
  · rintro ⟨k, k'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨hk, hk'⟩ := hp
    have h1 := le_of_alg_hom_lem_61 E hk
    have h2 : k' * E.m₁ ≤ k * E.m₁ := Nat.mul_le_mul hk'.le le_rfl
    have hs : V.2 - k * E.m₁ + (k - k') * E.m₁ = V.2 - k' * E.m₁ := by rw [Nat.sub_mul]; omega
    have hn := eq_of_alg_hom_lem_107 E hV (show k' < E.aux_sym_1039 V by omega)
    have e : k' + (k - k') = k := by omega
    dsimp only
    rw [hs, hn, e]
  · rintro ⟨τ, j, d⟩ hx
    simp only [algHomFinsetDef_8, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
      Finset.mem_Icc, true_and] at hx
    obtain ⟨⟨⟨hj, aux_sym_1538, aux_sym_5488⟩, hc⟩, rfl⟩ := hx
    simp only [auxDef_12773]
    generalize (E.aux_sym_7328 - 1 - (j + d * E.m₁)) / E.m₁ = q
    have e : (q + d) * E.m₁ = q * E.m₁ + d * E.m₁ := add_mul _ _ _
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [inv_pow, mul_inv_cancel_left]
    · dsimp only
      rw [e]
      omega
    · dsimp only
      omega
  · rintro ⟨k, k'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨hk, hk'⟩ := hp
    have h1 := le_of_alg_hom_lem_61 E hk
    have h2 : k' * E.m₁ ≤ k * E.m₁ := Nat.mul_le_mul hk'.le le_rfl
    have hs : V.2 - k * E.m₁ + (k - k') * E.m₁ = V.2 - k' * E.m₁ := by rw [Nat.sub_mul]; omega
    have hF : E.aux_sym_2504 ^ (k - k') * (E.aux_sym_2504 ^ k' * V.1) = E.aux_sym_2504 ^ k * V.1 := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk'.le]
    have aux_sym_6987 : E.aux_sym_6684 f V k = f (E.aux_sym_2504 ^ k * V.1) (V.2 - k * E.m₁) := by
      unfold aux_sym_6684
      exact if_pos hk
    have h_step_16833 : E.aux_sym_6684 f V k' = f (E.aux_sym_2504 ^ k' * V.1) (V.2 - k' * E.m₁) := by
      unfold aux_sym_6684
      exact if_pos (by omega)
    simp only [algHomDef_202, hs, hF, aux_sym_6987, h_step_16833]
    ring

end MeasureGaloisNs33

open Classical in
theorem finset_sum_eq_lem_31 (f : AuxNs2220 L) :
    E.auxDef_5233 * ∑ V ∈ E.auxDef_252, ∑ k ∈ Finset.range (E.aux_sym_1039 V),
      (E.aux_sym_6684 f V k : ℝ) * E.algHomDef_72 f V k * (aux_sym_141.aux_sym_239.aux_sym_7782 (E.aux_sym_6684 f V) k : ℝ) = E.AuxStruct7 f := by
  rw [MeasureGaloisNs33.sum_eq_lem_573 E f, ← Finset.sum_fiberwise_of_maps_to
    (g := fun x : (L ≃ₐ[ℚ] L) × ℕ × ℕ => E.auxDef_12773 (x.1, x.2.1 + x.2.2 * E.m₁)) (MeasureGaloisNs33.aux_mem_lem_1287 E)]
  congr 1
  exact Finset.sum_congr rfl fun V hV => MeasureGaloisNs33.finset_sum_eq_of_alg_hom_lem_4 E hV f

theorem finset_sum_le_lem_145 (f : AuxNs2220 L) {F : ℕ} (hF : ∀ V, E.algHomFinsetSumDef_4 f V ≤ F) :
    E.auxDef_5233 * ∑ V ∈ E.auxDef_252, ∑ j ∈ Finset.range F, E.algHomDef_215 f V j + E.AuxStruct7 f -
        E.auxDef_5233 * (E.g.β / E.sc.T * ∑ V ∈ E.auxDef_252, (E.algHomFinsetSumDef_4 f V : ℝ)) ≤
      E.auxDef_5233 * ∑ V ∈ E.auxDef_252, ∑ k ∈ Finset.range (E.aux_sym_1039 V), ∑ j ∈ Finset.range (E.aux_sym_6684 f V k),
        E.algHomDef_200 f V k j := by
  have hβ := E.g.fld_2271
  have hP : (0 : ℝ) < (E.P : ℝ) := by
    have h5 : 5 ≤ E.P := E.aux_sym_10850
    exact_mod_cast (show 0 < E.P by omega)
  have ht : 0 < E.g.β / E.sc.T := div_pos hβ (by linarith [E.sc.aux_sym_5686])
  have aux_sym_5952 : 0 ≤ E.auxDef_5233 := by
    unfold auxDef_5233
    have h2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.fld_1473
    exact mul_nonneg (by linarith) E.g.fld_2681.le
  have hμ : ∀ V k, 0 ≤ E.algHomDef_72 f V k := by
    intro V k
    have hl : 0 < E.expDef_32 (E.auxDef_11666 V k).2 := mul_pos hβ (Real.exp_pos _)
    unfold algHomDef_72
    split_ifs
    · exact div_nonneg hl.le hP.le
    · exact hl.le
  have key : ∀ V ∈ E.auxDef_252,
      ∑ j ∈ Finset.range F, E.algHomDef_215 f V j +
          ∑ k ∈ Finset.range (E.aux_sym_1039 V),
            (E.aux_sym_6684 f V k : ℝ) * E.algHomDef_72 f V k * (aux_sym_141.aux_sym_239.aux_sym_7782 (E.aux_sym_6684 f V) k : ℝ) -
          E.g.β / E.sc.T * (E.algHomFinsetSumDef_4 f V : ℝ) ≤
        ∑ k ∈ Finset.range (E.aux_sym_1039 V), ∑ j ∈ Finset.range (E.aux_sym_6684 f V k), E.algHomDef_200 f V k j := by
    intro V hV
    simp only [algHomDef_215, algHomDef_200]
    have h_step_48129 : ∀ i < E.aux_sym_1039 V, 0 ≤ E.algHomDef_72 f V i := fun i _ => hμ V i
    have aux_sym_3898 := aux_sym_141.aux_sym_239.finset_sum_mem_lem_82 (h := E.aux_sym_1039 V) (f := E.aux_sym_6684 f V) (μ := E.algHomDef_72 f V) h_step_48129
    have aux_sym_8976 : ∀ k ∈ Finset.range (E.aux_sym_1039 V),
        ∑ j ∈ Finset.range (E.aux_sym_6684 f V k),
            aux_sym_141.aux_sym_239.aux_decl_207 (E.aux_sym_1039 V) (E.aux_sym_6684 f V) (E.algHomDef_72 f V) k j -
          (E.aux_sym_6684 f V k : ℝ) * (E.g.β / E.sc.T) ≤
        ∑ j ∈ Finset.range (E.aux_sym_6684 f V k),
          aux_sym_141.aux_sym_239.auxDef_1280 (E.aux_sym_1039 V) (E.aux_sym_6684 f V) (E.algHomDef_72 f V) (E.g.β / E.sc.T) k j :=
      fun k _ => aux_sym_141.aux_sym_239.finset_sum_le_lem_109 ht (hμ V k)
    have h_step_7295 := Finset.sum_le_sum aux_sym_8976
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h_step_7295
    have hc : (∑ k ∈ Finset.range (E.aux_sym_1039 V), (E.aux_sym_6684 f V k : ℝ)) =
        (aux_sym_141.aux_sym_239.aux_sym_7782 (E.aux_sym_6684 f V) (E.aux_sym_1039 V) : ℝ) := by
      simp [aux_sym_141.aux_sym_239.aux_sym_7782]
    rw [hc] at h_step_7295
    have hcs : (aux_sym_141.aux_sym_239.aux_sym_7782 (E.aux_sym_6684 f V) (E.aux_sym_1039 V) : ℝ) ≤ E.algHomFinsetSumDef_4 f V := by
      exact_mod_cast MeasureGaloisNs33.le_of_alg_hom_lem_25 E hV f
    have hct := mul_le_mul_of_nonneg_left hcs ht.le
    have hσ : ∑ j ∈ Finset.range F, aux_sym_141.aux_sym_239.aux_decl_341 (E.aux_sym_1039 V) (E.aux_sym_6684 f V) (E.algHomDef_72 f V) j ≤
        ∑ j ∈ Finset.range (aux_sym_141.aux_sym_239.aux_sym_7782 (E.aux_sym_6684 f V) (E.aux_sym_1039 V)),
          aux_sym_141.aux_sym_239.aux_decl_341 (E.aux_sym_1039 V) (E.aux_sym_6684 f V) (E.algHomDef_72 f V) j := by
      rcases le_total F (aux_sym_141.aux_sym_239.aux_sym_7782 (E.aux_sym_6684 f V) (E.aux_sym_1039 V)) with hle | hle
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
          fun j _ _ => aux_sym_141.aux_sym_239.aux_le_lem_2416 h_step_48129 j
      · have e := Finset.sum_range_add_sum_Ico
          (fun j => aux_sym_141.aux_sym_239.aux_decl_341 (E.aux_sym_1039 V) (E.aux_sym_6684 f V) (E.algHomDef_72 f V) j) hle
        have hz : ∑ j ∈ Finset.Ico (aux_sym_141.aux_sym_239.aux_sym_7782 (E.aux_sym_6684 f V) (E.aux_sym_1039 V)) F,
            aux_sym_141.aux_sym_239.aux_decl_341 (E.aux_sym_1039 V) (E.aux_sym_6684 f V) (E.algHomDef_72 f V) j = 0 :=
          Finset.sum_eq_zero fun j hj => aux_sym_141.aux_sym_239.aux_eq_zero_lem_866 (Finset.mem_Ico.mp hj).1
        linarith
    linarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← finset_sum_eq_lem_31 E f, ← mul_add, ← mul_sub]
  exact mul_le_mul_of_nonneg_left hsum aux_sym_5952

end aux_sym_10207.AuxNs3964

end
