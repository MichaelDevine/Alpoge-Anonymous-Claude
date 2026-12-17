module

public import Proofs.Topology.FilterDistFinset2
public import Proofs.Convex.ConvexDerivFilterEq
import Proofs.Metric.DistFinsetSumEq

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace AuxNs1051

theorem aux_le_lem_4584 {P : Type} (G : AuxNs4435 P) (z c p : P) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hp : G.d z p ≤ t) :
    G.d (G.aux_sym_3431 z c t) p ^ 2 ≤ t ^ 2 * (G.d z c - 1) ^ 2 + 2 * t * G.d z c * (t - (G.d z c - G.d p c)) := by
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
  have aux_sym_7077 := G.aux_decl_458 ht' (G.d_interpolate_eq z c t ht').1 (G.d_interpolate_eq z c t ht').2 p
  have hD : |G.d z c - G.d p c| ≤ t := by
    have h₁ := G.aux_le_lem_7654 z p c
    have h₂ := G.aux_le_lem_7654 p z c
    rw [G.aux_sym_336 p z] at h₂
    rw [abs_le]
    constructor <;> linarith
  have h₁ : G.d z p ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (G.aux_sym_1976 z p) hp 2
  have h₂ : (G.d z c - G.d p c) ^ 2 ≤ t ^ 2 := sq_le_sq' (abs_le.1 hD).1 (abs_le.1 hD).2
  rw [G.aux_sym_336 c p] at aux_sym_7077
  linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left h₂ ht.1.le]

private theorem aux_le_lem_3764 {P : Type} (G : AuxNs4435 P) (z c p : P) {t η ρ : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hp : G.d z p ≤ t) (hη : 0 < η) (hρ : |G.d z c - 1| ≤ ρ) (h_step_18911 : ρ ≤ 2) :
    G.d (G.aux_sym_3431 z c t) p ≤ t * (ρ + η / 2) + 3 / η * (t - (G.d z c - G.d p c)) := by
  have aux_sym_5024 := aux_le_lem_4584 G z c p ht hp
  have hδ : 0 ≤ t - (G.d z c - G.d p c) := by linarith [G.aux_le_lem_7654 z p c]
  generalize t - (G.d z c - G.d p c) = δ at *
  have aux_sym_9449 := ht.1
  have h_step_22640 : 0 ≤ ρ := (abs_nonneg _).trans hρ
  have h₁ : t ^ 2 * (G.d z c - 1) ^ 2 ≤ (t * ρ) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 hρ).1 (abs_le.1 hρ).2) (sq_nonneg t)
  have h₂ : 2 * t * G.d z c * δ ≤ (t * (η / 2) + 3 / η * δ) ^ 2 := by
    have hℓ : G.d z c ≤ 3 := by linarith [(abs_le.1 hρ).2]
    have h_step_47938 : 4 * (t * (η / 2) * (3 / η * δ)) = 2 * t * 3 * δ := by field_simp; ring
    have : 2 * t * G.d z c * δ ≤ 2 * t * 3 * δ := by gcongr
    linarith [sq_nonneg (t * (η / 2) - 3 / η * δ)]
  have h₃ : 0 ≤ t * ρ * (t * (η / 2) + 3 / η * δ) := by positivity
  exact (abs_le_of_sq_le_sq' (by linarith) (by positivity)).2

private theorem sum_le_lem_143 {P : Type} (G : AuxNs4435 P) {m h : ℕ} {ι : aux_sym_6503 m → P} {Φ : AuxNs119 → P} {κ η : ℝ}
    (hm : 2 ≤ m) (hh : 0 < h) (hκ : κ ≤ 1) (hη : 0 < η) (hΦ : AuxNs2780.AuxNs1833 G.toAuxStruct18 Φ)
    (hι : AuxNs2780.aux_sym_7087 G.toAuxStruct18 ι Φ κ) :
    ∑ s : AuxNs2966 (2 * m * h), ∑ l, G.d (G.aux_sym_3431 (Φ (auxDef_13147 s)) (ι (target (aux_decl_164 s) l)) (1 / (2 * m * h : ℕ)))
        (Φ (auxDef_2197 (auxDef_7949 s l))) ≤
      (4 * (κ + 2 / m + η / 2) + 3 / η * (8 * m * (1 / m ^ 2 + 2 * κ))) * (2 * m * h : ℕ) := by
  have hg : (1 : ℝ) ≤ (2 * m * h : ℕ) := by exact_mod_cast (by positivity : 0 < 2 * m * h)
  have ht : (1 : ℝ) / (2 * m * h : ℕ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).2 hg⟩
  have hρ : κ + 2 / m ≤ 2 := by
    have : (2 : ℝ) / m ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hm)
    linarith
  calc _ ≤ ∑ s : AuxNs2966 (2 * m * h), ∑ l : aux_sym_7379,
        (1 / (2 * m * h : ℕ) * (κ + 2 / m + η / 2) + 3 / η * AuxNs2780.aux_decl_754 G.toAuxStruct18 ι Φ s l) :=
        sum_le_sum fun s _ => sum_le_sum fun l _ =>
          aux_le_lem_3764 G _ _ _ ht (hΦ.aux_le_lem_10285 s l) hη (hι.aux_le_lem_7511 s l) hρ
    _ = 4 * (κ + 2 / m + η / 2) * (2 * m * h : ℕ) +
        3 / η * ∑ s : AuxNs2966 (2 * m * h), ∑ l : aux_sym_7379, AuxNs2780.aux_decl_754 G.toAuxStruct18 ι Φ s l := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
        rw [Nat.cast_pow, add_left_inj]
        generalize ((2 * m * h : ℕ) : ℝ) = g at hg ⊢
        field_simp
        push_cast
        ring
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left (hΦ.sum_le_lem_83 (h := h) hι hm) (by positivity : 0 ≤ 3 / η)
        linarith

theorem eventually_filter_le_lem_64 {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ κ > 0, ∀ h : ℕ, 0 < h →
    ∀ {P : Type} (G : AuxNs4435 P) (ι : aux_sym_6503 m → P) (Φ : AuxNs119 → P),
      (∀ a a' : AuxNs119, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → G.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|) →
      (∀ a : AuxNs119, (∀ i, |a i| ≤ 2) → ∀ p, |G.d (Φ a) (ι p) - dist a (auxDef_4567 p)| ≤ κ) →
      ∑ s : AuxNs2966 (2 * m * h), ∑ l, G.d (G.aux_sym_3431 (Φ (auxDef_13147 s)) (ι (target (aux_decl_164 s) l)) (1 / (2 * m * h : ℕ)))
          (Φ (auxDef_2197 (auxDef_7949 s l))) ≤ ε * (2 * m * h : ℕ) ∧
        ∀ e : aux_sym_340 (2 * m * h), G.d (Φ (auxDef_2197 (auxDef_172 e))) (ι (auxDef_7965 (aux_decl_670 e))) ≤ ε := by
  have hlim : ∀ᶠ m : ℕ in atTop, (12 + 288 / ε) / (m : ℝ) ≤ ε / 2 :=
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const (half_pos hε)
  filter_upwards [hlim, eventually_ge_atTop 2] with m h_step_41736 hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast one_le_two.trans hm
  have hκ : (1 : ℝ) / m ^ 2 ≤ 1 / m := one_div_le_one_div_of_le (by positivity) (le_self_pow₀ hm1 two_ne_zero)
  have hμ : (1 : ℝ) / m ≤ 1 := (div_le_one (by positivity)).2 hm1
  have hsplit : (12 + 288 / ε) / (m : ℝ) = 12 * (1 / m) + 288 / ε / m := by ring
  refine ⟨1 / m ^ 2, by positivity, fun h hh P G ι Φ hΦ hι => ⟨?_, fun e => ?_⟩⟩
  · refine (sum_le_lem_143 G hm hh (hκ.trans hμ) (by positivity : 0 < ε / 4) hΦ hι).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h₁ : 3 / (ε / 4) * (8 * m * (1 / m ^ 2 + 2 * (1 / m ^ 2))) = 288 / ε / (m : ℝ) := by field_simp; ring
    have h₂ : (2 : ℝ) / m = 2 * (1 / m) := by ring
    linarith
  · have h₁ : 0 ≤ 288 / ε / (m : ℝ) := by positivity
    have h₂ : (0 : ℝ) ≤ 1 / m := by positivity
    linarith [AuxNs2780.aux_sym_7087.aux_le_lem_322 (F := G.toAuxStruct18) hι e]

end AuxNs1051

end aux_sym_4249
