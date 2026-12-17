module

public import Proofs.Topology.FilterDistFinset2
public import Proofs.Convex.ConvexDerivFilterEq2
import Proofs.Metric.DistFinsetSum2

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace AuxNs1051


theorem aux_le_lem_4584 {P : Type} (G : AuxNs4435 P) (z c p : P) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hp : G.d z p ≤ t) :
    G.d (G.aux_sym_3431 z c t) p ^ 2 ≤
      t ^ 2 * (G.d z c - 1) ^ 2 + 2 * t * G.d z c * (t - (G.d z c - G.d p c)) := by
  obtain ⟨h1, h2⟩ := G.d_interpolate_eq z c t ⟨ht.1.le, ht.2⟩
  have h := G.aux_decl_458 ⟨ht.1.le, ht.2⟩ h1 h2 p
  rw [G.aux_sym_336 c p] at h
  have h3 := G.aux_le_lem_7654 z p c
  have h4 := G.aux_le_lem_7654 p z c
  rw [G.aux_sym_336 p z] at h4
  have h5 := G.aux_sym_1976 z p
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hp)) (add_nonneg ht.1.le h5),
    mul_nonneg (mul_nonneg ht.1.le (by linarith : 0 ≤ t - (G.d z c - G.d p c)))
      (by linarith : 0 ≤ t + (G.d z c - G.d p c))]

private theorem aux_le_lem_3764 {P : Type} (G : AuxNs4435 P) (z c p : P) {t η ρ : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hp : G.d z p ≤ t) (hη : 0 < η) (hρ : |G.d z c - 1| ≤ ρ)
    (h_step_18911 : ρ ≤ 2) :
    G.d (G.aux_sym_3431 z c t) p ≤ t * (ρ + η / 2) + 3 / η * (t - (G.d z c - G.d p c)) := by
  have hs := aux_le_lem_4584 G z c p ht hp
  have aux_sym_9449 : 0 < t := ht.1
  have hδ : 0 ≤ t - (G.d z c - G.d p c) := by linarith [G.aux_le_lem_7654 z p c]
  have h_step_22640 : 0 ≤ ρ := (abs_nonneg _).trans hρ
  have hD : G.d z c ≤ 3 := by linarith [(abs_le.1 hρ).2]
  have hsq : (G.d z c - 1) ^ 2 ≤ ρ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hρ 2
  set δ := t - (G.d z c - G.d p c)
  set u := 3 / η * δ with hu
  have hu0 : 0 ≤ u := by positivity
  have h_step_5192 : u * η = 3 * δ := by rw [hu]; field_simp
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg t),
    mul_nonneg (mul_nonneg ht.1.le hδ) (sub_nonneg.2 hD),
    mul_nonneg (mul_nonneg ht.1.le h_step_22640) (by positivity : 0 ≤ t * η / 2 + u),
    sq_nonneg (t * η / 2 - u)]

private theorem sum_le_lem_143 {P : Type} (G : AuxNs4435 P) {m h : ℕ} {ι : aux_sym_6503 m → P} {Φ : AuxNs119 → P}
    {κ η : ℝ} (hm : 2 ≤ m) (hh : 0 < h) (hκ : κ ≤ 1) (hη : 0 < η) (hΦ : AuxNs2780.AuxNs1833 G.toAuxStruct18 Φ)
    (hι : AuxNs2780.aux_sym_7087 G.toAuxStruct18 ι Φ κ) :
    ∑ s : AuxNs2966 (2 * m * h), ∑ l, G.d (G.aux_sym_3431 (Φ (auxDef_13147 s)) (ι (target (aux_decl_164 s) l))
        (1 / (2 * m * h : ℕ))) (Φ (auxDef_2197 (auxDef_7949 s l))) ≤
      (4 * (κ + 2 / m + η / 2) + 3 / η * (8 * m * (1 / m ^ 2 + 2 * κ))) * (2 * m * h : ℕ) := by
  have hg : (1 : ℝ) ≤ (2 * m * h : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos (by omega) hh)
  have hm' : (2 : ℝ) / m ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm) (by positivity)
  have ht : (1 / (2 * m * h : ℕ) : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨one_div_pos.2 (by linarith), div_le_one_of_le₀ hg (by positivity)⟩
  refine (sum_le_sum fun s _ => sum_le_sum fun l _ => aux_le_lem_3764 G _ _ _ ht
    (hΦ.aux_le_lem_10285 s l) hη (hι.aux_le_lem_7511 s l) (by linarith)).trans ?_
  have hS := mul_le_mul_of_nonneg_left (hΦ.sum_le_lem_83 (h := h) hι hm) (by positivity : 0 ≤ 3 / η)
  simp only [AuxNs2780.aux_decl_754] at hS
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_pow] at hS ⊢
  generalize ((2 * m * h : ℕ) : ℝ) = g at *
  norm_num only [Nat.cast_mul, Nat.cast_ofNat]
  have key : 1 / g * (4 * (g ^ 2 * κ) + 4 * (g ^ 2 * (2 / m)) + 4 * (g ^ 2 * (η / 2))) =
      4 * (κ + 2 / m + η / 2) * g := by field_simp
  linarith

theorem eventually_filter_le_lem_64 {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ κ > 0, ∀ h : ℕ, 0 < h →
    ∀ {P : Type} (G : AuxNs4435 P) (ι : aux_sym_6503 m → P) (Φ : AuxNs119 → P),
      (∀ a a' : AuxNs119, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) →
        G.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|) →
      (∀ a : AuxNs119, (∀ i, |a i| ≤ 2) → ∀ p, |G.d (Φ a) (ι p) - dist a (auxDef_4567 p)| ≤ κ) →
      ∑ s : AuxNs2966 (2 * m * h), ∑ l, G.d (G.aux_sym_3431 (Φ (auxDef_13147 s)) (ι (target (aux_decl_164 s) l))
          (1 / (2 * m * h : ℕ))) (Φ (auxDef_2197 (auxDef_7949 s l))) ≤ ε * (2 * m * h : ℕ) ∧
        ∀ e : aux_sym_340 (2 * m * h), G.d (Φ (auxDef_2197 (auxDef_172 e))) (ι (auxDef_7965 (aux_decl_670 e))) ≤ ε := by
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (12 + 288 / ε)).eventually
    (gt_mem_nhds (half_pos hε)), eventually_ge_atTop 2] with m hc hm
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : 1 / (m : ℝ) ^ 2 ≤ 1 / m := one_div_le_one_div_of_le (by linarith) (by nlinarith)
  have hc' : (12 + 288 / ε) / m = 12 * (1 / m) + 288 / ε * (1 / m) := by ring
  have h0 : 0 ≤ 288 / ε * (1 / (m : ℝ)) := by positivity
  have h2 : (2 : ℝ) / m = 2 * (1 / m) := by ring
  refine ⟨1 / m ^ 2, by positivity, fun h hh P G ι Φ hΦ hι => ⟨?_, fun e => ?_⟩⟩
  · refine (sum_le_lem_143 G hm hh (hx.trans (by rw [div_le_one] <;> linarith))
      (by positivity : 0 < ε / 4) hΦ hι).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have : 3 / (ε / 4) * (8 * m * (1 / m ^ 2 + 2 * (1 / m ^ 2))) = 288 / ε * (1 / m) := by
      field_simp; ring
    rw [this]; linarith
  · exact (AuxNs2780.aux_sym_7087.aux_le_lem_322 (F := G.toAuxStruct18) hι e).trans (by linarith)

end AuxNs1051

end aux_sym_4249
