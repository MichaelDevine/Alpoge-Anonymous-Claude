import Proofs.WittVector.WittNumberFieldMvpoly46
import Proofs.NumberField.NumberFieldPolyFinrankExists

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 NumberField Module
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)

private theorem aux_le_lem_2346 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (x : ℕ) : x ≤ G x := by
  have h1 : x ≤ a + x + 2 := by omega
  have h2 : a + x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (by positivity) _
  exact h1.trans (h2.trans (hG.2 x))

private theorem aux_le_lem_8311 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (j x : ℕ) :
    x ≤ G^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (aux_le_lem_2346 hG _)

private theorem aux_le_lem_6399 {a : ℕ} {G G' : ℕ → ℕ} (h : AuxNs57 a G G') (n : ℕ) :
    81 * (n + 1) ^ 4 ≤ G' n := by
  have hG := h.1
  have h1 : 3 * (n + 1) ≤ (n + 2) ^ 2 := by nlinarith
  have h2 : (n + 2) ^ 8 ≤ (a + n + 2) ^ (a + 10) ^ 2 :=
    (Nat.pow_le_pow_left (by omega) 8).trans
      (Nat.pow_le_pow_right (by omega)
        ((by norm_num : 8 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)))
  have h3 : G n ≤ G^[9] n := by
    rw [Function.iterate_succ_apply]
    exact aux_le_lem_8311 hG 8 _
  calc 81 * (n + 1) ^ 4 = (3 * (n + 1)) ^ 4 := by ring
    _ ≤ ((n + 2) ^ 2) ^ 4 := Nat.pow_le_pow_left h1 4
    _ = (n + 2) ^ 8 := by ring
    _ ≤ G' n := h2.trans ((hG.2 n).trans (h3.trans (h.2 n)))

private theorem le_of_number_field_finrank_lem_15 (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
      aux_sym_2211 y ≤ aux_sym_5167.aux_sym_17 m + (2 * (d : ℝ) * (AuxNs4956.auxDef_2466 d : ℝ) + d) * aux_sym_7133
          F := by
  obtain ⟨θ, f, Δ, co, hT⟩ := aux_sym_5681.aux_sym_309.poly_exists_of_number_field_finrank_lem_2 F d hd
  have hD : 1 ≤ aux_sym_7133 F := aux_sym_5681.aux_sym_309.aux_le_lem_4573
  have hK : aux_sym_2211 θ ≤ (AuxNs4956.auxDef_2466 d : ℝ) * aux_sym_7133 F := hT.aux_sym_2870
  have hΔ : aux_sym_5167.aux_sym_17 Δ ≤ (AuxNs4956.auxDef_2466 d : ℝ) * aux_sym_7133 F := hT.fld_2940
  have h_step_50283 : Δ * m ≠ 0 := mul_ne_zero hT.ne_zero hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) -
          ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.aux_sym_684 x, e2, hy]
    ring
  have h_step_36501 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne_zero
  have h1 := AuxNs3872.finrank_le_lem_19 y _ h_step_36501
  rw [hd, AuxNs3872.aux_sym_3995] at h1
  have h_step_12338 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      aux_sym_2211 ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ aux_sym_5167.aux_sym_17 Δ + aux_sym_5167.aux_sym_17 m + d * aux_sym_2211 θ := by
    intro a _
    have r1 := aux_sym_5681.aux_sym_309.aux_le_lem_1212 (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : aux_sym_5167.aux_sym_17 (co x a % (Δ * m)) ≤ aux_sym_5167.aux_sym_17 (Δ * m) := by
      apply aux_sym_5681.aux_sym_309.aux_le_lem_1073
      have hn := Int.emod_nonneg (co x a) h_step_50283
      have hl := Int.emod_lt (co x a) h_step_50283
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by
        rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have aux_sym_1252 := aux_sym_5681.aux_sym_309.aux_le_lem_3195 Δ m
    have aux_sym_8663 := AuxNs3872.aux_le_lem_2234 θ a
    have aux_sym_1726 : (a : ℝ) * aux_sym_2211 θ ≤ d * aux_sym_2211 θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (aux_sym_5681.aux_sym_309.aux_le_lem_8466 θ)
    linarith
  have hB : 0 ≤ aux_sym_5167.aux_sym_17 Δ + aux_sym_5167.aux_sym_17 m + d * aux_sym_2211 θ := by
    have := aux_sym_5681.aux_sym_309.aux_le_lem_8631 Δ; have := aux_sym_5681.aux_sym_309.aux_le_lem_8631 m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (aux_sym_5681.aux_sym_309.aux_le_lem_8466 θ)
    linarith
  have h2 := aux_sym_5681.aux_sym_309.card_sum_le_lem_12 Finset.univ _ hB h_step_12338
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have aux_sym_1538 : ((d : ℝ) - 1) * aux_sym_5167.aux_sym_17 Δ ≤ d * aux_sym_5167.aux_sym_17 Δ := by nlinarith [aux_sym_5681.aux_sym_309.aux_le_lem_8631 Δ]
  have h_step_2288 : (d : ℝ) * aux_sym_5167.aux_sym_17 Δ ≤ d * ((AuxNs4956.auxDef_2466 d : ℝ) * aux_sym_7133 F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have h_step_36284 : (d : ℝ) * aux_sym_2211 θ ≤ d * ((AuxNs4956.auxDef_2466 d : ℝ) * aux_sym_7133 F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have h_step_45764 : (d : ℝ) ≤ d * aux_sym_7133 F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

private theorem aux_le_lem_1464 (d : ℕ) :
    2 * (d : ℝ) * (AuxNs4956.auxDef_2466 d : ℝ) + d ≤ 81 * ((d : ℝ) + 1) ^ 4 :=
        by
  simp only [AuxNs4956.auxDef_2466]
  push_cast
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4]

theorem AuxNs4522.AuxNs3694 : AuxNs3273 AuxNs508.numberFieldFinrankDef_111 := by
  intro a G G' h F _ _ x m hm
  obtain ⟨y, hy, hle⟩ := le_of_number_field_finrank_lem_15 _ F rfl x m hm
  refine ⟨y, hy, hle.trans ?_⟩
  have hD : 0 ≤ aux_sym_7133 F := zero_le_one.trans (aux_sym_5681.aux_sym_309.aux_le_lem_4573 (F := F))
  have h1 := aux_le_lem_1464 (finrank ℚ F)
  have h2 : (81 * ((finrank ℚ F : ℝ) + 1) ^ 4) ≤ G' (finrank ℚ F) := by
    exact_mod_cast aux_le_lem_6399 h (finrank ℚ F)
  gcongr
  exact h1.trans h2

end aux_sym_4781.aux_sym_9190.AuxNs896
