import Proofs.Topology.ZmodPrimeFilter5

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096
open aux_sym_5167.aux_sym_2357 (AuxNs34 aux_decl_268 aux_sym_36 aux_sym_5656 AuxNs336 eventually_iff_lem_15 aux_le_lem_720)
open aux_sym_5167.E.AuxNs6906 (auxDef_12567 eq_of_finset_lem_14)

namespace AuxNs2817

theorem aux_le_lem_64 {J t : ℝ} {n k : ℕ} (aux_sym_5952 : 1 ≤ J) (hk : k ≤ n) (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
    5 * (2 * Real.log J + 4) ^ k ≤ √t :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [Real.log_nonneg aux_sym_5952]) hk) (by norm_num)).trans h

theorem aux_le_lem_19 {t : ℝ} (ht : 1 ≤ t) : √t ≤ t := by
  have h1 : 1 ≤ √t := Real.one_le_sqrt.2 ht
  nlinarith [Real.mul_self_sqrt (show 0 ≤ t by linarith)]

theorem aux_le_lem_2929 {t X : ℝ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) : (5 * X - 4) * auxDef_5248 t ≤ t⁻¹ ^ 5 := by
  have hs : 0 < √t := Real.sqrt_pos.2 (by linarith)
  have e : (5 * X - 4) * auxDef_5248 t = (5 * X - 4) / √t * t⁻¹ ^ 5 := by unfold auxDef_5248; ring
  rw [e]
  exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith) hs.le)

theorem aux_sym_33 {t X l : ℝ} {b : ℕ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) (hl : 0 ≤ l) (hl' : l ≤ t ^ b)
    (hb : 1 ≤ b) : (2 * X - 1) * l ^ 256 ≤ t ^ (b * 530) := by
  have h1 : 2 * X - 1 ≤ t := by linarith [aux_le_lem_19 ht]
  calc (2 * X - 1) * l ^ 256 ≤ t * (t ^ b) ^ 256 :=
        mul_le_mul h1 (pow_le_pow_left₀ hl hl' 256) (by positivity) (by linarith)
    _ = t ^ (b * 256 + 1) := by rw [← pow_mul, pow_succ]; ring
    _ ≤ t ^ (b * 530) := pow_le_pow_right₀ ht (by omega)

end AuxNs2817

open AuxNs2817 in
theorem of_log_finset_lem_5 (sizes : logDef_42) {A : aux_sym_279} (d : AuxNs273 A) (h : d.aux_decl_646 2000) (n : ℕ) (J t : ℝ)
    {Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), AuxNs1114 (p := p) (A.res p) n η Λ → Prop}
    (aux_sym_5969 : ∀ (p : Nat.Primes) (η : ℝ) (Λ : Finset ℝ), 0 < η → η < 1 / 4 → (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ (p : ℕ)) →
      (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → aux_sym_231 η l ≤ lo η l') → 7 ≤ (p : ℕ) →
      ∃ 𝒥 : AuxNs1114 (p := p) (A.res p) n η Λ, (𝒥.zmodDistNnrealDef_4 ∧ Q p n η Λ 𝒥) ∧ ∀ l : Λ, ∃ S : AuxNs2966 (p := p) (A.res p) n l η,
        AuxNs6906.auxDef_12567 S ∧ ∀ (j : Fin n) E, AuxNs2909 E →
          𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.aux_decl_62 (S.T.G (j + 1) E))
    (hn : 0 < n) (hT : 10 ^ 6 * ((aux_sym_5687 2000 n : ℝ) + 1) ^ 3 ≤ t) (aux_sym_5952 : t ^ (auxDef_154 n * 530) ≤ J)
    (h_step_32633 : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : aux_sym_2357.AuxNs2910 d Q n 10 2 (auxDef_154 n) (auxDef_154 n * 530) J t := by
  have hb : 1 ≤ auxDef_154 n ∧ (12 * 6 + 12) * (n + 1) + 9 ≤ auxDef_154 n - 1 ∧
      aux_sym_5687 2000 n + 4 ≤ auxDef_154 n - 1 ∧ 10 * ((n + 4) * 10 + 21) ≤ auxDef_154 n * 530 := by
    unfold auxDef_154; omega
  have m₁ : n ≤ aux_sym_5687 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ aux_sym_5687 2000 n := le_max_right _ _
  have m₃ : 10 ≤ aux_sym_5687 2000 n := le_trans (le_max_right n 10) (le_max_left _ _)
  let K : AuxNs34 := ⟨aux_sym_5687 2000 n, auxDef_154 n - 1, 530, t, hb.2.2.1, le_rfl⟩
  have : aux_sym_2357.aux_sym_5701 (n : ℝ) := ⟨Nat.cast_le.2 m₁⟩
  have : aux_sym_2357.aux_sym_5701 ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 m₃⟩
  have : aux_sym_2357.aux_sym_5701 (2000 : ℝ) := ⟨by exact_mod_cast m₂⟩
  have all := eventually_iff_lem_15.1 ((aux_sym_5167.aux_sym_2357.eventually_le_lem_39 n (C₀ := 10) (by omega)).and (aux_sym_5167.aux_sym_2357.eventually_lem_13.and
    (aux_sym_5167.aux_sym_2357.eventually_le_lem_51 2 1 (aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)))))
  have aux_sym_650 : (7 : ℝ) ≤ t := (aux_le_lem_720 (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have h_step_43145 : (7 : ℝ) ≤ J :=
    aux_sym_650.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans aux_sym_5952)
  have aux_sym_5417 : Real.log J ≤ t := by
    have := aux_le_lem_64 (k := 1) (by linarith) hn h_step_32633
    linarith [aux_le_lem_19 (show 1 ≤ t by linarith), Real.log_nonneg (show 1 ≤ J by linarith)]
  have ok : ∀ l : ℝ, t ^ auxDef_154 n / 2 ≤ l → l ≤ t ^ auxDef_154 n → AuxNs34.AuxNs149 ⟨J, l⟩ := fun l hl hl' => by
    have aux_sym_5406 : t ^ (auxDef_154 n - 1) ≤ l :=
      calc t ^ (auxDef_154 n - 1) = t ^ (auxDef_154 n - 1) * 2 / 2 := by ring
        _ ≤ t ^ (auxDef_154 n - 1) * t / 2 := by gcongr; linarith
        _ = t ^ auxDef_154 n / 2 := by rw [← pow_succ, Nat.sub_add_cancel hb.1]
        _ ≤ l := hl
    refine ⟨hT, aux_sym_5406, ?_, aux_sym_5417⟩
    calc l ^ 530 ≤ (t ^ auxDef_154 n) ^ 530 := pow_le_pow_left₀ (le_trans (by positivity) aux_sym_5406) hl' 530
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  have e_t : ∀ s : Sc, aux_decl_268 s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have aux_sym_600 : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    aux_sym_5969 p _ Λ hη aux_sym_600 (fun l hl => by
      obtain ⟨-, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (h_step_43145.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' aux_sym_2965 => ?_⟩
  have h_step_6258 := ok l (hΛ l l.2).1 (hΛ l l.2).2
  obtain ⟨⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.AuxNs4597 ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (auxDef_154 n * 530 : ℕ) := by exact_mod_cast hb.2.2.2
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  have hj : (j : ℕ) + 1 ≤ n := j.2
  have hdj := aux_le_lem_64 (k := (j : ℕ) + 1) (by linarith) hj h_step_32633
  have adm : AuxNs6906.AuxNs331 n 6 (⟨J, l⟩ : Sc) := ⟨hn, by norm_num, hb.2.1, h_step_6258⟩
  obtain ⟨y, hy, hl⟩ := sizes (K := K) (d := d) (C := 2000) (s := ⟨J, l⟩) (fun p => S p.1 p.2.1 p.2.2 l) h adm
    (fun p => hL p.1 p.2.1 p.2.2 l) h_step_32633 ((j : ℕ) + 1) hj z hz₀ hz' L aux_sym_2965
  have h_step_1806 := aux_le_lem_2929 (show 1 ≤ t by linarith) hdj
  obtain ⟨aux_sym_8494, h_step_21078, h_step_52168⟩ := hl.mono (h_step_23893 := aux_sym_5656 ⟨J, l⟩ 5) (e' := aux_sym_5656 ⟨J, l⟩ 5) h_step_1806 h_step_1806
  refine ⟨y, aux_sym_8494, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, h_step_21078, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 := aux_sym_33 (b := auxDef_154 n) (show 1 ≤ t by linarith) hdj (by linarith [k₁.trans k₂])
      (hΛ l l.2).2 hb.1
    simp only [aux_sym_5167.aux_sym_2357.AuxNs336, aux_sym_5167.aux_sym_2357.aux_sym_36, e_t]
    push_cast at h1 ⊢
    linarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have h_step_4003 : DependsOn (fun ω => E ω ≠ aux_sym_4713 _ L ω) (I : Set aux_sym_247) := fun ω ω' hω => by
      simp only [aux_sym_4713, iff_of_finset_lem_54.2 hI hω, iff_of_finset_lem_54.2 hI' hω]
    have := h_step_52168 ⟨p, h₁, h₂⟩ hp E ⟨hE, (eq_of_finset_lem_196 h_step_4003).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [aux_sym_5167.aux_sym_2357.aux_sym_5656, e_t]; linarith)

theorem aux_lem_7122 : AuxNs2817 := fun sizes A d h n J t =>
  of_log_finset_lem_5 @sizes d h n J t fun p η Λ => eq_of_finset_lem_14 (p := p) (A.res p) n η Λ

end aux_sym_5167.E.AuxNs6720
