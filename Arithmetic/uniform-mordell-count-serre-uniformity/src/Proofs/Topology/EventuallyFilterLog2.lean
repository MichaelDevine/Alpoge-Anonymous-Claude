import Proofs.Topology.ZmodFilterDist
import Proofs.Topology.ZmodPrimeFilter6
import Proofs.Measure.MeasureEventuallyFilter13
import Proofs.General.Log4

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096
open aux_sym_5167.aux_sym_2357 (AuxNs34 aux_decl_268 aux_sym_36 aux_sym_5656 AuxNs336 eventually_iff_lem_15 aux_lem_201 aux_le_lem_720)

variable (num : auxDef_11911) (zero : auxDef_3008) (succ : auxDef_12816) (small : auxDef_9060)
include num zero succ small

section AuxNs896
variable [K : AuxNs34] {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n : ℕ} [aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_2357.aux_sym_5701 ((10 : ℕ) : ℝ)] [aux_sym_2357.aux_sym_5701 C]
theorem aux_lem_9390 (hA : d.aux_decl_646 C) (hn : 1 ≤ n) (aux_sym_8854 : (108 * n + 72) * (n + 1) + 9 ≤ K.al) {j a c : ℕ} (hj : j ≤ n)
    (ha : a ≤ 9 * n + 5) (hc : 256 ≤ c) : eventuallyDef_12 d (n := n) (C₀ := 10) (fun _ 𝒮 => ∀ p, auxDef_12567 (𝒮 p)) j a c := by
  have h_step_18938 : (12 * (9 * n + 5) + 12) * (n + 1) + 9 ≤ K.al := by rwa [show 12 * (9 * n + 5) + 12 = 108 * n + 72 by ring]
  filter_upwards [eventually_iff_lem_15.2 fun _ h => h, aux_lem_201 ha hc, aux_sym_5167.aux_sym_2357.eventually_lem_13] with s hs m pos 𝒮 h_step_2388 V hV sz
  have e : ((s.aux_sym_9989 : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have adm : AuxNs331 n (9 * n + 5) s := ⟨hn, by omega, h_step_18938, hs⟩
  have low : ∀ p, ∃ (D : AuxNs413 (𝒮 p).W) (L : AuxNs896 D (aux_sym_36 s) s.aux_sym_9989), ∀ j, (𝒮 p).T.G j = (L.G j).up n := fun p => by
    rw [e]; exact h_step_2388 p
  choose D L link using low
  let T : AuxStruct127 (9 * n + 5) 𝒮 := ⟨D, L, fun p => (aux_lem_16527 (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → auxDef_161 d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  obtain ⟨y, hy, hl⟩ := small T hA adm j hj (all j j le_rfl hj) V hV sz
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem eventually_le_lem_25 (hA : d.aux_decl_646 C) (hn : 1 ≤ n) (C₁ : ℝ) [aux_sym_2357.aux_sym_5701 C₁] (aux_sym_8854 : (108 * n + 72) * (n + 1) + 9 ≤ K.al)
    {c : ℕ} (hc : 530 + 224 * n ≤ c) (hbe : c ≤ K.be) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ j : Fin n,
    ∀ 𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n 10 s, (∀ p, auxDef_12567 (𝒮 p)) → ∀ z : ℝ, 10 * s.AuxNs4597 n 10 ≤ z → z ≤ C₁ * s.J →
      aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (aux_sym_5656 s 5) (AuxNs336 s * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  have aux_sym_7269 : 108 * n + 72 ≤ K.al := by nlinarith
  have all : ∀ j ≤ n, ∀ a, a + 9 * j ≤ 9 * n + 5 →
      eventuallyDef_5 d (n := n) (C₀ := 10) (fun _ 𝒮 => ∀ p, auxDef_12567 (𝒮 p)) C₁ j a (256 + 224 * j) := fun j => by
    induction j with
    | zero =>
      exact fun _ a _ => Filter.Eventually.mono
        ((aux_sym_5167.aux_sym_2357.aux_lem_15166 hA le_rfl C₁ a).mono (Nat.zero_le _)) fun s h 𝒮 _ => h 𝒮
    | succ j ih =>
      intro hj a' ha
      obtain ⟨a, aux_sym_10896, h⟩ := aux_le_lem_1754 (𝒢 := fun _ 𝒮 => ∀ p, auxDef_12567 (𝒮 p)) hA le_rfl C₁ hj a' (by omega)
      obtain ⟨c, aux_sym_4538, hc⟩ := h (256 + 224 * j) (by omega)
      rw [show 256 + 224 * (j + 1) = c by omega]
      exact hc (aux_lem_9390 num zero succ small hA hn aux_sym_8854 hj (by omega) (by omega)) (ih (by omega) a (by omega))
  refine eventually_all.2 fun j => ?_
  filter_upwards [all (j + 1) j.2 5 (by omega), aux_lem_201 (le_refl 5) (show 256 + 224 * ((j : ℕ) + 1) ≤ c by omega)]
    with s H m 𝒮 h_step_2388 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 h_step_2388 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩
end AuxNs896

theorem of_log_lem_18 {A : aux_sym_279} (d : AuxNs273 A) {C : ℝ} (h : d.aux_decl_646 C) {n m b c : ℕ} {C₁ J t : ℝ} (hn : 1 ≤ n)
    (aux_sym_6281 : n ≤ m) (aux_sym_8388 : 10 ≤ m) (h_step_25502 : C₁ ≤ m) (aux_sym_10237 : C ≤ m) (hb : (108 * n + 72) * (n + 1) + m + 10 ≤ b) (hc : 530 + 224 * n ≤ c)
    (hT : 10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ t) (h_step_41736 : t ^ (b * c) ≤ J) (aux_sym_5417 : Real.log J ≤ t) :
    aux_sym_5167.aux_sym_2357.AuxNs2910 d (fun p _ _ _ 𝒥 => AuxNs4096.AuxNs1004 (p := p) 𝒥) n 10 C₁ b
      (max (b * c) (10 * ((n + 4) * 10 + 21))) J t := by
  let K : AuxNs34 := ⟨m, b - 1, c, t, by omega, by omega⟩
  have : aux_sym_2357.aux_sym_5701 (n : ℝ) := ⟨Nat.cast_le.2 aux_sym_6281⟩
  have : aux_sym_2357.aux_sym_5701 ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 aux_sym_8388⟩
  have : aux_sym_2357.aux_sym_5701 C₁ := ⟨h_step_25502⟩
  have : aux_sym_2357.aux_sym_5701 C := ⟨aux_sym_10237⟩
  have all := eventually_iff_lem_15.1 ((eventually_le_lem_25 num zero succ small h hn C₁ (show _ ≤ b - 1 by omega) hc le_rfl).and
    ((aux_sym_5167.aux_sym_2357.eventually_le_lem_39 n (C₀ := 10) (by omega)).and (aux_sym_5167.aux_sym_2357.eventually_lem_13.and (aux_sym_5167.aux_sym_2357.eventually_le_lem_51 2 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))))))
  have aux_sym_650 : (7 : ℝ) ≤ t := (aux_le_lem_720 (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have aux_sym_5952 : (7 : ℝ) ≤ J :=
    aux_sym_650.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans h_step_41736)
  have ok : ∀ l : ℝ, t ^ b / 2 ≤ l → l ≤ t ^ b → AuxNs34.AuxNs149 ⟨J, l⟩ := fun l hl hl' => by
    have aux_sym_5406 : t ^ (b - 1) ≤ l :=
      calc t ^ (b - 1) = t ^ (b - 1) * 2 / 2 := by ring
        _ ≤ t ^ (b - 1) * t / 2 := by gcongr; linarith
        _ = t ^ b / 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ l := hl
    refine ⟨hT, aux_sym_5406, ?_, aux_sym_5417⟩
    calc l ^ c ≤ (t ^ b) ^ c := pow_le_pow_left₀ (le_trans (by positivity) aux_sym_5406) hl' c
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  clear all ok hT h_step_41736 aux_sym_650
  have e_t : ∀ s : Sc, aux_decl_268 s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have aux_sym_600 : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    eq_of_finset_lem_14 (p := p) (A.res p) n _ Λ hη aux_sym_600 (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (aux_sym_5952.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' aux_sym_2965 => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.AuxNs4597 ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * 10 + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  obtain ⟨y, hy, aux_sym_8494, h_step_21078, h_step_52168⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) (fun p => hL p.1 p.2.1 p.2.2 l) z hz₀ hz' L aux_sym_2965
  refine ⟨y, aux_sym_8494, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, h_step_21078, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 : (l : ℝ) ^ c ≤ t ^ max (b * c) (10 * ((n + 4) * 10 + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [aux_sym_5167.aux_sym_2357.AuxNs336, aux_sym_5167.aux_sym_2357.aux_sym_36, e_t]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have h_step_32633 : DependsOn (fun ω => E ω ≠ aux_sym_4713 _ L ω) (I : Set aux_sym_247) := fun ω ω' hω => by
      simp only [aux_sym_4713, iff_of_finset_lem_54.2 hI hω, iff_of_finset_lem_54.2 hI' hω]
    have := h_step_52168 ⟨p, h₁, h₂⟩ hp E ⟨hE, (eq_of_finset_lem_196 h_step_32633).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [aux_sym_5167.aux_sym_2357.aux_sym_5656, e_t]; linarith)

theorem aux_lem_19019 : logDef_127 := by
  intro A d h n J t hn hT aux_sym_5952 aux_sym_5417
  have m₁ : n ≤ aux_sym_5687 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ aux_sym_5687 2000 n := le_max_right _ _
  have H := of_log_lem_18 num zero succ small d h (C₁ := 2) (b := auxDef_12698 n) (c := auxDef_1777 n) hn m₁ (by omega)
    (by exact_mod_cast (show 2 ≤ aux_sym_5687 2000 n by omega)) (by exact_mod_cast m₂) le_rfl le_rfl hT aux_sym_5952 aux_sym_5417
  have e : 10 * ((n + 4) * 10 + 21) ≤ auxDef_12698 n * auxDef_1777 n :=
    le_trans (by unfold auxDef_1777; omega) (Nat.mul_le_mul_right _ (show 2 ≤ auxDef_12698 n by unfold auxDef_12698; omega))
  rwa [max_eq_left e] at H

end aux_sym_5167.E.AuxNs6906
