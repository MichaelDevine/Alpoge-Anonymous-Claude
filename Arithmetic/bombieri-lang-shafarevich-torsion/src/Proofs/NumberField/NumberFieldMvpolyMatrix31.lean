import Proofs.NumberField.NumberFieldPlaceMvpoly37

noncomputable section
namespace aux_sym_5167.AuxNs395
open aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open MvPolynomial aux_sym_4157 Height aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open Fintype (card)
open aux_sym_5167.AuxNs108 (aux_sym_6738 auxDef_10386 aux_decl_136)
variable {F : Type} [Field F]

namespace AuxNs3412

theorem aux_lem_7501 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : aux_sym_6190 e t)
    (he : e ≤ e') : aux_sym_6190 e' t := by
  obtain ⟨P, hP, ⟨aux_sym_8921, hsum⟩, aux_sym_398⟩ := h
  exact ⟨P, hP, ⟨aux_sym_8921.trans he, hsum.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, aux_sym_398⟩

theorem aux_le_lem_2100 [NumberField F] {γ : Type} [Fintype γ] (c₀ : γ → F) : 1 ≤ aux_decl_136 c₀ := by
  have : 0 ≤ ∑ k, ht (c₀ k) :=
    Finset.sum_nonneg fun k _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  simp only [aux_decl_136]
  linarith

theorem aux_le_lem_4945 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : a + b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by positivity) _) (hG.2 b)

theorem aux_lem_192 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g := by
  refine (monotone_nat_of_le_succ (f := fun n => G^[n] g) fun n => ?_) h
  have := aux_le_lem_4945 hG (G^[n] g)
  simp only [Function.iterate_succ_apply']
  omega

end AuxNs3412

open AuxNs3412 in
theorem aux_lem_30269 : AuxNs3412 := by
  intro aux_sym_7170 init aux_sym_6290 a G h_step_19720 step hiso F _ _ σ _ _ r K k δ l y g ρ x v hr hk hK hρ hy hl ha hx
    aux_sym_6589 hH h_step_9445
  set H := ∑ i, ht (x i)
  set M := G^[3 * K + 3] g
  set η := numberFieldFinrankLogDef_10 M F
  have h_step_17050 : 1 ≤ η := ((aux_sym_7170 F).2 M).1
  have h_step_2991 : K + 1 ≤ l := by
    have h1 : K + 1 ≤ (K + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    have h2 : 1 ≤ 100 * k := by omega
    have h3 : 1 ≤ y + K + 1 := by omega
    calc K + 1 ≤ (K + 1) ^ 2 := h1
      _ = 1 * (K + 1) ^ 2 * 1 := by ring
      _ ≤ 100 * k * (K + 1) ^ 2 * (y + K + 1) := by gcongr
      _ ≤ l := hl
  have hla : l + 1 < a := lt_of_lt_of_le (Nat.lt_two_pow_self) ha
  have haK : card σ + r ≤ a := by omega
  have hcard : card σ < K := by omega
  have h_step_41833 : 10 ≤ M := by
    have h1 := aux_le_lem_4945 h_step_19720 g
    have h2 : G^[1] g ≤ M := aux_lem_192 h_step_19720 g (by omega)
    simp only [Function.iterate_one] at h2
    have h_step_21241 : 2 ^ 3 ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨B, Q, hB0, h_step_18645, aux_sym_8683⟩ := aux_sym_6290 M K h_step_41833
  have aux_sym_7333 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have h_step_35682 : ∀ j ≤ K, 0 < B j := fun j hj => aux_sym_7333.trans (h_step_18645 j hj)
  have h_step_41212 : B 0 * (1 + η) ≤ H := (mul_le_mul_of_nonneg_right hB0 (by linarith)).trans (by exact_mod_cast hH)
  have h_step_8519 : 0 ≤ H := (mul_pos (h_step_35682 0 (Nat.zero_le _)) (by linarith)).le.trans h_step_41212
  have hnone : ∀ j ≤ K, ∀ (𝓛 : AuxNs455 σ r) (c₀ : 𝓛.γ → F) A, 𝓛.AuxNs32 (G^[3 * j] g) →
      aux_sym_6738 𝓛 c₀ x (Matrix.of v) A → 𝓛.s = 0 →
      aux_decl_136 c₀ ≤ H / B j → False := by
    intro j hj 𝓛 c₀ A hS hA hs h_step_43670
    have h1 := hiso F σ r _ 𝓛 c₀ x _ A haK hS hA hs
    have h_step_51441 : (G (G^[3 * j] g) : ℝ) ≤ M := by
      have : G (G^[3 * j] g) ≤ M := by
        rw [← Function.iterate_succ_apply' G]
        exact aux_lem_192 h_step_19720 g (by omega)
      exact_mod_cast this
    have h_step_51467 := h_step_35682 j hj
    have h2 : aux_decl_136 c₀ * B j ≤ H := (le_div_iff₀ h_step_51467).1 h_step_43670
    have h3 := aux_le_lem_2100 c₀
    have h4 : (M : ℝ) * aux_decl_136 c₀ < B j * aux_decl_136 c₀ := mul_lt_mul_of_pos_right (h_step_18645 j hj) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h_step_51441 (by linarith : (0 : ℝ) ≤ aux_decl_136 c₀)]
  have h_step_7688 : ∀ j ≤ card σ, aux_sym_6190 (2 ^ M) (x ∘ .inl) ∨ ∃ (𝓛 : AuxNs455 σ r) (c₀ : 𝓛.γ → F)
      (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.AuxNs32 (G^[3 * j] g) ∧ aux_sym_6738 𝓛 c₀ x (Matrix.of v) A ∧
      𝓛.s + j ≤ card σ ∧ (∀ i, 𝓛.ρ i = rename .inr (ρ i)) ∧ aux_decl_136 c₀ + η ≤ H / B j := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨𝓛, c₀, A, hS, hA, hs, hh, h_step_39170⟩ := init F σ r g ρ x v (fun i => (hρ i).2) hx aux_sym_6589
      refine Or.inr ⟨𝓛, c₀, A, by simpa using hS, hA, by omega, h_step_39170, ?_⟩
      rw [hh, le_div_iff₀ (h_step_35682 0 (Nat.zero_le _)), mul_comm]
      exact h_step_41212
    | succ j ih =>
      intro hj
      rcases ih (by omega) with hE | ⟨𝓛, c₀, A, hS, hA, hs, h_step_39170, h_step_43670⟩
      · exact Or.inl hE
      have h_step_39851 : j < K := by omega
      rcases Nat.eq_zero_or_pos 𝓛.s with hs0 | hs0
      · exact (hnone j h_step_39851.le 𝓛 c₀ A hS hA hs0 (by linarith)).elim
      have h_step_35702 : G (G (G^[3 * j] g)) ≤ M := by
        have e : G^[3 * j + 1 + 1] g = G (G (G^[3 * j] g)) := by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        rw [← e]
        exact aux_lem_192 h_step_19720 g (by omega)
      have aux_sym_4939 : G (G^[3 * j] g) ≤ M := le_trans (by have := aux_le_lem_4945 h_step_19720 (G (G^[3 * j] g)); omega) h_step_35702
      have aux_sym_7114 : G^[3] (G^[3 * j] g) ≤ M := by
        rw [← Function.iterate_add_apply]
        exact aux_lem_192 h_step_19720 g (by omega)
      have h_step_23650 := aux_le_lem_2100 c₀
      have h_step_51467 := h_step_35682 j h_step_39851.le
      have hQ : (0 : ℝ) < (Q j : ℝ) + 1 := by positivity
      have hbase : ((Q j : ℝ) + 2) ^ G (G (G^[3 * j] g)) * (1 + 2 ^ G (G^[3 * j] g)) * (aux_decl_136 c₀ + η) ≤ H := by
        calc ((Q j : ℝ) + 2) ^ G (G (G^[3 * j] g)) * (1 + 2 ^ G (G^[3 * j] g)) * (aux_decl_136 c₀ + η)
            ≤ ((Q j : ℝ) + 2) ^ M * (1 + 2 ^ M) * (aux_decl_136 c₀ + η) := by
              gcongr
              · linarith [(Nat.cast_nonneg (Q j) : (0 : ℝ) ≤ Q j)]
              · norm_num
          _ ≤ B j * (aux_decl_136 c₀ + η) := mul_le_mul_of_nonneg_right (aux_sym_8683 j h_step_39851).1 (by linarith)
          _ ≤ H := by rw [mul_comm]; exact (le_div_iff₀ h_step_51467).1 h_step_43670
      rcases step F σ r K k δ l y (G^[3 * j] g) (Q j) 𝓛 c₀ x (Matrix.of v) A H η hr hs0
          hk hK (fun i => ⟨ρ i, h_step_39170 i, (hρ i).1⟩) hy hl ha hS hA rfl h_step_9445 (((aux_sym_7170 F).2 _).2.2 _ h_step_35702) hbase with
        hE | ⟨h_step_9654, c', A', hS', hA', hs', h_step_52924, h_step_49325⟩
      · exact Or.inl (aux_lem_7501 hE (Nat.pow_le_pow_right (by norm_num) aux_sym_4939))
      refine Or.inr ⟨h_step_9654, c', A', ?_, hA', by omega, fun i => h_step_52924 i _ (h_step_39170 i), ?_⟩
      · rw [show 3 * (j + 1) = 3 + 3 * j by ring, Function.iterate_add_apply]
        exact hS'
      have hN : ((G^[3] (G^[3 * j] g) : ℕ) : ℝ) ≤ M := by exact_mod_cast aux_sym_7114
      have h_step_35130 : (2 : ℝ) ^ G (G^[3 * j] g) * (aux_decl_136 c₀ + η) ≤ 2 ^ M * (H / B j) :=
        mul_le_mul (pow_le_pow_right₀ one_le_two aux_sym_4939) h_step_43670 (by linarith) (by positivity)
      have hmax : max ((2 : ℝ) ^ G (G^[3 * j] g) * (aux_decl_136 c₀ + η)) (H / ((Q j : ℝ) + 1)) ≤
          2 ^ M * (H / B j) + H / ((Q j : ℝ) + 1) :=
        max_le (le_add_of_le_of_nonneg h_step_35130 (div_nonneg h_step_8519 hQ.le))
          (le_add_of_nonneg_left (by positivity))
      have h_step_41221 : 0 ≤ max ((2 : ℝ) ^ G (G^[3 * j] g) * (aux_decl_136 c₀ + η)) (H / ((Q j : ℝ) + 1)) :=
        le_max_of_le_right (div_nonneg h_step_8519 hQ.le)
      calc aux_decl_136 c' + η ≤ aux_decl_136 c₀ + η + (G^[3] (G^[3 * j] g) : ℕ) *
            max (2 ^ G (G^[3 * j] g) * (aux_decl_136 c₀ + η)) (H / ((Q j : ℝ) + 1)) := by linarith
        _ ≤ H / B j + (M : ℝ) * (2 ^ M * (H / B j) + H / ((Q j : ℝ) + 1)) :=
          add_le_add h_step_43670 (mul_le_mul hN hmax h_step_41221 aux_sym_7333.le)
        _ = H * ((1 + M * 2 ^ M) / B j + M / ((Q j : ℝ) + 1)) := by ring
        _ ≤ H * (1 / B (j + 1)) := mul_le_mul_of_nonneg_left (aux_sym_8683 j h_step_39851).2 h_step_8519
        _ = H / B (j + 1) := by ring
  rcases h_step_7688 (card σ) le_rfl with hE | ⟨𝓛, c₀, A, hS, hA, hs, -, h_step_43670⟩
  · exact hE
  · exact (hnone (card σ) hcard.le 𝓛 c₀ A hS hA (by omega) (by linarith)).elim

end aux_sym_5167.AuxNs395
