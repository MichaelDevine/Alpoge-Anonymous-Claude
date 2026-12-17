import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3
import Proofs.General.AuxLemmas77

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 aux_sym_7135 AuxNs163)

namespace AuxNs801

variable {A : AuxStruct6} {n : ℕ} {K : aux_sym_190 A n}

theorem aux_le_lem_1237 (hK : K.AuxNs2514) :
    √(4 * (K.k * K.ρ₀) * K.S.η) ≤ K.k * K.aux_sym_5656 60 / 3 ∧
      √(2 * K.k * (n * K.S.κ)) ≤ K.k * K.aux_sym_5656 60 / 3 := by
  obtain ⟨h_step_39428, -⟩ := hK.nodes
  obtain ⟨h_step_23285, h_step_44265, -, h_step_10896⟩ := hK.aux_sym_5339
  have hQ := hK.aux_le_lem_3416
  have h_step_26907 := hK.aux_lt_lem_883 60
  have h_step_35526 : (K.Q : ℝ) ^ 122 ≤ K.k := by exact_mod_cast h_step_39428
  have aux_sym_6640 : (1 : ℝ) ≤ K.k := (hK.aux_le_lem_73 122).trans h_step_35526
  have he := hK.aux_lt_lem_457 60
  have h_step_22640 : (0 : ℝ) ≤ K.ρ₀ := Nat.cast_nonneg _
  have hsq : (36 : ℝ) * K.ρ₀ ≤ K.aux_sym_5656 60 ^ 2 := by
    have aux_sym_10106 := Real.sq_sqrt h_step_22640
    nlinarith [Real.sqrt_nonneg (K.ρ₀ : ℝ)]
  have hη := K.S.fld_2681
  have h_step_21851 := hK.aux_le_lem_2487
  have h_step_1651 : 0 ≤ K.k * K.aux_sym_5656 60 / 3 := by positivity
  refine ⟨Real.sqrt_le_iff.2 ⟨h_step_1651, ?_⟩, Real.sqrt_le_iff.2 ⟨h_step_1651, ?_⟩⟩
  · have h1 : 4 * (K.k * K.ρ₀) * K.S.η ≤ 4 * (K.k * K.ρ₀) := by
      have : 0 ≤ 4 * ((K.k : ℝ) * K.ρ₀) := by positivity
      nlinarith
    have h2 : 4 * ((K.k : ℝ) * K.ρ₀) ≤ 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) := by
      have : (K.k : ℝ) ≤ (K.k : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h3 : 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) ≤ (K.k * K.aux_sym_5656 60 / 3) ^ 2 := by
      have : (0 : ℝ) ≤ (K.k : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  ·
    have aux_sym_6910 : K.lam = (K.Q : ℝ) ^ 60 * K.aux_sym_5656 60 := by
      rw [hK.aux_eq_lem_9808 (a := 60) (i := 0) (j := 60) rfl, aux_sym_190.AuxNs2514.aux_eq_lem_16061]
    have hnk := hK.aux_le_lem_1047
    rw [aux_sym_6910] at hnk
    have h_step_31995 : (K.Q : ℝ) ^ 122 = (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 := by ring
    have h_step_21208 : 18 * (2 / 5 * (K.Q : ℝ)) ≤ (K.Q : ℝ) ^ 2 := by nlinarith
    have aux_sym_2947 : 0 ≤ ((K.Q : ℝ) ^ 60 * K.aux_sym_5656 60) ^ 2 := sq_nonneg _
    have key : 18 * (n * K.S.κ) ≤ K.k * K.aux_sym_5656 60 ^ 2 := by
      calc 18 * (n * K.S.κ) ≤ 18 * (2 / 5 * K.Q * ((K.Q : ℝ) ^ 60 * K.aux_sym_5656 60) ^ 2) := by linarith
        _ = 18 * (2 / 5 * (K.Q : ℝ)) * ((K.Q : ℝ) ^ 60) ^ 2 * K.aux_sym_5656 60 ^ 2 := by ring
        _ ≤ (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 * K.aux_sym_5656 60 ^ 2 := by
          gcongr
        _ = (K.Q : ℝ) ^ 122 * K.aux_sym_5656 60 ^ 2 := by rw [h_step_31995]
        _ ≤ K.k * K.aux_sym_5656 60 ^ 2 := by gcongr
    have aux_sym_6142 : (0 : ℝ) ≤ K.k := by positivity
    calc 2 * K.k * (n * K.S.κ) = K.k * (18 * (n * K.S.κ)) / 9 := by ring
      _ ≤ K.k * (K.k * K.aux_sym_5656 60 ^ 2) / 9 := by gcongr
      _ = (K.k * K.aux_sym_5656 60 / 3) ^ 2 := by ring

theorem aux_le_lem_9341 (hK : K.AuxNs2514) :
    4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η + 2 * K.k * (5 * K.J) ≤ K.μ := by
  obtain ⟨-, h_step_34656, -, -, -, -, -, h_step_16697⟩ := hK.nodes
  have h_step_24421 : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ K.ρ := by exact_mod_cast h_step_34656
  push_cast at h_step_24421
  have hη := K.S.fld_2681
  have h_step_21851 := hK.aux_le_lem_2487
  have hD := hK.aux_lt_lem_780
  have h_step_12722 := hK.low.2.2.1
  have h_step_15434 := hK.aux_sym_5341.2.2
  have h_step_45969 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
    simpa using hK.aux_le_lem_2126 (i := 0) (j := 20) (by norm_num)
  have h_step_22640 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have hμ := hK.aux_le_lem_9047
  have hk : (K.k : ℝ) ≤ K.k * K.ρ₀ := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨h_step_23285, h_step_44265, -⟩ := hK.aux_sym_5339
      exact_mod_cast le_trans h_step_44265 (le_trans (Nat.le_mul_of_pos_left _ (hK.aux_le_lem_971 45)) h_step_23285)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  have h_step_42903 : 100 * (K.ρ * K.D₀) ≤ K.S.η * K.μ :=
    (mul_le_mul_of_nonneg_right h_step_45969 (mul_nonneg h_step_22640 hD.le)).trans h_step_15434
  have h_step_38295 : K.S.η * K.μ ≤ K.μ := mul_le_of_le_one_left hμ h_step_21851
  have h1 : 4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η ≤ K.μ / 2 := by
    rw [div_le_iff₀ hη]
    nlinarith
  have h2 : 2 * K.k * (5 * K.J) ≤ K.μ / 2 := by
    have : (K.k : ℝ) * K.J ≤ K.ρ * K.D₀ := by
      have aux_sym_5952 := hK.aux_lt_lem_956
      nlinarith
    nlinarith
  linarith

end AuxNs801

open AuxNs801 in
theorem aux_lem_3760 : auxDef_10879 := by
  intro aux_sym_1167 _ aux_sym_8187 fibre A n K hK 𝒜 σ _ _ _ _ Z w w' α γ a y N g φ hloc aux_sym_8036 aux_sym_5033 hinj h_step_41110 h_step_10209
    hrep hframe h_step_27897
  obtain ⟨hfin, aux_sym_9320, h_step_12033⟩ := h_step_10209
  obtain ⟨h_step_39428, h_step_34656, h_step_19852, h_step_15087, -, h_step_4059, h_step_12346, h_step_16697⟩ := hK.nodes
  have aux_sym_6640 : 1 ≤ K.k := le_trans (hK.aux_le_lem_971 122) h_step_39428
  have h_step_11302 : ∀ v, A.D (g v • y) = A.D y := fun v => A.aux_eq_lem_5493 (g v) hfin
  obtain ⟨C⟩ := K.S.aux_sym_8186.aux_sym_5632.aux_sym_7923 K.k K.ρ₀ K.k N (fun v => g v • y) hinj h_step_41110 aux_sym_6640
    fun v => ⟨hfin.aux_sym_192 (g v), AuxNs2793.aux_lem_1490 aux_sym_9320 (g v)⟩
  have hsum : ∑ v, A.D (g v • y) = K.k * A.D y := by simp [h_step_11302]
  refine ⟨C, hsum, fun s hs hsN => ?_⟩
  have aux_sym_5952 := hK.aux_le_lem_4201
  have h_step_19176 := hK.aux_lt_lem_780
  have h_step_12722 := hK.low.2.2.1
  have h_step_36804 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hK.aux_le_lem_9556
  have h_step_24421 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast h_step_34656
  have h_step_5988 : (0 : ℝ) ≤ K.k * K.ρ₀ := by positivity
  have h_step_1514 : (K.k : ℝ) * A.D y ≤ K.D₀ :=
    (mul_le_mul_of_nonneg_left h_step_12033 (Nat.cast_nonneg _)).trans h_step_19852
  have h_step_20060 : (K.k : ℝ) ≤ K.J := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨h_step_23285, h_step_44265, -⟩ := hK.aux_sym_5339
      exact_mod_cast le_trans h_step_44265 (le_trans (Nat.le_mul_of_pos_left _ (hK.aux_le_lem_971 45)) h_step_23285)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨hf, hl, hd⟩ := K.S.aux_sym_8186.aux_sym_5632.height C s hsN
    refine ⟨hf, hl.mono (h_step_34656.trans (Nat.le_mul_of_pos_left _ two_pos)), hd.trans ?_⟩
    rw [hsum]
    have h1 : 4 * ((K.k : ℝ) * K.ρ₀) ^ 2 * aux_sym_2211 s ≤ 12 * (K.ρ : ℝ) ^ 2 * K.J := by
      have hsq : ((K.k : ℝ) * K.ρ₀) ^ 2 ≤ (K.ρ : ℝ) ^ 2 := pow_le_pow_left₀ h_step_5988 h_step_24421 2
      nlinarith [sq_nonneg ((K.k : ℝ) * K.ρ₀)]
    have h2 : 2 * ((K.k : ℝ) * K.ρ₀) * aux_sym_9469 A.F ≤ 2 * K.ρ * K.J := by
      have := hK.field.1
      nlinarith
    have h_step_19899 : (K.ρ : ℝ) ≤ (K.ρ : ℝ) ^ 2 := by nlinarith
    have h_step_35628 : (0 : ℝ) ≤ K.J := by linarith
    have h3 : 2 * (K.ρ : ℝ) * K.J ≤ 2 * (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right h_step_19899 h_step_35628]
    have h4 : K.J ≤ (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right (h_step_36804.trans h_step_19899) h_step_35628]
    push_cast
    linarith
  ·
    have e : ((100 : ℕ) : ℝ) * K.π - K.π = (99 : ℕ) * K.π := by push_cast; ring
    have aux_sym_3246 : K.S.AuxNs6603 ((1 : ℕ) * K.μ) fun P => AuxNs6901 P w' ∧ ∀ v, K.S.AuxNs4076 P Z
        (auxDef_653 (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.AuxStruct4)) w') a (g v • y) (K.aux_sym_5656 60)
          ((99 : ℕ) * K.π) :=
      (aux_sym_1167 K.S).mono hrep.2 le_rfl fun P hP hR => ⟨hframe P, fun v => by
        simpa only [e] using (aux_sym_8187 K.S P Z w a y _ _ hP hR).carry Z (φ v) _ (g v) K.π hloc
          (h_step_27897 v).1 (h_step_27897 v).2⟩
    have h_step_36169 : Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
      rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h
      · rfl
      · exact absurd h aux_sym_8036
      · exact absurd h.symm aux_sym_8036
      · rfl
    have h_step_42243 : ∑ _β : Unit, (aux_sym_127 n K.S.κ (fun j => a (α, j)) - aux_sym_127 n K.S.κ fun j => a (γ, j)) ≤
        n * K.S.κ := by
      simpa using (aux_sym_5167.E.AuxNs430.aux_lem_6092.2.2.2.2.2.2.2.2 n K.S.κ _ _ K.S.fld_2906 aux_sym_5033).2
    have hX : ∑ v, A.D (g v • y) + aux_sym_10964 K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      rw [hsum]
      linarith
    have hT : aux_sym_2211 s + K.k + 1 ≤ 5 * K.J := by linarith
    have h_step_30158 := fibre K.S Z w' a (fun _ : Unit => α) (fun _ => γ) C s (K.aux_sym_5656 60) ((99 : ℕ) * K.π)
      ((1 : ℕ) * K.μ) (2 * K.D₀) (5 * K.J) (n * K.S.κ) h_step_36169 (fun _ => aux_sym_5033) h_step_42243 hsN h_step_15087 hX hT
      aux_sym_3246
    obtain ⟨hη₁, hη₂⟩ := aux_le_lem_1237 hK
    have hm := aux_le_lem_9341 hK
    refine (aux_sym_1167 K.S).mono h_step_30158 ?_ fun P _ hR => ⟨hR.1, fun E hE => (hR.2 E hE).trans ?_⟩
    · push_cast
      linarith
    · have : (0 : ℝ) ≤ K.k * K.aux_sym_5656 60 := mul_nonneg (Nat.cast_nonneg _) (hK.aux_lt_lem_457 60).le
      linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
