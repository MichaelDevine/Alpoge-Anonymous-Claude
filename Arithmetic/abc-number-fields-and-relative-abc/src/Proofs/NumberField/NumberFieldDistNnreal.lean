import Proofs.General.AuxLemmas1399
import Proofs.General.CardLe14
import Proofs.General.AuxLemmas1393
import Proofs.General.AuxLemmas77
import Proofs.General.AuxLemmas511

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349

theorem aux_lem_22320 : auxDef_12169 := by
  intro h_step_49001 h_step_28269 h_step_21929 h_step_43229 h_step_28517 A n K hK 𝒜 σ _ _ _ _ Z w a b y y' e e' i i' c c' hF hy hy'
    hi hi' hc
  have hμ := hK.aux_le_lem_9047
  have h_step_15434 := hK.aux_le_lem_2325
  have h_step_35349 : 0 ≤ K.S.aux_sym_79 := Real.sqrt_nonneg _
  have h_step_9945 := hK.aux_le_lem_3550
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.aux_le_lem_2126 (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.aux_le_lem_73 59
    push_cast at h₁
    linarith
  have h_step_4520 : (c : ℝ) * K.μ + c' * K.μ + K.S.aux_sym_5341 < K.S.card := by
    refine hK.card_lt_lem_9 ?_
    calc (c : ℝ) * K.μ + c' * K.μ + K.S.aux_sym_5341 ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have h_step_42354 : c + c' ≤ K.Q ^ 200 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [hK.fld_374]) (by norm_num))
  have aux_sym_8976 := (h_step_28517 K hK).low c y hy.1 (le_trans (Nat.le_add_right c c') h_step_42354)
  have h_step_7295 := (h_step_28517 K hK).low c' y' hy'.1 (le_trans (Nat.le_add_left c' c) h_step_42354)
  have hπ := hK.aux_sym_10912.1
  have lower : ∀ (d : σ × Fin n → ℝ≥0) (x : A.M.F) (f : ℝ) (j m : ℕ), 10 ≤ j → K.aux_sym_8586 Z w d x f j m →
      K.S.AuxNs5071 Z w d x f ((10 : ℕ) * K.π) (m * K.μ) := by
    intro d x f j m hj hx
    refine (h_step_49001 K.S).mono hx.2 le_rfl fun P hP hR => (h_step_21929 K.S P Z w d x f _ hP hR).aux_sym_3679 x f _
      (by simp) ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have hM := h_step_43229 K.S Z w a b y y' e e' _ _ _ hF aux_sym_8976 h_step_7295 (lower a y e i c hi hy)
    (lower b y' e' i' c' hi' hy') h_step_4520
  refine ⟨hM.1.trans (by linarith), hM.2.1.trans (by nlinarith), hM.2.2.1, hM.2.2.2.2,
    (h_step_28269 K.S a b).2.2⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_5167.E.AuxStruct286 (aux_sym_6278 aux_sym_387)
open aux_sym_5167.E (auxDef_263 aux_sym_10349 auxDef_1178)
open aux_sym_4249 aux_sym_4249.AuxNs1028

private theorem aux_lem_12658 {σ : Type} [Fintype σ] (Z : σ → auxDef_263) : aux_sym_10349 Z Z 0 := by
  simp [aux_sym_10349, aux_sym_1256.aux_sym_297]

private theorem aux_lem_3106 {σ τ : Type} [Fintype σ] (φ : (σ → ℤ) → τ → ℤ) (Z : σ → auxDef_263)
    (aux_sym_5944 : ∀ α, aux_sym_1256.Loc (Z α)) (β : τ) : aux_sym_1256.Loc (aux_sym_387 φ Z β) :=
  (aux_sym_1256.Loc.aux_decl_151 aux_sym_5944).comp fun v => φ v β

theorem aux_lem_9506 : auxDef_1165 := by
  intro X _ _ _ σ _ Z pt aux_sym_5944
  obtain ⟨-, -, -, -, h_step_23605, -, -, -, -, h_step_54579, hComp, -, -, -, -, -, -, -, -, -, -, -, -,
      h_step_34248, h_step_47995,
    -, -, -, -, -⟩ := E.AuxStruct286.aux_sym_8572.var
  refine ⟨⟨1, ?_, by simp⟩, ?_, ?_, ?_⟩
  · exact aux_lem_12658 Z
  · rintro φ p δ p' δ' ⟨g, hg, hd⟩ hp hδ
    exact ⟨g, le_trans hg hp, hd.trans hδ⟩
  · rintro φ φ' p δ p' δ' ⟨g, hg, hd⟩ ⟨g', hg', hd'⟩
    refine ⟨g * g', ?_, ?_⟩
    · have h1 : aux_sym_10349 (auxDef_1178 g (auxDef_1178 g' Z)) (auxDef_1178 g (aux_sym_387 φ' Z)) p' :=
        h_step_54579 _ _ _ g (fun α => (aux_sym_5944 α).aux_decl_574 g') (aux_lem_3106 φ' Z aux_sym_5944) hg'
      have h2 : aux_sym_10349 (aux_sym_387 φ' (auxDef_1178 g Z)) (aux_sym_387 φ' (aux_sym_387 φ Z)) p :=
        h_step_23605 (auxDef_1178 g Z) (aux_sym_387 φ Z) p hg fun β v => φ' v β
      rw [hComp, add_comm]
      exact h_step_47995 _ _ _ _ _ h1 h2
    · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
            rw [mul_smul]; exact dist_triangle _ _ _
        _ = dist (g' • pt) pt + dist (g • pt) pt := by rw [_root_.dist_smul]
        _ ≤ δ + δ' := by linarith
  · rintro φ p δ aux_sym_2431 ⟨g, hg, hd⟩
    refine ⟨g, hg, ?_⟩
    calc dist (g • aux_sym_2431) aux_sym_2431 ≤ dist (g • aux_sym_2431) (g • pt) + (dist (g • pt) pt + dist pt aux_sym_2431) :=
          (dist_triangle _ _ _).trans (by gcongr; exact dist_triangle _ _ _)
      _ = dist aux_sym_2431 pt + (dist (g • pt) pt + dist pt aux_sym_2431) := by rw [_root_.dist_smul]
      _ ≤ δ + 2 * dist pt aux_sym_2431 := by rw [dist_comm aux_sym_2431 pt]; linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.aux_sym_1256
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178)

namespace AuxNs3774

private theorem eq_of_nnreal_lem_44 {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) :
    aux_sym_1573 S (aux_sym_3343 a a) 0 = √2 * aux_sym_1573 S a 0 := by
  unfold aux_sym_1573 aux_decl_973
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, aux_sym_3343, aux_decl_156]
  ring

end AuxNs3774

theorem aux_lem_17286 : auxDef_7601 := by
  intro aux_sym_4862 transfer aux_sym_10305 aux_sym_5813 aux_sym_2777 A n K hK 𝒜 σ _ _ _ _ Z z w a y e i c aux_sym_5944 hy hc
  obtain ⟨h_step_16083, hrep⟩ := hy
  obtain ⟨-, -, -, -, -, -, -, h_step_1208, h_step_20003, -, -, -, h_step_31943, -⟩ := aux_sym_5167.E.aux_lem_24737
  choose I hI using aux_sym_5944.1
  obtain ⟨V, I', hdisj, hV⟩ := h_step_1208 (Finset.univ.biUnion I) z
  have h_step_36678 : AuxNs6477 (Sum.elim Z V) (Sum.elim z z) 0 := by
    have h := h_step_20003 Z z 0 0 V (fun _ _ => 0) z (fun _ => 0) (Finset.univ.biUnion I) I' hV hdisj
      (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _))
      (fun α => (hI α).mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem I (Finset.mem_univ α))))
      aux_sym_5944 (fun _ => le_rfl) (by simp [aux_sym_297])
    simpa using h
  have h_step_30044 : ∀ β, Loc (V β) := fun β => h_step_36678.1 (.inr β)
  obtain ⟨g, hoff⟩ := h_step_31943 Z V 0 aux_sym_5944.1 h_step_30044 (by rw [hV.2]; exact aux_sym_5944.2)
  have hQ : c ≤ K.Q ^ 200 := by
    have h_step_14821 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.fld_374]) (by norm_num)
    omega
  have aux_sym_8186 := aux_sym_2777 K hK
  have h_step_11664 : K.AuxNs1457 c (g • y) := (aux_sym_8186.mv g y h_step_16083.1).2.2.1 c h_step_16083
  have ht := transfer K.S y (g • y) (aux_sym_8186.low c y h_step_16083 hQ) (aux_sym_8186.low c (g • y) h_step_11664 hQ)
  refine ⟨g, V, h_step_36678, ⟨?_, ?_⟩, AuxNs3774.eq_of_nnreal_lem_44 K.S a⟩
  · have h := aux_sym_8186.box c c y (g • y) h_step_16083 h_step_11664 (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (aux_sym_4862 K.S).mono ((aux_sym_4862 K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.aux_le_lem_2325, hK.aux_le_lem_9047]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hR' : K.S.AuxNs4076 P V w a (g • y) e (i * K.π) := by
        simpa using (aux_sym_10305 K.S P Z w a y e (i * K.π) hP hR).carry V id w g 0 aux_sym_5944.1 hoff
          ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
      have hb := aux_sym_5813 K.S P Z V w w a a y (g • y) e e (i * K.π) K.S.aux_sym_79 hP aux_sym_5944.1 h_step_30044 hR hR' hd
      exact ⟨hb.1, fun E hE => (hb.2 E hE).trans (by linarith [hK.aux_le_lem_3550])⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

variable {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι]
  {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem aux_eq_lem_1560 (hR : AuxNs2081 K dep τ) (β : aux_sym_788 dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) = (i : ℕ) + 1 ∧
      aux_sym_363 K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.aux_sym_788.aux_sym_73 β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.aux_sym_9259 (G.aux_sym_788.aux_sym_73 β)).2.1
  unfold aux_sym_74 at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

omit [Fintype ι] in
private theorem finset_sum_lem_9 (u : ℤ) (β : aux_sym_788 dep) {i : Fin (K.Q ^ 13 + 1)}
    (h_step_12771 : aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) = (i : ℕ) + 1) (hb : aux_sym_363 K dep τ (β, false) = .inl (β, i))
    (w : aux_sym_6119 K dep → ℤ) :
    aux_sym_3809 K dep τ u w (aux_sym_363 K dep τ (β, false)) =
      (∑ k ∈ Finset.range ((i : ℕ) + 1),
        u ^ ((i : ℕ) + 1 - (k + 1)) * w (aux_decl_713 K dep β (k + 1))) +
        u ^ ((i : ℕ) + 1) * w (.inr (β, false)) := by
  simp only [hb, aux_sym_3809, h_step_12771, le_refl, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl, Finset.sum_range_succ']
  simp only [aux_decl_713, Nat.sub_zero]

section AuxNs2764
variable [DecidableEq ι]

private theorem aux_eq_lem_516 (y : ι → K.C → ℤ) (v : aux_sym_6119 K dep × K.C → ℤ) (x : aux_sym_404 K dep)
    (c : K.C) :
    auxDef_13614 K dep y v (.inl x, c) = v (.inl x, c) := by
  simp [auxDef_13614, finsetSumDef_120]

private theorem aux_lem_11496 (y : ι → K.C → ℤ) (v : aux_sym_6119 K dep × K.C → ℤ)
    (β : aux_sym_788 dep) (c : K.C) :
    auxDef_13614 K dep y v (.inr (β, false), c) =
      v (.inr (β, false), c) + y (G.aux_sym_788.aux_sym_73 β) c * v (.inr (β, true), ∅) := by
  simp [auxDef_13614, finsetSumDef_120]

private theorem aux_eq_lem_11260 (y : ι → K.C → ℤ) (v : aux_sym_6119 K dep × K.C → ℤ)
    (β : aux_sym_788 dep) (c : K.C) :
    auxDef_13614 K dep y v (.inr (β, true), c) = v (.inr (β, true), c) := by
  simp [auxDef_13614, finsetSumDef_120]

private theorem aux_lem_24037 (hR : AuxNs2081 K dep τ) (z : ι → K.C → ℤ)
    (v : aux_sym_6119 K dep × K.C → ℤ) :
    aux_sym_7287 K dep τ z v ∘ Prod.map (aux_sym_363 K dep τ) id =
      auxDef_1630 K dep z (v ∘ Prod.map (aux_sym_363 K dep τ) id) := by
  funext ⟨α, c⟩
  simp only [Function.comp_apply, Prod.map, id, aux_sym_7287, auxDef_1630, finsetSumDef_120, hR.aux_sym_11033.eq_iff]
  rfl

private theorem aux_lem_1250 (hR : AuxNs2081 K dep τ) (u : ℤ) (y : ι → K.C → ℤ)
    (v : aux_sym_6119 K dep × K.C → ℤ) :
    aux_sym_805 (aux_sym_3809 K dep τ u) (auxDef_13614 K dep y v) ∘ Prod.map (aux_sym_363 K dep τ) id =
      auxDef_1630 K dep (fun l I => y l I * u ^ aux_sym_74 K τ l)
        (aux_sym_805 (aux_sym_3809 K dep τ u) v ∘ Prod.map (aux_sym_363 K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    obtain ⟨i, h_step_12771, hb⟩ := aux_eq_lem_1560 hR β
    have hsum : ∀ β' : aux_sym_788 dep, ((β', false) : AuxStruct196 dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, aux_sym_805, auxDef_1630, finsetSumDef_120, hsum]
    rw [finset_sum_lem_9 u β h_step_12771 hb, finset_sum_lem_9 u β h_step_12771 hb]
    simp only [aux_decl_713, aux_eq_lem_516, aux_lem_11496, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, h_step_12771]
    simp only [aux_sym_363, aux_sym_3809]
    ring
  | true =>
    simp only [Function.comp_apply, Prod.map, id, aux_sym_805, auxDef_1630, finsetSumDef_120, aux_sym_363, aux_sym_3809, aux_eq_lem_11260]
    simp

end AuxNs2764

private theorem aux_exists_lem_486 (hR : AuxNs2081 K dep τ) (u : ℤ) (β : aux_sym_788 dep) :
    ∃ f : (aux_sym_404 K dep → ℤ) → ℤ, ∀ v, aux_sym_3809 K dep τ u v (aux_sym_363 K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) * v (.inr (β, false)) := by
  obtain ⟨i, h_step_12771, hb⟩ := aux_eq_lem_1560 hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  rw [finset_sum_lem_9 u β h_step_12771 hb, h_step_12771]
  rfl

theorem aux_lem_21858 : auxDef_13706 := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : AuxNs2081 K dep τ := hR K dep τ hN hS
  exact ⟨aux_lem_24037 h, fun y v x c => aux_eq_lem_516 y v x c, aux_lem_1250 h,
    aux_exists_lem_486 h⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end
