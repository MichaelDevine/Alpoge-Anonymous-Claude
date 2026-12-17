module
public import Proofs.Measure.MeasureGaloisNumberField284
public import Proofs.Galois.GaloisNumberFieldAlgHomLe70
public import Proofs.Measure.MeasureGaloisNumberFieldEq146

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {aux_sym_3147 : κ → ℕ} [∀ α, NeZero (aux_sym_3147 α)] {aux_sym_9753 : ℕ} [NeZero aux_sym_9753]

namespace MeasureGaloisNs123

theorem alg_hom_log_le_lem_9 (hH : expNnrealDef_4 L) (a : ℕ) :
    ∃ cF : ℕ, ∀ (w : AuxNs1686 L) (β : L ≃ₐ[ℚ] L) (s : AuxStruct286) (g : aux_sym_6503), w.AuxNs5751 cF s g s.T →
      (g.β * s.T) ^ cF ≤ s.G → s.e = (s.T ^ a)⁻¹ → s.τ ≤ (s.T ^ (4 * a + 4))⁻¹ → g.β⁻¹ ≤ s.τ →
      ∀ (b : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], AuxNs5949 s.n b → g.AuxNs4445 b → (∀ m μ, b m μ ≤ 1) →
        s.Y ^ s.n * (g.β * s.T) ^ cF ≤ q → (Fintype.card w.D : ℝ) * Real.log q ≤ s.T →
        Nonempty (w.AuxNs3805 s β q b) := by
  obtain ⟨cH, hS⟩ := hH a
  refine ⟨cH + 40, ?_⟩
  intro w β s g hW hG he hτ h_step_37521 b q _ hb h_step_23016 hle aux_sym_903 hq
  have h_step_49552 : 100 ≤ s.T := s.aux_sym_5686
  have aux_sym_9572 : 1 ≤ s.T := by linarith
  have aux_sym_4786 : 0 < s.T := by linarith
  obtain ⟨⟨-, h_step_27655, h_step_54648, hlo, -, -, -, -⟩, h_step_49311, aux_sym_10160⟩ := id hW
  have h_step_10953 : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < s.T) (by omega)).trans_le h_step_54648
  have h_step_45916 : 0 < g.β := by linarith
  have h_step_45884 : 1 < g.β * s.T := by nlinarith
  have h_step_16801 : 0 < g.β * s.T := by linarith
  have h_step_46027 : (g.β * s.T) ^ cH ≤ (g.β * s.T) ^ (cH + 40) := pow_le_pow_right₀ h_step_45884.le (by omega)
  have aux_sym_5665 : s.T ^ cH ≤ s.T ^ (cH + 40) := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_12965 : s.T ^ (cH + 40) ≤ (g.β * s.T) ^ (cH + 40) :=
    pow_le_pow_left₀ aux_sym_4786.le (le_mul_of_one_le_left aux_sym_4786.le h_step_10953.le) _
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by
    have h : 0 < Fintype.card w.D := by
      rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
    exact_mod_cast h
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.fld_2853.aux_sym_2988
  have hc1 : 1 ≤ w.aux_sym_9065 := aux_sym_1538.trans hdc
  have h_step_53920 : (Fintype.card w.D : ℝ) ≤ s.T := hdc.trans ((le_self_pow₀ hc1 (by norm_num)).trans aux_sym_10160)
  have aux_sym_2439 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_step_31768 : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have h_step_7959 : Real.log q ≤ s.T := le_trans (le_mul_of_one_le_left h_step_31768 aux_sym_1538) hq
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := s.ω.S) (f := s.ω.w) (by rw [s.ω.aux_sym_7409]; norm_num)
  have hY : 0 ≤ s.Y := le_trans (by positivity) (s.aux_sym_7862 P hP).2
  have hW' : w.AuxNs5751 cH s g s.T := AuxNs1686.AuxNs5751.aux_lem_21635 w hW aux_sym_9572 (by omega)
  have h_step_9610 : s.Y ^ s.n * (g.β * s.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left h_step_46027 (pow_nonneg hY _)).trans aux_sym_903
  have hq' : (q : ℝ) ≤ Real.exp s.T := (Real.log_le_iff_le_exp aux_sym_2439).1 h_step_7959
  obtain ⟨J⟩ := hS w β s g hW' b q hb h_step_23016 hle h_step_9610 hq'
  have hR : s.T ^ cH ≤ s.G := aux_sym_5665.trans (h_step_12965.trans hG)
  have hB : g.β * s.T ^ cH ≤ s.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ h_step_10953.le (by omega)) aux_sym_5665 (by positivity) (by positivity)
  have aux_sym_7719 : (s.T ^ a)⁻¹ ≤ s.e := he.ge
  obtain ⟨J', -⟩ := AuxNs1686.AuxStruct96.mono w J hR hB aux_sym_7719 hτ aux_sym_7719
  have h_step_6888 : w.AuxStruct101 s.ω := AuxNs1686.AuxNs1736.aux_sym_1790 w h_step_49311
  have hsupp : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < s.lo := by
    intro m μ hμ
    obtain ⟨i, hi, h_step_27829⟩ : ∃ i < g.K, μ ∈ g.aux_sym_2084 i := by
      by_contra aux_sym_8036
      push Not at aux_sym_8036
      exact hμ (h_step_23016.2 m μ aux_sym_8036)
    obtain ⟨h_step_19882, h_step_33373⟩ := h_step_27829
    have hη := g.fld_2681
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_step_33373
      _ ≤ g.β * s.T := by gcongr; exact e2.trans h_step_27655
      _ < (g.β * s.T) ^ (cH + 40) := lt_self_pow₀ h_step_45884 (by omega)
      _ ≤ s.lo := hlo
  have h_step_24901 : 10 * (Fintype.card w.D : ℝ) * s.Y ^ s.n ≤ s.τ * q := by
    have h2 : (g.β * s.T) ^ 2 ≤ (g.β * s.T) ^ (cH + 40) := pow_le_pow_right₀ h_step_45884.le (by omega)
    have h_step_54443 : 10 ≤ g.β * s.T := by nlinarith
    have h_step_42554 : 10 * (Fintype.card w.D : ℝ) * g.β ≤ (g.β * s.T) ^ (cH + 40) := by
      refine le_trans ?_ h2
      calc 10 * (Fintype.card w.D : ℝ) * g.β ≤ 10 * s.T * g.β :=
            mul_le_mul_of_nonneg_right (by linarith) h_step_45916.le
        _ = 10 * (g.β * s.T) := by ring
        _ ≤ (g.β * s.T) * (g.β * s.T) := mul_le_mul_of_nonneg_right h_step_54443 h_step_16801.le
        _ = (g.β * s.T) ^ 2 := by ring
    calc 10 * (Fintype.card w.D : ℝ) * s.Y ^ s.n
        = g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * g.β) * s.Y ^ s.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * s.T) ^ (cH + 40) * s.Y ^ s.n := by gcongr
      _ = g.β⁻¹ * (s.Y ^ s.n * (g.β * s.T) ^ (cH + 40)) := by ring
      _ ≤ s.τ * q := mul_le_mul h_step_37521 aux_sym_903 (by positivity) s.aux_sym_3445.le
  exact ⟨{ toAuxStruct96 := J', aux_sym_1790 := h_step_6888, aux_sym_3831 := hb, le_one := hle, supp := hsupp, «hat» := h_step_24901,
            log_fld_15 := hq }⟩

end MeasureGaloisNs123

namespace AuxNs4346

open Classical in
theorem aux_lem_5180 (hH : expNnrealDef_4 L) (a : ℕ) :
    ∃ aux_sym_2291 : ℕ, ∀ {w : AuxNs1686 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {aux_sym_3147 : κ → ℕ}
      [∀ α, NeZero (aux_sym_3147 α)] {aux_sym_9753 : ℕ} [NeZero aux_sym_9753] (D : aux_sym_7425 w c c₁ k κ aux_sym_3147 aux_sym_9753), aux_sym_2291 ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s s₁ : AuxStruct286, auxDef_11449 D a s → auxDef_6478 s s₁ →
    ∃ (aux_sym_4873 : ∀ α, w.AuxNs3805 s₁ 1 (aux_sym_3147 α) (D.g.nnrealFinsetIndicatorDef_9 (D.iA α) (D.aux_sym_6470 α)))
      (JB : ∀ α, w.AuxNs3805 s D.σ aux_sym_9753 ((D.aux_sym_8806 α).nnrealFinsetIndicatorDef (D.iA α)))
      (h_step_9553 : ∀ α, w.AuxNs3805 s D.σ (aux_sym_3147 α) ((D.aux_sym_8806 α).nnrealFinsetIndicatorDef (D.iA α)))
      (_ : ∀ α, w.AuxNs3532 s (D.M α) (fun τ' => (algHomDef_44 D.σ (D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)) ((D.aux_sym_8806 α).auxDef_13255 (D.iA α)) τ').aux_sym_3831)),
      (∀ α, (aux_sym_4873 α).Y = (D.aux_sym_4873 α).Y) ∧ ∀ α, (JB α).Y = (D.JB α).Y := by
  obtain ⟨cF, hF⟩ := MeasureGaloisNs123.alg_hom_log_le_lem_9 hH a
  refine ⟨cF + 4 * a + 4, ?_⟩
  intro w c c₁ k κ _ _ aux_sym_3147 _ aux_sym_9753 _ D h_step_15598 hk hc s s₁ h_step_45988 h_step_17529
  obtain ⟨hω, hn, hlo, hY, hT, hτ, hG, he, -⟩ := h_step_45988
  obtain ⟨hn₁, hω₁, hT₁, he₁, hτ₁, hG₁, h_step_1110, h_step_1081⟩ := h_step_17529
  obtain ⟨h_step_7130, h_step_38531, ilo, iY, h_step_43384, h_step_27629, h_step_51118, h_step_32908, aux_sym_1889, h_step_51963, h_step_21412, h_step_29237, h_step_43699⟩ := D.fld_2165
  have hc1 : 1 ≤ c := le_trans (Nat.le_add_left 1 _) hc
  have hcF : cF ≤ c₁ := by omega
  have ha4 : 4 * a + 4 ≤ c₁ := by omega
  have aux_sym_10452 : a ≤ c₁ := by omega
  have aux_sym_6142 : k ≠ 0 := by omega
  have aux_sym_1930 : D.sc.n ≠ 0 := by have := D.sc.aux_sym_1418; omega
  have h_step_49552 : (100 : ℝ) ≤ D.sc.T := D.sc.aux_sym_5686
  have aux_sym_4786 : 0 < D.sc.T := by linarith
  obtain ⟨⟨-, -, -, h_step_54648, h_step_54627, -, -, -, -⟩, -, -, h_step_35407⟩ := D.aux_sym_7415
  have h_step_10953 : 1 < D.g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < D.sc.T) (by omega)).trans_le h_step_54648
  have h_step_45916 : 0 < D.g.β := by linarith
  have h_step_22808 : D.g.β ≠ 0 := h_step_45916.ne'
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by
    have h : 0 < Fintype.card w.D := by
      rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
    exact_mod_cast h
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.fld_2853.aux_sym_2988
  have h_step_53920 : (Fintype.card w.D : ℝ) ≤ D.sc.T :=
    hdc.trans ((le_self_pow₀ (aux_sym_1538.trans hdc) (by norm_num)).trans h_step_35407)
  have h_step_45884 : 1 ≤ D.g.β * D.sc.T := by nlinarith
  have h_step_16801 : 0 < D.g.β * D.sc.T := by linarith
  have h_step_54443 : 10 ≤ D.g.β * D.sc.T := by nlinarith
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := D.sc.ω.S) (f := D.sc.ω.w)
    (by rw [D.sc.ω.aux_sym_7409]; norm_num)
  have h_step_40752 : 1 ≤ D.sc.Y :=
    ((one_le_pow₀ h_step_45884).trans h_step_54627).trans ((D.sc.aux_sym_7862 P hP).1.trans (D.sc.aux_sym_7862 P hP).2)
  have h_step_23350 : 0 ≤ D.sc.Y ^ D.sc.n := pow_nonneg (by linarith) _
  have h_step_7056 : 1 ≤ D.aux_sym_5316.T := by linarith [D.aux_sym_5316.aux_sym_5686]
  have h_step_44850 : 0 < D.aux_sym_5316.T := by linarith
  have h_step_17638 : D.sc.T ≤ D.aux_sym_5316.T := by rw [h_step_43384]; exact le_self_pow₀ (by linarith) aux_sym_6142
  have h_step_39721 : 1 ≤ D.g.β * D.aux_sym_5316.T := one_le_mul_of_one_le_of_one_le h_step_10953.le h_step_7056
  have h_step_3586 : D.sc.e ≤ (D.aux_sym_5316.T ^ a)⁻¹ := by
    have h1 : 1 ≤ D.aux_sym_5316.T ^ c₁ := one_le_pow₀ h_step_7056
    calc D.sc.e ≤ D.aux_sym_5316.T ^ c₁ * D.sc.e := le_mul_of_one_le_left D.sc.aux_sym_1729.le h1
      _ ≤ D.aux_sym_5316.e := h_step_51963
      _ = (D.aux_sym_5316.T ^ c₁)⁻¹ := aux_sym_1889
      _ ≤ (D.aux_sym_5316.T ^ a)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ h_step_7056 aux_sym_10452)
  have h_step_20654 : D.sc.G ≤ D.aux_sym_5316.G := by
    have h1 : 1 ≤ D.aux_sym_5316.T ^ c₁ := one_le_pow₀ h_step_7056
    have h_step_41509 : 0 ≤ D.sc.G := by linarith [D.sc.aux_sym_10381]
    exact (le_mul_of_one_le_left h_step_41509 h1).trans h_step_21412
  have h_step_13625 : ∀ α, D.N₀ ≤ D.M α ∧ D.M α ≤ aux_sym_3147 α ∧ aux_sym_3147 α ≤ aux_sym_9753 := by
    intro α
    have h_step_290 := NeZero.ne (aux_sym_3147 α)
    have h_step_40234 := NeZero.ne aux_sym_9753
    have hu : 0 < D.u α := Nat.pos_of_ne_zero fun h => h_step_290 (by rw [D.fld_1219 α, h]; simp)
    have hm0 : 0 < w.m0 := Nat.pos_of_ne_zero fun h => h_step_290 (by rw [D.fld_1219 α, h]; simp)
    have hv₁ : 0 < D.v₁ := Nat.pos_of_ne_zero fun h => h_step_290 (by rw [D.fld_1219 α, h]; simp)
    have hv' : 0 < D.v' α := Nat.pos_of_ne_zero fun h => h_step_40234 (by rw [D.fld_713 α, h]; simp)
    refine ⟨Nat.le_mul_of_pos_right _ hu, ?_, ?_⟩
    · calc D.M α ≤ w.m0 * D.M α := Nat.le_mul_of_pos_left _ hm0
        _ ≤ w.m0 * D.M α * D.v₁ := Nat.le_mul_of_pos_right _ hv₁
        _ = aux_sym_3147 α := by rw [D.fld_1219 α]; simp only [aux_sym_7425.M, aux_sym_7425.N₀]; ring
    · rw [D.fld_713 α]; exact Nat.le_mul_of_pos_right _ hv'
  have h_step_47213 : (Fintype.card w.D : ℝ) * Real.log aux_sym_9753 ≤ D.aux_sym_5316.T := D.log_card_fld_2.trans (D.aux_sym_7790.trans h_step_17638)
  have aux_sym_4200 : k * cF ≤ c * (D.sc.n + 2) :=
    (Nat.mul_le_mul_left k hcF).trans
      ((le_trans (Nat.le_succ _) hc).trans (Nat.le_mul_of_pos_right c (by omega)))
  have h_step_19585 : 2 ≤ c * (D.sc.n + 2) :=
    le_trans (by omega : 2 ≤ 1 * (D.sc.n + 2)) (Nat.mul_le_mul_right _ hc1)
  have h_step_51655 : D.g.β * D.aux_sym_5316.T ≤ (D.g.β * D.sc.T) ^ k := by
    rw [h_step_43384, mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_10953.le aux_sym_6142) (pow_nonneg aux_sym_4786.le _)
  have h_step_38236 : (D.g.β * D.aux_sym_5316.T) ^ cF ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) := by
    calc (D.g.β * D.aux_sym_5316.T) ^ cF ≤ ((D.g.β * D.sc.T) ^ k) ^ cF :=
          pow_le_pow_left₀ (by linarith) h_step_51655 _
      _ = (D.g.β * D.sc.T) ^ (k * cF) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ h_step_45884 aux_sym_4200
  have h_step_42554 : 10 * (Fintype.card w.D : ℝ) * D.g.β ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) := by
    calc 10 * (Fintype.card w.D : ℝ) * D.g.β ≤ 10 * D.sc.T * D.g.β :=
          mul_le_mul_of_nonneg_right (by linarith) h_step_45916.le
      _ = 10 * (D.g.β * D.sc.T) := by ring
      _ ≤ (D.g.β * D.sc.T) * (D.g.β * D.sc.T) := mul_le_mul_of_nonneg_right h_step_54443 h_step_16801.le
      _ = (D.g.β * D.sc.T) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_right₀ h_step_45884 h_step_19585
  have hN₀ : D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) ≤ (D.N₀ : ℝ) := D.fld_2682
  have h_step_34892 : ∀ q : ℕ, D.N₀ ≤ q → q ≤ aux_sym_9753 →
      D.sc.Y ^ D.sc.n * (D.g.β * D.aux_sym_5316.T) ^ cF ≤ q ∧
      10 * (Fintype.card w.D : ℝ) * D.sc.Y ^ D.sc.n ≤ D.aux_sym_5316.τ * q ∧
      (Fintype.card w.D : ℝ) * Real.log q ≤ D.aux_sym_5316.T := by
    intro q h1 h2
    have aux_sym_1386 : D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) ≤ (q : ℝ) :=
      hN₀.trans (by exact_mod_cast h1)
    have hpos : (1 : ℝ) ≤ D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_step_40752) (one_le_pow₀ h_step_45884)
    have aux_sym_2439 : (0 : ℝ) < q := by linarith
    refine ⟨(mul_le_mul_of_nonneg_left h_step_38236 h_step_23350).trans aux_sym_1386, ?_, ?_⟩
    · calc 10 * (Fintype.card w.D : ℝ) * D.sc.Y ^ D.sc.n
          = D.g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * D.g.β) * D.sc.Y ^ D.sc.n := by field_simp
        _ ≤ D.g.β⁻¹ * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) * D.sc.Y ^ D.sc.n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_42554 (inv_nonneg.2 h_step_45916.le)) h_step_23350
        _ = D.g.β⁻¹ * (D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2))) := by ring
        _ ≤ D.aux_sym_5316.τ * q := mul_le_mul h_step_51118 aux_sym_1386 (by linarith) D.aux_sym_5316.aux_sym_3445.le
    · have h_step_40234 : (q : ℝ) ≤ aux_sym_9753 := by exact_mod_cast h2
      exact (mul_le_mul_of_nonneg_left        (Real.log_le_log aux_sym_2439 h_step_40234) (by linarith)).trans h_step_47213
  have h_step_25879 := fun α : κ => h_step_34892 (aux_sym_3147 α) ((h_step_13625 α).1.trans (h_step_13625 α).2.1) (h_step_13625 α).2.2
  have h_step_8734 := fun α : κ => h_step_34892 (D.M α) (h_step_13625 α).1 ((h_step_13625 α).2.1.trans (h_step_13625 α).2.2)
  have h_step_10910 := fun α : κ => h_step_34892 aux_sym_9753 ((h_step_13625 α).1.trans ((h_step_13625 α).2.1.trans (h_step_13625 α).2.2)) le_rfl
  have h_step_46070 : ∀ α, ∃ J' : w.AuxNs3805 s₁ 1 (aux_sym_3147 α) (D.g.nnrealFinsetIndicatorDef_9 (D.iA α) (D.aux_sym_6470 α)), J'.Y = (D.aux_sym_4873 α).Y := by
    intro α
    refine AuxNs1686.AuxNs3805.aux_decl_337 w (D.aux_sym_4873 α) (by rw [hω₁, hω, h_step_7130, D.ω₁]) (by rw [hn₁, D.n₁])
      (by rw [h_step_1110, hlo, ilo, D.lo₁]) (by rw [h_step_1081, hY, iY, D.Y₁]) (by rw [D.T₁, hT₁, hT]; exact h_step_17638)
      (by rw [D.e₁, he₁, he]; exact h_step_3586) (by rw [D.G₁, hG₁, hG]; exact h_step_20654)
      (by rw [hτ₁, hτ, D.τ₁]; exact h_step_27629) ?_
    rw [h_step_1081, hY, iY, hn₁, hτ₁, hτ, pow_one]
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ h_step_40752 aux_sym_1930) (by positivity)).trans (h_step_25879 α).2.1
  have hJB : ∀ α, ∃ J' : w.AuxNs3805 s D.σ aux_sym_9753 ((D.aux_sym_8806 α).nnrealFinsetIndicatorDef (D.iA α)), J'.Y = (D.JB α).Y := by
    intro α
    refine AuxNs1686.AuxNs3805.aux_decl_337 w (D.JB α) (by rw [hω, h_step_7130]) (by rw [hn, h_step_38531]) (by rw [hlo, ilo])
      (by rw [hY, iY]) (by rw [hT]; exact h_step_17638) (by rw [he]; exact h_step_3586) (by rw [hG]; exact h_step_20654)
      (by rw [hτ]; exact h_step_27629) ?_
    rw [hY, iY, hn, h_step_38531, hτ]
    exact (h_step_10910 α).2.1
  choose aux_sym_4873 h_step_46070 using h_step_46070
  choose JB hJB using hJB
  have hWs : w.AuxNs5751 cF s D.g s.T := by
    obtain ⟨-, h_step_10636⟩ := h_step_43699
    have h := AuxNs1686.AuxNs5751.aux_lem_21635 w h_step_10636 h_step_7056 hcF
    simpa only [AuxNs1686.AuxNs5751, aux_sym_4585, hω, hlo, hY, hT] using h
  have h_step_22058 : (D.g.β * s.T) ^ cF ≤ s.G := by
    rw [hT, hG]; exact (pow_le_pow_right₀ h_step_39721 hcF).trans h_step_29237
  have aux_sym_2136 : s.e = (s.T ^ a)⁻¹ := by rw [hT]; exact he
  have h_step_52148 : s.τ ≤ (s.T ^ (4 * a + 4))⁻¹ := by
    rw [hτ, hT]; exact h_step_32908.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h_step_7056 ha4))
  have h_step_21507 : D.g.β⁻¹ ≤ s.τ := by rw [hτ]; exact h_step_51118
  have h_step_47289 : ∀ α, D.iA α ≤ D.g.K := fun α => (D.tiles α).2.1.trans (D.tiles α).2.2
  have h_step_7229 : ∀ α, Nonempty (w.AuxNs3805 s D.σ (aux_sym_3147 α) ((D.aux_sym_8806 α).nnrealFinsetIndicatorDef (D.iA α))) := by
    intro α
    refine hF w D.σ s D.g hWs h_step_22058 aux_sym_2136 h_step_52148 h_step_21507 _ (aux_sym_3147 α) (by rw [hn, h_step_38531]; exact (D.JB α).aux_sym_3831) ?_
      (D.JB α).le_one (by rw [hY, iY, hn, h_step_38531, hT]; exact (h_step_25879 α).1) (by rw [hT]; exact (h_step_25879 α).2.2)
    rw [← aux_sym_9833.AuxStruct14.aux_eq_lem_8015 (D.aux_sym_8806 α) (h_step_47289 α)]
    exact aux_sym_9833.AuxNs38.aux_lem_25197 _
  have h_step_97 : ∀ α τ', Nonempty (w.AuxNs3805 s τ' (D.M α)
      ((algHomDef_44 D.σ (D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)) ((D.aux_sym_8806 α).auxDef_13255 (D.iA α)) τ').aux_sym_3831)) := by
    intro α τ'
    have h_step_35699 : ∀ i, (D.aux_sym_8806 α).aux_sym_8131 i ≤ D.sc.n := fun i =>
      (Nat.sub_le _ _).trans (((D.aux_sym_8806 α).anti (Nat.zero_le i)).trans (D.fld_350 α))
    have hf : ∀ i, (algHomDef_44 D.σ (D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)) ((D.aux_sym_8806 α).auxDef_13255 (D.iA α)) τ').f i ≤
        s.n := by
      intro i
      rw [hn, h_step_38531]
      have := h_step_35699 i
      simp only [algHomDef_44, aux_sym_6503.aux_sym_4361, AuxStruct14.auxDef_13255]
      split_ifs <;> omega
    refine hF w τ' s D.g hWs h_step_22058 aux_sym_2136 h_step_52148 h_step_21507 _ (D.M α) (aux_sym_9833.AuxNs38.aux_lem_32991 _ hf)
      (aux_sym_9833.AuxNs38.aux_lem_25197 _) (aux_sym_9833.AuxNs38.aux_le_lem_2961 _)
      (by rw [hY, iY, hn, h_step_38531, hT]; exact (h_step_8734 α).1) (by rw [hT]; exact (h_step_8734 α).2.2)
  exact ⟨aux_sym_4873, JB, fun α => (h_step_7229 α).some, fun α τ' => (h_step_97 α τ').some, h_step_46070, hJB⟩

end AuxNs4346
end aux_sym_9833.Field.AuxNs305
