module
public import Proofs.Measure.MeasureGaloisNumberField339
public import Proofs.Measure.MeasureGaloisNumberField263
public import Proofs.Measure.MeasureFilterNnrealLe7
public import Proofs.Measure.MeasurableMeasureIntegrableEq41
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureGaloisNumberField309

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs896.MeasureGaloisNs109
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eq_zero_of_finset_lem_20 (w : AuxNs1686 L) {ι : Type} (s : Finset ι) (x : ι → w.W.M.F)
    (hx : ∀ i ∈ s, (x i).aux_sym_181 = 0) : (aux_sym_4518 s x).aux_sym_181 = 0 := by
  unfold aux_sym_4518
  have h0 : (0 : w.W.M.F).aux_sym_181 = 0 := (Ext.IsRat.aux_sym_256 : w.IsRat 0 0 0).mean
  have key : ∀ l : List ι, (∀ i ∈ l, (x i).aux_sym_181 = 0) → ((l.map x).foldr (· ⊞₂ ·) 0).aux_sym_181 = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro hl
      simp only [List.map_cons, List.foldr_cons]
      rw [aux_sym_6440.aux_eq_lem_2289, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hx i (Finset.mem_toList.1 hi)

theorem aux_lem_28580 (w : AuxNs1686 L) {R B e : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.aux_sym_49 (0 : w.W.M.F) R B e :=
  ⟨0, (Ext.IsRat.aux_sym_256 : w.IsRat 0 0 0).mono hR hB, by simpa using he⟩

theorem of_finset_card_lem_3 (w : AuxNs1686 L) {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (x : ι → w.W.M.F) (ω : AuxNs26) (hω : w.AuxStruct101 ω) {X β R₀ B₀ e₀ : ℝ} (hX : 100 ≤ X) (hβ : 1 ≤ β)
    (hR₀ : 1 ≤ R₀) (h_step_31510 : R₀ ≤ X) (hNX : (N : ℝ) ≤ X) (h_step_17414 : (Fintype.card w.D : ℝ) ≤ X)
    (h_step_31711 : w.aux_sym_9065 ≤ X) (he₀ : 0 < e₀) (h_step_14258 : e₀ ≤ 1) (h_step_19872 : e₀⁻¹ ≤ X) (hB₀ : 0 ≤ B₀)
    (h_step_47435 : B₀ ≤ β * X ^ 8) (hΛ : β * X ^ 20 ≤ ω.Λ) (hx0 : ∀ i ∈ s, (x i).aux_sym_181 = 0)
    (hx : ∀ i ∈ s, w.aux_sym_49 (x i) R₀ B₀ e₀) :
    w.aux_sym_49 (aux_sym_4518 s x) (X ^ 3) (β * X ^ 10) (20 * N * e₀) := by
  have h_step_54353 : 0 ≤ X := by linarith
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hc1 : 1 ≤ w.aux_sym_9065 := aux_sym_1538.trans w.card_le_lem_138
  have hc0 : 0 ≤ w.aux_sym_9065 := by linarith
  set S : ℝ := N * (R₀ + 2) with h_step_38171
  have hS0 : 0 ≤ S := by positivity
  have hS : S ≤ 2 * X ^ 2 := by
    have : S ≤ X * (X + 2) := mul_le_mul hNX (by linarith) (by linarith) h_step_54353
    nlinarith [mul_nonneg h_step_54353 (show 0 ≤ X - 2 by linarith)]
  have aux_sym_2439 : 0 ≤ 2 * S / e₀ := by positivity
  have hq : 2 * S / e₀ ≤ X ^ 4 := by
    rw [div_eq_mul_inv]
    have : 2 * S * e₀⁻¹ ≤ (4 * X ^ 2) * X := mul_le_mul (by linarith) h_step_19872 (by positivity) (by positivity)
    have h3 : 0 ≤ X ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ X by linarith) h3]
  have h_step_48459 : Real.log (2 * S / e₀) ≤ X ^ 4 := (Real.log_le_self aux_sym_2439).trans hq
  have aux_sym_8200 : w.aux_sym_9065 * N * S ≤ X * X * (2 * X ^ 2) :=
    mul_le_mul (mul_le_mul h_step_31711 hNX aux_sym_6804 h_step_54353) hS hS0 (by positivity)
  have h_step_12338 : w.aux_sym_9065 * N * S * Real.log (2 * S / e₀) ≤ X * X * (2 * X ^ 2) * X ^ 4 :=
    (mul_le_mul_of_nonneg_left h_step_48459 (by positivity)).trans
      (mul_le_mul_of_nonneg_right aux_sym_8200 (by positivity))
  have hNB : (N : ℝ) * B₀ ≤ X * (β * X ^ 8) := mul_le_mul hNX h_step_47435 hB₀ h_step_54353
  have h_step_15383 : X ^ 8 ≤ X ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_46079 : X ^ 9 ≤ β * X ^ 9 := le_mul_of_one_le_left (by positivity) hβ
  have h_step_23513 : N * B₀ + w.aux_sym_9065 * N * S * Real.log (2 * S / e₀) ≤ β * X ^ 10 := by
    have e1 : X * (β * X ^ 8) = β * X ^ 9 := by ring
    have e2 : X * X * (2 * X ^ 2) * X ^ 4 = 2 * X ^ 8 := by ring
    have aux_sym_7858 : β * X ^ 10 = X * (β * X ^ 9) := by ring
    rw [aux_sym_7858]
    rw [e1] at hNB
    rw [e2] at h_step_12338
    have hp : 0 ≤ β * X ^ 9 := by positivity
    have aux_sym_5336 := mul_le_mul_of_nonneg_right (show (99 : ℝ) ≤ X - 1 by linarith) hp
    have aux_sym_5555 : 2 * X ^ 8 ≤ 99 * (β * X ^ 9) := by linarith
    nlinarith
  have hS2 : 2 * S ≤ X ^ 3 := by
    have h2 : 0 ≤ X ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ X by linarith) h2]
  have aux_sym_4271 : (N : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ aux_sym_6804 hNX 3
  have h_step_17156 : (16 : ℝ) ≤ X ^ 4 := by
    have := le_self_pow₀ (show (1 : ℝ) ≤ X by linarith) (show 4 ≠ 0 by norm_num)
    linarith
  have h_step_46660 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B₀ + w.aux_sym_9065 * N * S * Real.log (2 * S / e₀))) /
      1 ^ 3 ≤ ω.Λ := by
    rw [one_pow, div_one]
    have a1 : 8 * S * N ^ 3 * (N * B₀ + w.aux_sym_9065 * N * S * Real.log (2 * S / e₀)) ≤
        8 * S * N ^ 3 * (β * X ^ 10) := mul_le_mul_of_nonneg_left h_step_23513 (by positivity)
    have a2 : 8 * S * N ^ 3 * (β * X ^ 10) ≤ 8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10) := by
      have : 8 * S * (N : ℝ) ^ 3 ≤ 8 * (2 * X ^ 2) * X ^ 3 :=
        mul_le_mul (by linarith) aux_sym_4271 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have a3 : (Fintype.card w.D : ℝ) * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) ≤
        X * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) := mul_le_mul_of_nonneg_right h_step_17414 (by positivity)
    have aux_sym_6438 : X * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) ≤ β * X ^ 20 := by
      have aux_sym_755 : X * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) = β * (16 * X ^ 16) := by ring
      have aux_sym_6595 : β * X ^ 20 = β * (X ^ 4 * X ^ 16) := by ring
      rw [aux_sym_755, aux_sym_6595]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_17156 (by positivity)) (by linarith)
    calc _ ≤ (Fintype.card w.D : ℝ) * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) :=
          mul_le_mul_of_nonneg_left (a1.trans a2) (by positivity)
      _ ≤ _ := a3.trans aux_sym_6438
      _ ≤ _ := hΛ
  obtain ⟨h, -⟩ := w.dist_log_le_of_nnreal_lem_2 s hs hN x (fun _ => 1) ω hω hx0 hx (fun _ _ => le_rfl) hR₀ hB₀ he₀ h_step_14258
    one_pos h_step_38171 h_step_46660
  simp only [one_smul] at h
  exact AuxNs1686.aux_sym_49.mono w h hS2 h_step_23513 le_rfl

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs896.MeasureGaloisNs109

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs896
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_finset_eq_zero_lem_4 (cH c₂ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AuxNs1686 L) (sc sc₂ : AuxStruct286) (g : aux_sym_6503) (cF : ℕ)
    {ι : Type} [Fintype ι] (x : ι → (L ≃ₐ[ℚ] L) → w.W.M.F), w.AuxNs3444 c sc g → auxDef_13731 w sc sc₂ g c₂ cF →
    (Fintype.card ι : ℝ) ≤ sc.T ^ 4 →
    (∀ i τ', x i τ' = 0 ∨ (AuxNs3846 (x i τ') ∧
      w.aux_sym_49 (x i τ') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) (sc₂.T ^ (c₂ + 10))⁻¹)) →
    w.aux_sym_49 (aux_sym_4518 Finset.univ fun i => aux_sym_4518 Finset.univ fun τ' => x i τ') (sc.T ^ c) (g.β * sc.T ^ c)
      (sc.T ^ 20)⁻¹ := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 30 * cH + 30 * c₂ + 301 := ⟨_, rfl⟩
  refine ⟨60 * M, fun c hc w sc sc₂ g cF ι _ x hR hI hcard hx => ?_⟩
  set T : ℝ := sc.T with h_step_53689
  have hT : 100 ≤ T := sc.aux_sym_5686
  have aux_sym_9572 : 1 ≤ T := by linarith
  have aux_sym_4786 : 0 < T := by linarith
  have hc1 : 1 ≤ c := by omega
  have aux_sym_10464 : sc₂.T = T ^ 30 := hI.1.2.2.2.2
  have h_step_54648 : T ^ c ≤ g.β := hR.2.1.2.2.1
  have hβ : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_54648
  have h_step_24673 : (g.β * T) ^ c ≤ sc.ω.Λ := hR.2.1.2.2.2.2.1
  have hω : w.AuxStruct101 sc.ω := AuxNs1686.AuxNs1736.aux_sym_1790 w hR.2.2.1
  have h_step_49661 : w.aux_sym_9065 ^ 10 ≤ T := hR.2.2.2
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have h_step_21150 : 1 ≤ w.aux_sym_9065 := aux_sym_1538.trans w.card_le_lem_138
  have h_step_14040 : w.aux_sym_9065 ≤ T := (le_self_pow₀ h_step_21150 (by norm_num)).trans h_step_49661
  have h_step_53920 : (Fintype.card w.D : ℝ) ≤ T := w.card_le_lem_138.trans h_step_14040
  have h_step_34892 : ∀ k ≤ c, g.β * T ^ k ≤ sc.ω.Λ := by
    intro k hk
    have p1 : T ^ k ≤ T ^ c := pow_le_pow_right₀ aux_sym_9572 hk
    have p2 : g.β ≤ g.β ^ c := le_self_pow₀ hβ (by omega)
    calc g.β * T ^ k ≤ g.β ^ c * T ^ c := mul_le_mul p2 p1 (by positivity) (by positivity)
      _ = (g.β * T) ^ c := (mul_pow _ _ _).symm
      _ ≤ _ := h_step_24673
  obtain ⟨X₁, h_step_9691⟩ : ∃ X : ℝ, X = T ^ M := ⟨_, rfl⟩
  have h_step_29296 : T ≤ X₁ := by rw [h_step_9691]; exact le_self_pow₀ aux_sym_9572 (by omega)
  have hX₁ : 100 ≤ X₁ := hT.trans h_step_29296
  have h_step_40097 : ∀ k ≤ M, T ^ k ≤ X₁ := fun k hk => h_step_9691 ▸ pow_le_pow_right₀ aux_sym_9572 hk
  have h_step_50758 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [w.finrank_card_eq_lem, ← IsGalois.card_aut_eq_finrank ℚ L, Nat.card_eq_fintype_card]
  obtain ⟨N₁, hN₁⟩ : ∃ N : ℕ, N = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  have h_step_21533 : (N₁ : ℝ) ≤ T := by rw [hN₁, h_step_50758]; exact h_step_53920
  have h_step_37601 : 1 ≤ N₁ := by rw [hN₁]; exact Fintype.card_pos
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 30 * (c₂ + 10) := ⟨_, rfl⟩
  have h_step_13877 : (sc₂.T ^ (c₂ + 10))⁻¹ = (T ^ K)⁻¹ := by rw [aux_sym_10464, ← pow_mul, hK]
  have hTK : (1 : ℝ) ≤ T ^ K := one_le_pow₀ aux_sym_9572
  have he₀ : 0 < (sc₂.T ^ (c₂ + 10))⁻¹ := by rw [h_step_13877]; positivity
  have h_step_14258 : (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 1 := by rw [h_step_13877]; exact inv_le_one_of_one_le₀ hTK
  have h_step_19872 : ((sc₂.T ^ (c₂ + 10))⁻¹)⁻¹ ≤ X₁ := by rw [h_step_13877, inv_inv]; exact h_step_40097 K (by omega)
  have h_step_50070 : sc₂.T ^ cH = T ^ (30 * cH) := by rw [aux_sym_10464, ← pow_mul]
  have hR₀ : 1 ≤ sc₂.T ^ cH := by rw [h_step_50070]; exact one_le_pow₀ aux_sym_9572
  have h_step_31510 : sc₂.T ^ cH ≤ X₁ := by rw [h_step_50070]; exact h_step_40097 _ (by omega)
  have h_step_47435 : g.β * sc₂.T ^ cH ≤ g.β * X₁ ^ 8 :=
    mul_le_mul_of_nonneg_left (h_step_31510.trans (le_self_pow₀ (by linarith) (by norm_num))) (by linarith)
  have h_step_23900 : g.β * X₁ ^ 20 ≤ sc.ω.Λ := by rw [h_step_9691, ← pow_mul]; exact h_step_34892 _ (by omega)
  have h_step_28943 : 0 ≤ g.β * sc₂.T ^ cH := mul_nonneg (by linarith) (by linarith)
  have aux_sym_7472 : ∀ i, w.aux_sym_49 (aux_sym_4518 Finset.univ fun τ' => x i τ') (X₁ ^ 3) (g.β * X₁ ^ 10)
      (20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹) ∧ (aux_sym_4518 Finset.univ fun τ' => x i τ').aux_sym_181 = 0 := by
    intro i
    have hm : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), (x i τ').aux_sym_181 = 0 := by
      intro τ' _
      rcases hx i τ' with h0 | ⟨hN, -⟩
      · rw [h0]; exact (Ext.IsRat.aux_sym_256 : w.IsRat 0 0 0).mean
      · exact aux_eq_zero_lem_1856 hN
    have ha : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
        w.aux_sym_49 (x i τ') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) (sc₂.T ^ (c₂ + 10))⁻¹ := by
      intro τ' _
      rcases hx i τ' with h0 | ⟨-, h⟩
      · rw [h0]; exact MeasureGaloisNs109.aux_lem_28580 w (by linarith) h_step_28943 he₀.le
      · exact h
    exact ⟨MeasureGaloisNs109.of_finset_card_lem_3 w Finset.univ (N := N₁) (Finset.card_univ.trans hN₁.symm).le h_step_37601 (fun τ' => x i τ') sc.ω hω
      hX₁ hβ hR₀ h_step_31510 (h_step_21533.trans h_step_29296) (h_step_53920.trans h_step_29296) (h_step_14040.trans h_step_29296) he₀ h_step_14258 h_step_19872 h_step_28943 h_step_47435 h_step_23900 hm ha,
      MeasureGaloisNs109.eq_zero_of_finset_lem_20 w _ _ hm⟩
  obtain ⟨X₂, h_step_942⟩ : ∃ X : ℝ, X = X₁ ^ 3 := ⟨_, rfl⟩
  have h_step_11932 : 1 ≤ X₁ := by linarith
  have h_step_55165 : X₁ ≤ X₂ := by rw [h_step_942]; exact le_self_pow₀ h_step_11932 (by norm_num)
  have hX₂ : 100 ≤ X₂ := hX₁.trans h_step_55165
  have h_step_12092 : X₂ = T ^ (M * 3) := by rw [h_step_942, h_step_9691, ← pow_mul]
  obtain ⟨N₂, h_step_38169⟩ : ∃ N : ℕ, N = Fintype.card ι + 1 := ⟨_, rfl⟩
  have h_step_13503 : (N₂ : ℝ) ≤ 2 * T ^ 4 := by
    rw [h_step_38169]; push_cast
    have : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ aux_sym_9572
    linarith
  have h_step_30319 : (N₂ : ℝ) ≤ X₂ := by
    have p1 : 2 * T ^ 4 ≤ T * T ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have p2 : T * T ^ 4 = T ^ 5 := by ring
    have aux_sym_838 : T ^ 5 ≤ T ^ (M * 3) := pow_le_pow_right₀ aux_sym_9572 (by omega)
    rw [h_step_12092]; linarith
  have h_step_30779 : 1 ≤ X₁ ^ 3 := one_le_pow₀ h_step_11932
  have h_step_41701 : (1 : ℝ) ≤ 20 * N₁ := by
    have : (1 : ℝ) ≤ N₁ := by exact_mod_cast h_step_37601
    linarith
  have h_step_48278 : 0 < 20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹ := by positivity
  have h_step_20802 : 20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 1 := by
    rw [h_step_13877]
    have p1 : (20 : ℝ) * N₁ ≤ T ^ 2 := by nlinarith
    have p2 : T ^ 2 ≤ T ^ K := pow_le_pow_right₀ aux_sym_9572 (by omega)
    have aux_sym_838 : (0 : ℝ) < T ^ K := by positivity
    rw [← div_eq_mul_inv, div_le_one aux_sym_838]
    linarith
  have h_step_28071 : (20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹)⁻¹ ≤ X₂ := by
    have p1 : (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹ := le_mul_of_one_le_left he₀.le h_step_41701
    exact ((inv_anti₀ he₀ p1).trans h_step_19872).trans h_step_55165
  have h_step_9303 : 0 ≤ g.β * X₁ ^ 10 := mul_nonneg (by linarith) (by positivity)
  have h_step_10320 : g.β * X₁ ^ 10 ≤ g.β * X₂ ^ 8 := by
    rw [h_step_942, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_11932 (by norm_num)) (by linarith)
  have h_step_42910 : g.β * X₂ ^ 20 ≤ sc.ω.Λ := by rw [h_step_12092, ← pow_mul]; exact h_step_34892 _ (by omega)
  have hout := MeasureGaloisNs109.of_finset_card_lem_3 w Finset.univ (N := N₂) (by rw [Finset.card_univ]; omega) (by omega)
    (fun i => aux_sym_4518 Finset.univ fun τ' => x i τ') sc.ω hω hX₂ hβ h_step_30779 h_step_942.ge h_step_30319
    (h_step_53920.trans (h_step_29296.trans h_step_55165)) (h_step_14040.trans (h_step_29296.trans h_step_55165)) h_step_48278 h_step_20802 h_step_28071 h_step_9303 h_step_10320 h_step_42910
    (fun i _ => (aux_sym_7472 i).2) (fun i _ => (aux_sym_7472 i).1)
  have h_step_42525 : X₂ ^ 3 ≤ T ^ c := by rw [h_step_12092, ← pow_mul]; exact pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_44460 : g.β * X₂ ^ 10 ≤ g.β * T ^ c := by
    rw [h_step_12092, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by omega)) (by linarith)
  have hA : 400 * (N₂ : ℝ) * N₁ * T ^ 20 ≤ T ^ K := by
    have p1 : (N₂ : ℝ) * N₁ ≤ 2 * T ^ 4 * T := mul_le_mul h_step_13503 h_step_21533 (by positivity) (by positivity)
    have p2 : (800 : ℝ) ≤ T ^ 2 := by nlinarith
    have aux_sym_838 : T ^ 27 ≤ T ^ K := pow_le_pow_right₀ aux_sym_9572 (by omega)
    calc 400 * (N₂ : ℝ) * N₁ * T ^ 20 = 400 * ((N₂ : ℝ) * N₁) * T ^ 20 := by ring
      _ ≤ 400 * (2 * T ^ 4 * T) * T ^ 20 := by gcongr
      _ = 800 * T ^ 25 := by ring
      _ ≤ T ^ 2 * T ^ 25 := by gcongr
      _ = T ^ 27 := by ring
      _ ≤ T ^ K := aux_sym_838
  have h_step_38681 : 20 * (N₂ : ℝ) * (20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹) ≤ (T ^ 20)⁻¹ := by
    rw [h_step_13877, show 20 * (N₂ : ℝ) * (20 * N₁ * (T ^ K)⁻¹) = 400 * N₂ * N₁ / T ^ K by ring, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact AuxNs1686.aux_sym_49.mono w hout h_step_42525 h_step_44460 h_step_38681

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs896
