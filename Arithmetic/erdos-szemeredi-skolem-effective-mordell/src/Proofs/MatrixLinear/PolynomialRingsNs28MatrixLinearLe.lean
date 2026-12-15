module
public import Proofs.PolynomialRings.PolynomialRingsNs28InjStruct34

@[expose] public section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs28

private lemma matrix_linear_le_lem_1686 {a b : WithBot ℕ∞} {d : ℕ} (ha : a + 1 = d)
    (hb : b + 2 ≤ d) : ¬ a ≤ b := by
  intro hab
  have h : (d : WithBot ℕ∞) ≤ b + 1 := by
    rw [← ha]
    gcongr
  induction b using WithBot.recBotCoe with
  | bot => simp at h
  | coe b =>
    induction b using ENat.recTopCoe with
    | top => norm_cast at hb
    | coe n =>
      rw [← WithBot.coe_ofNat, ← WithBot.coe_add] at hb
      have hb' : ((n + 2 : ℕ) : WithBot ℕ∞) ≤ d := by exact_mod_cast hb
      norm_cast at h hb'
      omega

theorem matrix_linear_eq_lem_3998 : IsPolynomialRingsEqPred1468 := by
  intro hA hK k S R _ _ _ _ _ _ _ _ I hinj hI hdim Q hQ hle
  obtain ⟨d, hdR, h_le_hyp_13670⟩ := hA k R
  have h_step_hyp_20084 : ringKrullDim S = d := (hK S R hinj inferInstance).symm.trans hdR
  by_contra hlt
  have h_ne_hyp_150 : Q ≠ ⊥ := by
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    intro h_ne_zero_hyp_604
    apply hx0
    apply hinj
    rw [map_zero, ← Ideal.mem_bot, ← h_ne_zero_hyp_604]
    exact hle (Ideal.mem_map_of_mem _ hxI)
  have h_step_hyp_9322 : Q.height = 1 := by
    have h0 : Q.height ≠ 0 := fun h => h_ne_hyp_150 (Ideal.height_eq_zero_iff_eq_bot.mp h)
    have h2 : Q.height < 2 := not_le.mp hlt
    generalize Q.height = h at h0 h2 ⊢
    induction h using ENat.recTopCoe with
    | top => simp at h2
    | coe n =>
      norm_cast at h0 h2 ⊢
      omega
  have val_fld_3994 := h_le_hyp_13670 Q hQ h_step_hyp_9322
  set q := Q.comap (algebraMap S R)
  have hIq : I ≤ q := Ideal.map_le_iff_le_comap.mp hle
  have h_ideal_hyp_96 : ringKrullDim (S ⧸ q) = ringKrullDim (R ⧸ Q) :=
    (hK (S ⧸ q) (R ⧸ Q) Ideal.algebraMap_quotient_injective inferInstance).symm
  have h_step_hyp_35120 : ringKrullDim (S ⧸ q) ≤ ringKrullDim (S ⧸ I) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hIq) (Ideal.Quotient.factor_surjective hIq)
  exact matrix_linear_le_lem_1686 val_fld_3994 (h_step_hyp_20084 ▸ hdim) (h_ideal_hyp_96 ▸ h_step_hyp_35120)

end Arithmetic2.AbelianHeights.PolynomialRingsNs28
