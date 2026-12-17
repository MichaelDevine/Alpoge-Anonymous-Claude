module
public import Proofs.MvPolynomial.MvpolyIdealAlgHom6

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs109

private lemma aux_le_lem_7268 {a b : WithBot ℕ∞} {d : ℕ} (ha : a + 1 = d)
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

theorem aux_lem_9482 : auxDef_12279 := by
  intro hA hK k S R _ _ _ _ _ _ _ _ I hinj hI hdim Q hQ hle
  obtain ⟨d, hdR, h_step_49466⟩ := hA k R
  have h_step_17771 : ringKrullDim S = d := (hK S R hinj inferInstance).symm.trans hdR
  by_contra hlt
  have h_step_18974 : Q ≠ ⊥ := by
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    intro h_step_17208
    apply hx0
    apply hinj
    rw [map_zero, ← Ideal.mem_bot, ← h_step_17208]
    exact hle (Ideal.mem_map_of_mem _ hxI)
  have h_step_8187 : Q.height = 1 := by
    have h0 : Q.height ≠ 0 := fun h => h_step_18974 (Ideal.height_eq_zero_iff_eq_bot.mp h)
    have h2 : Q.height < 2 := not_le.mp hlt
    generalize Q.height = h at h0 h2 ⊢
    induction h using ENat.recTopCoe with
    | top => simp at h2
    | coe n =>
      norm_cast at h0 h2 ⊢
      omega
  have aux_sym_6679 := h_step_49466 Q hQ h_step_8187
  set q := Q.comap (algebraMap S R)
  have hIq : I ≤ q := Ideal.map_le_iff_le_comap.mp hle
  have h_step_36126 : ringKrullDim (S ⧸ q) = ringKrullDim (R ⧸ Q) :=
    (hK (S ⧸ q) (R ⧸ Q) Ideal.algebraMap_quotient_injective inferInstance).symm
  have h_step_30963 : ringKrullDim (S ⧸ q) ≤ ringKrullDim (S ⧸ I) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hIq) (Ideal.Quotient.factor_surjective hIq)
  exact aux_le_lem_7268 aux_sym_6679 (h_step_17771 ▸ hdim) (h_step_36126 ▸ h_step_30963)

end aux_sym_5167.aux_sym_6953.AuxNs109
