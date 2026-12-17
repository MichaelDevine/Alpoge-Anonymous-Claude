import Proofs.Derivation.DerivationMatrixDet33

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical

theorem aux_lem_19892 : auxDef_12616 := by
  intro ad aux_sym_10448 bu aux_sym_1372 re L Ω F _ _ _ _ _ _ t ht hg C
  have aux_sym_2765 := ad.mean L Ω t ht
  have dl := ad.degree L Ω t ht F F F
  obtain ⟨a2, -, ⟨r', e', s2, aux_sym_4725, -⟩, -⟩ := bu L Ω F t ht hg C 2 le_rfl
  obtain ⟨v2, d2, -⟩ := dl.basis (C.ν 2) r' e' (s2 ▸ a2) aux_sym_4725
  choose S M hM hB _ using aux_sym_10448 L Ω F t ht hg C
  have key : ∀ n ≥ (2 : ℤ), ∃ ψ : aux_sym_3292 L t → ℝ, AuxNs46 ψ ∧
      aux_sym_181 ψ = auxDef_1844 n * aux_sym_2348 (C.ν 2) (C.X.R 2 0) - 13 * aux_sym_2348 (C.ν n) (C.X.R n 0) ∧
      ∀ (b : aux_sym_3292 L t) (S' : AuxNs5357 L) (M' : AuxStruct121 Ω F S'), AuxNs6188 C.X b.1 M' → S'.auxDef_3918 →
        ψ b = (13 * (n * (n - 1) / 2 : ℝ) - auxDef_1844 n) * M'.aux_sym_134 := by
    intro n hn
    obtain ⟨aux_sym_5420, -, ⟨r, e, aux_sym_7584, li, -⟩, -⟩ := bu L Ω F t ht hg C n hn
    obtain ⟨aux_sym_7789, aux_sym_9054, -⟩ := dl.basis (C.ν n) r e (aux_sym_7584 ▸ aux_sym_5420) li
    obtain ⟨τ, hτ⟩ := re L Ω F t ht hg C n hn r r' e e' ⟨li, aux_sym_7584⟩ ⟨aux_sym_4725, s2⟩
    choose φ hφ _ using fun b => hτ b (S b) (M b) (hM b) (hB b)
    obtain ⟨un, aux_sym_2891, aux_sym_5495⟩ := aux_sym_1372 L Ω t ht τ φ hφ
    have sc : ∀ (c : ℝ) (χ : aux_sym_3292 L t → ℝ), AuxNs46 χ → AuxNs46 (c • χ) := fun c χ h =>
      aux_sym_2765.map₂ (fun x _ => c * x) χ χ (by simp) h h
    have aux_sym_6198 : ∀ χ χ' : aux_sym_3292 L t → ℝ, AuxNs46 χ → AuxNs46 χ' → AuxNs46 (χ + χ') := fun χ χ' h h' =>
      aux_sym_2765.map₂ (fun x y => x + y) χ χ' (by simp) h h'
    refine ⟨(fun b => (φ b : ℝ)) + ((-13 : ℝ) • (fun b => aux_sym_6360 (aux_sym_10069 Ω (C.ν n b) e)) +
      (auxDef_1844 n : ℝ) • fun b => aux_sym_6360 (aux_sym_10069 Ω (C.ν 2 b) e')), aux_sym_6198 _ _ aux_sym_2891 (aux_sym_6198 _ _ (sc _ _ aux_sym_7789) (sc _ _ v2)), ?_, ?_⟩
    · rw [aux_sym_2765.fld_1035.add _ _ aux_sym_2891 (aux_sym_6198 _ _ (sc _ _ aux_sym_7789) (sc _ _ v2)), aux_sym_2765.fld_1035.add _ _ (sc _ _ aux_sym_7789) (sc _ _ v2),
        aux_sym_2765.fld_1035.smul _ _ aux_sym_7789, aux_sym_2765.fld_1035.smul _ _ v2, aux_sym_5495, ← aux_sym_9054, ← d2, aux_sym_7584, s2]
      ring
    · intro b S' M' h h'
      obtain ⟨ρ, h1, h2⟩ := hτ b S' M' h h'
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← un b ρ h1, h2]
      ring
  obtain ⟨ψ, aux_sym_7098, -, h3⟩ := key 3 (by norm_num)
  have tot : ∀ (b : aux_sym_3292 L t) (S' : AuxNs5357 L) (M' : AuxStruct121 Ω F S'), AuxNs6188 C.X b.1 M' → S'.auxDef_3918 →
      M'.aux_sym_134 = ψ b / 2 := fun b S' M' h h' => by
    rw [h3 b S' M' h h']
    norm_num [auxDef_1844]
  have del : ∀ b : aux_sym_3292 L t, delta L C.X b.1 = ψ b / 2 := fun b => by
    have : {s | ∃ (S : AuxNs5357 L) (M : AuxStruct121 Ω F S), AuxNs6188 C.X b.1 M ∧ S.auxDef_3918 ∧ s = M.aux_sym_134} = {ψ b / 2} := by
      ext s
      refine ⟨fun ⟨S', M', h, h', hs⟩ => hs.trans (tot b S' M' h h'), fun hs => ⟨S b, M b, hM b, hB b, ?_⟩⟩
      rw [tot b _ _ (hM b) (hB b)]
      exact hs
    rw [delta, this, csInf_singleton]
  have sd : AuxNs46 fun b : aux_sym_3292 L t => delta L C.X b.1 := by
    simpa only [del] using aux_sym_2765.map₂ (fun x _ => x / 2) ψ ψ (by simp) aux_sym_7098 aux_sym_7098
  refine ⟨sd, fun b S' M' h h' => (del b).trans (tot b S' M' h h').symm, fun n hn => ?_⟩
  obtain ⟨χ, -, m1, h1⟩ := key n hn
  have : χ = (13 * (n * (n - 1) / 2 : ℝ) - auxDef_1844 n) • fun b : aux_sym_3292 L t => delta L C.X b.1 := by
    funext b
    rw [h1 b _ _ (hM b) (hB b), tot b _ _ (hM b) (hB b), Pi.smul_apply, del, smul_eq_mul]
  rw [this, aux_sym_2765.fld_1035.smul _ _ sd] at m1
  simp only [AuxNs409.aux_sym_5702, AuxNs409.la, AuxNs409.aux_decl_190, auxDef_1844] at m1 ⊢
  push_cast at m1
  linear_combination m1 / 13

end aux_sym_5167.AuxNs6291.AuxNs253
