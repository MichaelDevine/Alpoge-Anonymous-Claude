module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLt8
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceNonempty

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {Γ : ℕ → ℕ} {hT : AuxStruct81} {s : AuxNs1294} {d b : ℕ}

theorem AuxNs1083.AuxNs5898.aux_sym_1290 (hΓ : numberFieldPlaceMvpolyDef_21 Γ) (hs : s.AuxNs670) (hb : s.AuxNs5898 b) (hd : d ≤ b)
    {V : AuxNs1083 hT s d Unit} (hV : V.AuxNs5898 b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b)
    (aux_sym_5952 : (aux_sym_1727^[8] Γ b : ℕ) * (V.X ()).size ≤ V.J ()) (a : Fin (auxDef_6044 s.σ.g 4)) :
    V.lam () ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩ ≤ Real.exp ((m : ℝ)⁻¹ * V.J ()) := by
  have hG : aux_sym_8606 Γ := hΓ.1
  have h_step_37044 : b ≤ aux_sym_1727^[7] Γ b := hG.aux_le_lem_1728 7 le_rfl
  by_contra hlt
  rw [not_le] at hlt
  have := Nonempty.intro a
  obtain ⟨pivot, hmax⟩ :=
    Finite.exists_max fun a' : Fin (auxDef_6044 s.σ.g 4) => V.lam () ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a'⟩
  obtain ⟨A, c, hA, hc, hch⟩ := hV.exp_le_lem_104 hG hb hd hm hmb
  obtain ⟨h⟩ := hch () pivot hmax (hlt.le.trans (hmax a))
  have aux_sym_3318 := h.aux_lem_6606 hΓ hs (hb.mono h_step_37044) (hd.trans h_step_37044) (hV.mono h_step_37044) hm (hmb.trans h_step_37044)
    (hG.aux_le_lem_8421 hA (by norm_num)) (by exact_mod_cast hG.aux_le_lem_8421 hc (by norm_num))
  have hle : (aux_sym_1727^[7] Γ)^[100] (aux_sym_1727^[7] Γ b) ≤ aux_sym_1727^[8] Γ b :=
    hG.aux_le_lem_2422 (n := 101) (by norm_num) (Function.iterate_succ_apply _ _ _).ge
  have hsize : (0 : ℝ) ≤ (V.X ()).size := zero_le_one.trans (V.X ()).aux_le_lem_10575
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hle) hsize
  linarith

end aux_sym_5167.aux_sym_3096
