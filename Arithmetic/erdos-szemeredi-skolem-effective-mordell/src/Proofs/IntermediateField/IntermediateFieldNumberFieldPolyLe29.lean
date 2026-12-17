module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLt2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceExists
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe12

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {Γ : ℕ → ℕ} {hT : AuxStruct81} {s : AuxNs1294} {d b : ℕ}

theorem AuxNs1083.AuxNs5898.aux_le_lem_1274 (hΓ : numberFieldPlaceMvpolyDef_21 Γ) (hs : s.AuxNs670) (hb : s.AuxNs5898 b) (hd : d ≤ b)
    {V : AuxNs1083 hT s d Unit} (hV : V.AuxNs5898 b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b)
    (aux_sym_5952 : (aux_sym_1727^[8] Γ b : ℕ) * (V.X ()).size ≤ V.J ()) (a : Fin (auxDef_6044 s.σ.g (4 * (8 * s.σ.g - 8)))) :
    Real.exp (-((m : ℝ)⁻¹ * V.J ())) ≤ V.lam () ⟨AuxNs175.aux_decl_225 s.σ.g s.σ.two_le, a⟩ := by
  have hG := hΓ.1
  set H := aux_sym_1727^[7] Γ
  have hH : aux_sym_8606 H := hG.aux_sym_9103 7
  have aux_sym_2965 : (0 : ℝ) ≤ (V.X ()).size := zero_le_one.trans (V.X ()).aux_le_lem_10575
  by_contra hlt
  obtain ⟨R, A, hR, hA, aux_sym_9897⟩ := hV.aux_le_lem_10629 hG hb hd hm hmb
  have hJ1 : ((aux_sym_1727 Γ b : ℕ) : ℝ) * (V.X ()).size ≤ V.J () := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ aux_sym_2965) aux_sym_5952
    exact_mod_cast hG.aux_le_lem_8421 (k := 1) le_rfl (by norm_num)
  obtain ⟨U, q, hU⟩ := aux_sym_9897 () hJ1
  have root : Fin s.β.r := ⟨0, by have := (V.C ()).two_le; omega⟩
  obtain ⟨τ, hτ, ⟨F⟩⟩ := hU.aux_lem_12647 hT (not_le.1 hlt).le root
  have h_step_37044 : b ≤ H b := (hH.aux_sym_117 b).le
  have hb2 : b ≤ H^[2] b := hH.aux_sym_582 2 b
  have h_step_2868 : R ≤ H b := hG.aux_le_lem_8421 (k := 1) hR (by norm_num)
  have h_step_10372 : A ≤ H b := hG.aux_le_lem_8421 (k := 1) hA (by norm_num)
  have h_step_53213 : s.AuxNs5898 (H b) := hb.mono h_step_37044
  have aux_sym_10764 : ∀ {x : ℕ}, x ≤ aux_sym_1727 Γ (H b) → x ≤ H^[2] b := fun {x} hx => by
    have h := hG.aux_le_lem_10429 (k := 1) (l := 7) (i := 1) (x := x) (b := b) (by norm_num)
      (by rw [Function.iterate_one, Function.iterate_one]; exact hx)
    exact h
  have hlt' := F.aux_lem_6606 hΓ hs (hb.mono hb2) (hd.trans hb2) (hV.mono hb2) hm (hmb.trans hb2)
    (aux_sym_10764 (τ.card_le_lem_96 hG h_step_53213)) (aux_sym_10764 (τ.card_le_lem_250 hG h_step_53213 h_step_2868))
    ((τ.aux_lem_25156 hG h_step_53213 h_step_2868 h_step_10372 hτ).mono (aux_sym_10764 le_rfl)) rfl (fun _ => rfl)
  have h_step_5762 : H^[100] (H^[2] b) ≤ aux_sym_1727^[8] Γ b := by
    rw [← Function.iterate_add_apply]
    exact hG.aux_le_lem_2422 (k := 7) (by norm_num) le_rfl
  have : ((H^[100] (H^[2] b) : ℕ) : ℝ) * (V.X ()).size ≤ V.J () :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_5762) aux_sym_2965) aux_sym_5952
  exact absurd hlt' (not_lt.2 this)

end aux_sym_5167.aux_sym_3096
