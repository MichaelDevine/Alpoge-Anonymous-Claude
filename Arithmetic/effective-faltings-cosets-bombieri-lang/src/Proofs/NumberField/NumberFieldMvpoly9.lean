module
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq21
public import Proofs.NumberField.NumberFieldFinrankAlgHom5

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs4735

open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

theorem aux_lem_30945 (hF : AuxNs5613) (G : ℕ → ℕ) (h : auxDef_13057 G) :
    numberFieldFinrankAlgHomDef_18 := by
  intro P m f _ aux_sym_5417 hind
  obtain ⟨g, T, hb, hfr⟩ := hF P m 0 (P.n + 1) f aux_sym_5417
  obtain ⟨U, _, hU⟩ := alg_hom_ne_zero_lem_18 P f T hb.1.2.1 (G g) (q := 1) one_ne_zero
  refine ⟨U, (G g : ℝ), fun d => ⟨(G (g + d) : ℝ), ?_⟩⟩
  intro F _ _ hd φ
  subst hd
  rcases h g P T m f hb hfr hind F _ (aux_sym_1130 P U φ) with hex | hle
  · exact absurd hex (hU F φ).2
  · exact hle

end aux_sym_5167.AuxNs890.AuxNs4735
