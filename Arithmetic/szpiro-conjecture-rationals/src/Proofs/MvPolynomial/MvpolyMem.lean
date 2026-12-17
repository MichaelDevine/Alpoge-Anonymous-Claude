import Proofs.MvPolynomial.MvpolySubmodulePrime10

noncomputable section
namespace aux_sym_5167.A
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349

theorem aux_lem_10211 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ}
    {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω γ) (h : γ ≤ γ') : Q ∈ submoduleDef_45 p dep K ω γ' :=
  fun _ ha => le_trans (hQ ha) h

theorem aux_lem_28868 (h_step_41356 : auxDef_11839) (hR : AuxNs4567) (h_step_50783 : AuxNs6052) (h_step_53365 : primeDef_53) (h_step_7753 : submodulePrimeDef_5)
    (hS1 : primeDef_193) (h_step_14704 : AuxNs629) (hSt : mvpolySubmodulePrimeDef) (h_step_28045 : mvpolyPrimeDef_28) (h_step_24630 : submodulePrimeProdDef) (h_step_455 : AuxNs4850) : primeProdDef_3 := by
  intro s l m κ d r k hC hd hr hl hk p _ hp τ hτ
  obtain ⟨h1, h2, -⟩ := h_step_41356 s l m κ d r hd hr
  obtain ⟨h, δ, h0, hh, hδ, h_step_35614⟩ := hC p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (r ^ 2) (by omega) (by omega)
  refine ⟨finsetSumDef_72 d κ δ, auxDef_1882 d κ, ?_⟩
  rw [← h_step_455 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r κ δ h]
  exact h_step_24630 p d r m k (aux_sym_5822 d r s l m κ / 2) τ (aux_sym_9676 d r s l m κ τ) (aux_sym_157 d s l m κ)
    (fun j => aux_sym_2528 p (auxDef_3531 d r m) _ (mvpolyProdDef_7 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r h κ δ j)) hd (by omega)
    (hS1 h_step_41356 hR h_step_50783 h_step_53365 h_step_7753 s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ h_step_35614 τ hτ)
    (fun j hj => hSt hR h_step_50783 h_step_14704 s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ j hj)
    (fun j hj1 hj2 => ⟨aux_lem_10211 (h_step_28045 s l m κ d r hd hr p h δ hh hδ τ hτ j hj1 hj2).1 (by exact_mod_cast hk),
      (h_step_28045 s l m κ d r hd hr p h δ hh hδ τ hτ j hj1 hj2).2⟩)

end aux_sym_5167.A
