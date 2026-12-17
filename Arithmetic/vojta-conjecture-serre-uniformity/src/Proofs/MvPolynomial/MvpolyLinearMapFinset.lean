import Proofs.LinearMap.LinearMapPrime

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
open aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs944 aux_sym_5167.aux_sym_10058 MvPolynomial

theorem aux_lem_15243 (h1 : submoduleLinearMapPrimeDef) (h2 : AuxNs1664) (h3 : primeDef_24) : linearMapPrimeDef_4 := by
  intro p _ ι _ _ dep c hc
  choose π₀ aux_sym_5060 aux_sym_6778 using fun (N : ℝ) (hN : N ≤ p) =>
    h1 p dep (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) c hc N hN
  have aux_sym_1561 : ∀ N hN τ γ, (submoduleDef_126 p dep (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) τ γ).map (π₀ N hN) =
      aux_decl_558 p dep (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) N (submoduleDef_41 p dep (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) τ γ) := fun N hN τ γ => by
    simpa only [submoduleDef_126, submoduleDef_41, aux_eq_lem_13825, aux_eq_lem_4878, not_le] using aux_sym_5060 N hN fun w => γ ≤ auxDef_11020 p dep τ w
  have hle : ∀ N hN τ γ, (submoduleDef_87 p dep (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) τ γ).map (π₀ N hN) =
      aux_decl_558 p dep (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) N (submoduleDef_80 p dep (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) τ γ) := fun N hN τ γ => by
    simpa only [submoduleDef_87, submoduleDef_80, aux_eq_lem_13825, aux_eq_lem_4878, not_le] using aux_sym_5060 N hN fun w => auxDef_11020 p dep τ w ≤ γ
  have hlt : ∀ N hN, (submoduleDef_105 p dep (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 N).map (π₀ N hN) = ⊤ := fun N hN => by
    rw [← aux_eq_lem_13314]
    simpa only [submoduleDef_105, submoduleDef_52, aux_eq_lem_13825, aux_eq_lem_4878, not_lt] using aux_sym_5060 N hN fun w => auxDef_11020 p dep 1 w < N
  have h_step_32421 : ∀ (y : aux_sym_3628 p ι (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) N hN (T : Finset ι) (θ : ℝ),
      ((submoduleDef_87 p dep (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (aux_sym_5845 T) θ).map
          (LinearMap.mulLeft (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_253 dep c (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) y))).map (π₀ N hN) =
        aux_decl_558 p dep (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) N (submoduleComapDef dep (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) y (aux_sym_5845 T) θ) :=
    fun y N hN T θ => aux_sym_6778 N hN y _ _ (hle N hN _ θ)
  refine ⟨fun N => if hN : N ≤ p then π₀ N hN else 0, ⟨fun N hN => ?_, fun N hN => ?_, fun z => ?_,
    fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩, fun y => ⟨h3 p dep c _ y hc.zero, fun N hN T θ => ?_⟩⟩
  · simp only [dite_eq_left hN]
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hlt N hN]
    exact LinearMap.map_le_range
  · simp only [dite_eq_left hN]
    exact linear_map_eq_lem_4 _ (hlt N hN) ((aux_sym_1561 N hN 1 N).trans aux_eq_lem_6953)
  · rw [← h2 p dep c _ z]
    exact h3 p dep c _ _ hc.zero
  · simp only [dite_eq_left hN]
    rw [← h2 p dep c _ z]
    exact h_step_32421 _ N hN T θ
  · simp only [dite_eq_left hN]
    exact aux_sym_1561 N hN τ γ
  · simp only [dite_eq_left hN]
    exact h_step_32421 y N hN T θ

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
