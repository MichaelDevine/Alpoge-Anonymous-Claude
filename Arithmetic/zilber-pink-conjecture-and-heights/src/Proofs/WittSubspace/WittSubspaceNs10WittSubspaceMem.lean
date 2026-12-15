import Proofs.WittSubspace.WittSubspaceNs10PrimeEqPred90

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs516

theorem witt_subspace_mem_lem_394 (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {γ γ' : ℝ}
    (h : γ ≤ γ') : IsSubmoduleAbsLePred p dep K ω γ ≤ IsSubmoduleAbsLePred p dep K ω γ' :=
  restrictSupport_mono (R := K) fun _ ha => le_trans ha h

end WittSubspaceNs516

theorem witt_subspace_prop_lem_514 (h₁ : IsPrimeEqPred90) (h₂ : IsPrimeLePred28) (h₃ : WittSubspaceNs1050) (h₄ : WittSubspaceDegreesNs6)
    (h₅ : IsPrimeEqPred114) (h₆ : IsPrimeEqPred34) (h₇ : IsWittMvpolyPolyEqPred6) : IsMvpolyPolyPrimeLePred18 := by
  intro p _ ι κ n s k k' z ρ u g τ γ U V m hn hk hm hg H G hG
  set ψ := wittSubspaceDef_466 (MatrixLinearNs370.AlgClosureLoc6 p) n (Sum.inl : ι → WittSubspaceStruct70 ι s) with hψ
  have h_le_hyp_916 : k ≤ k' := by omega
  have hd : (IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k).map ψ.toLinearMap ≤
      IsSubmoduleAbsLePred p (fun _ : WittSubspaceStruct70 ι s => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k := by
    have := (h₂ p (MatrixLinearNs370.AlgClosureLoc6 p) ι (WittSubspaceStruct70 ι s) n Sum.inl 1 1 1 k zero_le_one (fun _ => by simp)).1
    simpa using this
  have hd' : (IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k).map ψ.toLinearMap ≤
      IsSubmoduleAbsLePred p (fun _ : WittSubspaceStruct70 ι s => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k' :=
    hd.trans (WittSubspaceNs516.witt_subspace_mem_lem_394 p _ _ _ (by exact_mod_cast h_le_hyp_916))
  have hr : ∀ i, (fun i => eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : WittSubspaceStruct70 ι s => n) (MatrixLinearNs370.AlgClosureLoc6 p))
      (mvpolyPolyMvpolyDef_82 ρ u m i)) (Sum.inl i) = WittVector.map ψ.toRingHom
        (eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ i)) := fun i =>
    h₇ p ι (WittSubspaceStruct70 ι s) n Sum.inl (ρ i)
  have h0 := h₃ p (MatrixLinearNs370.AlgClosureLoc6 p) ι (WittSubspaceStruct70 ι s) κ (WittSubspaceStruct158 κ s) n k k' Sum.inl Sum.inl
    (fun i => eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ i))
    (fun i => eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : WittSubspaceStruct70 ι s => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (mvpolyPolyMvpolyDef_82 ρ u m i))
    h_le_hyp_916 hr
  have mvpoly_poly_coeff_eq_lem_106 := h₁ p (MatrixLinearNs370.AlgClosureLoc6 p) ι (WittSubspaceStruct70 ι s) κ (WittSubspaceStruct158 κ s) Unit n k k' s ψ _ _ τ (wittSubspaceDef_492 τ) γ
    (fun j => γ j / 2) (fun j _ => IsPolynomialRingsExistsPred102 p _ _ (X (u j)) ^ g j)
    (fun j _ => IsPolynomialRingsExistsPred102 p _ _ (X (IsWittSubspaceLtPred54 u s j)) ^ g j) hd' ?_ h0 ?_
  · have hG' : ψ G ∈ submoduleMvpolyPolyDef_8 p n k' (mvpolyPolyMvpolyDef_82 ρ u m) (IsWittSubspaceLtPred54 u s) g (wittSubspaceDef_492 τ) (fun j => γ j / 2) s :=
      mvpoly_poly_coeff_eq_lem_106 (Submodule.mem_map_of_mem hG)
    have := H (ψ G) hG'
    rw [hψ, h₅] at this
    exact this
  · intro j _
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hd') (inf_le_right.trans ?_))
    have := (h₂ p (MatrixLinearNs370.AlgClosureLoc6 p) ι (WittSubspaceStruct70 ι s) n Sum.inl τ (wittSubspaceDef_492 τ) (1 / 2) (γ j) (by norm_num)
      (fun l => by simp [wittSubspaceDef_492]; ring)).1
    convert this using 2
    ring
  · intro j hj _
    have hU : ψ (IsPolynomialRingsExistsPred102 p _ _ (X (u j)) ^ g j) = IsPolynomialRingsExistsPred102 p (fun _ : WittSubspaceStruct70 ι s => n) (MatrixLinearNs370.AlgClosureLoc6 p)
        (X (Sum.inl (u j))) ^ g j := by
      rw [map_pow, hψ, h₆]
    rw [hU]
    refine (mul_le_mul' le_rfl hd).trans ?_
    have hb : IsWittSubspaceLtPred54 u s j = Sum.inr (Sum.inl ⟨j, hj⟩) := by simp [IsWittSubspaceLtPred54, hj]
    rw [hb]
    refine h₄ p (WittSubspaceStruct70 ι s) (WittSubspaceStruct158 κ s) n k k' (g j) _ (Sum.inr ⟨j, hj⟩) (m ⟨j, hj⟩) (Sum.inl (u j))
      (Sum.inr (Sum.inl ⟨j, hj⟩)) (Sum.inr (Sum.inr ⟨j, hj⟩)) hn (hm _) (hg j hj) hk ?_
    simp [mvpolyPolyMvpolyDef_82]

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
