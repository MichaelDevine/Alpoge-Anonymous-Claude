import Proofs.MatrixLinear.CanonicalHeightsArtinGaloisNs220
import Proofs.ArtinGalois.MatrixLinearNs1324NormEq408
set_option autoImplicit false

theorem CanonicalHeights.P.matrixLinearDef_900 (he : CanonicalHeights.wittDef) : CanonicalHeights.LogStruct6 := by
  intro ι κ μ _ _ _ x y z Δ a b C h_ne_zero_hyp_52 hy hz C0 h
  obtain ⟨F, _, hF⟩ := CanonicalHeights.P.MatrixLinearNs1324.polynomialRingsDef_528 (insert Δ (Set.range x ∪ Set.range y ∪ Set.range z))
    ((((Set.finite_range x).union (Set.finite_range y)).union (Set.finite_range z)).insert Δ)
  obtain ⟨x, rfl⟩ : ∃ x' : ι → F, x = algebraMap F CanonicalHeights.Q ∘ x' := ⟨fun i => ⟨x i, hF _ (Or.inr (Or.inl (Or.inl ⟨i, rfl⟩)))⟩, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y' : κ → F, y = algebraMap F CanonicalHeights.Q ∘ y' := ⟨fun i => ⟨y i, hF _ (Or.inr (Or.inl (Or.inr ⟨i, rfl⟩)))⟩, rfl⟩
  obtain ⟨z, rfl⟩ : ∃ z' : μ → F, z = algebraMap F CanonicalHeights.Q ∘ z' := ⟨fun i => ⟨z i, hF _ (Or.inr (Or.inr ⟨i, rfl⟩))⟩, rfl⟩
  obtain ⟨Δ, rfl⟩ : ∃ d : F, Δ = algebraMap F CanonicalHeights.Q d := ⟨⟨Δ, hF _ (Or.inl rfl)⟩, rfl⟩
  rw [he ι F _ x, he κ F _ y, he μ F _ z]
  exact CanonicalHeights.P.MatrixLinearNs1324.ideal_exists_of_prime_lem (L := CanonicalHeights.Q) x a b C (fun e => h_ne_zero_hyp_52 (by rw [e, map_zero])) (fun e => hy (by rw [e]; exact funext fun _ => map_zero _))
    (fun e => hz (by rw [e]; exact funext fun _ => map_zero _)) C0 h
