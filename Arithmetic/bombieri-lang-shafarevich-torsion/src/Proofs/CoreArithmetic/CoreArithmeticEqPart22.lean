import Proofs.ArtinGalois.SmoothHypersurfacesCoreArithmeticLe
import Proofs.ArtinGalois.ArtinGaloisNs2846MvpolyPolyTot
set_option autoImplicit false

theorem SmoothHypersurfaces.core_arithmetic_eq_lem_21840 : SmoothHypersurfaces.ArtinGaloisStruct228 := by
  intro K₀ K _ _ _ _ _ h Ω _ _ _ T r artinGaloisDef_540
  let : Algebra K₀ Ω := ((algebraMap K Ω).comp (algebraMap K₀ K)).toAlgebra
  have : IsScalarTower K₀ K Ω := .of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure K₀ Ω := .ofAlgebraic K₀ K Ω
  have : Algebra.IsAlgebraic K₀ Ω := IsAlgClosure.isAlgebraic
  obtain ⟨W, h_eq_hyp_2088, hW⟩ := SmoothHypersurfaces.ArtinGaloisNs2846.polynomial_rings_exists_lem K₀ K (Ω := Ω)
  obtain ⟨T₀, f₀, h₀⟩ := SmoothHypersurfaces.ArtinGaloisNs2846.mvpoly_poly_tot_deg_exists_lem K₀ (h_eq_hyp_2088.union (artinGaloisDef_540.image (algebraMap K Ω)))
  obtain ⟨M₀, _, m⟩ := h Ω T₀ (Module.finrank K₀ K * r) f₀
  obtain ⟨M, fd, l⟩ := SmoothHypersurfaces.ArtinGaloisNs2846.up K₀ K M₀
  refine ⟨M, fd, fun y d u => l y (m y ((SmoothHypersurfaces.ArtinGaloisNs2846.deg_ne_lem K₀ K y).trans (Nat.mul_le_mul_left _ d)) fun O o σ i => ?_)⟩
  obtain ⟨τ, e⟩ := hW O (fun x a => h₀ O o x (.inl a)) σ i
  rw [← e] at i ⊢
  exact u O (fun t a => h₀ O o _ (.inr ⟨t, a, rfl⟩)) τ i
