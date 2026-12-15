import Proofs.MatrixLinear.WCoreArithmeticNs134
import Proofs.MatrixLinear.MatrixLinearNs1368NormIff

set_option autoImplicit false
noncomputable section
open MvPolynomial IsLocalRing

namespace ProjectiveVarieties.W

theorem MatrixLinearNs1368.mvpoly_poly_coeff_mem_lem {N c : ℕ} {A k J : Type} [CommRing A] [CommRing k] (φ : A →+* k) (x : Fin N → k) (G : J → CombinatoricsGraphNs8 N A) (ι : Fin c → J) (κ : Fin c → Fin N) :
    eval₂ φ x (mvpolyPolyMvpolyDef G ι κ) = (Matrix.of fun i j => eval₂ φ x (pderiv (κ j) (G (ι i)))).det := (eval₂Hom φ x).map_det _

theorem matrix_linear_exists_lem_518 : CoreArithmeticNs14 → SmoothHypersurfaces.EffectiveForm.IsComputableEqPred14 → CoreArithmeticNs134 → IsMatrixLinearExistsPred548 → IsSubmoduleIffPred44 := by
  rintro o - lw ⟨c, cc, h⟩
  refine ⟨c, cc, fun σ => ⟨(h σ).1, fun N n d a b K _ _ O I s m matrix_linear_le_lem_2338 q G _ hG => ?_⟩⟩
  have key : ∀ (k : Type) [Field k] (φ : O →+* k) x, ArtinGaloisNs2186 (gen G) φ x → ArtinGaloisNs2186 (I.comap (map O.subtype)) φ x ∧
      ∃ (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N), eval₂ φ x (mvpolyPolyMvpolyDef G ι κ) ≠ 0 := by
    intro k _ φ x hx
    obtain ⟨L, _, artinGaloisDef_1328, _, O', f, y, hf, hy⟩ := MatrixLinearNs1368.norm_iff_lem O φ x
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
    have h_step_hyp_15034 : IsAbsExistsPred10 I = I := by
      have e : I = IsAbsExistsPred10 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext m.cut
      exact ((congrArg IsAbsExistsPred10 e).trans (o.sat N K _).2.1).trans e.symm
    have m' : IsModel n d a b (I.map (map (algebraMap K L))) := by
      have := ((o.sat N K I).2.2.2.2.2.2 L (algebraMap K L)).2.2.2.2 n d a b m
      rwa [(o.field N K L I).2.1, h_step_hyp_15034] at this
    have cl := (o.closure N K L O O' f I hf).2
    have r := (h σ).2 N n d a b L O' _ s m' (by rw [cl]; exact ((lw N n O _).2 matrix_linear_le_lem_2338).2.1 O' f) artinGaloisDef_1328 y
    rw [cl] at r
    have ev : ∀ g, eval₂ (residue O') y (map f g) = 0 ↔ eval₂ φ x g = 0 := fun g => by rw [eval₂_map]; exact hy g
    have polynomial_rings_iff_lem_218 : ∀ g ∈ (I.comap (map O.subtype)).map (map f), g.IsHomogeneous (c σ) → ∃ u : Fin q → O', ∑ j, u j • map f (G j) = g := fun g hg d' =>
      MatrixLinearNs1368.forms f (fun p hp => (hG _).2 ⟨by
        rw [Ideal.mem_comap, ← MatrixLinearNs1368.mvpoly_poly_eq_lem_1232]
        exact ((lw N n K I).1 d a b m).2.1 _ hp _, homogeneousComponent_isHomogeneous ..⟩) hg d'
    have sumDef_200 : y ≠ 0 := fun e => hx.1 (funext fun i => by
      have := hy (X i)
      rw [eval₂_X, eval₂_X, e] at this
      exact this.1 rfl)
    obtain ⟨on, G', κ, hG', mvpolyPolySumDef_62⟩ := r sumDef_200 fun g hg d' => by
      obtain ⟨u, rfl⟩ := polynomial_rings_iff_lem_218 g hg d'
      rw [eval₂_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [smul_eq_C_mul, eval₂_mul, (ev _).2 (hx.2 _ (Ideal.subset_span ⟨j, rfl⟩)), mul_zero]
    refine ⟨⟨hx.1, fun g hg => (ev g).1 (on.2 _ (Ideal.mem_map_of_mem _ hg))⟩, ?_⟩
    choose u hu using fun j => polynomial_rings_iff_lem_218 _ (hG' j).1 (hG' j).2
    obtain ⟨ι, hι⟩ := MatrixLinearNs1368.polynomial_rings_eq_lem_4394 (fun i l => residue O' (u i l)) (fun l j => eval₂ ((residue O').comp f) y (pderiv (κ j) (G l))) fun e => mvpolyPolySumDef_62 (by
      refine (MatrixLinearNs1368.mvpoly_poly_coeff_mem_lem (residue O') y G' id κ).trans (Eq.trans (congrArg Matrix.det (Matrix.ext fun i j => ?_)) e)
      rw [Matrix.of_apply, Matrix.of_apply, id, ← hu i]
      exact MatrixLinearNs1368.wittSubspaceDef_20 f (residue O') y (u i) G (κ j))
    exact ⟨ι, κ, fun e => hι ((MatrixLinearNs1368.mvpoly_poly_coeff_mem_lem ((residue O').comp f) y G ι κ).symm.trans ((hy (mvpolyPolyMvpolyDef G ι κ)).2 e))⟩
  exact ⟨fun k _ φ x hx => (key k φ x hx).2, fun k _ φ x hx => (key k φ x hx).1⟩

end ProjectiveVarieties.W
