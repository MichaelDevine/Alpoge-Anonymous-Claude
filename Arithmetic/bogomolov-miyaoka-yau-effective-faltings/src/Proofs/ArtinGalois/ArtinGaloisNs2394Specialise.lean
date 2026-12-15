module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs1372ArtinGaloisEq
public import Proofs.PolynomialRings.ArtinGaloisNs1372PolynomialRingsEq
public import Proofs.ArtinGalois.LogCotangentLinearArtinGalois1012
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2394
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace ArtinGaloisNs10

variable (S : MatrixLinearNs708)

def specialise (θ : S.k) (a : MvPolynomial (Option (Fin (S.r + 1))) ℤ) : MvPolynomial (Fin (S.r + 1)) S.E :=
  aeval (fun i : Option (Fin (S.r + 1)) => i.elim (C (algebraMap S.k S.E θ)) X) a

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1264 (θ : S.k) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (z : Fin (S.r + 1) → L) (a : MvPolynomial (Option (Fin (S.r + 1))) ℤ) :
    aeval z (specialise S θ a) = aeval (fun i => i.elim (algebraMap S.k L θ) z) a := by
  rw [specialise, ← AlgHom.restrictScalars_apply ℤ (aeval z), comp_aeval_apply]
  refine congrArg (fun w => aeval w a) (funext fun i => ?_)
  cases i with
  | none => simp [IsScalarTower.algebraMap_apply S.k S.E L]
  | some l => simp

theorem artin_galois_eq_lem_2966 {K₀ Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (ι : K₀ →ₐ[S.E] Ω) (P₀ : S.G.CoreArithmeticNs62 K₀)
    {D : Derivation S.E K₀ K₀} (hD : MatrixLinearNs836 (fun U : Derivation S.E K₀ K₀ => S.artinGaloisDef_1510 U P₀) D)
    {D' : Derivation S.E Ω Ω} (hD' : ∀ c, D' (ι c) = ι (D c)) :
    MatrixLinearNs836 (fun V : Derivation S.E Ω Ω => S.artinGaloisDef_1510 V (S.G.map S.homogeneous (ι.restrictScalars S.k) P₀)) D' := by
  set W := Submodule.span Ω (Set.range fun (U : Derivation S.E K₀ K₀) (_ : Unit) a => ι (S.artinGaloisDef_1510 U P₀ a))
  have key : ∀ v ∈ W, (fun i a => D' (v i a)) ∈ W := by
    intro v core_arithmetic_eq_lem_15176
    induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨U, rfl⟩ := hx
      obtain ⟨U', hU'⟩ := hD U
      refine Submodule.subset_span ⟨U', funext fun _ => funext fun a => ?_⟩
      rw [hD']
      exact congrArg ι (congrFun hU' a).symm
    | zero =>
      convert W.zero_mem using 1
      funext i a
      simp
    | add x y _ _ hx hy =>
      convert W.add_mem hx hy using 1
      funext i a
      simp
    | smul c x hxW hx =>
      convert W.add_mem (W.smul_mem c hx) (W.smul_mem (D' c) hxW) using 1
      funext i a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz]
      ring
  intro V
  have hV : (fun _ : Unit => S.artinGaloisDef_1510 V (S.G.map S.homogeneous (ι.restrictScalars S.k) P₀)) ∈ W :=
    (S.submodule_iff_lem_58 ι (fun _ : Unit => P₀) _).1 ⟨V, fun _ => rfl⟩
  obtain ⟨V', hV'⟩ := (S.submodule_iff_lem_58 ι (fun _ : Unit => P₀) _).2 (key _ hV)
  exact ⟨V', funext fun a => (congrFun (hV' ()) a).symm⟩

end ArtinGaloisNs10

theorem core_arithmetic_eq_lem_18122 (S : MatrixLinearNs708) {g : ℕ} {θ : S.k} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (C : IntermediateField S.E Ω) (Γ : S.PolynomialRingsNs1844 g θ P o ξ C)
    {H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)} (hH : H ≤ S.artinGaloisDef_1462 P) (log_height_le_lem_26 : MatrixLinearNs18 H)
    {a b : MvPolynomial (Option (Fin (S.r + 1))) ℤ} {f : Ω} (hf : f ∈ C)
    (hab : f * aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) b = aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) a)
    {p : S.G.CoreArithmeticNs62 S.E} {x y : Fin (S.r + 1) → S.E} (hp : p.ConvexMeasureNs74 x) (hx : PolynomialRingsNs808 S.E ξ x)
    {s : S.G.CoreArithmeticNs62 S.E} (hs : s ∈ H) (hy : (p + s).ConvexMeasureNs74 y) (hyo : y o = 1)
    (hbx : aeval (fun i => i.elim (algebraMap S.k S.E θ) x) b ≠ 0)
    (hby : aeval (fun i => i.elim (algebraMap S.k S.E θ) y) b ≠ 0) :
    aeval (fun i => i.elim (algebraMap S.k S.E θ) x) a / aeval (fun i => i.elim (algebraMap S.k S.E θ) x) b =
      aeval (fun i => i.elim (algebraMap S.k S.E θ) y) a / aeval (fun i => i.elim (algebraMap S.k S.E θ) y) b := by
  classical
  obtain ⟨K₀, P₀, hgen, hP₀⟩ := S.core_arithmetic_exists_lem_110 P
  have h_step_hyp_46490 := hgen
  obtain ⟨o', val_fld_48, h_eq_hyp_3726, h_step_hyp_61466, -⟩ := h_step_hyp_46490
  have h_mem_hyp_3864 : P.ConvexMeasureNs74 fun l => K₀.val (val_fld_48 l) := by
    rw [← hP₀]
    exact S.G.polynomial_rings_eq_lem_3870 S.homogeneous (K₀.val.restrictScalars S.k) h_step_hyp_61466
  obtain ⟨u, -, h_step_hyp_60898⟩ := h_mem_hyp_3864.artin_galois_ne_zero_lem_280 Γ.convex_measure_prop_lem_1812
  have hu1 : 1 = u * K₀.val (val_fld_48 o) := by
    have h := congrFun h_step_hyp_60898 o
    rwa [Γ.mvpolyPolyCardDef_18.2.1] at h
  have h_step_hyp_4366 : val_fld_48 o ≠ 0 := fun h0 => by simp [h0] at hu1
  set h_poly_hyp_58 : Fin (S.r + 1) → K₀ := fun l => val_fld_48 l / val_fld_48 o with h_step_hyp_21414
  have h_step_hyp_19986 : (fun l => K₀.val (h_poly_hyp_58 l)) = ξ := by
    funext l
    have h1 : ξ l = u * K₀.val (val_fld_48 l) := congrFun h_step_hyp_60898 l
    have coeff_ne_zero_of_val_lem : K₀.val (val_fld_48 o) ≠ 0 := (map_ne_zero _).2 h_step_hyp_4366
    rw [h_step_hyp_21414, map_div₀, div_eq_iff coeff_ne_zero_of_val_lem, h1]
    linear_combination K₀.val (val_fld_48 l) * hu1
  have h_step_hyp_10216 : P₀.ConvexMeasureNs74 h_poly_hyp_58 := by
    convert h_step_hyp_61466.smul (inv_ne_zero h_step_hyp_4366) using 1
    funext l
    simp [h_step_hyp_21414, div_eq_inv_mul]
  have h_step_hyp_48264 : h_poly_hyp_58 o = 1 := div_self h_step_hyp_4366
  have hcoe : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, K₀.val (aeval h_poly_hyp_58 q) = aeval ξ q := fun q => by
    rw [comp_aeval_apply, h_step_hyp_19986]
  set a' := ArtinGaloisNs10.specialise S θ a
  set b' := ArtinGaloisNs10.specialise S θ b
  have h_eq_hyp_9744 : aeval ξ b' ≠ 0 := fun h => hbx (by rw [← ArtinGaloisNs10.polynomial_rings_eq_of_mvpoly_poly_lem_1264]; exact hx _ h)
  have hfab : f = aeval ξ a' / aeval ξ b' := by
    rw [eq_div_iff h_eq_hyp_9744, ArtinGaloisNs10.polynomial_rings_eq_of_mvpoly_poly_lem_1264, ArtinGaloisNs10.polynomial_rings_eq_of_mvpoly_poly_lem_1264]
    exact hab
  set f₀ : K₀ := aeval h_poly_hyp_58 a' / aeval h_poly_hyp_58 b' with h_step_hyp_46148
  have hf₀ : K₀.val f₀ = f := by rw [h_step_hyp_46148, map_div₀, hcoe, hcoe, hfab]
  obtain ⟨CK, hN, hCK⟩ :=
    ArtinGaloisLinearNs.matrix_linear_prop_of_finrank_submodule_lem_2 (k := S.k) (ω := S.ω) (E := S.E) (K := K₀) S.closed h_eq_hyp_3726
  have h_step_hyp_54974 : ∀ U : Derivation S.E K₀ K₀, S.artinGaloisDef_1510 U P₀ = ArtinGaloisLinearNs.artinGaloisDef_1012 (E := S.E) S.ω o' val_fld_48 U :=
    fun U => funext fun a => S.G.zmod_eq_lem_400 S.homogeneous a _ h_step_hyp_61466 h_eq_hyp_3726
  have h_step_hyp_14332 : ∀ D : Derivation S.E K₀ K₀,
      MatrixLinearNs836 (ArtinGaloisLinearNs.artinGaloisDef_1012 (E := S.E) S.ω o' val_fld_48) D → D f₀ = 0 := by
    intro D hD
    have h_step_hyp_43102 : MatrixLinearNs836 (fun U : Derivation S.E K₀ K₀ => S.artinGaloisDef_1510 U P₀) D := by
      intro U
      obtain ⟨U', hU'⟩ := hD U
      exact ⟨U', by simpa only [h_step_hyp_54974] using hU'⟩
    obtain ⟨D', hD'⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_13060 (E := S.E) (C := K₀) (K := Ω) D
    have hst := ArtinGaloisNs10.artin_galois_eq_lem_2966 S K₀.val P₀ h_step_hyp_43102 (D' := D') fun c => hD' c
    rw [hP₀] at hst
    have hu : ∀ i, D' (algebraMap C Ω (Γ.u i)) = 0 := (Γ.stationary D').1 hst
    have val_fld_5594 : D' f = 0 :=
      MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 (D'.restrictScalars ℚ)
        (by rintro _ ⟨j, rfl⟩; exact hu j) ((Γ.closure f).1 ⟨⟨f, hf⟩, rfl⟩)
    have h1 := hD' f₀
    rw [show algebraMap K₀ Ω f₀ = K₀.val f₀ from rfl, hf₀, val_fld_5594] at h1
    exact (algebraMap K₀ Ω).injective (h1.symm.trans (map_zero _).symm)
  have h_mem_hyp_514 : f₀ ∈ CK := hCK f₀ h_step_hyp_14332
  have hstab : S.artinGaloisDef_1462 P = S.artinGaloisDef_1462 P₀ := by
    rw [← hP₀, MatrixLinearNs708.artinGaloisDef_1462, MatrixLinearNs708.artinGaloisDef_1462, S.matrix_linear_eq_lem_944]
  have hHs : H ≤ S.artinGaloisDef_1462 P₀ := hstab ▸ hH
  obtain ⟨T, hT⟩ := MatrixLinearNs708.CoreArithmeticNs18.core_arithmetic_prop_lem_1742 S hgen
  set τ : K₀ →ₐ[S.E] K₀ := (T (.ofAdd ⟨s, hHs hs⟩) : K₀ →ₐ[S.E] K₀)
  have hτ : S.G.map S.homogeneous (τ.restrictScalars S.k) P₀ = P₀ + S.const K₀ s := hT ⟨s, hHs hs⟩
  have h_le_hyp_7494 : τ f₀ = f₀ :=
    ArtinGaloisNs1372.artin_galois_prop_lem_900 S hgen hHs log_height_le_lem_26 h_eq_hyp_3726 h_step_hyp_61466 CK hN hs τ hτ f₀ h_mem_hyp_514
  have hrel : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval h_poly_hyp_58 q = 0 → eval x q = 0 := fun q hq => by
    rw [← aeval_eq_eval]
    exact hx q (by rw [← hcoe, hq, map_zero])
  have h_step_hyp_25058 : eval x b' ≠ 0 := by rwa [← aeval_eq_eval, ArtinGaloisNs10.polynomial_rings_eq_of_mvpoly_poly_lem_1264]
  have h_ne_zero_hyp_1382 : eval y b' ≠ 0 := by rwa [← aeval_eq_eval, ArtinGaloisNs10.polynomial_rings_eq_of_mvpoly_poly_lem_1264]
  have key := ArtinGaloisNs1372.polynomial_rings_prop_of_mvpoly_poly_lem_448 S h_step_hyp_10216 h_step_hyp_48264 τ hτ h_le_hyp_7494 hp hrel hy hyo h_step_hyp_25058 h_ne_zero_hyp_1382
  simp only [← aeval_eq_eval, a', b', ArtinGaloisNs10.polynomial_rings_eq_of_mvpoly_poly_lem_1264] at key
  exact key

end Corollaries.LogCotangent.ArtinGaloisNs2394
