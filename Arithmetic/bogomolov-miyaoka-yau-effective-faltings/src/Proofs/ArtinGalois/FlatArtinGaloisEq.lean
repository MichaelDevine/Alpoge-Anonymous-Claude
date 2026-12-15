import Proofs.WittSubspace.FlatExt

noncomputable section
namespace Arithmetic2.Flat
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.AllDegreesForm

namespace ArtinGaloisNs432

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type}

theorem artin_galois_eq_of_mvpoly_poly_lem_42 {A B σ : Type} [CommRing A] [CommRing B] (k : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : k (eval₂ (Int.castRingHom A) g f) = eval₂ (Int.castRingHom B) (k ∘ g) f := by
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem coeff_eq_lem_622 (l : ι) (j : ℕ) :
    (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff j = if h : j < n then X ⟨(l, j), h⟩ else 0 := rfl

theorem coeff_eq_lem_544 {S : Type} [CommRing S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (z : ArtinGaloisNs1088 p ι S) (v : ConvexMeasureNs106 fun _ : ι => n) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) z (X v) = (z v.1.1).coeff v.1.2 := by
  simp [ev]

theorem coeff_eq_of_mvpoly_poly_lem_78 (z : ι → WittSubspaceNs46 p) (f : MvPolynomial ι ℤ) {j : ℕ} (hj : j < n) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) z ((symbol p n f).coeff j) = (aeval z f).coeff j := by
  have h1 : ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) z ((symbol p n f).coeff j) =
      (WittVector.map (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) z).toRingHom (symbol p n f)).coeff j :=
    (WittVector.map_coeff _ _ _).symm
  have key : ∀ w : WittSubspaceNs46 p, w.coeff j = (WittVector.truncate (p := p) n w).coeff ⟨j, hj⟩ := fun w =>
    (WittVector.coeff_truncate w ⟨j, hj⟩).symm
  rw [h1, key, key (aeval z f), symbol, artin_galois_eq_of_mvpoly_poly_lem_42, artin_galois_eq_of_mvpoly_poly_lem_42, aeval_def, algebraMap_int_eq,
    artin_galois_eq_of_mvpoly_poly_lem_42]
  congr 2
  funext l
  ext i
  simp only [Function.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, coeff_eq_lem_622, dif_pos i.2]
  exact coeff_eq_lem_544 z ⟨(l, i), i.2⟩

theorem coeff_eq_of_mvpoly_poly_lem_136 (f : MvPolynomial ι ℤ) : mvpolyPolySubmoduleDef_26 p n f =
    eval₂ (Int.castRingHom _) (fun l => (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff 0 ^ p ^ (n - 1)) f := by
  rw [mvpolyPolySubmoduleDef_26, IsPolynomialRingsExistsPred102, aeval_def, eval₂_map]
  congr 1

theorem coeff_eq_of_mvpoly_poly_lem_306 (hn : 0 < n) (z : ι → WittSubspaceNs46 p) (f : MvPolynomial ι ℤ) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) z (mvpolyPolySubmoduleDef_26 p n f) = (aeval z f).coeff 0 ^ p ^ (n - 1) := by
  haveI : CharP (MatrixLinearNs370.AlgClosureLoc6 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (MatrixLinearNs370.AlgClosureLoc6 p)).injective p
  have h1 : (aeval z f).coeff 0 ^ p ^ (n - 1) =
      iterateFrobenius (MatrixLinearNs370.AlgClosureLoc6 p) p (n - 1) (WittVector.constantCoeff (aeval z f)) := by
    rw [iterateFrobenius_def]
    rfl
  have h2 := artin_galois_eq_of_mvpoly_poly_lem_42 (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) z).toRingHom
    (fun l => (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff 0 ^ p ^ (n - 1)) f
  rw [h1, coeff_eq_of_mvpoly_poly_lem_136, aeval_def, algebraMap_int_eq, artin_galois_eq_of_mvpoly_poly_lem_42, artin_galois_eq_of_mvpoly_poly_lem_42]
  refine h2.trans ?_
  congr 1
  funext l
  change ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) z ((threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff 0 ^ p ^ (n - 1)) =
    iterateFrobenius (MatrixLinearNs370.AlgClosureLoc6 p) p (n - 1) ((z l).coeff 0)
  rw [map_pow, coeff_eq_lem_622, dif_pos hn, iterateFrobenius_def]
  exact congrArg (· ^ p ^ (n - 1)) (coeff_eq_lem_544 z ⟨(l, 0), hn⟩)

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_108 {κ : Type} {k : ℕ} {ρ : κ → MvPolynomial ι ℤ} (z : ι → WittSubspaceNs46 p) (hz : ∀ i, aeval z (ρ i) = 0)
    {P : ConvexMeasureNs280 p n ι} (hP : P ∈ submodulePrimeDef_6 p n k ρ) : ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) z P = 0 := by
  have hle : submodulePrimeDef_6 p n k ρ ≤ LinearMap.ker (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) z).toLinearMap := by
    rw [submodulePrimeDef_6]
    refine Submodule.mul_le.2 fun a ha b _ => ?_
    rw [submoduleAbsDef_20, Submodule.mem_map] at ha
    obtain ⟨G, hG, rfl⟩ := ha
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_mul, AlgHom.toLinearMap_apply]
    have hcomp : ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) z (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n)
        (fun i => symbol p n (ρ i)) G) = aeval (fun _ => (0 : MatrixLinearNs370.AlgClosureLoc6 p)) G := by
      rw [ev, ← AlgHom.comp_apply, ev, comp_aeval]
      congr 2
      funext v
      exact (coeff_eq_of_mvpoly_poly_lem_78 (n := n) (j := v.1.2) z (ρ v.1.1) v.2).trans (by rw [hz, WittVector.zero_coeff])
    rw [hcomp, aeval_zero', Algebra.algebraMap_self, RingHom.id_apply]
    have h0 : constantCoeff G = 0 := by
      rw [constantCoeff_eq]
      by_contra h
      have hs := ((mem_restrictSupport_iff _).1 hG.1) (mem_support_iff.2 h)
      simp [deg_ne_lem] at hs
      exact absurd hs (by norm_num)
    rw [h0, zero_mul]
  exact hle hP

theorem artin_galois_eq_lem_1168 {Φ Ψ : Type} (z' : Ext ι Φ Ψ → WittSubspaceNs46 p) (P : ConvexMeasureNs280 p n ι) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ => n) z' (extend_2 p n P) = ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (fun l => z' (.inl l)) P := by
  have h : (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ => n) z').comp
      (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) fun l => threeSiteGhzOrWittVar p (fun _ : Ext ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl l)) =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) fun l => z' (.inl l) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, coeff_eq_lem_544, coeff_eq_lem_622, dif_pos v.2, coeff_eq_lem_544]
    exact coeff_eq_lem_544 z' _
  exact AlgHom.congr_fun h P

end ArtinGaloisNs432

theorem artin_galois_eq_lem_1682 : ArtinGaloisNs432 := by
  intro p _ n k ι κ ρ z hn
  exact ⟨fun f => ArtinGaloisNs432.coeff_eq_of_mvpoly_poly_lem_306 hn z f, fun f j hj => ArtinGaloisNs432.coeff_eq_of_mvpoly_poly_lem_78 z f hj,
    fun hz P hP => ArtinGaloisNs432.artin_galois_eq_zero_of_mvpoly_poly_lem_108 z hz hP, fun Φ Ψ z' P => ArtinGaloisNs432.artin_galois_eq_lem_1168 z' P⟩

end Arithmetic2.Flat
