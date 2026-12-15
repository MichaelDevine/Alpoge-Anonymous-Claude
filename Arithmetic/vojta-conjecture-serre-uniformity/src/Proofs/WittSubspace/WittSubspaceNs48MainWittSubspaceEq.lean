module
public import Proofs.WittSubspace.WittSubspaceNs48TowerAbelianHeightsLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs48
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V.CoreArithmeticNs174
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80 PolynomialRingsNs1582)

namespace WittSubspaceMainNs2
open WittSubspaceTowerNs

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B)

theorem witt_subspace_eq_lem_3208 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S} {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : IsWittSubspacePropPred52 𝓜 c T Θ v) :
    IsWittSubspacePropPred52 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, abelianHeightsDef_36 (fun g => f (c g)) (fun i => f (T i)) P = f (abelianHeightsDef_36 c T P) := fun P => by
    rw [abelianHeightsDef_36, abelianHeightsDef_36, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, mvpolyPolyDef_1352 (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (mvpolyPolyDef_1352 c T Θ a) := fun a => by
    rw [mvpolyPolyDef_1352, mvpolyPolyDef_1352, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero], fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem witt_subspace_eq_of_mvpoly_poly_lem_422 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : MatrixLinearNs402 I c) : MatrixLinearNs402 I fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _


end Main

section Trunc
variable (p : ℕ) [Fact p.Prime]

theorem mvpoly_poly_eq_lem_1914 {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ} (Q : CoreArithmeticNs16 K dep) :
    ev K dep (threeSiteGhzOrWittVar p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (threeSiteGhzOrWittVar p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [ideal_eq_lem_354, WittSubspaceNs882.witt_coeff_le_lem_6 (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem mvpoly_poly_eq_lem_2270 {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ} (z : ArtinGaloisNs1088 p ι S)
    (Q : CoreArithmeticNs16 K dep) : ev K dep (ArtinGaloisNs1088.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (witt_eq_lem_238 (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def IsIdealAbsLePred : Ideal (CoreArithmeticNs16 S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ deg_ne_lem p 1 J})

abbrev WittSubspaceStruct114 : Type := CoreArithmeticNs16 S (fun _ : Fin s => n) ⧸ IsIdealAbsLePred p S s n t

def wittIdealDef : ArtinGaloisNs1088 p (Fin s) (WittSubspaceStruct114 p S s n t) := ArtinGaloisNs1088.map (Ideal.Quotient.mk _) (threeSiteGhzOrWittVar p _ S)

def wittMvpolyPolyDef_54 : WittVector p S →+* WittVector p (WittSubspaceStruct114 p S s n t) := WittVector.map (algebraMap S _)

variable {p S s n t}

theorem mvpoly_poly_ideal_eq_lem_140 {K : Type} [CommRing K] [Algebra K S] (Q : CoreArithmeticNs16 K fun _ : Fin s => n) :
    ev K _ (wittIdealDef p S s n t) Q = Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← mvpoly_poly_eq_lem_1914 p]
  exact (witt_eq_lem_238 (Ideal.Quotient.mkₐ K (IsIdealAbsLePred p S s n t)) (threeSiteGhzOrWittVar p _ S) Q).symm

theorem ideal_coeff_le_lem (x : S) : Ideal.Quotient.mk (IsIdealAbsLePred p S s n t) (C x) = algebraMap S (WittSubspaceStruct114 p S s n t) x := rfl

theorem coeff_eq_of_ideal_lem_2 {P P' : CoreArithmeticNs16 S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (IsIdealAbsLePred p S s n t) P = Ideal.Quotient.mk _ P') {J : CombinatoricsGraphNs4 fun _ : Fin s => n}
    (matrix_eq_zero_lem_168 : deg_ne_lem p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, IsIdealAbsLePred, mem_ideal_span_monomial_image] at h
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 coeff_ne_zero_of_val_lem)
  have : deg_ne_lem p 1 J' ≤ deg_ne_lem p 1 J := by
    rw [← add_tsub_cancel_of_le hle, witt_subspace_le_lem_1044]
    exact le_add_of_nonneg_right (witt_subspace_le_lem_98 (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ deg_ne_lem p 1 J' := hJ'
  linarith
end Trunc

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : WittSubspaceNs76 Φ B s)

variable (n) in
def wittDef_30 (v : ArtinGaloisNs1088 p Φ S) (u : Bool → (WittVector p S)ˣ) :
    CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) (fun _ : TowerConstants Φ s => n) →ₐ[K] S :=
  aevalTower (ev K _ v) fun x => (κ.tower 𝓜 v u x.1.1).coeff x.1.2

variable (t) in
def wittDef_48 (v : ArtinGaloisNs1088 p Φ S) (u : Bool → (WittVector p S)ˣ) :
    (CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : TowerConstants Φ s => n) fun _ : Fin s => n) →ₐ[K] WittSubspaceStruct114 p S s n t :=
  (Ideal.Quotient.mkₐ K _).comp (mapAlgHom (wittDef_30 𝓜 n κ v u))

theorem witt_mvpoly_poly_eq_lem_18 (v : ArtinGaloisNs1088 p Φ S) (u : Bool → (WittVector p S)ˣ) (P : CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : Fin s => n) :
    wittDef_48 𝓜 t κ v u (MvPolynomial.map C P) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (WittSubspaceStruct114 p S s n t)) (v f)).toRingHom
        (fun x : ConvexMeasureNs106 (fun _ : Fin s => n) => (wittIdealDef p S s n t x.1.1).coeff x.1.2) P := by
  have h : (wittDef_48 (K := K) (n := n) 𝓜 t κ v u).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (WittSubspaceStruct114 p S s n t)) (v f)).toRingHom
        (fun x : ConvexMeasureNs106 (fun _ : Fin s => n) => (wittIdealDef p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [wittDef_48, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, wittDef_30, aevalTower_C,
        Ideal.Quotient.mkₐ_eq_mk, ideal_coeff_le_lem]
      exact (witt_eq_lem_238 (IsScalarTower.toAlgHom K S (WittSubspaceStruct114 p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [wittDef_48, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk, wittIdealDef, ArtinGaloisNs1088.map,
        WittVector.map_coeff, WittSubspaceNs882.witt_coeff_le_lem_6]
  exact DFunLike.congr_fun h P

def wittSubspaceDef_896 {A : Type} [CommRing A] [Algebra K A] (ρ : ArtinGaloisNs1088 p Φ (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : Fin s => n))
    (w : ArtinGaloisNs1088 p Φ A) (ε : ArtinGaloisNs1088 p (Fin s) A) : ArtinGaloisNs1088 p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : ConvexMeasureNs106 (fun _ : Fin s => n) => (ε x.1.1).coeff x.1.2) (ρ f)

theorem witt_prop_lem_8 (v : ArtinGaloisNs1088 p Φ S) (u : Bool → (WittVector p S)ˣ)
    (ρ : ArtinGaloisNs1088 p Φ (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : Fin s => n)) (f : Φ) :
    WittVector.map (wittDef_48 (K := K) (n := n) 𝓜 t κ v u).toRingHom (wittSubspaceDef_610 p n ρ f) =
      wittSubspaceDef_896 ρ (fun g => wittMvpolyPolyDef_54 p S s n t (v g)) (wittIdealDef p S s n t) f := by
  rw [wittSubspaceDef_610, map_add, map_one, wittSubspaceDef_896]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact witt_mvpoly_poly_eq_lem_18 𝓜 κ v u _

theorem witt_prop_lem_10 (v : ArtinGaloisNs1088 p Φ S) (u : Bool → (WittVector p S)ˣ) (i : TowerConstants Φ s) :
    WittVector.truncate n (WittVector.map (wittDef_48 (K := K) (n := n) 𝓜 t κ v u).toRingHom
      (wittSubspaceDef_658 p n i)) = WittVector.truncate n (wittMvpolyPolyDef_54 p S s n t (κ.tower 𝓜 v u i)) := by
  refine WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun j hj => ?_
  rw [WittVector.map_coeff, wittMvpolyPolyDef_54, WittVector.map_coeff, wittSubspaceDef_658, ArtinGaloisNs1088.map, WittVector.map_coeff,
    WittSubspaceNs882.witt_coeff_eq_lem_34 (dep := fun _ : TowerConstants Φ s => n) hj, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, wittDef_48, AlgHom.comp_apply,
    mapAlgHom_apply, map_C, RingHom.coe_coe, wittDef_30, aevalTower_X, Ideal.Quotient.mkₐ_eq_mk, ideal_coeff_le_lem]
  rfl
end Main

end WittSubspaceMainNs2

open WittSubspaceMainNs2 WittSubspaceTowerNs in
theorem witt_subspace_eq_lem_606 : IsWittSubspaceEqPred170 := by
  intro wittWittDef_4 clear γ Φ B _ s 𝓜 I tensorLiouvilleDef_128 hcomp n t hn
  obtain ⟨N, hN⟩ := wittWittDef_4 γ Φ B s 𝓜 I tensorLiouvilleDef_128 hcomp
  refine ⟨n * N * t, fun p _ c hc κ l E k Q R hR hF J matrix_eq_zero_lem_168 => ?_⟩
  obtain ⟨ρ, hρ, h_step_hyp_50860⟩ := hN p (MatrixLinearNs370.AlgClosureLoc6 p) n (t + 1) c hn hc
  have hG := witt_subspace_mem_of_coeff_lem_24 𝓜 (κ := κ) hn (N : ℝ) ρ (fun f j hj J => (hρ f j hj).2 J) l E k R hR
  have hH : ∀ a, ((wittSubspaceDef_522 p 𝓜 κ n l E ρ R).coeff J).coeff a ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((N * t : ℕ) : ℝ) ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < primeDef_202 p a → ((wittSubspaceDef_522 p 𝓜 κ n l E ρ R).coeff J).coeff a = 0) :=
    fun a => ⟨supp_iff_lem_50.2 fun b hb => ((supp_iff_lem_50.1 (hG J a).1) b hb).trans (by
      push_cast
      exact mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 (Nat.cast_nonneg N)), (hG J a).2⟩
  obtain ⟨R', h_eq_hyp_4678, h_step_hyp_39530⟩ := witt_mem_of_coeff_lem (𝓜 := 𝓜) (κ := κ) clear hn (N * t) k _ hH
  refine ⟨R', by rwa [← Nat.mul_assoc] at h_eq_hyp_4678, ?_⟩
  intro S _ _ T Θ v u c' h1 h2 h3
  have hc' : ∀ g, wittMvpolyPolyDef_54 p S s n t (c' g) =
      WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (WittSubspaceStruct114 p S s n t)) (c g) := fun g => by
    ext j
    simp only [wittMvpolyPolyDef_54, c', WittVector.map_coeff]
    exact (IsScalarTower.algebraMap_apply (MatrixLinearNs370.AlgClosureLoc6 p) S (WittSubspaceStruct114 p S s n t) _).symm
  have matrix_linear_exists_lem_288 := witt_subspace_eq_lem_3208 𝓜 (wittMvpolyPolyDef_54 p S s n t) (c := c') ⟨h1, h2, h3⟩
  simp only [hc'] at matrix_linear_exists_lem_288
  have h_step_hyp_24152 : ∀ J' : CombinatoricsGraphNs4 fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ deg_ne_lem p 1 J' →
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittIdealDef p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
    rw [mvpoly_poly_ideal_eq_lem_140, map_monomial, map_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
  obtain ⟨witt_fld, v', h_step_hyp_36812, hv'⟩ := h_step_hyp_50860 (WittSubspaceStruct114 p S s n t) (fun i => wittMvpolyPolyDef_54 p S s n t (T i))
    (wittIdealDef p S s n t) (wittMvpolyPolyDef_54 p S s n t Θ) (fun f => wittMvpolyPolyDef_54 p S s n t (v f)) matrix_linear_exists_lem_288 h_step_hyp_24152
  have sumDef_264 := hF (WittSubspaceStruct114 p S s n t) ((fun i => wittMvpolyPolyDef_54 p S s n t (T i)) + wittIdealDef p S s n t) witt_fld v'
    (fun b => Units.map (wittMvpolyPolyDef_54 p S s n t) (u b)) h_step_hyp_36812.1 h_step_hyp_36812.2.1 h_step_hyp_36812.2.2
  have hv'' : ∀ f, PolynomialRingsNs1582 n (v' f) (((fun f => wittMvpolyPolyDef_54 p S s n t (v f)) *
      wittSubspaceDef_896 ρ (fun f => wittMvpolyPolyDef_54 p S s n t (v f)) (wittIdealDef p S s n t)) f) := hv'
  have hg0 : (κ.wittSubspaceDef_534 𝓜 l E v' (fun b => Units.map (wittMvpolyPolyDef_54 p S s n t) (u b))).coeff 0 =
      algebraMap S _ ((κ.wittSubspaceDef_534 𝓜 l E v u).coeff 0) *
        (κ.wittSubspaceDef_534 𝓜 l E (wittSubspaceDef_896 ρ (fun f => wittMvpolyPolyDef_54 p S s n t (v f)) (wittIdealDef p S s n t)) 1).coeff 0 := by
    have e : (κ.wittSubspaceDef_534 𝓜 l E v' (fun b => Units.map (wittMvpolyPolyDef_54 p S s n t) (u b))).coeff 0 =
        (κ.wittSubspaceDef_534 𝓜 l E ((fun f => wittMvpolyPolyDef_54 p S s n t (v f)) *
          wittSubspaceDef_896 ρ (fun f => wittMvpolyPolyDef_54 p S s n t (v f)) (wittIdealDef p S s n t))
            (fun b => Units.map (wittMvpolyPolyDef_54 p S s n t) (u b))).coeff 0 := by
      rw [witt_coeff_eq_of_prime_lem_12, witt_coeff_eq_of_prime_lem_12, hv'' _ 0 hn, hv'' _ 0 hn]
    rw [e, witt_subspace_eq_lem_3534, witt_subspace_eq_lem_492, WittVector.mul_coeff_zero, wittMvpolyPolyDef_54, WittVector.map_coeff]
  have h_step_hyp_6498 : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (κ.tower 𝓜 v' (fun b => Units.map (wittMvpolyPolyDef_54 p S s n t) (u b))) R =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun i => wittMvpolyPolyDef_54 p S s n t (κ.tower 𝓜 v u i) *
        κ.tower 𝓜 (wittSubspaceDef_896 ρ (fun f => wittMvpolyPolyDef_54 p S s n t (v f)) (wittIdealDef p S s n t)) 1 i) R := by
    have h := combinatorics_graph_eq_of_supp_zmod_lem_2 (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := fun _ : TowerConstants Φ s => n)
      (fun i => witt_eq_of_prime_lem_12 𝓜 κ n (fun b => Units.map (wittMvpolyPolyDef_54 p S s n t) (u b))
        (fun g => WittSubspaceNs882.witt_coeff_iff_lem_8.2 (hv'' g)) i)
    rw [h, abelian_heights_le_lem_24, show κ.tower 𝓜 (fun f => wittMvpolyPolyDef_54 p S s n t (v f)) (fun b => Units.map (wittMvpolyPolyDef_54 p S s n t) (u b))
      = fun i => wittMvpolyPolyDef_54 p S s n t (κ.tower 𝓜 v u i) from funext (witt_subspace_eq_lem_400 𝓜 κ _ v u)]
    rfl
  have h_step_hyp_57484 : wittDef_48 𝓜 t κ v u (wittSubspaceDef_522 p 𝓜 κ n l E ρ R) =
      (κ.wittSubspaceDef_534 𝓜 l E (wittSubspaceDef_896 ρ (fun f => wittMvpolyPolyDef_54 p S s n t (v f)) (wittIdealDef p S s n t)) 1).coeff 0 ^
          p ^ (n - 1) * ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun i => wittMvpolyPolyDef_54 p S s n t (κ.tower 𝓜 v u i) *
        κ.tower 𝓜 (wittSubspaceDef_896 ρ (fun f => wittMvpolyPolyDef_54 p S s n t (v f)) (wittIdealDef p S s n t)) 1 i) R := by
    have hw : (fun f => WittVector.map (wittDef_48 (K := MatrixLinearNs370.AlgClosureLoc6 p) (n := n) 𝓜 t κ v u).toRingHom (wittSubspaceDef_610 p n ρ f)) =
        wittSubspaceDef_896 ρ (fun f => wittMvpolyPolyDef_54 p S s n t (v f)) (wittIdealDef p S s n t) :=
      funext fun f => witt_prop_lem_8 𝓜 κ v u ρ f
    have h_witt_eq_hyp_10 : (fun b => Units.map (WittVector.map (p := p) (wittDef_48 (K := MatrixLinearNs370.AlgClosureLoc6 p) (n := n) 𝓜 t κ v u).toRingHom :
        WittVector p (CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Φ => n) fun _ : TowerConstants Φ s => n) fun _ : Fin s => n) →*
          WittVector p (WittSubspaceStruct114 p S s n t))
        ((1 : Bool → (WittVector p (CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Φ => n) fun _ : TowerConstants Φ s => n)
          fun _ : Fin s => n))ˣ) b)) = 1 := funext fun b => by simp
    have e1 : wittDef_48 𝓜 t κ v u ((κ.wittSubspaceDef_534 𝓜 l E (wittSubspaceDef_610 p n ρ) 1).coeff 0) =
        (WittVector.map (wittDef_48 (K := MatrixLinearNs370.AlgClosureLoc6 p) (n := n) 𝓜 t κ v u).toRingHom (κ.wittSubspaceDef_534 𝓜 l E (wittSubspaceDef_610 p n ρ) 1)).coeff 0 :=
      (WittVector.map_coeff _ _ _).symm
    rw [wittSubspaceDef_522, map_mul, map_pow, e1, ← witt_subspace_eq_lem_492, hw, h_witt_eq_hyp_10, witt_eq_lem_238]
    congr 1
    refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := fun _ : TowerConstants Φ s => n) fun i => ?_) R
    simp only [ArtinGaloisNs1088.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [witt_prop_lem_10, ← witt_subspace_eq_lem_400 𝓜 κ (WittVector.map (p := p)
      (wittDef_48 (K := MatrixLinearNs370.AlgClosureLoc6 p) (n := n) 𝓜 t κ v u).toRingHom) (wittSubspaceDef_610 p n ρ) 1 i, hw, h_witt_eq_hyp_10]
  have hL : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ ((fun i => wittMvpolyPolyDef_54 p S s n t (T i)) + wittIdealDef p S s n t) Q =
      Ideal.Quotient.mk _ (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (ArtinGaloisNs1088.map C T + threeSiteGhzOrWittVar p _ S) Q) := by
    have e : (fun i => wittMvpolyPolyDef_54 p S s n t (T i)) + wittIdealDef p S s n t =
        ArtinGaloisNs1088.map (Ideal.Quotient.mkₐ (MatrixLinearNs370.AlgClosureLoc6 p) (IsIdealAbsLePred p S s n t) :
          (CoreArithmeticNs16 S fun _ : Fin s => n) →+* WittSubspaceStruct114 p S s n t)
          (ArtinGaloisNs1088.map C T + threeSiteGhzOrWittVar p _ S) := by
      rw [ArtinGaloisNs1088.witt_eq_lem_4]
      congr 1
    rw [e, ← witt_eq_lem_238, Ideal.Quotient.mkₐ_eq_mk]
  have h_coeff_eq_hyp_4 : (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (ArtinGaloisNs1088.map C T + threeSiteGhzOrWittVar p _ S) Q).coeff J = ev (MatrixLinearNs370.AlgClosureLoc6 p) _ T (D p _ J Q) := by
    classical
    rw [deriv_sum_eq_of_mvpoly_poly_lem_4 (ArtinGaloisNs1088.map C T) (threeSiteGhzOrWittVar p _ S) Q (s := insert J (core_arithmetic_eq_of_prime_lem_4 p _ (MatrixLinearNs370.AlgClosureLoc6 p) Q).support)
      (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
    · rw [mvpoly_poly_eq_lem_1914, map_monomial, map_one, mvpoly_poly_eq_lem_2270, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
    · intro I _ hI
      rw [mvpoly_poly_eq_lem_1914, map_monomial, map_one, mvpoly_poly_eq_lem_2270, coeff_C_mul, coeff_monomial, if_neg hI, mul_zero]
    · intro h
      exact absurd (Finset.mem_insert_self _ _) h
  have artin_galois_eq_lem_782 : Ideal.Quotient.mk (IsIdealAbsLePred p S s n t) (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (ArtinGaloisNs1088.map C T + threeSiteGhzOrWittVar p _ S) Q) =
      Ideal.Quotient.mk _ (C ((κ.wittSubspaceDef_534 𝓜 l E v u).coeff 0 ^ p ^ (n - 1)) *
        MvPolynomial.map (wittDef_30 (K := MatrixLinearNs370.AlgClosureLoc6 p) 𝓜 n κ v u :
          (CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Φ => n) fun _ : TowerConstants Φ s => n) →+* S) (wittSubspaceDef_522 p 𝓜 κ n l E ρ R)) := by
    rw [← hL, sumDef_264, hg0, h_step_hyp_6498, map_mul, ideal_coeff_le_lem, map_pow, mul_pow, mul_assoc]
    congr 1
    rw [← h_step_hyp_57484]
    rfl
  have hcoeff : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ T (D p _ J Q) = (κ.wittSubspaceDef_534 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) *
      aevalTower (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ v) (fun x => (κ.tower 𝓜 v u x.1.1).coeff x.1.2)
        ((wittSubspaceDef_522 p 𝓜 κ n l E ρ R).coeff J) := by
    have := coeff_eq_of_ideal_lem_2 artin_galois_eq_lem_782 matrix_eq_zero_lem_168
    rw [h_coeff_eq_hyp_4, coeff_C_mul, coeff_map] at this
    exact this
  have hh := (tensorLiouvilleDef_128 (WittVector p S) c' T Θ v (witt_subspace_eq_of_mvpoly_poly_lem_422 _ hc) h1 h2 h3).2.1 κ.top
  have hinv : (v κ.top).coeff 0 * (v (𝓜.inv κ.top)).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
  have deriv_coeff_nat_deg_le_lem_6 : (v κ.top ^ (n * N * t)).coeff 0 = (v κ.top).coeff 0 ^ (n * N * t) := by
    simp only [← WittVector.constantCoeff_apply, map_pow]
  have hab : ((v κ.top).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
      ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
    rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow, hinv, one_pow]
  rw [hcoeff, h_step_hyp_39530 S v u, combinatorics_graph_eq_lem_342, WittVector.mul_coeff_zero, deriv_coeff_nat_deg_le_lem_6]
  linear_combination (-((κ.wittSubspaceDef_534 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) * aevalTower (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ v)
    (fun x => (κ.tower 𝓜 v u x.1.1).coeff x.1.2) ((wittSubspaceDef_522 p 𝓜 κ n l E ρ R).coeff J))) * hab

end Arithmetic2.V.WittSubspaceNs48
