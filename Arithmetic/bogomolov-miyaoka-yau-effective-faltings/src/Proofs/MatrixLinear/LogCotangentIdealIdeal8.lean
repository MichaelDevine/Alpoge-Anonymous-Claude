module
public import Proofs.PolynomialRings.LogCotangentWittPrimeExists
public import Proofs.PolynomialRings.LogCotangentSchemesCurvesIff
public import Proofs.MatrixLinear.LogCotangentPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace MatrixLinearNs1984

def idealIdealDef_8 {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) :
    Ideal (MvPolynomial (Fin (n + 1)) k) :=
  Ideal.span (insert (MvPolynomial.X b - 1) (Set.range σ))

def mvpolyPolyDef_1050 {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) {R : Type} [CommRing R]
    [Algebra k R] (x : Fin (n + 1) → R) (hxb : x b = 1) (hx : ∀ j, aeval x (σ j) = 0) :
    MvPolynomial (Fin (n + 1)) k ⧸ idealIdealDef_8 σ b →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ (aeval x) fun a ha => by
    have hle : idealIdealDef_8 σ b ≤ RingHom.ker (aeval x : MvPolynomial (Fin (n + 1)) k →ₐ[k] R) := by
      rw [idealIdealDef_8, Ideal.span_le]
      rintro _ (rfl | ⟨j, rfl⟩)
      · exact RingHom.mem_ker.2 (by simp [hxb])
      · exact RingHom.mem_ker.2 (hx j)
    exact RingHom.mem_ker.1 (hle ha)

theorem ideal_eq_of_mvpoly_poly_lem_38 {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) {R : Type}
    [CommRing R] [Algebra k R] (x : Fin (n + 1) → R) (hxb : x b = 1) (hx : ∀ j, aeval x (σ j) = 0)
    (p : MvPolynomial (Fin (n + 1)) k) : mvpolyPolyDef_1050 σ b x hxb hx (Ideal.Quotient.mk _ p) = aeval x p :=
  rfl

theorem wittSubspaceDef_616 {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) :
    (Ideal.Quotient.mk (idealIdealDef_8 σ b) (MvPolynomial.X b) = 1) ∧
      ∀ j, aeval (fun l => Ideal.Quotient.mk (idealIdealDef_8 σ b) (MvPolynomial.X l)) (σ j) = 0 := by
  refine ⟨?_, fun j => ?_⟩
  · rw [← map_one (Ideal.Quotient.mk (idealIdealDef_8 σ b)), Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  · rw [← PolynomialRingsNs1204.ideal_eq_of_mvpoly_poly_lem_56, aeval_X_left_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)

theorem core_arithmetic_prop_lem_2340 {T : PolynomialRingsNs1094 ρ} (hT : ∀ j, T.IsChart j) {t : ℕ} (E : PolynomialRingsNs1118 T t)
    (b : Fin (r + 1)) : ∃ (m : ℕ) (g a : Fin m → MvPolynomial (Fin (r + 1)) k),
      (∀ (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R), x b = 1 → (∀ j, aeval x (ρ j) = 0) →
        ∑ i, aeval x (a i) * aeval x (g i) = 1) ∧
      ∀ i (R : Type) [CommRing R] [Algebra k R] (P : T.ArtinGaloisNs1088 R) (x : Fin (r + 1) → R), T.ArtinGaloisNs1958 P b x →
        IsUnit (aeval x (g i)) → ∃ Q : E.ArtinGaloisNs1088 R, E.proj Q = P := by
  classical
  obtain ⟨h_step_hyp_40044, hx₀⟩ := wittSubspaceDef_616 ρ b
  obtain ⟨P₀, hP₀⟩ := T.schemes_curves_exists_lem_120 (hT b) h_step_hyp_40044 hx₀
  obtain ⟨s, hs, hQ⟩ := E.lift P₀
  obtain ⟨t', primeSpectrumIdealPrimeDef, core_arithmetic_eq_lem_1284⟩ := Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).1 hs)
  obtain ⟨c, hc⟩ := Submodule.mem_span_finset'.1 core_arithmetic_eq_lem_1284
  let e := t'.equivFin
  refine ⟨t'.card, fun i => (Ideal.Quotient.mk_surjective (e.symm i).1).choose,
    fun i => (Ideal.Quotient.mk_surjective (c (e.symm i))).choose, ?_, ?_⟩
  · intro R _ _ x hxb hx
    have key : ∀ p, aeval x p = mvpolyPolyDef_1050 ρ b x hxb hx (Ideal.Quotient.mk _ p) := fun p => rfl
    simp only [key, (Ideal.Quotient.mk_surjective _).choose_spec]
    rw [← map_one (mvpolyPolyDef_1050 ρ b x hxb hx), ← hc, map_sum]
    simp only [smul_eq_mul, map_mul]
    exact Fintype.sum_equiv e.symm _ _ fun i => rfl
  · intro i R _ _ P x hx hu
    obtain ⟨hxb, h_lt_hyp_2280⟩ := T.matrix_linear_iff_lem_538 hx
    obtain ⟨Q, hQ'⟩ := hQ _ (primeSpectrumIdealPrimeDef (e.symm i).2)
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : IsUnit (mvpolyPolyDef_1050 ρ b x hxb h_lt_hyp_2280 (e.symm i).1) := by
      rw [← (Ideal.Quotient.mk_surjective (e.symm i).1).choose_spec, ideal_eq_of_mvpoly_poly_lem_38]
      exact hu
    let φ := IsLocalization.Away.liftAlgHom (S := Localization.Away (e.symm i).1) _ matrix_linear_eq_of_mvpoly_poly_lem_12
    have hφ : φ.comp (IsScalarTower.toAlgHom k _ (Localization.Away (e.symm i).1)) =
        mvpolyPolyDef_1050 ρ b x hxb h_lt_hyp_2280 := by
      ext a
      simp [φ, IsLocalization.Away.liftAlgHom_apply]
    refine ⟨E.map φ Q, ?_⟩
    rw [E.proj_map, hQ', T.map_map, hφ]
    have h := T.abelian_heights_iff_lem_144 (mvpolyPolyDef_1050 ρ b x hxb h_lt_hyp_2280) hP₀
    have hxx : (fun l => mvpolyPolyDef_1050 ρ b x hxb h_lt_hyp_2280 (Ideal.Quotient.mk _ (MvPolynomial.X l))) = x :=
      funext fun l => by rw [ideal_eq_of_mvpoly_poly_lem_38, aeval_X]
    rw [hxx] at h
    exact T.ext h hx

def polynomialRingsDef_36 (F : PolynomialRingsNs1204 ρ) (hρ : Homogeneous2 ρ) {T : PolynomialRingsNs1094 ρ} (hT : ∀ j, T.IsChart j) {t : ℕ}
    (E : PolynomialRingsNs1118 T t) : PolynomialRingsNs1118 (F.group hρ T hT) t where
  ArtinGaloisNs1088 := E.ArtinGaloisNs1088
  group := E.group
  map := E.map
  map_id := E.map_id
  map_map := E.map_map
  proj := E.proj
  proj_map := E.proj_map
  convexMeasureDef_208 := E.convexMeasureDef_208
  prop_fld_874 := E.prop_fld_874
  inj_eq_fld h := E.inj_eq_fld h
  exact := E.exact
  lift := E.lift

theorem matrix_linear_prop_lem_1898 (F : PolynomialRingsNs1204 ρ) (hρ : Homogeneous2 ρ) {T : PolynomialRingsNs1094 ρ} (hT : ∀ j, T.IsChart j)
    {t : ℕ} (E : PolynomialRingsNs1118 T t)
    (hE : ∀ d (R : Type) [CommRing R] [Algebra k R] (P : T.ArtinGaloisNs1088 R) (x : Fin (r + 1) → R), T.ArtinGaloisNs1958 P (F.artin_galois_eq_lem_7100 d) x →
      IsUnit (aeval x (F.Φ d)) → ∃ Q : E.ArtinGaloisNs1088 R, E.proj Q = P) :
    (polynomialRingsDef_36 F hρ hT E).IsWittPrimeExistsPred10 := by
  intro d
  obtain ⟨h_diff_hyp_86, hz⟩ := wittSubspaceDef_616 F.mvpoly_poly_exists_lem_6 d
  obtain ⟨P₀, hP₀⟩ := (F.group hρ T hT).schemes_curves_exists_lem_120 trivial h_diff_hyp_86 hz
  obtain ⟨-, x, u, hx, hzu⟩ := id hP₀
  have hu : IsUnit (aeval x (F.Φ d)) := IsUnit.of_mul_eq_one_right u (by rw [← hzu d]; exact h_diff_hyp_86)
  obtain ⟨Q₀, h_step_hyp_43780⟩ := hE d _ P₀ x hx hu
  refine ⟨fun R _ _ z => E.map (mvpolyPolyDef_1050 F.mvpoly_poly_exists_lem_6 d z.1 z.2.1 z.2.2) Q₀, ?_, ?_⟩
  · intro R _ _ z
    change (F.group hρ T hT).ArtinGaloisNs1958 (E.proj (E.map _ Q₀)) d z.1
    rw [E.proj_map, h_step_hyp_43780]
    have h := (F.group hρ T hT).abelian_heights_iff_lem_144 (mvpolyPolyDef_1050 F.mvpoly_poly_exists_lem_6 d z.1 z.2.1 z.2.2) hP₀
    have h_eq_hyp_7932 : (fun l => mvpolyPolyDef_1050 F.mvpoly_poly_exists_lem_6 d z.1 z.2.1 z.2.2 (Ideal.Quotient.mk _ (MvPolynomial.X l))) = z.1 :=
      funext fun l => by rw [ideal_eq_of_mvpoly_poly_lem_38, aeval_X]
    rw [h_eq_hyp_7932] at h
    exact h
  · intro R S _ _ _ _ f z y hzy
    change E.map f (E.map _ Q₀) = E.map _ Q₀
    rw [E.map_map]
    have hcomp : f.comp (mvpolyPolyDef_1050 F.mvpoly_poly_exists_lem_6 d z.1 z.2.1 z.2.2) = mvpolyPolyDef_1050 F.mvpoly_poly_exists_lem_6 d y.1 y.2.1 y.2.2 := by
      apply Ideal.Quotient.algHom_ext k
      apply MvPolynomial.algHom_ext
      intro l
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ideal_eq_of_mvpoly_poly_lem_38, aeval_X, hzy l]
    rw [hcomp]

theorem matrix_linear_nonempty_of_mvpoly_poly_lem {T : PolynomialRingsNs1094 ρ} {m : Fin (r + 1) → ℕ} (a g : ∀ b, Fin (m b) → MvPolynomial (Fin (r + 1)) k)
    (hga : ∀ b (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R), x b = 1 → (∀ j, aeval x (ρ j) = 0) →
      ∑ i, aeval x (a b i) * aeval x (g b i) = 1) : Nonempty (Σ b, Fin (m b)) := by
  obtain ⟨j, x, hx⟩ := T.cover (0 : T.ArtinGaloisNs1088 k)
  obtain ⟨hxj, h_lt_hyp_2280⟩ := T.matrix_linear_iff_lem_538 hx
  have h := hga j k x hxj h_lt_hyp_2280
  rcases Nat.eq_zero_or_pos (m j) with h0 | h0
  · haveI : IsEmpty (Fin (m j)) := by rw [h0]; infer_instance
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h
    exact absurd h zero_ne_one
  · exact ⟨⟨j, ⟨0, h0⟩⟩⟩

end MatrixLinearNs1984

theorem PolynomialRingsNs1118.mvpoly_poly_exists_lem_4 (hρ : Homogeneous2 ρ) {T : PolynomialRingsNs1094 ρ} (hT : ∀ j, T.IsChart j) {t : ℕ}
    (X : PolynomialRingsNs1118 T t) :
    ∃ (r₁ n₁ : ℕ) (ρ₁ : Fin n₁ → MvPolynomial (Fin (r₁ + 1)) k) (T₁ : PolynomialRingsNs1094 ρ₁) (X₁ : PolynomialRingsNs1118 T₁ t)
      (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.ArtinGaloisNs1088 R ≃+ X₁.ArtinGaloisNs1088 R), Homogeneous2 ρ₁ ∧ (∀ j, T₁.IsChart j) ∧
      (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.ArtinGaloisNs1088 R),
        φ S (X.map f P) = X₁.map f (φ R P)) ∧ X₁.IsWittPrimeExistsPred10 := by
  choose m g a hga hlift using MatrixLinearNs1984.core_arithmetic_prop_lem_2340 hT X
  obtain ⟨F, hF⟩ := matrix_linear_exists_of_mvpoly_poly_lem_4 hρ g a hga (MatrixLinearNs1984.matrix_linear_nonempty_of_mvpoly_poly_lem (T := T) a g hga)
  refine ⟨F.r₁, F.mvpolyPolyCardDef_4, F.mvpoly_poly_exists_lem_6, F.group hρ T hT, MatrixLinearNs1984.polynomialRingsDef_36 F hρ hT X,
    fun R _ _ => AddEquiv.refl _, F.ideal_mem_lem_158 hρ, fun _ => trivial, fun _ _ _ _ _ _ _ _ => rfl, ?_⟩
  refine MatrixLinearNs1984.matrix_linear_prop_lem_1898 F hρ hT X fun d R _ _ P x hx hu => ?_
  obtain ⟨i, hi⟩ := hF d
  obtain ⟨h, hh⟩ := hi R x (T.matrix_linear_iff_lem_538 hx).1
  exact hlift _ i R P x hx (isUnit_of_mul_isUnit_left (hh ▸ hu))

end Corollaries.LogCotangent
