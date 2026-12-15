import Proofs.WittSubspace.WittSubspaceNs626WittSubmoduleWitt

section

noncomputable section

namespace ExplicitBounds.WittSubspaceNs626

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Polynomial

variable {p : ℕ} [Fact p.Prime]

private theorem witt_coeff_iff_lem_8 {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  refine ⟨fun h j hj => ?_, fun h => TruncatedWittVector.ext fun i => ?_⟩
  · simpa only [WittVector.coeff_truncate] using congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
  · simpa only [WittVector.coeff_truncate] using h i i.2

private theorem deriv_sum_eq_of_mvpoly_poly_lem_70 {γ ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (c : γ → WittVector p A) (x : ι → WittVector p A) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map f (mvpolyPolyDef_56 c x P) =
      mvpolyPolyDef_56 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) P := by
  have h : (WittVector.map f).comp (mvpolyPolyDef_56 c x) =
      mvpolyPolyDef_56 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) :=
    MvPolynomial.ringHom_ext
        (fun a => by simp [mvpolyPolyDef_56]) (by rintro (v | v) <;> simp [mvpolyPolyDef_56])
  exact RingHom.congr_fun h P

private theorem witt_eq_of_mvpoly_lem_48 {γ ι S : Type} [CommRing S] (n : ℕ) (c : γ → WittVector p S)
    {x x' : ι → WittVector p S}
    (h : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (x' l))
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (mvpolyPolyDef_56 c x P) = WittVector.truncate n (mvpolyPolyDef_56 c x' P) :=
        by
  have e : (WittVector.truncate n).comp (mvpolyPolyDef_56 c x) =
      (WittVector.truncate n).comp (mvpolyPolyDef_56 c x') :=
    MvPolynomial.ringHom_ext
        (fun a => by simp [mvpolyPolyDef_56]) (by rintro (v | v) <;> simp [mvpolyPolyDef_56, h])
  exact RingHom.congr_fun e P

private theorem witt_eq_of_coeff_lem_24 {S : Type} [Field S] [CharP S p] (n : ℕ)
    {d d' a a' b b' : WittVector p S} (hd : d.coeff 0 ≠ 0)
    (h_diff_on_diff_hyp_6 : WittVector.truncate n d = WittVector.truncate n d')
    (hb : WittVector.truncate n b = WittVector.truncate n b') (h : d * a = b) (h' : d' * a' = b') :
    WittVector.truncate n a = WittVector.truncate n a' := by
  apply ((WittVector.isUnit_of_coeff_zero_ne_zero d hd).map (WittVector.truncate n)).mul_left_cancel
  rw [← map_mul, h, hb, ← h', map_mul, h_diff_on_diff_hyp_6]

private theorem witt_mvpoly_poly_prop_lem {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (w : WittVector p K) :
    WittVector.map (f : B →+* C) (WittVector.map (algebraMap K B) w) =
      WittVector.map (algebraMap K C) w :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem witt_eq_of_mvpoly_lem_26 {γ ι K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (c : γ → WittVector p K)
    (x : ι → WittVector p B) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map (f : B →+* C) (mvpolyPolyDef_56
        (fun g => WittVector.map (algebraMap K B) (c g)) x P) =
      mvpolyPolyDef_56 (fun g => WittVector.map (algebraMap K C) (c g))
        (fun l => WittVector.map (f : B →+* C) (x l)) P := by
  rw [deriv_sum_eq_of_mvpoly_poly_lem_70]
  simp only [witt_mvpoly_poly_prop_lem]

private theorem coeff_eq_of_mvpoly_poly_lem_34 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyDef_1012 c x 0 a = mvpolyPolyDef_56 c x (a.coeff 0) := by
  rw [mvpolyPolyDef_1012, Polynomial.eval₂_at_zero]

omit [Fact p.Prime] in
private theorem combinatorics_graph_eq_of_supp_zmod_lem_2 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    {z z' : ArtinGaloisNs1088 p ι S} (h : ∀ l, ∀ j < dep l, (z l).coeff j = (z' l).coeff j) (Q : CoreArithmeticNs16 K dep) :
    ev K dep z Q = ev K dep z' Q := by
  have e : (fun v : ConvexMeasureNs106 dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, e]

private theorem witt_subspace_eq_lem_746 {ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B]
    [Algebra K C] (dep : ι → ℕ) (f : B →ₐ[K] C) (z : ArtinGaloisNs1088 p ι B) (Q : CoreArithmeticNs16 K dep) :
    ev K dep (ArtinGaloisNs1088.map (f : B →+* C) z) Q = f (ev K dep z Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP]
    simp [ev, ArtinGaloisNs1088.map, WittVector.map_coeff]

omit [Fact p.Prime] in
private theorem ideal_eq_lem_354 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    (z : ArtinGaloisNs1088 p ι S) (v : ConvexMeasureNs106 dep) : ev K dep z (MvPolynomial.X v) = (z v.1.1).coeff v.1.2 :=
  MvPolynomial.aeval_X _ _

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_1172 {ι K : Type} [CommRing K] (dep : ι → ℕ) (Q : CoreArithmeticNs16 K dep) :
    ev K dep (threeSiteGhzOrWittVar p dep K) Q = Q := by
  have h : (fun v : ConvexMeasureNs106 dep => (threeSiteGhzOrWittVar p dep K v.1.1).coeff v.1.2) = MvPolynomial.X := by
    funext v
    simp [threeSiteGhzOrWittVar, v.2]
    rfl
  simp only [ev, h, MvPolynomial.aeval_X_left_apply]

private theorem witt_eq_of_mvpoly_lem_14 {γ ι : Type} (n : ℕ)
    (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) {S : Type} [CommRing S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S]
    (x : ArtinGaloisNs1088 p ι S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n
        (mvpolyPolyDef_56 (fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) x : _ →+* S)
        (mvpolyPolyDef_56 (fun g => WittVector.map
            (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n)) (c g))
          (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) P)) := by
  rw [witt_eq_of_mvpoly_lem_26]
  refine witt_eq_of_mvpoly_lem_48 n _ (fun l => witt_coeff_iff_lem_8.2 fun j hj => ?_) P
  simpa [WittVector.map_coeff, threeSiteGhzOrWittVar, hj] using
    (ideal_eq_lem_354 (K := MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) x ⟨(l, j), hj⟩).symm

theorem mvpolyPolyDef_30 : ArtinGaloisNs2880 := by
  intro γ σ ν ζ φ 𝒜 p _ n c f Q₀ k hn hW H
  classical
  obtain ⟨matrix_linear_eq_lem_1834, hdU⟩ : ∃ d : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : σ ⊕ ν => n),
      (mvpolyPolyDef_56 (fun g => WittVector.map
          (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : σ ⊕ ν => n)) (c g))
        (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => n) (MatrixLinearNs370.AlgClosureLoc6 p)) 𝒜.D).coeff 0 = d := ⟨_, rfl⟩
  have hD0 (S : Type) [CommRing S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) :
      (mvpolyPolyDef_56
          (fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S) (c g)) x 𝒜.D).coeff 0 =
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : σ ⊕ ν => n) x matrix_linear_eq_lem_1834 := by
    rw [witt_coeff_iff_lem_8.1 (witt_eq_of_mvpoly_lem_14 n c x 𝒜.D) 0 hn, WittVector.map_coeff, hdU]
    rfl
  by_cases h0 : matrix_linear_eq_lem_1834 = 0
  · refine ⟨0, Submodule.zero_mem _, fun S _ _ _ x Θ β Z hD => absurd ?_ hD⟩
    rw [hD0 S x, h0, map_zero]
  have deriv_coeff_nat_deg_le_lem_6 := powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsDomain (Localization.Away matrix_linear_eq_lem_1834) := IsLocalization.isDomain_localization deriv_coeff_nat_deg_le_lem_6
  have : CharP (Localization.Away matrix_linear_eq_lem_1834) p :=
    charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (Localization.Away matrix_linear_eq_lem_1834)).injective p
  let i₀ := IsScalarTower.toAlgHom (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : σ ⊕ ν => n)
    (Localization.Away matrix_linear_eq_lem_1834)
  have hi₀ : Function.Injective i₀ := by
    simpa [i₀, IsScalarTower.coe_toAlgHom'] using
      IsLocalization.injective (Localization.Away matrix_linear_eq_lem_1834) deriv_coeff_nat_deg_le_lem_6
  let x₀ : ArtinGaloisNs1088 p (σ ⊕ ν) (Localization.Away matrix_linear_eq_lem_1834) :=
    ArtinGaloisNs1088.map (i₀ : _ →+* _) (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => n) (MatrixLinearNs370.AlgClosureLoc6 p))
  let c₀ := fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (Localization.Away matrix_linear_eq_lem_1834)) (c g)
  have h_coeff_eq_hyp_26 : (mvpolyPolyDef_56 c₀ x₀ 𝒜.D).coeff 0 = i₀ matrix_linear_eq_lem_1834 := by
    have e := congrArg (WittVector.coeff · 0)
      (witt_eq_of_mvpoly_lem_26 i₀ c (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => n) (MatrixLinearNs370.AlgClosureLoc6 p)) 𝒜.D)
    simp only [WittVector.map_coeff, hdU] at e
    exact e.symm
  have hu : IsUnit (i₀ matrix_linear_eq_lem_1834) := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away matrix_linear_eq_lem_1834) matrix_linear_eq_lem_1834
  let u := WittVector.mkUnit (a := hu.unit) (A := mvpolyPolyDef_56 c₀ x₀ 𝒜.D)
    (by rw [h_coeff_eq_hyp_26, IsUnit.unit_spec])
  have hu' : (u : WittVector p (Localization.Away matrix_linear_eq_lem_1834)) = mvpolyPolyDef_56 c₀ x₀ 𝒜.D :=
    WittVector.coe_mkUnit _
  let Z₀ : ArtinGaloisNs1088 p ζ (Localization.Away matrix_linear_eq_lem_1834) := fun i =>
    ↑u⁻¹ * mvpolyPolyDef_56 c₀ x₀ ((𝒜.z f i).coeff 0)
  let β₀ : WittVector p (Localization.Away matrix_linear_eq_lem_1834) :=
    ↑u⁻¹ * mvpolyPolyDef_56 c₀ x₀ ((𝒜.β f).coeff 0)
  have h_le_hyp_14048 (i : ζ) : mvpolyPolyDef_56 c₀ x₀ 𝒜.D * Z₀ i = mvpolyPolyDef_56 c₀ x₀ ((𝒜.z f i).coeff 0) :=
      by
    rw [← hu', Units.mul_inv_cancel_left]
  have hβ₀ : mvpolyPolyDef_56 c₀ x₀ 𝒜.D * β₀ = mvpolyPolyDef_56 c₀ x₀ ((𝒜.β f).coeff 0) := by
    rw [← hu', Units.mul_inv_cancel_left]
  let Ω₀ := AlgebraicClosure (FractionRing (Localization.Away matrix_linear_eq_lem_1834))
  let ι₀ : Localization.Away matrix_linear_eq_lem_1834 →+* Ω₀ :=
    (algebraMap (FractionRing (Localization.Away matrix_linear_eq_lem_1834)) Ω₀).comp
      (algebraMap (Localization.Away matrix_linear_eq_lem_1834) (FractionRing (Localization.Away matrix_linear_eq_lem_1834)))
  have h_inj_hyp_350 : Function.Injective ι₀ :=
    (algebraMap (FractionRing (Localization.Away matrix_linear_eq_lem_1834)) Ω₀).injective.comp
      (IsFractionRing.injective (Localization.Away matrix_linear_eq_lem_1834) (FractionRing (Localization.Away matrix_linear_eq_lem_1834)))
  let alg : Algebra (MatrixLinearNs370.AlgClosureLoc6 p) Ω₀ :=
    (ι₀.comp (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (Localization.Away matrix_linear_eq_lem_1834))).toAlgebra
  let j₀ : Localization.Away matrix_linear_eq_lem_1834 →ₐ[MatrixLinearNs370.AlgClosureLoc6 p] Ω₀ :=
    { ι₀ with commutes' := fun _ => rfl }
  have h_step_hyp_21550 (P) : mvpolyPolyDef_56 (fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) Ω₀) (c g))
      (ArtinGaloisNs1088.map (j₀ : _ →+* Ω₀) x₀) P =
        WittVector.map (j₀ : _ →+* Ω₀) (mvpolyPolyDef_56 c₀ x₀ P) :=
    (witt_eq_of_mvpoly_lem_26 j₀ c x₀ P).symm
  have matrix_linear_eq_of_mvpoly_poly_lem_12 (Q) :
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : σ ⊕ ν => n) (ArtinGaloisNs1088.map (j₀ : _ →+* Ω₀) x₀) Q = j₀ (i₀ Q) := by
    rw [witt_subspace_eq_lem_746]
    change j₀ (ev _ _ (ArtinGaloisNs1088.map (i₀ : _ →+* _) (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => n) (MatrixLinearNs370.AlgClosureLoc6 p))) Q) =
      _
    rw [witt_subspace_eq_lem_746, witt_subspace_eq_lem_1172]
  have hinj : Function.Injective
      (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : σ ⊕ ν => n) (ArtinGaloisNs1088.map (j₀ : _ →+* Ω₀) x₀)) :=
    fun a b hab => hi₀ (h_inj_hyp_350 ((matrix_linear_eq_of_mvpoly_poly_lem_12 a).symm.trans (hab.trans (matrix_linear_eq_of_mvpoly_poly_lem_12 b))))
  have h_witt_eq_hyp_12 : (mvpolyPolyDef_56 (fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) Ω₀) (c g))
      (ArtinGaloisNs1088.map (j₀ : _ →+* Ω₀) x₀) 𝒜.D).coeff 0 ≠ 0 := by
    rw [h_step_hyp_21550, WittVector.map_coeff, h_coeff_eq_hyp_26]
    exact fun h => hu.ne_zero (h_inj_hyp_350 (h.trans (map_zero ι₀).symm))
  obtain ⟨y, hy, hQ⟩ := @H Ω₀ _ _ alg (ArtinGaloisNs1088.map (j₀ : _ →+* Ω₀) x₀)
    (WittVector.map (j₀ : _ →+* Ω₀) β₀) (ArtinGaloisNs1088.map (j₀ : _ →+* Ω₀) Z₀) hinj h_witt_eq_hyp_12
    (fun i => by rw [coeff_eq_of_mvpoly_poly_lem_34, h_step_hyp_21550, h_step_hyp_21550, ← h_le_hyp_14048 i, map_mul]; rfl)
    (by rw [coeff_eq_of_mvpoly_poly_lem_34, h_step_hyp_21550, h_step_hyp_21550, ← hβ₀, ← map_mul])
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.1 hy
  have hE : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => x₀ (.inl l)) Q₀ =
      β₀.coeff 0 ^ p ^ (n - 1) * ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ζ => n) Z₀ R := by
    apply (show Function.Injective j₀ from h_inj_hyp_350)
    have e₁ := witt_subspace_eq_lem_746 (fun _ : σ => n) j₀ (fun l => x₀ (.inl l)) Q₀
    have e₂ := witt_subspace_eq_lem_746 (fun _ : ζ => n) j₀ Z₀ R
    rw [map_mul, map_pow, ← e₁, ← e₂]
    exact hQ
  refine ⟨R, hR, fun S _ _ _ x Θ β Z hD h_step_hyp_62342 IsConvexMeasureExistsPred82 hβ => ?_⟩
  rw [hW, mvpolyPolyDef_1012, Polynomial.eval₂_X] at h_step_hyp_62342
  subst h_step_hyp_62342
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S).injective p
  let h_step_hyp_7158 := ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : σ ⊕ ν => n) x
  have hφ : h_step_hyp_7158 matrix_linear_eq_lem_1834 ≠ 0 := fun h => hD ((hD0 S x).trans h)
  let ψ : Localization.Away matrix_linear_eq_lem_1834 →+* S :=
    IsLocalization.lift (M := Submonoid.powers matrix_linear_eq_lem_1834) (g := (h_step_hyp_7158 : _ →+* S)) fun t => by
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 t.2
      rw [← hm, map_pow]
      exact (Ne.isUnit hφ).pow m
  have hψ (a) : ψ (algebraMap _ (Localization.Away matrix_linear_eq_lem_1834) a) = h_step_hyp_7158 a := IsLocalization.lift_eq _ a
  let h_step_hyp_42402 : Localization.Away matrix_linear_eq_lem_1834 →ₐ[MatrixLinearNs370.AlgClosureLoc6 p] S :=
    { ψ with
      commutes' := fun r => by
        change ψ (algebraMap _ _ r) = _
        rw [IsScalarTower.algebraMap_apply (MatrixLinearNs370.AlgClosureLoc6 p)
          (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : σ ⊕ ν => n), hψ]
        exact h_step_hyp_7158.commutes r }
  have hx (l) :
      WittVector.truncate n (x l) = WittVector.truncate n (ArtinGaloisNs1088.map (h_step_hyp_42402 : _ →+* S) x₀ l) := by
    refine witt_coeff_iff_lem_8.2 fun j hj => ?_
    have huni : (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => n) (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff j =
        MvPolynomial.X ⟨(l, j), hj⟩ := by
      simp [threeSiteGhzOrWittVar, hj]
    change _ = h_step_hyp_42402 (i₀ ((threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => n) (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff j))
    rw [huni]
    exact ((hψ (MvPolynomial.X ⟨(l, j), hj⟩)).trans
      (ideal_eq_lem_354 (K := MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : σ ⊕ ν => n) x ⟨(l, j), hj⟩)).symm
  have matrix_linear_mem_lem_1702 (P) : WittVector.truncate n
      (mvpolyPolyDef_56 (fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (h_step_hyp_42402 : _ →+* S) (mvpolyPolyDef_56 c₀ x₀ P)) := by
    rw [witt_eq_of_mvpoly_lem_26]
    exact witt_eq_of_mvpoly_lem_48 n _ hx P
  have hZS (i) : WittVector.truncate n (Z i) =
      WittVector.truncate n (WittVector.map (h_step_hyp_42402 : _ →+* S) (Z₀ i)) :=
    witt_eq_of_coeff_lem_24 n hD (matrix_linear_mem_lem_1702 𝒜.D) (matrix_linear_mem_lem_1702 _) ((IsConvexMeasureExistsPred82 i).trans (coeff_eq_of_mvpoly_poly_lem_34 _ _ _))
      (by rw [← map_mul, h_le_hyp_14048 i])
  have h_eq_hyp_2298 :
      WittVector.truncate n β = WittVector.truncate n (WittVector.map (h_step_hyp_42402 : _ →+* S) β₀) :=
    witt_eq_of_coeff_lem_24 n hD (matrix_linear_mem_lem_1702 𝒜.D) (matrix_linear_mem_lem_1702 _) (hβ.trans (coeff_eq_of_mvpoly_poly_lem_34 _ _ _))
      (by rw [← map_mul, hβ₀])
  have e := congrArg h_step_hyp_42402 hE
  rw [map_mul, map_pow, ← witt_subspace_eq_lem_746 (fun _ : σ => n) h_step_hyp_42402, ← witt_subspace_eq_lem_746 (fun _ : ζ => n) h_step_hyp_42402] at e
  rw [witt_coeff_iff_lem_8.1 h_eq_hyp_2298 0 hn,
    combinatorics_graph_eq_of_supp_zmod_lem_2 (K := MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l j hj => witt_coeff_iff_lem_8.1 (hx (.inl l)) j hj),
    combinatorics_graph_eq_of_supp_zmod_lem_2 (K := MatrixLinearNs370.AlgClosureLoc6 p) _ (fun i j hj => witt_coeff_iff_lem_8.1 (hZS i) j hj)]
  exact e

end ExplicitBounds.WittSubspaceNs626
