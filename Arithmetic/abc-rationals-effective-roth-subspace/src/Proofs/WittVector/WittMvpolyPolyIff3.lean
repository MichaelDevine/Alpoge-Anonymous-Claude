import Proofs.WittVector.WittMvpolyPoly64

section

noncomputable section

namespace aux_sym_4781.aux_sym_5760

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 Polynomial

variable {p : ℕ} [Fact p.Prime]

private theorem witt_coeff_iff_lem_4 {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  refine ⟨fun h j hj => ?_, fun h => TruncatedWittVector.ext fun i => ?_⟩
  · simpa only [WittVector.coeff_truncate] using congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
  · simpa only [WittVector.coeff_truncate] using h i i.2

private theorem of_mvpoly_lem_168 {γ ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (c : γ → WittVector p A) (x : ι → WittVector p A) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map f (aux_sym_416 c x P) =
      aux_sym_416 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) P := by
  have h : (WittVector.map f).comp (aux_sym_416 c x) =
      aux_sym_416 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) :=
    MvPolynomial.ringHom_ext
        (fun a => by simp [aux_sym_416]) (by rintro (v | v) <;> simp [aux_sym_416])
  exact RingHom.congr_fun h P

private theorem witt_eq_of_mvpoly_lem_3 {γ ι S : Type} [CommRing S] (n : ℕ) (c : γ → WittVector p S)
    {x x' : ι → WittVector p S}
    (h : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (x' l))
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (aux_sym_416 c x P) = WittVector.truncate n (aux_sym_416 c x' P) :=
        by
  have e : (WittVector.truncate n).comp (aux_sym_416 c x) =
      (WittVector.truncate n).comp (aux_sym_416 c x') :=
    MvPolynomial.ringHom_ext
        (fun a => by simp [aux_sym_416]) (by rintro (v | v) <;> simp [aux_sym_416, h])
  exact RingHom.congr_fun e P

private theorem witt_eq_of_coeff_lem_13 {S : Type} [Field S] [CharP S p] (n : ℕ)
    {d d' a a' b b' : WittVector p S} (hd : d.coeff 0 ≠ 0)
    (h_step_12493 : WittVector.truncate n d = WittVector.truncate n d')
    (hb : WittVector.truncate n b = WittVector.truncate n b') (h : d * a = b) (h' : d' * a' = b') :
    WittVector.truncate n a = WittVector.truncate n a' := by
  apply ((WittVector.isUnit_of_coeff_zero_ne_zero d hd).map (WittVector.truncate n)).mul_left_cancel
  rw [← map_mul, h, hb, ← h', map_mul, h_step_12493]

private theorem witt_alg_hom_lem_2 {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (w : WittVector p K) :
    WittVector.map (f : B →+* C) (WittVector.map (algebraMap K B) w) =
      WittVector.map (algebraMap K C) w :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem witt_ring_hom_of_mvpoly_lem_4 {γ ι K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (c : γ → WittVector p K)
    (x : ι → WittVector p B) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map (f : B →+* C) (aux_sym_416
        (fun g => WittVector.map (algebraMap K B) (c g)) x P) =
      aux_sym_416 (fun g => WittVector.map (algebraMap K C) (c g))
        (fun l => WittVector.map (f : B →+* C) (x l)) P := by
  rw [of_mvpoly_lem_168]
  simp only [witt_alg_hom_lem_2]

private theorem coeff_eq_of_mvpoly_poly_lem {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyEvalDef_8 c x 0 a = aux_sym_416 c x (a.coeff 0) := by
  rw [mvpolyPolyEvalDef_8, Polynomial.eval₂_at_zero]

omit [Fact p.Prime] in
private theorem aux_eq_lem_8218 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    {z z' : aux_sym_3628 p ι S} (h : ∀ l, ∀ j < dep l, (z l).coeff j = (z' l).coeff j) (Q : AuxStruct4 K dep) :
    ev K dep z Q = ev K dep z' Q := by
  have e : (fun v : aux_sym_384 dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, e]

private theorem aux_lem_7174 {ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B]
    [Algebra K C] (dep : ι → ℕ) (f : B →ₐ[K] C) (z : aux_sym_3628 p ι B) (Q : AuxStruct4 K dep) :
    ev K dep (aux_sym_3628.map (f : B →+* C) z) Q = f (ev K dep z Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP]
    simp [ev, aux_sym_3628.map, WittVector.map_coeff]

omit [Fact p.Prime] in
private theorem aux_lem_23598 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    (z : aux_sym_3628 p ι S) (v : aux_sym_384 dep) : ev K dep z (MvPolynomial.X v) = (z v.1.1).coeff v.1.2 :=
  MvPolynomial.aeval_X _ _

omit [Fact p.Prime] in
private theorem aux_eq_lem_5603 {ι K : Type} [CommRing K] (dep : ι → ℕ) (Q : AuxStruct4 K dep) :
    ev K dep (aux_sym_3790 p dep K) Q = Q := by
  have h : (fun v : aux_sym_384 dep => (aux_sym_3790 p dep K v.1.1).coeff v.1.2) = MvPolynomial.X := by
    funext v
    simp [aux_sym_3790, v.2]
    rfl
  simp only [ev, h, MvPolynomial.aeval_X_left_apply]

private theorem witt_ring_hom_of_mvpoly_lem_2 {γ ι : Type} (n : ℕ)
    (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)) {S : Type} [CommRing S] [Algebra (aux_sym_1256.aux_sym_7932 p) S]
    (x : aux_sym_3628 p ι S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n
        (aux_sym_416 (fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) x : _ →+* S)
        (aux_sym_416 (fun g => WittVector.map
            (algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n)) (c g))
          (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) P)) := by
  rw [witt_ring_hom_of_mvpoly_lem_4]
  refine witt_eq_of_mvpoly_lem_3 n _ (fun l => witt_coeff_iff_lem_4.2 fun j hj => ?_) P
  simpa [WittVector.map_coeff, aux_sym_3790, hj] using
    (aux_lem_23598 (K := aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) x ⟨(l, j), hj⟩).symm

theorem aux_sym_174 : AuxNs6245 := by
  intro γ σ ν ζ φ 𝒜 p _ n c f Q₀ k hn hW H
  classical
  obtain ⟨aux_sym_1596, hdU⟩ : ∃ d : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : σ ⊕ ν => n),
      (aux_sym_416 (fun g => WittVector.map
          (algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : σ ⊕ ν => n)) (c g))
        (aux_sym_3790 p (fun _ : σ ⊕ ν => n) (aux_sym_1256.aux_sym_7932 p)) 𝒜.D).coeff 0 = d := ⟨_, rfl⟩
  have hD0 (S : Type) [CommRing S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p (σ ⊕ ν) S) :
      (aux_sym_416
          (fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) S) (c g)) x 𝒜.D).coeff 0 =
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : σ ⊕ ν => n) x aux_sym_1596 := by
    rw [witt_coeff_iff_lem_4.1 (witt_ring_hom_of_mvpoly_lem_2 n c x 𝒜.D) 0 hn, WittVector.map_coeff, hdU]
    rfl
  by_cases h0 : aux_sym_1596 = 0
  · refine ⟨0, Submodule.zero_mem _, fun S _ _ _ x Θ β Z hD => absurd ?_ hD⟩
    rw [hD0 S x, h0, map_zero]
  have aux_sym_5406 := powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsDomain (Localization.Away aux_sym_1596) := IsLocalization.isDomain_localization aux_sym_5406
  have : CharP (Localization.Away aux_sym_1596) p :=
    charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) (Localization.Away aux_sym_1596)).injective p
  let i₀ := IsScalarTower.toAlgHom (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : σ ⊕ ν => n)
    (Localization.Away aux_sym_1596)
  have hi₀ : Function.Injective i₀ := by
    simpa [i₀, IsScalarTower.coe_toAlgHom'] using
      IsLocalization.injective (Localization.Away aux_sym_1596) aux_sym_5406
  let x₀ : aux_sym_3628 p (σ ⊕ ν) (Localization.Away aux_sym_1596) :=
    aux_sym_3628.map (i₀ : _ →+* _) (aux_sym_3790 p (fun _ : σ ⊕ ν => n) (aux_sym_1256.aux_sym_7932 p))
  let c₀ := fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) (Localization.Away aux_sym_1596)) (c g)
  have h_step_21697 : (aux_sym_416 c₀ x₀ 𝒜.D).coeff 0 = i₀ aux_sym_1596 := by
    have e := congrArg (WittVector.coeff · 0)
      (witt_ring_hom_of_mvpoly_lem_4 i₀ c (aux_sym_3790 p (fun _ : σ ⊕ ν => n) (aux_sym_1256.aux_sym_7932 p)) 𝒜.D)
    simp only [WittVector.map_coeff, hdU] at e
    exact e.symm
  have hu : IsUnit (i₀ aux_sym_1596) := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away aux_sym_1596) aux_sym_1596
  let u := WittVector.mkUnit (a := hu.unit) (A := aux_sym_416 c₀ x₀ 𝒜.D)
    (by rw [h_step_21697, IsUnit.unit_spec])
  have hu' : (u : WittVector p (Localization.Away aux_sym_1596)) = aux_sym_416 c₀ x₀ 𝒜.D :=
    WittVector.coe_mkUnit _
  let Z₀ : aux_sym_3628 p ζ (Localization.Away aux_sym_1596) := fun i =>
    ↑u⁻¹ * aux_sym_416 c₀ x₀ ((𝒜.z f i).coeff 0)
  let β₀ : WittVector p (Localization.Away aux_sym_1596) :=
    ↑u⁻¹ * aux_sym_416 c₀ x₀ ((𝒜.β f).coeff 0)
  have h_step_50784 (i : ζ) : aux_sym_416 c₀ x₀ 𝒜.D * Z₀ i = aux_sym_416 c₀ x₀ ((𝒜.z f i).coeff 0) :=
      by
    rw [← hu', Units.mul_inv_cancel_left]
  have hβ₀ : aux_sym_416 c₀ x₀ 𝒜.D * β₀ = aux_sym_416 c₀ x₀ ((𝒜.β f).coeff 0) := by
    rw [← hu', Units.mul_inv_cancel_left]
  let Ω₀ := AlgebraicClosure (FractionRing (Localization.Away aux_sym_1596))
  let ι₀ : Localization.Away aux_sym_1596 →+* Ω₀ :=
    (algebraMap (FractionRing (Localization.Away aux_sym_1596)) Ω₀).comp
      (algebraMap (Localization.Away aux_sym_1596) (FractionRing (Localization.Away aux_sym_1596)))
  have h_step_55660 : Function.Injective ι₀ :=
    (algebraMap (FractionRing (Localization.Away aux_sym_1596)) Ω₀).injective.comp
      (IsFractionRing.injective (Localization.Away aux_sym_1596) (FractionRing (Localization.Away aux_sym_1596)))
  let alg : Algebra (aux_sym_1256.aux_sym_7932 p) Ω₀ :=
    (ι₀.comp (algebraMap (aux_sym_1256.aux_sym_7932 p) (Localization.Away aux_sym_1596))).toAlgebra
  let j₀ : Localization.Away aux_sym_1596 →ₐ[aux_sym_1256.aux_sym_7932 p] Ω₀ :=
    { ι₀ with commutes' := fun _ => rfl }
  have h_step_19062 (P) : aux_sym_416 (fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) Ω₀) (c g))
      (aux_sym_3628.map (j₀ : _ →+* Ω₀) x₀) P =
        WittVector.map (j₀ : _ →+* Ω₀) (aux_sym_416 c₀ x₀ P) :=
    (witt_ring_hom_of_mvpoly_lem_4 j₀ c x₀ P).symm
  have aux_sym_398 (Q) :
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : σ ⊕ ν => n) (aux_sym_3628.map (j₀ : _ →+* Ω₀) x₀) Q = j₀ (i₀ Q) := by
    rw [aux_lem_7174]
    change j₀ (ev _ _ (aux_sym_3628.map (i₀ : _ →+* _) (aux_sym_3790 p (fun _ : σ ⊕ ν => n) (aux_sym_1256.aux_sym_7932 p))) Q) =
      _
    rw [aux_lem_7174, aux_eq_lem_5603]
  have hinj : Function.Injective
      (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : σ ⊕ ν => n) (aux_sym_3628.map (j₀ : _ →+* Ω₀) x₀)) :=
    fun a b hab => hi₀ (h_step_55660 ((aux_sym_398 a).symm.trans (hab.trans (aux_sym_398 b))))
  have h_step_47296 : (aux_sym_416 (fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) Ω₀) (c g))
      (aux_sym_3628.map (j₀ : _ →+* Ω₀) x₀) 𝒜.D).coeff 0 ≠ 0 := by
    rw [h_step_19062, WittVector.map_coeff, h_step_21697]
    exact fun h => hu.ne_zero (h_step_55660 (h.trans (map_zero ι₀).symm))
  obtain ⟨y, hy, hQ⟩ := @H Ω₀ _ _ alg (aux_sym_3628.map (j₀ : _ →+* Ω₀) x₀)
    (WittVector.map (j₀ : _ →+* Ω₀) β₀) (aux_sym_3628.map (j₀ : _ →+* Ω₀) Z₀) hinj h_step_47296
    (fun i => by rw [coeff_eq_of_mvpoly_poly_lem, h_step_19062, h_step_19062, ← h_step_50784 i, map_mul]; rfl)
    (by rw [coeff_eq_of_mvpoly_poly_lem, h_step_19062, h_step_19062, ← hβ₀, ← map_mul])
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.1 hy
  have hE : ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => x₀ (.inl l)) Q₀ =
      β₀.coeff 0 ^ p ^ (n - 1) * ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ζ => n) Z₀ R := by
    apply (show Function.Injective j₀ from h_step_55660)
    have e₁ := aux_lem_7174 (fun _ : σ => n) j₀ (fun l => x₀ (.inl l)) Q₀
    have e₂ := aux_lem_7174 (fun _ : ζ => n) j₀ Z₀ R
    rw [map_mul, map_pow, ← e₁, ← e₂]
    exact hQ
  refine ⟨R, hR, fun S _ _ _ x Θ β Z hD h_step_55198 aux_sym_5944 hβ => ?_⟩
  rw [hW, mvpolyPolyEvalDef_8, Polynomial.eval₂_X] at h_step_55198
  subst h_step_55198
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) S).injective p
  let h_step_6267 := ev (aux_sym_1256.aux_sym_7932 p) (fun _ : σ ⊕ ν => n) x
  have hφ : h_step_6267 aux_sym_1596 ≠ 0 := fun h => hD ((hD0 S x).trans h)
  let ψ : Localization.Away aux_sym_1596 →+* S :=
    IsLocalization.lift (M := Submonoid.powers aux_sym_1596) (g := (h_step_6267 : _ →+* S)) fun t => by
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 t.2
      rw [← hm, map_pow]
      exact (Ne.isUnit hφ).pow m
  have hψ (a) : ψ (algebraMap _ (Localization.Away aux_sym_1596) a) = h_step_6267 a := IsLocalization.lift_eq _ a
  let h_step_37421 : Localization.Away aux_sym_1596 →ₐ[aux_sym_1256.aux_sym_7932 p] S :=
    { ψ with
      commutes' := fun r => by
        change ψ (algebraMap _ _ r) = _
        rw [IsScalarTower.algebraMap_apply (aux_sym_1256.aux_sym_7932 p)
          (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : σ ⊕ ν => n), hψ]
        exact h_step_6267.commutes r }
  have hx (l) :
      WittVector.truncate n (x l) = WittVector.truncate n (aux_sym_3628.map (h_step_37421 : _ →+* S) x₀ l) := by
    refine witt_coeff_iff_lem_4.2 fun j hj => ?_
    have huni : (aux_sym_3790 p (fun _ : σ ⊕ ν => n) (aux_sym_1256.aux_sym_7932 p) l).coeff j =
        MvPolynomial.X ⟨(l, j), hj⟩ := by
      simp [aux_sym_3790, hj]
    change _ = h_step_37421 (i₀ ((aux_sym_3790 p (fun _ : σ ⊕ ν => n) (aux_sym_1256.aux_sym_7932 p) l).coeff j))
    rw [huni]
    exact ((hψ (MvPolynomial.X ⟨(l, j), hj⟩)).trans
      (aux_lem_23598 (K := aux_sym_1256.aux_sym_7932 p) (fun _ : σ ⊕ ν => n) x ⟨(l, j), hj⟩)).symm
  have aux_sym_6778 (P) : WittVector.truncate n
      (aux_sym_416 (fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (h_step_37421 : _ →+* S) (aux_sym_416 c₀ x₀ P)) := by
    rw [witt_ring_hom_of_mvpoly_lem_4]
    exact witt_eq_of_mvpoly_lem_3 n _ hx P
  have hZS (i) : WittVector.truncate n (Z i) =
      WittVector.truncate n (WittVector.map (h_step_37421 : _ →+* S) (Z₀ i)) :=
    witt_eq_of_coeff_lem_13 n hD (aux_sym_6778 𝒜.D) (aux_sym_6778 _) ((aux_sym_5944 i).trans (coeff_eq_of_mvpoly_poly_lem _ _ _))
      (by rw [← map_mul, h_step_50784 i])
  have h_step_13205 :
      WittVector.truncate n β = WittVector.truncate n (WittVector.map (h_step_37421 : _ →+* S) β₀) :=
    witt_eq_of_coeff_lem_13 n hD (aux_sym_6778 𝒜.D) (aux_sym_6778 _) (hβ.trans (coeff_eq_of_mvpoly_poly_lem _ _ _))
      (by rw [← map_mul, hβ₀])
  have e := congrArg h_step_37421 hE
  rw [map_mul, map_pow, ← aux_lem_7174 (fun _ : σ => n) h_step_37421, ← aux_lem_7174 (fun _ : ζ => n) h_step_37421] at e
  rw [witt_coeff_iff_lem_4.1 h_step_13205 0 hn,
    aux_eq_lem_8218 (K := aux_sym_1256.aux_sym_7932 p) _ (fun l j hj => witt_coeff_iff_lem_4.1 (hx (.inl l)) j hj),
    aux_eq_lem_8218 (K := aux_sym_1256.aux_sym_7932 p) _ (fun i j hj => witt_coeff_iff_lem_4.1 (hZS i) j hj)]
  exact e

end aux_sym_4781.aux_sym_5760
