import Proofs.MvPolynomial.MvpolyPolyRingHomEq50
import Proofs.WittVector.WittMvpolyPoly73
import Proofs.WittVector.WittMvpolyPolyMono2
import Proofs.WittVector.WittNumberFieldPlaceEq
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta

noncomputable section
namespace aux_sym_5167.aux_sym_311
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V

def wittDef_30 {p : ℕ} {ι ζ φ S : Type} [CommRing S] (x : aux_sym_3628 p ι S) (Z : φ → aux_sym_3628 p ζ S)
    (β : φ → WittVector p S) : aux_sym_3628 p (ι ⊕ (φ × ζ ⊕ φ)) S :=
  Sum.elim x (Sum.elim (fun q => Z q.1 q.2) β)

variable {p : ℕ} [Fact p.Prime]

private theorem witt_coeff_iff_lem_4 {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have h' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    simpa only [WittVector.coeff_truncate] using h'
  · intro h
    apply TruncatedWittVector.ext
    intro i
    simpa only [WittVector.coeff_truncate] using h i i.2

private theorem of_mvpoly_lem_168 {γ ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (c : γ → WittVector p A) (x : ι → WittVector p A) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map f (aux_sym_636 c x P) =
      aux_sym_636 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) P := by
  have h : (WittVector.map f).comp (aux_sym_636 c x) =
      aux_sym_636 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [aux_sym_636]
    · intro v
      cases v <;> simp [aux_sym_636]
  exact RingHom.congr_fun h P

private theorem witt_eq_of_mvpoly_lem_3 {γ ι S : Type} [CommRing S] (n : ℕ) (c : γ → WittVector p S)
    {x x' : ι → WittVector p S}
    (h : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (x' l))
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (aux_sym_636 c x P) = WittVector.truncate n (aux_sym_636 c x' P) := by
  have e : (WittVector.truncate n).comp (aux_sym_636 c x) =
      (WittVector.truncate n).comp (aux_sym_636 c x') := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [aux_sym_636]
    · intro v
      cases v <;> simp [aux_sym_636, h]
  exact RingHom.congr_fun e P

private theorem witt_eq_of_coeff_lem_13 {S : Type} [Field S] [CharP S p] (n : ℕ)
    {d d' a a' b b' : WittVector p S} (hd : d.coeff 0 ≠ 0)
    (h_step_12493 : WittVector.truncate n d = WittVector.truncate n d')
    (hb : WittVector.truncate n b = WittVector.truncate n b') (h : d * a = b) (h' : d' * a' = b') :
    WittVector.truncate n a = WittVector.truncate n a' := by
  have hu : IsUnit (WittVector.truncate n d) := (WittVector.isUnit_of_coeff_zero_ne_zero d hd).map _
  apply hu.mul_left_cancel
  rw [← map_mul, h, hb, ← h', map_mul, h_step_12493]

private theorem witt_alg_hom_lem_2 {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (w : WittVector p K) :
    WittVector.map (f : B →+* C) (WittVector.map (algebraMap K B) w) =
      WittVector.map (algebraMap K C) w := by
  apply WittVector.ext
  intro j
  simp [WittVector.map_coeff]

private theorem witt_ring_hom_of_mvpoly_lem_4 {γ ι K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (c : γ → WittVector p K)
    (x : ι → WittVector p B) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map (f : B →+* C) (aux_sym_636 (fun g => WittVector.map (algebraMap K B) (c g)) x P) =
      aux_sym_636 (fun g => WittVector.map (algebraMap K C) (c g))
        (fun l => WittVector.map (f : B →+* C) (x l)) P := by
  rw [of_mvpoly_lem_168]
  simp only [witt_alg_hom_lem_2]

private theorem coeff_eq_of_mvpoly_poly_lem {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : mvpolyPolyEvalDef_14 c x 0 a = aux_sym_636 c x (a.coeff 0) := by
  rw [mvpolyPolyEvalDef_14, Polynomial.eval₂_at_zero]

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
    simp only [aux_sym_3790, WittVector.coeff_mk, v.2, ↓reduceDIte, Prod.mk.eta]
    rfl
  simp only [ev, h, MvPolynomial.aeval_X_left_apply]

private theorem witt_ring_hom_of_mvpoly_lem_2 {γ ι : Type} (n : ℕ) (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p))
    {S : Type} [CommRing S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p ι S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n
        (aux_sym_636 (fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) x : _ →+* S)
        (aux_sym_636
          (fun g => WittVector.map
            (algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n)) (c g))
          (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) P)) := by
  rw [witt_ring_hom_of_mvpoly_lem_4]
  apply witt_eq_of_mvpoly_lem_3
  intro l
  rw [witt_coeff_iff_lem_4]
  intro j hj
  simp only [aux_sym_3790, WittVector.map_coeff, WittVector.coeff_mk, hj, ↓reduceDIte,
    RingHom.coe_coe]
  exact (aux_lem_23598 (K := aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) x ⟨(l, j), hj⟩).symm

private theorem witt_of_ring_hom_lem_2 {ι ζ φ A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    (x : aux_sym_3628 p ι A) (Z : φ → aux_sym_3628 p ζ A) (β : φ → WittVector p A) :
    aux_sym_3628.map g (wittDef_30 x Z β) =
      wittDef_30 (aux_sym_3628.map g x) (fun f => aux_sym_3628.map g (Z f)) (fun f => WittVector.map g (β f)) := by
  funext l
  rcases l with l | (⟨f, i⟩ | f) <;> rfl

theorem aux_sym_9994 {γ σ ν ζ φ : Type} (ℬ : aux_sym_280 γ (σ ⊕ ν) ζ φ) (hW : ℬ.W = Polynomial.X)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)) :
    (∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p (σ ⊕ ν) S),
      (aux_sym_636 (fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) S) (c g)) x ℬ.D).coeff 0 = 0) ∨
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra (aux_sym_1256.aux_sym_7932 p) Ω)
      (x₀ : aux_sym_3628 p (σ ⊕ ν) Ω) (Z₀ : φ → aux_sym_3628 p ζ Ω) (β₀ : φ → WittVector p Ω),
      Function.Injective (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : σ ⊕ ν => n) x₀) ∧
      (aux_sym_636 (fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) Ω) (c g)) x₀ ℬ.D).coeff 0 ≠
        0 ∧
      (∀ f i, aux_sym_636 (fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) Ω) (c g)) x₀ ℬ.D *
          Z₀ f i =
        mvpolyPolyEvalDef_14 (fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) Ω) (c g)) x₀ 0
          (ℬ.z f i)) ∧
      (∀ f, aux_sym_636 (fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) Ω) (c g)) x₀ ℬ.D *
          β₀ f =
        mvpolyPolyEvalDef_14 (fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) Ω) (c g)) x₀ 0 (ℬ.β f)) ∧
      ∀ G : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : (σ ⊕ ν) ⊕ (φ × ζ ⊕ φ) => n),
        ev (aux_sym_1256.aux_sym_7932 p) _ (wittDef_30 x₀ Z₀ β₀) G = 0 →
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (aux_sym_1256.aux_sym_7932 p) S]
          (x : aux_sym_3628 p (σ ⊕ ν) S) (Θ : WittVector p S) (Z : φ → aux_sym_3628 p ζ S) (β : φ → WittVector p S),
          let c' := fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) S) (c g)
          (aux_sym_636 c' x ℬ.D).coeff 0 ≠ 0 → mvpolyPolyEvalDef_14 c' x Θ ℬ.W = 0 →
          (∀ f i, aux_sym_636 c' x ℬ.D * Z f i = mvpolyPolyEvalDef_14 c' x Θ (ℬ.z f i)) →
          (∀ f, aux_sym_636 c' x ℬ.D * β f = mvpolyPolyEvalDef_14 c' x Θ (ℬ.β f)) →
          ev (aux_sym_1256.aux_sym_7932 p) _ (wittDef_30 x Z β) G = 0 := by
  classical
  obtain ⟨aux_sym_1596, hdU⟩ : ∃ d : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : σ ⊕ ν => n),
      (aux_sym_636
        (fun g => WittVector.map
          (algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : σ ⊕ ν => n)) (c g))
        (aux_sym_3790 p (fun _ : σ ⊕ ν => n) (aux_sym_1256.aux_sym_7932 p)) ℬ.D).coeff 0 = d := ⟨_, rfl⟩
  have hD0 : ∀ (S : Type) [CommRing S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p (σ ⊕ ν) S),
      (aux_sym_636 (fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) S) (c g)) x ℬ.D).coeff 0 =
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : σ ⊕ ν => n) x aux_sym_1596 := by
    intro S _ _ x
    rw [witt_coeff_iff_lem_4.1 (witt_ring_hom_of_mvpoly_lem_2 n c x ℬ.D) 0 hn, WittVector.map_coeff, hdU]
    rfl
  by_cases h0 : aux_sym_1596 = 0
  · left
    intro S _ _ _ x
    rw [hD0 S x, h0, map_zero]
  right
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
  have h_step_21697 : (aux_sym_636 c₀ x₀ ℬ.D).coeff 0 = i₀ aux_sym_1596 := by
    have e := congrArg (fun w => WittVector.coeff w 0)
      (witt_ring_hom_of_mvpoly_lem_4 i₀ c (aux_sym_3790 p (fun _ : σ ⊕ ν => n) (aux_sym_1256.aux_sym_7932 p)) ℬ.D)
    simp only [WittVector.map_coeff] at e
    rw [hdU] at e
    exact e.symm
  have hu : IsUnit (i₀ aux_sym_1596) := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away aux_sym_1596) aux_sym_1596
  let u := WittVector.mkUnit (a := hu.unit) (A := aux_sym_636 c₀ x₀ ℬ.D)
    (by rw [h_step_21697, IsUnit.unit_spec])
  have hu' : (u : WittVector p (Localization.Away aux_sym_1596)) = aux_sym_636 c₀ x₀ ℬ.D :=
    WittVector.coe_mkUnit _
  let Z₀ : φ → aux_sym_3628 p ζ (Localization.Away aux_sym_1596) := fun f i =>
    ↑u⁻¹ * aux_sym_636 c₀ x₀ ((ℬ.z f i).coeff 0)
  let β₀ : φ → WittVector p (Localization.Away aux_sym_1596) := fun f =>
    ↑u⁻¹ * aux_sym_636 c₀ x₀ ((ℬ.β f).coeff 0)
  have h_step_50784 : ∀ f i, aux_sym_636 c₀ x₀ ℬ.D * Z₀ f i = aux_sym_636 c₀ x₀ ((ℬ.z f i).coeff 0) := fun f i => by
    rw [← hu', Units.mul_inv_cancel_left]
  have hβ₀ : ∀ f, aux_sym_636 c₀ x₀ ℬ.D * β₀ f = aux_sym_636 c₀ x₀ ((ℬ.β f).coeff 0) := fun f => by
    rw [← hu', Units.mul_inv_cancel_left]
  let Ω₀ := AlgebraicClosure (FractionRing (Localization.Away aux_sym_1596))
  let ι₀ : Localization.Away aux_sym_1596 →+* Ω₀ := (algebraMap (FractionRing (Localization.Away aux_sym_1596)) Ω₀).comp
    (algebraMap (Localization.Away aux_sym_1596) (FractionRing (Localization.Away aux_sym_1596)))
  have h_step_55660 : Function.Injective ι₀ :=
    (algebraMap (FractionRing (Localization.Away aux_sym_1596)) Ω₀).injective.comp
      (IsFractionRing.injective (Localization.Away aux_sym_1596) (FractionRing (Localization.Away aux_sym_1596)))
  let alg : Algebra (aux_sym_1256.aux_sym_7932 p) Ω₀ :=
    (ι₀.comp (algebraMap (aux_sym_1256.aux_sym_7932 p) (Localization.Away aux_sym_1596))).toAlgebra
  let j₀ : Localization.Away aux_sym_1596 →ₐ[aux_sym_1256.aux_sym_7932 p] Ω₀ := { ι₀ with commutes' := fun _ => rfl }
  have aux_sym_1391 : Function.Injective j₀ := h_step_55660
  have h_step_19062 : ∀ P, aux_sym_636 (fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) Ω₀) (c g))
      (aux_sym_3628.map (j₀ : _ →+* Ω₀) x₀) P = WittVector.map (j₀ : _ →+* Ω₀) (aux_sym_636 c₀ x₀ P) :=
    fun P => (witt_ring_hom_of_mvpoly_lem_4 j₀ c x₀ P).symm
  have aux_sym_398 : ∀ Q, ev (aux_sym_1256.aux_sym_7932 p) (fun _ : σ ⊕ ν => n) (aux_sym_3628.map (j₀ : _ →+* Ω₀) x₀) Q =
      j₀ (i₀ Q) := by
    intro Q
    rw [aux_lem_7174]
    change j₀ (ev _ _ (aux_sym_3628.map (i₀ : _ →+* _) (aux_sym_3790 p (fun _ : σ ⊕ ν => n) (aux_sym_1256.aux_sym_7932 p))) Q) = _
    rw [aux_lem_7174, aux_eq_lem_5603]
  refine ⟨Ω₀, inferInstance, inferInstance, alg, aux_sym_3628.map (j₀ : _ →+* Ω₀) x₀,
    fun f => aux_sym_3628.map (j₀ : _ →+* Ω₀) (Z₀ f), fun f => WittVector.map (j₀ : _ →+* Ω₀) (β₀ f),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a b hab => hi₀ (aux_sym_1391 ((aux_sym_398 a).symm.trans (hab.trans (aux_sym_398 b))))
  · rw [h_step_19062, WittVector.map_coeff, h_step_21697]
    intro h
    exact hu.ne_zero (aux_sym_1391 (h.trans (map_zero j₀).symm))
  · intro f i
    rw [coeff_eq_of_mvpoly_poly_lem, h_step_19062, h_step_19062, ← h_step_50784 f i, map_mul]
    rfl
  · intro f
    rw [coeff_eq_of_mvpoly_poly_lem, h_step_19062, h_step_19062, ← hβ₀ f, map_mul]
  intro G hG
  have hE : ev (aux_sym_1256.aux_sym_7932 p) _ (wittDef_30 x₀ Z₀ β₀) G = 0 := by
    apply aux_sym_1391
    rw [map_zero, ← aux_lem_7174, witt_of_ring_hom_lem_2]
    exact hG
  intro S _ _ _ x Θ Z β
  dsimp only
  intro hD h_step_55198 aux_sym_5944 hβ
  have hΘ : Θ = 0 := by rwa [hW, mvpolyPolyEvalDef_14, Polynomial.eval₂_X] at h_step_55198
  subst hΘ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) S).injective p
  let h_step_6267 := ev (aux_sym_1256.aux_sym_7932 p) (fun _ : σ ⊕ ν => n) x
  have hφ : h_step_6267 aux_sym_1596 ≠ 0 := fun h => hD ((hD0 S x).trans h)
  let ψ : Localization.Away aux_sym_1596 →+* S :=
    IsLocalization.lift (M := Submonoid.powers aux_sym_1596) (g := (h_step_6267 : _ →+* S)) fun t => by
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 t.2
      rw [← hm, map_pow]
      exact (Ne.isUnit hφ).pow m
  have hψ : ∀ a, ψ (algebraMap _ (Localization.Away aux_sym_1596) a) = h_step_6267 a := fun a =>
    IsLocalization.lift_eq _ a
  have h_step_20513 : ∀ r, ψ (algebraMap (aux_sym_1256.aux_sym_7932 p) (Localization.Away aux_sym_1596) r) =
      algebraMap (aux_sym_1256.aux_sym_7932 p) S r := by
    intro r
    rw [IsScalarTower.algebraMap_apply (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : σ ⊕ ν => n),
      hψ]
    exact h_step_6267.commutes r
  let h_step_37421 : Localization.Away aux_sym_1596 →ₐ[aux_sym_1256.aux_sym_7932 p] S := { ψ with commutes' := h_step_20513 }
  have hx : ∀ l,
      WittVector.truncate n (x l) = WittVector.truncate n (aux_sym_3628.map (h_step_37421 : _ →+* S) x₀ l) := by
    intro l
    rw [witt_coeff_iff_lem_4]
    intro j hj
    have hu : (aux_sym_3790 p (fun _ : σ ⊕ ν => n) (aux_sym_1256.aux_sym_7932 p) l).coeff j =
        MvPolynomial.X ⟨(l, j), hj⟩ := by
      simp [aux_sym_3790, hj]
    change _ = h_step_37421 (i₀ ((aux_sym_3790 p (fun _ : σ ⊕ ν => n) (aux_sym_1256.aux_sym_7932 p) l).coeff j))
    rw [hu]
    exact ((hψ (MvPolynomial.X ⟨(l, j), hj⟩)).trans
      (aux_lem_23598 (K := aux_sym_1256.aux_sym_7932 p) (fun _ : σ ⊕ ν => n) x ⟨(l, j), hj⟩)).symm
  have h_step_21989 : ∀ P, aux_sym_636 (fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) S) (c g))
      (aux_sym_3628.map (h_step_37421 : _ →+* S) x₀) P = WittVector.map (h_step_37421 : _ →+* S) (aux_sym_636 c₀ x₀ P) :=
    fun P => (witt_ring_hom_of_mvpoly_lem_4 h_step_37421 c x₀ P).symm
  have aux_sym_6778 : ∀ P, WittVector.truncate n
      (aux_sym_636 (fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (h_step_37421 : _ →+* S) (aux_sym_636 c₀ x₀ P)) := by
    intro P
    rw [← h_step_21989]
    exact witt_eq_of_mvpoly_lem_3 n _ hx P
  have hZS : ∀ f i, WittVector.truncate n (Z f i) =
      WittVector.truncate n (WittVector.map (h_step_37421 : _ →+* S) (Z₀ f i)) := by
    intro f i
    have h' : WittVector.map (h_step_37421 : _ →+* S) (aux_sym_636 c₀ x₀ ℬ.D) *
        WittVector.map (h_step_37421 : _ →+* S) (Z₀ f i) =
        WittVector.map (h_step_37421 : _ →+* S) (aux_sym_636 c₀ x₀ ((ℬ.z f i).coeff 0)) := by
      rw [← map_mul, h_step_50784 f i]
    exact witt_eq_of_coeff_lem_13 n hD (aux_sym_6778 ℬ.D) (aux_sym_6778 _) ((aux_sym_5944 f i).trans (coeff_eq_of_mvpoly_poly_lem _ _ _)) h'
  have h_step_13205 : ∀ f, WittVector.truncate n (β f) =
      WittVector.truncate n (WittVector.map (h_step_37421 : _ →+* S) (β₀ f)) := by
    intro f
    have h' : WittVector.map (h_step_37421 : _ →+* S) (aux_sym_636 c₀ x₀ ℬ.D) *
        WittVector.map (h_step_37421 : _ →+* S) (β₀ f) =
        WittVector.map (h_step_37421 : _ →+* S) (aux_sym_636 c₀ x₀ ((ℬ.β f).coeff 0)) := by
      rw [← map_mul, hβ₀ f]
    exact witt_eq_of_coeff_lem_13 n hD (aux_sym_6778 ℬ.D) (aux_sym_6778 _) ((hβ f).trans (coeff_eq_of_mvpoly_poly_lem _ _ _)) h'
  have e := congrArg h_step_37421 hE
  rw [map_zero, ← aux_lem_7174, witt_of_ring_hom_lem_2] at e
  rw [← e]
  refine aux_eq_lem_8218 (K := aux_sym_1256.aux_sym_7932 p) _ (fun l j hj => ?_) G
  rcases l with l | (⟨f, i⟩ | f)
  · exact witt_coeff_iff_lem_4.1 (hx l) j hj
  · exact witt_coeff_iff_lem_4.1 (hZS f i) j hj
  · exact witt_coeff_iff_lem_4.1 (h_step_13205 f) j hj

end aux_sym_5167.aux_sym_311
