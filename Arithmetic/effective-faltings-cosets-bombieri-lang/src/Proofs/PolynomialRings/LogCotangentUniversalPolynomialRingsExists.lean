module
public import Proofs.PolynomialRings.LogCotangentWittSubspaceNs16

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace PolynomialRingsNs1118

abbrev IsPolynomialRingsExistsPred88 (ρ : ι → MvPolynomial (Fin (r + 1)) k) (b : Fin (r + 1)) (R : Type) [CommRing R]
    [Algebra k R] : Type :=
  {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0}

private theorem polynomial_rings_eq_lem_6860 {t : ℕ} {R : Type} [CommRing R] (ε : Option (Fin t × Bool)) :
    absDef_584 (1 : Fin t → Rˣ) ε = 1 := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [absDef_584]

section Universal
variable {T : PolynomialRingsNs1094 ρ} {t : ℕ} {E : PolynomialRingsNs1118 T t} (hT : ∀ j, T.IsChart j)
  (σ : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R], IsPolynomialRingsExistsPred88 ρ b R → E.ArtinGaloisNs1088 R)
  (hσ : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (x : IsPolynomialRingsExistsPred88 ρ b R),
    T.ArtinGaloisNs1958 (E.proj (σ b R x)) b x.1)
  (mvpoly_poly_coeff_eq_lem_106 : ∀ (b : Fin (r + 1)) (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (x : IsPolynomialRingsExistsPred88 ρ b R) (y : IsPolynomialRingsExistsPred88 ρ b S), (∀ l, y.1 l = f (x.1 l)) →
    E.map f (σ b R x) = σ b S y)

include hT in
private theorem polynomial_rings_eq_zero_lem_32 {b c : Fin (r + 1)} {R : Type} [CommRing R] [Algebra k R] {x : Fin (r + 1) → R}
    (hx : x b = 1 ∧ ∀ i, aeval x (ρ i) = 0) {u : R} (hu : u * x c = 1) :
    (fun l => u * x l) c = 1 ∧ ∀ i, aeval (fun l => u * x l) (ρ i) = 0 := by
  obtain ⟨P, hP⟩ := T.schemes_curves_exists_lem_120 (hT b) hx.1 hx.2
  exact T.matrix_linear_iff_lem_538 (T.smul (hT c) hP hu)

include hT in
private theorem mvpolyPolyDef_1390 (b c : Fin (r + 1)) :
    ∃ (V : Type) (_ : CommRing V) (_ : Algebra k V) (x : IsPolynomialRingsExistsPred88 ρ b V) (y : IsPolynomialRingsExistsPred88 ρ c V),
      (∀ l, x.1 l = x.1 c * y.1 l) ∧
      (∀ v : V, ∃ (p : MvPolynomial (Fin (r + 1)) k) (n : ℕ), aeval x.1 p = x.1 c ^ n * v) ∧
      ∀ (R : Type) [CommRing R] [Algebra k R] (x' : IsPolynomialRingsExistsPred88 ρ b R) (y' : IsPolynomialRingsExistsPred88 ρ c R),
        (∀ l, x'.1 l = x'.1 c * y'.1 l) → ∃ ψ : V →ₐ[k] R, ∀ l, ψ (x.1 l) = x'.1 l ∧ ψ (y.1 l) = y'.1 l := by
  classical
  let J : Ideal (MvPolynomial (Fin (r + 1)) k) := Ideal.span (insert (X b - 1) (Set.range ρ))
  let A := MvPolynomial (Fin (r + 1)) k ⧸ J
  let g : A := Ideal.Quotient.mk J (X c)
  let V := Localization.Away g
  let pt : Fin (r + 1) → V := fun l => algebraMap A V (Ideal.Quotient.mk J (X l))
  have matrix_linear_exists_lem_288 : ∀ p, aeval pt p = algebraMap A V (Ideal.Quotient.mk J p) := fun p => by
    have h : (aeval pt : MvPolynomial (Fin (r + 1)) k →ₐ[k] V) =
        (IsScalarTower.toAlgHom k A V).comp (Ideal.Quotient.mkₐ k J) :=
      MvPolynomial.algHom_ext fun l => by simp [pt]; rfl
    exact DFunLike.congr_fun h p
  have hb : pt b = 1 := by
    show algebraMap A V (Ideal.Quotient.mk J (X b)) = 1
    rw [← map_one (algebraMap A V), ← map_one (Ideal.Quotient.mk J)]
    congr 1
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hρ : ∀ i, aeval pt (ρ i) = 0 := fun i => by
    have hmem : ρ i ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    rw [matrix_linear_exists_lem_288, Ideal.Quotient.eq_zero_iff_mem.2 hmem, map_zero]
  let w : V := IsLocalization.Away.invSelf g
  have hw : w * pt c = 1 := by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf g
  refine ⟨V, inferInstance, inferInstance, ⟨pt, hb, hρ⟩, ⟨fun l => w * pt l, polynomial_rings_eq_zero_lem_32 hT ⟨hb, hρ⟩ hw⟩, fun l => ?_,
    fun v => ?_, fun R _ _ x' y' hxy => ?_⟩
  · show pt l = pt c * (w * pt l)
    rw [← mul_assoc, mul_comm (pt c), hw, one_mul]
  · obtain ⟨⟨a, m⟩, core_arithmetic_eq_lem_15176⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) v
    change IsLocalization.mk' V a m = v at core_arithmetic_eq_lem_15176
    subst core_arithmetic_eq_lem_15176
    obtain ⟨n, hn⟩ := m.2
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨p, n, ?_⟩
    show aeval pt p = pt c ^ n * _
    rw [matrix_linear_exists_lem_288, ← IsLocalization.mk'_spec' V (Ideal.Quotient.mk J p) m, ← hn, map_pow]
  · have det_exists_lem_30 : J ≤ RingHom.ker (aeval x'.1 : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) := by
      rw [Ideal.span_le]
      rintro p (rfl | ⟨i, rfl⟩)
      · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_X, map_one]
        rw [x'.2.1, sub_self]
      · exact x'.2.2 i
    let φ : A →ₐ[k] R := Ideal.Quotient.liftₐ J (aeval x'.1) fun p hp => det_exists_lem_30 hp
    have hφ : ∀ p, φ (Ideal.Quotient.mk J p) = aeval x'.1 p := fun p => rfl
    have hu : IsUnit (φ g) := by
      rw [hφ, aeval_X]
      exact IsUnit.of_mul_eq_one (y'.1 b) (by rw [← hxy b, x'.2.1])
    let ψ : V →ₐ[k] R := IsLocalization.Away.liftAlgHom g hu
    have hψ : ∀ a, ψ (algebraMap A V a) = φ a := fun a => by simp [ψ]
    have h_step_hyp_46412 : ∀ l, ψ (pt l) = x'.1 l := fun l => by
      show ψ (algebraMap A V _) = _
      rw [hψ, hφ, aeval_X]
    have hw' : ψ w * x'.1 c = 1 := by rw [← h_step_hyp_46412 c, ← map_mul, hw, map_one]
    refine ⟨ψ, fun l => ⟨h_step_hyp_46412 l, ?_⟩⟩
    show ψ (w * pt l) = y'.1 l
    rw [map_mul, h_step_hyp_46412, hxy l]
    linear_combination (y'.1 l) * hw'

include hT hσ in
private theorem polynomial_rings_eq_lem_6454 {b c : Fin (r + 1)} {R : Type} [CommRing R] [Algebra k R] (x : IsPolynomialRingsExistsPred88 ρ b R)
    (y : IsPolynomialRingsExistsPred88 ρ c R) (hxy : ∀ l, x.1 l = x.1 c * y.1 l) :
    ∃ s : Fin t → Rˣ, σ b R x - σ c R y = E.convexMeasureDef_208 (.ofMul s) := by
  obtain ⟨P, hP⟩ := T.schemes_curves_exists_lem_120 (hT b) x.2.1 x.2.2
  have hu : y.1 b * x.1 c = 1 := by rw [mul_comm, ← hxy, x.2.1]
  have hPc : T.ArtinGaloisNs1958 P c y.1 := by
    have h := T.smul (hT c) hP hu
    convert h using 1
    funext l
    rw [Pi.smul_apply, smul_eq_mul, hxy l, ← mul_assoc, hu, one_mul]
  have h0 : E.proj (σ b R x - σ c R y) = 0 := by
    rw [map_sub, T.ext (hσ b R x) hP, T.ext (hσ c R y) hPc, sub_self]
  obtain ⟨s, hs⟩ := (E.exact _).1 h0
  exact ⟨s.toMul, hs.symm⟩

include mvpoly_poly_coeff_eq_lem_106 in
private theorem polynomial_rings_eq_lem_5684 {b c : Fin (r + 1)} {V R : Type} [CommRing V] [Algebra k V] [CommRing R]
    [Algebra k R] (ψ : V →ₐ[k] R) (x : IsPolynomialRingsExistsPred88 ρ b V) (y : IsPolynomialRingsExistsPred88 ρ c V) (x' : IsPolynomialRingsExistsPred88 ρ b R)
    (y' : IsPolynomialRingsExistsPred88 ρ c R) (hx : ∀ l, x'.1 l = ψ (x.1 l)) (hy : ∀ l, y'.1 l = ψ (y.1 l)) (s : Fin t → Vˣ)
    (s' : Fin t → Rˣ) (hs : σ b V x - σ c V y = E.convexMeasureDef_208 (.ofMul s))
    (hs' : σ b R x' - σ c R y' = E.convexMeasureDef_208 (.ofMul s')) (ε : Option (Fin t × Bool)) :
    absDef_584 s' ε = ψ (absDef_584 s ε) := by
  have h : E.convexMeasureDef_208 (.ofMul s') = E.map ψ (E.convexMeasureDef_208 (.ofMul s)) := by
    rw [← hs', ← hs, map_sub, mvpoly_poly_coeff_eq_lem_106 b V R ψ x x' hx, mvpoly_poly_coeff_eq_lem_106 c V R ψ y y' hy]
  rw [E.prop_fld_874] at h
  obtain rfl := Additive.ofMul.injective (E.inj_eq_fld h)
  exact polynomial_rings_eq_lem_4494 (ψ : V →+* R) s ε

include hT hσ mvpoly_poly_coeff_eq_lem_106 in
private theorem mvpoly_poly_exists_of_coeff_lem (b c : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    ∃ (n : ℕ) (A : MvPolynomial (Fin (r + 1)) k), ∀ (R : Type) [CommRing R] [Algebra k R] (x : IsPolynomialRingsExistsPred88 ρ b R)
      (y : IsPolynomialRingsExistsPred88 ρ c R), (∀ l, x.1 l = x.1 c * y.1 l) → ∀ s : Fin t → Rˣ,
      σ b R x - σ c R y = E.convexMeasureDef_208 (.ofMul s) → aeval x.1 A = x.1 c ^ n * absDef_584 s ε := by
  obtain ⟨V, _, _, convexMeasureDef_152, artinGaloisDef_864, hrel, hnum, hlift⟩ := mvpolyPolyDef_1390 hT b c
  obtain ⟨schemesCurvesDef_666, artin_galois_eq_lem_4258⟩ := polynomial_rings_eq_lem_6454 hT σ hσ convexMeasureDef_152 artinGaloisDef_864 hrel
  obtain ⟨A, n, hA⟩ := hnum (absDef_584 schemesCurvesDef_666 ε)
  refine ⟨n, A, fun R _ _ x y hxy s hs => ?_⟩
  obtain ⟨ψ, hψ⟩ := hlift R x y hxy
  rw [polynomial_rings_eq_lem_5684 σ mvpoly_poly_coeff_eq_lem_106 ψ convexMeasureDef_152 artinGaloisDef_864 x y (fun l => (hψ l).1.symm) (fun l => (hψ l).2.symm) schemesCurvesDef_666 s artin_galois_eq_lem_4258 hs ε,
    ← (hψ c).1, ← map_pow, ← map_mul, ← hA, comp_aeval_apply]
  exact congrArg (fun f => aeval f A) (funext fun l => (hψ l).1.symm)

include hT hσ mvpoly_poly_coeff_eq_lem_106 in
private theorem polynomial_rings_prop_of_mvpoly_poly_lem_764 (N₁ : ℕ)
    (A : Fin (r + 1) → Fin (r + 1) → Option (Fin t × Bool) → MvPolynomial (Fin (r + 1)) k)
    (hA : ∀ b c ε (R : Type) [CommRing R] [Algebra k R] (x : IsPolynomialRingsExistsPred88 ρ b R) (y : IsPolynomialRingsExistsPred88 ρ c R),
      (∀ l, x.1 l = x.1 c * y.1 l) → ∀ s : Fin t → Rˣ, σ b R x - σ c R y = E.convexMeasureDef_208 (.ofMul s) →
      aeval x.1 (A b c ε) = x.1 c ^ N₁ * absDef_584 s ε)
    (b b' b'' : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    ∃ m : ℕ, ∀ (R : Type) [CommRing R] [Algebra k R] (x : IsPolynomialRingsExistsPred88 ρ b R) (x' : IsPolynomialRingsExistsPred88 ρ b' R),
      (∀ l, x.1 l = x.1 b' * x'.1 l) → ∀ s : Fin t → Rˣ, σ b R x - σ b' R x' = E.convexMeasureDef_208 (.ofMul s) →
      x.1 b'' ^ m * (aeval x.1 (A b b'' ε) - x.1 b' ^ N₁ * aeval x'.1 (A b' b'' ε) * absDef_584 s ε) = 0 := by
  obtain ⟨V, _, _, convexMeasureDef_152, artinGaloisDef_864, hrel, -, hlift⟩ := mvpolyPolyDef_1390 hT b b'
  obtain ⟨schemesCurvesDef_666, artin_galois_eq_lem_4258⟩ := polynomial_rings_eq_lem_6454 hT σ hσ convexMeasureDef_152 artinGaloisDef_864 hrel
  let W := Localization.Away (convexMeasureDef_152.1 b'')
  let φ : V →ₐ[k] W := IsScalarTower.toAlgHom k V W
  have h_step_hyp_8498 : ∀ {c : Fin (r + 1)} (z : IsPolynomialRingsExistsPred88 ρ c V),
      (fun l => φ (z.1 l)) c = 1 ∧ ∀ i, aeval (fun l => φ (z.1 l)) (ρ i) = 0 := fun z =>
    ⟨by simp [z.2.1], fun i => by rw [← comp_aeval_apply, z.2.2 i, map_zero]⟩
  let w : IsPolynomialRingsExistsPred88 ρ b W := ⟨fun l => φ (convexMeasureDef_152.1 l), h_step_hyp_8498 convexMeasureDef_152⟩
  let w' : IsPolynomialRingsExistsPred88 ρ b' W := ⟨fun l => φ (artinGaloisDef_864.1 l), h_step_hyp_8498 artinGaloisDef_864⟩
  let gi : W := IsLocalization.Away.invSelf (convexMeasureDef_152.1 b'')
  have hgi : gi * w.1 b'' = 1 := by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf _
  let z : IsPolynomialRingsExistsPred88 ρ b'' W := ⟨fun l => gi * w.1 l, polynomial_rings_eq_zero_lem_32 hT w.2 hgi⟩
  have h_step_hyp_16744 : ∀ l, w.1 l = w.1 b' * w'.1 l := fun l => by
    show φ _ = φ _ * φ _
    rw [← map_mul, ← hrel]
  have hwz : ∀ l, w.1 l = w.1 b'' * z.1 l := fun l => by
    show w.1 l = w.1 b'' * (gi * w.1 l)
    rw [← mul_assoc, mul_comm (w.1 b''), hgi, one_mul]
  have h_step_hyp_16488 : ∀ l, w'.1 l = w'.1 b'' * z.1 l := fun l => by
    show w'.1 l = w'.1 b'' * (gi * w.1 l)
    linear_combination (-(w'.1 b'') * gi) * h_step_hyp_16744 l + (gi * w'.1 l) * h_step_hyp_16744 b'' - (w'.1 l) * hgi
  obtain ⟨t₁, ht₁⟩ := polynomial_rings_eq_lem_6454 hT σ hσ w z hwz
  obtain ⟨t₂, ht₂⟩ := polynomial_rings_eq_lem_6454 hT σ hσ w' z h_step_hyp_16488
  let core_arithmetic_mem_lem_1062 : Fin t → Wˣ := fun j => Units.map (φ : V →* W) (schemesCurvesDef_666 j)
  have h_step_hyp_13802 : σ b W w - σ b' W w' = E.convexMeasureDef_208 (.ofMul core_arithmetic_mem_lem_1062) := by
    have h : σ b W w - σ b' W w' = E.map φ (E.convexMeasureDef_208 (.ofMul schemesCurvesDef_666)) := by
      rw [← artin_galois_eq_lem_4258, map_sub, mvpoly_poly_coeff_eq_lem_106 b V W φ convexMeasureDef_152 w (fun l => rfl), mvpoly_poly_coeff_eq_lem_106 b' V W φ artinGaloisDef_864 w' (fun l => rfl)]
    rw [h, E.prop_fld_874]
  have ht : t₁ = core_arithmetic_mem_lem_1062 * t₂ := by
    apply Additive.ofMul.injective
    apply E.inj_eq_fld
    rw [← ht₁, ofMul_mul, map_add, ← h_step_hyp_13802, ← ht₂, sub_add_sub_cancel]
  have witt_subspace_eq_zero_lem_174 : algebraMap V W (aeval convexMeasureDef_152.1 (A b b'' ε) - convexMeasureDef_152.1 b' ^ N₁ * aeval artinGaloisDef_864.1 (A b' b'' ε) * absDef_584 schemesCurvesDef_666 ε)
      = 0 := by
    have e1 := hA b b'' ε W w z hwz t₁ ht₁
    have e2 := hA b' b'' ε W w' z h_step_hyp_16488 t₂ ht₂
    have matrix_linear_eq_lem_662 : φ (absDef_584 schemesCurvesDef_666 ε) = absDef_584 core_arithmetic_mem_lem_1062 ε := (polynomial_rings_eq_lem_4494 (φ : V →+* W) schemesCurvesDef_666 ε).symm
    change φ _ = 0
    rw [map_sub, map_mul, map_mul, map_pow, comp_aeval_apply, comp_aeval_apply, matrix_linear_eq_lem_662]
    change aeval w.1 _ - w.1 b' ^ N₁ * aeval w'.1 _ * _ = 0
    rw [e1, e2, ht, polynomial_rings_eq_lem_3378, h_step_hyp_16744 b'']
    ring
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (convexMeasureDef_152.1 b'')) W _).1 witt_subspace_eq_zero_lem_174
  refine ⟨m, fun R _ _ x x' hxx' s hs => ?_⟩
  obtain ⟨ψ, hψ⟩ := hlift R x x' hxx'
  have hx : x.1 = fun l => ψ (convexMeasureDef_152.1 l) := funext fun l => (hψ l).1.symm
  have hx' : x'.1 = fun l => ψ (artinGaloisDef_864.1 l) := funext fun l => (hψ l).2.symm
  have h := congrArg ψ hm
  rw [map_zero] at h
  simp only [map_mul, map_sub, map_pow, comp_aeval_apply] at h
  rw [polynomial_rings_eq_lem_5684 σ mvpoly_poly_coeff_eq_lem_106 ψ convexMeasureDef_152 artinGaloisDef_864 x x' (fun l => (hψ l).1.symm) (fun l => (hψ l).2.symm) schemesCurvesDef_666 s artin_galois_eq_lem_4258 hs ε, hx, hx']
  exact h

end Universal

variable {T : PolynomialRingsNs1094 ρ} {t : ℕ} {E : PolynomialRingsNs1118 T t}

theorem polynomial_rings_exists_lem_30 (hT : ∀ j, T.IsChart j) (hE : E.IsWittPrimeExistsPred10) : Nonempty E.PolynomialRingsNs66 := by
  choose σ hσ mvpoly_poly_coeff_eq_lem_106 using hE
  choose n A hA using fun b c ε => mvpoly_poly_exists_of_coeff_lem hT σ hσ mvpoly_poly_coeff_eq_lem_106 b c ε
  obtain ⟨N₁, hN₁⟩ : ∃ N₁, ∀ b c ε, n b c ε ≤ N₁ :=
    ⟨Finset.univ.sup fun q : Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool) => n q.1 q.2.1 q.2.2,
      fun b c ε => Finset.le_sup (f := fun q : Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool) =>
        n q.1 q.2.1 q.2.2) (Finset.mem_univ (b, c, ε))⟩
  obtain ⟨A', hA', h_ne_zero_hyp_620⟩ : ∃ A' : Fin (r + 1) → Fin (r + 1) → Option (Fin t × Bool) → MvPolynomial (Fin (r + 1)) k,
      (∀ b c ε (R : Type) [CommRing R] [Algebra k R] (x : IsPolynomialRingsExistsPred88 ρ b R) (y : IsPolynomialRingsExistsPred88 ρ c R),
        (∀ l, x.1 l = x.1 c * y.1 l) → ∀ s : Fin t → Rˣ, σ b R x - σ c R y = E.convexMeasureDef_208 (.ofMul s) →
        aeval x.1 (A' b c ε) = x.1 c ^ N₁ * absDef_584 s ε) ∧ ∀ b c, A' b c none = X c ^ N₁ := by
    refine ⟨fun b c ε => ε.elim (X c ^ N₁) fun e => X c ^ (N₁ - n b c (some e)) * A b c (some e),
      fun b c ε R _ _ x y hxy s hs => ?_, fun b c => rfl⟩
    rcases ε with _ | e
    · simp
    · show aeval x.1 (X c ^ (N₁ - n b c (some e)) * A b c (some e)) = _
      rw [map_mul, map_pow, aeval_X, hA b c (some e) R x y hxy s hs, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (hN₁ b c (some e))]
  choose m hm using fun b b' b'' ε => polynomial_rings_prop_of_mvpoly_poly_lem_764 hT σ hσ mvpoly_poly_coeff_eq_lem_106 N₁ A' hA' b b' b'' ε
  obtain ⟨M, hM, h_step_hyp_27176⟩ : ∃ M, M ≠ 0 ∧ ∀ b b' b'' ε, m b b' b'' ε ≤ M :=
    ⟨(Finset.univ.sup fun q : Fin (r + 1) × Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool) =>
      m q.1 q.2.1 q.2.2.1 q.2.2.2) + 1, Nat.succ_ne_zero _, fun b b' b'' ε =>
      (Finset.le_sup (f := fun q : Fin (r + 1) × Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool) =>
        m q.1 q.2.1 q.2.2.1 q.2.2.2) (Finset.mem_univ (b, b', b'', ε))).trans (Nat.le_succ _)⟩
  refine ⟨{
    sec := σ
    prop_fld_1938 := hσ
    prop_fld_1934 := mvpoly_poly_coeff_eq_lem_106
    N := N₁ + M
    H := fun b c ε => X c ^ M * A' b c ε
    mvpoly_poly_eq_fld := fun b c => ?_
    prop_fld_78 := ?_
    prop_fld_158 := ?_
    prop_fld_1482 := ?_ }⟩
  · rw [h_ne_zero_hyp_620, ← pow_add, Nat.add_comm M N₁]
  · intro b R _ _ Q x hx ε
    have hxx : ∀ l, x l = x b * x l := fun l => by rw [(T.matrix_linear_iff_lem_538 hx).1, one_mul]
    obtain ⟨s, hs⟩ := polynomial_rings_eq_lem_6454 hT σ hσ ⟨x, T.matrix_linear_iff_lem_538 hx⟩ ⟨x, T.matrix_linear_iff_lem_538 hx⟩ hxx
    have hs1 : s = 1 := by
      apply Additive.ofMul.injective
      apply E.inj_eq_fld
      rw [← hs, sub_self, ofMul_one, map_zero]
    have e := hA' b b ε R ⟨x, T.matrix_linear_iff_lem_538 hx⟩ ⟨x, T.matrix_linear_iff_lem_538 hx⟩ hxx s hs
    dsimp only at e
    rw [map_mul, map_pow, aeval_X, e, hs1, polynomial_rings_eq_lem_6860, (T.matrix_linear_iff_lem_538 hx).1]
    simp
  · intro b b' R _ _ Q x x' hx hx' s hs b'' ε
    have hxx : ∀ l, x l = x b' * x' l := fun l => congrFun (T.prop_fld_2234 hx hx') l
    have e := hm b b' b'' ε R ⟨x, T.matrix_linear_iff_lem_538 hx⟩ ⟨x', T.matrix_linear_iff_lem_538 hx'⟩ hxx s hs
    dsimp only at e
    have e' : x b'' ^ M * (aeval x (A' b b'' ε) - x b' ^ N₁ * aeval x' (A' b' b'' ε) * absDef_584 s ε) = 0 := by
      rw [← Nat.sub_add_cancel (h_step_hyp_27176 b b' b'' ε), pow_add, mul_assoc, e, mul_zero]
    simp only [map_mul, map_pow, aeval_X]
    rw [hxx b''] at e' ⊢
    linear_combination e'
  · intro b c L _ _ Q x hx hc ε
    simp only [map_mul, map_pow, aeval_X, hc, zero_pow hM, zero_mul]

end PolynomialRingsNs1118
end Corollaries.LogCotangent
