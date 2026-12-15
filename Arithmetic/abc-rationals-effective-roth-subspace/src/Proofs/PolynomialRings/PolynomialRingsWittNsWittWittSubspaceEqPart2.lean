import Proofs.WittSubspace.WittSubspaceNs138AtPrimeWittSubspaceAt
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Proofs.WittSubspace.WittSubspaceWeightsNs12WittSubspaceWitt

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138.PolynomialRingsWittNs
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section General
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem witt_subspace_eq_lem_2296 (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (mvpolyPolyDef_56 c x) = mvpolyPolyDef_56 (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [mvpolyPolyDef_56]
  · intro i; cases i <;> simp [mvpolyPolyDef_56]

theorem deriv_sum_eq_of_mvpoly_poly_lem_70 (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (mvpolyPolyDef_56 c x f) = mvpolyPolyDef_56 (φ ∘ c) (φ ∘ x) f := by
  rw [← witt_subspace_eq_lem_2296]; rfl

theorem poly_deriv_eq_of_mvpoly_lem_32 (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (mvpolyPolyDef_1012 c x Θ a) = mvpolyPolyDef_1012 (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [mvpolyPolyDef_1012, Polynomial.hom_eval₂, witt_subspace_eq_lem_2296]

theorem witt_subspace_prop_of_mvpoly_poly_lem_276 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : IsMvpolyPolyPropPred66 I c) : IsMvpolyPolyPropPred66 I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

theorem polynomial_rings_prop_lem_524 {Φ B : Type} {s : ℕ} (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) (φ : S →+* S') {c : γ →
    S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜 c T Θ v) :
    WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← deriv_sum_eq_of_mvpoly_poly_lem_70]; exact h1.map φ, by rw [← poly_deriv_eq_of_mvpoly_lem_32, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← deriv_sum_eq_of_mvpoly_poly_lem_70, ← poly_deriv_eq_of_mvpoly_lem_32, ← map_mul, h3 f]

end General

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem witt_eq_lem_202 (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

theorem witt_coeff_eq_lem_86 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem polynomial_rings_eq_zero_of_witt_coeff_lem [CharP R p] {e u : WittVector p R} (he : e * u = 0)
    (hu : IsUnit (u.coeff 0)) : e = 0 := by
  have key : ∀ j, ∀ i < j, e.coeff i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      · have h1 : (e * u).coeff i = e.coeff i * u.coeff 0 ^ p ^ i := by
          rw [WittVector.eq_iterate_verschiebung ih, witt_eq_lem_202]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, witt_coeff_eq_lem_86, WittVector.shift_coeff,
            add_zero, ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)

theorem polynomial_rings_eq_of_witt_poly_lem [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
    (ha : g.eval a = 0) (hb : g.eval b = 0) (h0 : a.coeff 0 = b.coeff 0)
    (hu : IsUnit (((Polynomial.derivative g).eval a).coeff 0)) : b = a := by
  obtain ⟨r, hr⟩ := Polynomial.binomExpansion g a (b - a)
  rw [add_sub_cancel, hb, ha] at hr
  have hz : (b - a).coeff 0 = 0 := by
    have := map_sub (WittVector.constantCoeff (p := p) (R := R)) b a
    simp only [WittVector.constantCoeff_apply] at this
    rw [this, h0, sub_self]
  have hm : (b - a) * ((Polynomial.derivative g).eval a + r * (b - a)) = 0 := by
    linear_combination -hr
  refine sub_eq_zero.mp (polynomial_rings_eq_zero_of_witt_coeff_lem hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu

theorem polynomial_rings_prop_of_witt_coeff_lem [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

theorem polynomial_rings_prop_of_witt_lem {n : ℕ} {a b : WittVector p R}
    (h : WittVector.truncate n a = WittVector.truncate n b) : WittSubspaceNs940.IsCoeffWittLtPred n a b := by
  intro j hj
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this

theorem witt_eq_lem_152 {n : ℕ} {a b : WittVector p R} (h : WittSubspaceNs940.IsCoeffWittLtPred n a b) :
    WittVector.truncate n a = WittVector.truncate n b :=
  TruncatedWittVector.ext fun i => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i i.2]

end Witt

section Factors
variable {k : Type} [Field k] {s : ℕ}

def mvpolyPolyMvpolyDef_58 (q : Polynomial (MvPolynomial (Fin s) k)) :
    List (Polynomial (MvPolynomial (Fin s) k)) :=
  (UniqueFactorizationMonoid.factors q).toList

def mvpolyPolyMvpolyDef_324 (q : Polynomial (MvPolynomial (Fin s) k)) (i : Fin (mvpolyPolyMvpolyDef_58 q).length) :
    Polynomial (MvPolynomial (Fin s) k) :=
  (mvpolyPolyMvpolyDef_58 q).get i * Polynomial.C (Ring.inverse ((mvpolyPolyMvpolyDef_58 q).get i).leadingCoeff)

def mvpolyPolyMvpolyDef_354 (q : Polynomial (MvPolynomial (Fin s) k)) (i : Fin (mvpolyPolyMvpolyDef_58 q).length) :
    Polynomial (MvPolynomial (Fin s) k) :=
  ∏ j ∈ Finset.univ.erase i, mvpolyPolyMvpolyDef_324 q j

variable {q : Polynomial (MvPolynomial (Fin s) k)}

theorem irred_dvd_lem (i : Fin (mvpolyPolyMvpolyDef_58 q).length) : (mvpolyPolyMvpolyDef_58 q).get i ∣ q :=
  UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toList.mp (List.get_mem _ _))

theorem irred_prop_lem_6 (i : Fin (mvpolyPolyMvpolyDef_58 q).length) :
    Irreducible ((mvpolyPolyMvpolyDef_58 q).get i) :=
  UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toList.mp (List.get_mem _ _))

theorem polynomial_rings_prop_lem_930 (hq : q.Monic) (i : Fin (mvpolyPolyMvpolyDef_58 q).length) :
    IsUnit ((mvpolyPolyMvpolyDef_58 q).get i).leadingCoeff := by
  obtain ⟨r, hr⟩ := irred_dvd_lem i
  have h := congrArg Polynomial.leadingCoeff hr
  rw [Polynomial.leadingCoeff_mul, hq.leadingCoeff] at h
  exact isUnit_iff_exists_inv.mpr ⟨_, h.symm⟩

theorem poly_prop_lem_10 (hq : q.Monic) (i : Fin (mvpolyPolyMvpolyDef_58 q).length) :
    IsUnit (Polynomial.C (Ring.inverse ((mvpolyPolyMvpolyDef_58 q).get i).leadingCoeff)) :=
  Polynomial.isUnit_C.mpr (Ring.inverse_unit (polynomial_rings_prop_lem_930 hq i).unit ▸
    (polynomial_rings_prop_lem_930 hq i).unit⁻¹.isUnit)

theorem polynomial_rings_prop_lem_1368 (hq : q.Monic) (i : Fin (mvpolyPolyMvpolyDef_58 q).length) :
    (mvpolyPolyMvpolyDef_324 q i).Monic := by
  have hu := polynomial_rings_prop_lem_930 hq i
  unfold mvpolyPolyMvpolyDef_324 Polynomial.Monic
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Ring.mul_inverse_cancel _ hu]

theorem irred_prop_lem_50 (hq : q.Monic) (i : Fin (mvpolyPolyMvpolyDef_58 q).length) :
    Irreducible (mvpolyPolyMvpolyDef_324 q i) :=
  (associated_mul_unit_right ((mvpolyPolyMvpolyDef_58 q).get i) _ (poly_prop_lem_10 hq i)).irreducible_iff.mp
    (irred_prop_lem_6 i)

theorem poly_prod_eq_lem_4 (hq : q.Monic) : ∏ i, mvpolyPolyMvpolyDef_324 q i = q := by
  refine Polynomial.eq_of_monic_of_associated
    (Polynomial.monic_prod_of_monic _ _ fun i _ => polynomial_rings_prop_lem_1368 hq i) hq ?_
  have h1 : Associated (∏ i, mvpolyPolyMvpolyDef_324 q i) (∏ i, (mvpolyPolyMvpolyDef_58 q).get i) :=
    Associated.prod _ _ _ fun i _ => associated_mul_unit_left _ _ (poly_prop_lem_10 hq i)
  have h2 : ∏ i, (mvpolyPolyMvpolyDef_58 q).get i = (UniqueFactorizationMonoid.factors q).prod := by
    rw [← List.prod_ofFn, List.ofFn_get, mvpolyPolyMvpolyDef_58, Multiset.prod_toList]
  rw [h2] at h1
  exact h1.trans (UniqueFactorizationMonoid.factors_prod hq.ne_zero)

theorem polynomial_rings_eq_lem_4806 (hq : q.Monic) (i : Fin (mvpolyPolyMvpolyDef_58 q).length) :
    mvpolyPolyMvpolyDef_324 q i * mvpolyPolyMvpolyDef_354 q i = q := by
  rw [mvpolyPolyMvpolyDef_354, Finset.mul_prod_erase _ _ (Finset.mem_univ i), poly_prod_eq_lem_4 hq]

end Factors

section Degrees
variable {k : Type} [Field k]

theorem tot_deg_le_of_mvpoly_poly_lem_124 {R σ τ : Type} [CommRing R] [Algebra R k]
    (g : σ → MvPolynomial τ k) (hg : ∀ i, (g i).totalDegree ≤ 1) (f : MvPolynomial σ R) :
    (aeval g f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ d.support, (g i ^ d i).totalDegree ≤ ∑ i ∈ d.support, d i :=
        Finset.sum_le_sum fun i _ =>
          (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hg i))
    _ ≤ f.totalDegree := le_totalDegree hd

theorem mvpoly_poly_tot_deg_le_lem_82 {γ σ : Type} (e : γ → k) (f : MvPolynomial (γ ⊕ σ) ℤ) :
    (mvpolyPolyDef_56
        (fun g => C (e g)) (X : σ → MvPolynomial σ k) f).totalDegree ≤ f.totalDegree := by
  have h : mvpolyPolyDef_56 (fun g => C (e g)) (X : σ → MvPolynomial σ k) f =
      aeval (Sum.elim (fun g => C (e g)) X) f := by
    simp only [mvpolyPolyDef_56, aeval_def, coe_eval₂Hom]
    exact congrArg (fun φ => eval₂ φ _ f) (algebraMap_int_eq _).symm
  rw [h]
  exact tot_deg_le_of_mvpoly_poly_lem_124 _ (fun i => by cases i <;> simp [totalDegree_C, totalDegree_X]) f

theorem tot_deg_le_of_mvpoly_poly_lem_54 {s : ℕ} (q : Polynomial (MvPolynomial (Fin s) k)) (g : ℕ)
    (h1 : q.natDegree ≤ g) (h2 : ∀ i, (q.coeff i).totalDegree ≤ g) :
    ((optionEquivLeft k (Fin s)).symm q).totalDegree ≤ 2 * g := by
  rw [optionEquivLeft_symm_apply]
  conv_lhs => rw [q.as_sum_support]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aevalTower_C,
    Polynomial.aevalTower_X]
  refine (totalDegree_mul _ _).trans ?_
  have h3 := totalDegree_rename_le (R := k) Option.some (q.coeff i)
  have h4 := totalDegree_pow (X none : MvPolynomial (Option (Fin s)) k) i
  rw [totalDegree_X, mul_one] at h4
  have h5 : i ≤ g := (Polynomial.le_natDegree_of_mem_supp i hi).trans h1
  have := h2 i
  omega

theorem mvpoly_poly_eq_lem_904 {R σ : Type} [CommRing R] [Algebra k R] (y : Option σ → R)
    (P : Polynomial (MvPolynomial σ k)) :
    aeval y ((optionEquivLeft k σ).symm P) =
      (P.map (aeval (y ∘ some) : MvPolynomial σ k →ₐ[k] R).toRingHom).eval (y none) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ, Polynomial.map_add, Polynomial.eval_add]
  | monomial i x =>
    rw [optionEquivLeft_symm_apply, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.aevalTower_C, Polynomial.aevalTower_X, map_mul, map_pow, aeval_rename,
      aeval_X, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    rfl

end Degrees

theorem irred_prop_of_poly_lem {A B : Type} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] (ι : A →+* B) (ρ : B →+* A) (hρ : ρ.comp ι = RingHom.id A) {f : Polynomial A}
    (hm : f.Monic) (hf : Irreducible f) : Irreducible (f.map ι) := by
  have hm' : (f.map ι).Monic := hm.map ι
  have h_step_hyp_16948 : ∀ q : Polynomial A, (q.map ι).map ρ = q := fun q => by
    rw [Polynomial.map_map, hρ, Polynomial.map_id]
  have key : ∀ x : Polynomial B, IsUnit x.leadingCoeff → IsUnit (x.map ρ) → IsUnit x := by
    intro x hx hxu
    have coeff_ne_zero_of_val_lem : ρ x.leadingCoeff ≠ 0 := (hx.map ρ).ne_zero
    have hd : (x.map ρ).natDegree = x.natDegree :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero ρ coeff_ne_zero_of_val_lem
    have h0 : x.natDegree = 0 := hd ▸ Polynomial.natDegree_eq_zero_of_isUnit hxu
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    rw [Polynomial.leadingCoeff, h0] at hx
    exact Polynomial.isUnit_C.mpr hx
  refine ⟨fun hu => hf.not_isUnit ?_, fun a b hab => ?_⟩
  · have := hu.map (Polynomial.mapRingHom ρ)
    rwa [Polynomial.coe_mapRingHom, h_step_hyp_16948] at this
  · have hab' : f = a.map ρ * b.map ρ := by rw [← Polynomial.map_mul, ← hab, h_step_hyp_16948]
    have hlead : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hm'.leadingCoeff]
    rcases hf.isUnit_or_isUnit hab' with h | h
    · exact Or.inl (key a (isUnit_iff_exists_inv.mpr ⟨_, hlead⟩) h)
    · exact Or.inr (key b (isUnit_iff_exists_inv'.mpr ⟨_, hlead⟩) h)

section ConvexMeasureNs280
variable (k : Type) [Field k] (s n : ℕ)

abbrev PolynomialRingsStruct60 : Type := CoreArithmeticNs16 k fun _ : Fin s => n

abbrev PolynomialRingsStruct404 : Type := FractionRing (PolynomialRingsStruct60 k s n)

def polyDef_94 (hn : 0 < n) (l : Fin s) : ConvexMeasureNs106 fun _ : Fin s => n := ⟨(l, 0), hn⟩

def IsWittSubspaceLtPred (hn : 0 < n) : MvPolynomial (Fin s) k →ₐ[k] PolynomialRingsStruct60 k s n :=
  rename (polyDef_94 s n hn)

def IsMvpolyPolyEqZeroPred50 : PolynomialRingsStruct60 k s n →ₐ[k] MvPolynomial (Fin s) k :=
  aeval fun v : ConvexMeasureNs106 (fun _ : Fin s => n) => if v.1.2 = 0 then X v.1.1 else 0

theorem polynomial_rings_eq_lem_2164 (hn : 0 < n) :
    (IsMvpolyPolyEqZeroPred50 k s n).toRingHom.comp (IsWittSubspaceLtPred k s n hn).toRingHom =
      RingHom.id _ := by
  have h : (IsMvpolyPolyEqZeroPred50 k s n).comp (IsWittSubspaceLtPred k s n hn) = AlgHom.id k _ :=
    MvPolynomial.algHom_ext fun l => by
      rw [AlgHom.comp_apply, IsWittSubspaceLtPred, rename_X, IsMvpolyPolyEqZeroPred50, aeval_X]
      simp [polyDef_94]
  exact RingHom.ext fun x => AlgHom.congr_fun h x

theorem inj_exists_lem_46 (hn : 0 < n) : Function.Injective (IsWittSubspaceLtPred k s n hn) :=
  rename_injective _ fun l l' h => by
    simpa [polyDef_94] using congrArg (fun v : ConvexMeasureNs106 (fun _ : Fin s => n) => v.1.1) h

def IsMvpolyPolyLtPred32 (hn : 0 < n) : MvPolynomial (Fin s) k →+* PolynomialRingsStruct404 k s n :=
  (algebraMap (PolynomialRingsStruct60 k s n) (PolynomialRingsStruct404 k s n)).comp (IsWittSubspaceLtPred k s n hn).toRingHom

def polyMvpolyPolyDef_8 (q : Polynomial (MvPolynomial (Fin s) k)) (hn : 0 < n)
    (i : Fin (mvpolyPolyMvpolyDef_58 q).length) : Polynomial (PolynomialRingsStruct404 k s n) :=
  (mvpolyPolyMvpolyDef_324 q i).map (IsMvpolyPolyLtPred32 k s n hn)

theorem irred_prop_of_mvpoly_poly_lem_6 {q : Polynomial (MvPolynomial (Fin s) k)} (hq : q.Monic)
    (hn : 0 < n) (i : Fin (mvpolyPolyMvpolyDef_58 q).length) : Irreducible (polyMvpolyPolyDef_8 k s n q hn i) := by
  rw [polyMvpolyPolyDef_8, IsMvpolyPolyLtPred32, ← Polynomial.map_map]
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map
    ((polynomial_rings_prop_lem_1368 hq i).map _)).mp
    (irred_prop_of_poly_lem _ _ (polynomial_rings_eq_lem_2164 k s n hn) (polynomial_rings_prop_lem_1368 hq i)
      (irred_prop_lem_50 hq i))

end ConvexMeasureNs280

section WittSubspaceNs190
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit)
  (c : γ → WittVector p (AlgClosureLoc6 p))

def mvpolyPolyCoeffDef_16 : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) (AlgClosureLoc6 p) :=
  mvpolyPolyDef_56 (fun g => C ((c g).coeff 0)) X

def mvpolyPolyDef_770 : MvPolynomial (Fin s) (AlgClosureLoc6 p) := mvpolyPolyCoeffDef_16 (s := s) c 𝓜.dl

def mvpolyPolyDef_326 : Polynomial (MvPolynomial (Fin s) (AlgClosureLoc6 p)) := 𝓜.W.map (mvpolyPolyCoeffDef_16 c)

theorem mvpoly_poly_coeff_eq_lem_230 : (mvpolyPolyDef_326 𝓜 c).Monic := 𝓜.monic.1.map _

theorem mvpoly_poly_coeff_eq_lem {S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S]
    (ψ : MvPolynomial (Fin s) (AlgClosureLoc6 p) →ₐ[AlgClosureLoc6 p] S) :
    (ψ : MvPolynomial (Fin s) (AlgClosureLoc6 p) →+* S) ∘ (fun g => C ((c g).coeff 0)) =
      fun g => algebraMap (AlgClosureLoc6 p) S ((c g).coeff 0) := by
  funext g
  simp only [Function.comp_apply, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

theorem coeff_eq_of_mvpoly_poly_lem_390 {S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S]
    (ψ : MvPolynomial (Fin s) (AlgClosureLoc6 p) →ₐ[AlgClosureLoc6 p] S) (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    mvpolyPolyDef_56 (fun g => algebraMap (AlgClosureLoc6 p) S ((c g).coeff 0)) (fun l => ψ (X l)) f =
      ψ (mvpolyPolyCoeffDef_16 c f) := by
  have h := deriv_sum_eq_of_mvpoly_poly_lem_70 (ψ : MvPolynomial (Fin s) (AlgClosureLoc6 p) →+* S) (fun g => C ((c g).coeff 0)) X f
  rw [mvpoly_poly_coeff_eq_lem] at h
  rw [mvpolyPolyCoeffDef_16]
  exact h.symm

theorem mvpoly_poly_coeff_eq_lem_48 {S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S]
    (ψ : MvPolynomial (Fin s) (AlgClosureLoc6 p) →ₐ[AlgClosureLoc6 p] S) (θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    mvpolyPolyDef_1012 (fun g => algebraMap (AlgClosureLoc6 p) S ((c g).coeff 0)) (fun l => ψ (X l)) θ a =
      ((a.map (mvpolyPolyCoeffDef_16 c)).map (ψ : MvPolynomial (Fin s) (AlgClosureLoc6 p) →+* S)).eval θ := by
  rw [Polynomial.map_map, Polynomial.eval_map, mvpolyPolyDef_1012, mvpolyPolyCoeffDef_16, witt_subspace_eq_lem_2296,
      mvpoly_poly_coeff_eq_lem]
  rfl

abbrev wittCoeffDef_2 (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] : γ → WittVector p S :=
  fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)

theorem witt_coeff_eq_lem_88 (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] :
    WittVector.constantCoeff ∘ wittCoeffDef_2 c S = fun g => algebraMap (AlgClosureLoc6 p) S ((c g).coeff 0) := by
  funext g; simp [WittVector.map_coeff]

def matrixDef_676 {S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S] (T : ArtinGaloisNs1088 p (Fin s) S) :
    MvPolynomial (Fin s) (AlgClosureLoc6 p) →ₐ[AlgClosureLoc6 p] S :=
  aeval fun l => (T l).coeff 0

theorem coeff_eq_of_witt_mvpoly_lem_2 {S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S] (T : ArtinGaloisNs1088 p (Fin s) S)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (mvpolyPolyDef_56 (wittCoeffDef_2 c S) T f).coeff 0 = matrixDef_676 T (mvpolyPolyCoeffDef_16 c f) := by
  have h := deriv_sum_eq_of_mvpoly_poly_lem_70 WittVector.constantCoeff (wittCoeffDef_2 c S) T f
  rw [witt_coeff_eq_lem_88] at h
  have hx : (⇑WittVector.constantCoeff ∘ T) = fun l => matrixDef_676 T (X l) := by
    funext l; simp [matrixDef_676]
  rw [← WittVector.constantCoeff_apply, h, hx, coeff_eq_of_mvpoly_poly_lem_390]

theorem mvpoly_poly_eq_of_witt_lem_10 {S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S]
    (T : ArtinGaloisNs1088 p (Fin s) S) (θ : WittVector p S) (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    (mvpolyPolyDef_1012 (wittCoeffDef_2 c S) T θ a).coeff 0 =
      ((a.map (mvpolyPolyCoeffDef_16 c)).map (matrixDef_676 T : MvPolynomial (Fin s) (AlgClosureLoc6 p) →+* S)).eval
        (θ.coeff 0) := by
  have h := poly_deriv_eq_of_mvpoly_lem_32 WittVector.constantCoeff (wittCoeffDef_2 c S) T θ a
  rw [witt_coeff_eq_lem_88] at h
  have hx : (⇑WittVector.constantCoeff ∘ T) = fun l => matrixDef_676 T (X l) := by
    funext l; simp [matrixDef_676]
  rw [← WittVector.constantCoeff_apply, h, hx, mvpoly_poly_coeff_eq_lem_48, WittVector.constantCoeff_apply]

variable {c}

theorem witt_coeff_exists_of_mvpoly_poly_lem {I : Ideal (MvPolynomial γ ℤ)} (hM : IsMvpolyPolyPropPred122 𝓜 I)
    (hc : IsMvpolyPolyPropPred66 I c) {F : Type} [Field F] [Algebra (AlgClosureLoc6 p) F] (T : ArtinGaloisNs1088 p (Fin s) F) (r :
        F)
    (hd : matrixDef_676 T (mvpolyPolyDef_770 𝓜 c) ≠ 0)
    (hr : ((mvpolyPolyDef_326 𝓜 c).map (matrixDef_676 T : MvPolynomial (Fin s) (AlgClosureLoc6 p) →+* F)).eval r = 0) :
    ∃ (Θ : WittVector p F) (v : ArtinGaloisNs1088 p Φ F), Θ.coeff 0 = r ∧ ArtinGaloisNs1010 𝓜 p c T Θ v := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap (AlgClosureLoc6 p) F).injective p
  have h_exists_hyp_278 : IsMvpolyPolyPropPred66 I (fun g => algebraMap (AlgClosureLoc6 p) F ((c g).coeff 0)) :=
    witt_subspace_prop_of_mvpoly_poly_lem_276 ((algebraMap (AlgClosureLoc6 p) F).comp WittVector.constantCoeff) hc
  have h_step_hyp_31108 : IsUnit (mvpolyPolyDef_56 (fun g => algebraMap (AlgClosureLoc6 p) F ((c g).coeff 0))
      (fun l => matrixDef_676 T (X l)) 𝓜.dl) := by
    rw [coeff_eq_of_mvpoly_poly_lem_390]; exact hd.isUnit
  have h_prod_ne_zero_hyp_6 : mvpolyPolyDef_1012
      (fun g => algebraMap (AlgClosureLoc6 p) F ((c g).coeff 0)) (fun l => matrixDef_676 T (X l)) r
      𝓜.W = 0 := by
    rw [mvpoly_poly_coeff_eq_lem_48]; exact hr
  have diff_deriv_eq_lem_12 := (hM F _ _ r (fun f => ↑h_step_hyp_31108.unit⁻¹ * mvpolyPolyDef_1012 (fun g => algebraMap (AlgClosureLoc6 p) F
    ((c g).coeff 0)) (fun l => matrixDef_676 T (X l)) r (𝓜.el f)) h_exists_hyp_278 h_step_hyp_31108 h_prod_ne_zero_hyp_6
    (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1
  rw [mvpoly_poly_coeff_eq_lem_48] at diff_deriv_eq_lem_12
  obtain ⟨Θ, hΘ, h_le_hyp_6660⟩ := WittSubspaceWeightsNs12.witt_eq_lem_212 p F 1 (𝓜.W.map (mvpolyPolyDef_56
      (wittCoeffDef_2 c F) T))
    (WittVector.teichmuller p r) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      change (mvpolyPolyDef_1012 (wittCoeffDef_2 c F) T _ 𝓜.W).coeff 0 = 0
      rw [mvpoly_poly_eq_of_witt_lem_10, WittVector.teichmuller_coeff_zero]
      exact hr)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      change IsUnit ((mvpolyPolyDef_1012 (wittCoeffDef_2 c F) T _ (Polynomial.derivative 𝓜.W)).coeff 0)
      rw [mvpoly_poly_eq_of_witt_lem_10, WittVector.teichmuller_coeff_zero]
      exact diff_deriv_eq_lem_12)
  have hdl : IsUnit (mvpolyPolyDef_56 (wittCoeffDef_2 c F) T 𝓜.dl) :=
    polynomial_rings_prop_of_witt_coeff_lem (by rw [coeff_eq_of_witt_mvpoly_lem_2]; exact hd.isUnit)
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * mvpolyPolyDef_1012 (wittCoeffDef_2 c F) T Θ (𝓜.el f),
    (h_le_hyp_6660 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

def IsWittMvpolyPolyExistsPred40 {F : Type} [CommRing F] (n : ℕ) (T : ArtinGaloisNs1088 p (Fin s) F) : ArtinGaloisNs1088 p (Fin s) F :=
  fun l => WittVector.mk p fun j => if j < n then (T l).coeff j else 0

theorem deriv_exists_of_mvpoly_poly_lem_14 {I : Ideal (MvPolynomial γ ℤ)} (hM : IsMvpolyPolyPropPred122 𝓜 I)
    (hc : IsMvpolyPolyPropPred66 I c) {n : ℕ} (hn : 0 < n) {F : Type} [Field F] [Algebra (AlgClosureLoc6 p) F]
    {T : ArtinGaloisNs1088 p (Fin s) F} {Θ : WittVector p F} {v : ArtinGaloisNs1088 p Φ F} (h : ArtinGaloisNs1010 𝓜 p c T Θ v) :
    ∃ (witt_fld : WittVector p F) (v' : ArtinGaloisNs1088 p Φ F), ArtinGaloisNs1010 𝓜 p c (IsWittMvpolyPolyExistsPred40 n T) witt_fld v' ∧
      witt_fld.coeff 0 = Θ.coeff 0 ∧ ∀ f, WittSubspaceNs940.IsCoeffWittLtPred n (v' f) (v f) := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap (AlgClosureLoc6 p) F).injective p
  obtain ⟨hdl, hW, h_le_hyp_4608⟩ := h
  let tr : WittVector p F →+* TruncatedWittVector p n F := WittVector.truncate n
  have hT : tr ∘ IsWittMvpolyPolyExistsPred40 n T = tr ∘ T := funext fun l =>
    witt_eq_lem_152 fun j hj => by simp [IsWittMvpolyPolyExistsPred40, hj]
  have h_exists_hyp_278 : IsMvpolyPolyPropPred66 I (wittCoeffDef_2 c F) :=
    witt_subspace_prop_of_mvpoly_poly_lem_276 (WittVector.map (algebraMap (AlgClosureLoc6 p) F)) hc
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ θ a, tr (mvpolyPolyDef_1012 (wittCoeffDef_2 c F) (IsWittMvpolyPolyExistsPred40 n T) θ a) =
      tr (mvpolyPolyDef_1012 (wittCoeffDef_2 c F) T θ a) := fun θ a => by
    rw [poly_deriv_eq_of_mvpoly_lem_32, poly_deriv_eq_of_mvpoly_lem_32, hT]
  have hat : ∀ f, tr (mvpolyPolyDef_56 (wittCoeffDef_2 c F) (IsWittMvpolyPolyExistsPred40 n T) f) =
      tr (mvpolyPolyDef_56 (wittCoeffDef_2 c F) T f) := fun f => by
    rw [deriv_sum_eq_of_mvpoly_poly_lem_70, deriv_sum_eq_of_mvpoly_poly_lem_70, hT]
  have h0 : ∀ {a b : WittVector p F}, tr a = tr b → a.coeff 0 = b.coeff 0 := fun h =>
    polynomial_rings_prop_of_witt_lem h 0 hn
  have diff_deriv_eq_lem_12 := (hM _ (wittCoeffDef_2 c F) T Θ v h_exists_hyp_278 hdl hW h_le_hyp_4608).1
  obtain ⟨witt_fld, h_ne_zero_hyp_1552, h_step_hyp_43678⟩ := WittSubspaceWeightsNs12.witt_eq_lem_212 p F n
    (𝓜.W.map (mvpolyPolyDef_56 (wittCoeffDef_2 c F) (IsWittMvpolyPolyExistsPred40 n T))) Θ hn
    (by
      rw [Polynomial.eval_map]
      apply polynomial_rings_prop_of_witt_lem
      change tr (mvpolyPolyDef_1012 (wittCoeffDef_2 c F) (IsWittMvpolyPolyExistsPred40 n T) Θ 𝓜.W) = tr 0
      rw [witt_subspace_prop_of_mvpoly_poly_lem_138, hW])
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      change IsUnit
        ((mvpolyPolyDef_1012 (wittCoeffDef_2 c F) (IsWittMvpolyPolyExistsPred40 n T) Θ (Polynomial.derivative 𝓜.W)).coeff
            0)
      rw [h0 (witt_subspace_prop_of_mvpoly_poly_lem_138 Θ _)]
      exact diff_deriv_eq_lem_12.map WittVector.constantCoeff)
  have h_step_hyp_44926 : IsUnit (mvpolyPolyDef_56 (wittCoeffDef_2 c F) (IsWittMvpolyPolyExistsPred40 n T) 𝓜.dl) :=
    polynomial_rings_prop_of_witt_coeff_lem (by rw [h0 (hat _)]; exact hdl.map WittVector.constantCoeff)
  have h_step_hyp_10962 : tr witt_fld = tr Θ := witt_eq_lem_152 h_step_hyp_43678
  refine ⟨witt_fld,
      fun f => ↑h_step_hyp_44926.unit⁻¹ * mvpolyPolyDef_1012 (wittCoeffDef_2 c F) (IsWittMvpolyPolyExistsPred40 n T) witt_fld (𝓜.el f),
    ⟨h_step_hyp_44926, by rw [Polynomial.eval_map] at h_ne_zero_hyp_1552; exact h_ne_zero_hyp_1552,
      fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩, h_step_hyp_43678 0 hn, fun f => ?_⟩
  apply polynomial_rings_prop_of_witt_lem
  apply (hdl.map tr).mul_left_cancel
  have e1 : mvpolyPolyDef_56 (wittCoeffDef_2 c F) (IsWittMvpolyPolyExistsPred40 n T) 𝓜.dl * (↑h_step_hyp_44926.unit⁻¹ *
      mvpolyPolyDef_1012 (wittCoeffDef_2 c F) (IsWittMvpolyPolyExistsPred40 n T) witt_fld (𝓜.el f)) =
        mvpolyPolyDef_1012 (wittCoeffDef_2 c F) (IsWittMvpolyPolyExistsPred40 n T) witt_fld (𝓜.el f) := by
    rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
  have e2 : tr (mvpolyPolyDef_1012 (wittCoeffDef_2 c F) (IsWittMvpolyPolyExistsPred40 n T) witt_fld (𝓜.el f)) =
      tr (mvpolyPolyDef_1012 (wittCoeffDef_2 c F) T Θ (𝓜.el f)) := by
    rw [poly_deriv_eq_of_mvpoly_lem_32, poly_deriv_eq_of_mvpoly_lem_32, hT, h_step_hyp_10962]
  calc tr (mvpolyPolyDef_56 (wittCoeffDef_2 c F) T 𝓜.dl) * tr (↑h_step_hyp_44926.unit⁻¹ *
        mvpolyPolyDef_1012 (wittCoeffDef_2 c F) (IsWittMvpolyPolyExistsPred40 n T) witt_fld (𝓜.el f)) =
        tr (mvpolyPolyDef_56 (wittCoeffDef_2 c F) (IsWittMvpolyPolyExistsPred40 n T) 𝓜.dl * (↑h_step_hyp_44926.unit⁻¹ *
          mvpolyPolyDef_1012 (wittCoeffDef_2 c F) (IsWittMvpolyPolyExistsPred40 n T) witt_fld (𝓜.el f))) :=
              by rw [← hat, ← map_mul]
    _ = tr (mvpolyPolyDef_1012 (wittCoeffDef_2 c F) T Θ (𝓜.el f)) := (congrArg tr e1).trans e2
    _ = tr (mvpolyPolyDef_56 (wittCoeffDef_2 c F) T 𝓜.dl) * tr (v f) := by rw [← map_mul, h_le_hyp_4608 f]

end WittSubspaceNs190

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138.PolynomialRingsWittNs
