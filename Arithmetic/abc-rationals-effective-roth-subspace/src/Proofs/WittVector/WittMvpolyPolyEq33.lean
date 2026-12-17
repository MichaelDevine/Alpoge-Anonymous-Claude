import Proofs.WittVector.WittNumberFieldPlaceDefs4
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Proofs.WittVector.WittPolyPrime2

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896.AuxNs2998
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section AuxNs1889
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem eq_of_ring_hom_lem_290 (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (aux_sym_416 c x) = aux_sym_416 (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [aux_sym_416]
  · intro i; cases i <;> simp [aux_sym_416]

theorem of_mvpoly_lem_168 (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (aux_sym_416 c x f) = aux_sym_416 (φ ∘ c) (φ ∘ x) f := by
  rw [← eq_of_ring_hom_lem_290]; rfl

theorem eq_of_mvpoly_poly_lem_26 (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (mvpolyPolyEvalDef_8 c x Θ a) = mvpolyPolyEvalDef_8 (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [mvpolyPolyEvalDef_8, Polynomial.hom_eval₂, eq_of_ring_hom_lem_290]

theorem of_mvpoly_ideal_lem_41 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : mvpolyIdealAevalDef_2 I c) : mvpolyIdealAevalDef_2 I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

theorem of_ring_hom_lem_58 {Φ B : Type} {s : ℕ} (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B) (φ : S →+* S') {c : γ →
    S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : AuxNs6637.auxDef_4822 𝓜 c T Θ v) :
    AuxNs6637.auxDef_4822 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← of_mvpoly_lem_168]; exact h1.map φ, by rw [← eq_of_mvpoly_poly_lem_26, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← of_mvpoly_lem_168, ← eq_of_mvpoly_poly_lem_26, ← map_mul, h3 f]

end AuxNs1889

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem witt_lem_57 (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

theorem witt_coeff_eq_lem_28 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem aux_eq_zero_lem_552 [CharP R p] {e u : WittVector p R} (he : e * u = 0)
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
          rw [WittVector.eq_iterate_verschiebung ih, witt_lem_57]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, witt_coeff_eq_lem_28, WittVector.shift_coeff,
            add_zero, ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)

theorem eq_of_witt_poly_lem [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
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
  refine sub_eq_zero.mp (aux_eq_zero_lem_552 hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu

theorem of_witt_coeff_lem_6 [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

theorem of_witt_lem_10 {n : ℕ} {a b : WittVector p R}
    (h : WittVector.truncate n a = WittVector.truncate n b) : aux_sym_8528.wittCoeffDef_15 n a b := by
  intro j hj
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this

theorem witt_eq_lem_21 {n : ℕ} {a b : WittVector p R} (h : aux_sym_8528.wittCoeffDef_15 n a b) :
    WittVector.truncate n a = WittVector.truncate n b :=
  TruncatedWittVector.ext fun i => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i i.2]

end Witt

section Factors
variable {k : Type} [Field k] {s : ℕ}

def mvpolyPolyListDef (q : Polynomial (MvPolynomial (Fin s) k)) :
    List (Polynomial (MvPolynomial (Fin s) k)) :=
  (UniqueFactorizationMonoid.factors q).toList

def mvpolyPolyDef_26 (q : Polynomial (MvPolynomial (Fin s) k)) (i : Fin (mvpolyPolyListDef q).length) :
    Polynomial (MvPolynomial (Fin s) k) :=
  (mvpolyPolyListDef q).get i * Polynomial.C (Ring.inverse ((mvpolyPolyListDef q).get i).leadingCoeff)

def aux_sym_9082 (q : Polynomial (MvPolynomial (Fin s) k)) (i : Fin (mvpolyPolyListDef q).length) :
    Polynomial (MvPolynomial (Fin s) k) :=
  ∏ j ∈ Finset.univ.erase i, mvpolyPolyDef_26 q j

variable {q : Polynomial (MvPolynomial (Fin s) k)}

theorem aux_lem_1608 (i : Fin (mvpolyPolyListDef q).length) : (mvpolyPolyListDef q).get i ∣ q :=
  UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toList.mp (List.get_mem _ _))

theorem aux_lem_1784 (i : Fin (mvpolyPolyListDef q).length) :
    Irreducible ((mvpolyPolyListDef q).get i) :=
  UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toList.mp (List.get_mem _ _))

theorem of_poly_lem_134 (hq : q.Monic) (i : Fin (mvpolyPolyListDef q).length) :
    IsUnit ((mvpolyPolyListDef q).get i).leadingCoeff := by
  obtain ⟨r, hr⟩ := aux_lem_1608 i
  have h := congrArg Polynomial.leadingCoeff hr
  rw [Polynomial.leadingCoeff_mul, hq.leadingCoeff] at h
  exact isUnit_iff_exists_inv.mpr ⟨_, h.symm⟩

theorem poly_lem_61 (hq : q.Monic) (i : Fin (mvpolyPolyListDef q).length) :
    IsUnit (Polynomial.C (Ring.inverse ((mvpolyPolyListDef q).get i).leadingCoeff)) :=
  Polynomial.isUnit_C.mpr (Ring.inverse_unit (of_poly_lem_134 hq i).unit ▸
    (of_poly_lem_134 hq i).unit⁻¹.isUnit)

theorem poly_lem_118 (hq : q.Monic) (i : Fin (mvpolyPolyListDef q).length) :
    (mvpolyPolyDef_26 q i).Monic := by
  have hu := of_poly_lem_134 hq i
  unfold mvpolyPolyDef_26 Polynomial.Monic
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Ring.mul_inverse_cancel _ hu]

theorem of_poly_lem_292 (hq : q.Monic) (i : Fin (mvpolyPolyListDef q).length) :
    Irreducible (mvpolyPolyDef_26 q i) :=
  (associated_mul_unit_right ((mvpolyPolyListDef q).get i) _ (poly_lem_61 hq i)).irreducible_iff.mp
    (aux_lem_1784 i)

theorem prod_eq_of_poly_lem_3 (hq : q.Monic) : ∏ i, mvpolyPolyDef_26 q i = q := by
  refine Polynomial.eq_of_monic_of_associated
    (Polynomial.monic_prod_of_monic _ _ fun i _ => poly_lem_118 hq i) hq ?_
  have h1 : Associated (∏ i, mvpolyPolyDef_26 q i) (∏ i, (mvpolyPolyListDef q).get i) :=
    Associated.prod _ _ _ fun i _ => associated_mul_unit_left _ _ (poly_lem_61 hq i)
  have h2 : ∏ i, (mvpolyPolyListDef q).get i = (UniqueFactorizationMonoid.factors q).prod := by
    rw [← List.prod_ofFn, List.ofFn_get, mvpolyPolyListDef, Multiset.prod_toList]
  rw [h2] at h1
  exact h1.trans (UniqueFactorizationMonoid.factors_prod hq.ne_zero)

theorem eq_of_poly_lem_192 (hq : q.Monic) (i : Fin (mvpolyPolyListDef q).length) :
    mvpolyPolyDef_26 q i * aux_sym_9082 q i = q := by
  rw [aux_sym_9082, Finset.mul_prod_erase _ _ (Finset.mem_univ i), prod_eq_of_poly_lem_3 hq]

end Factors

section Degrees
variable {k : Type} [Field k]

theorem mvpoly_aeval_le_lem_16 {R σ τ : Type} [CommRing R] [Algebra R k]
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

theorem mvpoly_le_lem_123 {γ σ : Type} (e : γ → k) (f : MvPolynomial (γ ⊕ σ) ℤ) :
    (aux_sym_416
        (fun g => C (e g)) (X : σ → MvPolynomial σ k) f).totalDegree ≤ f.totalDegree := by
  have h : aux_sym_416 (fun g => C (e g)) (X : σ → MvPolynomial σ k) f =
      aeval (Sum.elim (fun g => C (e g)) X) f := by
    simp only [aux_sym_416, aeval_def, coe_eval₂Hom]
    exact congrArg (fun φ => eval₂ φ _ f) (algebraMap_int_eq _).symm
  rw [h]
  exact mvpoly_aeval_le_lem_16 _ (fun i => by cases i <;> simp [totalDegree_C, totalDegree_X]) f

theorem mvpoly_le_of_poly_coeff_lem_2 {s : ℕ} (q : Polynomial (MvPolynomial (Fin s) k)) (g : ℕ)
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

theorem mvpoly_alg_hom_of_poly_lem_3 {R σ : Type} [CommRing R] [Algebra k R] (y : Option σ → R)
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

theorem of_poly_ring_hom_lem_11 {A B : Type} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] (ι : A →+* B) (ρ : B →+* A) (hρ : ρ.comp ι = RingHom.id A) {f : Polynomial A}
    (hm : f.Monic) (hf : Irreducible f) : Irreducible (f.map ι) := by
  have hm' : (f.map ι).Monic := hm.map ι
  have h_step_14939 : ∀ q : Polynomial A, (q.map ι).map ρ = q := fun q => by
    rw [Polynomial.map_map, hρ, Polynomial.map_id]
  have key : ∀ x : Polynomial B, IsUnit x.leadingCoeff → IsUnit (x.map ρ) → IsUnit x := by
    intro x hx hxu
    have aux_sym_8036 : ρ x.leadingCoeff ≠ 0 := (hx.map ρ).ne_zero
    have hd : (x.map ρ).natDegree = x.natDegree :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero ρ aux_sym_8036
    have h0 : x.natDegree = 0 := hd ▸ Polynomial.natDegree_eq_zero_of_isUnit hxu
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    rw [Polynomial.leadingCoeff, h0] at hx
    exact Polynomial.isUnit_C.mpr hx
  refine ⟨fun hu => hf.not_isUnit ?_, fun a b hab => ?_⟩
  · have := hu.map (Polynomial.mapRingHom ρ)
    rwa [Polynomial.coe_mapRingHom, h_step_14939] at this
  · have hab' : f = a.map ρ * b.map ρ := by rw [← Polynomial.map_mul, ← hab, h_step_14939]
    have hlead : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hm'.leadingCoeff]
    rcases hf.isUnit_or_isUnit hab' with h | h
    · exact Or.inl (key a (isUnit_iff_exists_inv.mpr ⟨_, hlead⟩) h)
    · exact Or.inr (key b (isUnit_iff_exists_inv'.mpr ⟨_, hlead⟩) h)

section AuxNs1114
variable (k : Type) [Field k] (s n : ℕ)

abbrev auxDef_1515 : Type := AuxStruct4 k fun _ : Fin s => n

abbrev localizationDef_11 : Type := FractionRing (auxDef_1515 k s n)

def auxDef_8925 (hn : 0 < n) (l : Fin s) : aux_sym_384 fun _ : Fin s => n := ⟨(l, 0), hn⟩

def aux_decl_236 (hn : 0 < n) : MvPolynomial (Fin s) k →ₐ[k] auxDef_1515 k s n :=
  rename (auxDef_8925 s n hn)

def mvpolyAlgHomAevalDef_41 : auxDef_1515 k s n →ₐ[k] MvPolynomial (Fin s) k :=
  aeval fun v : aux_sym_384 (fun _ : Fin s => n) => if v.1.2 = 0 then X v.1.1 else 0

theorem ring_hom_lem_10 (hn : 0 < n) :
    (mvpolyAlgHomAevalDef_41 k s n).toRingHom.comp (aux_decl_236 k s n hn).toRingHom =
      RingHom.id _ := by
  have h : (mvpolyAlgHomAevalDef_41 k s n).comp (aux_decl_236 k s n hn) = AlgHom.id k _ :=
    MvPolynomial.algHom_ext fun l => by
      rw [AlgHom.comp_apply, aux_decl_236, rename_X, mvpolyAlgHomAevalDef_41, aeval_X]
      simp [auxDef_8925]
  exact RingHom.ext fun x => AlgHom.congr_fun h x

theorem aux_injective_lem_325 (hn : 0 < n) : Function.Injective (aux_decl_236 k s n hn) :=
  rename_injective _ fun l l' h => by
    simpa [auxDef_8925] using congrArg (fun v : aux_sym_384 (fun _ : Fin s => n) => v.1.1) h

def mvpolyRingHomAlgHomDef_14 (hn : 0 < n) : MvPolynomial (Fin s) k →+* localizationDef_11 k s n :=
  (algebraMap (auxDef_1515 k s n) (localizationDef_11 k s n)).comp (aux_decl_236 k s n hn).toRingHom

def mvpolyPolyDef_14 (q : Polynomial (MvPolynomial (Fin s) k)) (hn : 0 < n)
    (i : Fin (mvpolyPolyListDef q).length) : Polynomial (localizationDef_11 k s n) :=
  (mvpolyPolyDef_26 q i).map (mvpolyRingHomAlgHomDef_14 k s n hn)

theorem of_mvpoly_poly_lem_32 {q : Polynomial (MvPolynomial (Fin s) k)} (hq : q.Monic)
    (hn : 0 < n) (i : Fin (mvpolyPolyListDef q).length) : Irreducible (mvpolyPolyDef_14 k s n q hn i) := by
  rw [mvpolyPolyDef_14, mvpolyRingHomAlgHomDef_14, ← Polynomial.map_map]
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map
    ((poly_lem_118 hq i).map _)).mp
    (of_poly_ring_hom_lem_11 _ _ (ring_hom_lem_10 k s n hn) (poly_lem_118 hq i)
      (of_poly_lem_292 hq i))

end AuxNs1114

section AuxNs1244
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit)
  (c : γ → WittVector p (aux_sym_7932 p))

def aux_sym_3419 : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) (aux_sym_7932 p) :=
  aux_sym_416 (fun g => C ((c g).coeff 0)) X

def auxDef_7118 : MvPolynomial (Fin s) (aux_sym_7932 p) := aux_sym_3419 (s := s) c 𝓜.dl

def polyDef_45 : Polynomial (MvPolynomial (Fin s) (aux_sym_7932 p)) := 𝓜.W.map (aux_sym_3419 c)

theorem poly_lem_176 : (polyDef_45 𝓜 c).Monic := 𝓜.monic.1.map _

theorem aux_lem_73 {S : Type} [CommRing S] [Algebra (aux_sym_7932 p) S]
    (ψ : MvPolynomial (Fin s) (aux_sym_7932 p) →ₐ[aux_sym_7932 p] S) :
    (ψ : MvPolynomial (Fin s) (aux_sym_7932 p) →+* S) ∘ (fun g => C ((c g).coeff 0)) =
      fun g => algebraMap (aux_sym_7932 p) S ((c g).coeff 0) := by
  funext g
  simp only [Function.comp_apply, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

theorem alg_hom_coeff_of_mvpoly_lem_2 {S : Type} [CommRing S] [Algebra (aux_sym_7932 p) S]
    (ψ : MvPolynomial (Fin s) (aux_sym_7932 p) →ₐ[aux_sym_7932 p] S) (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aux_sym_416 (fun g => algebraMap (aux_sym_7932 p) S ((c g).coeff 0)) (fun l => ψ (X l)) f =
      ψ (aux_sym_3419 c f) := by
  have h := of_mvpoly_lem_168 (ψ : MvPolynomial (Fin s) (aux_sym_7932 p) →+* S) (fun g => C ((c g).coeff 0)) X f
  rw [aux_lem_73] at h
  rw [aux_sym_3419]
  exact h.symm

theorem mvpoly_ring_hom_of_poly_lem {S : Type} [CommRing S] [Algebra (aux_sym_7932 p) S]
    (ψ : MvPolynomial (Fin s) (aux_sym_7932 p) →ₐ[aux_sym_7932 p] S) (θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    mvpolyPolyEvalDef_8 (fun g => algebraMap (aux_sym_7932 p) S ((c g).coeff 0)) (fun l => ψ (X l)) θ a =
      ((a.map (aux_sym_3419 c)).map (ψ : MvPolynomial (Fin s) (aux_sym_7932 p) →+* S)).eval θ := by
  rw [Polynomial.map_map, Polynomial.eval_map, mvpolyPolyEvalDef_8, aux_sym_3419, eq_of_ring_hom_lem_290,
      aux_lem_73]
  rfl

abbrev wittAlgHomDef_2 (S : Type) [CommRing S] [Algebra (aux_sym_7932 p) S] : γ → WittVector p S :=
  fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)

theorem witt_alg_hom_eq_lem (S : Type) [CommRing S] [Algebra (aux_sym_7932 p) S] :
    WittVector.constantCoeff ∘ wittAlgHomDef_2 c S = fun g => algebraMap (aux_sym_7932 p) S ((c g).coeff 0) := by
  funext g; simp [WittVector.map_coeff]

def aux_sym_7692 {S : Type} [CommRing S] [Algebra (aux_sym_7932 p) S] (T : aux_sym_3628 p (Fin s) S) :
    MvPolynomial (Fin s) (aux_sym_7932 p) →ₐ[aux_sym_7932 p] S :=
  aeval fun l => (T l).coeff 0

theorem coeff_of_mvpoly_lem_3 {S : Type} [CommRing S] [Algebra (aux_sym_7932 p) S] (T : aux_sym_3628 p (Fin s) S)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (aux_sym_416 (wittAlgHomDef_2 c S) T f).coeff 0 = aux_sym_7692 T (aux_sym_3419 c f) := by
  have h := of_mvpoly_lem_168 WittVector.constantCoeff (wittAlgHomDef_2 c S) T f
  rw [witt_alg_hom_eq_lem] at h
  have hx : (⇑WittVector.constantCoeff ∘ T) = fun l => aux_sym_7692 T (X l) := by
    funext l; simp [aux_sym_7692]
  rw [← WittVector.constantCoeff_apply, h, hx, alg_hom_coeff_of_mvpoly_lem_2]

theorem mvpoly_ring_hom_of_witt_lem {S : Type} [CommRing S] [Algebra (aux_sym_7932 p) S]
    (T : aux_sym_3628 p (Fin s) S) (θ : WittVector p S) (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    (mvpolyPolyEvalDef_8 (wittAlgHomDef_2 c S) T θ a).coeff 0 =
      ((a.map (aux_sym_3419 c)).map (aux_sym_7692 T : MvPolynomial (Fin s) (aux_sym_7932 p) →+* S)).eval
        (θ.coeff 0) := by
  have h := eq_of_mvpoly_poly_lem_26 WittVector.constantCoeff (wittAlgHomDef_2 c S) T θ a
  rw [witt_alg_hom_eq_lem] at h
  have hx : (⇑WittVector.constantCoeff ∘ T) = fun l => aux_sym_7692 T (X l) := by
    funext l; simp [aux_sym_7692]
  rw [← WittVector.constantCoeff_apply, h, hx, mvpoly_ring_hom_of_poly_lem, WittVector.constantCoeff_apply]

variable {c}

theorem coeff_of_eval_lem {I : Ideal (MvPolynomial γ ℤ)} (hM : mvpolyPolyIdealDef_13 𝓜 I)
    (hc : mvpolyIdealAevalDef_2 I c) {F : Type} [Field F] [Algebra (aux_sym_7932 p) F] (T : aux_sym_3628 p (Fin s) F) (r :
        F)
    (hd : aux_sym_7692 T (auxDef_7118 𝓜 c) ≠ 0)
    (hr : ((polyDef_45 𝓜 c).map (aux_sym_7692 T : MvPolynomial (Fin s) (aux_sym_7932 p) →+* F)).eval r = 0) :
    ∃ (Θ : WittVector p F) (v : aux_sym_3628 p Φ F), Θ.coeff 0 = r ∧ AuxNs2342 𝓜 p c T Θ v := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap (aux_sym_7932 p) F).injective p
  have h_step_32556 : mvpolyIdealAevalDef_2 I (fun g => algebraMap (aux_sym_7932 p) F ((c g).coeff 0)) :=
    of_mvpoly_ideal_lem_41 ((algebraMap (aux_sym_7932 p) F).comp WittVector.constantCoeff) hc
  have h_step_27451 : IsUnit (aux_sym_416 (fun g => algebraMap (aux_sym_7932 p) F ((c g).coeff 0))
      (fun l => aux_sym_7692 T (X l)) 𝓜.dl) := by
    rw [alg_hom_coeff_of_mvpoly_lem_2]; exact hd.isUnit
  have h_step_30850 : mvpolyPolyEvalDef_8
      (fun g => algebraMap (aux_sym_7932 p) F ((c g).coeff 0)) (fun l => aux_sym_7692 T (X l)) r
      𝓜.W = 0 := by
    rw [mvpoly_ring_hom_of_poly_lem]; exact hr
  have aux_sym_2511 := (hM F _ _ r (fun f => ↑h_step_27451.unit⁻¹ * mvpolyPolyEvalDef_8 (fun g => algebraMap (aux_sym_7932 p) F
    ((c g).coeff 0)) (fun l => aux_sym_7692 T (X l)) r (𝓜.el f)) h_step_32556 h_step_27451 h_step_30850
    (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1
  rw [mvpoly_ring_hom_of_poly_lem] at aux_sym_2511
  obtain ⟨Θ, hΘ, h_step_23845⟩ := AuxNs6637.aux_lem_27002 p F 1 (𝓜.W.map (aux_sym_416
      (wittAlgHomDef_2 c F) T))
    (WittVector.teichmuller p r) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      change (mvpolyPolyEvalDef_8 (wittAlgHomDef_2 c F) T _ 𝓜.W).coeff 0 = 0
      rw [mvpoly_ring_hom_of_witt_lem, WittVector.teichmuller_coeff_zero]
      exact hr)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      change IsUnit ((mvpolyPolyEvalDef_8 (wittAlgHomDef_2 c F) T _ (Polynomial.derivative 𝓜.W)).coeff 0)
      rw [mvpoly_ring_hom_of_witt_lem, WittVector.teichmuller_coeff_zero]
      exact aux_sym_2511)
  have hdl : IsUnit (aux_sym_416 (wittAlgHomDef_2 c F) T 𝓜.dl) :=
    of_witt_coeff_lem_6 (by rw [coeff_of_mvpoly_lem_3]; exact hd.isUnit)
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * mvpolyPolyEvalDef_8 (wittAlgHomDef_2 c F) T Θ (𝓜.el f),
    (h_step_23845 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

def wittCoeffDef_8 {F : Type} [CommRing F] (n : ℕ) (T : aux_sym_3628 p (Fin s) F) : aux_sym_3628 p (Fin s) F :=
  fun l => WittVector.mk p fun j => if j < n then (T l).coeff j else 0

theorem aux_lem_28127 {I : Ideal (MvPolynomial γ ℤ)} (hM : mvpolyPolyIdealDef_13 𝓜 I)
    (hc : mvpolyIdealAevalDef_2 I c) {n : ℕ} (hn : 0 < n) {F : Type} [Field F] [Algebra (aux_sym_7932 p) F]
    {T : aux_sym_3628 p (Fin s) F} {Θ : WittVector p F} {v : aux_sym_3628 p Φ F} (h : AuxNs2342 𝓜 p c T Θ v) :
    ∃ (aux_sym_2771 : WittVector p F) (v' : aux_sym_3628 p Φ F), AuxNs2342 𝓜 p c (wittCoeffDef_8 n T) aux_sym_2771 v' ∧
      aux_sym_2771.coeff 0 = Θ.coeff 0 ∧ ∀ f, aux_sym_8528.wittCoeffDef_15 n (v' f) (v f) := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap (aux_sym_7932 p) F).injective p
  obtain ⟨hdl, hW, h_step_16731⟩ := h
  let tr : WittVector p F →+* TruncatedWittVector p n F := WittVector.truncate n
  have hT : tr ∘ wittCoeffDef_8 n T = tr ∘ T := funext fun l =>
    witt_eq_lem_21 fun j hj => by simp [wittCoeffDef_8, hj]
  have h_step_32556 : mvpolyIdealAevalDef_2 I (wittAlgHomDef_2 c F) :=
    of_mvpoly_ideal_lem_41 (WittVector.map (algebraMap (aux_sym_7932 p) F)) hc
  have aux_sym_5102 : ∀ θ a, tr (mvpolyPolyEvalDef_8 (wittAlgHomDef_2 c F) (wittCoeffDef_8 n T) θ a) =
      tr (mvpolyPolyEvalDef_8 (wittAlgHomDef_2 c F) T θ a) := fun θ a => by
    rw [eq_of_mvpoly_poly_lem_26, eq_of_mvpoly_poly_lem_26, hT]
  have hat : ∀ f, tr (aux_sym_416 (wittAlgHomDef_2 c F) (wittCoeffDef_8 n T) f) =
      tr (aux_sym_416 (wittAlgHomDef_2 c F) T f) := fun f => by
    rw [of_mvpoly_lem_168, of_mvpoly_lem_168, hT]
  have h0 : ∀ {a b : WittVector p F}, tr a = tr b → a.coeff 0 = b.coeff 0 := fun h =>
    of_witt_lem_10 h 0 hn
  have aux_sym_2511 := (hM _ (wittAlgHomDef_2 c F) T Θ v h_step_32556 hdl hW h_step_16731).1
  obtain ⟨aux_sym_2771, h_step_42604, h_step_38585⟩ := AuxNs6637.aux_lem_27002 p F n
    (𝓜.W.map (aux_sym_416 (wittAlgHomDef_2 c F) (wittCoeffDef_8 n T))) Θ hn
    (by
      rw [Polynomial.eval_map]
      apply of_witt_lem_10
      change tr (mvpolyPolyEvalDef_8 (wittAlgHomDef_2 c F) (wittCoeffDef_8 n T) Θ 𝓜.W) = tr 0
      rw [aux_sym_5102, hW])
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      change IsUnit
        ((mvpolyPolyEvalDef_8 (wittAlgHomDef_2 c F) (wittCoeffDef_8 n T) Θ (Polynomial.derivative 𝓜.W)).coeff
            0)
      rw [h0 (aux_sym_5102 Θ _)]
      exact aux_sym_2511.map WittVector.constantCoeff)
  have h_step_39661 : IsUnit (aux_sym_416 (wittAlgHomDef_2 c F) (wittCoeffDef_8 n T) 𝓜.dl) :=
    of_witt_coeff_lem_6 (by rw [h0 (hat _)]; exact hdl.map WittVector.constantCoeff)
  have h_step_9629 : tr aux_sym_2771 = tr Θ := witt_eq_lem_21 h_step_38585
  refine ⟨aux_sym_2771,
      fun f => ↑h_step_39661.unit⁻¹ * mvpolyPolyEvalDef_8 (wittAlgHomDef_2 c F) (wittCoeffDef_8 n T) aux_sym_2771 (𝓜.el f),
    ⟨h_step_39661, by rw [Polynomial.eval_map] at h_step_42604; exact h_step_42604,
      fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩, h_step_38585 0 hn, fun f => ?_⟩
  apply of_witt_lem_10
  apply (hdl.map tr).mul_left_cancel
  have e1 : aux_sym_416 (wittAlgHomDef_2 c F) (wittCoeffDef_8 n T) 𝓜.dl * (↑h_step_39661.unit⁻¹ *
      mvpolyPolyEvalDef_8 (wittAlgHomDef_2 c F) (wittCoeffDef_8 n T) aux_sym_2771 (𝓜.el f)) =
        mvpolyPolyEvalDef_8 (wittAlgHomDef_2 c F) (wittCoeffDef_8 n T) aux_sym_2771 (𝓜.el f) := by
    rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
  have e2 : tr (mvpolyPolyEvalDef_8 (wittAlgHomDef_2 c F) (wittCoeffDef_8 n T) aux_sym_2771 (𝓜.el f)) =
      tr (mvpolyPolyEvalDef_8 (wittAlgHomDef_2 c F) T Θ (𝓜.el f)) := by
    rw [eq_of_mvpoly_poly_lem_26, eq_of_mvpoly_poly_lem_26, hT, h_step_9629]
  calc tr (aux_sym_416 (wittAlgHomDef_2 c F) T 𝓜.dl) * tr (↑h_step_39661.unit⁻¹ *
        mvpolyPolyEvalDef_8 (wittAlgHomDef_2 c F) (wittCoeffDef_8 n T) aux_sym_2771 (𝓜.el f)) =
        tr (aux_sym_416 (wittAlgHomDef_2 c F) (wittCoeffDef_8 n T) 𝓜.dl * (↑h_step_39661.unit⁻¹ *
          mvpolyPolyEvalDef_8 (wittAlgHomDef_2 c F) (wittCoeffDef_8 n T) aux_sym_2771 (𝓜.el f))) :=
              by rw [← hat, ← map_mul]
    _ = tr (mvpolyPolyEvalDef_8 (wittAlgHomDef_2 c F) T Θ (𝓜.el f)) := (congrArg tr e1).trans e2
    _ = tr (aux_sym_416 (wittAlgHomDef_2 c F) T 𝓜.dl) * tr (v f) := by rw [← map_mul, h_step_16731 f]

end AuxNs1244

end aux_sym_4781.aux_sym_9190.AuxNs896.AuxNs2998
