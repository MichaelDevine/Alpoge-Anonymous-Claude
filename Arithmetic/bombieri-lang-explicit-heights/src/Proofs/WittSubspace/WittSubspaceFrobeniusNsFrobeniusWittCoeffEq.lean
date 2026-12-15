module
public import Proofs.MatrixLinear.WittSubspaceNs1048CommWittSubspaceFac

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceFrobeniusNs
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

section frobenius
variable {S : Type} [CommRing S]

theorem witt_coeff_eq_lem_4 (hp : (p : S) = 0) (x : WittVector p S) (k : ℕ) :
    (WittVector.frobenius x).coeff k = x.coeff k ^ p := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Subsingleton.elim _ _
  · have : CharP S p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
    exact WittVector.coeff_frobenius_charP p x k

theorem witt_prop_lem_42 (hp : (p : S) = 0) (i : ℕ) (x : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] x).coeff k = x.coeff k ^ p ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', witt_coeff_eq_lem_4 hp, ih, ← pow_mul, ← pow_succ]

theorem coeff_eq_lem_784 (hp : (p : S) = 0) (i : ι → ℕ) (z : ArtinGaloisNs1088 p ι S) (l : ι) (k : ℕ) :
    (ArtinGaloisNs1088.convexMeasureDef_12 i z l).coeff k = (z l).coeff k ^ p ^ i l :=
  witt_prop_lem_42 hp _ _ _

theorem witt_subspace_eq_lem_1428 (i : ι → ℕ) (x y : ArtinGaloisNs1088 p ι S) : ArtinGaloisNs1088.convexMeasureDef_12 i (x + y) = ArtinGaloisNs1088.convexMeasureDef_12 i x + ArtinGaloisNs1088.convexMeasureDef_12 i y :=
  funext fun l => iterate_map_add WittVector.frobenius (i l) (x l) (y l)

omit [Fact p.Prime] in
theorem witt_subspace_eq_zero_lem_6 {A : Type} [CommRing A] (hp : (p : A) = 0) (S : Type) [CommRing S] [Algebra A S] :
    (p : S) = 0 := by
  rw [← map_natCast (algebraMap A S), hp, map_zero]

end frobenius

variable {A : Type} [CommRing A]

omit [Fact p.Prime] in
theorem coeff_eq_lem_622 (v : ConvexMeasureNs106 dep) : (threeSiteGhzOrWittVar p dep A v.1.1).coeff v.1.2 = X v := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, dite_eq_left v.2]
  rfl

theorem witt_subspace_eq_lem_1296 (hp : (p : A) = 0) {S : Type} [CommRing S] [Algebra A S] (z : ArtinGaloisNs1088 p ι S) (Q : CoreArithmeticNs16 A dep) :
    ev A dep (ArtinGaloisNs1088.convexMeasureDef_12 (fun _ => 1) z) Q = ev A dep z (expand p Q) := by
  have : ev A dep (ArtinGaloisNs1088.convexMeasureDef_12 (fun _ => 1) z) = (ev A dep z).comp (expand p) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [ideal_eq_lem_354, coeff_eq_lem_784 (witt_subspace_eq_zero_lem_6 hp S), AlgHom.comp_apply, expand_X, map_pow, ideal_eq_lem_354, pow_one]
  rw [this, AlgHom.comp_apply]

variable (p dep A) in
def mvpolyPolyDef_1228 (b : Bool) : ArtinGaloisNs1088 p ι (MvPolynomial (Bool × ConvexMeasureNs106 dep) A) :=
  ArtinGaloisNs1088.map ((rename (Prod.mk b) : CoreArithmeticNs16 A dep →ₐ[A] _) : CoreArithmeticNs16 A dep →+* MvPolynomial (Bool × ConvexMeasureNs106 dep) A) (threeSiteGhzOrWittVar p dep A)

theorem witt_subspace_prop_lem_64 (hp : (p : A) = 0) (b : Bool) :
    ArtinGaloisNs1088.map ((expand p (σ := Bool × ConvexMeasureNs106 dep) (R := A) :) : _ →+* _) (mvpolyPolyDef_1228 p dep A b) =
      ArtinGaloisNs1088.convexMeasureDef_12 (fun _ => 1) (mvpolyPolyDef_1228 p dep A b) := by
  funext l
  ext1 k
  rw [coeff_eq_lem_784 (witt_subspace_eq_zero_lem_6 hp _)]
  simp only [ArtinGaloisNs1088.map, mvpolyPolyDef_1228, WittVector.map_coeff, threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs with h
  · have e : rename (Prod.mk b) (X ⟨(l, k), h⟩ : CoreArithmeticNs16 A dep) = X (b, (⟨(l, k), h⟩ : ConvexMeasureNs106 dep)) := rename_X _ _
    simp only [RingHom.coe_coe, e, pow_one]
    exact expand_X p _
  · simp [(Fact.out : p.Prime).ne_zero]

theorem witt_subspace_eq_lem_978 {T : CoreArithmeticNs16 A dep}
    (h : ev A dep (mvpolyPolyDef_1228 p dep A false + mvpolyPolyDef_1228 p dep A true) T =
      ev A dep (mvpolyPolyDef_1228 p dep A false) T * ev A dep (mvpolyPolyDef_1228 p dep A true) T)
    (S : Type) [CommRing S] [Algebra A S] (x y : ArtinGaloisNs1088 p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  let ψ : MvPolynomial (Bool × ConvexMeasureNs106 dep) A →ₐ[A] S :=
    aeval fun q => ((bif q.1 then y else x) q.2.1.1).coeff q.2.1.2
  have hψ : ∀ b l, WittVector.truncate (dep l) (ArtinGaloisNs1088.map (ψ : _ →+* S) (mvpolyPolyDef_1228 p dep A b) l) =
      WittVector.truncate (dep l) ((bif b then y else x) l) := fun b l => by
    ext k
    have hk : (threeSiteGhzOrWittVar p dep A l).coeff k = X ⟨(l, k), k.2⟩ := coeff_eq_lem_622 ⟨(l, k), k.2⟩
    simp only [WittVector.coeff_truncate, ArtinGaloisNs1088.map, mvpolyPolyDef_1228, WittVector.map_coeff, hk, RingHom.coe_coe]
    exact (congrArg ψ (rename_X _ _)).trans (aeval_X _ _)
  have hx := combinatorics_graph_eq_of_supp_zmod_lem_2 (K := A) (hψ false)
  have hy := combinatorics_graph_eq_of_supp_zmod_lem_2 (K := A) (hψ true)
  have hxy : ev A dep (ArtinGaloisNs1088.map (ψ : _ →+* S) (mvpolyPolyDef_1228 p dep A false) +
      ArtinGaloisNs1088.map (ψ : _ →+* S) (mvpolyPolyDef_1228 p dep A true)) = ev A dep (x + y) :=
    combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => by simp only [Pi.add_apply, map_add, hψ, Bool.cond_true, Bool.cond_false]
  have := congrArg ψ h
  rw [map_mul, witt_eq_lem_238, witt_eq_lem_238, witt_eq_lem_238, ArtinGaloisNs1088.witt_eq_lem_4, hx, hy, hxy] at this
  exact this

theorem witt_subspace_exists_of_mvpoly_poly_lem_6 {σ : Type} (hp : (p : A) = 0) {T : MvPolynomial σ A} (h : ∀ v, pderiv v T = 0) :
    ∃ T', expand p T' = T := by
  classical
  have hd : ∀ a ∈ T.support, ∀ v, p ∣ a v := fun a ha v => by
    by_contra core_arithmetic_eq_lem_15176
    have abs_sum_le_lem_246 : a v ≠ 0 := fun h0 => core_arithmetic_eq_lem_15176 (h0 ▸ dvd_zero p)
    have e : a - Finsupp.single v 1 + Finsupp.single v 1 = a :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 abs_sum_le_lem_246))
    have e' : (((a - Finsupp.single v 1 : σ →₀ ℕ) v : ℕ) : A) + 1 = (a v : A) := by
      have := congrArg (fun f : σ →₀ ℕ => ((f v : ℕ) : A)) e
      simpa using this
    have h0 := coeff_pderiv (i := v) T (a - Finsupp.single v 1)
    rw [h v, e, e'] at h0
    have hu : IsUnit (a v : A) := by
      have : IsCoprime (p : A) (a v : A) := (((Fact.out : p.Prime).coprime_iff_not_dvd).2 core_arithmetic_eq_lem_15176).cast
      rwa [hp, isCoprime_zero_left] at this
    exact mem_support_iff.1 ha (hu.mul_left_eq_zero.1 h0.symm)
  refine ⟨∑ a ∈ T.support, monomial (a.mapRange (· / p) (Nat.zero_div p)) (T.coeff a), ?_⟩
  rw [map_sum]
  conv_rhs => rw [T.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [expand_monomial]
  congr 2
  ext v
  simp [Nat.mul_div_cancel' (hd a ha v)]

theorem witt_subspace_prop_lem_746 (hp : (p : A) = 0) {T : CoreArithmeticNs16 A dep} (h : WittSubspaceFacNs p (expand p T)) : WittSubspaceFacNs p T where
  zero := by
    have := h.zero
    rwa [constantCoeff_eq, coeff_expand_zero p (Fact.out : p.Prime).ne_zero] at this
  add := witt_subspace_eq_lem_978 <| expand_injective (Fact.out : p.Prime).pos <| by
    rw [map_mul, witt_eq_lem_238, witt_eq_lem_238, witt_eq_lem_238, ArtinGaloisNs1088.witt_eq_lem_4, witt_subspace_prop_lem_64 hp, witt_subspace_prop_lem_64 hp, ← witt_subspace_eq_lem_1428,
      witt_subspace_eq_lem_1296 hp, witt_subspace_eq_lem_1296 hp, witt_subspace_eq_lem_1296 hp, h.add]

theorem witt_subspace_eq_of_coeff_lem_16 [Fintype ι] [DecidableEq ι] (hp : (p : A) = 0) {T : CoreArithmeticNs16 A dep}
    (h : WittSubspaceFacNs p T) (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) :
    ∃ T' : CoreArithmeticNs16 A dep, WittSubspaceFacNs p T' ∧ expand p T' = T := by
  have hd : ∀ v : ConvexMeasureNs106 dep, pderiv v T = 0 := fun v =>
    deriv_eq_zero_lem_46 (p := p) (fun u _ => by rw [h.artin_galois_eq_lem_4724, h1, map_zero, zero_mul]) v rfl
  obtain ⟨T', rfl⟩ := witt_subspace_exists_of_mvpoly_poly_lem_6 hp hd
  exact ⟨T', witt_subspace_prop_lem_746 hp h, rfl⟩

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceFrobeniusNs
