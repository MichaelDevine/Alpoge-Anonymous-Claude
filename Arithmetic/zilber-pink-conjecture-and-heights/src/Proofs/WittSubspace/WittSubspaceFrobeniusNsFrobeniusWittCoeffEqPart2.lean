module
public import Proofs.MatrixLinear.WittSubspaceNs1048CommWittSubspaceFacPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceFrobeniusNs
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

section frobenius
variable {S : Type} [CommRing S]

theorem witt_coeff_eq_lem_4 (hp : (p : S) = 0) (x : WittVector p S) (k : ℕ) :
    (WittVector.frobenius x).coeff k = x.coeff k ^ p := by
  nontriviality S
  haveI := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
  exact WittVector.coeff_frobenius_charP p x k

theorem witt_prop_lem_42 (hp : (p : S) = 0) (i : ℕ) (x : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] x).coeff k = x.coeff k ^ p ^ i := by
  induction i generalizing x with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply, ih, witt_coeff_eq_lem_4 hp, ← pow_mul, pow_succ']

theorem coeff_eq_lem_784 (hp : (p : S) = 0) (i : ι → ℕ) (z : ArtinGaloisNs1088 p ι S) (l : ι) (k : ℕ) :
    (ArtinGaloisNs1088.convexMeasureDef_12 i z l).coeff k = (z l).coeff k ^ p ^ i l :=
  witt_prop_lem_42 hp (i l) (z l) k

theorem witt_subspace_eq_lem_1428 (i : ι → ℕ) (x y : ArtinGaloisNs1088 p ι S) : ArtinGaloisNs1088.convexMeasureDef_12 i (x + y) = ArtinGaloisNs1088.convexMeasureDef_12 i x + ArtinGaloisNs1088.convexMeasureDef_12 i y := by
  funext l
  simp only [ArtinGaloisNs1088.convexMeasureDef_12, Pi.add_apply, iterate_map_add]

omit [Fact p.Prime] in
theorem witt_subspace_eq_zero_lem_6 {A : Type} [CommRing A] (hp : (p : A) = 0) (S : Type) [CommRing S]
    [Algebra A S] : (p : S) = 0 := by
  simpa using congrArg (algebraMap A S) hp

end frobenius

variable {A : Type} [CommRing A]

omit [Fact p.Prime] in
theorem coeff_eq_lem_622 (v : ConvexMeasureNs106 dep) : (threeSiteGhzOrWittVar p dep A v.1.1).coeff v.1.2 = X v := by
  exact (congrFun (WittVector.coeff_mk p _) _).trans (dif_pos v.2)

theorem witt_subspace_eq_lem_1296 (hp : (p : A) = 0) {S : Type} [CommRing S] [Algebra A S] (z : ArtinGaloisNs1088 p ι S)
    (Q : CoreArithmeticNs16 A dep) : ev A dep (ArtinGaloisNs1088.convexMeasureDef_12 (fun _ => 1) z) Q = ev A dep z (expand p Q) := by
  show _ = ((ev A dep z).comp (expand p)) Q
  congr 1
  refine algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, expand_X, map_pow, ideal_eq_lem_354, ideal_eq_lem_354, coeff_eq_lem_784 (witt_subspace_eq_zero_lem_6 hp S), pow_one]

variable (p dep A) in
def mvpolyPolyDef_1228 (b : Bool) : ArtinGaloisNs1088 p ι (MvPolynomial (Bool × ConvexMeasureNs106 dep) A) :=
  ArtinGaloisNs1088.map ((rename (Prod.mk b) : CoreArithmeticNs16 A dep →ₐ[A] _) : CoreArithmeticNs16 A dep →+* MvPolynomial (Bool × ConvexMeasureNs106 dep) A)
    (threeSiteGhzOrWittVar p dep A)

theorem witt_subspace_prop_lem_64 (hp : (p : A) = 0) (b : Bool) :
    ArtinGaloisNs1088.map ((expand p (σ := Bool × ConvexMeasureNs106 dep) (R := A) :) : _ →+* _) (mvpolyPolyDef_1228 p dep A b) =
      ArtinGaloisNs1088.convexMeasureDef_12 (fun _ => 1) (mvpolyPolyDef_1228 p dep A b) := by
  funext l
  ext1 k
  rw [coeff_eq_lem_784 (witt_subspace_eq_zero_lem_6 hp _), pow_one]
  simp only [ArtinGaloisNs1088.map, mvpolyPolyDef_1228, WittVector.map_coeff, threeSiteGhzOrWittVar, WittVector.coeff_mk, RingHom.coe_coe]
  split_ifs
  · exact (congrArg (expand p) (rename_X _ _)).trans
      ((expand_X p _).trans (congrArg (· ^ p) (rename_X _ _).symm))
  · rw [map_zero, map_zero, zero_pow (Fact.out : p.Prime).ne_zero]

theorem witt_subspace_eq_lem_978 {T : CoreArithmeticNs16 A dep}
    (h : ev A dep (mvpolyPolyDef_1228 p dep A false + mvpolyPolyDef_1228 p dep A true) T =
      ev A dep (mvpolyPolyDef_1228 p dep A false) T * ev A dep (mvpolyPolyDef_1228 p dep A true) T)
    (S : Type) [CommRing S] [Algebra A S] (x y : ArtinGaloisNs1088 p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  let ψ : MvPolynomial (Bool × ConvexMeasureNs106 dep) A →ₐ[A] S :=
    aeval fun q => ((bif q.1 then y else x) q.2.1.1).coeff q.2.1.2
  have ht : ∀ b l, WittVector.truncate (dep l) (ArtinGaloisNs1088.map (ψ : _ →+* S) (mvpolyPolyDef_1228 p dep A b) l) =
      WittVector.truncate (dep l) ((bif b then y else x) l) := fun b l => by
    ext k
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, ArtinGaloisNs1088.map, WittVector.map_coeff]
    change ψ (rename (Prod.mk b) ((threeSiteGhzOrWittVar p dep A l).coeff k)) = _
    rw [coeff_eq_lem_622 (⟨(l, k), k.2⟩ : ConvexMeasureNs106 dep)]
    exact (congrArg ψ (rename_X _ _)).trans (aeval_X _ _)
  have h' := congrArg ψ h
  rwa [map_mul, witt_eq_lem_238, witt_eq_lem_238, witt_eq_lem_238, ArtinGaloisNs1088.witt_eq_lem_4, combinatorics_graph_eq_of_supp_zmod_lem_2 (K := A) (ht false),
    combinatorics_graph_eq_of_supp_zmod_lem_2 (K := A) (ht true), combinatorics_graph_eq_of_supp_zmod_lem_2 (K := A) (z' := x + y) fun l => by
      simp only [Pi.add_apply, map_add, ht, cond_false, cond_true]] at h'

theorem witt_subspace_exists_of_mvpoly_poly_lem_6 {σ : Type} (hp : (p : A) = 0) {T : MvPolynomial σ A}
    (h : ∀ v, pderiv v T = 0) : ∃ T', expand p T' = T := by
  classical
  have hd : ∀ a ∈ T.support, ∀ v, p ∣ a v := by
    intro a ha v
    by_contra core_arithmetic_eq_lem_15176
    have h1 : 1 ≤ a v := Nat.one_le_iff_ne_zero.2 fun h0 => core_arithmetic_eq_lem_15176 (h0 ▸ dvd_zero p)
    have e := coeff_pderiv (i := v) T (a - Finsupp.single v 1)
    rw [h v, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h1), Finsupp.tsub_apply,
      Finsupp.single_eq_same, ← Nat.cast_add_one, Nat.sub_add_cancel h1] at e
    have hc := Nat.Coprime.cast (R := A) ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 core_arithmetic_eq_lem_15176)
    rw [hp, isCoprime_zero_left] at hc
    exact mem_support_iff.1 ha (hc.mul_left_eq_zero.1 e.symm)
  refine ⟨∑ a ∈ T.support, monomial (a.mapRange (· / p) (Nat.zero_div p)) (T.coeff a), ?_⟩
  conv_rhs => rw [T.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [expand_monomial]
  congr 2
  ext v
  simp [Nat.mul_div_cancel' (hd a ha v)]

theorem witt_subspace_prop_lem_746 (hp : (p : A) = 0) {T : CoreArithmeticNs16 A dep} (h : WittSubspaceFacNs p (expand p T)) : WittSubspaceFacNs p T where
  zero := by
    simpa only [constantCoeff_eq, coeff_expand_zero p (Fact.out : p.Prime).ne_zero] using h.zero
  add := by
    refine witt_subspace_eq_lem_978 (expand_injective (Fact.out : p.Prime).pos ?_)
    rw [map_mul, witt_eq_lem_238, witt_eq_lem_238, witt_eq_lem_238, ArtinGaloisNs1088.witt_eq_lem_4, witt_subspace_prop_lem_64 hp, witt_subspace_prop_lem_64 hp,
      ← witt_subspace_eq_lem_1428, witt_subspace_eq_lem_1296 hp, witt_subspace_eq_lem_1296 hp, witt_subspace_eq_lem_1296 hp]
    exact h.add _ _ _

theorem witt_subspace_eq_of_coeff_lem_16 [Fintype ι] [DecidableEq ι] (hp : (p : A) = 0) {T : CoreArithmeticNs16 A dep}
    (h : WittSubspaceFacNs p T) (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) :
    ∃ T' : CoreArithmeticNs16 A dep, WittSubspaceFacNs p T' ∧ expand p T' = T := by
  obtain ⟨T', rfl⟩ := witt_subspace_exists_of_mvpoly_poly_lem_6 hp fun v =>
    deriv_eq_zero_lem_46 (p := p) (fun u _ => by rw [h.artin_galois_eq_lem_4724, h1, C_0, zero_mul]) v rfl
  exact ⟨T', witt_subspace_prop_lem_746 hp h, rfl⟩

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceFrobeniusNs
