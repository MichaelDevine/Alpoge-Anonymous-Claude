module
public import Proofs.WittSubspace.PolynomialRingsNs1992IdealLe74Part2
public import Proofs.PolynomialRings.PolynomialRingsNs1992InjEq112Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs1992
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep h_step_hyp_6540 : ι → ℕ} {K : Type} [Field K]

def IsTensorLiouvilleEqPred10 (h : ∀ l, h_step_hyp_6540 l ≤ dep l) (v : ConvexMeasureNs106 h_step_hyp_6540) : ConvexMeasureNs106 dep := ⟨v.1, lt_of_lt_of_le v.2 (h _)⟩

theorem inj_le_lem_48 (h : ∀ l, h_step_hyp_6540 l ≤ dep l) : Function.Injective (IsTensorLiouvilleEqPred10 h) :=
  fun _ _ huv => Subtype.ext (Subtype.mk.inj huv)

variable (p) in
def IsInjLePred4 (h : ∀ l, h_step_hyp_6540 l ≤ dep l) : CombinatoricsGraphNs4 h_step_hyp_6540 →+ CombinatoricsGraphNs4 dep :=
  up (IsTensorLiouvilleEqPred10 h) fun v => p ^ (dep v.1.1 - h_step_hyp_6540 v.1.1)

theorem prime_inj_le_lem_8 (h : ∀ l, h_step_hyp_6540 l ≤ dep l) : Function.Injective (IsInjLePred4 p h) :=
  inj_eq_lem_320 (inj_le_lem_48 h) fun _ => (pow_pos (Fact.out : p.Prime).pos _).ne'

theorem witt_subspace_ne_zero_lem_270 (h : ∀ l, h_step_hyp_6540 l ≤ dep l) (a : CombinatoricsGraphNs4 h_step_hyp_6540) : deg_ne_lem p 1 (IsInjLePred4 p h a) = deg_ne_lem p 1 a := by
  refine witt_subspace_eq_lem_2628 (fun ⟨⟨l, j⟩, hj⟩ => ?_) a
  have e : (p : ℝ) ^ dep l = (p : ℝ) ^ (dep l - h_step_hyp_6540 l) * (p : ℝ) ^ h_step_hyp_6540 l := by
    rw [← pow_add, Nat.sub_add_cancel (h l)]
  simp only [IsTensorLiouvilleEqPred10, val_iff_lem_160, Pi.one_apply, one_mul, Nat.cast_pow]
  rw [e, mul_div_assoc', mul_div_mul_left _ _ (pow_ne_zero _ (by exact_mod_cast
    (Fact.out : p.Prime).ne_zero))]

def IsWittSubspaceLePred2 (h0 : ∀ l, 1 ≤ dep l) (l : ι) : ConvexMeasureNs106 dep := ⟨(l, 0), h0 l⟩

theorem witt_subspace_eq_lem_1712 (h0 : ∀ l, 1 ≤ dep l) (a : ι →₀ ℕ) :
    deg_ne_lem p 1 (up (IsWittSubspaceLePred2 h0) (fun l => p ^ (dep l - 1)) a) =
      (Finsupp.weight (1 : ι → ℕ) a : ℕ) := by
  rw [deg_ne_lem, witt_subspace_eq_lem_2628 (w := fun _ : ι => (1 : ℝ)) fun l => ?_]
  · rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
    simp
  · simp only [IsWittSubspaceLePred2, val_iff_lem_160, Pi.one_apply, one_mul, Nat.cast_pow, zero_add, pow_one]
    rw [mul_div_assoc', ← pow_succ, Nat.sub_add_cancel (h0 l),
      div_self (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]

omit [Fact p.Prime] in
theorem sum_le_lem_730 [Fintype ι] [DecidableEq ι] (h0 : ∀ l, 1 ≤ dep l) {l : ι} (hl : 2 ≤ dep l)
    {S : ℕ} (hS : ∑ k, (dep k - 1) ≤ S + 1) :
    (∀ k, Function.update dep l (dep l - 1) k ≤ dep k) ∧
      (∀ k, 1 ≤ Function.update dep l (dep l - 1) k) ∧
      ∑ k, (Function.update dep l (dep l - 1) k - 1) ≤ S := by
  have hle : Function.update dep l (dep l - 1) ≤ dep :=
    update_le_iff.2 ⟨Nat.sub_le _ _, fun _ _ => le_rfl⟩
  refine ⟨hle, (le_update_iff (x := fun _ => 1)).2 ⟨by omega, fun j _ => h0 j⟩, ?_⟩
  have hlt : ∑ k, (Function.update dep l (dep l - 1) k - 1) < ∑ k, (dep k - 1) := by
    refine Finset.sum_lt_sum (fun k _ => Nat.sub_le_sub_right (hle k) 1) ⟨l, Finset.mem_univ _, ?_⟩
    rw [Function.update_self]; omega
  omega

theorem witt_subspace_eq_lem_1428 {S : Type} [CommRing S] (i : ι → ℕ) (x y : ArtinGaloisNs1088 p ι S) :
    ArtinGaloisNs1088.convexMeasureDef_12 i (x + y) = ArtinGaloisNs1088.convexMeasureDef_12 i x + ArtinGaloisNs1088.convexMeasureDef_12 i y := by
  funext l
  change (⇑(WittVector.frobenius (p := p) (R := S)))^[i l] (x l + y l) = _
  rw [iterate_map_add]; rfl

omit [Fact p.Prime] in
theorem witt_coeff_le_lem_6 {A : Type} [CommRing A] (v : ConvexMeasureNs106 dep) :
    (threeSiteGhzOrWittVar p dep A v.1.1).coeff v.1.2 = X v := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  simp [threeSiteGhzOrWittVar, hj]

variable {h : ∀ l, h_step_hyp_6540 l ≤ dep l} {φ : CoreArithmeticNs16 K h_step_hyp_6540 →ₐ[K] CoreArithmeticNs16 K dep}

theorem witt_subspace_eq_lem_746 (hφ : ∀ v, φ (X v) = X (IsTensorLiouvilleEqPred10 h v) ^ p ^ (dep v.1.1 - h_step_hyp_6540 v.1.1))
    {S : Type} [CommRing S] [Algebra K S] [CharP S p] (z : ArtinGaloisNs1088 p ι S) (Q : CoreArithmeticNs16 K h_step_hyp_6540) :
    ev K dep z (φ Q) = ev K h_step_hyp_6540 (ArtinGaloisNs1088.convexMeasureDef_12 (fun l => dep l - h_step_hyp_6540 l) z) Q := by
  suffices H : (ev K dep z).comp φ = ev K h_step_hyp_6540 (ArtinGaloisNs1088.convexMeasureDef_12 (fun l => dep l - h_step_hyp_6540 l) z) from
    DFunLike.congr_fun H Q
  refine algHom_ext fun v => ?_
  simp only [AlgHom.comp_apply, hφ, map_pow, ideal_eq_lem_354, ArtinGaloisNs1088.convexMeasureDef_12, WittVector.iterate_frobenius_coeff]
  rfl

theorem witt_subspace_eq_lem_2084 (R : CoreArithmeticNs16 K dep) :
    ev K dep (ArtinGaloisNs1088.map (C : CoreArithmeticNs16 K dep →+* CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep) (threeSiteGhzOrWittVar p dep K)) R = C R :=
  calc _ = IsScalarTower.toAlgHom K (CoreArithmeticNs16 K dep) (CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep) (ev K dep (threeSiteGhzOrWittVar p dep K) R) :=
        (witt_eq_lem_238 _ _ R).symm
    _ = C R := by rw [witt_subspace_eq_lem_1172]; rfl

theorem sum_mem_of_supp_lem_4 [CharP K p] (hφ : ∀ v, φ (X v) = X (IsTensorLiouvilleEqPred10 h v) ^ p ^ (dep v.1.1 - h_step_hyp_6540 v.1.1))
    (Q : CoreArithmeticNs16 K h_step_hyp_6540) {s : Finset (CombinatoricsGraphNs4 h_step_hyp_6540)} (hs : (core_arithmetic_eq_of_prime_lem_4 p h_step_hyp_6540 K Q).support ⊆ s) :
    core_arithmetic_eq_of_prime_lem_4 p dep K (φ Q) = ∑ I ∈ s, monomial (IsInjLePred4 p h I) (φ (D p K I Q)) := by
  have hu : ∀ v : ConvexMeasureNs106 h_step_hyp_6540, ev K h_step_hyp_6540 (ArtinGaloisNs1088.convexMeasureDef_12 (fun l => dep l - h_step_hyp_6540 l) (threeSiteGhzOrWittVar p dep (CoreArithmeticNs16 K dep)))
      (X v) = X (IsTensorLiouvilleEqPred10 h v) ^ p ^ (dep v.1.1 - h_step_hyp_6540 v.1.1) := fun v => by
    rw [ideal_eq_lem_354, ArtinGaloisNs1088.convexMeasureDef_12, WittVector.iterate_frobenius_coeff,
      ← witt_coeff_le_lem_6 (p := p) (A := CoreArithmeticNs16 K dep) (IsTensorLiouvilleEqPred10 h v)]
    rfl
  rw [core_arithmetic_eq_of_prime_lem_4, witt_subspace_eq_lem_746 hφ, witt_subspace_eq_lem_1428, deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ Q hs]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1130 hu, ← witt_subspace_eq_lem_746 hφ, witt_subspace_eq_lem_2084, C_mul_monomial, mul_one]; rfl

theorem witt_subspace_eq_lem_14 [CharP K p] (hφ : ∀ v, φ (X v) = X (IsTensorLiouvilleEqPred10 h v) ^ p ^ (dep v.1.1 - h_step_hyp_6540 v.1.1))
    (I : CombinatoricsGraphNs4 h_step_hyp_6540) (Q : CoreArithmeticNs16 K h_step_hyp_6540) : φ (D p K I Q) = D p K (IsInjLePred4 p h I) (φ Q) := by
  classical
  rw [coeff_eq_lem_280 (IsInjLePred4 p h I), sum_mem_of_supp_lem_4 hφ Q (Finset.subset_insert I _), coeff_sum]
  simp only [coeff_monomial, (prime_inj_le_lem_8 h).eq_iff, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_insert_self, if_true]

theorem witt_subspace_mem_lem_614 [CharP K p] (hφ : ∀ v, φ (X v) = X (IsTensorLiouvilleEqPred10 h v) ^ p ^ (dep v.1.1 - h_step_hyp_6540 v.1.1))
    {c : ℝ} {Q R : CoreArithmeticNs16 K h_step_hyp_6540} (hR : R ∈ IsIdealSuppAbsExistsPred p c Q) : φ R ∈ IsIdealSuppAbsExistsPred p c (φ Q) := by
  have key : IsIdealSuppAbsExistsPred p c Q ≤ (IsIdealSuppAbsExistsPred p c (φ Q)).comap φ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, witt_subspace_eq_lem_14 hφ]
    exact ideal_prime_eq_zero_lem_2 ((witt_subspace_ne_zero_lem_270 h I).trans_le hI) _
  exact key hR

theorem witt_subspace_exists_of_supp_lem [Finite ι] (hφ : ∀ v, φ (X v) = X (IsTensorLiouvilleEqPred10 h v) ^ p ^ (dep v.1.1 - h_step_hyp_6540 v.1.1))
    {R : CoreArithmeticNs16 K dep} {γ : ℝ} (hγ : R ∈ submoduleAbsDef_16 p dep K 1 γ)
    (h0 : ∀ b ∈ R.support, ∀ w : ConvexMeasureNs106 dep, h_step_hyp_6540 w.1.1 ≤ w.1.2 → b w = 0)
    (hd : ∀ b ∈ R.support, ∀ w : ConvexMeasureNs106 dep, p ^ (dep w.1.1 - h_step_hyp_6540 w.1.1) ∣ b w) :
    ∃ Q ∈ submoduleAbsDef_16 p h_step_hyp_6540 K 1 γ, φ Q = R := by
  have hpre : ∀ b ∈ R.support,
      ∃ a, up (IsTensorLiouvilleEqPred10 h) (fun v : ConvexMeasureNs106 h_step_hyp_6540 => p ^ (dep v.1.1 - h_step_hyp_6540 v.1.1)) a = b := fun b hb =>
    polynomial_rings_exists_of_inj_lem (inj_le_lem_48 h) (fun w hw => h0 b hb w (not_lt.1 fun hlt => hw ⟨⟨w.1, hlt⟩, rfl⟩))
      fun v => hd b hb (IsTensorLiouvilleEqPred10 h v)
  obtain ⟨Q, hQ, hs⟩ := supp_exists_of_mvpoly_poly_lem_22 hφ hpre
  exact ⟨Q, supp_iff_lem_32.2 fun a ha => (witt_subspace_ne_zero_lem_270 h a).symm.trans (supp_iff_lem_32.1 hγ _ (hs a ha)), hQ⟩

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs1992
