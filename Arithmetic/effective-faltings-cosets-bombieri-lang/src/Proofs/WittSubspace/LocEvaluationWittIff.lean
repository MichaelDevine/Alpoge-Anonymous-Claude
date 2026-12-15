module
public import Proofs.WittSubspace.LocCoprimeInjCoeff

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.Core

variable {p : ℕ} [Fact p.Prime]

section h_step_hyp_46348
variable {S : Type} [CommRing S]

theorem witt_iff_lem {n : ℕ} {a b : WittVector p S} :
    PolynomialRingsNs1582 n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    exact TruncatedWittVector.ext fun k => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact h k k.isLt
  · intro h k hk
    have := congrArg (TruncatedWittVector.coeff ⟨k, hk⟩) h
    simpa only [WittVector.coeff_truncate] using this

omit [Fact p.Prime] [CommRing S] in
theorem witt_prime_eq_lem_2 {n : ℕ} {a b : WittVector p S} (h : PolynomialRingsNs1582 n a b) : PolynomialRingsNs1582 n b a :=
  fun k hk => (h k hk).symm

omit [Fact p.Prime] [CommRing S] in
theorem witt_eq_lem_62 {n : ℕ} {a b c : WittVector p S} (h₁ : PolynomialRingsNs1582 n a b) (h₂ : PolynomialRingsNs1582 n b c) : PolynomialRingsNs1582 n a c :=
  fun k hk => (h₁ k hk).trans (h₂ k hk)

theorem witt_subspace_prop_of_witt_lem_98 {n : ℕ} {a a' c c' : WittVector p S} (ha : PolynomialRingsNs1582 n a a') (hc : PolynomialRingsNs1582 n c c') :
    PolynomialRingsNs1582 n (a * c) (a' * c') := by
  rw [witt_iff_lem] at ha hc ⊢
  rw [map_mul, map_mul, ha, hc]

theorem polynomial_rings_eq_lem_7258 {S' : Type} [CommRing S'] (f : S →+* S') {n : ℕ} {a b : WittVector p S} (h : PolynomialRingsNs1582 n a b) :
    PolynomialRingsNs1582 n (WittVector.map f a) (WittVector.map f b) := fun k hk => by
  rw [WittVector.map_coeff, WittVector.map_coeff, h k hk]

theorem witt_eq_of_mvpoly_lem_40 {ι : Type} (n : ℕ) (x : ι → WittVector p S) (P : MvPolynomial ι ℤ) :
    WittVector.truncate n (aeval x P) = aeval (fun l => WittVector.truncate n (x l)) P :=
  MvPolynomial.comp_aeval_apply x (WittVector.truncate n).toIntAlgHom P

theorem witt_subspace_prop_of_witt_mvpoly_lem_70 {ι : Type} {n : ℕ} {x x' : ι → WittVector p S} (h : ∀ l, PolynomialRingsNs1582 n (x l) (x' l))
    (P : MvPolynomial ι ℤ) : PolynomialRingsNs1582 n (aeval x P) (aeval x' P) := by
  have hf : (fun l => WittVector.truncate n (x l)) = fun l => WittVector.truncate n (x' l) :=
    funext fun l => witt_iff_lem.mp (h l)
  rw [witt_iff_lem, witt_eq_of_mvpoly_lem_40, witt_eq_of_mvpoly_lem_40, hf]

theorem witt_prop_of_coeff_lem_6 [CharP S p] (n : ℕ) {a : WittVector p S} (ha : IsUnit (a.coeff 0)) :
    IsUnit (WittVector.truncate n a) := by
  obtain ⟨u, hu⟩ := ha
  let t : WittVector p S := WittVector.teichmuller p (↑u⁻¹ : S)
  let m : WittVector p S := 1 - a * t
  have hm0 : m.coeff 0 = 0 := by
    show WittVector.constantCoeff m = 0
    have ha0 : WittVector.constantCoeff a = ↑u := hu.symm
    have matrix_linear_exists_lem_1318 : WittVector.constantCoeff t = ↑u⁻¹ := WittVector.teichmuller_coeff_zero p _
    simp only [m, map_sub, map_one, map_mul, ha0, matrix_linear_exists_lem_1318, Units.mul_inv, sub_self]
  have hm : ∀ k, WittJetPolynomials.WittSubspaceNs716.Z k (m ^ k) := by
    intro k
    induction k with
    | zero => exact fun l hl => absurd hl (Nat.not_lt_zero l)
    | succ k ih =>
      rw [pow_succ]
      refine WittJetPolynomials.WittSubspaceNs716.Z.mul ih fun l hl => ?_
      obtain rfl : l = 0 := by omega
      exact hm0
  have hnil : IsNilpotent (WittVector.truncate n m) := ⟨n, by
    rw [← map_pow]
    exact TruncatedWittVector.ext fun l => by
      rw [WittVector.coeff_truncate, hm n l l.isLt, TruncatedWittVector.coeff_zero]⟩
  have h1 := hnil.isUnit_one_sub
  have h2 : 1 - WittVector.truncate n m = WittVector.truncate n a * WittVector.truncate n t := by
    rw [← map_one (WittVector.truncate n), ← map_sub, ← map_mul]
    simp [m]
  rw [h2] at h1
  exact isUnit_of_mul_isUnit_left h1

theorem witt_subspace_prop_of_witt_coeff_lem_18 [CharP S p] {n : ℕ} {a c c' : WittVector p S} (ha : IsUnit (a.coeff 0))
    (h : PolynomialRingsNs1582 n (a * c) (a * c')) : PolynomialRingsNs1582 n c c' := by
  rw [witt_iff_lem, map_mul, map_mul] at h
  exact witt_iff_lem.mpr ((witt_prop_of_coeff_lem_6 n ha).mul_left_cancel h)

end h_step_hyp_46348

section Evaluation
variable {K : Type} [CommRing K] {ι : Type}

omit [Fact p.Prime] in
theorem combinatorics_graph_eq_of_supp_zmod_lem_2 {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] {z z' : ArtinGaloisNs1088 p ι S}
    (h : ∀ l, PolynomialRingsNs1582 (dep l) (z l) (z' l)) (Q : CoreArithmeticNs16 K dep) : ev K dep z Q = ev K dep z' Q := by
  have hf : (fun v : ConvexMeasureNs106 dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, hf]

theorem witt_subspace_eq_lem_456 {dep : ι → ℕ} {S S' : Type} [CommRing S] [CommRing S'] [Algebra K S] [Algebra K S']
    (f : S →ₐ[K] S') (z : ArtinGaloisNs1088 p ι S) (Q : CoreArithmeticNs16 K dep) : ev K dep (ArtinGaloisNs1088.map f.toRingHom z) Q = f (ev K dep z Q) := by
  simp only [ev, ArtinGaloisNs1088.map, MvPolynomial.comp_aeval_apply, WittVector.map_coeff]
  rfl

theorem witt_subspace_prop_lem_620 {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (x : ArtinGaloisNs1088 p ι S) (l : ι) :
    PolynomialRingsNs1582 (dep l) (ArtinGaloisNs1088.map (ev K dep x).toRingHom (threeSiteGhzOrWittVar p dep K) l) (x l) := by
  intro k hk
  show (WittVector.map _ (threeSiteGhzOrWittVar p dep K l)).coeff k = _
  rw [WittVector.map_coeff]
  have hu : (threeSiteGhzOrWittVar p dep K l).coeff k = X (⟨(l, k), hk⟩ : ConvexMeasureNs106 dep) := by
    show (if h : k < dep l then X (⟨(l, k), h⟩ : ConvexMeasureNs106 dep) else 0) = _
    simp only [hk, ↓reduceDIte]
  rw [hu]
  exact MvPolynomial.aeval_X _ _

theorem witt_eq_of_mvpoly_poly_lem_10 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (z : ArtinGaloisNs1088 p ι S)
    (P : MvPolynomial ι ℤ) : aeval (ArtinGaloisNs1088.map f z) P = WittVector.map f (aeval z P) :=
  (MvPolynomial.comp_aeval_apply z (WittVector.map f).toIntAlgHom P).symm

theorem coeff_eq_of_mvpoly_poly_lem_308 {n : ℕ} {S : Type} [CommRing S] [Algebra K S] (x : ArtinGaloisNs1088 p ι S) (P : MvPolynomial ι ℤ)
    {k : ℕ} (hk : k < n) :
    (aeval x P).coeff k = ev K (fun _ => n) x ((aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) K) P).coeff k) := by
  have h := witt_subspace_prop_of_witt_mvpoly_lem_70 (fun l => witt_subspace_prop_lem_620 (K := K) (dep := fun _ : ι => n) x l) P
  rw [← h k hk, witt_eq_of_mvpoly_poly_lem_10, WittVector.map_coeff]
  rfl

end Evaluation

end Arithmetic2.WittSubspaceWeightNs10.Loc

open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.Core PlacedTensorLiouville.MatrixLinearNs370 in
theorem Arithmetic2.WittSubspaceWeightNs10.Loc.schemeDef_232 : Arithmetic2.WittSubspaceWeightNs10.Loc.IsMvpolyPolyPropPred194 := by
  intro p _ σ ν ζ n D b i Q₀ R Ω _ _ j y hn hj h_mem_hyp_3830
  set U := threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => n) (AlgClosureLoc6 p) with hU
  set d : CoreArithmeticNs16 (AlgClosureLoc6 p) (fun _ : σ ⊕ ν => n) := (aeval U D).coeff 0 with h_abs_hyp_130
  have hx0 : ∀ (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (σ ⊕ ν) S),
      (aeval x D).coeff 0 = ev (AlgClosureLoc6 p) (fun _ : σ ⊕ ν => n) x d :=
    fun S _ _ x => coeff_eq_of_mvpoly_poly_lem_308 x D hn
  have h_lt_hyp_170 : j d = (aeval (ArtinGaloisNs1088.map j.toRingHom U) D).coeff 0 := by
    rw [witt_eq_of_mvpoly_poly_lem_10, WittVector.map_coeff]
    rfl
  by_cases core_arithmetic_exists_lem_828 : (aeval (ArtinGaloisNs1088.map j.toRingHom U) D).coeff 0 = 0
  · have hd : d = 0 := hj (by rw [h_lt_hyp_170, core_arithmetic_exists_lem_828, map_zero])
    intro S _ _ x y' hunit _
    rw [hx0, hd, map_zero] at hunit
    have : Subsingleton S := subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hunit)
    exact Subsingleton.elim _ _
  obtain ⟨hB, hC⟩ := h_mem_hyp_3830.resolve_left core_arithmetic_exists_lem_828
  have hd : d ≠ 0 := fun h => core_arithmetic_exists_lem_828 (by rw [← h_lt_hyp_170, h, map_zero])
  have h_step_hyp_5148 : IsUnit (j d) := IsUnit.mk0 _ (by rw [h_lt_hyp_170]; exact core_arithmetic_exists_lem_828)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ s : Submonoid.powers d, IsUnit (j s) := by
    rintro ⟨s, hs⟩
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hs
    simpa only [map_pow] using h_step_hyp_5148.pow k
  let j' : Localization.Away d →ₐ[AlgClosureLoc6 p] Ω := IsLocalization.liftAlgHom (M := Submonoid.powers d) deriv_coeff_nat_deg_le_lem_6
  let core_arithmetic_mem_lem_790 : CoreArithmeticNs16 (AlgClosureLoc6 p) (fun _ : σ ⊕ ν => n) →ₐ[AlgClosureLoc6 p] Localization.Away d := IsScalarTower.toAlgHom (AlgClosureLoc6 p) _ _
  have h_step_hyp_54182 : ∀ a, j' (core_arithmetic_mem_lem_790 a) = j a := fun a => by
    simp [j', core_arithmetic_mem_lem_790, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  have h_inj_hyp_116 : Function.Injective (algebraMap (CoreArithmeticNs16 (AlgClosureLoc6 p) (fun _ : σ ⊕ ν => n)) (Localization.Away d)) :=
    IsLocalization.injective (M := Submonoid.powers d) (S := Localization.Away d)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  have h_inj_hyp_62 : Function.Injective j' :=
    (IsLocalization.lift_injective_iff (M := Submonoid.powers d) (S := Localization.Away d)
      (g := j.toRingHom) deriv_coeff_nat_deg_le_lem_6).mpr fun a c => ⟨fun h => by rw [h_inj_hyp_116 h], fun h => by rw [hj h]⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (AlgClosureLoc6 p) Ω).injective p
  have : Nontrivial (Localization.Away d) := h_inj_hyp_116.nontrivial
  have : CharP (Localization.Away d) p :=
    charP_of_injective_algebraMap (algebraMap (AlgClosureLoc6 p) (Localization.Away d)).injective p
  set ConvexMeasureStruct42 : ArtinGaloisNs1088 p (σ ⊕ ν) (Localization.Away d) := ArtinGaloisNs1088.map core_arithmetic_mem_lem_790.toRingHom U with h_step_hyp_53834
  have hDL : IsUnit ((aeval ConvexMeasureStruct42 D).coeff 0) := by
    rw [h_step_hyp_53834, witt_eq_of_mvpoly_poly_lem_10, WittVector.map_coeff]
    simpa [core_arithmetic_mem_lem_790] using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d
  have hY : ∀ w, ∃ absDef_304 : WittVector p (Localization.Away d), PolynomialRingsNs1582 n (aeval ConvexMeasureStruct42 D * absDef_304) (aeval ConvexMeasureStruct42 (b w)) := by
    intro w
    obtain ⟨absDef_304, h_step_hyp_40744⟩ := WittVector.truncate_surjective (p := p) (n := n) (R := Localization.Away d)
      ((witt_prop_of_coeff_lem_6 n hDL).unit⁻¹ * WittVector.truncate n (aeval ConvexMeasureStruct42 (b w)))
    refine ⟨absDef_304, witt_iff_lem.mpr ?_⟩
    rw [map_mul, h_step_hyp_40744, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  choose Y hY using hY
  have h_ideal_hyp_90 : ArtinGaloisNs1088.map j'.toRingHom ConvexMeasureStruct42 = ArtinGaloisNs1088.map j.toRingHom U := by
    funext l
    refine WittVector.ext fun k => ?_
    simp only [h_step_hyp_53834, ArtinGaloisNs1088.map, WittVector.map_coeff]
    exact h_step_hyp_54182 _
  have h_step_hyp_36800 : IsUnit ((aeval (ArtinGaloisNs1088.map j.toRingHom U) D).coeff 0) := IsUnit.mk0 _ core_arithmetic_exists_lem_828
  have h_step_hyp_61948 : ∀ w, PolynomialRingsNs1582 n (WittVector.map j'.toRingHom (Y w)) (y w) := by
    intro w
    refine witt_subspace_prop_of_witt_coeff_lem_18 h_step_hyp_36800 ?_
    have h1 := polynomial_rings_eq_lem_7258 j'.toRingHom (hY w)
    rw [map_mul, ← witt_eq_of_mvpoly_poly_lem_10, ← witt_eq_of_mvpoly_poly_lem_10, h_ideal_hyp_90] at h1
    rw [hB w]
    exact h1
  have E : core_arithmetic_mem_lem_790 (ev (AlgClosureLoc6 p) (fun _ : σ => n) (fun l => U (.inl l)) Q₀)
      = core_arithmetic_mem_lem_790 ((U (.inr i)).coeff 0) ^ p ^ (n - 1) * ev (AlgClosureLoc6 p) (fun _ : ζ => n) Y R := by
    apply h_inj_hyp_62
    have e1 : ev (AlgClosureLoc6 p) (fun _ : σ => n) (fun l => ArtinGaloisNs1088.map j.toRingHom U (.inl l)) Q₀
        = j (ev (AlgClosureLoc6 p) (fun _ : σ => n) (fun l => U (.inl l)) Q₀) :=
      witt_subspace_eq_lem_456 j (fun l => U (.inl l)) Q₀
    have matrix_linear_eq_lem_9940 : ev (AlgClosureLoc6 p) (fun _ : ζ => n) y R = j' (ev (AlgClosureLoc6 p) (fun _ : ζ => n) Y R) := by
      rw [← witt_subspace_eq_lem_456]
      exact combinatorics_graph_eq_of_supp_zmod_lem_2 (fun w => witt_prime_eq_lem_2 (h_step_hyp_61948 w)) R
    rw [map_mul, map_pow, h_step_hyp_54182, h_step_hyp_54182, ← e1, ← matrix_linear_eq_lem_9940]
    simpa only [ArtinGaloisNs1088.map, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hC
  intro S _ _ x y' hunit heq
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (AlgClosureLoc6 p) S).injective p
  set φ := ev (AlgClosureLoc6 p) (fun _ : σ ⊕ ν => n) x with hφ
  have h_diff_hyp_44 : IsUnit (φ d) := by
    rw [← hx0 S x]
    exact hunit
  have h_step_hyp_37472 : ∀ s : Submonoid.powers d, IsUnit (φ s) := by
    rintro ⟨s, hs⟩
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hs
    simpa only [map_pow] using h_diff_hyp_44.pow k
  let φ' : Localization.Away d →ₐ[AlgClosureLoc6 p] S := IsLocalization.liftAlgHom (M := Submonoid.powers d) h_step_hyp_37472
  have h_step_hyp_19042 : ∀ a, φ' (core_arithmetic_mem_lem_790 a) = φ a := fun a => by
    simp [φ', core_arithmetic_mem_lem_790, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  have hUx : ∀ l, PolynomialRingsNs1582 n (ArtinGaloisNs1088.map φ.toRingHom U l) (x l) := fun l =>
    witt_subspace_prop_lem_620 (K := AlgClosureLoc6 p) (dep := fun _ : σ ⊕ ν => n) x l
  have h_step_hyp_62174 : ∀ l, PolynomialRingsNs1582 n (ArtinGaloisNs1088.map φ'.toRingHom ConvexMeasureStruct42 l) (x l) := by
    intro l
    have e : ArtinGaloisNs1088.map φ'.toRingHom ConvexMeasureStruct42 l = ArtinGaloisNs1088.map φ.toRingHom U l := by
      refine WittVector.ext fun k => ?_
      simp only [h_step_hyp_53834, ArtinGaloisNs1088.map, WittVector.map_coeff]
      exact h_step_hyp_19042 _
    rw [e]
    exact hUx l
  have h_mem_hyp_274 : ∀ w, PolynomialRingsNs1582 n (WittVector.map φ'.toRingHom (Y w)) (y' w) := by
    intro w
    refine witt_subspace_prop_of_witt_coeff_lem_18 hunit (witt_eq_lem_62 ?_ (witt_prime_eq_lem_2 (heq w)))
    have h1 := polynomial_rings_eq_lem_7258 φ'.toRingHom (hY w)
    rw [map_mul, ← witt_eq_of_mvpoly_poly_lem_10, ← witt_eq_of_mvpoly_poly_lem_10] at h1
    exact witt_eq_lem_62 (witt_subspace_prop_of_witt_lem_98 (witt_prime_eq_lem_2 (witt_subspace_prop_of_witt_mvpoly_lem_70 h_step_hyp_62174 D)) fun _ _ => rfl)
      (witt_eq_lem_62 h1 (witt_subspace_prop_of_witt_mvpoly_lem_70 h_step_hyp_62174 (b w)))
  have e1 : ev (AlgClosureLoc6 p) (fun _ : σ => n) (fun l => x (.inl l)) Q₀
      = φ' (core_arithmetic_mem_lem_790 (ev (AlgClosureLoc6 p) (fun _ : σ => n) (fun l => U (.inl l)) Q₀)) := by
    rw [h_step_hyp_19042, ← witt_subspace_eq_lem_456]
    exact combinatorics_graph_eq_of_supp_zmod_lem_2 (fun l => witt_prime_eq_lem_2 (hUx (.inl l))) Q₀
  have e2 : (x (.inr i)).coeff 0 = φ' (core_arithmetic_mem_lem_790 ((U (.inr i)).coeff 0)) := by
    rw [h_step_hyp_19042, ← (hUx (.inr i)) 0 hn]
    simp [ArtinGaloisNs1088.map, WittVector.map_coeff]
  have matrix_linear_eq_lem_9940 : ev (AlgClosureLoc6 p) (fun _ : ζ => n) y' R = φ' (ev (AlgClosureLoc6 p) (fun _ : ζ => n) Y R) := by
    rw [← witt_subspace_eq_lem_456]
    exact combinatorics_graph_eq_of_supp_zmod_lem_2 (fun w => witt_prime_eq_lem_2 (h_mem_hyp_274 w)) R
  rw [e1, e2, matrix_linear_eq_lem_9940, E, map_mul, map_pow]
