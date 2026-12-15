import Proofs.WittSubspace.WittSubspaceNs972WeightPrime202

open scoped BigOperators
noncomputable section

namespace ExplicitBounds.WittSubspaceNs972

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem witt_teichmuller_eq_lem_2 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S) (y : ArtinGaloisNs1088 p ι S) (I : CombinatoricsGraphNs4 dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial I 1) =
      c ^ primeDef_202 p I * ev K dep y (monomial I 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  rw [primeDef_202, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.prod_congr rfl fun v _ => by rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem witt_eq_of_mvpoly_lem_54 {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →ₐ[K] S') {γ : Type} (z : γ → WittVector p S) (P : MvPolynomial γ (WittVector p K)) :
    WittSubspaceNs940.wittMvpolyPolyDef_6 p K (fun a => WittVector.map (φ : S →+* S') (z a)) P =
      WittVector.map (φ : S →+* S') (WittSubspaceNs940.wittMvpolyPolyDef_6 p K z P) := by
  have h : WittSubspaceNs940.wittMvpolyPolyDef_6 p K (fun a => WittVector.map (φ : S →+* S') (z a)) =
      (WittVector.map (φ : S →+* S')).comp (WittSubspaceNs940.wittMvpolyPolyDef_6 p K z) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · ext j
      simp [WittSubspaceNs940.wittMvpolyPolyDef_6, WittVector.map_coeff]
    · simp [WittSubspaceNs940.wittMvpolyPolyDef_6]
  exact RingHom.congr_fun h P

private theorem witt_teichmuller_coeff_eq_lem_14 {S : Type} [CommRing S] [CharP S p] {n j : ℕ}
    (hj : j < n) (η D : WittVector p S) :
    (η * (D * wittTeichmullerCoeffDef_4 n D)).coeff j =
      (η * WittVector.teichmuller p (D.coeff 0) ^ n).coeff j := by
  have h := congrArg (fun Z => (Z : TruncatedWittVector p n S).coeff ⟨j, hj⟩)
    (congrArg (WittVector.truncate n η * ·) (witt_teichmuller_coeff_eq_lem_4 n D))
  simpa only [← map_mul, WittVector.coeff_truncate] using h

variable [CharP K p] {n : ℕ} {α β : Type} [Finite α] [Finite β]

omit [CharP K p] in
private theorem witt_subspace_prop_of_witt_mvpoly_lem {S : Type} [Field S] [Algebra K S]
    [CharP S p] (φ : WittSubspaceNs940.WittMvpolyPolyStruct12 K n (α ⊕ β) →ₐ[K] S) (hφ : Function.Injective φ)
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {b : ℕ}
    {A : WittSubspaceNs940.WittMvpolyPolyStruct12 K n (α ⊕ β)} (hn : 0 < n) (h_step_hyp_40868 : WittSubspaceNs940.coeffDef_18 p K n
        (β := β) den ≠ 0)
    (hA : A ∈ IsSubmoduleAbsLePred p _ K 1 b) (hV : WittSubspaceNs940.SubmoduleCoeffStruct4 p K n den num A) :
    ∑ I ∈ primeDef_70 p (fun _ : α ⊕ β => n) b, D p K I A *
      ((wittDef_20 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - primeDef_202 p I)) *
        ev K _ (sumDef_26 p K n den num) (monomial I 1)) = 0 := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  set ψ : WittSubspaceNs940.WittMvpolyPolyStruct12 K n (α ⊕ β) →+* S := (φ : WittSubspaceNs940.WittMvpolyPolyStruct12 K n (α ⊕ β) →+* S)
  set PolynomialRingsNs1498 := wittDef_20 p K n (β := β) den
  set d₀ := φ (PolynomialRingsNs1498.coeff 0)
  have hd₀ : d₀ ≠ 0 := by
    refine fun h => h_step_hyp_40868 ?_
    have h0 : PolynomialRingsNs1498.coeff 0 = 0 := hφ (by rw [map_zero]; exact h)
    change PolynomialRingsNs1498.coeff 0 ^ p ^ (n - 1) = 0
    rw [h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  have hU : IsUnit (WittVector.map ψ PolynomialRingsNs1498) :=
    WittVector.isUnit_of_coeff_zero_ne_zero _ (by rwa [WittVector.map_coeff])
  let X : ArtinGaloisNs1088 p (α ⊕ β) S := ArtinGaloisNs1088.map ψ (threeSiteGhzOrWittVar p _ K)
  let y : β → WittVector p S := fun l =>
    WittVector.map ψ (WittSubspaceNs940.wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K (.inl a)) (num l)) * ↑hU.unit⁻¹
  have hy : ∀ l, WittVector.map ψ PolynomialRingsNs1498 * y l =
      WittVector.map ψ (WittSubspaceNs940.wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K (.inl a)) (num l)) := fun l => by
    rw [mul_left_comm, hU.mul_val_inv, mul_one]
  let η : ArtinGaloisNs1088 p (α ⊕ β) S := Sum.elim 0 fun l => y l - X (.inr l)
  have hxl : (X + η) ∘ Sum.inl = fun a => WittVector.map ψ (threeSiteGhzOrWittVar p _ K (.inl a)) := by
    funext a
    simp [η, X, ArtinGaloisNs1088.map]
  have hden : WittSubspaceNs940.wittMvpolyPolyDef_6 p K ((X + η) ∘ Sum.inl) den = WittVector.map ψ PolynomialRingsNs1498 := by
    rw [hxl, witt_eq_of_mvpoly_lem_54]
    rfl
  have h_mem_hyp_1406 : ev K _ (X + η) A = 0 :=
    hV S (X + η) (by rwa [hden, WittVector.map_coeff]) fun l => by
      rw [hden, hxl, witt_eq_of_mvpoly_lem_54, ← hy l]
      simp [η]
  have h_eq_hyp_9752 : ∀ I : CombinatoricsGraphNs4 fun _ : α ⊕ β => n, φ (ev K _ (sumDef_26 p K n den num) (monomial I 1)) =
      (d₀ ^ n) ^ primeDef_202 p I * ev K _ η (monomial I 1) := fun I => by
    rw [witt_eq_lem_238, ← witt_teichmuller_eq_lem_2]
    congr 1
    refine combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    rcases l with a | l
    · simp [sumDef_26, ArtinGaloisNs1088.map, η]
    · have key : ArtinGaloisNs1088.map ψ (sumDef_26 p K n den num) (.inr l) =
          (y l - X (.inr l)) * (WittVector.map ψ PolynomialRingsNs1498 * wittTeichmullerCoeffDef_4 n (WittVector.map ψ PolynomialRingsNs1498)) := by
        simp only [ArtinGaloisNs1088.map, sumDef_26, Sum.elim_inr, WittSubspaceNs940.wittSubspaceDef_40, map_mul, map_neg,
            map_sub,
          witt_eq_lem_214, ← hy l, X, PolynomialRingsNs1498, wittDef_20]
        ring
      rw [key, witt_teichmuller_coeff_eq_lem_14 i.2, ← map_pow, mul_comm, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30,
        WittVector.map_coeff, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30]
      rfl
  have hsupp : (core_arithmetic_eq_of_prime_lem_4 p _ K A).support ⊆ primeDef_70 p (fun _ : α ⊕ β => n) b := by
    refine fun I hI => witt_subspace_iff_lem_102.2 ?_
    by_contra! hlt
    obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hI)
    have h1 := supp_iff_lem_50.1 (witt_subspace_mem_lem_516 I hA) a (mem_support_iff.mpr ha)
    linarith [witt_subspace_le_lem_98 (p := p) (ω := (1 : α ⊕ β → ℝ)) (fun _ => zero_le_one) a]
  apply hφ
  rw [map_zero, map_sum]
  calc _ = ∑ I ∈ primeDef_70 p (fun _ : α ⊕ β => n) b,
          d₀ ^ (n * (p ^ (n - 1) * b)) * (ev K _ X (D p K I A) * ev K _ η (monomial I 1)) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        have hw := witt_subspace_le_lem_750 hn (witt_subspace_iff_lem_102.1 hI)
        rw [map_mul, map_mul, map_pow, h_eq_hyp_9752 I, show φ (D p K I A) = ev K _ X (D p K I A) by
          simpa only [witt_subspace_eq_lem_1172] using witt_eq_lem_238 φ (threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K) (D p K I A)]
        rw [← Nat.sub_add_cancel hw, mul_add, pow_add, Nat.add_sub_cancel, ← pow_mul]
        ring
    _ = d₀ ^ (n * (p ^ (n - 1) * b)) * ev K _ (X + η) A := by
        rw [← Finset.mul_sum, deriv_sum_eq_of_mvpoly_poly_lem_4 X η A hsupp]
    _ = 0 := by rw [h_mem_hyp_1406, mul_zero]

theorem witt_subspace_prop_of_witt_mvpoly_lem_76 (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {b : ℕ} {A : WittSubspaceNs940.WittMvpolyPolyStruct12 K n (α ⊕ β)} (hn
        : 0 < n)
    (h_step_hyp_40868 : WittSubspaceNs940.coeffDef_18 p K n (β := β) den ≠ 0) (hA : A ∈ IsSubmoduleAbsLePred p _ K 1 b)
    (hV : WittSubspaceNs940.SubmoduleCoeffStruct4 p K n den num A) :
    ∑ I ∈ primeDef_70 p (fun _ : α ⊕ β => n) b, D p K I A *
      ((wittDef_20 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - primeDef_202 p I)) *
        ev K _ (sumDef_26 p K n den num) (monomial I 1)) = 0 := by
  let S := FractionRing (WittSubspaceNs940.WittMvpolyPolyStruct12 K n (α ⊕ β))
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  exact witt_subspace_prop_of_witt_mvpoly_lem (IsScalarTower.toAlgHom K _ S)
    (IsFractionRing.injective _ _) den num hn h_step_hyp_40868 hA hV

end ExplicitBounds.WittSubspaceNs972
