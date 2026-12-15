module
public import Proofs.WittSubspace.CoreArithmeticNs1322WittTeichmullerPrime
public import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEqPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.WittSubspaceWeightNs10.Core

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem witt_subspace_eq_lem_1846 {n : ℕ} {ι : Type} (a : CombinatoricsGraphNs4 fun _ : ι => n) :
    deg_ne_lem p 1 a = (primeDef_202 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [deg_ne_lem, primeDef_202, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [val_iff_lem_160, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

private theorem witt_subspace_le_lem_750 {n : ℕ} {ι : Type} (hn : 0 < n) {a : CombinatoricsGraphNs4 fun _ : ι => n} {b : ℕ}
    (h : deg_ne_lem p 1 a ≤ b) : primeDef_202 p a ≤ p ^ (n - 1) * b := by
  rw [witt_subspace_eq_lem_1846] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [Nat.add_sub_cancel]
  have e : (primeDef_202 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) = (primeDef_202 p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]
    field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (primeDef_202 p a : ℝ) ≤ (p : ℝ) ^ m * b)

private theorem witt_teichmuller_eq_lem_10 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (c : S)
    (y : ArtinGaloisNs1088 p ι S) (a : CombinatoricsGraphNs4 dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ primeDef_202 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [primeDef_202, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem witt_eq_of_mvpoly_lem_54 {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →ₐ[K] S') {γ : Type} (z : γ → WittVector p S) (P : MvPolynomial γ (WittVector p K)) :
    wittMvpolyPolyDef_6 p K (fun a => WittVector.map (φ : S →+* S') (z a)) P =
      WittVector.map (φ : S →+* S') (wittMvpolyPolyDef_6 p K z P) := by
  have h : wittMvpolyPolyDef_6 p K (fun a => WittVector.map (φ : S →+* S') (z a)) =
      (WittVector.map (φ : S →+* S')).comp (wittMvpolyPolyDef_6 p K z) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, wittMvpolyPolyDef_6, coe_eval₂Hom, eval₂_C]
      ext j
      simp [WittVector.map_coeff]
    · simp [wittMvpolyPolyDef_6]
  exact RingHom.congr_fun h P

private theorem witt_eq_lem_140 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (m : ℕ)
    (D : WittVector p S) : WittVector.map f (wittTeichmullerCoeffDef_6 m D) = wittTeichmullerCoeffDef_6 m (WittVector.map f D) := by
  simp [wittTeichmullerCoeffDef_6, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, WittVector.map_teichmuller,
    WittVector.map_coeff]

private theorem coeff_eq_of_witt_lem_98 {S : Type} [CommRing S] {m : ℕ} {Y T : WittVector p S} (h : PolynomialRingsNs1582 m Y T)
    (η : WittVector p S) {j : ℕ} (hj : j < m) : (η * Y).coeff j = (η * T).coeff j := by
  have ht : WittVector.truncate m Y = WittVector.truncate m T :=
    TruncatedWittVector.ext fun i => by rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.2
  have h2 : WittVector.truncate m (η * Y) = WittVector.truncate m (η * T) := by rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun Z : TruncatedWittVector p m S => Z.coeff ⟨j, hj⟩) h2
  simpa only [WittVector.coeff_truncate] using h3

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem witt_subspace_prop_of_witt_lem_90 (hE : IsWittTeichmullerPrimeEqPred) {S : Type} [CommRing S] [Algebra K S] [CharP S p]
    (φ : MatrixLinearNs166 K n (α ⊕ β) →ₐ[K] S) (l : β) (y : WittVector p S)
    (hy : WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (wittDef_72 p K n (β := β) den) * y =
      WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K (.inl a)) (num l)))
    {j : ℕ} (hj : j < n) :
    φ ((sumDef_26 p K n den num (.inr l)).coeff j) =
      (φ ((wittDef_72 p K n (β := β) den).coeff 0) ^ n) ^ p ^ j *
        (y - WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (threeSiteGhzOrWittVar p _ K (.inr l))).coeff j := by
  have key : WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (sumDef_26 p K n den num (.inr l)) =
      (y - WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (threeSiteGhzOrWittVar p _ K (.inr l))) *
        (WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (wittDef_72 p K n (β := β) den) *
          wittTeichmullerCoeffDef_6 n (WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (wittDef_72 p K n (β := β) den))) := by
    simp only [sumDef_26, Sum.elim_inr, rel, map_mul, map_neg, map_sub, witt_eq_lem_140]
    rw [← hy]
    simp only [wittDef_72]
    ring
  have h_exp_le_hyp_114 := hE p S n (WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (wittDef_72 p K n (β := β) den))
  have hc : φ ((sumDef_26 p K n den num (.inr l)).coeff j) =
      (WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (sumDef_26 p K n den num (.inr l))).coeff j :=
    (WittVector.map_coeff _ _ _).symm
  rw [hc, key, coeff_eq_of_witt_lem_98 h_exp_le_hyp_114 _ hj, ← map_pow, mul_comm, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30, WittVector.map_coeff]
  all_goals rfl

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type} [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem supp_subset_lem_54 {b : ℕ} {A : MatrixLinearNs166 K n (α ⊕ β)} (hA : A ∈ IsSubmoduleAbsLePred p _ K 1 b) :
    (core_arithmetic_eq_of_prime_lem_4 p _ K A).support ⊆ primeDef_20 p (fun _ : α ⊕ β => n) b := by
  classical
  intro I hI
  unfold primeDef_20
  rw [Set.Finite.mem_toFinset]
  show deg_ne_lem p 1 I ≤ b
  by_contra hlt
  push_neg at hlt
  apply MvPolynomial.mem_support_iff.mp hI
  show D p K I A = 0
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp coeff_ne_zero_of_val_lem
  have h1 := (supp_iff_lem_50.1 (witt_subspace_mem_lem_516 I hA)) a (MvPolynomial.mem_support_iff.mpr ha)
  have h2 : 0 ≤ deg_ne_lem p (1 : α ⊕ β → ℝ) a := witt_subspace_le_lem_98 (fun _ => by simp) a
  linarith

private theorem witt_subspace_prop_of_inj_lem_12 (hE : IsWittTeichmullerPrimeEqPred) {S : Type} [Field S] [Algebra K S] [CharP S p]
    (φ : MatrixLinearNs166 K n (α ⊕ β) →ₐ[K] S) (hφ : Function.Injective φ) {b : ℕ} {A : MatrixLinearNs166 K n (α ⊕ β)} (hn : 0 < n)
    (hden : coeffDef_64 p K n (β := β) den ≠ 0) (hA : A ∈ IsSubmoduleAbsLePred p _ K 1 b) (hV : IsMvpolyPolyNeZeroPred8 p K n den num A) :
    ∑ I ∈ primeDef_20 p (fun _ : α ⊕ β => n) b, D p K I A * ((wittDef_72 p K n (β := β) den).coeff 0 ^
      (n * (p ^ (n - 1) * b - primeDef_202 p I)) * ev K _ (sumDef_26 p K n den num) (monomial I 1)) = 0 := by
  have hc0 : (wittDef_72 p K n (β := β) den).coeff 0 ≠ 0 := by
    intro h
    apply hden
    show (wittDef_72 p K n (β := β) den).coeff 0 ^ p ^ (n - 1) = 0
    rw [h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  obtain ⟨d0, core_arithmetic_exists_lem_828⟩ : ∃ d0, φ ((wittDef_72 p K n (β := β) den).coeff 0) = d0 := ⟨_, rfl⟩
  have h_ne_zero_hyp_536 : d0 ≠ 0 := fun h => hc0 (hφ (by rw [core_arithmetic_exists_lem_828, h, map_zero]))
  let X : ArtinGaloisNs1088 p (α ⊕ β) S := ArtinGaloisNs1088.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (threeSiteGhzOrWittVar p _ K)
  let AbelianHeightsNs490 : WittVector p S := WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (wittDef_72 p K n (β := β) den)
  have h_coeff_hyp_4 : AbelianHeightsNs490.coeff 0 = d0 := by
    rw [WittVector.map_coeff]
    exact core_arithmetic_exists_lem_828
  have hU : IsUnit AbelianHeightsNs490 := WittVector.isUnit_of_coeff_zero_ne_zero AbelianHeightsNs490 (by rw [h_coeff_hyp_4]; exact h_ne_zero_hyp_536)
  let y : β → WittVector p S := fun l =>
    WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K (.inl a)) (num l)) * ↑hU.unit⁻¹
  have hy : ∀ l, AbelianHeightsNs490 * y l =
      WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K (.inl a)) (num l)) := fun l => by
    show AbelianHeightsNs490 * (_ * ↑hU.unit⁻¹) = _
    rw [mul_left_comm, hU.mul_val_inv, mul_one]
  let η : ArtinGaloisNs1088 p (α ⊕ β) S := Sum.elim 0 fun l => y l - X (.inr l)
  have hxl : (X + η) ∘ Sum.inl = fun a => WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (threeSiteGhzOrWittVar p _ K (.inl a)) := by
    funext a
    simp [η, X, ArtinGaloisNs1088.map]
  have h_le_hyp_9414 : wittMvpolyPolyDef_6 p K ((X + η) ∘ Sum.inl) den = AbelianHeightsNs490 := by
    rw [hxl, witt_eq_of_mvpoly_lem_54]
    all_goals rfl
  have h_mem_hyp_3568 : ∀ l, wittMvpolyPolyDef_6 p K ((X + η) ∘ Sum.inl) (num l) =
      WittVector.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K (.inl a)) (num l)) := fun l => by
    rw [hxl, witt_eq_of_mvpoly_lem_54]
  have h_mem_hyp_1406 : ev K _ (X + η) A = 0 := hV S (X + η) (by rw [h_le_hyp_9414, h_coeff_hyp_4]; exact h_ne_zero_hyp_536) fun l => by
    rw [h_le_hyp_9414, h_mem_hyp_3568, ← hy l]
    congr 1
    simp [η]
  have h_step_hyp_14476 : ∀ Q, φ Q = ev K _ X Q := fun Q => by
    have h := witt_eq_lem_238 (p := p) φ (threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K) Q
    rwa [witt_subspace_eq_lem_1172] at h
  have h_eq_hyp_9752 : ∀ I : CombinatoricsGraphNs4 fun _ : α ⊕ β => n, φ (ev K _ (sumDef_26 p K n den num) (monomial I 1)) =
      (d0 ^ n) ^ primeDef_202 p I * ev K _ η (monomial I 1) := by
    intro I
    rw [witt_eq_lem_238, ← witt_teichmuller_eq_lem_10 (d0 ^ n) η I]
    congr 1
    refine combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    rcases l with a | l
    · simp [sumDef_26, ArtinGaloisNs1088.map, η]
    · rw [show (ArtinGaloisNs1088.map (φ : MatrixLinearNs166 K n (α ⊕ β) →+* S) (sumDef_26 p K n den num) (.inr l)).coeff (i : ℕ) =
          φ ((sumDef_26 p K n den num (.inr l)).coeff (i : ℕ)) from WittVector.map_coeff _ _ _,
        witt_subspace_prop_of_witt_lem_90 den num hE φ l (y l) (hy l) i.2, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30, core_arithmetic_exists_lem_828]
      all_goals rfl
  have hP : ∀ I ∈ primeDef_20 p (fun _ : α ⊕ β => n) b, primeDef_202 p I ≤ p ^ (n - 1) * b := fun I hI => by
    unfold primeDef_20 at hI
    rw [Set.Finite.mem_toFinset] at hI
    exact witt_subspace_le_lem_750 hn hI
  apply hφ
  rw [map_zero, map_sum]
  calc ∑ I ∈ primeDef_20 p (fun _ : α ⊕ β => n) b, φ (D p K I A * ((wittDef_72 p K n (β := β) den).coeff 0 ^
        (n * (p ^ (n - 1) * b - primeDef_202 p I)) * ev K _ (sumDef_26 p K n den num) (monomial I 1)))
      = ∑ I ∈ primeDef_20 p (fun _ : α ⊕ β => n) b,
          d0 ^ (n * (p ^ (n - 1) * b)) * (ev K _ X (D p K I A) * ev K _ η (monomial I 1)) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [map_mul, map_mul, map_pow, h_eq_hyp_9752 I, h_step_hyp_14476 (D p K I A), core_arithmetic_exists_lem_828]
        have e : n * (p ^ (n - 1) * b - primeDef_202 p I) + n * primeDef_202 p I = n * (p ^ (n - 1) * b) := by
          rw [← mul_add, Nat.sub_add_cancel (hP I hI)]
        rw [← e, pow_add, ← pow_mul d0 n (primeDef_202 p I)]
        ring
    _ = d0 ^ (n * (p ^ (n - 1) * b)) * ev K _ (X + η) A := by
        rw [← Finset.mul_sum, deriv_sum_eq_of_mvpoly_poly_lem_4 X η A (supp_subset_lem_54 hA)]
    _ = 0 := by rw [h_mem_hyp_1406, mul_zero]

end

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322

theorem Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_subspace_eq_lem_1598 : Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.IsWittSubspaceEqPred332 := by
  intro hE p _ K _ _ n α β _ _ den num b A hn hden hA hV
  haveI : CharP (FractionRing (Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42.MatrixLinearNs166 K n (α ⊕ β))) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42.MatrixLinearNs166 K n (α ⊕ β)))).injective p
  exact Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_subspace_prop_of_inj_lem_12 den num hE
    (IsScalarTower.toAlgHom K (Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42.MatrixLinearNs166 K n (α ⊕ β)) (FractionRing (Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42.MatrixLinearNs166 K n (α ⊕ β))))
    (IsFractionRing.injective _ _) hn hden hA hV
