import Mathlib
import Proofs.PolynomialRings.EPolynomialRingsLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

namespace AbelianHeightsNs446.E.MatrixLinearNs1530

open MvPolynomial

theorem artin_galois_eq_of_inj_lem_16 {R S M : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
    [Algebra.IsIntegral R S] [Field M] [IsAlgClosed M]
    (hinj : Function.Injective (algebraMap R S)) (φ : R →+* M) :
    ∃ ev : S →+* M, ∀ r, ev (algebraMap R S r) = φ r := by
  classical
  set p := RingHom.ker φ with hp
  haveI : p.IsPrime := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal S) (by
    intro r hr
    rw [Ideal.mem_comap, Ideal.mem_bot, ← map_zero (algebraMap R S)] at hr
    rw [hinj hr]; exact p.zero_mem)
  haveI := hQ
  haveI : Q.LiesOver p := ⟨hQp.symm⟩
  letI : Algebra (R ⧸ p) M := (RingHom.kerLift φ).toAlgebra
  haveI : FaithfulSMul (R ⧸ p) M :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective φ)
  haveI : Module.IsTorsionFree (R ⧸ p) M := FaithfulSMul.to_isTorsionFree _ _
  haveI : Module.IsTorsionFree (R ⧸ p) (S ⧸ Q) := FaithfulSMul.to_isTorsionFree _ _
  haveI : Algebra.IsAlgebraic (R ⧸ p) (S ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let f : (S ⧸ Q) →ₐ[R ⧸ p] M := IsAlgClosed.lift
  refine ⟨f.toRingHom.comp (Ideal.Quotient.mk Q), fun r => ?_⟩
  have h1 : Ideal.Quotient.mk Q (algebraMap R S r) =
      algebraMap (R ⧸ p) (S ⧸ Q) (Ideal.Quotient.mk p r) :=
    rfl
  rw [RingHom.comp_apply, h1]
  change f (algebraMap (R ⧸ p) (S ⧸ Q) _) = _
  rw [AlgHom.commutes]
  exact RingHom.kerLift_mk φ r

theorem artin_galois_exists_of_poly_lem_2 {R Ω M : Type*} [CommRing R] [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    [Field M] (ev : integralClosure R Ω →+* M) (q : Polynomial (integralClosure R Ω))
    (hq : IsUnit q.leadingCoeff) (t : M) (ht : (q.map ev).eval t = 0) :
    ∃ r, q.eval r = 0 ∧ ev r = t := by
  classical
  set h_eq_hyp_8906 := q.map (algebraMap (integralClosure R Ω) Ω) with h_mem_hyp_2082
  have h_step_hyp_47738 : h_eq_hyp_8906.Splits := IsAlgClosed.splits h_eq_hyp_8906
  obtain ⟨u, hu⟩ := hq
  have h_step_hyp_18768 : (Polynomial.C (↑u⁻¹ : integralClosure R Ω) * q).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← hu]
    exact u.inv_mul
  have hmem : ∀ r ∈ h_eq_hyp_8906.roots, r ∈ integralClosure R Ω := by
    intro r hr
    have hr0 : Polynomial.eval₂ (algebraMap (integralClosure R Ω) Ω) r (Polynomial.C (↑u⁻¹ : integralClosure R Ω) * q) = 0 := by
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      have : Polynomial.eval₂ (algebraMap (integralClosure R Ω) Ω) r q = 0 := by
        rw [← Polynomial.eval_map]; exact (Polynomial.mem_roots'.1 hr).2
      rw [this, mul_zero]
    have hint : IsIntegral (integralClosure R Ω) r := ⟨_, h_step_hyp_18768, hr0⟩
    exact (mem_integralClosure_iff R Ω).2 (isIntegral_trans (R := R) r hint)
  let matrixLinearDef_666 : Multiset (integralClosure R Ω) := h_eq_hyp_8906.roots.attach.map fun r => ⟨r.1, hmem r.1 r.2⟩
  have hrs : matrixLinearDef_666.map (algebraMap (integralClosure R Ω) Ω) = h_eq_hyp_8906.roots := by
    simp only [matrixLinearDef_666, Multiset.map_map]
    conv_rhs => rw [← Multiset.attach_map_val h_eq_hyp_8906.roots]
    rfl
  have hfac : q = Polynomial.C q.leadingCoeff * (matrixLinearDef_666.map fun s => Polynomial.X - Polynomial.C s).prod := by
    apply Polynomial.map_injective (algebraMap (integralClosure R Ω) Ω) Subtype.val_injective
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
    have hlc : algebraMap (integralClosure R Ω) Ω q.leadingCoeff = h_eq_hyp_8906.leadingCoeff := by
      rw [h_mem_hyp_2082, Polynomial.leadingCoeff_map_of_injective Subtype.val_injective]
    rw [hlc]
    conv_lhs => rw [← h_mem_hyp_2082, h_step_hyp_47738.eq_prod_roots]
    congr 2
    rw [← hrs, Multiset.map_map]
    congr 1
    funext s
    simp
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (q.map ev).eval t = ev q.leadingCoeff * (matrixLinearDef_666.map fun s => t - ev s).prod := by
    conv_lhs => rw [hfac]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl (fun s _ => by simp)
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12] at ht
  have coeff_ne_zero_of_val_lem : ev q.leadingCoeff ≠ 0 := by
    rw [← hu]; exact (u.isUnit.map ev).ne_zero
  have mvpoly_poly_tot_deg_le_lem_206 : (matrixLinearDef_666.map fun s => t - ev s).prod = 0 := (mul_eq_zero.1 ht).resolve_left coeff_ne_zero_of_val_lem
  obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 mvpoly_poly_tot_deg_le_lem_206)
  refine ⟨y, ?_, (sub_eq_zero.1 hy0).symm⟩
  have hyr : algebraMap (integralClosure R Ω) Ω y ∈ h_eq_hyp_8906.roots := by
    rw [← hrs]; exact Multiset.mem_map_of_mem _ hy
  have h2 := (Polynomial.mem_roots'.1 hyr).2
  rw [h_mem_hyp_2082, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_hom] at h2
  exact Subtype.val_injective (by simpa using h2)

section CoreArithmeticNs466
variable {n : ℕ} {A : Type*} [CommRing A]

noncomputable def threeSiteGhzOrWittVar (j : Fin n) (g : Fin n → A) (m : MvPolynomial (Fin n) ℤ) : Polynomial A :=
  aeval (fun i => if i = j then Polynomial.X else Polynomial.C (g i)) m

theorem artin_galois_eq_of_mvpoly_poly_lem_138 {B : Type*} [CommRing B] (j : Fin n) (g : Fin n → A)
    (m : MvPolynomial (Fin n) ℤ) (ψ : A →+* B) (t : B) :
    ((threeSiteGhzOrWittVar j g m).map ψ).eval t = aeval (fun i => if i = j then t else ψ (g i)) m := by
  rw [Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom]
  have key := DFunLike.congr_fun (MvPolynomial.comp_aeval
    (f := fun i => if i = j then Polynomial.X else Polynomial.C (g i))
    (Polynomial.eval₂RingHom ψ t).toIntAlgHom) m
  rw [AlgHom.comp_apply] at key
  change (Polynomial.eval₂RingHom ψ t).toIntAlgHom (threeSiteGhzOrWittVar j g m) = _
  unfold threeSiteGhzOrWittVar
  refine key.trans (congrArg (fun f => (aeval f) m) (funext fun i => ?_))
  split_ifs <;> simp

theorem artin_galois_eq_of_mvpoly_poly_lem_212 (j : Fin n) (g : Fin n → A) (m : MvPolynomial (Fin n) ℤ) (t : A) :
    (threeSiteGhzOrWittVar j g m).eval t = aeval (Function.update g j t) m := by
  have h := artin_galois_eq_of_mvpoly_poly_lem_138 j g m (RingHom.id A) t
  rw [Polynomial.map_id] at h
  rw [h]
  refine congrArg (fun f => (aeval f) m) (funext fun i => ?_)
  by_cases hi : i = j <;> simp [hi]

theorem poly_eq_lem_90 (j : Fin n) (g : Fin n → A) (d : Fin n →₀ ℕ) :
    ∃ a : A, aeval (fun i => if i = j then Polynomial.X else Polynomial.C (g i))
      (monomial d (1 : ℤ)) = Polynomial.C a * Polynomial.X ^ (d j) := by
  refine Finsupp.induction d ⟨1, by simp⟩ ?_
  intro i k d _ _ ih
  obtain ⟨a, ha⟩ := ih
  rw [← one_mul (1 : ℤ), ← monomial_mul, map_mul, ha, aeval_monomial]
  by_cases hij : i = j
  · subst hij
    refine ⟨a, ?_⟩
    simp [pow_add]
    ring
  · refine ⟨g i ^ k * a, ?_⟩
    simp [hij, Finsupp.single_eq_of_ne, Ne.symm hij]
    ring

theorem artin_galois_eq_lem_3350 (j : Fin n) (D : ℕ) (d : Fin n →₀ ℕ) (hj : D ≤ d j)
    (hs : (d.sum fun _ e => e) ≤ D) : d = Finsupp.single j D := by
  classical
  have hsum : (d.sum fun _ e => e) = ∑ i, d i := by
    rw [← Finsupp.degree_eq_sum]; rfl
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hs
  have h0 : ∑ i ∈ Finset.univ.erase j, d i = 0 := by omega
  rw [Finset.sum_eq_zero_iff] at h0
  ext i
  by_cases hi : i = j
  · subst hi; simp; omega
  · simp only [Finsupp.single_apply, Ne.symm hi, if_false]
    exact h0 i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)

theorem tot_deg_le_of_mvpoly_poly_lem_42 (j : Fin n) (m : MvPolynomial (Fin n) ℤ) (d : Fin n →₀ ℕ)
    (hd : d ∈ m.support) : d j ≤ m.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree hd)
  have hsum : (d.sum fun _ e => e) = ∑ i, d i := by
    rw [← Finsupp.degree_eq_sum]; rfl
  rw [hsum]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)

theorem witt_coeff_le_lem_6 (j : Fin n) (g : Fin n → A) (m : MvPolynomial (Fin n) ℤ) :
    (threeSiteGhzOrWittVar j g m).coeff m.totalDegree =
      ((m.coeff (Finsupp.single j m.totalDegree) : ℤ) : A) ∧
    ∀ k, m.totalDegree < k → (threeSiteGhzOrWittVar j g m).coeff k = 0 := by
  classical
  choose a ha using poly_eq_lem_90 j g (A := A)
  have hsum : threeSiteGhzOrWittVar j g m = ∑ d ∈ m.support,
      (m.coeff d) • (Polynomial.C (a d) * Polynomial.X ^ (d j)) := by
    unfold threeSiteGhzOrWittVar
    conv_lhs => rw [m.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← ha d, ← map_zsmul, smul_monomial, smul_eq_mul, mul_one]
  have matrix_linear_le_lem_796 : a (Finsupp.single j m.totalDegree) = 1 := by
    have h := ha (Finsupp.single j m.totalDegree)
    rw [aeval_monomial, Finsupp.prod_single_index (by simp)] at h
    simp only [if_true, map_one, one_mul, Finsupp.single_eq_same] at h
    have h2 := congrArg (fun p => Polynomial.coeff p m.totalDegree) h
    simpa using h2.symm
  constructor
  · rw [hsum, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single (Finsupp.single j m.totalDegree)]
    · rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow, Finsupp.single_eq_same, if_pos rfl,
        matrix_linear_le_lem_796, zsmul_eq_mul, mul_one]
    · intro d hd coeff_ne_zero_of_val_lem
      rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · exact absurd (artin_galois_eq_lem_3350 j _ d h.le (le_totalDegree hd)) coeff_ne_zero_of_val_lem
      · exact smul_zero _
    · intro h
      simp [MvPolynomial.notMem_support_iff.1 h]
  · intro k hk
    rw [hsum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow, if_neg, smul_zero]
    have := tot_deg_le_of_mvpoly_poly_lem_42 j m d hd
    omega

end CoreArithmeticNs466

section Integral

theorem artin_galois_eq_of_mvpoly_poly_lem_394 {B : Type*} [CommRing B] (f g : Fin 10 → B) (p : MvPolynomial (Fin 10) ℤ)
    (h : ∀ i ∈ p.vars, f i = g i) : aeval f p = aeval g p := by
  rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
  exact eval₂Hom_congr' rfl (fun i hi _ => h i hi) rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (g : Fin 10 → A)
    (p : MvPolynomial (Fin 10) ℤ) : φ (aeval g p) = aeval (fun i => φ (g i)) p := by
  have key := DFunLike.congr_fun (MvPolynomial.comp_aeval (f := g) φ.toIntAlgHom) p
  rw [AlgHom.comp_apply] at key
  exact key

theorem artin_galois_lt_of_mvpoly_poly_lem_8 {j i : Fin 10} {p : MvPolynomial (Fin 10) ℤ} (core_arithmetic_eq_lem_15176 : p.vars ⊆ AbelianHeightsNs446.E.IsPolynomialRingsLePred j)
    (hi : i ∈ p.vars) (coeff_ne_zero_of_val_lem : i ≠ j) : i.val < j.val := by
  have h := core_arithmetic_eq_lem_15176 hi
  simp only [AbelianHeightsNs446.E.IsPolynomialRingsLePred, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact lt_of_le_of_ne (Fin.le_iff_val_le_val.1 h) (fun e => coeff_ne_zero_of_val_lem (Fin.ext e))

theorem artin_galois_prop_lem_468 {Q A : Type*} [CommRing Q] [Algebra ℚ Q] [CommRing A] [Algebra Q A]
    (c : ℤ) (hc : c ≠ 0) : IsUnit ((c : A)) := by
  have h : ((c : ℚ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc
  have e : (c : A) = algebraMap Q A (algebraMap ℚ Q (c : ℚ)) := by
    rw [map_intCast, map_intCast]
  rw [e]
  exact ((isUnit_iff_ne_zero.2 h).map _).map _

theorem artin_galois_le_of_mvpoly_poly_lem {j i : Fin 10} {p : MvPolynomial (Fin 10) ℤ} (core_arithmetic_eq_lem_15176 : p.vars ⊆ AbelianHeightsNs446.E.IsPolynomialRingsLePred j)
    (hi : i ∈ p.vars) : i.val ≤ j.val := by
  have h := core_arithmetic_eq_lem_15176 hi
  simp only [AbelianHeightsNs446.E.IsPolynomialRingsLePred, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact Fin.le_iff_val_le_val.1 h

theorem nat_deg_tot_deg_eq_of_mvpoly_poly_lem_2 {A : Type*} [CommRing A] [Nontrivial A] (j : Fin 10) (g : Fin 10 → A)
    (m : MvPolynomial (Fin 10) ℤ) (hunit : ∀ c : ℤ, c ≠ 0 → IsUnit (c : A)) (hL : AbelianHeightsNs446.E.CombinatoricsGraphNs888 j m) :
    (threeSiteGhzOrWittVar j g m).natDegree = m.totalDegree ∧ IsUnit (threeSiteGhzOrWittVar j g m).leadingCoeff := by
  obtain ⟨⟨-, hc⟩, -⟩ := hL
  obtain ⟨h_step_hyp_41072, h_step_hyp_25804⟩ := witt_coeff_le_lem_6 j g m
  have hu := hunit _ hc
  have log_height_abs_le_lem : (threeSiteGhzOrWittVar j g m).natDegree = m.totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.2 h_step_hyp_25804) (h_step_hyp_41072 ▸ hu.ne_zero)
  refine ⟨log_height_abs_le_lem, ?_⟩
  rw [Polynomial.leadingCoeff, log_height_abs_le_lem, h_step_hyp_41072]
  exact hu

theorem nat_deg_tot_deg_eq_of_mvpoly_poly_lem {A : Type*} [CommRing A] [Nontrivial A] [Algebra ℚ A] (j : Fin 10) (g : Fin 10 → A)
    (m : MvPolynomial (Fin 10) ℤ) (hL : AbelianHeightsNs446.E.CombinatoricsGraphNs888 j m) :
    (threeSiteGhzOrWittVar j g m).natDegree = m.totalDegree ∧ IsUnit (threeSiteGhzOrWittVar j g m).leadingCoeff := by
  obtain ⟨⟨-, hc⟩, -⟩ := hL
  obtain ⟨h_step_hyp_41072, h_step_hyp_25804⟩ := witt_coeff_le_lem_6 j g m
  have hu : IsUnit ((m.coeff (Finsupp.single j m.totalDegree) : ℤ) : A) :=
    artin_galois_prop_lem_468 (Q := ℚ) _ hc
  have log_height_abs_le_lem : (threeSiteGhzOrWittVar j g m).natDegree = m.totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.2 h_step_hyp_25804) (h_step_hyp_41072 ▸ hu.ne_zero)
  refine ⟨log_height_abs_le_lem, ?_⟩
  rw [Polynomial.leadingCoeff, log_height_abs_le_lem, h_step_hyp_41072]
  exact hu

theorem artin_galois_prop_of_poly_lem_4 {B A : Type*} [CommRing B] [CommRing A] [Algebra B A] (q : Polynomial B)
    (hq : IsUnit q.leadingCoeff) (x : A) (hx : (q.map (algebraMap B A)).eval x = 0) :
    IsIntegral B x := by
  obtain ⟨u, hu⟩ := hq
  have h_step_hyp_18768 : (Polynomial.C (↑u⁻¹ : B) * q).Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  exact ⟨_, h_step_hyp_18768, by rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← Polynomial.eval_map, hx, mul_zero]⟩

theorem artin_galois_prop_of_mvpoly_poly_lem_328 {MvpolyPolyStruct378 : Type*} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : ∀ j : Fin 10, z ≤ j.val → AbelianHeightsNs446.E.CombinatoricsGraphNs888 j (m j))
    (h0 : ∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) :
    ∀ i, IsIntegral (AbelianHeightsNs446.E.polynomialRingsDef_806 z η) (η i) := by
  classical
  suffices H : ∀ k : ℕ, ∀ i : Fin 10, i.val < k → IsIntegral (AbelianHeightsNs446.E.polynomialRingsDef_806 z η) (η i) from
    fun i => H _ i (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact ih i h
    by_cases hz : i.val < z
    · have hm : η i ∈ AbelianHeightsNs446.E.polynomialRingsDef_806 z η := Algebra.subset_adjoin ⟨i, hz, rfl⟩
      exact isIntegral_algebraMap (x := (⟨η i, hm⟩ : AbelianHeightsNs446.E.polynomialRingsDef_806 z η))
    · let A := integralClosure (AbelianHeightsNs446.E.polynomialRingsDef_806 z η) MvpolyPolyStruct378
      let g : Fin 10 → A := fun i' => if h' : i'.val < k then
        ⟨η i', (mem_integralClosure_iff _ MvpolyPolyStruct378).2 (ih i' h')⟩ else 0
      have h_eq_hyp_4546 := hL i (by omega)
      obtain ⟨-, hlc⟩ := nat_deg_tot_deg_eq_of_mvpoly_poly_lem i g (m i) h_eq_hyp_4546
      have witt_subspace_prop_of_mvpoly_poly_lem_138 : ((threeSiteGhzOrWittVar i g (m i)).map (algebraMap A MvpolyPolyStruct378)).eval (η i) = 0 := by
        rw [artin_galois_eq_of_mvpoly_poly_lem_138, ← h0 i (by omega)]
        apply artin_galois_eq_of_mvpoly_poly_lem_394
        intro i' hi'
        by_cases e : i' = i
        · simp [e]
        · have hlt : i'.val < k := h ▸ artin_galois_lt_of_mvpoly_poly_lem_8 h_eq_hyp_4546.1.1 hi' e
          simp [e, g, hlt]
      exact isIntegral_trans (R := AbelianHeightsNs446.E.polynomialRingsDef_806 z η) _ (artin_galois_prop_of_poly_lem_4 _ hlc _ witt_subspace_prop_of_mvpoly_poly_lem_138)

end Integral

section Degree

open IntermediateField in
theorem finrank_le_of_mvpoly_poly_lem_8 {MvpolyPolyStruct378 : Type*} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (z δ : ℕ) (hδ : 1 ≤ δ)
    (η : Fin 10 → MvpolyPolyStruct378) (m : Fin 10 → MvPolynomial (Fin 10) ℤ)
    (htop : IntermediateField.adjoin ℚ (Set.range η) = ⊤)
    (hL : ∀ j : Fin 10, z ≤ j.val → AbelianHeightsNs446.E.CombinatoricsGraphNs888 j (m j))
    (hD : ∀ j : Fin 10, z ≤ j.val → (m j).totalDegree ≤ δ)
    (h0 : ∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) :
    FiniteDimensional (AbelianHeightsNs446.E.polynomialRingsDef_314 z η) MvpolyPolyStruct378 ∧ Module.finrank (AbelianHeightsNs446.E.polynomialRingsDef_314 z η) MvpolyPolyStruct378 ≤ δ ^ 10 := by
  classical
  let F : ℕ → IntermediateField ℚ MvpolyPolyStruct378 := fun k => adjoin ℚ (η '' {i : Fin 10 | i.val < k})
  have hmono : ∀ a b, a ≤ b → F a ≤ F b := fun a b hab =>
    adjoin.mono ℚ _ _ (Set.image_mono fun i (hi : i.val < a) => (lt_of_lt_of_le hi hab : i.val < b))
  have hz : AbelianHeightsNs446.E.polynomialRingsDef_314 z η = F z := rfl
  have step : ∀ k, z ≤ k → (hk : k < 10) →
      0 < relfinrank (F k) (F (k + 1)) ∧ relfinrank (F k) (F (k + 1)) ≤ δ := by
    intro k matrix_linear_eq_lem_8390 hk
    let j : Fin 10 := ⟨k, hk⟩
    have hle : F k ≤ adjoin ℚ (η '' {i : Fin 10 | i.val < k + 1}) := hmono k (k + 1) (Nat.le_succ k)
    have schemes_curves_eq_lem_3492 : extendScalars hle = adjoin (F k) {η j} := by
      rw [extendScalars_adjoin]
      refine le_antisymm ?_ (adjoin.mono _ _ _ (Set.singleton_subset_iff.2 ⟨j, Nat.lt_succ_self k, rfl⟩))
      rw [adjoin_le_iff]
      rintro _ ⟨i, hi, rfl⟩
      by_cases e : i = j
      · rw [e]; exact subset_adjoin _ _ (Set.mem_singleton _)
      · have hik : i.val < k := by
          have : i.val ≠ k := fun h => e (Fin.ext h)
          simp only [Set.mem_ofPred_eq] at hi
          omega
        have hm : η i ∈ F k := subset_adjoin ℚ _ ⟨i, hik, rfl⟩
        exact (adjoin (F k) {η j}).algebraMap_mem (⟨η i, hm⟩ : F k)
    let g : Fin 10 → F k := fun i => if h : i.val < k then ⟨η i, subset_adjoin ℚ _ ⟨i, h, rfl⟩⟩ else 0
    have h_step_hyp_10350 := hL j matrix_linear_eq_lem_8390
    obtain ⟨log_height_abs_le_lem, hlc⟩ := nat_deg_tot_deg_eq_of_mvpoly_poly_lem j g (m j) h_step_hyp_10350
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : ((threeSiteGhzOrWittVar j g (m j)).map (algebraMap (F k) MvpolyPolyStruct378)).eval (η j) = 0 := by
      rw [artin_galois_eq_of_mvpoly_poly_lem_138, ← h0 j matrix_linear_eq_lem_8390]
      apply artin_galois_eq_of_mvpoly_poly_lem_394
      intro i' hi' 
      by_cases e : i' = j
      · simp [e]
      · have hlt : i'.val < k := artin_galois_lt_of_mvpoly_poly_lem_8 h_step_hyp_10350.1.1 hi' e
        simp [e, g, hlt]
    have hint : IsIntegral (F k) (η j) := artin_galois_prop_of_poly_lem_4 _ hlc _ witt_subspace_prop_of_mvpoly_poly_lem_138
    have hpne : threeSiteGhzOrWittVar j g (m j) ≠ 0 := fun h => by
      rw [h, Polynomial.leadingCoeff_zero] at hlc; exact not_isUnit_zero hlc
    have hfr : relfinrank (F k) (F (k + 1)) = (minpoly (F k) (η j)).natDegree := by
      rw [relfinrank_eq_finrank_of_le hle, schemes_curves_eq_lem_3492, adjoin.finrank hint]
    rw [hfr]
    refine ⟨minpoly.natDegree_pos hint, ?_⟩
    have IsPolyCoeffNatDegLePred6 := minpoly.degree_le_of_ne_zero (F k) (η j) hpne (by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact witt_subspace_prop_of_mvpoly_poly_lem_138)
    have := Polynomial.natDegree_le_natDegree IsPolyCoeffNatDegLePred6
    rw [log_height_abs_le_lem] at this
    exact this.trans (hD j matrix_linear_eq_lem_8390)
  have hind : ∀ k, z ≤ k → k ≤ 10 →
      0 < relfinrank (F z) (F k) ∧ relfinrank (F z) (F k) ≤ δ ^ (k - z) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rw [relfinrank_self]; simp
    | succ k matrix_linear_eq_lem_8390 ih =>
      intro h_le_hyp_6414
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨h3, h4⟩ := step k matrix_linear_eq_lem_8390 (by omega)
      rw [← relfinrank_mul_relfinrank (hmono z k matrix_linear_eq_lem_8390) (hmono k (k + 1) (Nat.le_succ k))]
      refine ⟨Nat.mul_pos h1 h3, ?_⟩
      rw [show k + 1 - z = (k - z) + 1 by omega, pow_succ]
      exact Nat.mul_le_mul h2 h4
  by_cases h_le_hyp_8876 : z ≤ 10
  · obtain ⟨h1, h2⟩ := hind 10 h_le_hyp_8876 le_rfl
    have h_step_hyp_35516 : F 10 = ⊤ := by
      rw [← htop]
      show adjoin ℚ _ = adjoin ℚ _
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h⟩⟩
    rw [h_step_hyp_35516, relfinrank_top_right, ← hz] at h1 h2
    exact ⟨Module.finite_of_finrank_pos h1, h2.trans (Nat.pow_le_pow_right hδ (by omega))⟩
  · have log_height_finrank_log_le_lem_8 : AbelianHeightsNs446.E.polynomialRingsDef_314 z η = ⊤ := by
      rw [← htop]
      show adjoin ℚ _ = adjoin ℚ _
      congr 1
      ext x
      simp only [Set.mem_image, AbelianHeightsNs446.E.IsAbsLtPred4, Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, by omega, h⟩⟩
    rw [log_height_finrank_log_le_lem_8]
    have h1 : Module.finrank (⊤ : IntermediateField ℚ MvpolyPolyStruct378) MvpolyPolyStruct378 = 1 := IntermediateField.finrank_top
    exact ⟨Module.finite_of_finrank_pos (by rw [h1]; norm_num), by rw [h1]; exact Nat.one_le_pow _ _ hδ⟩

end Degree

section Construction

theorem artin_galois_prop_of_mvpoly_poly_lem_184 {R Ω M : Type*} [CommRing R] [Field Ω] [IsAlgClosed Ω] [Algebra R Ω] [Field M]
    (ev : integralClosure R Ω →+* M)
    (hunit : ∀ c : ℤ, c ≠ 0 → IsUnit ((c : integralClosure R Ω)))
    (z : ℕ) (base : Fin 10 → integralClosure R Ω) (h_step_hyp_30534 : Fin 10 → M)
    (hbase : ∀ i : Fin 10, i.val < z → ev (base i) = h_step_hyp_30534 i)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : ∀ j : Fin 10, z ≤ j.val → AbelianHeightsNs446.E.CombinatoricsGraphNs888 j (m j))
    (witt_subspace_eq_zero_lem_174 : ∀ j : Fin 10, z ≤ j.val → aeval h_step_hyp_30534 (m j) = 0) :
    ∃ η : Fin 10 → integralClosure R Ω, (∀ i : Fin 10, i.val < z → η i = base i) ∧
      (∀ i, ev (η i) = h_step_hyp_30534 i) ∧ (∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) := by
  classical
  suffices H : ∀ k, k ≤ 10 → ∃ η : Fin 10 → integralClosure R Ω,
      (∀ i : Fin 10, i.val < z → η i = base i) ∧ (∀ i : Fin 10, i.val < k → ev (η i) = h_step_hyp_30534 i) ∧
      (∀ j : Fin 10, z ≤ j.val → j.val < k → aeval η (m j) = 0) by
    obtain ⟨η, h1, h2, h3⟩ := H 10 le_rfl
    exact ⟨η, h1, fun i => h2 i i.isLt, fun j hj => h3 j hj j.isLt⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨base, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨η, h1, h2, h3⟩ := ih (by omega)
    let j : Fin 10 := ⟨k, by omega⟩
    by_cases h_step_hyp_56120 : k < z
    · refine ⟨η, h1, fun i hi => ?_, fun j' hz hj' => h3 j' hz (by omega)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact h2 i h
      · rw [h1 i (by omega)]; exact hbase i (by omega)
    · have matrix_linear_eq_lem_8390 : z ≤ k := by omega
      have h_step_hyp_10350 := hL j matrix_linear_eq_lem_8390
      obtain ⟨-, hlc⟩ := nat_deg_tot_deg_eq_of_mvpoly_poly_lem_2  j η (m j) hunit h_step_hyp_10350
      have ht : ((threeSiteGhzOrWittVar j η (m j)).map ev).eval (h_step_hyp_30534 j) = 0 := by
        rw [artin_galois_eq_of_mvpoly_poly_lem_138, ← witt_subspace_eq_zero_lem_174    j matrix_linear_eq_lem_8390]
        apply artin_galois_eq_of_mvpoly_poly_lem_394
        intro i hi
        by_cases e : i = j
        · simp [e]
        · have hlt : i.val < k    := artin_galois_lt_of_mvpoly_poly_lem_8 h_step_hyp_10350.1.1 hi e
          simp [e, h2 i hlt]
      obtain ⟨r, hr, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := artin_galois_exists_of_poly_lem_2 ev _ hlc _ ht
      refine ⟨Function.update     η j r, fun i hi => ?_, fun i hi => ?_, fun j' hz hj' => ?_⟩
      · have coeff_ne_zero_of_val_lem : i ≠ j := fun e => h_step_hyp_56120 (by rw [e] at hi; exact hi)
        rw [Function.update_of_ne coeff_ne_zero_of_val_lem]; exact h1 i hi
      · by_cases e : i = j
        · rw [e, Function.update_self]; exact matrix_linear_eq_of_mvpoly_poly_lem_12
        · rw [Function.update_of_ne e]
          have : i.val ≠ k :=     fun h => e (Fin.ext h)
          exact h2 i (by omega)
      · by_cases e : j' = j
        · rw [e, ← artin_galois_eq_of_mvpoly_poly_lem_212];      exact hr
        · have h_lt_hyp_1608 : j'.val < k := by
            have : j'.val ≠ k     := fun h => e (Fin.ext h)
            omega
          rw [artin_galois_eq_of_mvpoly_poly_lem_394             (Function.update η j r) η (m j') (fun i hi => Function.update_of_ne
            (fun e' => by
              have := artin_galois_le_of_mvpoly_poly_lem     (hL j' hz).1.1 hi
              rw [e'] at this
              exact absurd this   (by simp [j]; omega)) _ _)]
          exact h3 j' hz h_lt_hyp_1608

end Construction

section WittSubspaceWeightNs6

theorem artin_galois_eq_lem_2040 {Ω : Type*} [Field Ω] [Algebra ℚ Ω] {ι : Type*} (f : ι → Ω) :
    IntermediateField.adjoin ℚ (Set.range (fun i => (⟨f i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ :
      IntermediateField.adjoin ℚ (Set.range f)))) = ⊤ := by
  set E := IntermediateField.adjoin ℚ (Set.range f)
  set T := IntermediateField.adjoin ℚ (Set.range (fun i => (⟨f i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : E)))
  have hle : E ≤ T.map (algebraMap E Ω).toRatAlgHom := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨f i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩,
      IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩, rfl⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, hy, hyx⟩ := hle x.2
  have : y = x := Subtype.val_injective hyx
  rw [← this]; exact hy

theorem artin_galois_eq_lem_5140 : AbelianHeightsNs446.E.MvpolyPolyStruct374 := by
  intro F _ _ x z δ ξ lam mu m hδ hS
  classical
  obtain ⟨-, -, -, h_eq_hyp_688, hm0⟩ := hS
  let σ := {i : Fin 10 // i.val < z}
  let MatrixLinearNs1918 := MvPolynomial σ ℚ
  let Ω := AlgebraicClosure (FractionRing MatrixLinearNs1918)
  let CoreArithmeticNs2796 := AlgebraicClosure F
  let S := integralClosure MatrixLinearNs1918 Ω
  have h_inj_hyp_24 : Function.Injective (algebraMap MatrixLinearNs1918 Ω) := by
    rw [IsScalarTower.algebraMap_eq MatrixLinearNs1918 (FractionRing MatrixLinearNs1918) Ω]
    exact (algebraMap (FractionRing MatrixLinearNs1918) Ω).injective.comp (IsFractionRing.injective MatrixLinearNs1918 (FractionRing MatrixLinearNs1918))
  have hinj : Function.Injective (algebraMap MatrixLinearNs1918 S) := fun a b h => h_inj_hyp_24 (congrArg Subtype.val h)
  let schemesCurvesDef_408 : MatrixLinearNs1918 →+* CoreArithmeticNs2796 := (MvPolynomial.aeval (fun i : σ => algebraMap F CoreArithmeticNs2796 (ξ i.1))).toRingHom
  obtain ⟨ev, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := artin_galois_eq_of_inj_lem_16 hinj schemesCurvesDef_408
  let base : Fin 10 → S := fun i => if h : i.val < z then algebraMap MatrixLinearNs1918 S (X ⟨i, h⟩) else 0
  have hunit : ∀ c : ℤ, c ≠ 0 → IsUnit (c : S) := fun c hc => by
    have := (artin_galois_prop_lem_468 (Q := ℚ) (A := MatrixLinearNs1918) c hc).map (algebraMap MatrixLinearNs1918 S)
    rwa [map_intCast] at this
  have hbase : ∀ i : Fin 10, i.val < z → ev (base i) = algebraMap F CoreArithmeticNs2796 (ξ i) := by
    intro i hi
    simp only [base, dif_pos hi, matrix_linear_eq_of_mvpoly_poly_lem_12, schemesCurvesDef_408, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact MvPolynomial.aeval_X (R := ℚ) _ _
  have witt_subspace_eq_zero_lem_174 : ∀ j : Fin 10, z ≤ j.val → aeval (fun i => algebraMap F CoreArithmeticNs2796 (ξ i)) (m j) = 0 := by
    intro j hj
    have h := polynomial_rings_eq_of_mvpoly_poly_lem_142 (algebraMap F CoreArithmeticNs2796) ξ (m j)
    rw [(hm0 j hj).1, map_zero] at h
    exact h.symm
  obtain ⟨η, h_le_hyp_6070, h_step_hyp_33804, h_lt_hyp_828⟩ := artin_galois_prop_of_mvpoly_poly_lem_184 ev hunit z base _ hbase m (fun j hj => (h_eq_hyp_688 j hj).1) witt_subspace_eq_zero_lem_174
  let h_step_hyp_13200 : Fin 10 → Ω := fun i => (η i : Ω)
  let E := IntermediateField.adjoin ℚ (Set.range h_step_hyp_13200)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  let η' : Fin 10 → E := fun i => ⟨h_step_hyp_13200 i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  refine ⟨E, inferInstance, inferInstance, η', ?_⟩
  have hm' : ∀ j : Fin 10, z ≤ j.val → aeval η' (m j) = 0 := by
    intro j hj
    apply (algebraMap E Ω).injective
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_142, map_zero]
    have h2 := polynomial_rings_eq_of_mvpoly_poly_lem_142 (algebraMap S Ω) η (m j)
    rw [h_lt_hyp_828 j hj, map_zero] at h2
    exact h2.symm
  have htop : IntermediateField.adjoin ℚ (Set.range η') = ⊤ := artin_galois_eq_lem_2040 h_step_hyp_13200
  have hind : AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η' i.1) := by
    apply AlgebraicIndependent.of_comp (algebraMap E Ω).toRatAlgHom
    have e : ((algebraMap E Ω).toRatAlgHom ∘ fun i : σ => η' i.1) = (algebraMap MatrixLinearNs1918 Ω).toRatAlgHom ∘ MvPolynomial.X := by
      funext i
      simp only [Function.comp_apply, η', h_step_hyp_13200, h_le_hyp_6070 i.1 i.2, base, dif_pos i.2]
      rfl
    rw [e]
    exact (MvPolynomial.algebraicIndependent_X σ ℚ).map' h_inj_hyp_24
  obtain ⟨hfin, hrank⟩ := finrank_le_of_mvpoly_poly_lem_8 z δ (by omega) η' m htop (fun j hj => (h_eq_hyp_688 j hj).1)
    (fun j hj => (h_eq_hyp_688 j hj).2.1) hm'
  refine ⟨htop, hind, artin_galois_prop_of_mvpoly_poly_lem_328 z η' m (fun j hj => (h_eq_hyp_688 j hj).1) hm', hm', hfin, hrank, ?_⟩
  intro G hG
  let ψ : MvPolynomial (Fin 10) ℚ →+* S := eval₂Hom ((algebraMap MatrixLinearNs1918 S).comp MvPolynomial.C) η
  have h1 : (algebraMap S Ω).comp ψ = (algebraMap E Ω).comp (aeval η').toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (Subsingleton.elim (((algebraMap S Ω).comp ψ).comp C)
        (((algebraMap E Ω).comp (aeval η').toRingHom).comp C)) r
    · intro i
      simp [ψ, η', h_step_hyp_13200]
  have h2 : ev.comp ψ = (algebraMap F CoreArithmeticNs2796).comp (aeval ξ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (Subsingleton.elim ((ev.comp ψ).comp C)
        (((algebraMap F CoreArithmeticNs2796).comp (aeval ξ).toRingHom).comp C)) r
    · intro i
      simp [ψ, h_step_hyp_33804]
  have hψ : ψ G = 0 := by
    apply (Subtype.val_injective : Function.Injective (algebraMap S Ω))
    have := RingHom.congr_fun h1 G
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    change algebraMap S Ω (ψ G) = algebraMap S Ω 0
    rw [this, hG, map_zero, map_zero]
  have := RingHom.congr_fun h2 G
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hψ, map_zero] at this
  exact (algebraMap F CoreArithmeticNs2796).injective (by rw [← this, map_zero])

end WittSubspaceWeightNs6

section CoreArithmeticNs502

variable {MvpolyPolyStruct378 : Type*} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378]

omit [CharZero MvpolyPolyStruct378] in
theorem polynomial_rings_lt_lem_206 (η : Fin 10 → MvpolyPolyStruct378) (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    aeval η (AbelianHeightsNs446.E.IsMvpolyPolyLtPred6 j c i) = if i < j then η i - (c i : MvpolyPolyStruct378) * η j else η i := by
  unfold AbelianHeightsNs446.E.IsMvpolyPolyLtPred6
  split_ifs <;> simp

omit [CharZero MvpolyPolyStruct378] in
theorem artin_galois_eq_lem_10502 (η : Fin 10 → MvpolyPolyStruct378) (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    aeval (fun k => aeval η (AbelianHeightsNs446.E.IsMvpolyPolyLtPred6 j c k)) (AbelianHeightsNs446.E.wittSubspaceDef_454 j c i) = η i := by
  unfold AbelianHeightsNs446.E.wittSubspaceDef_454
  split_ifs with h
  · simp only [map_add, map_mul, aeval_X, aeval_C, polynomial_rings_lt_lem_206, if_pos h, lt_irrefl, if_false]
    simp
  · simp [polynomial_rings_lt_lem_206, h]

theorem artin_galois_eq_lem_3556 (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378) (j : Fin 10) (c : Fin 10 → ℕ) (hj : j.val < z) :
    AbelianHeightsNs446.E.polynomialRingsDef_806 z (fun i => aeval η (AbelianHeightsNs446.E.IsMvpolyPolyLtPred6 j c i)) = AbelianHeightsNs446.E.polynomialRingsDef_806 z η := by
  have hjm : η j ∈ AbelianHeightsNs446.E.polynomialRingsDef_806 z η := Algebra.subset_adjoin ⟨j, hj, rfl⟩
  apply le_antisymm
  · rw [AbelianHeightsNs446.E.polynomialRingsDef_806, Algebra.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    have core_arithmetic_eq_of_has_deriv_lem : η i ∈ AbelianHeightsNs446.E.polynomialRingsDef_806 z η := Algebra.subset_adjoin ⟨i, hi, rfl⟩
    simp only [polynomial_rings_lt_lem_206]
    split_ifs
    · exact sub_mem core_arithmetic_eq_of_has_deriv_lem (mul_mem (natCast_mem _ _) hjm)
    · exact core_arithmetic_eq_of_has_deriv_lem
  · rw [AbelianHeightsNs446.E.polynomialRingsDef_806, Algebra.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    set η' := fun i => aeval η (AbelianHeightsNs446.E.IsMvpolyPolyLtPred6 j c i)
    have h' : ∀ k : Fin 10, k.val < z → η' k ∈ AbelianHeightsNs446.E.polynomialRingsDef_806 z η' := fun k hk =>
      Algebra.subset_adjoin ⟨k, hk, rfl⟩
    have e : η i = if i < j then η' i + (c i : MvpolyPolyStruct378) * η' j else η' i := by
      simp only [η', polynomial_rings_lt_lem_206, lt_irrefl, if_false]
      split_ifs <;> ring
    show η i ∈ AbelianHeightsNs446.E.polynomialRingsDef_806 z η'
    rw [e]
    split_ifs
    · exact add_mem (h' i hi) (mul_mem (natCast_mem _ _) (h' j hj))
    · exact h' i hi

theorem artin_galois_eq_lem_6202 (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378) (j : Fin 10) (c : Fin 10 → ℕ) (hj : j.val < z) :
    AbelianHeightsNs446.E.polynomialRingsDef_314 z (fun i => aeval η (AbelianHeightsNs446.E.IsMvpolyPolyLtPred6 j c i)) = AbelianHeightsNs446.E.polynomialRingsDef_314 z η := by
  have hjm : η j ∈ AbelianHeightsNs446.E.polynomialRingsDef_314 z η := IntermediateField.subset_adjoin ℚ _ ⟨j, hj, rfl⟩
  apply le_antisymm
  · rw [AbelianHeightsNs446.E.polynomialRingsDef_314, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    have core_arithmetic_eq_of_has_deriv_lem : η i ∈ AbelianHeightsNs446.E.polynomialRingsDef_314 z η := IntermediateField.subset_adjoin ℚ _ ⟨i, hi, rfl⟩
    simp only [polynomial_rings_lt_lem_206]
    split_ifs
    · exact sub_mem core_arithmetic_eq_of_has_deriv_lem (mul_mem (natCast_mem _ _) hjm)
    · exact core_arithmetic_eq_of_has_deriv_lem
  · rw [AbelianHeightsNs446.E.polynomialRingsDef_314, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    set η' := fun i => aeval η (AbelianHeightsNs446.E.IsMvpolyPolyLtPred6 j c i)
    have h' : ∀ k : Fin 10, k.val < z → η' k ∈ AbelianHeightsNs446.E.polynomialRingsDef_314 z η' := fun k hk =>
      IntermediateField.subset_adjoin ℚ _ ⟨k, hk, rfl⟩
    have e : η i = if i < j then η' i + (c i : MvpolyPolyStruct378) * η' j else η' i := by
      simp only [η', polynomial_rings_lt_lem_206, lt_irrefl, if_false]
      split_ifs <;> ring
    show η i ∈ AbelianHeightsNs446.E.polynomialRingsDef_314 z η'
    rw [e]
    split_ifs
    · exact add_mem (h' i hi) (mul_mem (natCast_mem _ _) (h' j hj))
    · exact h' i hi

noncomputable def IsMvpolyPolyLtPred16 (j : Fin 10) (c : Fin 10 → ℕ) : Fin 10 → MvPolynomial (Fin 10) ℚ :=
  fun i => if i < j then X i - C (c i : ℚ) * X j else X i

theorem artin_galois_eq_lem_4654 {F : Type*} [Field F] [CharZero F] (ξ : Fin 10 → F) (j : Fin 10)
    (c : Fin 10 → ℕ) (i : Fin 10) :
    aeval ξ (IsMvpolyPolyLtPred16 j c i) = aeval ξ (AbelianHeightsNs446.E.IsMvpolyPolyLtPred6 j c i) := by
  rw [polynomial_rings_lt_lem_206]
  unfold IsMvpolyPolyLtPred16
  split_ifs <;> simp

end CoreArithmeticNs502

section MvpolyPolyStruct120

theorem artin_galois_eq_of_mvpoly_poly_lem_396 (F : Type) [Field F] [CharZero F] (MvpolyPolyStruct378 : Type) [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → MvpolyPolyStruct378)
    (j : Fin 10) (c : Fin 10 → ℕ) (hj : j.val < z) (hG : AbelianHeightsNs446.E.IsMvpolyPolyPropPred194 z δ ξ m η) :
    AbelianHeightsNs446.E.IsMvpolyPolyPropPred194 z δ (fun i => aeval ξ (AbelianHeightsNs446.E.IsMvpolyPolyLtPred6 j c i)) (fun i => bind₁ (AbelianHeightsNs446.E.wittSubspaceDef_454 j c) (m i))
      (fun i => aeval η (AbelianHeightsNs446.E.IsMvpolyPolyLtPred6 j c i)) := by
  classical
  obtain ⟨htop, hind, hint, hm, hfin, hrank, hspec⟩ := hG
  set η' : Fin 10 → MvpolyPolyStruct378 := fun i => aeval η (AbelianHeightsNs446.E.IsMvpolyPolyLtPred6 j c i) with val_fld_128
  have h_step_hyp_16948 : ∀ i, aeval (fun k => η' k) (AbelianHeightsNs446.E.wittSubspaceDef_454 j c i) = η i :=
    artin_galois_eq_lem_10502 η j c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [← h_step_hyp_16948 i]
    have hmem : ∀ k, η' k ∈ IntermediateField.adjoin ℚ (Set.range η') := fun k =>
      IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩
    unfold AbelianHeightsNs446.E.wittSubspaceDef_454
    split_ifs
    · simp only [map_add, map_mul, aeval_X, aeval_C]
      exact add_mem (hmem i) (mul_mem (by simp) (hmem j))
    · simp only [aeval_X]; exact hmem i
  ·
    let σ := {i : Fin 10 // i.val < z}
    let h_step_hyp_16934 : σ := ⟨j, hj⟩
    let τ : σ → MvPolynomial σ ℚ := fun i => if i.1 < j then X i + C (c i.1 : ℚ) * X h_step_hyp_16934 else X i
    let τ' : σ → MvPolynomial σ ℚ := fun i => if i.1 < j then X i - C (c i.1 : ℚ) * X h_step_hyp_16934 else X i
    have h_le_hyp_8702 : (bind₁ τ).comp (bind₁ τ') = AlgHom.id ℚ _ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, bind₁_X_right, AlgHom.id_apply, τ']
      split_ifs with h
      · simp [τ, h_step_hyp_16934, h]
      · simp [τ, h]
    have hτ : ∀ p, bind₁ τ (bind₁ τ' p) = p := fun p => DFunLike.congr_fun h_le_hyp_8702 p
    rw [algebraicIndependent_iff_injective_aeval] at hind ⊢
    intro p q hpq
    have e : ∀ r : MvPolynomial σ ℚ, aeval (fun i : σ => η' i.1) r = aeval (fun i : σ => η i.1) (bind₁ τ' r) := by
      intro r
      rw [aeval_bind₁]
      refine congrArg (fun f => aeval f r) (funext fun i => ?_)
      simp only [τ', η', polynomial_rings_lt_lem_206]
      split_ifs <;> simp [h_step_hyp_16934]
    rw [e, e] at hpq
    have := hind hpq
    rw [← hτ p, ← hτ q, this]
  ·
    intro i
    rw [artin_galois_eq_lem_3556 z η j c hj]
    simp only [η', polynomial_rings_lt_lem_206]
    split_ifs
    · have hc : IsIntegral (AbelianHeightsNs446.E.polynomialRingsDef_806 z η) ((c i : ℕ) : MvpolyPolyStruct378) := by
        have := isIntegral_algebraMap (R := AbelianHeightsNs446.E.polynomialRingsDef_806 z η) (A := MvpolyPolyStruct378) (x := ((c i : ℕ) : AbelianHeightsNs446.E.polynomialRingsDef_806 z η))
        rwa [map_natCast] at this
      exact (hint i).sub (hc.mul (hint j))
    · exact hint i
  ·
    intro i hi
    rw [aeval_bind₁]
    have : (fun k => aeval η' (AbelianHeightsNs446.E.wittSubspaceDef_454 j c k)) = η := funext h_step_hyp_16948
    rw [this]; exact hm i hi
  · rw [artin_galois_eq_lem_6202 z η j c hj]; exact hfin
  · rw [artin_galois_eq_lem_6202 z η j c hj]; exact hrank
  · intro G h_ne_zero_hyp_1506
    have e1 : aeval η' G = aeval η (bind₁ (IsMvpolyPolyLtPred16 j c) G) := by
      rw [aeval_bind₁]
      exact congrArg (fun f => aeval f G) (funext fun i => (artin_galois_eq_lem_4654 η j c i).symm)
    have e2 : aeval (fun i => aeval ξ (AbelianHeightsNs446.E.IsMvpolyPolyLtPred6 j c i)) G = aeval ξ (bind₁ (IsMvpolyPolyLtPred16 j c) G) := by
      rw [aeval_bind₁]
      exact congrArg (fun f => aeval f G) (funext fun i => (artin_galois_eq_lem_4654 ξ j c i).symm)
    rw [e2]; rw [e1] at h_ne_zero_hyp_1506; exact hspec _ h_ne_zero_hyp_1506

end MvpolyPolyStruct120

end AbelianHeightsNs446.E.MatrixLinearNs1530

namespace AbelianHeightsNs446.E

theorem artin_galois_eq_lem_6056 : AbelianHeightsNs446.E.MvpolyPolyStruct374 := AbelianHeightsNs446.E.MatrixLinearNs1530.artin_galois_eq_lem_5140

theorem artin_galois_eq_lem_8396 : AbelianHeightsNs446.E.MvpolyPolyStruct120 := by
  intro F _ _ MvpolyPolyStruct378 _ _ z δ ξ m η j c hj hG
  exact AbelianHeightsNs446.E.MatrixLinearNs1530.artin_galois_eq_of_mvpoly_poly_lem_396 F MvpolyPolyStruct378 z δ ξ m η j c hj hG

end AbelianHeightsNs446.E
