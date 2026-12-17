import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation8

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

namespace aux_sym_8266.E.AuxNs3797

open MvPolynomial

theorem ring_hom_alg_hom_eq_lem_7 {R S M : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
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

theorem of_poly_ring_hom_lem_38 {R Ω M : Type*} [CommRing R] [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    [Field M] (ev : integralClosure R Ω →+* M) (q : Polynomial (integralClosure R Ω))
    (hq : IsUnit q.leadingCoeff) (t : M) (ht : (q.map ev).eval t = 0) :
    ∃ r, q.eval r = 0 ∧ ev r = t := by
  classical
  set h_step_51008 := q.map (algebraMap (integralClosure R Ω) Ω) with h_step_27023
  have h_step_42239 : h_step_51008.Splits := IsAlgClosed.splits h_step_51008
  obtain ⟨u, hu⟩ := hq
  have h_step_16576 : (Polynomial.C (↑u⁻¹ : integralClosure R Ω) * q).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← hu]
    exact u.inv_mul
  have hmem : ∀ r ∈ h_step_51008.roots, r ∈ integralClosure R Ω := by
    intro r hr
    have hr0 : Polynomial.eval₂ (algebraMap (integralClosure R Ω) Ω) r (Polynomial.C (↑u⁻¹ : integralClosure R Ω) * q) = 0 := by
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      have : Polynomial.eval₂ (algebraMap (integralClosure R Ω) Ω) r q = 0 := by
        rw [← Polynomial.eval_map]; exact (Polynomial.mem_roots'.1 hr).2
      rw [this, mul_zero]
    have hint : IsIntegral (integralClosure R Ω) r := ⟨_, h_step_16576, hr0⟩
    exact (mem_integralClosure_iff R Ω).2 (isIntegral_trans (R := R) r hint)
  let aux_sym_4713 : Multiset (integralClosure R Ω) := h_step_51008.roots.attach.map fun r => ⟨r.1, hmem r.1 r.2⟩
  have hrs : aux_sym_4713.map (algebraMap (integralClosure R Ω) Ω) = h_step_51008.roots := by
    simp only [aux_sym_4713, Multiset.map_map]
    conv_rhs => rw [← Multiset.attach_map_val h_step_51008.roots]
    rfl
  have hfac : q = Polynomial.C q.leadingCoeff * (aux_sym_4713.map fun s => Polynomial.X - Polynomial.C s).prod := by
    apply Polynomial.map_injective (algebraMap (integralClosure R Ω) Ω) Subtype.val_injective
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
    have hlc : algebraMap (integralClosure R Ω) Ω q.leadingCoeff = h_step_51008.leadingCoeff := by
      rw [h_step_27023, Polynomial.leadingCoeff_map_of_injective Subtype.val_injective]
    rw [hlc]
    conv_lhs => rw [← h_step_27023, h_step_42239.eq_prod_roots]
    congr 2
    rw [← hrs, Multiset.map_map]
    congr 1
    funext s
    simp
  have aux_sym_398 : (q.map ev).eval t = ev q.leadingCoeff * (aux_sym_4713.map fun s => t - ev s).prod := by
    conv_lhs => rw [hfac]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl (fun s _ => by simp)
  rw [aux_sym_398] at ht
  have aux_sym_8036 : ev q.leadingCoeff ≠ 0 := by
    rw [← hu]; exact (u.isUnit.map ev).ne_zero
  have aux_sym_8200 : (aux_sym_4713.map fun s => t - ev s).prod = 0 := (mul_eq_zero.1 ht).resolve_left aux_sym_8036
  obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 aux_sym_8200)
  refine ⟨y, ?_, (sub_eq_zero.1 hy0).symm⟩
  have hyr : algebraMap (integralClosure R Ω) Ω y ∈ h_step_51008.roots := by
    rw [← hrs]; exact Multiset.mem_map_of_mem _ hy
  have h2 := (Polynomial.mem_roots'.1 hyr).2
  rw [h_step_27023, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_hom] at h2
  exact Subtype.val_injective (by simpa using h2)

section AuxNs882
variable {n : ℕ} {A : Type*} [CommRing A]

noncomputable def aux_sym_3790 (j : Fin n) (g : Fin n → A) (m : MvPolynomial (Fin n) ℤ) : Polynomial A :=
  aeval (fun i => if i = j then Polynomial.X else Polynomial.C (g i)) m

theorem aeval_eval_eq_of_mvpoly_lem_26 {B : Type*} [CommRing B] (j : Fin n) (g : Fin n → A)
    (m : MvPolynomial (Fin n) ℤ) (ψ : A →+* B) (t : B) :
    ((aux_sym_3790 j g m).map ψ).eval t = aeval (fun i => if i = j then t else ψ (g i)) m := by
  rw [Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom]
  have key := DFunLike.congr_fun (MvPolynomial.comp_aeval
    (f := fun i => if i = j then Polynomial.X else Polynomial.C (g i))
    (Polynomial.eval₂RingHom ψ t).toIntAlgHom) m
  rw [AlgHom.comp_apply] at key
  change (Polynomial.eval₂RingHom ψ t).toIntAlgHom (aux_sym_3790 j g m) = _
  unfold aux_sym_3790
  refine key.trans (congrArg (fun f => (aeval f) m) (funext fun i => ?_))
  split_ifs <;> simp

theorem aeval_eval_eq_of_mvpoly_lem_39 (j : Fin n) (g : Fin n → A) (m : MvPolynomial (Fin n) ℤ) (t : A) :
    (aux_sym_3790 j g m).eval t = aeval (Function.update g j t) m := by
  have h := aeval_eval_eq_of_mvpoly_lem_26 j g m (RingHom.id A) t
  rw [Polynomial.map_id] at h
  rw [h]
  refine congrArg (fun f => (aeval f) m) (funext fun i => ?_)
  by_cases hi : i = j <;> simp [hi]

theorem poly_aeval_eq_lem_10 (j : Fin n) (g : Fin n → A) (d : Fin n →₀ ℕ) :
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

theorem finsupp_eq_of_sum_lem (j : Fin n) (D : ℕ) (d : Fin n →₀ ℕ) (hj : D ≤ d j)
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

theorem mvpoly_le_lem_52 (j : Fin n) (m : MvPolynomial (Fin n) ℤ) (d : Fin n →₀ ℕ)
    (hd : d ∈ m.support) : d j ≤ m.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree hd)
  have hsum : (d.sum fun _ e => e) = ∑ i, d i := by
    rw [← Finsupp.degree_eq_sum]; rfl
  rw [hsum]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)

theorem coeff_lem_88 (j : Fin n) (g : Fin n → A) (m : MvPolynomial (Fin n) ℤ) :
    (aux_sym_3790 j g m).coeff m.totalDegree =
      ((m.coeff (Finsupp.single j m.totalDegree) : ℤ) : A) ∧
    ∀ k, m.totalDegree < k → (aux_sym_3790 j g m).coeff k = 0 := by
  classical
  choose a ha using poly_aeval_eq_lem_10 j g (A := A)
  have hsum : aux_sym_3790 j g m = ∑ d ∈ m.support,
      (m.coeff d) • (Polynomial.C (a d) * Polynomial.X ^ (d j)) := by
    unfold aux_sym_3790
    conv_lhs => rw [m.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← ha d, ← map_zsmul, smul_monomial, smul_eq_mul, mul_one]
  have aux_sym_3753 : a (Finsupp.single j m.totalDegree) = 1 := by
    have h := ha (Finsupp.single j m.totalDegree)
    rw [aeval_monomial, Finsupp.prod_single_index (by simp)] at h
    simp only [if_true, map_one, one_mul, Finsupp.single_eq_same] at h
    have h2 := congrArg (fun p => Polynomial.coeff p m.totalDegree) h
    simpa using h2.symm
  constructor
  · rw [hsum, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single (Finsupp.single j m.totalDegree)]
    · rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow, Finsupp.single_eq_same, if_pos rfl,
        aux_sym_3753, zsmul_eq_mul, mul_one]
    · intro d hd aux_sym_8036
      rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · exact absurd (finsupp_eq_of_sum_lem j _ d h.le (le_totalDegree hd)) aux_sym_8036
      · exact smul_zero _
    · intro h
      simp [MvPolynomial.notMem_support_iff.1 h]
  · intro k hk
    rw [hsum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow, if_neg, smul_zero]
    have := mvpoly_le_lem_52 j m d hd
    omega

end AuxNs882

section Integral

theorem aeval_eq_of_mvpoly_lem_240 {B : Type*} [CommRing B] (f g : Fin 10 → B) (p : MvPolynomial (Fin 10) ℤ)
    (h : ∀ i ∈ p.vars, f i = g i) : aeval f p = aeval g p := by
  rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
  exact eval₂Hom_congr' rfl (fun i hi _ => h i hi) rfl

theorem aeval_of_mvpoly_lem_11 {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (g : Fin 10 → A)
    (p : MvPolynomial (Fin 10) ℤ) : φ (aeval g p) = aeval (fun i => φ (g i)) p := by
  have key := DFunLike.congr_fun (MvPolynomial.comp_aeval (f := g) φ.toIntAlgHom) p
  rw [AlgHom.comp_apply] at key
  exact key

theorem lt_of_mvpoly_lem_7 {j i : Fin 10} {p : MvPolynomial (Fin 10) ℤ} (aux_sym_6589 : p.vars ⊆ aux_sym_8266.E.aux_sym_277 j)
    (hi : i ∈ p.vars) (aux_sym_8036 : i ≠ j) : i.val < j.val := by
  have h := aux_sym_6589 hi
  simp only [aux_sym_8266.E.aux_sym_277, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact lt_of_le_of_ne (Fin.le_iff_val_le_val.1 h) (fun e => aux_sym_8036 (Fin.ext e))

theorem aux_lem_4863 {Q A : Type*} [CommRing Q] [Algebra ℚ Q] [CommRing A] [Algebra Q A]
    (c : ℤ) (hc : c ≠ 0) : IsUnit ((c : A)) := by
  have h : ((c : ℚ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc
  have e : (c : A) = algebraMap Q A (algebraMap ℚ Q (c : ℚ)) := by
    rw [map_intCast, map_intCast]
  rw [e]
  exact ((isUnit_iff_ne_zero.2 h).map _).map _

theorem le_of_mvpoly_lem_10 {j i : Fin 10} {p : MvPolynomial (Fin 10) ℤ} (aux_sym_6589 : p.vars ⊆ aux_sym_8266.E.aux_sym_277 j)
    (hi : i ∈ p.vars) : i.val ≤ j.val := by
  have h := aux_sym_6589 hi
  simp only [aux_sym_8266.E.aux_sym_277, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact Fin.le_iff_val_le_val.1 h

theorem mvpoly_poly_eq_lem_93 {A : Type*} [CommRing A] [Nontrivial A] (j : Fin 10) (g : Fin 10 → A)
    (m : MvPolynomial (Fin 10) ℤ) (hunit : ∀ c : ℤ, c ≠ 0 → IsUnit (c : A)) (hL : aux_sym_8266.E.AuxNs5705 j m) :
    (aux_sym_3790 j g m).natDegree = m.totalDegree ∧ IsUnit (aux_sym_3790 j g m).leadingCoeff := by
  obtain ⟨⟨-, hc⟩, -⟩ := hL
  obtain ⟨h_step_36264, h_step_22813⟩ := coeff_lem_88 j g m
  have hu := hunit _ hc
  have aux_sym_1276 : (aux_sym_3790 j g m).natDegree = m.totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.2 h_step_22813) (h_step_36264 ▸ hu.ne_zero)
  refine ⟨aux_sym_1276, ?_⟩
  rw [Polynomial.leadingCoeff, aux_sym_1276, h_step_36264]
  exact hu

theorem mvpoly_poly_eq_lem_18 {A : Type*} [CommRing A] [Nontrivial A] [Algebra ℚ A] (j : Fin 10) (g : Fin 10 → A)
    (m : MvPolynomial (Fin 10) ℤ) (hL : aux_sym_8266.E.AuxNs5705 j m) :
    (aux_sym_3790 j g m).natDegree = m.totalDegree ∧ IsUnit (aux_sym_3790 j g m).leadingCoeff := by
  obtain ⟨⟨-, hc⟩, -⟩ := hL
  obtain ⟨h_step_36264, h_step_22813⟩ := coeff_lem_88 j g m
  have hu : IsUnit ((m.coeff (Finsupp.single j m.totalDegree) : ℤ) : A) :=
    aux_lem_4863 (Q := ℚ) _ hc
  have aux_sym_1276 : (aux_sym_3790 j g m).natDegree = m.totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.2 h_step_22813) (h_step_36264 ▸ hu.ne_zero)
  refine ⟨aux_sym_1276, ?_⟩
  rw [Polynomial.leadingCoeff, aux_sym_1276, h_step_36264]
  exact hu

theorem of_poly_alg_hom_lem_18 {B A : Type*} [CommRing B] [CommRing A] [Algebra B A] (q : Polynomial B)
    (hq : IsUnit q.leadingCoeff) (x : A) (hx : (q.map (algebraMap B A)).eval x = 0) :
    IsIntegral B x := by
  obtain ⟨u, hu⟩ := hq
  have h_step_16576 : (Polynomial.C (↑u⁻¹ : B) * q).Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  exact ⟨_, h_step_16576, by rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← Polynomial.eval_map, hx, mul_zero]⟩

theorem of_mvpoly_aeval_lem_28 {aux_sym_9700 : Type*} [Field aux_sym_9700] [CharZero aux_sym_9700] (z : ℕ) (η : Fin 10 → aux_sym_9700)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : ∀ j : Fin 10, z ≤ j.val → aux_sym_8266.E.AuxNs5705 j (m j))
    (h0 : ∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) :
    ∀ i, IsIntegral (aux_sym_8266.E.subalgebraDef_17 z η) (η i) := by
  classical
  suffices H : ∀ k : ℕ, ∀ i : Fin 10, i.val < k → IsIntegral (aux_sym_8266.E.subalgebraDef_17 z η) (η i) from
    fun i => H _ i (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact ih i h
    by_cases hz : i.val < z
    · have hm : η i ∈ aux_sym_8266.E.subalgebraDef_17 z η := Algebra.subset_adjoin ⟨i, hz, rfl⟩
      exact isIntegral_algebraMap (x := (⟨η i, hm⟩ : aux_sym_8266.E.subalgebraDef_17 z η))
    · let A := integralClosure (aux_sym_8266.E.subalgebraDef_17 z η) aux_sym_9700
      let g : Fin 10 → A := fun i' => if h' : i'.val < k then
        ⟨η i', (mem_integralClosure_iff _ aux_sym_9700).2 (ih i' h')⟩ else 0
      have h_step_26368 := hL i (by omega)
      obtain ⟨-, hlc⟩ := mvpoly_poly_eq_lem_18 i g (m i) h_step_26368
      have aux_sym_5102 : ((aux_sym_3790 i g (m i)).map (algebraMap A aux_sym_9700)).eval (η i) = 0 := by
        rw [aeval_eval_eq_of_mvpoly_lem_26, ← h0 i (by omega)]
        apply aeval_eq_of_mvpoly_lem_240
        intro i' hi'
        by_cases e : i' = i
        · simp [e]
        · have hlt : i'.val < k := h ▸ lt_of_mvpoly_lem_7 h_step_26368.1.1 hi' e
          simp [e, g, hlt]
      exact isIntegral_trans (R := aux_sym_8266.E.subalgebraDef_17 z η) _ (of_poly_alg_hom_lem_18 _ hlc _ aux_sym_5102)

end Integral

section Degree

open IntermediateField in
theorem finrank_le_of_intermediate_field_mvpoly_lem {aux_sym_9700 : Type*} [Field aux_sym_9700] [CharZero aux_sym_9700] (z δ : ℕ) (hδ : 1 ≤ δ)
    (η : Fin 10 → aux_sym_9700) (m : Fin 10 → MvPolynomial (Fin 10) ℤ)
    (htop : IntermediateField.adjoin ℚ (Set.range η) = ⊤)
    (hL : ∀ j : Fin 10, z ≤ j.val → aux_sym_8266.E.AuxNs5705 j (m j))
    (hD : ∀ j : Fin 10, z ≤ j.val → (m j).totalDegree ≤ δ)
    (h0 : ∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) :
    FiniteDimensional (aux_sym_8266.E.intermediateFieldDef_16 z η) aux_sym_9700 ∧ Module.finrank (aux_sym_8266.E.intermediateFieldDef_16 z η) aux_sym_9700 ≤ δ ^ 10 := by
  classical
  let F : ℕ → IntermediateField ℚ aux_sym_9700 := fun k => adjoin ℚ (η '' {i : Fin 10 | i.val < k})
  have hmono : ∀ a b, a ≤ b → F a ≤ F b := fun a b hab =>
    adjoin.mono ℚ _ _ (Set.image_mono fun i (hi : i.val < a) => (lt_of_lt_of_le hi hab : i.val < b))
  have hz : aux_sym_8266.E.intermediateFieldDef_16 z η = F z := rfl
  have step : ∀ k, z ≤ k → (hk : k < 10) →
      0 < relfinrank (F k) (F (k + 1)) ∧ relfinrank (F k) (F (k + 1)) ≤ δ := by
    intro k aux_sym_6646 hk
    let j : Fin 10 := ⟨k, hk⟩
    have hle : F k ≤ adjoin ℚ (η '' {i : Fin 10 | i.val < k + 1}) := hmono k (k + 1) (Nat.le_succ k)
    have aux_sym_9549 : extendScalars hle = adjoin (F k) {η j} := by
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
    have h_step_9096 := hL j aux_sym_6646
    obtain ⟨aux_sym_1276, hlc⟩ := mvpoly_poly_eq_lem_18 j g (m j) h_step_9096
    have aux_sym_5102 : ((aux_sym_3790 j g (m j)).map (algebraMap (F k) aux_sym_9700)).eval (η j) = 0 := by
      rw [aeval_eval_eq_of_mvpoly_lem_26, ← h0 j aux_sym_6646]
      apply aeval_eq_of_mvpoly_lem_240
      intro i' hi' 
      by_cases e : i' = j
      · simp [e]
      · have hlt : i'.val < k := lt_of_mvpoly_lem_7 h_step_9096.1.1 hi' e
        simp [e, g, hlt]
    have hint : IsIntegral (F k) (η j) := of_poly_alg_hom_lem_18 _ hlc _ aux_sym_5102
    have hpne : aux_sym_3790 j g (m j) ≠ 0 := fun h => by
      rw [h, Polynomial.leadingCoeff_zero] at hlc; exact not_isUnit_zero hlc
    have hfr : relfinrank (F k) (F (k + 1)) = (minpoly (F k) (η j)).natDegree := by
      rw [relfinrank_eq_finrank_of_le hle, aux_sym_9549, adjoin.finrank hint]
    rw [hfr]
    refine ⟨minpoly.natDegree_pos hint, ?_⟩
    have aux_sym_8921 := minpoly.degree_le_of_ne_zero (F k) (η j) hpne (by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact aux_sym_5102)
    have := Polynomial.natDegree_le_natDegree aux_sym_8921
    rw [aux_sym_1276] at this
    exact this.trans (hD j aux_sym_6646)
  have hind : ∀ k, z ≤ k → k ≤ 10 →
      0 < relfinrank (F z) (F k) ∧ relfinrank (F z) (F k) ≤ δ ^ (k - z) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rw [relfinrank_self]; simp
    | succ k aux_sym_6646 ih =>
      intro h_step_23066
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨h3, h4⟩ := step k aux_sym_6646 (by omega)
      rw [← relfinrank_mul_relfinrank (hmono z k aux_sym_6646) (hmono k (k + 1) (Nat.le_succ k))]
      refine ⟨Nat.mul_pos h1 h3, ?_⟩
      rw [show k + 1 - z = (k - z) + 1 by omega, pow_succ]
      exact Nat.mul_le_mul h2 h4
  by_cases h_step_31806 : z ≤ 10
  · obtain ⟨h1, h2⟩ := hind 10 h_step_31806 le_rfl
    have h_step_31313 : F 10 = ⊤ := by
      rw [← htop]
      show adjoin ℚ _ = adjoin ℚ _
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h⟩⟩
    rw [h_step_31313, relfinrank_top_right, ← hz] at h1 h2
    exact ⟨Module.finite_of_finrank_pos h1, h2.trans (Nat.pow_le_pow_right hδ (by omega))⟩
  · have aux_sym_2965 : aux_sym_8266.E.intermediateFieldDef_16 z η = ⊤ := by
      rw [← htop]
      show adjoin ℚ _ = adjoin ℚ _
      congr 1
      ext x
      simp only [Set.mem_image, aux_sym_8266.E.auxDef_428, Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, by omega, h⟩⟩
    rw [aux_sym_2965]
    have h1 : Module.finrank (⊤ : IntermediateField ℚ aux_sym_9700) aux_sym_9700 = 1 := IntermediateField.finrank_top
    exact ⟨Module.finite_of_finrank_pos (by rw [h1]; norm_num), by rw [h1]; exact Nat.one_le_pow _ _ hδ⟩

end Degree

section Construction

theorem aeval_eq_zero_of_mvpoly_ring_hom_lem_4 {R Ω M : Type*} [CommRing R] [Field Ω] [IsAlgClosed Ω] [Algebra R Ω] [Field M]
    (ev : integralClosure R Ω →+* M)
    (hunit : ∀ c : ℤ, c ≠ 0 → IsUnit ((c : integralClosure R Ω)))
    (z : ℕ) (base : Fin 10 → integralClosure R Ω) (h_step_26947 : Fin 10 → M)
    (hbase : ∀ i : Fin 10, i.val < z → ev (base i) = h_step_26947 i)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : ∀ j : Fin 10, z ≤ j.val → aux_sym_8266.E.AuxNs5705 j (m j))
    (aux_sym_6647 : ∀ j : Fin 10, z ≤ j.val → aeval h_step_26947 (m j) = 0) :
    ∃ η : Fin 10 → integralClosure R Ω, (∀ i : Fin 10, i.val < z → η i = base i) ∧
      (∀ i, ev (η i) = h_step_26947 i) ∧ (∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) := by
  classical
  suffices H : ∀ k, k ≤ 10 → ∃ η : Fin 10 → integralClosure R Ω,
      (∀ i : Fin 10, i.val < z → η i = base i) ∧ (∀ i : Fin 10, i.val < k → ev (η i) = h_step_26947 i) ∧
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
    by_cases h_step_49685 : k < z
    · refine ⟨η, h1, fun i hi => ?_, fun j' hz hj' => h3 j' hz (by omega)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact h2 i h
      · rw [h1 i (by omega)]; exact hbase i (by omega)
    · have aux_sym_6646 : z ≤ k := by omega
      have h_step_9096 := hL j aux_sym_6646
      obtain ⟨-, hlc⟩ := mvpoly_poly_eq_lem_93  j η (m j) hunit h_step_9096
      have ht : ((aux_sym_3790 j η (m j)).map ev).eval (h_step_26947 j) = 0 := by
        rw [aeval_eval_eq_of_mvpoly_lem_26, ← aux_sym_6647    j aux_sym_6646]
        apply aeval_eq_of_mvpoly_lem_240
        intro i hi
        by_cases e : i = j
        · simp [e]
        · have hlt : i.val < k    := lt_of_mvpoly_lem_7 h_step_9096.1.1 hi e
          simp [e, h2 i hlt]
      obtain ⟨r, hr, aux_sym_398⟩ := of_poly_ring_hom_lem_38 ev _ hlc _ ht
      refine ⟨Function.update     η j r, fun i hi => ?_, fun i hi => ?_, fun j' hz hj' => ?_⟩
      · have aux_sym_8036 : i ≠ j := fun e => h_step_49685 (by rw [e] at hi; exact hi)
        rw [Function.update_of_ne aux_sym_8036]; exact h1 i hi
      · by_cases e : i = j
        · rw [e, Function.update_self]; exact aux_sym_398
        · rw [Function.update_of_ne e]
          have : i.val ≠ k :=     fun h => e (Fin.ext h)
          exact h2 i (by omega)
      · by_cases e : j' = j
        · rw [e, ← aeval_eval_eq_of_mvpoly_lem_39];      exact hr
        · have h_step_39088 : j'.val < k := by
            have : j'.val ≠ k     := fun h => e (Fin.ext h)
            omega
          rw [aeval_eq_of_mvpoly_lem_240             (Function.update η j r) η (m j') (fun i hi => Function.update_of_ne
            (fun e' => by
              have := le_of_mvpoly_lem_10     (hL j' hz).1.1 hi
              rw [e'] at this
              exact absurd this   (by simp [j]; omega)) _ _)]
          exact h3 j' hz h_step_39088

end Construction

section AuxNs5739

theorem intermediate_field_eq_lem_11 {Ω : Type*} [Field Ω] [Algebra ℚ Ω] {ι : Type*} (f : ι → Ω) :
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

theorem aux_lem_16533 : aux_sym_8266.E.mvpolyDef_305 := by
  intro F _ _ x z δ ξ lam mu m hδ hS
  classical
  obtain ⟨-, -, -, h_step_4223, hm0⟩ := hS
  let σ := {i : Fin 10 // i.val < z}
  let aux_sym_7579 := MvPolynomial σ ℚ
  let Ω := AlgebraicClosure (FractionRing aux_sym_7579)
  let aux_sym_7528 := AlgebraicClosure F
  let S := integralClosure aux_sym_7579 Ω
  have h_step_4274 : Function.Injective (algebraMap aux_sym_7579 Ω) := by
    rw [IsScalarTower.algebraMap_eq aux_sym_7579 (FractionRing aux_sym_7579) Ω]
    exact (algebraMap (FractionRing aux_sym_7579) Ω).injective.comp (IsFractionRing.injective aux_sym_7579 (FractionRing aux_sym_7579))
  have hinj : Function.Injective (algebraMap aux_sym_7579 S) := fun a b h => h_step_4274 (congrArg Subtype.val h)
  let aux_sym_5027 : aux_sym_7579 →+* aux_sym_7528 := (MvPolynomial.aeval (fun i : σ => algebraMap F aux_sym_7528 (ξ i.1))).toRingHom
  obtain ⟨ev, aux_sym_398⟩ := ring_hom_alg_hom_eq_lem_7 hinj aux_sym_5027
  let base : Fin 10 → S := fun i => if h : i.val < z then algebraMap aux_sym_7579 S (X ⟨i, h⟩) else 0
  have hunit : ∀ c : ℤ, c ≠ 0 → IsUnit (c : S) := fun c hc => by
    have := (aux_lem_4863 (Q := ℚ) (A := aux_sym_7579) c hc).map (algebraMap aux_sym_7579 S)
    rwa [map_intCast] at this
  have hbase : ∀ i : Fin 10, i.val < z → ev (base i) = algebraMap F aux_sym_7528 (ξ i) := by
    intro i hi
    simp only [base, dif_pos hi, aux_sym_398, aux_sym_5027, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact MvPolynomial.aeval_X (R := ℚ) _ _
  have aux_sym_6647 : ∀ j : Fin 10, z ≤ j.val → aeval (fun i => algebraMap F aux_sym_7528 (ξ i)) (m j) = 0 := by
    intro j hj
    have h := aeval_of_mvpoly_lem_11 (algebraMap F aux_sym_7528) ξ (m j)
    rw [(hm0 j hj).1, map_zero] at h
    exact h.symm
  obtain ⟨η, h_step_21851, h_step_29774, h_step_20807⟩ := aeval_eq_zero_of_mvpoly_ring_hom_lem_4 ev hunit z base _ hbase m (fun j hj => (h_step_4223 j hj).1) aux_sym_6647
  let h_step_11642 : Fin 10 → Ω := fun i => (η i : Ω)
  let E := IntermediateField.adjoin ℚ (Set.range h_step_11642)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  let η' : Fin 10 → E := fun i => ⟨h_step_11642 i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  refine ⟨E, inferInstance, inferInstance, η', ?_⟩
  have hm' : ∀ j : Fin 10, z ≤ j.val → aeval η' (m j) = 0 := by
    intro j hj
    apply (algebraMap E Ω).injective
    rw [aeval_of_mvpoly_lem_11, map_zero]
    have h2 := aeval_of_mvpoly_lem_11 (algebraMap S Ω) η (m j)
    rw [h_step_20807 j hj, map_zero] at h2
    exact h2.symm
  have htop : IntermediateField.adjoin ℚ (Set.range η') = ⊤ := intermediate_field_eq_lem_11 h_step_11642
  have hind : AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η' i.1) := by
    apply AlgebraicIndependent.of_comp (algebraMap E Ω).toRatAlgHom
    have e : ((algebraMap E Ω).toRatAlgHom ∘ fun i : σ => η' i.1) = (algebraMap aux_sym_7579 Ω).toRatAlgHom ∘ MvPolynomial.X := by
      funext i
      simp only [Function.comp_apply, η', h_step_11642, h_step_21851 i.1 i.2, base, dif_pos i.2]
      rfl
    rw [e]
    exact (MvPolynomial.algebraicIndependent_X σ ℚ).map' h_step_4274
  obtain ⟨hfin, hrank⟩ := finrank_le_of_intermediate_field_mvpoly_lem z δ (by omega) η' m htop (fun j hj => (h_step_4223 j hj).1)
    (fun j hj => (h_step_4223 j hj).2.1) hm'
  refine ⟨htop, hind, of_mvpoly_aeval_lem_28 z η' m (fun j hj => (h_step_4223 j hj).1) hm', hm', hfin, hrank, ?_⟩
  intro G hG
  let ψ : MvPolynomial (Fin 10) ℚ →+* S := eval₂Hom ((algebraMap aux_sym_7579 S).comp MvPolynomial.C) η
  have h1 : (algebraMap S Ω).comp ψ = (algebraMap E Ω).comp (aeval η').toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (Subsingleton.elim (((algebraMap S Ω).comp ψ).comp C)
        (((algebraMap E Ω).comp (aeval η').toRingHom).comp C)) r
    · intro i
      simp [ψ, η', h_step_11642]
  have h2 : ev.comp ψ = (algebraMap F aux_sym_7528).comp (aeval ξ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (Subsingleton.elim ((ev.comp ψ).comp C)
        (((algebraMap F aux_sym_7528).comp (aeval ξ).toRingHom).comp C)) r
    · intro i
      simp [ψ, h_step_29774]
  have hψ : ψ G = 0 := by
    apply (Subtype.val_injective : Function.Injective (algebraMap S Ω))
    have := RingHom.congr_fun h1 G
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    change algebraMap S Ω (ψ G) = algebraMap S Ω 0
    rw [this, hG, map_zero, map_zero]
  have := RingHom.congr_fun h2 G
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hψ, map_zero] at this
  exact (algebraMap F aux_sym_7528).injective (by rw [← this, map_zero])

end AuxNs5739

section AuxNs972

variable {aux_sym_9700 : Type*} [Field aux_sym_9700] [CharZero aux_sym_9700]

omit [CharZero aux_sym_9700] in
theorem aeval_lt_lem_5 (η : Fin 10 → aux_sym_9700) (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    aeval η (aux_sym_8266.E.auxDef_696 j c i) = if i < j then η i - (c i : aux_sym_9700) * η j else η i := by
  unfold aux_sym_8266.E.auxDef_696
  split_ifs <;> simp

omit [CharZero aux_sym_9700] in
theorem aeval_eq_lem_167 (η : Fin 10 → aux_sym_9700) (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    aeval (fun k => aeval η (aux_sym_8266.E.auxDef_696 j c k)) (aux_sym_8266.E.aux_sym_4519 j c i) = η i := by
  unfold aux_sym_8266.E.aux_sym_4519
  split_ifs with h
  · simp only [map_add, map_mul, aeval_X, aeval_C, aeval_lt_lem_5, if_pos h, lt_irrefl, if_false]
    simp
  · simp [aeval_lt_lem_5, h]

theorem aeval_eq_lem_54 (z : ℕ) (η : Fin 10 → aux_sym_9700) (j : Fin 10) (c : Fin 10 → ℕ) (hj : j.val < z) :
    aux_sym_8266.E.subalgebraDef_17 z (fun i => aeval η (aux_sym_8266.E.auxDef_696 j c i)) = aux_sym_8266.E.subalgebraDef_17 z η := by
  have hjm : η j ∈ aux_sym_8266.E.subalgebraDef_17 z η := Algebra.subset_adjoin ⟨j, hj, rfl⟩
  apply le_antisymm
  · rw [aux_sym_8266.E.subalgebraDef_17, Algebra.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    have aux_sym_6739 : η i ∈ aux_sym_8266.E.subalgebraDef_17 z η := Algebra.subset_adjoin ⟨i, hi, rfl⟩
    simp only [aeval_lt_lem_5]
    split_ifs
    · exact sub_mem aux_sym_6739 (mul_mem (natCast_mem _ _) hjm)
    · exact aux_sym_6739
  · rw [aux_sym_8266.E.subalgebraDef_17, Algebra.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    set η' := fun i => aeval η (aux_sym_8266.E.auxDef_696 j c i)
    have h' : ∀ k : Fin 10, k.val < z → η' k ∈ aux_sym_8266.E.subalgebraDef_17 z η' := fun k hk =>
      Algebra.subset_adjoin ⟨k, hk, rfl⟩
    have e : η i = if i < j then η' i + (c i : aux_sym_9700) * η' j else η' i := by
      simp only [η', aeval_lt_lem_5, lt_irrefl, if_false]
      split_ifs <;> ring
    show η i ∈ aux_sym_8266.E.subalgebraDef_17 z η'
    rw [e]
    split_ifs
    · exact add_mem (h' i hi) (mul_mem (natCast_mem _ _) (h' j hj))
    · exact h' i hi

theorem aeval_eq_lem_99 (z : ℕ) (η : Fin 10 → aux_sym_9700) (j : Fin 10) (c : Fin 10 → ℕ) (hj : j.val < z) :
    aux_sym_8266.E.intermediateFieldDef_16 z (fun i => aeval η (aux_sym_8266.E.auxDef_696 j c i)) = aux_sym_8266.E.intermediateFieldDef_16 z η := by
  have hjm : η j ∈ aux_sym_8266.E.intermediateFieldDef_16 z η := IntermediateField.subset_adjoin ℚ _ ⟨j, hj, rfl⟩
  apply le_antisymm
  · rw [aux_sym_8266.E.intermediateFieldDef_16, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    have aux_sym_6739 : η i ∈ aux_sym_8266.E.intermediateFieldDef_16 z η := IntermediateField.subset_adjoin ℚ _ ⟨i, hi, rfl⟩
    simp only [aeval_lt_lem_5]
    split_ifs
    · exact sub_mem aux_sym_6739 (mul_mem (natCast_mem _ _) hjm)
    · exact aux_sym_6739
  · rw [aux_sym_8266.E.intermediateFieldDef_16, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    set η' := fun i => aeval η (aux_sym_8266.E.auxDef_696 j c i)
    have h' : ∀ k : Fin 10, k.val < z → η' k ∈ aux_sym_8266.E.intermediateFieldDef_16 z η' := fun k hk =>
      IntermediateField.subset_adjoin ℚ _ ⟨k, hk, rfl⟩
    have e : η i = if i < j then η' i + (c i : aux_sym_9700) * η' j else η' i := by
      simp only [η', aeval_lt_lem_5, lt_irrefl, if_false]
      split_ifs <;> ring
    show η i ∈ aux_sym_8266.E.intermediateFieldDef_16 z η'
    rw [e]
    split_ifs
    · exact add_mem (h' i hi) (mul_mem (natCast_mem _ _) (h' j hj))
    · exact h' i hi

noncomputable def mvpolyDef_77 (j : Fin 10) (c : Fin 10 → ℕ) : Fin 10 → MvPolynomial (Fin 10) ℚ :=
  fun i => if i < j then X i - C (c i : ℚ) * X j else X i

theorem aeval_eq_lem_75 {F : Type*} [Field F] [CharZero F] (ξ : Fin 10 → F) (j : Fin 10)
    (c : Fin 10 → ℕ) (i : Fin 10) :
    aeval ξ (mvpolyDef_77 j c i) = aeval ξ (aux_sym_8266.E.auxDef_696 j c i) := by
  rw [aeval_lt_lem_5]
  unfold mvpolyDef_77
  split_ifs <;> simp

end AuxNs972

section mvpolyAevalDef_26

theorem aeval_of_mvpoly_lem_101 (F : Type) [Field F] [CharZero F] (aux_sym_9700 : Type) [Field aux_sym_9700] [CharZero aux_sym_9700] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → aux_sym_9700)
    (j : Fin 10) (c : Fin 10 → ℕ) (hj : j.val < z) (hG : aux_sym_8266.E.mvpolyAevalDef_89 z δ ξ m η) :
    aux_sym_8266.E.mvpolyAevalDef_89 z δ (fun i => aeval ξ (aux_sym_8266.E.auxDef_696 j c i)) (fun i => bind₁ (aux_sym_8266.E.aux_sym_4519 j c) (m i))
      (fun i => aeval η (aux_sym_8266.E.auxDef_696 j c i)) := by
  classical
  obtain ⟨htop, hind, hint, hm, hfin, hrank, hspec⟩ := hG
  set η' : Fin 10 → aux_sym_9700 := fun i => aeval η (aux_sym_8266.E.auxDef_696 j c i) with aux_sym_600
  have h_step_14939 : ∀ i, aeval (fun k => η' k) (aux_sym_8266.E.aux_sym_4519 j c i) = η i :=
    aeval_eq_lem_167 η j c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [← h_step_14939 i]
    have hmem : ∀ k, η' k ∈ IntermediateField.adjoin ℚ (Set.range η') := fun k =>
      IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩
    unfold aux_sym_8266.E.aux_sym_4519
    split_ifs
    · simp only [map_add, map_mul, aeval_X, aeval_C]
      exact add_mem (hmem i) (mul_mem (by simp) (hmem j))
    · simp only [aeval_X]; exact hmem i
  ·
    let σ := {i : Fin 10 // i.val < z}
    let h_step_14926 : σ := ⟨j, hj⟩
    let τ : σ → MvPolynomial σ ℚ := fun i => if i.1 < j then X i + C (c i.1 : ℚ) * X h_step_14926 else X i
    let τ' : σ → MvPolynomial σ ℚ := fun i => if i.1 < j then X i - C (c i.1 : ℚ) * X h_step_14926 else X i
    have h_step_31128 : (bind₁ τ).comp (bind₁ τ') = AlgHom.id ℚ _ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, bind₁_X_right, AlgHom.id_apply, τ']
      split_ifs with h
      · simp [τ, h_step_14926, h]
      · simp [τ, h]
    have hτ : ∀ p, bind₁ τ (bind₁ τ' p) = p := fun p => DFunLike.congr_fun h_step_31128 p
    rw [algebraicIndependent_iff_injective_aeval] at hind ⊢
    intro p q hpq
    have e : ∀ r : MvPolynomial σ ℚ, aeval (fun i : σ => η' i.1) r = aeval (fun i : σ => η i.1) (bind₁ τ' r) := by
      intro r
      rw [aeval_bind₁]
      refine congrArg (fun f => aeval f r) (funext fun i => ?_)
      simp only [τ', η', aeval_lt_lem_5]
      split_ifs <;> simp [h_step_14926]
    rw [e, e] at hpq
    have := hind hpq
    rw [← hτ p, ← hτ q, this]
  ·
    intro i
    rw [aeval_eq_lem_54 z η j c hj]
    simp only [η', aeval_lt_lem_5]
    split_ifs
    · have hc : IsIntegral (aux_sym_8266.E.subalgebraDef_17 z η) ((c i : ℕ) : aux_sym_9700) := by
        have := isIntegral_algebraMap (R := aux_sym_8266.E.subalgebraDef_17 z η) (A := aux_sym_9700) (x := ((c i : ℕ) : aux_sym_8266.E.subalgebraDef_17 z η))
        rwa [map_natCast] at this
      exact (hint i).sub (hc.mul (hint j))
    · exact hint i
  ·
    intro i hi
    rw [aeval_bind₁]
    have : (fun k => aeval η' (aux_sym_8266.E.aux_sym_4519 j c k)) = η := funext h_step_14939
    rw [this]; exact hm i hi
  · rw [aeval_eq_lem_99 z η j c hj]; exact hfin
  · rw [aeval_eq_lem_99 z η j c hj]; exact hrank
  · intro G h_step_41509
    have e1 : aeval η' G = aeval η (bind₁ (mvpolyDef_77 j c) G) := by
      rw [aeval_bind₁]
      exact congrArg (fun f => aeval f G) (funext fun i => (aeval_eq_lem_75 η j c i).symm)
    have e2 : aeval (fun i => aeval ξ (aux_sym_8266.E.auxDef_696 j c i)) G = aeval ξ (bind₁ (mvpolyDef_77 j c) G) := by
      rw [aeval_bind₁]
      exact congrArg (fun f => aeval f G) (funext fun i => (aeval_eq_lem_75 ξ j c i).symm)
    rw [e2]; rw [e1] at h_step_41509; exact hspec _ h_step_41509

end mvpolyAevalDef_26

end aux_sym_8266.E.AuxNs3797

namespace aux_sym_8266.E

theorem aux_lem_19436 : aux_sym_8266.E.mvpolyDef_305 := aux_sym_8266.E.AuxNs3797.aux_lem_16533

theorem aux_lem_26525 : aux_sym_8266.E.mvpolyAevalDef_26 := by
  intro F _ _ aux_sym_9700 _ _ z δ ξ m η j c hj hG
  exact aux_sym_8266.E.AuxNs3797.aeval_of_mvpoly_lem_101 F aux_sym_9700 z δ ξ m η j c hj hG

end aux_sym_8266.E
