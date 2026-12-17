module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace53
public import Proofs.Ideal.IdealLocalizationRingHomExists
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5908
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem aeval_eq_of_mvpoly_lem_9 {E K ι : Type} [CommRing E] [CommRing K] [Algebra E K] (v : ι → K)
    (p : MvPolynomial ι ℤ) : aeval v (MvPolynomial.map (algebraMap ℤ E) p) = aeval v p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, map_X, aeval_X]

theorem aux_lem_29186 {E Ω ι κ ν : Type} [Field E] [IsAlgClosed E] [Field Ω] [Algebra E Ω] [Finite ν]
    (W : ι → Ω) (x : ι → E) (hWx : AuxNs2546 E W x) (a b : κ → MvPolynomial ι ℤ) (w : κ → Ω)
    (hb : ∀ j, aeval x (b j) ≠ 0) (hw : ∀ j, aeval W (b j) * w j = aeval W (a j)) (η : ν → Ω)
    (R : ν → Polynomial (MvPolynomial κ ℤ)) (hR : ∀ l, (R l).eval₂ (aeval w).toRingHom (η l) = 0)
    (hlead : ∀ l, aeval (fun j => aeval x (a j) / aeval x (b j)) (R l).leadingCoeff ≠ 0) :
    ∃ (A : Subalgebra E Ω) (φ : A →ₐ[E] E) (hW : ∀ i, W i ∈ A) (hw' : ∀ j, w j ∈ A) (hη : ∀ l, η l ∈ A),
      (∀ i, φ ⟨W i, hW i⟩ = x i) ∧ (∀ j, φ ⟨w j, hw' j⟩ = aeval x (a j) / aeval x (b j)) ∧
      ∀ l, (R l).eval₂ (aeval fun j => φ ⟨w j, hw' j⟩).toRingHom (φ ⟨η l, hη l⟩) = 0 := by
  classical
  let aux_sym_4186 : MvPolynomial ι E →ₐ[E] E := aeval x
  let aux_sym_1036 : MvPolynomial ι E →ₐ[E] Ω := aeval W
  let P : Ideal (MvPolynomial ι E) := RingHom.ker aux_sym_4186.toRingHom
  haveI : P.IsPrime := RingHom.ker_isPrime _
  have hxu : ∀ s : P.primeCompl, IsUnit (aux_sym_4186 s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 h)
  have h_step_29740 : ∀ s : P.primeCompl, IsUnit (aux_sym_1036 s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 (hWx _ h))
  let Lp := Localization.AtPrime P
  let aux_sym_3329 : Lp →ₐ[E] Ω := IsLocalization.liftAlgHom h_step_29740
  let lx : Lp →ₐ[E] E := IsLocalization.liftAlgHom hxu
  have h_step_55837 : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : Ω),
      aux_sym_3329 (IsLocalization.mk' Lp t s) = v ↔ aux_sym_1036 t = aux_sym_1036 s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  have h_step_13788 : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : E),
      lx (IsLocalization.mk' Lp t s) = v ↔ aux_sym_4186 t = aux_sym_4186 s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  let aux_sym_5734 : Subalgebra E Ω := aux_sym_3329.range
  let rr : Lp →+* aux_sym_5734 := (aux_sym_3329.rangeRestrict : Lp →+* aux_sym_5734)
  have h_step_12771 : Function.Surjective rr := aux_sym_3329.rangeRestrict_surjective
  let h_step_44891 : Lp →+* E := lx
  have aux_sym_5181 : RingHom.ker rr ≤ RingHom.ker h_step_44891 := by
    intro z hz
    rw [RingHom.mem_ker] at hz ⊢
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
    have h0 : aux_sym_3329 (IsLocalization.mk' Lp t s) = 0 := by
      have := congrArg Subtype.val hz
      exact this
    rw [h_step_55837, mul_zero] at h0
    exact (h_step_13788 t s 0).2 (by rw [mul_zero]; exact hWx _ h0)
  let h_step_44398 : aux_sym_5734 →+* E := rr.liftOfSurjective h_step_12771 ⟨h_step_44891, aux_sym_5181⟩
  have h_step_4402 : ∀ z, h_step_44398 (rr z) = lx z := fun z => rr.liftOfSurjective_comp_apply h_step_12771 ⟨h_step_44891, aux_sym_5181⟩ z
  have hunit : ∀ z : aux_sym_5734, h_step_44398 z ≠ 0 → IsUnit z := by
    intro z hz
    obtain ⟨y, rfl⟩ := h_step_12771 z
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
    rw [h_step_4402] at hz
    have ht : t ∈ P.primeCompl := fun ht =>
      hz ((h_step_13788 t s 0).2 (by rw [mul_zero]; exact RingHom.mem_ker.1 ht))
    exact ((IsLocalization.AtPrime.isUnit_mk'_iff Lp P t s).2 ht).map rr
  have h_step_13798 : ∀ p, (rr (algebraMap _ Lp p) : Ω) = aux_sym_1036 p := fun p => IsLocalization.lift_eq _ _
  have h_step_27793 : ∀ p, h_step_44398 (rr (algebraMap _ Lp p)) = aux_sym_4186 p := fun p => (h_step_4402 _).trans (IsLocalization.lift_eq _ _)
  have h_step_29513 : ∀ j, MvPolynomial.map (algebraMap ℤ E) (b j) ∈ P.primeCompl := fun j h =>
    hb j (by rw [← aeval_eq_of_mvpoly_lem_9 (E := E)]; exact RingHom.mem_ker.1 h)
  let h_step_54230 : κ → aux_sym_5734 := fun j => rr (IsLocalization.mk' Lp (MvPolynomial.map (algebraMap ℤ E) (a j)) ⟨_, h_step_29513 j⟩)
  have h_step_25227 : ∀ j, (h_step_54230 j : Ω) = w j := fun j => by
    show aux_sym_3329 _ = w j
    rw [h_step_55837]
    show aeval W (MvPolynomial.map (algebraMap ℤ E) (a j)) = aeval W (MvPolynomial.map (algebraMap ℤ E) (b j)) * w j
    rw [aeval_eq_of_mvpoly_lem_9, aeval_eq_of_mvpoly_lem_9]
    exact (hw j).symm
  have h_step_13747 : ∀ j, h_step_44398 (h_step_54230 j) = aeval x (a j) / aeval x (b j) := fun j => by
    rw [h_step_4402, h_step_13788]
    have := hb j
    show aeval x (MvPolynomial.map (algebraMap ℤ E) (a j)) = aeval x (MvPolynomial.map (algebraMap ℤ E) (b j)) * _
    rw [aeval_eq_of_mvpoly_lem_9, aeval_eq_of_mvpoly_lem_9]
    field_simp
  let aux_sym_5599 : ι → aux_sym_5734 := fun i => rr (algebraMap (MvPolynomial ι E) Lp (X i))
  have aux_sym_7253 : ∀ i, (aux_sym_5599 i : Ω) = W i := fun i => (h_step_13798 _).trans (by simp [aux_sym_1036])
  have h_step_24186 : ∀ i, h_step_44398 (aux_sym_5599 i) = x i := fun i => (h_step_27793 _).trans (by simp [aux_sym_4186])
  let ρ : MvPolynomial κ ℤ →+* aux_sym_5734 := (aeval h_step_54230 : MvPolynomial κ ℤ →ₐ[ℤ] aux_sym_5734).toRingHom
  have hρ : (algebraMap aux_sym_5734 Ω).comp ρ = (aeval w).toRingHom :=
    MvPolynomial.ringHom_ext (fun n => by simp [ρ]) (fun j => by simp [ρ, h_step_25227])
  have h_step_7491 : h_step_44398.comp ρ = (aeval fun j => aeval x (a j) / aeval x (b j)).toRingHom :=
    MvPolynomial.ringHom_ext (fun n => by simp [ρ]) (fun j => by simp [ρ, h_step_13747])
  have hint : ∀ l, IsIntegral aux_sym_5734 (η l) := by
    intro l
    have hu0 : h_step_44398 (ρ (R l).leadingCoeff) ≠ 0 := by
      rw [← RingHom.comp_apply, h_step_7491]; exact hlead l
    obtain ⟨u, hu⟩ := hunit _ hu0
    have aux_sym_8036 : ρ (R l).leadingCoeff ≠ 0 := fun h => hu0 (by rw [h, map_zero])
    have hlc : ((R l).map ρ).leadingCoeff = ρ (R l).leadingCoeff :=
      Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ρ aux_sym_8036
    refine ⟨Polynomial.C (↑u⁻¹ : aux_sym_5734) * (R l).map ρ,
      Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [hlc, ← hu, Units.inv_mul]), ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_map, hρ, hR l, mul_zero]
  let S' : Subalgebra aux_sym_5734 Ω := Algebra.adjoin aux_sym_5734 (Set.range η)
  have hS' : ∀ y : S', IsIntegral aux_sym_5734 (y : Ω) := fun y =>
    (mem_integralClosure_iff aux_sym_5734 Ω).1 (Algebra.adjoin_le (Set.range_subset_iff.2 fun l =>
      (mem_integralClosure_iff aux_sym_5734 Ω).2 (hint l)) y.2)
  obtain ⟨ψ, hψ, -⟩ := AuxNs3019.AuxNs3294.AuxNs1172.aux_sym_383 (R := aux_sym_5734) (S := S') (F := Ω) (L := E)
    (fun _ _ h => Subtype.ext h) S'.val 1 one_ne_zero (fun y => ⟨0, by simpa using hS' y⟩) h_step_44398 (by simp)
  let A : Subalgebra E Ω := S'.restrictScalars E
  have hcomm : ∀ e : E, ψ (algebraMap aux_sym_5734 S' (algebraMap E aux_sym_5734 e)) = e := fun e => by
    rw [← RingHom.comp_apply, hψ]
    have : algebraMap E aux_sym_5734 e = rr (algebraMap _ Lp (C e)) := Subtype.ext (by rw [h_step_13798]; simp [aux_sym_1036])
    rw [this, h_step_27793]
    simp [aux_sym_4186]
  let f : A →+* S' := RingHom.codRestrict (A.val : A →+* Ω) S' fun z => (Subalgebra.mem_restrictScalars E).1 z.2
  have hf : ∀ z : A, (f z : Ω) = z := fun z => rfl
  have h_step_54585 : ∀ e : E, (ψ.comp f) (algebraMap E A e) = e := fun e => by
    have h : f (algebraMap E A e) = algebraMap aux_sym_5734 S' (algebraMap E aux_sym_5734 e) := Subtype.ext (by
      rw [hf, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap]
      exact (IsScalarTower.algebraMap_apply E aux_sym_5734 Ω e))
    rw [RingHom.comp_apply, h]
    exact hcomm e
  obtain ⟨φ, hφψ⟩ : ∃ φ : A →ₐ[E] E, ∀ (v : Ω) (h : v ∈ A), φ ⟨v, h⟩ = ψ ⟨v, h⟩ :=
    ⟨{ toRingHom := ψ.comp f, commutes' := h_step_54585 }, fun v h => rfl⟩
  have hRS : ∀ r : aux_sym_5734, (r : Ω) ∈ A := fun r => (Subalgebra.mem_restrictScalars E).2 (S'.algebraMap_mem r)
  have h_step_40153 : ∀ i, W i ∈ A := fun i => by rw [← aux_sym_7253 i]; exact hRS _
  have h_step_3140 : ∀ j, w j ∈ A := fun j => by rw [← h_step_25227 j]; exact hRS _
  have h_step_19991 : ∀ l, η l ∈ A := fun l => (Subalgebra.mem_restrictScalars E).2 (Algebra.subset_adjoin ⟨l, rfl⟩)
  have aux_sym_1515 : ∀ (v : Ω) (r : aux_sym_5734), (r : Ω) = v → ∀ h : v ∈ A, φ ⟨v, h⟩ = h_step_44398 r := by
    rintro v r rfl h
    have e : (⟨r, h⟩ : S') = algebraMap aux_sym_5734 S' r := Subtype.ext (Subalgebra.coe_algebraMap S' r).symm
    exact (hφψ _ h).trans ((congrArg ψ e).trans (RingHom.congr_fun hψ r))
  have hφw : (fun j => φ ⟨w j, h_step_3140 j⟩) = fun j => aeval x (a j) / aeval x (b j) :=
    funext fun j => by rw [aux_sym_1515 (w j) (h_step_54230 j) (h_step_25227 j) (h_step_3140 j), h_step_13747 j]
  refine ⟨A, φ, h_step_40153, h_step_3140, h_step_19991, fun i => by rw [aux_sym_1515 (W i) (aux_sym_5599 i) (aux_sym_7253 i) (h_step_40153 i), h_step_24186 i],
    fun j => by rw [aux_sym_1515 (w j) (h_step_54230 j) (h_step_25227 j) (h_step_3140 j), h_step_13747 j], fun l => ?_⟩
  rw [hφw, hφψ]
  let ρ' : MvPolynomial κ ℤ →+* S' := (algebraMap aux_sym_5734 S').comp ρ
  have h_step_34727 : ∀ p, (ρ' p : Ω) = aeval w p := fun p => by
    rw [RingHom.comp_apply, Subalgebra.coe_algebraMap]
    exact RingHom.congr_fun hρ p
  have h0 : (R l).eval₂ ρ' ⟨η l, h_step_19991 l⟩ = 0 := by
    apply Subtype.ext
    have h1 := Polynomial.hom_eval₂ (R l) ρ' S'.val.toRingHom ⟨η l, h_step_19991 l⟩
    have hc : S'.val.toRingHom.comp ρ' = (aeval w).toRingHom := RingHom.ext fun p => h_step_34727 p
    rw [hc] at h1
    exact h1.trans (hR l)
  have h2 := Polynomial.hom_eval₂ (R l) ρ' ψ ⟨η l, h_step_19991 l⟩
  have hc : ψ.comp ρ' = (aeval fun j => aeval x (a j) / aeval x (b j)).toRingHom :=
    RingHom.ext fun p => by
      have h3 := RingHom.congr_fun hψ (ρ p)
      have h4 := RingHom.congr_fun h_step_7491 p
      rw [RingHom.comp_apply] at h3 h4
      rw [RingHom.comp_apply, ← h4, ← h3]
      rfl
  rw [h0, map_zero, hc] at h2
  exact h2.symm

private def finsuppDef_43 {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) : κ ⊕ κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun j => m j) fun j => d - m j)

private theorem aux_eq_lem_5301 {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) : finsuppDef_43 d m (Sum.inl j) = m j :=
  rfl

private theorem aux_eq_lem_496 {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) :
    finsuppDef_43 d m (Sum.inr j) = d - m j :=
  rfl

private theorem aux_lem_6772 {κ : Type} [Fintype κ] (d : ℕ) : Function.Injective (finsuppDef_43 (κ := κ) d) :=
  fun m m' h => Finsupp.ext fun j => by simpa [aux_eq_lem_5301] using congrArg (fun s => s (Sum.inl j)) h

private def aux_sym_5556 {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) : MvPolynomial (κ ⊕ κ) ℤ :=
  ∑ m ∈ f.support, monomial (finsuppDef_43 d m) (f.coeff m)

private theorem coeff_lem_23 {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) (m : κ →₀ ℕ) :
    (aux_sym_5556 d f).coeff (finsuppDef_43 d m) = f.coeff m := by
  classical
  simp only [aux_sym_5556, coeff_sum, coeff_monomial, (aux_lem_6772 d).eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.1 h).symm

private theorem eq_of_mvpoly_lem_177 {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) :
    ∀ s ∈ (aux_sym_5556 d f).support, ∃ m ∈ f.support, finsuppDef_43 d m = s := by
  classical
  intro s hs
  obtain ⟨m, hm, hs'⟩ := Finset.mem_biUnion.1 (support_sum hs)
  exact ⟨m, hm, (Finset.mem_singleton.1 (support_monomial_subset hs')).symm⟩

private theorem coeff_sum_le_of_mvpoly_lem_25 {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) :
    ∑ s ∈ (aux_sym_5556 d f).support, ((aux_sym_5556 d f).coeff s).natAbs ≤ ∑ m ∈ f.support, (f.coeff m).natAbs := by
  calc ∑ s ∈ (aux_sym_5556 d f).support, ((aux_sym_5556 d f).coeff s).natAbs
      ≤ ∑ s ∈ f.support.image (finsuppDef_43 d), ((aux_sym_5556 d f).coeff s).natAbs :=
        Finset.sum_le_sum_of_subset fun s hs => by
          obtain ⟨m, hm, rfl⟩ := eq_of_mvpoly_lem_177 d f s hs
          exact Finset.mem_image.2 ⟨m, hm, rfl⟩
    _ = ∑ m ∈ f.support, (f.coeff m).natAbs := by
        rw [Finset.sum_image fun m _ m' _ h => aux_lem_6772 d h]
        simp only [coeff_lem_23]

private theorem aux_le_lem_5949 {κ : Type} [Fintype κ] {d : ℕ} {f : MvPolynomial κ ℤ} (hf : f.totalDegree ≤ d)
    {m : κ →₀ ℕ} (hm : m ∈ f.support) : ∑ j, m j ≤ d := by
  have h := (le_totalDegree hm).trans hf
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h

private theorem mvpoly_card_le_lem_13 {κ : Type} [Fintype κ] {d : ℕ} {f : MvPolynomial κ ℤ} (hf : f.totalDegree ≤ d) :
    (aux_sym_5556 d f).totalDegree ≤ d + Fintype.card κ * d := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => (totalDegree_monomial_le _ _).trans ?_)
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type]
  simp only [id, aux_eq_lem_5301, aux_eq_lem_496]
  refine Nat.add_le_add (aux_le_lem_5949 hf hm) ?_
  calc ∑ j, (d - m j) ≤ ∑ _j : κ, d := Finset.sum_le_sum fun j _ => Nat.sub_le _ _
    _ = Fintype.card κ * d := by simp

private theorem aeval_eq_lem_34 {κ F : Type} [Fintype κ] [CommRing F] {d : ℕ} {f : MvPolynomial κ ℤ}
    (hf : f.totalDegree ≤ d) (A B u : κ → F) (hAB : ∀ j, A j = B j * u j) :
    aeval (Sum.elim A B) (aux_sym_5556 d f) = (∏ j, B j ^ d) * aeval u f := by
  conv_rhs => rw [f.as_sum]
  rw [aux_sym_5556, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h_step_13601 : ∀ j, m j ≤ d := fun j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (aux_le_lem_5949 hf hm)
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type]
  simp only [aux_eq_lem_5301, aux_eq_lem_496, Sum.elim_inl, Sum.elim_inr, hAB]
  have : (∏ j, (B j * u j) ^ m j) * ∏ j, B j ^ (d - m j) = (∏ j, B j ^ d) * ∏ j, u j ^ m j := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (h_step_13601 j)]
  rw [this]
  ring

theorem aeval_ne_zero_of_mvpoly_card_lem {E Ω ι κ : Type} [Field E] [Field Ω] [Algebra E Ω] [Fintype κ] {G : ℕ → ℕ} (hG : aux_sym_8606 G)
    {M g' g'' : ℕ} (hM : G (g' + g'' + Fintype.card κ) ≤ M) (W : ι → Ω) (x : ι → E)
    (h_step_7366 : ∀ h : MvPolynomial ι ℤ, aux_sym_388 M h → aeval W h ≠ 0 → aeval x h ≠ 0) (a b : κ → MvPolynomial ι ℤ)
    (hab : ∀ j, aux_sym_388 g' (a j) ∧ aux_sym_388 g' (b j)) (w : κ → Ω) (hb : ∀ j, aeval W (b j) ≠ 0)
    (hw : ∀ j, aeval W (b j) * w j = aeval W (a j)) (f : MvPolynomial κ ℤ) (hf : aux_sym_388 g'' f)
    (hfw : aeval w f ≠ 0) : aeval (fun j => aeval x (a j) / aeval x (b j)) f ≠ 0 := by
  classical
  set c := Fintype.card κ
  set B := g' + g'' + c
  have h1 : B ≤ (B + 2) ^ B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · rw [h]; exact Nat.zero_le _
    · exact (Nat.le_add_right B 2).trans (Nat.le_self_pow (by omega) _)
  have aux_sym_5406 : (B + 2) ^ (B + 2) = (B + 2) ^ B * ((B + 2) * (B + 2)) := by rw [pow_add, sq]
  have h_step_18645 : (B + 2) ^ (B + 2) ≤ M := (hG.2 B).trans hM
  have key : (g'' + c * g'') + (g'' + c * g'') * g' ≤ M := by
    refine le_trans ?_ h_step_18645
    rw [aux_sym_5406]
    calc (g'' + c * g'') + (g'' + c * g'') * g' = g'' * ((1 + c) * (1 + g')) := by ring
      _ ≤ B * ((B + 2) * (B + 2)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ (B + 2) ^ B * ((B + 2) * (B + 2)) := Nat.mul_le_mul h1 le_rfl
  have h_step_56129 : g' ≤ M := le_trans (by omega) (h1.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans h_step_18645))
  have hbx : ∀ j, aeval x (b j) ≠ 0 := fun j =>
    h_step_7366 (b j) ((aux_lem_31905 ι ι g' M (b j) (b j)).1 h_step_56129 (hab j).2) (hb j)
  have hF : aux_sym_388 (g'' + c * g'') (aux_sym_5556 g'' f) :=
    ⟨mvpoly_card_le_lem_13 hf.1, (coeff_sum_le_of_mvpoly_lem_25 g'' f).trans
      (hf.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))⟩
  have hsum : ∀ n, aux_sym_388 g' (Sum.elim a b n) := Sum.rec (fun j => (hab j).1) (fun j => (hab j).2)
  have hH := (aux_lem_31905 (κ ⊕ κ) ι (g'' + c * g'') g' (aux_sym_5556 g'' f) (aux_sym_5556 g'' f)).2.2.2.2.2.2.2.2.2.2.2.1
    hF (Sum.elim a b) hsum
  have hcomp : ∀ {F : Type} [CommRing F] (v : ι → F), aeval v (aeval (Sum.elim a b) (aux_sym_5556 g'' f)) =
      aeval (Sum.elim (fun j => aeval v (a j)) fun j => aeval v (b j)) (aux_sym_5556 g'' f) := by
    intro F _ v
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have e : (fun n => aeval v (Sum.elim a b n)) = Sum.elim (fun j => aeval v (a j)) fun j => aeval v (b j) :=
      funext fun n => by cases n <;> rfl
    rw [e]
  have h_step_38099 : aeval W (aeval (Sum.elim a b) (aux_sym_5556 g'' f)) ≠ 0 := by
    rw [hcomp, aeval_eq_lem_34 hf.1 _ _ w fun j => (hw j).symm]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hb j)) hfw
  have hxH := h_step_7366 _ ((aux_lem_31905 ι ι _ M (aeval (Sum.elim a b) (aux_sym_5556 g'' f)) (aeval (Sum.elim a b) (aux_sym_5556 g'' f))).1 key hH) h_step_38099
  rw [hcomp, aeval_eq_lem_34 hf.1 _ _ (fun j => aeval x (a j) / aeval x (b j)) fun j => by
    have := hbx j; field_simp] at hxH
  exact right_ne_zero_of_mul hxH

end AuxNs3019.AuxNs3294.AuxNs5908
