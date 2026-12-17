import Proofs.IntermediateField.IntermediateFieldPolyMatrixEqZero
import Proofs.IntermediateField.IntermediateFieldValuationPolyMem8

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs64.aux_sym_2428
open Polynomial IsLocalRing Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs462.T

theorem aux_sym_216 {P A κ N : Type} [CommRing P] [CommRing A] [Field κ] [CommRing N] [IsDomain N] [IsIntegrallyClosed N]
    (ψ : P →+* A) (r : A →+* κ) (ρ : P →+* N) (l : N →+* κ) (hρ : Function.Surjective ρ) (hl : Function.Injective l)
    (e : l.comp ρ = r.comp ψ) (int : ψ.IsIntegral) (θ : A) (Q : P[X]) (aux_sym_3042 : Q.Monic) (q0 : Q.eval₂ ψ θ = 0)
    (d0 : r (Q.derivative.eval₂ ψ θ) ≠ 0) (gen : ∀ L : Subfield κ, (∀ U : P[X], r (U.eval₂ ψ θ) ∈ L) → ∀ y, y ∈ L)
    (b : κ) (hb : r.IsIntegralElem b) : ∃ c, r (Q.derivative.eval₂ ψ θ) * b = r c := by
  letI := l.toAlgebra
  have ae : ∀ (U : P[X]) (y : κ), aeval y (U.map ρ) = U.eval₂ (r.comp ψ) y := fun U y => by
    rw [aeval_def, eval₂_map, ← e]; rfl
  have ev : ∀ U : P[X], aeval (r θ) (U.map ρ) = r (U.eval₂ ψ θ) := fun U => by rw [ae, hom_eval₂]
  have ib : IsIntegral N b := by
    letI := ψ.toAlgebra
    letI := r.toAlgebra
    letI := (r.comp ψ).toAlgebra
    haveI : IsScalarTower P A κ := IsScalarTower.of_algebraMap_eq' rfl
    haveI : Algebra.IsIntegral P A := ⟨int⟩
    obtain ⟨U, a, k⟩ : IsIntegral P b := isIntegral_trans (A := A) b hb
    exact ⟨U.map ρ, a.map ρ, (ae U b).trans k⟩
  have k := aeval_mem_of_poly_alg_hom_lem_2 hl (r θ) (Q.map ρ) (aux_sym_3042.map ρ) (by rw [ev, q0, map_zero]) (by rwa [derivative_map, ev]) (fun y => by
    obtain ⟨u, hu, v, aux_sym_6589, k⟩ := Subfield.mem_closure_iff.1 (gen (Subfield.closure (Algebra.adjoin N {r θ} : Set κ))
      (fun U => Subfield.subset_closure (ev U ▸ aeval_mem_adjoin_singleton N (r θ))) y)
    have cl : Subring.closure (Algebra.adjoin N {r θ} : Set κ) ≤ (Algebra.adjoin N {r θ}).toSubring :=
      Subring.closure_le.2 fun _ => id
    by_cases v0 : v = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by rw [← k, v0, div_zero, zero_mul]⟩
    · exact ⟨u, cl hu, v, cl aux_sym_6589, v0, by rw [← k, div_mul_cancel₀ _ v0]⟩) b ib
  rw [Algebra.adjoin_singleton_eq_range_aeval, derivative_map, ev] at k
  obtain ⟨U, k⟩ := k
  obtain ⟨U, rfl⟩ := map_surjective ρ hρ U
  exact ⟨_, k.symm.trans (ev U)⟩

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem aux_sym_2804 {F R σ : Type} [Field F] [CommRing R] (O : ValuationSubring F) (φ : MvPolynomial σ F →+* R)
    (inj : Function.Injective φ) (G : MvPolynomial σ F) (h : (φ.comp (MvPolynomial.map O.subtype)).IsIntegralElem (φ G)) :
    ∃ G', MvPolynomial.map O.subtype G' = G := by
  obtain ⟨U, a, k⟩ := h
  rw [← hom_eval₂, map_eq_zero_iff _ inj] at k
  have i : IsIntegral (MvPolynomial σ O) G := ⟨U, a, k⟩
  rw [G.as_sum]
  refine sum_mem (S := (MvPolynomial.map O.subtype).range) fun n _ => ?_
  obtain ⟨c, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (MvPolynomial.isIntegral_iff_isIntegral_coeff.1 i n)
  exact ⟨MvPolynomial.monomial n c, by rw [MvPolynomial.map_monomial, ← e]; rfl⟩

variable {T : aux_sym_6157}
theorem sum_lem_142 {ι : Type} {j : ℕ} (t : Finset ι) (f : ι → T.R) (h : ∀ i ∈ t, T.aux_sym_235 j (f i)) : T.aux_sym_235 j (∑ i ∈ t, f i) :=
  fun s x => by simp only [map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i k => h i k s x
theorem aux_lem_7984 (a : ℤ) {f : T.R} (h : T.aux_sym_235 1 f) : T.aux_sym_235 1 (a * f) := by
  simpa using aux_lem_10103 (alg_hom_lem_50 (T := T) (a : aux_sym_4014)) h

theorem hom {σ : Type} (x : σ → T.R) (hx : ∀ i, T.aux_sym_235 1 (x i)) (θ : T.R) (hθ : T.aux_sym_235 1 θ)
    [IsIntegrallyClosed (Algebra.adjoin aux_sym_4014 (Set.range x))] (i : IsIntegral (Algebra.adjoin aux_sym_4014 (Set.range x)) θ) :
    T.aux_sym_235 ((minpoly (Algebra.adjoin aux_sym_4014 (Set.range x)) θ).natDegree - 1)
      (aeval θ (minpoly (Algebra.adjoin aux_sym_4014 (Set.range x)) θ).derivative) := by
  have co : ∀ q ∈ Algebra.adjoin aux_sym_4014 (Set.range x), ∀ j, (T.aux_sym_9676 q).coeff j ∈ Algebra.adjoin aux_sym_4014 (Set.range x) := fun q k => by
    induction k using Algebra.adjoin_induction with
    | mem y k =>
      obtain ⟨i, rfl⟩ := k
      intro j
      rw [aux_eq_lem_15515 (hx i), coeff_monomial]
      split_ifs
      exacts [Algebra.subset_adjoin ⟨i, rfl⟩, zero_mem _]
    | algebraMap c =>
      intro j
      rw [aux_eq_lem_15515 (alg_hom_lem_50 c), coeff_monomial]
      split_ifs
      exacts [Subalgebra.algebraMap_mem _ c, zero_mem _]
    | add a b _ _ ha hb => intro j; rw [map_add, coeff_add]; exact add_mem (ha j) (hb j)
    | mul a b _ _ ha hb => intro j; rw [map_mul, coeff_mul]; exact sum_mem fun n _ => mul_mem (ha _) (hb _)
  generalize Algebra.adjoin aux_sym_4014 (Set.range x) = B at *
  have aux_sym_3042 := minpoly.monic i
  have q0 := minpoly.aeval B θ
  have aux_sym_6281 := fun U => minpoly.IsIntegrallyClosed.degree_le_of_ne_zero (R := B) (s := θ) (p := U)
  generalize minpoly B θ = Q at *
  have aux_sym_9569 : ∀ n, T.aux_sym_235 n (θ ^ n) := fun n => by simpa using aux_lem_17953 hθ n
  let q : ℕ → B := fun n => ⟨_, co _ (Q.coeff n).2 (Q.natDegree - n)⟩
  rw [aeval_eq_sum_range, Finset.sum_range_succ, aux_sym_3042.coeff_natDegree, one_smul] at q0
  have aux_sym_1323 : ∑ n ∈ Finset.range Q.natDegree, q n • θ ^ n + θ ^ Q.natDegree = 0 := by
    have := congrArg (fun f => (T.aux_sym_9676 f).coeff Q.natDegree) q0
    simp only [map_add, map_sum, coeff_add, finset_sum_coeff, map_zero, coeff_zero] at this
    rw [aux_eq_lem_15515 (aux_sym_9569 _), coeff_monomial, if_pos rfl] at this
    rw [← this]
    congr 1
    refine Finset.sum_congr rfl fun n k => ?_
    rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul, aux_eq_lem_15515 (aux_sym_9569 n)]
    conv_rhs => rw [← Nat.sub_add_cancel (Finset.mem_range.1 k).le, coeff_mul_monomial]
  have u0 : ∑ n ∈ Finset.range Q.natDegree, monomial n (Q.coeff n - q n) = 0 := by
    by_contra n0
    refine (aux_sym_6281 _ n0 ?_).not_gt ?_
    · simp only [map_sum, aeval_monomial, ← Algebra.smul_def, sub_smul, Finset.sum_sub_distrib]
      rw [eq_neg_of_add_eq_zero_left q0, eq_neg_of_add_eq_zero_left aux_sym_1323, sub_self]
    · rw [degree_eq_natDegree aux_sym_3042.ne_zero]
      refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun n k => ?_)
      exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast Finset.mem_range.1 k)
  have dq : ∀ n, T.aux_sym_235 (Q.natDegree - n) (Q.coeff n).1 := fun n => by
    rcases lt_trichotomy n Q.natDegree with k | k | k
    · have := congrArg (coeff · n) u0
      simp only [finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, k, if_true, coeff_zero] at this
      rw [sub_eq_zero.1 this]
      exact coeff_lem_24 _ _
    · rw [k, aux_sym_3042.coeff_natDegree, Nat.sub_self]; exact aux_lem_24031 T
    · rw [coeff_eq_zero_of_natDegree_lt k]; exact aux_lem_31994 T _
  rw [aeval_eq_sum_range]
  refine sum_lem_142 _ _ fun n k => ?_
  have aux_sym_5336 := natDegree_derivative_le Q
  have aux_sym_5555 := Finset.mem_range.1 k
  have := aux_lem_10103 (aux_lem_10103 (dq (n + 1)) (alg_hom_lem_50 (T := T) ((n : aux_sym_4014) + 1))) (aux_sym_9569 n)
  rw [show Q.natDegree - (n + 1) + 0 + n = Q.natDegree - 1 by omega] at this
  simpa [coeff_derivative, Subalgebra.smul_def] using this

theorem aux_lem_18122 {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {a : m.A V ⊤} (h : a ∈ m.aux_sym_251 V ⊤) :
    ∃ c ∈ maximalIdeal (V.comap (algebraMap aux_sym_4014 ℂ)), ∃ b ∈ m.A V ⊤, a.1 = algebraMap aux_sym_4014 T.R c.1 * b := by
  induction h using Submodule.span_induction with
  | mem a k =>
    obtain ⟨c, k, e⟩ := k
    exact ⟨⟨c, (V.valuation_le_one_iff _).1 k.le⟩, (ValuationSubring.valuation_lt_one_iff _ _).2 ((comap_iff_of_ring_hom_lem_10 V _ c).2 k), 1,
      one_mem _, by rw [e, mul_one]⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add a a' _ _ ha ha' =>
    obtain ⟨c, k, b, hb, e⟩ := ha
    obtain ⟨c', k', b', hb', e'⟩ := ha'
    rcases ValuationRing.dvd_total c c' with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨c, k, b + algebraMap aux_sym_4014 T.R t.1 * b', add_mem hb (mul_mem (m.aux_sym_3826 t.2) hb'), by
        rw [Subring.coe_add, e, e', MulMemClass.coe_mul, map_mul]; ring⟩
    · exact ⟨c', k', algebraMap aux_sym_4014 T.R t.1 * b + b', add_mem (mul_mem (m.aux_sym_3826 t.2) hb) hb', by
        rw [Subring.coe_add, e, e', MulMemClass.coe_mul, map_mul]; ring⟩
  | smul t a _ ha =>
    obtain ⟨c, k, b, hb, e⟩ := ha
    exact ⟨c, k, t.1 * b, mul_mem t.2 hb, by rw [smul_eq_mul, Subring.coe_mul, e]; ring⟩

theorem aux_sym_347 {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {σ : Type} [Finite σ] (x : σ → T.R) (xA : ∀ i, x i ∈ m.A V ⊤) (θ : m.A V ⊤)
    (aux_sym_5436 : AlgebraicIndependent aux_sym_4014 x) [IsIntegrallyClosed (Algebra.adjoin aux_sym_4014 (Set.range x))] (A₀ : Subring T.R)
    (le : ∀ S : Subring T.R, (∀ c : aux_sym_4014, (c : ℂ) ∈ V → algebraMap aux_sym_4014 T.R c ∈ S) → (∀ i, x i ∈ S) → A₀ ≤ S)
    (aux_sym_2279 : ∀ i, IsIntegral A₀ (m.z i)) (h_step_35684 : IsIntegral A₀ θ.1) (hD : ∀ D : m.A V ⊤, D.1 = aeval θ.1 (minpoly A₀ θ.1).derivative →
      D ∉ m.aux_sym_251 V ⊤ ∧ ∀ i, D.1 * m.z i ∈ Algebra.adjoin A₀ {θ.1}) {κ : Type} [Field κ] (r : m.A V ⊤ →+* κ) (hr : aux_sym_6687 r) :
    ∃ D' : m.A V ⊤, D'.1 = aeval θ.1 (minpoly (Algebra.adjoin aux_sym_4014 (Set.range x)) θ.1).derivative ∧ r D' ≠ 0 ∧
      ∀ b, r.IsIntegralElem b → ∃ c : m.A V ⊤, r D' * b = r c := by
  let O := V.comap (algebraMap aux_sym_4014 ℂ)
  let φ : MvPolynomial σ aux_sym_4014 →+* T.R := (MvPolynomial.aeval x : MvPolynomial σ aux_sym_4014 →ₐ[aux_sym_4014] T.R)
  have h_step_45438 : Function.Injective φ := aux_sym_5436
  let φ' : MvPolynomial σ O →+* T.R := φ.comp (MvPolynomial.map O.subtype)
  have h_step_16198 : ∀ c : O, φ' (.C c) = algebraMap aux_sym_4014 T.R c.1 := fun c => by simp [φ', φ]
  have h_step_23516 : ∀ i, φ' (.X i) = x i := fun i => by simp [φ', φ]
  have h_step_17154 : ∀ G, φ' G ∈ m.A V ⊤ := fun G => by
    induction G using MvPolynomial.induction_on with
    | C c => exact h_step_16198 c ▸ m.aux_sym_3826 c.2
    | add a b ha hb => exact map_add φ' a b ▸ add_mem ha hb
    | mul_X a i ha => rw [map_mul, h_step_23516]; exact mul_mem ha (xA i)
  let ψ : MvPolynomial σ O →+* m.A V ⊤ := φ'.codRestrict _ h_step_17154
  have h_step_16487 : ∀ U : (MvPolynomial σ O)[X], ∀ a : m.A V ⊤, (U.eval₂ ψ a).1 = U.eval₂ φ' a.1 := fun U a =>
    hom_eval₂ U ψ (m.A V ⊤).subtype a
  have l1 : A₀ ≤ φ'.range := le _ (fun c k => ⟨.C ⟨c, k⟩, h_step_16198 _⟩) fun i => ⟨_, h_step_23516 i⟩
  have aux_sym_4565 : ∀ U : T.R[X], U.Monic → (∀ n, U.coeff n ∈ φ'.range) → ∃ U' : (MvPolynomial σ O)[X], U'.map φ' = U ∧ U'.Monic :=
    fun U a k => let ⟨U', e, _, b⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := φ') U).2 k) a; ⟨U', e, b⟩
  have up : ∀ f, IsIntegral A₀ f → φ'.IsIntegralElem f := fun f ⟨U, a, k⟩ => by
    obtain ⟨U', e, b⟩ := aux_sym_4565 (U.map A₀.subtype) (a.map _) fun n => by rw [coeff_map]; exact l1 (U.coeff n).2
    exact ⟨U', b, by rw [eval₂_eq_eval_map, e, eval_map]; exact k⟩
  have iA : ∀ f ∈ m.A V ⊤, φ'.IsIntegralElem f := by
    letI := φ'.toAlgebra
    exact m.aux_sym_4136 (S := (integralClosure (MvPolynomial σ O) T.R).toSubring)
      (fun c k => h_step_16198 ⟨c, k⟩ ▸ (isIntegral_algebraMap (x := (.C ⟨c, k⟩ : MvPolynomial σ O)))) fun i => up _ (aux_sym_2279 i)
  have h_step_55266 : ψ.IsIntegral := fun a => let ⟨U, b, k⟩ := iA a.1 a.2; ⟨U, b, Subtype.ext ((h_step_16487 U a).trans k)⟩
  have aux_sym_5923 : ∀ f ∈ Algebra.adjoin aux_sym_4014 (Set.range x), φ'.IsIntegralElem f → f ∈ φ'.range := fun f k i => by
    rw [Algebra.adjoin_range_eq_range_aeval] at k
    obtain ⟨G, rfl⟩ := k
    obtain ⟨G', rfl⟩ := aux_sym_2804 O φ h_step_45438 G i
    exact ⟨G', rfl⟩
  have aux_sym_1247 : A₀ ≤ (Algebra.adjoin aux_sym_4014 (Set.range x)).toSubring :=
    le _ (fun c _ => Subalgebra.algebraMap_mem _ c) fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  generalize Algebra.adjoin aux_sym_4014 (Set.range x) = B at *
  let j : A₀ →+* B := A₀.subtype.codRestrict B fun a => aux_sym_1247 a.2
  have aux_sym_641 : (algebraMap B T.R).comp j = algebraMap A₀ T.R := rfl
  have h_step_23197 : IsIntegral B θ.1 := h_step_35684.map_of_comp_eq j (.id _) rfl
  obtain ⟨H, hH⟩ := minpoly.isIntegrallyClosed_dvd h_step_23197 (p := (minpoly A₀ θ.1).map j)
    (by rw [aeval_def, eval₂_map, aux_sym_641]; exact minpoly.aeval A₀ θ.1)
  have aux_sym_3042 := minpoly.monic h_step_23197
  have q0 := minpoly.aeval B θ.1
  have mp := minpoly.monic h_step_35684
  generalize minpoly B θ.1 = Q at *
  generalize minpoly A₀ θ.1 = P at *
  have aux_sym_442 : H.Monic := aux_sym_3042.of_mul_monic_left (hH ▸ mp.map j)
  have e1 : P.map (algebraMap A₀ T.R) = Q.map (algebraMap B T.R) * H.map (algebraMap B T.R) := by
    rw [← Polynomial.map_mul, ← hH, Polynomial.map_map, aux_sym_641]
  have lq : ∀ U : B[X], U.Monic → U.map (algebraMap B T.R) ∣ P.map (algebraMap A₀ T.R) →
      ∃ U' : (MvPolynomial σ O)[X], U'.map φ' = U.map (algebraMap B T.R) ∧ U'.Monic := fun U a k =>
    aux_sym_4565 _ (a.map _) fun n => aux_sym_5923 _ (by rw [coeff_map]; exact (U.coeff n).2) (up _ (isIntegral_coeff_of_dvd P _ mp (a.map _) k n))
  obtain ⟨Q', eq, h_step_54175⟩ := lq Q aux_sym_3042 ⟨_, e1⟩
  obtain ⟨H', aux_sym_8600, -⟩ := lq H aux_sym_442 ⟨_, e1.trans (mul_comm _ _)⟩
  have ae : ∀ {S : Type} [CommRing S] [Algebra S T.R] (U : S[X]), aeval θ.1 U = (U.map (algebraMap S T.R)).eval θ.1 :=
    fun U => by rw [aeval_def, eval_map]
  rw [ae] at q0
  obtain ⟨d0, aux_sym_9322⟩ := hD ((Q'.derivative * H').eval₂ ψ θ) (by
    rw [h_step_16487, ae, eval₂_eq_eval_map, ← derivative_map, e1, Polynomial.map_mul, ← derivative_map, eq, aux_sym_8600, derivative_mul, eval_add,
      eval_mul (p := Q.map _), q0, zero_mul, add_zero])
  have d1 : r ((Q'.derivative * H').eval₂ ψ θ) ≠ 0 := mt (hr.1 _).1 d0
  have d2 : r (Q'.derivative.eval₂ ψ θ) ≠ 0 := fun k => d1 (by rw [eval₂_mul, map_mul, k, zero_mul])
  let l₀ : ResidueField O →+* κ := Ideal.Quotient.lift _ (r.comp (ψ.comp MvPolynomial.C)) fun c k =>
    (hr.1 _).2 (aux_sym_6412.mem_of_alg_hom_complex_lem_3 ((comap_iff_of_ring_hom_lem_10 V _ c.1).1 ((O.valuation_lt_one_iff c).1 k)) _ (h_step_16198 c))
  let l : MvPolynomial σ (ResidueField O) →+* κ := MvPolynomial.eval₂Hom l₀ fun i => r (ψ (.X i))
  have aux_sym_6104 := MvPolynomial.map_surjective (σ := σ) (residue O) residue_surjective
  have e : l.comp (MvPolynomial.map (residue O)) = r.comp ψ := MvPolynomial.ringHom_ext
    (fun c => by simp only [l, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]; rfl)
    fun i => by simp only [l, RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
  have aux_sym_3 := MvPolynomial.map_injective (σ := σ) O.subtype Subtype.val_injective
  have li : Function.Injective l := (injective_iff_map_eq_zero l).2 fun G k => by
    obtain ⟨G, rfl⟩ := aux_sym_6104 G
    obtain ⟨c, hc, b, hb, aux_sym_5336⟩ := aux_lem_18122 ((hr.1 (ψ G)).1 ((RingHom.congr_fun e G).symm.trans k))
    replace aux_sym_5336 : φ' G = algebraMap aux_sym_4014 T.R c.1 * b := aux_sym_5336
    by_cases c0 : c.1 = 0
    · have : G = 0 := (h_step_45438.comp aux_sym_3) (show φ' G = φ' 0 by rw [aux_sym_5336, c0, map_zero, map_zero, zero_mul])
      rw [this, map_zero]
    have aux_sym_5555 : φ (.C c.1⁻¹ * MvPolynomial.map O.subtype G) = b := by
      rw [map_mul, show φ (MvPolynomial.map O.subtype G) = _ from aux_sym_5336, show φ (.C c.1⁻¹) = algebraMap aux_sym_4014 T.R c.1⁻¹ by simp [φ],
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ c0, map_one, one_mul]
    obtain ⟨G', aux_sym_3657⟩ := aux_sym_2804 O φ h_step_45438 _ (aux_sym_5555 ▸ iA b hb)
    have : G = .C c * G' := (h_step_45438.comp aux_sym_3) (show φ' G = φ' _ by
      rw [map_mul, h_step_16198, aux_sym_5336, ← aux_sym_5555, ← aux_sym_3657]; rfl)
    rw [this, map_mul, MvPolynomial.map_C, (residue_eq_zero_iff c).2 hc, map_zero, zero_mul]
  refine ⟨Q'.derivative.eval₂ ψ θ, by rw [h_step_16487, ae, eval₂_eq_eval_map, ← derivative_map, ← derivative_map, eq], d2,
    aux_sym_216 ψ r _ l aux_sym_6104 li e h_step_55266 θ Q' h_step_54175 (Subtype.ext (by rw [h_step_16487, eval₂_eq_eval_map, eq]; exact q0)) d2 fun L hL y => ?_⟩
  have s1 : ∀ f ∈ Algebra.adjoin A₀ {θ.1}, f ∈ (eval₂RingHom φ' θ.1).range := fun f k => by
    induction k using Algebra.adjoin_induction with
    | mem y k => exact ⟨X, (eval₂_X _ _).trans k.symm⟩
    | algebraMap c => exact let ⟨G, k⟩ := l1 c.2; ⟨C G, (eval₂_C _ _).trans k⟩
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  have s2 : m.A V ⊤ ≤ (L.toSubring.comap r).map (m.A V ⊤).subtype := by
    refine m.aux_sym_4136 (fun c k => ⟨_, hL (C (.C ⟨c, k⟩)), (h_step_16487 _ _).trans ((eval₂_C _ _).trans (h_step_16198 _))⟩) fun i => ⟨aux_sym_5491 m V i, ?_, rfl⟩
    obtain ⟨U, k⟩ := s1 _ (aux_sym_9322 i)
    have aux_sym_5336 : U.eval₂ ψ θ = (Q'.derivative * H').eval₂ ψ θ * aux_sym_5491 m V i := Subtype.ext ((h_step_16487 _ _).trans k)
    have aux_sym_5555 := div_mem (hL U) (hL (Q'.derivative * H'))
    rwa [aux_sym_5336, map_mul, mul_div_cancel_left₀ _ d1] at aux_sym_5555
  have aux_sym_7098 : ∀ a, r a ∈ L := fun a => by
    obtain ⟨a', k, e⟩ := s2 a.2
    exact (Subtype.ext e : a' = a) ▸ k
  obtain ⟨a, a', rfl⟩ := hr.2 y
  exact div_mem (aux_sym_7098 a) (aux_sym_7098 a')

theorem aux_lem_2323 : ringHomDef_131 := by
  intro T m K π s _
  by_cases h : ∃ K' V p, m.aux_sym_8606 V K' π s p
  swap
  · exact ⟨0, 0, aux_lem_31994 T 0, fun K' V p _ _ g => (h ⟨K', V, p, g⟩).elim⟩
  obtain ⟨K₁, V₁, p₁, g₁⟩ := h
  let x := π.map (Int.cast : ℤ → T.R) *ᵥ m.z
  have aux_sym_5436 : AlgebraicIndependent aux_sym_4014 x := g₁.aux_sym_9531.1
  haveI : IsIntegrallyClosed (Algebra.adjoin aux_sym_4014 (Set.range x)) := IsIntegrallyClosed.of_equiv aux_sym_5436.aevalEquiv.toRingEquiv
  have le : ∀ V K' (S : Subring T.R), (∀ c : aux_sym_4014, (c : ℂ) ∈ V → algebraMap aux_sym_4014 T.R c ∈ S) → (∀ i, x i ∈ S) →
      Subring.closure ((T.aux_sym_2745 V K' : Set T.R) ∪ Set.range x) ≤ S := fun V K' S c z =>
    Subring.closure_le.2 (by rintro _ (⟨b, a, rfl⟩ | ⟨i, rfl⟩); exacts [c b a.1, z i])
  have h_step_35684 : ∀ S : Subring T.R, (∀ i, IsIntegral S (m.z i)) → IsIntegral S (∑ i, s i • m.z i) := fun S k =>
    sum_mem (S := integralClosure S T.R) fun i _ => zsmul_mem (k i) _
  refine ⟨_, _, hom x (fun i => sum_lem_142 _ _ fun j _ => aux_lem_7984 (π i j) (m.aux_sym_7014 j)) (∑ i, s i • m.z i)
    (sum_lem_142 _ _ fun j _ => zsmul_eq_mul (m.z j) (s j) ▸ aux_lem_7984 (s j) (m.aux_sym_7014 j)) ?_, fun K' V p _ _ g κ _ r hr => ?_⟩
  · have l := le V₁ K₁ (Algebra.adjoin aux_sym_4014 (Set.range x)).toSubring (fun c _ => Subalgebra.algebraMap_mem _ c)
      fun i => Algebra.subset_adjoin ⟨i, rfl⟩
    exact (h_step_35684 _ g₁.aux_sym_9531.2.1).map_of_comp_eq ((Subring.subtype _).codRestrict _ fun a => l a.2) (.id _) rfl
  · exact aux_sym_347 x (fun i => sum_mem fun j _ => mul_mem (intCast_mem _ (π i j)) (m.aux_mem_lem_1810 V j))
      ⟨_, sum_mem fun i _ => zsmul_mem (m.aux_mem_lem_1810 V i) (s i)⟩ aux_sym_5436 _ (le V K') g.aux_sym_9531.2.1 (h_step_35684 _ g.aux_sym_9531.2.1) g.aux_sym_9531.2.2 r hr

theorem aux_decl_449 : ringHomDef_169 := aux_lem_2019 aux_lem_2323

end aux_sym_6671.AuxNs64.aux_sym_2428
