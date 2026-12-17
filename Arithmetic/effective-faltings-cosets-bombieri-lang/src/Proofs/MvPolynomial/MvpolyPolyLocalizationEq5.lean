module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation76

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs2543
open Polynomial

namespace AuxNs294
universe u

theorem eq_of_ring_hom_lem {B : Type*} [CommRing B] [Algebra ℚ B] (φ : aux_sym_3199 →+* B) (h : aux_sym_3199) :
    φ h = aevalAeval (φ (C X)) (φ X) h := by
  have : φ.toRatAlgHom = aevalAeval (φ (C X)) (φ X) := by
    rw [← (aevalAevalEquiv ℚ B).apply_symm_apply φ.toRatAlgHom]
    rfl
  exact congrArg (fun g : aux_sym_3199 →ₐ[ℚ] B => g h) this

theorem aux_eq_lem_4406 {B B' : Type*} [CommRing B] [CommRing B'] [Algebra ℚ B] [Algebra ℚ B']
    (φ : B →+* B') (v c : B) (Φ : aux_sym_3199) : φ (aevalAeval v c Φ) = aevalAeval (φ v) (φ c) Φ := by
  have := eq_of_ring_hom_lem (φ.comp (aevalAeval v c : aux_sym_3199 →ₐ[ℚ] B).toRingHom) Φ
  simpa [aevalAeval_X] using this

theorem aeval_lem {B B' : Type*} [CommRing B] [CommRing B'] [Algebra ℚ B] [Algebra ℚ B']
    (φ : B →+* B') (v : B) (p : ℚ[X]) : φ (aeval v p) = aeval (φ v) p := by
  simpa [aevalAeval_C] using aux_eq_lem_4406 φ v 0 (C p)

theorem aux_sym_4299 (h : aux_sym_3199) (z : ℚ × ℚ) : ev h z = aevalAeval z.1 z.2 h := by
  rw [coe_aevalAeval_eq_evalEval]; rfl

theorem aux_lem_14851 {L : Type*} [Field L] [Algebra ℚ L] {w : L} (hw : Transcendental ℚ w)
    {a b : ℚ} (hab : a ≠ b) : Transcendental ℚ ((w - a) / (w - b)) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have hq : ∀ q : ℚ, IsAlgebraic ℚ (q : L) := fun q => by
    simpa using isAlgebraic_algebraMap (R := ℚ) (A := L) q
  have hb : w - b ≠ 0 := fun h => hw (by rw [sub_eq_zero.1 h]; exact hq b)
  intro hu
  have hu1 : (w - a) / (w - b) - 1 ≠ 0 := by
    rw [div_sub_one hb, div_ne_zero_iff]
    exact ⟨by rw [sub_sub_sub_cancel_left, sub_ne_zero, Ne, Rat.cast_inj]; exact hab.symm, hb⟩
  have key : w = (b * ((w - a) / (w - b)) - a) / ((w - a) / (w - b) - 1) := by
    rw [eq_div_iff hu1]; field_simp; ring
  rw [← mem_algebraicClosure_iff] at hu
  apply hw
  rw [key, ← mem_algebraicClosure_iff]
  have hqm : ∀ q : ℚ, (q : L) ∈ algebraicClosure ℚ L := fun q => mem_algebraicClosure_iff.2 (hq q)
  exact div_mem (sub_mem (mul_mem (hqm b) hu) (hqm a)) (sub_mem hu (one_mem _))

theorem localization_of_ring_hom_lem {D F : Type*} [CommRing D] [Field F] (s : D) (g : D →+* F)
    (hg : IsUnit (g s)) :
    IsLocalization.Away.lift (S := Localization.Away s) s hg (IsLocalization.Away.invSelf s) =
      (g s)⁻¹ := by
  have := congrArg (IsLocalization.Away.lift (S := Localization.Away s) s hg)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away s) s)
  rw [map_mul, map_one, IsLocalization.Away.lift_eq] at this
  exact eq_inv_of_mul_eq_one_right this

theorem aux_lem_385 {D K : Type u} [CommRing D] [Algebra ℚ D] [Field K]
    (ι : D →+* K) (hι : Function.Injective ι) (e : D →+* ℚ) (s : D) (hs : e s ≠ 0) :
    ∃ (O : Type u) (_ : CommRing O) (_ : Algebra ℚ O) (j : O →+* K) (ε : O →+* ℚ) (g : D →+* O)
      (σ : O), Function.Injective j ∧ (∀ r, j (g r) = ι r) ∧ (∀ r, ε (g r) = e r) ∧
      j σ = (ι s)⁻¹ ∧ ε σ = (e s)⁻¹ := by
  have hs0 : s ≠ 0 := fun h => hs (by rw [h, map_zero])
  have h_step_48926 : IsUnit (ι s) := (map_ne_zero_iff ι hι |>.2 hs0).isUnit
  let j := IsLocalization.Away.lift (S := Localization.Away s) s h_step_48926
  let ε := IsLocalization.Away.lift (S := Localization.Away s) s hs.isUnit
  refine ⟨Localization.Away s, inferInstance, inferInstance, j, ε, algebraMap D _,
    IsLocalization.Away.invSelf s, ?_, IsLocalization.Away.lift_eq s h_step_48926,
    IsLocalization.Away.lift_eq s hs.isUnit, localization_of_ring_hom_lem s ι h_step_48926,
    localization_of_ring_hom_lem s e hs.isUnit⟩
  refine (IsLocalization.lift_injective_iff _).2 fun r r' => ⟨fun h => ?_, fun h => ?_⟩
  · simpa [j, IsLocalization.Away.lift_eq] using congrArg j h
  · rw [hι h]

theorem aux_ne_zero_lem_873 (Φ : aux_sym_3199) (hΦ : Φ ≠ 0) :
    ∃ (k : ℕ) (Ψ : aux_sym_3199), Φ = C (X ^ k) * Ψ ∧ Ψ.map (evalRingHom 0) ≠ 0 := by
  obtain ⟨r, hr, hrX⟩ := Φ.content.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (by rwa [Ne, content_eq_zero_iff]) 0
  refine ⟨rootMultiplicity 0 Φ.content, C r * Φ.primPart, ?_, ?_⟩
  · conv_lhs => rw [Φ.eq_C_content_mul_primPart, hr]
    simp [mul_assoc]
  · intro h0
    have hr0 : r.eval 0 ≠ 0 := by
      rwa [map_zero, sub_zero, X_dvd_iff, coeff_zero_eq_eval_zero] at hrX
    have h1 : Φ.primPart.map (evalRingHom 0) = 0 := by
      rw [Polynomial.map_mul, map_C, mul_eq_zero] at h0
      simpa [hr0] using h0
    have hdvd : C X ∣ Φ.primPart := (C_dvd_iff_dvd_coeff _ _).2 fun i => by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]
      simpa using congrArg (coeff · i) h1
    exact not_isUnit_X (Φ.isPrimitive_primPart _ hdvd)

theorem aux_lem_5575 {L : Type*} [Field L] [Algebra ℚ L] (u θ : L) (Φ : aux_sym_3199) (hΦ : Φ ≠ 0)
    (h : aevalAeval u θ Φ = 0) : ∃ d : ℚ[X], d ≠ 0 ∧ ∃ R : aux_sym_3199, R.Monic ∧ Irreducible R ∧
      1 ≤ R.natDegree ∧ aevalAeval u (θ * aeval u d) R = 0 ∧
      (R.natDegree = 1 → ∃ n : ℚ[X], θ * aeval u d = aeval u n) := by
  let _ : Algebra ℚ[X] L := (aeval u).toRingHom.toAlgebra
  have aux_sym_5060 : ∀ p : ℚ[X], algebraMap ℚ[X] L p = aeval u p := fun _ => rfl
  have heval : ∀ (t : L) (Ψ : aux_sym_3199), aevalAeval u t Ψ = Polynomial.aeval t Ψ := by
    intro t Ψ
    induction Ψ using Polynomial.induction_on with
    | C p => simp [aux_sym_5060]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial n p ih => simp [aux_sym_5060, pow_succ]
  have halg : IsAlgebraic ℚ[X] θ := ⟨Φ, hΦ, (heval θ Φ) ▸ h⟩
  obtain ⟨d, hd, hint⟩ := halg.exists_integral_multiple
  have hθ : d • θ = θ * aeval u d := by rw [Algebra.smul_def, aux_sym_5060, mul_comm]
  rw [hθ] at hint
  refine ⟨d, hd, minpoly ℚ[X] _, minpoly.monic hint, minpoly.irreducible hint,
    minpoly.natDegree_pos hint, by rw [heval]; exact minpoly.aeval _ _, fun h1 => ?_⟩
  have := minpoly.aeval ℚ[X] (θ * aeval u d)
  rw [(minpoly.monic hint).eq_X_add_C h1] at this
  refine ⟨-(minpoly ℚ[X] (θ * aeval u d)).coeff 0, ?_⟩
  simp only [map_add, aeval_X, aeval_C, aux_sym_5060, map_neg] at this ⊢
  linear_combination this

theorem mvpoly_aeval_eq_lem_106 {L : Type*} [CommRing L] [Algebra ℚ L] (v c : L)
    (M : MvPolynomial (Fin 2) ℚ) :
    aevalAeval v c ((Bivariate.equivMvPolynomial ℚ).symm M) = MvPolynomial.aeval ![v, c] M := by
  have : (aevalAeval v c).comp
      ((Bivariate.equivMvPolynomial ℚ).symm : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] aux_sym_3199)
      = MvPolynomial.aeval ![v, c] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp
  exact congrArg (fun g : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L => g M) this

theorem aux_lem_19490 {L : Type*} [CommRing L] [Algebra ℚ L] (v c : L) (Φ : aux_sym_3199)
    (hΦ : Φ ≠ 0) (h : aevalAeval v c Φ = 0) : ¬ AlgebraicIndependent ℚ ![v, c] := by
  intro hind
  rw [algebraicIndependent_iff] at hind
  have := hind (Bivariate.equivMvPolynomial ℚ Φ)
    (by rw [← mvpoly_aeval_eq_lem_106, AlgEquiv.symm_apply_apply, h])
  exact hΦ (by simpa using this)

theorem aux_lem_4896 {L : Type*} [Field L] [Algebra ℚ L] (x y : L) (G : aux_sym_3199) (hG : G ≠ 0)
    (hxy : aevalAeval x y G = 0)
    (hgen : ∀ k : L, ∃ p q : aux_sym_3199, aevalAeval x y q ≠ 0 ∧ k * aevalAeval x y q = aevalAeval x y p)
    (v c : L) : ∃ Φ : aux_sym_3199, Φ ≠ 0 ∧ aevalAeval v c Φ = 0 := by
  classical
  set S := Algebra.adjoin ℚ ({x, y} : Set L)
  have hmem : ∀ q : aux_sym_3199, aevalAeval x y q ∈ S := fun q => by
    have hx : x ∈ S := Algebra.subset_adjoin (by simp)
    have hy : y ∈ S := Algebra.subset_adjoin (by simp)
    have : aevalAeval x y q = (S.val : S →+* L) (aevalAeval ⟨x, hx⟩ ⟨y, hy⟩ q) :=
      (aux_eq_lem_4406 (S.val : S →+* L) ⟨x, hx⟩ ⟨y, hy⟩ q).symm
    rw [this]
    exact Subtype.prop _
  have : Algebra.IsAlgebraic S L := ⟨fun k => by
    obtain ⟨p, q, hq, hk⟩ := hgen k
    refine ⟨C ⟨_, hmem q⟩ * X - C ⟨_, hmem p⟩, fun h0 => hq ?_, ?_⟩
    · have := congrArg (coeff · 1) h0
      simpa using congrArg Subtype.val this
    · rw [map_sub, map_mul, aeval_C, aeval_C, aeval_X]
      change aevalAeval x y q * k - aevalAeval x y p = 0
      rw [← hk, mul_comm, sub_self]⟩
  have : FaithfulSMul ℚ L :=
    (faithfulSMul_iff_algebraMap_injective ℚ L).mpr (algebraMap ℚ L).injective
  obtain ⟨t, aux_sym_1270, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) ({x, y} : Set L)
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  have hind : AlgebraicIndependent ℚ ![v, c] := by
    rw [algebraicIndependent_iff]
    intro M hM
    by_contra aux_sym_7333
    exact aux_sym_8036 _ (fun h => aux_sym_7333 ((Bivariate.equivMvPolynomial ℚ).symm.injective
      (h.trans (map_zero _).symm))) (by rw [mvpoly_aeval_eq_lem_106, hM])
  have h2 : (2 : Cardinal) ≤ Cardinal.mk t := by
    have := hind.lift_cardinalMk_le_trdeg
    rw [ht.cardinalMk_eq_trdeg]
    simpa using this
  obtain ⟨a, b, hab⟩ := Cardinal.two_le_iff.1 h2
  have h_step_51727 : AlgebraicIndependent ℚ ![a.1, b.1] := by
    have := ht.1.comp ![a, b] (by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
    convert this using 1
    ext i; fin_cases i <;> rfl
  have ha := aux_sym_1270 a.2
  have hb := aux_sym_1270 b.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact hab (Subtype.ext (ha.trans hb.symm))
  · rw [ha, hb] at h_step_51727
    exact aux_lem_19490 x y G hG hxy h_step_51727
  · rw [ha, hb] at h_step_51727
    refine aux_lem_19490 y x (Bivariate.swap G) (by simpa using hG) ?_ h_step_51727
    rw [Bivariate.aevalAeval_swap, hxy]
  · exact hab (Subtype.ext (ha.trans hb.symm))

theorem aux_eq_lem_7596 (h : aux_sym_3199) (q : ℚ) (z : ℚ × ℚ) : ev (h - C (C q)) z = ev h z - q := by
  simp [ev]

theorem eval_eq_lem_121 (x t : ℚ) (Ψ : aux_sym_3199) :
    Ψ.evalEval x t = (Ψ.map (evalRingHom x)).eval t := by
  induction Ψ using Polynomial.induction_on with
  | C p => simp [evalEval_C]
  | add p q hp hq => simp [hp, hq]
  | monomial n p ih => simp [evalEval_C, pow_succ]

end AuxNs294

open AuxNs294 in
theorem aux_sym_2013 : AuxNs294 := by
  intro f G a b hG hab
  classical
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hG.prime
  let A := AdjoinRoot G
  let K := FractionRing A
  let ι : aux_sym_3199 →+* K := (algebraMap A K).comp (AdjoinRoot.mk G)
  have hAK : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  set x : K := ι (C X) with hx
  set y : K := ι X with hy
  set w : K := ι f with hw
  have hι : ∀ h, ι h = aevalAeval x y h := fun h => eq_of_ring_hom_lem ι h
  have h_step_16929 : ∀ q : ℚ, ι (C (C q)) = q := fun q => by
    rw [hι]; simp
  have hT : ∀ v c : K, ∃ Φ : aux_sym_3199, Φ ≠ 0 ∧ aevalAeval v c Φ = 0 := by
    refine aux_lem_4896 x y G hG.ne_zero ?_ ?_
    · rw [← hι]
      change algebraMap A K (AdjoinRoot.mk G G) = 0
      rw [AdjoinRoot.mk_self, map_zero]
    · intro k
      obtain ⟨⟨a', s', hs'⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) k
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a'
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective s'
      refine ⟨p, q, ?_, ?_⟩
      · rw [← hι]; exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs'
      · rw [← hι, ← hι]; exact IsLocalization.mk'_spec K _ _
  by_cases hwa : IsAlgebraic ℚ w
  · left
    obtain ⟨p, hp, h_step_38512⟩ := hwa
    refine (Polynomial.finite_setOfPred_isRoot hp).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    have h1 : aeval (AdjoinRoot.mk G f) p = 0 :=
      hAK (by rw [map_zero, aeval_lem]; exact h_step_38512)
    have h2 := congrArg (AdjoinRoot.evalEval (show G.evalEval z.1 z.2 = 0 from hz)) h1
    rw [aeval_lem, AdjoinRoot.evalEval_mk, map_zero] at h2
    simpa [ev] using h2
  have h_step_41654 : Transcendental ℚ w := hwa
  set u : K := (w - a) / (w - b) with hu
  have h_step_3958 : Transcendental ℚ u := aux_lem_14851 h_step_41654 hab
  have transfer : ∀ z : ℚ × ℚ, ev G z = 0 → ∀ (p s g : aux_sym_3199) (d : ℚ[X]) (R : aux_sym_3199), ev s z ≠ 0 →
      aevalAeval (ι p / ι s) (ι g * aeval (ι p / ι s) d) R = 0 →
      aevalAeval (ev p z / ev s z) (ev g z * aeval (ev p z / ev s z) d) R = 0 := by
    intro z hz p s g d R hs h
    let e := AdjoinRoot.evalEval (show G.evalEval z.1 z.2 = 0 from hz)
    have he : ∀ h, e (AdjoinRoot.mk G h) = ev h z := fun h => AdjoinRoot.evalEval_mk _ h
    obtain ⟨O, _, _, j, ε, g', σ, hj, h_step_52986, h_step_17449, h_step_18889, h_step_50823⟩ :=
      aux_lem_385 (algebraMap A K) hAK e (AdjoinRoot.mk G s) (by rwa [he])
    have h_step_2478 : j (g' (AdjoinRoot.mk G p)) * j σ = ι p / ι s := by
      simp [h_step_52986, h_step_18889, div_eq_mul_inv, ι]
    have h_step_20657 : ε (g' (AdjoinRoot.mk G p)) * ε σ = ev p z / ev s z := by
      simp [h_step_17449, h_step_50823, he, div_eq_mul_inv]
    have h0 : aevalAeval (g' (AdjoinRoot.mk G p) * σ)
        (g' (AdjoinRoot.mk G g) * aeval (g' (AdjoinRoot.mk G p) * σ) d) R = 0 :=
      hj (by simp only [aux_eq_lem_4406, map_zero, map_mul, aeval_lem]; rw [h_step_2478, h_step_52986]; exact h)
    have := congrArg ε h0
    simp only [aux_eq_lem_4406, map_zero, map_mul, aeval_lem] at this
    rwa [h_step_20657, h_step_17449, he] at this
  have case3 : ∀ (g : aux_sym_3199) (d : ℚ[X]) (R : aux_sym_3199), aevalAeval u (ι g * aeval u d) R = 0 →
      {z : ℚ × ℚ | ev G z = 0 ∧ ∀ θ, R.evalEval ((ev f z - a) / (ev f z - b)) θ ≠ 0} ⊆
        {z | ev G z = 0 ∧ ev f z = b} := by
    rintro g d R hR z ⟨hz, hθ⟩
    refine ⟨hz, by_contra fun hb => ?_⟩
    have := transfer z hz (f - C (C a)) (f - C (C b)) g d R
      (by rw [aux_eq_lem_7596]; exact sub_ne_zero.2 hb) (by rw [map_sub, map_sub, h_step_16929, h_step_16929]; exact hR)
    rw [aux_eq_lem_7596, aux_eq_lem_7596, coe_aevalAeval_eq_evalEval] at this
    exact hθ _ this
  have hfin : {z : ℚ × ℚ | ev G z = 0 ∧ ev f z = b}.Finite := by
    have h_step_37996 : Transcendental ℚ ((w - b) / (w - a)) := aux_lem_14851 h_step_41654 hab.symm
    have aux_sym_10642 : (w - b) / (w - a) ≠ 0 := fun h => h_step_37996 (by rw [h]; exact isAlgebraic_zero)
    have key : ∀ g : aux_sym_3199, ∃ S : Set ℚ, S.Finite ∧ ∀ z, ev G z = 0 → ev f z = b → ev g z ∈ S := by
      intro g
      obtain ⟨Φ, hΦ, h_step_6565⟩ := hT ((w - b) / (w - a)) (ι g)
      obtain ⟨k, Ψ, rfl, hΨ⟩ := aux_ne_zero_lem_873 Φ hΦ
      refine ⟨{t | IsRoot (Ψ.map (evalRingHom 0)) t}, finite_setOfPred_isRoot hΨ,
        fun z hz hfz => ?_⟩
      rw [map_mul, aevalAeval_C, map_pow, aeval_X, mul_eq_zero] at h_step_6565
      have h_step_39193 := h_step_6565.resolve_left (pow_ne_zero _ aux_sym_10642)
      have := transfer z hz (f - C (C b)) (f - C (C a)) g 1 Ψ
        (by rw [aux_eq_lem_7596, hfz]; exact sub_ne_zero.2 hab.symm)
        (by rw [map_sub, map_sub, h_step_16929, h_step_16929, map_one, mul_one]; exact h_step_39193)
      rw [aux_eq_lem_7596, aux_eq_lem_7596, hfz, sub_self, zero_div, map_one, mul_one,
        coe_aevalAeval_eq_evalEval, eval_eq_lem_121] at this
      exact this
    obtain ⟨S₁, hS₁, h₁⟩ := key (C X)
    obtain ⟨S₂, hS₂, h₂⟩ := key X
    refine (hS₁.prod hS₂).subset fun z ⟨hz, hfz⟩ => ⟨?_, ?_⟩
    · simpa [ev, evalEval_C] using h₁ z hz hfz
    · simpa [ev] using h₂ z hz hfz
  obtain ⟨h_step_19028, h_step_34320, h_step_38696⟩ := hT u x
  obtain ⟨aux_sym_3501, hdx, Rx, h_step_13659, h_step_54943, h_step_20785, h_step_33415, h_step_1613⟩ := aux_lem_5575 u x h_step_19028 h_step_34320 h_step_38696
  obtain ⟨h_step_24030, h_step_23270, h_step_46041⟩ := hT u y
  obtain ⟨aux_sym_8322, hdy, aux_sym_6256, h_step_40783, h_step_20774, h_step_997, h_step_9160, h_step_27574⟩ := aux_lem_5575 u y h_step_24030 h_step_23270 h_step_46041
  by_cases h_step_53569 : 2 ≤ Rx.natDegree
  · exact Or.inr (Or.inr ⟨Rx, h_step_13659, h_step_54943, h_step_53569, hfin.subset (case3 (C X) aux_sym_3501 Rx h_step_33415)⟩)
  by_cases h_step_49017 : 2 ≤ aux_sym_6256.natDegree
  · exact Or.inr (Or.inr ⟨aux_sym_6256, h_step_40783, h_step_20774, h_step_49017, hfin.subset (case3 X aux_sym_8322 aux_sym_6256 h_step_9160)⟩)
  obtain ⟨aux_sym_8270, hnx⟩ := h_step_1613 (by omega)
  obtain ⟨ny, hny⟩ := h_step_27574 (by omega)
  right; left
  have hinj : Function.Injective (aeval u : ℚ[X] →ₐ[ℚ] K) := transcendental_iff_injective.1 h_step_3958
  have aux_sym_8036 : ∀ p : ℚ[X], p ≠ 0 → aeval u p ≠ 0 :=
    fun p hp h => hp (hinj (h.trans (map_zero _).symm))
  have hwb : w - b ≠ 0 := fun h => h_step_41654 (by
    rw [sub_eq_zero.1 h]; simpa using isAlgebraic_algebraMap (R := ℚ) (A := K) b)
  have hu1 : u - 1 ≠ 0 := by
    rw [hu, div_sub_one hwb, div_ne_zero_iff]
    exact ⟨by rw [sub_sub_sub_cancel_left, sub_ne_zero, Ne, Rat.cast_inj]; exact hab.symm, hwb⟩
  have hwu : w * (u - 1) = u * b - a := by
    have key : u * (w - b) = w - a := div_mul_cancel₀ _ hwb
    linear_combination key
  have aux_sym_5649 : ∀ t : ℚ, aux_sym_3501.eval t ≠ 0 → aux_sym_8322.eval t ≠ 0 → t ≠ 1 →
      ∃ z : ℚ × ℚ, ev G z = 0 ∧ ev f z * (t - 1) = t * b - a := by
    intro t hxt aux_sym_5826 aux_sym_799
    obtain ⟨O, _, _, j, ε, g', σ, hj, h_step_52986, h_step_17449, h_step_18889, h_step_50823⟩ :=
      aux_lem_385 (aeval u : ℚ[X] →ₐ[ℚ] K).toRingHom
      hinj (evalRingHom t) (aux_sym_3501 * aux_sym_8322 * (X - 1)) (by simp [hxt, aux_sym_5826, sub_ne_zero.2 aux_sym_799])
    have h_step_30343 : j (g' (aux_sym_8270 * aux_sym_8322 * (X - 1)) * σ) = x := by
      rw [map_mul, h_step_18889, h_step_52986]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_sub, aeval_X, map_one,
        ← hnx]
      rw [show x * aeval u aux_sym_3501 * aeval u aux_sym_8322 * (u - 1) = x * (aeval u aux_sym_3501 * aeval u aux_sym_8322 * (u - 1))
        by ring]
      exact mul_inv_cancel_right₀ (mul_ne_zero (mul_ne_zero (aux_sym_8036 aux_sym_3501 hdx) (aux_sym_8036 aux_sym_8322 hdy)) hu1) x
    have h_step_22707 : j (g' (ny * aux_sym_3501 * (X - 1)) * σ) = y := by
      rw [map_mul, h_step_18889, h_step_52986]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_sub, aeval_X, map_one,
        ← hny]
      rw [show y * aeval u aux_sym_8322 * aeval u aux_sym_3501 * (u - 1) = y * (aeval u aux_sym_3501 * aeval u aux_sym_8322 * (u - 1))
        by ring]
      exact mul_inv_cancel_right₀ (mul_ne_zero (mul_ne_zero (aux_sym_8036 aux_sym_3501 hdx) (aux_sym_8036 aux_sym_8322 hdy)) hu1) y
    have h_step_41509 : aevalAeval (g' (aux_sym_8270 * aux_sym_8322 * (X - 1)) * σ) (g' (ny * aux_sym_3501 * (X - 1)) * σ) G = 0 := hj (by
      rw [aux_eq_lem_4406, h_step_30343, h_step_22707, map_zero, ← hι]
      change algebraMap A K (AdjoinRoot.mk G G) = 0
      rw [AdjoinRoot.mk_self, map_zero])
    have aux_sym_706 : aevalAeval (g' (aux_sym_8270 * aux_sym_8322 * (X - 1)) * σ) (g' (ny * aux_sym_3501 * (X - 1)) * σ) f * (g' X - 1) =
        g' (X * C b - C a) := hj (by
      rw [map_mul, aux_eq_lem_4406, h_step_30343, h_step_22707, ← hι, map_sub, map_one, h_step_52986, h_step_52986]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul, aeval_X, aeval_C,
        eq_ratCast]
      linear_combination hwu)
    refine ⟨(ε (g' (aux_sym_8270 * aux_sym_8322 * (X - 1)) * σ), ε (g' (ny * aux_sym_3501 * (X - 1)) * σ)), ?_, ?_⟩
    · have := congrArg ε h_step_41509
      rw [aux_eq_lem_4406, map_zero] at this
      rw [aux_sym_4299]; exact this
    · have := congrArg ε aux_sym_706
      rw [map_mul, aux_eq_lem_4406, map_sub, map_one, h_step_17449, h_step_17449] at this
      rw [aux_sym_4299, mul_comm t]; simpa using this
  have h_step_21078 : ∀ v : ℚ, v ≠ b → (v - a) / (v - b) - 1 ≠ 0 := fun v aux_sym_6589 => by
    rw [div_sub_one (sub_ne_zero.2 aux_sym_6589), div_ne_zero_iff]
    exact ⟨by rw [sub_sub_sub_cancel_left, sub_ne_zero]; exact hab.symm, sub_ne_zero.2 aux_sym_6589⟩
  refine ((Set.finite_singleton b).union (((finite_setOfPred_isRoot hdx).union
    (finite_setOfPred_isRoot hdy)).image fun t => (t * b - a) / (t - 1))).subset ?_
  intro v aux_sym_6589
  by_cases hvb : v = b
  · exact Or.inl hvb
  have aux_sym_799 : (v - a) / (v - b) ≠ 1 := fun h => h_step_21078 v hvb (by rw [h, sub_self])
  have hinv : ((v - a) / (v - b) * b - a) / ((v - a) / (v - b) - 1) = v := by
    rw [div_eq_iff (h_step_21078 v hvb)]
    field_simp [sub_ne_zero.2 hvb]
    ring
  refine Or.inr ⟨(v - a) / (v - b), ?_, hinv⟩
  by_contra hE
  simp only [Set.mem_union, Set.mem_ofPred_eq, IsRoot.def, not_or] at hE
  obtain ⟨z, hz, hfz⟩ := aux_sym_5649 _ hE.1 hE.2 aux_sym_799
  refine aux_sym_6589 ⟨z, hz, ?_⟩
  rw [← hinv, eq_div_iff (sub_ne_zero.2 aux_sym_799), hfz]

end aux_sym_5167.AuxNs288.AuxNs2543
