module
public import Proofs.MvPolynomial.MvpolyAlgHomSubalgebra
public import Proofs.Matrix.MatrixComplex5

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.AuxNs256 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem aux_lem_4591 (d : ℕ) : AuxNs4854 d (0 : aux_sym_10545 g) := by
  simpa using alg_hom_lem_9 (g := g) (aux_lem_19906 d)

private theorem aux_lem_6197 : AuxNs4854 0 (1 : aux_sym_10545 g) := by
  simpa using alg_hom_lem_9 (g := g) (alg_hom_complex_lem_23 (g := g) 1)

private theorem AuxNs4854.alg_hom_lem_178 {d : ℕ} (q : ℚ) {x : aux_sym_10545 g}
    (hx : AuxNs4854 d x) : AuxNs4854 d (algebraMap ℚ (aux_sym_10545 g) q * x) := by
  have hq : algebraMap ℚ (aux_sym_10545 g) q = algebraMap (aux_sym_765 g) (aux_sym_10545 g)
      (algebraMap ℂ (aux_sym_765 g) (algebraMap ℚ ℂ q)) :=
    congrArg (fun f : ℚ →+* aux_sym_10545 g => f q) (RingHom.ext_rat _
      ((algebraMap (aux_sym_765 g) (aux_sym_10545 g)).comp ((algebraMap ℂ (aux_sym_765 g)).comp (algebraMap ℚ ℂ))))
  have h := (alg_hom_lem_9 (alg_hom_complex_lem_23 (g := g) (algebraMap ℚ ℂ q))).mul hx
  rwa [zero_add, ← hq] at h

private theorem AuxNs4854.aux_lem_25885 {w : ℕ} {x : aux_sym_10545 g} (hx : AuxNs4854 w x)
    (n : ℕ) : AuxNs4854 (n * w) (x ^ n) := by
  induction n with
  | zero =>
    rw [zero_mul, pow_zero]
    exact aux_lem_6197
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hx

private theorem AuxNs4854.sum_prod_mem_of_finset_lem_5 {ι : Type*} (t : Finset ι) (deg : ι → ℕ)
    (x : ι → aux_sym_10545 g) (hx : ∀ i ∈ t, AuxNs4854 (deg i) (x i)) :
    AuxNs4854 (∑ i ∈ t, deg i) (∏ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact aux_lem_6197
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).mul (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem AuxNs4854.sum_mem_of_finset_lem_43 {ι : Type*} (t : Finset ι) {d : ℕ} (x : ι → aux_sym_10545 g)
    (hx : ∀ i ∈ t, AuxNs4854 d (x i)) : AuxNs4854 d (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact aux_lem_4591 d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).add (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem aeval_of_mvpoly_lem_92 {σ : Type*} {w : σ → ℕ} {x : σ → aux_sym_10545 g}
    (hx : ∀ s, AuxNs4854 (w s) (x s)) {G : MvPolynomial σ ℚ} {d : ℕ}
    (hG : G.IsWeightedHomogeneous w d) : AuxNs4854 d (aeval x G) := by
  classical
  rw [aeval_def, eval₂_eq]
  refine AuxNs4854.sum_mem_of_finset_lem_43 _ _ fun m hm => ?_
  refine AuxNs4854.alg_hom_lem_178 _ ?_
  rw [← hG (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
  exact AuxNs4854.sum_prod_mem_of_finset_lem_5 _ (fun i => m i • w i) (fun i => x i ^ m i) fun i _ => by
    rw [smul_eq_mul]
    exact AuxNs4854.aux_lem_25885 (hx i) (m i)

private theorem AuxNs4854.aux_lem_5926 {m d : ℕ} {a b : aux_sym_10545 g}
    (ha : AuxNs4854 m a) (hb : AuxNs4854 d b) (aux_sym_989 : b ≠ 0) (hdm : d ≤ m) :
    AuxNs4854 (m - d) (a / b) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hae⟩ := ha
  obtain ⟨e₂, P', Q', hQ', hP', h_step_29304, hbe⟩ := hb
  have hinj := IsFractionRing.injective (aux_sym_765 g) (aux_sym_10545 g)
  have h_step_52263 : P' ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_eq_zero] at hbe
    exact hbe.elim aux_sym_989 ((map_ne_zero_iff _ hinj).mpr hQ')
  refine ⟨e₁ + (d + e₂), P * Q', Q * P', mul_ne_zero hQ h_step_52263, ?_, hQf.mul hP', ?_⟩
  · convert hP.mul h_step_29304 using 1
    omega
  · rw [map_mul, map_mul, ← hae, ← hbe]
    field_simp

private theorem of_option_lem_7
    (o : Option (aux_sym_10374 g M ⊕ Frame g M ⊕ (Fin g → aux_sym_10374 g M))) :
    AuxNs4854 (aux_sym_8912 g M o) (algHomComplexOptionDef g M o) := by
  rcases o with _ | a | f | E
  · exact alg_hom_lem_9 (alg_hom_complex_lem_23 _)
  · exact alg_hom_lem_9 (aux_lem_8698 M a)
  · exact alg_hom_lem_9 (aux_lem_22358 M f)
  · exact alg_hom_lem_9 (aux_lem_27246 M E)

private theorem finsupp_sum_eq_of_mvpoly_lem_2 {σ : Type*} (w : σ → ℕ)
    (P : MvPolynomial σ ℚ) :
    ∑ m ∈ P.support.image (Finsupp.weight w), weightedHomogeneousComponent w m P = P := by
  classical
  conv_rhs => rw [← sum_weightedHomogeneousComponent w P]
  refine (finsum_eq_sum_of_support_subset _ fun m hm => ?_).symm
  by_contra h
  refine hm (weightedHomogeneousComponent_eq_zero' m P fun d hd hdm => h ?_)
  exact Finset.mem_image.2 ⟨d, hd, hdm⟩

private theorem ring_hom_aeval_mem_of_mvpoly_lem {P : MvPolynomial
    (Option (aux_sym_10374 g M ⊕ Frame g M ⊕ (Fin g → aux_sym_10374 g M))) ℚ}
    (hP : P ∈ RingHom.ker (aeval (R := ℚ) (algHomComplexOptionDef g M))) (m : ℕ) :
    weightedHomogeneousComponent (aux_sym_8912 g M) m P ∈ RingHom.ker (aeval (R := ℚ) (algHomComplexOptionDef g M)) := by
  classical
  rw [RingHom.mem_ker] at hP ⊢
  have hsum : ∑ k ∈ P.support.image (Finsupp.weight (aux_sym_8912 g M)),
      aeval (algHomComplexOptionDef g M) (weightedHomogeneousComponent (aux_sym_8912 g M) k P) = 0 := by
    rw [← map_sum, finsupp_sum_eq_of_mvpoly_lem_2, hP]
  by_cases hm : m ∈ P.support.image (Finsupp.weight (aux_sym_8912 g M))
  · exact AuxNs4854.aux_eq_zero_lem_11 (fun k _ => aeval_of_mvpoly_lem_92
      of_option_lem_7 (weightedHomogeneousComponent_isWeightedHomogeneous k P)) hsum m hm
  · rw [weightedHomogeneousComponent_eq_zero' m P fun d hd hdm => hm (Finset.mem_image.2 ⟨d, hd, hdm⟩),
      map_zero]

private theorem eq_zero_of_mvpoly_lem_20 {σ : Type*} {w : σ → ℕ}
    (P : MvPolynomial σ ℚ) {H : MvPolynomial σ ℚ} {D k : ℕ} (hH : H.IsWeightedHomogeneous w D)
    (hk : k < D) : weightedHomogeneousComponent w k (P * H) = 0 := by
  classical
  ext μ
  rw [coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs with hμ
  · rw [coeff_mul]
    refine Finset.sum_eq_zero fun aux_sym_1303 hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases hb : H.coeff aux_sym_1303.2 = 0
    · rw [hb, mul_zero]
    · have h1 := hH hb
      have h2 : Finsupp.weight w μ = Finsupp.weight w aux_sym_1303.1 + Finsupp.weight w aux_sym_1303.2 := by
        rw [← hab, map_add]
      omega
  · rfl

private theorem mem_of_mvpoly_ideal_lem_24 {σ : Type} {w : σ → ℕ} {𝔭 : Ideal (MvPolynomial σ ℚ)}
    [𝔭.IsPrime] (h_step_13091 : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    {s H : MvPolynomial σ ℚ} {m d : ℕ} (hs : s.IsWeightedHomogeneous w m)
    (hH : H.IsWeightedHomogeneous w d) (h_step_8519 : H ∉ 𝔭) (h_step_23904 : m < d)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭)
      (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 s) /
        algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 H))) :
    s ∈ 𝔭 := by
  classical
  obtain ⟨p, hp, hpe⟩ := hint
  have hinj := IsFractionRing.injective (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
  have h_step_47210 : algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 H) ≠ 0 := by
    rw [map_ne_zero_iff _ hinj, Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact h_step_8519
  have h2 := Polynomial.scaleRoots_eval₂_mul (p := p)
    (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))) (algebraMap _ _ (Ideal.Quotient.mk 𝔭 s) /
      algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 H)) (Ideal.Quotient.mk 𝔭 H)
  rw [mul_div_cancel₀ _ h_step_47210, hpe, mul_zero, Polynomial.eval₂_at_apply, map_eq_zero_iff _ hinj,
    Polynomial.eval_eq_sum_range, Polynomial.natDegree_scaleRoots, Finset.sum_range_succ,
    Polynomial.coeff_scaleRoots, Nat.sub_self, pow_zero, mul_one, hp.coeff_natDegree, one_mul] at h2
  choose Q hQ using fun i => Ideal.Quotient.mk_surjective (I := 𝔭) (p.coeff i)
  have hmem : ∑ i ∈ Finset.range p.natDegree, Q i * (H ^ (p.natDegree - i) * s ^ i) +
      s ^ p.natDegree ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_sum, map_pow, ← h2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_scaleRoots, map_mul, map_mul, map_pow, map_pow, hQ, mul_assoc]
  have hsn : (s ^ p.natDegree).IsWeightedHomogeneous w (p.natDegree * m) := by
    simpa using hs.pow p.natDegree
  have hc := h_step_13091 _ hmem (p.natDegree * m)
  rw [map_add, map_sum, Finset.sum_eq_zero fun i hi => ?_, zero_add,
    hsn.weightedHomogeneousComponent_same] at hc
  · exact ‹𝔭.IsPrime›.mem_of_pow_mem _ hc
  · rw [Finset.mem_range] at hi
    refine eq_zero_of_mvpoly_lem_20 _ ((hH.pow _).mul (hs.pow _)) ?_
    have h3 : (p.natDegree - i) * m < (p.natDegree - i) * d :=
      Nat.mul_lt_mul_of_pos_left h_step_23904 (Nat.sub_pos_of_lt hi)
    have h4 : p.natDegree * m = (p.natDegree - i) * m + i * m := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hi.le]
    rw [smul_eq_mul, smul_eq_mul]
    omega

private theorem aeval_mem_of_mvpoly_option_lem (P : MvPolynomial
    (Option (aux_sym_10374 g M ⊕ Frame g M ⊕ (Fin g → aux_sym_10374 g M))) ℚ) :
    aeval (algHomComplexOptionDef g M) P ∈ subfieldDef_14 g M := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    rw [aeval_C, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ q
  | add P Q hP hQ =>
    rw [map_add]
    exact add_mem hP hQ
  | mul_X P o hP =>
    rw [map_mul, aeval_X]
    exact mul_mem hP (Subfield.subset_closure ⟨o, rfl⟩)

theorem finset_sum_eq_lem_39 {x : aux_sym_10545 g} (hx : x ∈ subfieldDef_14 g M)
    (hint : IsIntegral (subalgebraDef_3 g M) x) : ∃ (D : ℕ) (xs : ℕ → aux_sym_10545 g),
    (∀ d, AuxNs4854 d (xs d) ∧ xs d ∈ subfieldDef_14 g M ∧ IsIntegral (subalgebraDef_3 g M) (xs d)) ∧
      x = ∑ d ∈ Finset.range D, xs d := by
  classical
  set ev : MvPolynomial (Option (aux_sym_10374 g M ⊕ Frame g M ⊕ (Fin g → aux_sym_10374 g M))) ℚ →ₐ[ℚ]
    aux_sym_10545 g := aeval (algHomComplexOptionDef g M) with aux_sym_398
  have : (RingHom.ker ev).IsPrime := RingHom.ker_isPrime ev
  have hκ : Function.Injective (Ideal.kerLiftAlg ev) := Ideal.kerLiftAlg_injective ev
  let ψ : FractionRing (MvPolynomial (Option (aux_sym_10374 g M ⊕ Frame g M ⊕ (Fin g → aux_sym_10374 g M))) ℚ ⧸
      RingHom.ker ev) →+* aux_sym_10545 g := IsFractionRing.lift hκ
  have hψ : ∀ a, ψ (algebraMap _ _ a) = (Ideal.kerLiftAlg ev) a := IsFractionRing.lift_algebraMap hκ
  have h_step_28726 : ∀ P, ψ (algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker ev) P)) = ev P := fun P =>
    (hψ _).trans (Ideal.kerLiftAlg_mk ev P)
  have hA : ∀ P, ev P ∈ subalgebraDef_3 g M := fun P => by
    rw [subalgebraDef_3, Algebra.adjoin_range_eq_range_aeval, aux_sym_398]
    exact ⟨P, rfl⟩
  have h_step_18673 : ∀ a, (Ideal.kerLiftAlg ev) a ∈ subalgebraDef_3 g M := fun a => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.kerLiftAlg_mk ev]
    exact hA P
  let e₀ := (Ideal.kerLiftAlg ev).codRestrict (subalgebraDef_3 g M) h_step_18673
  have he₀ : Function.Bijective e₀ := by
    refine ⟨fun a b hab => hκ (congrArg Subtype.val hab), fun a => ?_⟩
    have ha : (a : aux_sym_10545 g) ∈ ev.range := by
      rw [aux_sym_398, ← Algebra.adjoin_range_eq_range_aeval]
      exact a.2
    obtain ⟨P, hP⟩ := ha
    exact ⟨Ideal.Quotient.mk _ P, Subtype.ext hP⟩
  let e := RingEquiv.ofBijective e₀ he₀
  have he : ∀ a, ((e a : subalgebraDef_3 g M) : aux_sym_10545 g) = (Ideal.kerLiftAlg ev) a := fun _ => rfl
  have hrange : subfieldDef_14 g M ≤ ψ.fieldRange := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨o, rfl⟩
    exact ⟨_, (h_step_28726 (X o)).trans (aeval_X _ o)⟩
  obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.mp (hrange hx)
  have hcomp : (algebraMap (subalgebraDef_3 g M) (aux_sym_10545 g)).comp e.toRingHom =
      ψ.comp (algebraMap _ _) := RingHom.ext fun a => (he a).trans (hψ a).symm
  have hy : IsIntegral (MvPolynomial (Option (aux_sym_10374 g M ⊕ Frame g M ⊕ (Fin g → aux_sym_10374 g M))) ℚ ⧸
      RingHom.ker ev) y := by
    obtain ⟨p, hp, hpe⟩ := hint
    refine ⟨p.map (e.symm : subalgebraDef_3 g M →+* _), hp.map _, ψ.injective ?_⟩
    rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    convert hpe using 2
    ext a
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, hψ]
    rw [← he, e.apply_symm_apply]
    rfl
  obtain ⟨H, d, hH, h_step_8519, T, s, hs, h_step_42552, h_step_8929⟩ :=
    aux_sym_5167.aux_sym_6953.AuxNs109.aux_lem_3425 aux_sym_5167.aux_sym_6953.AuxNs109.aux_lem_26736
      aux_sym_5167.aux_sym_6953.AuxNs109.aux_lem_15092 _ (aux_sym_8912 g M) (RingHom.ker ev)
      (fun P hP m => ring_hom_aeval_mem_of_mvpoly_lem hP m) y hy
  have h_step_45256 : ev H ≠ 0 := fun h0 => h_step_8519 (RingHom.mem_ker.mpr h0)
  have h_step_24017 : ∀ m, ψ (algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker ev) (s m)) /
      algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker ev) H)) = ev (s m) / ev H := fun m => by
    rw [map_div₀, h_step_28726, h_step_28726]
  have h_step_30909 : ∀ m ∈ T, IsIntegral (subalgebraDef_3 g M) (ev (s m) / ev H) := fun m hm => by
    rw [← h_step_24017]
    exact (h_step_8929 m hm).map_of_comp_eq _ ψ hcomp
  have h_step_28954 : ∀ m ∈ T, m < d → ev (s m) / ev H = 0 := fun m hm h_step_23904 => by
    rw [RingHom.mem_ker.mp (mem_of_mvpoly_ideal_lem_24
      (fun P hP k => ring_hom_aeval_mem_of_mvpoly_lem hP k) (hs m) hH h_step_8519 h_step_23904 (h_step_8929 m hm)),
      zero_div]
  have h_step_33338 : ∀ m, d ≤ m → AuxNs4854 (m - d) (ev (s m) / ev H) := fun m hdm =>
    AuxNs4854.aux_lem_5926 (aeval_of_mvpoly_lem_92 of_option_lem_7 (hs m))
      (aeval_of_mvpoly_lem_92 of_option_lem_7 hH) h_step_45256 hdm
  have h_step_35926 : ∀ m, ev (s m) / ev H ∈ subfieldDef_14 g M := fun m =>
    div_mem (aeval_mem_of_mvpoly_option_lem _) (aeval_mem_of_mvpoly_option_lem _)
  refine ⟨T.sup id + 1, fun k => if k + d ∈ T then ev (s (k + d)) / ev H else 0, fun k => ?_, ?_⟩
  · dsimp only
    split_ifs with hk
    · refine ⟨?_, h_step_35926 _, h_step_30909 _ hk⟩
      simpa using h_step_33338 (k + d) (Nat.le_add_left d k)
    · exact ⟨aux_lem_4591 k, zero_mem _, isIntegral_zero⟩
  · rw [h_step_42552, map_sum, Finset.sum_congr rfl fun m _ => h_step_24017 m]
    symm
    refine Finset.sum_bij_ne_zero (fun k _ _ => k + d) (fun k _ hk => ?_) (fun a _ _ b _ _ hab => by omega)
      (fun m hm hm0 => ?_) (fun k _ hk => ?_)
    · by_contra h_step_33949
      exact hk (ite_eq_right h_step_33949)
    · have hdm : d ≤ m := by
        by_contra hlt
        exact hm0 (h_step_28954 m hm (by omega))
      refine ⟨m - d, Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le m d).trans
        (Finset.le_sup (f := id) hm))), ?_, by omega⟩
      rwa [Nat.sub_add_cancel hdm, ite_eq_left hm]
    · have h_step_33949 : k + d ∈ T := by
        by_contra h_step_33949
        exact hk (ite_eq_right h_step_33949)
      exact ite_eq_left h_step_33949

end aux_sym_5167.aux_sym_6953.AuxNs5683
