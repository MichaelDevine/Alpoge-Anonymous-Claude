import Proofs.WittVector.WittMvpolyMatrix61
import Proofs.WittVector.WittMvpolyPoly59

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 aux_sym_5167.V MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V.aux_sym_7037
open aux_sym_9190.AuxNs896.AuxNs6422

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private theorem aux_iff_lem_676 {κ S : Type} [CommRing S] {t : ℕ} {P : AuxStruct4 S fun _ : κ => m + 1} :
    P ∈ idealDef_106 p m κ S t ↔ AuxNs4698 p m t P :=
  Iff.rfl

omit [Fact p.Prime] in
private theorem poly_lem_75 {μ ν Ω : Type} [Field Ω] (q : AuxStruct4 Ω fun _ : μ => m + 1) :
    polyAlgHomAevalDef_17 p m μ ν Ω (rename (auxDef_11961 (m := m) (ν := ν)) q) =
      Polynomial.C (rename (auxDef_11961 (m := m) (ν := ν)) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [polyAlgHomAevalDef_17]
  | add q r hq hr => simp only [map_add, hq, hr]
  | mul_X q v hq =>
    rw [map_mul, map_mul, hq, rename_X, map_mul]
    congr 1
    rw [polyAlgHomAevalDef_17, aeval_X]
    simp [auxDef_11961]

private theorem witt_poly_lem {μ ν Ω : Type} [Field Ω] (k : ν) :
    WittVector.map (polyAlgHomAevalDef_17 p m μ ν Ω).toRingHom
        (aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3790 p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) =
      WittVector.teichmuller p Polynomial.X *
        WittVector.map Polynomial.C
          (aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3790 p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) := by
  ext n
  rw [aux_sym_6310.witt_coeff_eq_lem_31, WittVector.map_coeff, WittVector.map_coeff]
  simp only [aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3790, WittVector.coeff_mk]
  split_ifs with h
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, polyAlgHomAevalDef_17]
    erw [aeval_X]
    rfl
  · simp

private theorem witt_eq_of_ring_hom_lem_18 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) :
    (WittVector.map (p := p) g).comp (WittVector.map f) = WittVector.map (g.comp f) := by
  ext w n
  simp [WittVector.map_coeff]

private theorem witt_of_mvpoly_alg_hom_lem {K ι A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] (φ : A →+* B) (hφ : φ.comp (algebraMap K A) = algebraMap K B) (z : aux_sym_3628 p ι A)
    (f : MvPolynomial ι (WittVector p K)) :
    WittVector.map φ (aux_sym_8528.wittMvpolyRingHomDef p K z f) = aux_sym_8528.wittMvpolyRingHomDef p K
        (fun l => WittVector.map φ (z l)) f := by
  simp only [aux_sym_8528.wittMvpolyRingHomDef, coe_eval₂Hom]
  rw [eval₂_comp_left, witt_eq_of_ring_hom_lem_18, hφ]
  rfl

omit [Fact p.Prime] in
private theorem poly_eq_lem_185 {μ ν Ω : Type} [Field Ω] (b : aux_sym_87 fun _ : μ ⊕ ν => m + 1)
    (c : Ω) :
    polyAlgHomAevalDef_17 p m μ ν Ω (monomial b c) = Polynomial.monomial (aux_sym_7595 p m b) (monomial b c) := by
  classical
  rw [polyAlgHomAevalDef_17, aeval_monomial, monomial_eq, aux_sym_7595, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
  simp only [map_pow, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring

omit [Fact p.Prime] in
private theorem coeff_eq_lem_111 {μ ν Ω : Type} [Field Ω] (P : AuxStruct4 Ω fun _ : μ ⊕ ν => m + 1)
    (k : ℕ)
    (a : aux_sym_87 fun _ : μ ⊕ ν => m + 1) :
    ((polyAlgHomAevalDef_17 p m μ ν Ω P).coeff k).coeff a = if aux_sym_7595 p m a = k then P.coeff a else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [poly_eq_lem_185, Polynomial.coeff_monomial, coeff_monomial]
    by_cases hab : b = a
    · subst hab
      by_cases hk : aux_sym_7595 p m b = k <;> simp [hk]
    · split_ifs <;> simp_all
  | add P P' hP hP' =>
    simp only [map_add, Polynomial.coeff_add] at hP hP' ⊢
    split_ifs with hk <;> simp_all

private theorem witt_coeff_mem_of_mvpoly_lem {K μ ν ι Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype ν]
    (f : MvPolynomial ι (WittVector p K)) (x₀ : aux_sym_3628 p ι (AuxStruct4 Ω fun _ : μ => m + 1)) (c' : ι → ν → Ω)
    (t j : ℕ) (hj : j ≤ m) (hx₀ : ∀ r ≤ m, AuxNs4698 p m t ((aux_sym_8528.wittMvpolyRingHomDef p K x₀ f).coeff r)) :
    (aux_sym_8528.wittMvpolyRingHomDef p K
        (fun l => WittVector.map (rename (auxDef_11961 (m := m) (ν := ν))).toRingHom (x₀ l) +
      ∑ k : ν, WittVector.teichmuller p (C (c' l k)) *
        aux_sym_3790 p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) f).coeff j ∈
      idealDef_72 p m μ ν Ω t (p ^ j) := by
  classical
  set R := AuxStruct4 Ω fun _ : μ ⊕ ν => m + 1
  set aux_sym_9758 : (AuxStruct4 Ω fun _ : μ => m + 1) →ₐ[Ω] R := rename (auxDef_11961 (m := m) (ν := ν))
  set x₁ : aux_sym_3628 p ι R := fun l => WittVector.map aux_sym_9758.toRingHom (x₀ l) with hx₁
  set y : aux_sym_3628 p ι R := fun l => ∑ k : ν, WittVector.teichmuller p (C (c' l k)) *
    aux_sym_3790 p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k) with hy
  have h_step_47670 : (polyAlgHomAevalDef_17 p m μ ν Ω).toRingHom.comp (algebraMap K R) =
      algebraMap K (Polynomial R) := by
    refine RingHom.ext fun a => ?_
    change polyAlgHomAevalDef_17 p m μ ν Ω (algebraMap K R a) = _
    rw [IsScalarTower.algebraMap_apply K Ω R, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have hCK : (Polynomial.C : R →+* Polynomial R).comp (algebraMap K R) =
      algebraMap K (Polynomial R) := by
    ext a
    simp [Polynomial.algebraMap_apply]
  have hRK : aux_sym_9758.toRingHom.comp (algebraMap K (AuxStruct4 Ω fun _ : μ => m + 1)) = algebraMap K R := by
    ext a
    simp [aux_sym_9758, IsScalarTower.algebraMap_apply K Ω R]
  have aux_sym_2202 : (fun l => WittVector.map (polyAlgHomAevalDef_17 p m μ ν Ω).toRingHom (x₁ l + y l)) =
      (fun l => WittVector.map Polynomial.C (x₁ l)) +
        fun l => WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (y l) := by
    funext l
    rw [map_add, Pi.add_apply]
    congr 1
    · refine WittVector.ext fun n => ?_
      simp only [x₁, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact poly_lem_75 _
    · simp only [y, map_sum, map_mul, WittVector.map_teichmuller, witt_poly_lem,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : (polyAlgHomAevalDef_17 p m μ ν Ω).toRingHom (C (c' l k)) = Polynomial.C (C (c' l k)) := by
        simp [polyAlgHomAevalDef_17, Polynomial.algebraMap_apply]
      rw [hc, mul_left_comm]
  set A : WittVector p (Polynomial R) :=
    eval₂ (WittVector.map (algebraMap K (Polynomial R)))
      (fun l => WittVector.map Polynomial.C (x₁ l)) f
  set B : WittVector p (Polynomial R) :=
    WittVector.map (polyAlgHomAevalDef_17 p m μ ν Ω).toRingHom (aux_sym_8528.wittMvpolyRingHomDef p K (x₁ + y) f)
  have hB : B = eval₂ (WittVector.map (algebraMap K (Polynomial R)))
      ((fun l => WittVector.map Polynomial.C (x₁ l)) +
        fun l => WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (y l)) f := by
    simp only [B]
    rw [witt_of_mvpoly_alg_hom_lem _ h_step_47670, ← aux_sym_2202]
    rfl
  have hdiff : B - A ∈ Ideal.span {WittVector.teichmuller p (Polynomial.X : Polynomial R)} := by
    rw [hB]
    exact eval_mem_of_mvpoly_ideal_lem _ _ _ _
      (fun l => Ideal.mem_span_singleton'.2 ⟨_, mul_comm _ _⟩) f
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 hdiff
  have hA : A = WittVector.map Polynomial.C
      (WittVector.map aux_sym_9758.toRingHom (aux_sym_8528.wittMvpolyRingHomDef p K x₀ f)) := by
    rw [witt_of_mvpoly_alg_hom_lem _ hRK, witt_of_mvpoly_alg_hom_lem _ hCK]
    rfl
  set I := Ideal.map (Polynomial.C : R →+* Polynomial R) (idealDef_106 p m (μ ⊕ ν) Ω t)
  have h_step_37499 : ∀ r ≤ j, (WittVector.map (Ideal.Quotient.mk I) A).coeff r = 0 := by
    intro r hr
    rw [hA, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ (aux_iff_lem_676.2 (aux_lem_31468 (hx₀ r (hr.trans hj))))
  have h_step_22959 : Ideal.Quotient.mk I (B.coeff j) =
      Ideal.Quotient.mk I (Polynomial.X ^ p ^ j * g.coeff j) := by
    have hBA : B = A + WittVector.teichmuller p Polynomial.X * g := by
      rw [mul_comm, hg]; ring
    rw [← WittVector.map_coeff, hBA, map_add, coeff_eq_of_witt_lem_4 _ _ _ h_step_37499,
      WittVector.map_coeff, aux_sym_6310.witt_coeff_eq_lem_31]
  have hmem : B.coeff j - Polynomial.X ^ p ^ j * g.coeff j ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h_step_22959, sub_self]
  have h_step_35973 : B.coeff j = polyAlgHomAevalDef_17 p m μ ν Ω ((aux_sym_8528.wittMvpolyRingHomDef p K (x₁ + y) f).coeff j) := by
    simp only [B, WittVector.map_coeff]
    rfl
  rw [aux_iff_lem_1038]
  intro a ha
  rcases le_or_gt (p ^ j) (aux_sym_7595 p m a) with hle | hlt
  · exact Or.inl hle
  right
  have hc := coeff_eq_lem_111 (p := p) ((aux_sym_8528.wittMvpolyRingHomDef p K (x₁ + y) f).coeff j) (aux_sym_7595
      p m a) a
  simp only [ite_true] at hc
  have hk : (polyAlgHomAevalDef_17 p m μ ν Ω ((aux_sym_8528.wittMvpolyRingHomDef p K (x₁ + y) f).coeff j)).coeff (aux_sym_7595 p m
      a) =
      (B.coeff j - Polynomial.X ^ p ^ j * g.coeff j).coeff (aux_sym_7595 p m a) := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', h_step_35973]
    simp [not_le.2 hlt]
  have hab : AuxNs4698 p m t ((B.coeff j - Polynomial.X ^ p ^ j * g.coeff j).coeff (aux_sym_7595 p m a)) :=
    aux_iff_lem_676.1 (Ideal.mem_map_C_iff.1 hmem _)
  refine hab a ?_
  rw [mem_support_iff, ← hk, hc]
  exact mem_support_iff.1 ha

private theorem witt_coeff_of_mvpoly_lem_6 {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : aux_sym_3628 p ι Ω) (P : MvPolynomial ι (WittVector p K)) :
    aeval (fun l => (x l).coeff 0)
        ((P.map (WittVector.map (algebraMap K Ω))).map WittVector.constantCoeff) =
      (aux_sym_8528.wittMvpolyRingHomDef p K x P).coeff 0 := by
  rw [aeval_def, eval₂_map, eval₂_map, ← WittVector.constantCoeff_apply, aux_sym_8528.wittMvpolyRingHomDef,
      coe_eval₂Hom,
    eval₂_comp_left, Algebra.algebraMap_self, RingHom.id_comp]
  rfl

private theorem witt_finset_of_mvpoly_lem {K Ω σ ν : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype σ]
    [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : aux_sym_3628 p (σ ⊕ ν) Ω) (h0 : ∀ i, (aux_sym_8528.wittMvpolyRingHomDef p K x (ρ i)).coeff 0 = 0)
    (aux_sym_5952 : (aux_sym_8528.wittMvpolyRingHomDef p K x (aux_sym_343 ρ)).coeff 0 ≠ 0) :
    mvpolyFinsetAevalDef_14 (Finset.univ.map Function.Embedding.inl)
      (fun i => (wittMvpolyAlgHomDef_2 (Ω := Ω) ρ i).map WittVector.constantCoeff) fun l => (x l).coeff 0 := by
  refine ⟨fun i hi => ?_, fun v aux_sym_6589 hsum => ?_⟩
  · cases i with
    | inl s => exact absurd (by simp) hi
    | inr i => simpa [wittMvpolyAlgHomDef_2, witt_coeff_of_mvpoly_lem_6] using h0 i
  · let φ : MvPolynomial (σ ⊕ ν) (WittVector p K) →+* Ω :=
      WittVector.constantCoeff.comp (aux_sym_8528.wittMvpolyRingHomDef p K x)
    let N : Matrix ν ν Ω := Matrix.of fun i j => φ (pderiv (.inr j) (ρ i))
    have aux_sym_6395 : N.det ≠ 0 := by
      have h1 : φ (aux_sym_343 ρ) = N.det := by
        rw [aux_sym_343, RingHom.map_det]
        rfl
      rw [← h1]
      simpa [φ, WittVector.constantCoeff_apply] using aux_sym_5952
    have hN : N.mulVec (fun j => v (.inr j)) = 0 := by
      funext i
      have h := hsum (.inr i) (by simp)
      simp only [wittMvpolyAlgHomDef_2, Sum.elim_inr, pderiv_map, Fintype.sum_sum_type,
        witt_coeff_of_mvpoly_lem_6] at h
      have hl : ∀ s, v (.inl s) = 0 := fun s => aux_sym_6589 _ (by simp)
      simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at h
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, N, φ, RingHom.coe_comp,
        Function.comp_apply, WittVector.constantCoeff_apply, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hz := Matrix.eq_zero_of_mulVec_eq_zero aux_sym_6395 hN
    funext l
    cases l with
    | inl s => exact aux_sym_6589 _ (by simp)
    | inr j => exact congrFun hz j

private theorem aux_le_lem_5460 {μ ν : Type} (v : aux_sym_384 fun _ : μ ⊕ ν => m + 1) :
    1 ≤ aux_sym_8158 p m v.1.2 := by
  have h2 : v.1.2 < m + 1 := v.2
  have hp := (Fact.out : p.Prime).pos
  unfold aux_sym_8158
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_pos hp _).ne' (by omega))

private theorem finsupp_le_lem_27 {μ ν : Type} {b : aux_sym_87 fun _ : μ ⊕ ν => m + 1}
    (hb : b ≠ 0) :
    1 ≤ Finsupp.weight (fun v : aux_sym_384 fun _ : μ ⊕ ν => m + 1 => aux_sym_8158 p m v.1.2) b := by
  obtain ⟨v, aux_sym_6589⟩ := Finsupp.ne_iff.mp hb
  have aux_sym_10642 : b v ≠ 0 := by simpa using aux_sym_6589
  have hv' : v ∈ b.support := Finsupp.mem_support_iff.mpr aux_sym_10642
  rw [Finsupp.weight_apply, Finsupp.sum]
  calc 1 ≤ b v • aux_sym_8158 p m v.1.2 := by
        simp only [smul_eq_mul]
        exact Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero aux_sym_10642 (Nat.pos_iff_ne_zero.mp (aux_le_lem_5460 v)))
    _ ≤ ∑ x ∈ b.support, b x • aux_sym_8158 p m x.1.2 :=
        Finset.single_le_sum (f := fun x => b x • aux_sym_8158 p m x.1.2)
          (fun _ _ => Nat.zero_le _) hv'

private theorem aux_le_lem_6135 {μ ν Ω : Type} [Field Ω] {w d E : ℕ}
    (F u : AuxStruct4 Ω fun _ : μ ⊕ ν => m + 1) (hF : AuxNs4698 p m w F) (hu : constantCoeff u ≠ 0)
    (h : u ^ E * F ∈ idealDef_72 p m μ ν Ω (w + 1) d) :
    ∀ a ∈ (aux_decl_365 p m w F).support, d ≤ aux_sym_7595 p m a := by
  classical
  intro a ha
  set wt : aux_sym_87 (fun _ : μ ⊕ ν => m + 1) →+ ℕ :=
    Finsupp.weight (fun v : aux_sym_384 fun _ : μ ⊕ ν => m + 1 => aux_sym_8158 p m v.1.2) with hwt
  have hmem : ∀ b ∈ (u ^ E * F).support, d ≤ aux_sym_7595 p m b ∨ w + 1 ≤ finsuppDef_44 p m b := h
  have hpa := mem_support_iff.mp ha
  rw [aux_decl_365, coeff_weightedHomogeneousComponent] at hpa
  have hwa :
      (Finsupp.weight fun v : aux_sym_384 fun _ : μ ⊕ ν => m + 1 => aux_sym_8158 p m v.1.2) a = w := by
    by_contra hc
    exact hpa (ite_eq_right hc)
  rw [ite_eq_left hwa] at hpa
  have hcoeff : (u ^ E * F).coeff a = constantCoeff u ^ E * F.coeff a := by
    rw [coeff_mul, Finset.sum_eq_single (0, a)]
    · change (u ^ E).coeff 0 * F.coeff a = _
      rw [← map_pow]
      rfl
    · rintro ⟨b, c⟩ hbc aux_sym_8036
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hbc
      simp only at hbc
      by_cases hc : F.coeff c = 0
      · simp [hc]
      · exfalso
        have hb : b ≠ 0 := by
          rintro rfl
          rw [zero_add] at hbc
          exact aux_sym_8036 (by rw [hbc])
        have h1 : 1 ≤ wt b := finsupp_le_lem_27 (p := p) hb
        have h2 : w ≤ wt c := hF c (mem_support_iff.mpr hc)
        have h3 : wt a = wt b + wt c := by rw [← hbc, map_add]
        have h4 : wt a = w := hwa
        omega
    · intro h0
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add a)) h0
  have aux_sym_8036 : (u ^ E * F).coeff a ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (pow_ne_zero _ hu) hpa
  rcases hmem a (mem_support_iff.mpr aux_sym_8036) with h1 | h1
  · exact h1
  · exfalso
    have h4 : finsuppDef_44 p m a = w := hwa
    omega

private theorem witt_alg_hom_eq_of_mvpoly_lem {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω] (x : aux_sym_3628 p ι Ω)
    (P : MvPolynomial ι (WittVector p K)) :
    eval x (P.map (WittVector.map (algebraMap K Ω))) = aux_sym_8528.wittMvpolyRingHomDef p K x P := by
  rw [MvPolynomial.eval_map]
  rfl

private theorem witt_alg_hom_eq_of_mvpoly_lem_2 {K Ω ι κ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (y : aux_sym_3628 p ι (AuxStruct4 Ω fun _ : κ => m + 1)) (P : MvPolynomial ι (WittVector p K)) :
    eval₂ (WittVector.map C) y (P.map (WittVector.map (algebraMap K Ω))) = aux_sym_8528.wittMvpolyRingHomDef p K y
        P := by
  rw [MvPolynomial.eval₂_map, witt_eq_of_ring_hom_lem_18]
  change _ = eval₂ (WittVector.map (algebraMap K _)) y P
  rw [IsScalarTower.algebraMap_eq K Ω (AuxStruct4 Ω fun _ : κ => m + 1), MvPolynomial.algebraMap_eq]

theorem aux_lem_17873 : auxDef_7761 := by
  intro h_step_14446 h_step_21675 h_step_10826 p _ m θ K Ω σ ν μ _ _ _ _ _ _ _ _ _ _ ρ Q x v c w hV h_step_12015 h_step_42791 h_step_37986 h_step_51502 I hI
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have h0 : ∀ i, (aux_sym_8528.wittMvpolyRingHomDef p K x (ρ i)).coeff 0 = 0 := fun i =>
    (h_step_12015 i 0 (Nat.succ_pos m)).trans (WittVector.zero_coeff _ _ _)
  obtain ⟨x₀, h_step_14788, h_step_41736⟩ := h_step_10826 p m (w + 1) Ω (σ ⊕ ν) μ (Finset.univ.map Function.Embedding.inl)
    (wittMvpolyAlgHomDef_2 (Ω := Ω) ρ) x v (by
      rintro (s | i) hi
      · exact absurd (by simp) hi
      · simp only [wittMvpolyAlgHomDef_2, Sum.elim_inr, witt_alg_hom_eq_of_mvpoly_lem]
        exact h_step_12015 i)
    (witt_finset_of_mvpoly_lem ρ x h0 h_step_42791) (by
      rintro (s | i) hi k
      · exact absurd (by simp) hi
      · simp only [wittMvpolyAlgHomDef_2, Sum.elim_inr, MvPolynomial.pderiv_map, witt_alg_hom_eq_of_mvpoly_lem]
        exact h_step_37986 i k)
  have h_step_22265 : ∀ i, ∀ r ≤ m, AuxNs4698 p m (w + 1) ((aux_sym_8528.wittMvpolyRingHomDef p K x₀ (ρ i)).coeff r) := by
    intro i r hr
    have := h_step_41736 (.inr i) (by simp) r hr
    simp only [wittMvpolyAlgHomDef_2, Sum.elim_inr, witt_alg_hom_eq_of_mvpoly_lem_2] at this
    exact this
  let J₁ : σ ⊕ ν → μ ⊕ ν → Ω := fun l => Sum.elim 0 fun k => if l = .inr k then c k else 0
  have h_step_35931 := (h_step_14446 p m Ω (σ ⊕ ν) (μ ⊕ ν) 0 J₁).1
  have aux_sym_8385 := aux_lem_15371 h_step_14446 x (fun l => Sum.elim (v l) (0 : ν → Ω)) J₁ _ _
    (aux_lem_30054 (ν := ν) x v x₀ h_step_14788) h_step_35931
  let x'' : aux_sym_3628 p (σ ⊕ ν) (AuxStruct4 Ω fun _ : μ ⊕ ν => m + 1) := fun l =>
    WittVector.map (rename (auxDef_11961 (m := m) (ν := ν))).toRingHom (x₀ l) +
      ∑ k : ν, WittVector.teichmuller p (C (if l = .inr k then c k else 0)) *
        aux_sym_3790 p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)
  have hx'' : ((fun l => WittVector.map (rename (auxDef_11961 (m := m) (ν := ν))).toRingHom (x₀ l)) +
      fun l => WittVector.map C ((0 : aux_sym_3628 p (σ ⊕ ν) Ω) l) +
        ∑ k, WittVector.teichmuller p (C (J₁ l k)) *
        aux_sym_3790 p (fun _ : μ ⊕ ν => m + 1) Ω k) = x'' := by
    funext l
    simp [x'', J₁, Fintype.sum_sum_type]
  have aux_sym_5952 : ((fun l => Sum.elim (v l) (0 : ν → Ω)) + J₁) =
      fun l => Sum.elim (v l) fun k => if l = .inr k then c k else 0 := by
    funext l k
    rcases k with a | k <;> simp [J₁]
  rw [hx'', aux_sym_5952] at aux_sym_8385
  obtain ⟨h_step_47535, aux_sym_11019⟩ := h_step_21675 p m K Ω (σ ⊕ ν) (μ ⊕ ν) Q x _ x'' w h_step_51502 aux_sym_8385
  rw [← aux_sym_11019] at hI
  obtain ⟨E, hE⟩ := hV
  have h_step_42058 := Ideal.mem_map_of_mem (ev K (fun _ : σ ⊕ ν => m + 1) x'') hE
  rw [Ideal.map_span] at h_step_42058
  have hsub : Ideal.span (⇑(ev K (fun _ : σ ⊕ ν => m + 1) x'') ''
      (⇑(ev K (fun _ : ν => m + 1)
          fun i => aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
        {P | P ∈ submoduleDef_52 p (fun _ : ν => m + 1) K 1 θ})) ≤ idealDef_72 p m μ ν Ω (w + 1) (θ * p ^ m) := by
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    have hcomp : ev K (fun _ : σ ⊕ ν => m + 1) x''
        (ev K (fun _ : ν => m + 1)
          (fun i => aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) P) =
        aeval (fun u : aux_sym_384 fun _ : ν => m + 1 =>
            (aux_sym_8528.wittMvpolyRingHomDef p K x'' (ρ u.1.1)).coeff u.1.2) P := by
      have aux_sym_398 : ev K (fun _ : ν => m + 1)
          (fun i => aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) P =
              aeval (fun u :
            aux_sym_384 fun _ : ν => m + 1 =>
              (aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p
                  (fun _ : σ ⊕ ν => m + 1) K) (ρ u.1.1)).coeff u.1.2) P := rfl
      rw [aux_sym_398, MvPolynomial.comp_aeval_apply]
      refine congrArg (fun g => aeval g P) (funext fun u => ?_)
      exact coeff_of_witt_mvpoly_lem x'' (ρ u.1.1) (Nat.lt_succ_iff.mp u.2)
    rw [hcomp]
    exact aeval_mem_lem_22 _ (fun u => witt_coeff_mem_of_mvpoly_lem (ρ u.1.1) x₀ _ (w + 1) u.1.2
      (Nat.lt_succ_iff.mp u.2) (h_step_22265 u.1.1)) hP
  have hmem := hsub h_step_42058
  rw [map_mul, map_pow, coeff_of_witt_mvpoly_lem x'' (aux_sym_343 ρ) (Nat.zero_le m)] at hmem
  have hu : constantCoeff ((aux_sym_8528.wittMvpolyRingHomDef p K x'' (aux_sym_343 ρ)).coeff 0) ≠ 0 := by
    rw [coeff_eq_of_witt_mvpoly_lem_7 x _ x'' aux_sym_8385]
    exact h_step_42791
  have := aux_le_lem_6135 _ _ h_step_47535 hu hmem I hI
  rwa [sum_eq_lem_757] at this

end aux_sym_4781.aux_sym_9190.AuxNs896
