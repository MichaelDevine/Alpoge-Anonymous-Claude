module
public import Proofs.MvPolynomial.MvpolySubmoduleIdealMem3
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.Algebra.Polynomial.Laurent

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_5167.AuxNs256 TensorProduct

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem aeval_lem_22 {S : Type} [CommRing S] [Algebra B S] {G : MvPolynomial ι B}
    {n : ℕ} (hG : G.IsHomogeneous n) (r : S) (x : ι → S) :
    aeval (fun a => r * x a) G = r ^ n * aeval x G := by
  classical
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, hG.degree_eq_sum_deg_support hd]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

def aux_sym_8349 (y : ι → K) (c a : ι) : aux_sym_7565 B y c := ⟨y a / y c, aux_mem_lem_2352 y a c⟩

theorem aeval_eq_of_mvpoly_lem_31 {y : ι → K} (c : ι) {G : MvPolynomial ι B} {n : ℕ} (hG : G.IsHomogeneous n) :
    ((aeval (aux_sym_8349 (B := B) y c) G : aux_sym_7565 B y c) : K) = (y c)⁻¹ ^ n * aeval y G := by
  have h := MvPolynomial.comp_aeval_apply (f := aux_sym_8349 (B := B) y c) (aux_sym_7565 B y c).val G
  simp only [Subalgebra.coe_val] at h
  rw [h, ← aeval_lem_22 hG]
  congr 2
  funext a
  simp [aux_sym_8349, div_eq_inv_mul]

def mvpolyAlgHomAevalDef_11 (y : ι → K) (c : ι) : MvPolynomial ι B →ₐ[B] LaurentPolynomial (aux_sym_7565 B y c) :=
  aeval fun a => LaurentPolynomial.C (aux_sym_8349 y c a) * LaurentPolynomial.T 1

theorem aeval_eq_of_mvpoly_lem_78 {y : ι → K} (c : ι) {G : MvPolynomial ι B} {n : ℕ} (hG : G.IsHomogeneous n) :
    mvpolyAlgHomAevalDef_11 y c G = LaurentPolynomial.T n * LaurentPolynomial.C (aeval (aux_sym_8349 (B := B) y c) G) := by
  have h : (fun a => LaurentPolynomial.C (aux_sym_8349 (B := B) y c a) * LaurentPolynomial.T 1) =
      fun a => LaurentPolynomial.T 1 * algebraMap (aux_sym_7565 B y c) (LaurentPolynomial (aux_sym_7565 B y c))
        (aux_sym_8349 y c a) := by
    funext a
    rw [mul_comm, LaurentPolynomial.C_eq_algebraMap]
  rw [mvpolyAlgHomAevalDef_11, h, aeval_lem_22 hG, LaurentPolynomial.T_pow, mul_one,
    show (fun a => algebraMap (aux_sym_7565 B y c) (LaurentPolynomial (aux_sym_7565 B y c)) (aux_sym_8349 y c a)) =
      algebraMap (aux_sym_7565 B y c) (LaurentPolynomial (aux_sym_7565 B y c)) ∘ aux_sym_8349 y c from rfl,
    aeval_algebraMap_apply, LaurentPolynomial.C_eq_algebraMap]

theorem eq_zero_of_mvpoly_ring_hom_lem_7 {y : ι → K} (hg : mvpolyAevalDef_39 B y) (c : ι) {G : MvPolynomial ι B}
    (hG : G ∈ RingHom.ker (aeval (R := B) y)) : mvpolyAlgHomAevalDef_11 y c G = 0 := by
  rw [RingHom.mem_ker] at hG
  rw [← sum_homogeneousComponent G, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [aeval_eq_of_mvpoly_lem_78 c (homogeneousComponent_isHomogeneous n G)]
  have h0 : aeval (aux_sym_8349 (B := B) y c) (homogeneousComponent n G) = 0 := by
    apply Subtype.ext
    rw [aeval_eq_of_mvpoly_lem_31 c (homogeneousComponent_isHomogeneous n G), hg G hG n, mul_zero]
    rfl
  rw [h0, map_zero, mul_zero]

theorem aeval_eval_eq_of_mvpoly_lem_27 {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι) (G : MvPolynomial ι B) :
    LaurentPolynomial.eval₂ (aux_sym_7565 B y c).val.toRingHom (Units.mk0 (y c) (hy c)) (mvpolyAlgHomAevalDef_11 y c G) = aeval y G := by
  have h : (LaurentPolynomial.eval₂ (aux_sym_7565 B y c).val.toRingHom (Units.mk0 (y c) (hy c))).comp
      (mvpolyAlgHomAevalDef_11 y c).toRingHom = (aeval (R := B) y).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun b => ?_) fun a => ?_
    · simp [mvpolyAlgHomAevalDef_11, LaurentPolynomial.algebraMap_apply, LaurentPolynomial.eval₂_C]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mvpolyAlgHomAevalDef_11,
        aeval_X, LaurentPolynomial.eval₂_C_mul_T, zpow_one, Units.val_mk0]
      simp [aux_sym_8349, div_mul_cancel₀ _ (hy c)]
  exact congrArg (fun f => f G) h

def mvpolyIdealRingHomDef_28 {y : ι → K} (hg : mvpolyAevalDef_39 B y) (c : ι) :
    MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y) →ₐ[B] LaurentPolynomial (aux_sym_7565 B y c) :=
  Ideal.Quotient.liftₐ _ (mvpolyAlgHomAevalDef_11 y c) fun _ hG => eq_zero_of_mvpoly_ring_hom_lem_7 hg c hG

theorem ideal_eq_of_mvpoly_lem_7 {y : ι → K} (hg : mvpolyAevalDef_39 B y) (c : ι) (G : MvPolynomial ι B) :
    mvpolyIdealRingHomDef_28 hg c (Ideal.Quotient.mk _ G) = mvpolyAlgHomAevalDef_11 y c G := rfl

theorem aux_injective_lem_63 {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : mvpolyAevalDef_39 B y) (c : ι) :
    Function.Injective (mvpolyIdealRingHomDef_28 hg c) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [ideal_eq_of_mvpoly_lem_7] at ha
  rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, ← aeval_eval_eq_of_mvpoly_lem_27 hy c, ha, map_zero]

theorem aux_lem_27438 {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : mvpolyAevalDef_39 B y) (c : ι) :
    letI := (mvpolyIdealRingHomDef_28 hg c).toRingHom.toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c))
      (LaurentPolynomial (aux_sym_7565 B y c)) := by
  let := (mvpolyIdealRingHomDef_28 hg c).toRingHom.toAlgebra
  have hX : algebraMap _ (LaurentPolynomial (aux_sym_7565 B y c)) (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c)) =
      LaurentPolynomial.T 1 := by
    change mvpolyAlgHomAevalDef_11 y c (X c) = _
    have h1 : aux_sym_8349 (B := B) y c c = 1 := Subtype.ext (div_self (hy c))
    rw [mvpolyAlgHomAevalDef_11, aeval_X, h1, map_one, one_mul]
  refine (isLocalization_iff _ _).2 ⟨?_, fun z => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
  · rintro ⟨_, k, rfl⟩
    rw [map_pow, hX]
    exact (LaurentPolynomial.isUnit_T 1).pow k
  · induction z using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨⟨a, s⟩, hs⟩ := hp
      obtain ⟨⟨a', s'⟩, hs'⟩ := hq
      refine ⟨⟨a * s' + a' * s, s * s'⟩, ?_⟩
      simp only [Submonoid.coe_mul, map_mul, map_add] at hs hs' ⊢
      rw [← hs, ← hs']
      ring
    | C_mul_T n t =>
      obtain ⟨N, hN⟩ := aux_le_lem_10312 hy t.2
      obtain ⟨G, hG, h_step_6257⟩ := aux_iff_lem_1640.1 (hN (N + n.toNat) (by omega))
      refine ⟨⟨Ideal.Quotient.mk _ G, ⟨_, ((N + n.toNat : ℕ) - n).toNat, rfl⟩⟩, ?_⟩
      change _ * algebraMap _ _ (_ ^ _) = mvpolyAlgHomAevalDef_11 y c G
      rw [map_pow, hX, LaurentPolynomial.T_pow, mul_one, aeval_eq_of_mvpoly_lem_78 c hG]
      have ht : aeval (aux_sym_8349 (B := B) y c) G = t := by
        apply Subtype.ext
        rw [aeval_eq_of_mvpoly_lem_31 c hG, h_step_6257, mul_comm, mul_assoc, inv_pow,
          mul_inv_cancel₀ (pow_ne_zero _ (hy c)), mul_one]
      rw [ht, mul_assoc, ← LaurentPolynomial.T_add, mul_comm]
      congr 2
      omega
  · rw [aux_injective_lem_63 hy hg c hab]

theorem ideal_localization_lem_5 {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : mvpolyAevalDef_39 B y) (c : ι)
    (hs : Algebra.Smooth B (aux_sym_7565 B y c)) :
    Module.Flat B (Localization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c))) := by
  classical
  let := (mvpolyIdealRingHomDef_28 hg c).toRingHom.toAlgebra
  have := aux_lem_27438 hy hg c
  have : IsScalarTower B (MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y))
      (LaurentPolynomial (aux_sym_7565 B y c)) :=
    IsScalarTower.of_algebraMap_eq fun r => ((mvpolyIdealRingHomDef_28 hg c).commutes r).symm
  have : Module.Flat B (LaurentPolynomial (aux_sym_7565 B y c)) :=
    Module.Flat.of_linearEquiv ((AddMonoidAlgebra.coeffLinearEquiv B).trans (finsuppLequivDFinsupp B))
  exact Module.Flat.of_linearEquiv ((IsLocalization.algEquiv
    (Submonoid.powers (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c)))
    (Localization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c)))
    (LaurentPolynomial (aux_sym_7565 B y c))).restrictScalars B).toLinearEquiv


theorem ring_hom_aeval_le_lem (h : AuxNs41.mvpolyIdealLocalizationDef_6) [IsNoetherianRing B] [Fintype ι] [LinearOrder ι]
    {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : mvpolyAevalDef_39 B y) (hs : ∀ c, Algebra.Smooth B (aux_sym_7565 B y c)) :
    ∃ n₀ : ℕ, ∀ (B' : Type) [CommRing B'] [Algebra B B'] (q m : ℕ), n₀ ≤ m →
      AuxNs41.AuxNs5088 (AuxNs41.mvpolyLinearMapIdealDef (RingHom.ker (aeval (R := B) y)) (Unit →₀ B'))
      (AuxNs41.mvpolySubmoduleLinearMapDef (RingHom.ker (aeval (R := B) y)) (Unit →₀ B')) q m := by
  obtain ⟨n₀, hn₀⟩ := h B ι (RingHom.ker (aeval (R := B) y))
    (fun G hG m => by
      rw [RingHom.mem_ker] at hG ⊢
      exact hg G hG m)
    fun c => ideal_localization_lem_5 hy hg c (hs c)
  exact ⟨n₀, fun B' _ _ q m hm => hn₀ B' Unit q m hm⟩

abbrev submoduleLinearMapAevalDef (y : ι → K) : Submodule B K := LinearMap.range (aeval (R := B) y).toLinearMap

theorem aux_le_lem_10330 (y : ι → K) (m : ℕ) : aux_sym_2433 B y m ≤ submoduleLinearMapAevalDef (B := B) y := by
  intro s hs
  obtain ⟨G, -, rfl⟩ := aux_iff_lem_1640.1 hs
  exact ⟨G, rfl⟩

theorem aeval_mem_of_mvpoly_ideal_lem {y : ι → K} (I : Ideal B) {H : MvPolynomial ι B} {m : ℕ}
    (hH : H.IsHomogeneous m) (hI : ∀ d, H.coeff d ∈ I) : aeval y H ∈ I • aux_sym_2433 B y m := by
  classical
  rw [H.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have h : monomial d (H.coeff d) = H.coeff d • monomial d (1 : B) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul]
  refine Submodule.smul_mem_smul (hI d) (aux_iff_lem_1640.2 ⟨_, isHomogeneous_monomial _ ?_, rfl⟩)
  rw [Finsupp.degree_eq_weight_one]
  exact hH (mem_support_iff.mp hd)

theorem mvpoly_coeff_eq_of_ideal_lem {y : ι → K} (I : Ideal B) {v : K}
    (aux_sym_6589 : v ∈ I • submoduleLinearMapAevalDef (B := B) y) : ∃ H : MvPolynomial ι B, (∀ d, H.coeff d ∈ I) ∧ aeval y H = v := by
  refine Submodule.smul_induction_on aux_sym_6589 (fun r hr s hs => ?_) (fun x z hx hz => ?_)
  · obtain ⟨H, rfl⟩ := hs
    refine ⟨C r * H, fun d => ?_, ?_⟩
    · rw [coeff_C_mul]
      exact I.mul_mem_right _ hr
    · rw [map_mul, aeval_C, Algebra.smul_def]
      rfl
  · obtain ⟨H, hH, rfl⟩ := hx
    obtain ⟨H', h_step_47210, rfl⟩ := hz
    exact ⟨H + H', fun d => by simpa using I.add_mem (hH d) (h_step_47210 d), map_add _ _ _⟩

theorem aeval_mem_of_mvpoly_ideal_lem_2 {y : ι → K} (hg : mvpolyAevalDef_39 B y) (I : Ideal B)
    {G : MvPolynomial ι B} {m : ℕ} (hG : G.IsHomogeneous m) (aux_sym_6589 : aeval y G ∈ I • submoduleLinearMapAevalDef (B := B) y) :
    aeval y G ∈ I • aux_sym_2433 B y m := by
  classical
  obtain ⟨H, hH, hHG⟩ := mvpoly_coeff_eq_of_ideal_lem I aux_sym_6589
  have h0 := hg (G - H) (by rw [map_sub, hHG, sub_self]) m
  rw [map_sub, homogeneousComponent_eq_self hG, map_sub, sub_eq_zero] at h0
  rw [h0]
  refine aeval_mem_of_mvpoly_ideal_lem I (homogeneousComponent_isHomogeneous m H) fun d => ?_
  rw [coeff_homogeneousComponent]
  split_ifs
  · exact hH d
  · exact I.zero_mem

theorem mem_of_ideal_lem_9 {y : ι → K} (I : Ideal B) {m n : ℕ} {s w : K} (hs : s ∈ aux_sym_2433 B y n)
    (hw : w ∈ I • aux_sym_2433 B y m) : s * w ∈ I • aux_sym_2433 B y (n + m) := by
  refine Submodule.smul_induction_on hw (fun r hr u hu => ?_) (fun x z hx hz => ?_)
  · rw [mul_smul_comm]
    exact Submodule.smul_mem_smul hr (aux_mem_lem_2305 hs hu)
  · rw [mul_add]
    exact add_mem hx hz

theorem mem_of_ideal_lem_12 {y : ι → K} (I : Ideal B) {n : ℕ} {w : K} (hw : w ∈ I • aux_sym_2433 B y n) (c : ι) :
    w / y c ^ n ∈ I • (aux_sym_7565 B y c).toSubmodule := by
  refine Submodule.smul_induction_on hw (fun r hr u hu => ?_) (fun x z hx hz => ?_)
  · rw [smul_div_assoc]
    exact Submodule.smul_mem_smul hr (aux_mem_lem_1704 hu c)
  · rw [add_div]
    exact add_mem hx hz

section h_step_9942

variable (y : ι → K) (I : Ideal B)

def mvpolyLinearMapIdealDef_4 : MvPolynomial ι B →ₗ[B]
    (MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y)) ⊗[B] (Unit →₀ B ⧸ I) :=
  (TensorProduct.mk B _ (Unit →₀ B ⧸ I)).flip (Finsupp.single () 1) ∘ₗ
    (Ideal.Quotient.mkₐ B (RingHom.ker (aeval (R := B) y))).toLinearMap

theorem ideal_finsupp_eq_of_mvpoly_lem (G : MvPolynomial ι B) :
    mvpolyLinearMapIdealDef_4 y I G = Ideal.Quotient.mk _ G ⊗ₜ Finsupp.single () 1 := rfl

theorem eq_of_mvpoly_lem_214 (c : ι) (G : MvPolynomial ι B) :
    AuxNs41.mvpolyLinearMapIdealDef _ _ c (mvpolyLinearMapIdealDef_4 y I G) = mvpolyLinearMapIdealDef_4 y I (X c * G) := by
  simp [AuxNs41.mvpolyLinearMapIdealDef, ideal_finsupp_eq_of_mvpoly_lem]

theorem eq_of_mvpoly_lem_182 (c : ι) (k : ℕ) (G : MvPolynomial ι B) :
    (AuxNs41.mvpolyLinearMapIdealDef _ _ c ^ k) (mvpolyLinearMapIdealDef_4 y I G) = mvpolyLinearMapIdealDef_4 y I (X c ^ k * G) := by
  induction k generalizing G with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, eq_of_mvpoly_lem_214, ih, pow_succ, mul_assoc]

theorem prod_eq_of_mvpoly_list_lem (l : List ι) (G : MvPolynomial ι B) :
    (l.map (AuxNs41.mvpolyLinearMapIdealDef _ _)).prod (mvpolyLinearMapIdealDef_4 y I G) = mvpolyLinearMapIdealDef_4 y I ((l.map X).prod * G) := by
  induction l generalizing G with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, eq_of_mvpoly_lem_214,
      List.map_cons, List.prod_cons, mul_assoc]

theorem prod_mem_of_mvpoly_finset_lem_6 [LinearOrder ι] (J : Finset ι) (G : MvPolynomial ι B) :
    AuxNs41.finsetProdDef_20 (AuxNs41.mvpolyLinearMapIdealDef _ _) J (mvpolyLinearMapIdealDef_4 y I G) =
      mvpolyLinearMapIdealDef_4 y I ((∏ j ∈ J, X j) * G) := by
  have aux_sym_5952 : ((J.sort (· ≤ ·)).map X).prod = ∏ j ∈ J, (X j : MvPolynomial ι B) :=
    ((Finset.sort_perm_toList J _).map X).prod_eq.trans (Finset.prod_map_toList J X)
  rw [AuxNs41.finsetProdDef_20, prod_eq_of_mvpoly_list_lem, aux_sym_5952]

theorem prod_mem_of_mvpoly_finset_lem_2 [LinearOrder ι] (J : Finset ι) (k : ℕ) (G : MvPolynomial ι B) :
    (AuxNs41.finsetProdDef_20 (AuxNs41.mvpolyLinearMapIdealDef _ _) J ^ k) (mvpolyLinearMapIdealDef_4 y I G) =
      mvpolyLinearMapIdealDef_4 y I ((∏ j ∈ J, X j) ^ k * G) := by
  induction k generalizing G with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, prod_mem_of_mvpoly_finset_lem_6, ih, pow_succ, mul_assoc]

theorem aeval_iff_of_mvpoly_lem_19 (G : MvPolynomial ι B) :
    mvpolyLinearMapIdealDef_4 y I G = 0 ↔ aeval y G ∈ I • submoduleLinearMapAevalDef (B := B) y := by
  let A := MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y)
  let u : (Unit →₀ B ⧸ I) ≃ₗ[B] B ⧸ I :=
    LinearEquiv.ofLinearMap (Finsupp.lapply ()) (Finsupp.lsingle ()) (by ext; simp) (by ext; simp)
  let e := (LinearEquiv.lTensor A u).trans (tensorQuotEquivQuotSMul A I)
  have he : e (mvpolyLinearMapIdealDef_4 y I G) = Submodule.Quotient.mk (Ideal.Quotient.mk _ G) := by
    have h1 : u (Finsupp.single () 1) = Ideal.Quotient.mk I 1 := by simp [u]
    rw [LinearEquiv.trans_apply, ideal_finsupp_eq_of_mvpoly_lem, LinearEquiv.lTensor_tmul, h1, tensorQuotEquivQuotSMul_tmul_mk,
      one_smul]
  let κ := (Ideal.kerLiftAlg (aeval (R := B) y)).toLinearMap
  have hr : LinearMap.range κ = submoduleLinearMapAevalDef (B := B) y := by
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨G, rfl⟩
    · rintro _ ⟨G, rfl⟩
      exact ⟨Ideal.Quotient.mk _ G, rfl⟩
  rw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero, ← hr, LinearMap.range_eq_map,
    ← Submodule.map_smul'']
  constructor
  · intro h
    exact Submodule.mem_map_of_mem h
  · rintro ⟨a, ha, hae⟩
    have h2 : Ideal.kerLiftAlg (aeval (R := B) y) a = Ideal.kerLiftAlg (aeval (R := B) y) (Ideal.Quotient.mk _ G) := by
      rw [Ideal.kerLiftAlg_mk]
      exact hae
    rwa [Ideal.kerLiftAlg_injective _ h2] at ha

theorem mem_of_mvpoly_lem_33 {G : MvPolynomial ι B} {m : ℕ} (hG : G.IsHomogeneous m) :
    mvpolyLinearMapIdealDef_4 y I G ∈ AuxNs41.mvpolySubmoduleLinearMapDef _ _ m :=
  ⟨⟨G, hG⟩ ⊗ₜ Finsupp.single () 1, rfl⟩

theorem mvpoly_eq_of_ring_hom_aeval_lem {m : ℕ} {z : _}
    (hz : z ∈ AuxNs41.mvpolySubmoduleLinearMapDef (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I) m) :
    ∃ G : MvPolynomial ι B, G.IsHomogeneous m ∧ mvpolyLinearMapIdealDef_4 y I G = z := by
  obtain ⟨w, rfl⟩ := hz
  induction w using TensorProduct.inductionOn with
  | tmul g p =>
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (p ())
    have hp : p = r • Finsupp.single () 1 := by
      ext
      simp [← hr, Algebra.smul_def]
    refine ⟨r • (g : MvPolynomial ι B), (homogeneousSubmodule ι B m).smul_mem r g.2, ?_⟩
    rw [hp, LinearMap.rTensor_tmul, tmul_smul, map_smul]
    rfl
  | add x z hx hz =>
    obtain ⟨G, hG, h_step_48548⟩ := hx
    obtain ⟨G', hG', h_step_7652⟩ := hz
    exact ⟨G + G', hG.add hG', by rw [map_add, h_step_48548, h_step_7652, map_add]⟩

end h_step_9942

theorem of_ideal_ring_hom_lem_19 [Fintype ι] [LinearOrder ι] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (hg : mvpolyAevalDef_39 B y) (I : Ideal B) {m : ℕ}
    (h : AuxNs41.AuxNs5088 (AuxNs41.mvpolyLinearMapIdealDef (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I))
      (AuxNs41.mvpolySubmoduleLinearMapDef (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I)) 0 m) : idealDef_75 B y I m := by
  intro b hb hc
  obtain ⟨G, hG, rfl⟩ := aux_iff_lem_1640.1 hb
  obtain ⟨N', b', -, hb'⟩ := h 0 (fun _ => mvpolyLinearMapIdealDef_4 y I G)
    (fun J _ => by simpa using mem_of_mvpoly_lem_33 y I hG) fun J aux_sym_5952 => by
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 aux_sym_5952
      obtain ⟨N, hN⟩ := le_of_ideal_lem_8 hy I (hc j)
      refine ⟨N, ?_⟩
      simp only [AuxNs41.aux_sym_6721, Finset.sum_singleton, Finset.filter_singleton, lt_irrefl, ite_false,
        Finset.card_empty, pow_zero, one_smul, Module.End.one_apply]
      rw [prod_mem_of_mvpoly_finset_lem_2, aeval_iff_of_mvpoly_lem_19, Finset.prod_singleton, map_mul, map_pow, aeval_X]
      have h1 := hN (m + N) (by omega)
      rw [pow_add, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (hy j)), mul_comm] at h1
      exact Submodule.smul_mono le_rfl (aux_le_lem_10330 y _) h1
  have h0 := hb' ∅ Finset.card_empty
  simp only [AuxNs41.aux_sym_6721, Finset.sum_empty] at h0
  rw [prod_mem_of_mvpoly_finset_lem_2, Finset.prod_empty, one_pow, one_mul, aeval_iff_of_mvpoly_lem_19] at h0
  exact aeval_mem_of_mvpoly_ideal_lem_2 hg I hG h0

theorem mem_of_ideal_lem_70 {y : ι → K} (hy : ∀ a, y a ≠ 0) (I : Ideal B) {m N : ℕ} {t : ι → K}
    (h_step_6623 : ∀ c c', t c - (y c' / y c) ^ m * t c' ∈ I • (aux_sym_7565 B y c ⊔ aux_sym_7565 B y c').toSubmodule)
    (a a' : ι) :
    ∃ N', (y a * y a') ^ N' * (y a ^ N * (t a' * y a' ^ (m + N)) - y a' ^ N * (t a * y a ^ (m + N))) ∈
      I • submoduleLinearMapAevalDef (B := B) y := by
  obtain ⟨N₁, h₁⟩ := mem_of_ideal_lem_65 hy I (h_step_6623 a a')
  obtain ⟨N₂, h₂⟩ := le_of_ideal_lem_8 hy I h₁
  refine ⟨N₁ + N₂, ?_⟩
  have h₃ := Submodule.neg_mem _
    (mem_of_ideal_lem_9 I (aux_mem_lem_235 y a' (N₂ + N)) (h₂ (N₁ + m + N₁ + N₂ + N) (by omega)))
  convert Submodule.smul_mono le_rfl (aux_le_lem_10330 y _) h₃ using 1
  have := hy a
  have := hy a'
  rw [div_pow, div_pow]
  field_simp
  ring

theorem eq_of_mvpoly_ideal_lem_5 [LinearOrder ι] {y : ι → K} (I : Ideal B) {N : ℕ} {G : ι → MvPolynomial ι B}
    {z : Finset ι → (MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y)) ⊗[B] (Unit →₀ B ⧸ I)}
    (hz : ∀ a, z {a} = mvpolyLinearMapIdealDef_4 y I (G a)) {a a' : ι} (hlt : a < a') :
    AuxNs41.aux_sym_6721 (AuxNs41.mvpolyLinearMapIdealDef _ _) N z {a, a'} = mvpolyLinearMapIdealDef_4 y I (X a ^ N * G a' - X a' ^ N * G a) := by
  have e₁ : ({a, a'} : Finset ι).erase a = {a'} := Finset.erase_insert (by simpa using hlt.ne)
  have e₂ : ({a, a'} : Finset ι).erase a' = {a} := by
    rw [Finset.pair_comm]
    exact Finset.erase_insert (by simpa using hlt.ne')
  rw [AuxNs41.aux_sym_6721, Finset.sum_pair hlt.ne, e₁, e₂, hz, hz, eq_of_mvpoly_lem_182,
    eq_of_mvpoly_lem_182, map_sub]
  simp [Finset.filter_insert, Finset.filter_singleton, hlt, hlt.not_gt, sub_eq_add_neg]

theorem of_ideal_ring_hom_lem_9 [Fintype ι] [LinearOrder ι] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (hg : mvpolyAevalDef_39 B y) (I : Ideal B) {m : ℕ}
    (h : AuxNs41.AuxNs5088 (AuxNs41.mvpolyLinearMapIdealDef (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I))
      (AuxNs41.mvpolySubmoduleLinearMapDef (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I)) 1 m) : idealDef_79 B y I m := by
  classical
  intro t ht h_step_6623
  obtain ⟨N, hN⟩ : ∃ N, ∀ c, t c * y c ^ (m + N) ∈ aux_sym_2433 B y (m + N) := by
    choose N hN using fun c => aux_le_lem_10312 hy (ht c)
    exact ⟨∑ c, N c, fun c => hN c _ (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ c)) (Nat.le_add_left _ _))⟩
  choose G hG h_step_17485 using fun c => aux_iff_lem_1640.1 (hN c)
  let z : Finset ι → _ := fun J => if J.card = 1 then mvpolyLinearMapIdealDef_4 y I (∑ a ∈ J, G a) else 0
  have hz : ∀ a, z {a} = mvpolyLinearMapIdealDef_4 y I (G a) := fun a => by simp [z]
  have h_step_16059 : ∀ a a', a < a' → ∃ N', (AuxNs41.finsetProdDef_20 (AuxNs41.mvpolyLinearMapIdealDef _ _) {a, a'} ^ N')
      (AuxNs41.aux_sym_6721 (AuxNs41.mvpolyLinearMapIdealDef _ _) N z {a, a'}) = 0 := by
    intro a a' hlt
    obtain ⟨N', hN'⟩ := mem_of_ideal_lem_70 (N := N) hy I h_step_6623 a a'
    refine ⟨N', ?_⟩
    rw [eq_of_mvpoly_ideal_lem_5 I hz hlt, prod_mem_of_mvpoly_finset_lem_2, aeval_iff_of_mvpoly_lem_19]
    simpa [Finset.prod_pair hlt.ne, h_step_17485] using hN'
  obtain ⟨N', b', h_step_42888, hb'⟩ := h N z (fun J aux_sym_5952 => by
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 aux_sym_5952
      rw [hz, one_mul]
      exact mem_of_mvpoly_lem_33 y I (hG a)) fun J aux_sym_5952 => by
    obtain ⟨a, a', aux_sym_8036, rfl⟩ := Finset.card_eq_two.1 aux_sym_5952
    rcases aux_sym_8036.lt_or_gt with hlt | hlt
    · exact h_step_16059 a a' hlt
    · rw [Finset.pair_comm]
      exact h_step_16059 a' a hlt
  obtain ⟨G₀, hG₀, h_step_40000⟩ := mvpoly_eq_of_ring_hom_aeval_lem y I
    (by simpa using h_step_42888 ∅ (by simp))
  refine ⟨aeval y G₀, aux_iff_lem_1640.2 ⟨G₀, hG₀, rfl⟩, fun c => ?_⟩
  have h₁ := hb' {c} (Finset.card_singleton c)
  rw [hz, prod_mem_of_mvpoly_finset_lem_2, AuxNs41.aux_sym_6721, Finset.sum_singleton, Finset.erase_singleton, ← h_step_40000,
    eq_of_mvpoly_lem_182] at h₁
  simp only [Finset.filter_singleton, lt_irrefl, ite_false, Finset.card_empty, pow_zero, one_smul,
    Finset.prod_singleton] at h₁
  rw [← sub_eq_zero, ← map_sub, aeval_iff_of_mvpoly_lem_19] at h₁
  have hd : (X c ^ N' * G c - X c ^ (N + N') * G₀).IsHomogeneous (m + N + N') := by
    refine IsHomogeneous.sub ?_ ?_
    · convert (isHomogeneous_X_pow c N').mul (hG c) using 1
      ring
    · convert (isHomogeneous_X_pow c (N + N')).mul hG₀ using 1
      ring
  have h₂ := Submodule.neg_mem _ (mem_of_ideal_lem_12 I (aeval_mem_of_mvpoly_ideal_lem_2 hg I hd h₁) c)
  convert h₂ using 1
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, h_step_17485]
  have := hy c
  field_simp
  ring

end aux_sym_5167.aux_sym_6953
