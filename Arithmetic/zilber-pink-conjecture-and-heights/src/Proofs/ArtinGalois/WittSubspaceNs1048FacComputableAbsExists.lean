module
public import Proofs.MatrixLinear.WittSubspaceNs1048CommWittSubspaceFacPart2
public import Proofs.WittSubspace.WittSubspaceNs1048CoeffSumProdPart2
import Proofs.WittSubspace.WittSubspaceFrobeniusNsFrobeniusWittCoeffEqPart2
import Proofs.MatrixLinear.WittSubspaceFrobeniusNsIsoPolynomialRings42Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial WittSubspaceFrobeniusNs

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p dep) in
def computable_abs_exists_lem (c : ℕ → ℕ) {A : Type} [CommRing A] (l : ι) (i : ℕ) (ν : A) : CoreArithmeticNs16 A dep :=
  coeffSumProdDef c (dep l) (ArtinGaloisNs1088.convexMeasureDef_12 (fun _ => i) (threeSiteGhzOrWittVar p dep A) l) (C ν)

section coeffSumProdDef
variable {c : ℕ → ℕ} {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} {ν : S}

omit [Fact p.Prime] in
private theorem witt_subspace_eq_of_witt_coeff_lem_6 (h : ∀ k < n, ξ.coeff k = η.coeff k) : coeffSumProdDef c n ξ ν = coeffSumProdDef c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

private theorem witt_subspace_eq_zero_of_coeff_lem_2 (hc : c 0 = 1) (h : ∀ k, ξ.coeff k * ν ^ p ^ k = 0) :
    coeffSumProdDef c n ξ ν = 1 := by
  refine Finset.prod_eq_one fun k _ => ?_
  rw [h k, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (pow_pos (Fact.out : p.Prime).pos n))]
  · simp [hc]
  · intro i _ hi
    rw [zero_pow hi, mul_zero]

private theorem witt_subspace_dvd_lem_22 (hc : c 0 = 1) (hp : (p : S) = 0) (hν : ν ^ p ^ n = 0) :
    coeffSumProdDef c n ξ ν ^ p ^ n = 1 := by
  nontriviality S
  have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  have : ExpChar S p := ExpChar.prime Fact.out
  have e := witt_eq_lem_118 c n (iterateFrobenius S p n) ξ ν
  rw [iterateFrobenius_def, iterateFrobenius_def, hν] at e
  rw [e]
  exact witt_subspace_eq_zero_of_coeff_lem_2 hc fun k => by simp [(Fact.out : p.Prime).ne_zero]

end coeffSumProdDef

section fac
variable {c : ℕ → ℕ} {A : Type} [CommRing A]

omit [Fintype ι] [DecidableEq ι] in
private theorem coeff_eq_lem_176 (hp : (p : A) = 0) (l : ι) (i k : ℕ) (h : k < dep l) :
    (ArtinGaloisNs1088.convexMeasureDef_12 (fun _ => i) (threeSiteGhzOrWittVar p dep A) l).coeff k = X (polynomialRingsDef_42 l k h) ^ p ^ i := by
  rw [coeff_eq_lem_784 (witt_subspace_eq_zero_lem_6 hp _), coeff_eq_lem_622 (p := p) ⟨(l, k), h⟩]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem witt_subspace_eq_lem_2062 (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) {S : Type} [CommRing S]
    [Algebra A S] (z : ArtinGaloisNs1088 p ι S) :
    ev A dep z (computable_abs_exists_lem p dep c l i ν) =
      coeffSumProdDef c (dep l) (ArtinGaloisNs1088.convexMeasureDef_12 (fun _ => i) z l) (algebraMap A S ν) := by
  refine (witt_eq_lem_118 c (dep l) (ev A dep z : CoreArithmeticNs16 A dep →+* S) _ (C ν)).trans ?_
  rw [RingHom.coe_coe, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  refine witt_subspace_eq_of_witt_coeff_lem_6 fun k hk => ?_
  rw [WittVector.map_coeff, coeff_eq_lem_176 hp l i k hk, coeff_eq_lem_784 (witt_subspace_eq_zero_lem_6 hp S), map_pow,
    RingHom.coe_coe, ideal_eq_lem_354]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem sum_mem_of_prod_lem (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    computable_abs_exists_lem p dep c l i ν = ∏ k : Fin (dep l), ∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (polynomialRingsDef_42 l k k.2) (p ^ i * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) := by
  rw [computable_abs_exists_lem, coeffSumProdDef, Finset.prod_range]
  refine Finset.prod_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_eq_lem_176 hp l i k k.2, monomial_eq, Finsupp.prod_single_index (by simp)]
  simp only [map_mul, map_pow, map_natCast]
  ring

omit [Fintype ι] in
private theorem witt_subspace_mem_lem_408 {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A] {Φ : (ι → ℕ) → σ}
    [SetLike.GradedMonoid Φ] (hp : (p : A) = 0) {l : ι} {i : ℕ} {ν : A}
    (hν : ν ∈ Φ (Pi.single l (p ^ i))) : computable_abs_exists_lem p dep c l i ν ∈ WittSubspaceFrobeniusNs.MatrixLinearNs62 p dep Φ := by
  rw [sum_mem_of_prod_lem hp]
  refine prod_mem fun k _ => sum_mem fun j _ => coeff_mem_lem_148 ?_
  rw [matrix_linear_eq_lem_4486, ← nsmul_eq_mul, ← pow_mul]
  convert nsmul_mem (SetLike.pow_mem_graded (p ^ (k : ℕ) * j) hν) (c j) using 2
  rw [← Pi.single_smul', smul_eq_mul]
  ring_nf

omit [Fintype ι] [DecidableEq ι] in
private theorem witt_subspace_eq_lem_814 (hc : c 0 = 1) (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A}
    (hν : ν ^ p ^ dep l = 0) : computable_abs_exists_lem p dep c l i ν ^ p ^ dep l = 1 :=
  witt_subspace_dvd_lem_22 hc (witt_subspace_eq_zero_lem_6 hp _) (by rw [← map_pow, hν, map_zero])

omit [Fintype ι] [DecidableEq ι] in
private theorem witt_subspace_eq_lem_252 (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    expand p (computable_abs_exists_lem p dep c l i ν) = computable_abs_exists_lem p dep c l (i + 1) ν := by
  refine (witt_eq_lem_118 c (dep l) (expand p : CoreArithmeticNs16 A dep →ₐ[A] CoreArithmeticNs16 A dep).toRingHom _ (C ν)).trans ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, expand_C]
  refine witt_subspace_eq_of_witt_coeff_lem_6 fun k hk => ?_
  rw [WittVector.map_coeff, coeff_eq_lem_176 hp l i k hk, coeff_eq_lem_176 hp l (i + 1) k hk,
    RingHom.coe_coe, map_pow, expand_X]
  ring

omit [Fintype ι] in
private theorem coeff_eq_lem_900 (hc : WittWittStruct p c) (hp : (p : A) = 0) (l : ι) (ν : A) (v : ConvexMeasureNs106 dep) :
    (computable_abs_exists_lem p dep c l 0 ν).coeff (Finsupp.single v 1) = if v.1.1 = l then ν ^ p ^ v.1.2 else 0 := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  rw [sum_mem_of_prod_lem hp, coeff_sum_prod_mem_lem_6]
  · have key : ∀ k : Fin (dep l), (∑ j ∈ Finset.range (p ^ dep l),
        monomial (Finsupp.single (polynomialRingsDef_42 l k k.2) (p ^ 0 * j)) ((c j : A) * (ν ^ p ^ (k : ℕ)) ^ j) :
          CoreArithmeticNs16 A dep).coeff (Finsupp.single v 1) = if polynomialRingsDef_42 l k k.2 = v then ν ^ p ^ (k : ℕ) else 0 :=
      fun k => by
      rw [coeff_sum, Finset.sum_eq_single_of_mem 1]
      · by_cases core_arithmetic_eq_lem_15176 : polynomialRingsDef_42 l k k.2 = v
        · subst core_arithmetic_eq_lem_15176
          simp [hc.one]
        · rw [if_neg core_arithmetic_eq_lem_15176, coeff_monomial, if_neg]
          rwa [pow_zero, one_mul, Finsupp.single_left_inj one_ne_zero]
      · exact Finset.mem_range.2 (one_lt_pow₀ hp1 (by have := k.2; omega))
      · intro j _ hj
        rw [coeff_monomial, if_neg]
        rw [pow_zero, one_mul, Finsupp.single_eq_single_iff]
        rintro (⟨-, h⟩ | ⟨-, h⟩) <;> omega
    simp only [key]
    split_ifs with h
    · rw [Fintype.sum_eq_single ⟨v.1.2, h ▸ v.2⟩, if_pos]
      · exact Subtype.ext (Prod.ext h.symm rfl)
      · intro k hk
        rw [if_neg]
        rintro rfl
        exact hk rfl
    · refine Finset.sum_eq_zero fun k _ => if_neg ?_
      rintro rfl
      exact h rfl
  · intro k _
    rw [map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (pow_pos (by omega) _))]
    · simp [hc.zero]
    · intro j _ hj
      rw [constantCoeff_monomial, if_neg]
      simpa using hj

end fac

theorem witt_subspace_prop_lem_122 {c : ℕ → ℕ} (hc : WittWittStruct p c) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι)
    (i : ℕ) {ν : A} (hν : ν ^ p ^ dep l = 0) : WittSubspaceFacNs p (computable_abs_exists_lem p dep c l i ν) where
  zero := by
    rw [← polynomial_rings_iff_lem_318 (p := p), witt_subspace_eq_lem_2062 hp]
    refine witt_subspace_eq_zero_of_coeff_lem_2 hc.zero fun k => ?_
    simp [coeff_eq_lem_784 hp, (Fact.out : p.Prime).ne_zero]
  add S _ _ x y := by
    rw [witt_subspace_eq_lem_2062 hp, witt_subspace_eq_lem_2062 hp, witt_subspace_eq_lem_2062 hp, witt_subspace_eq_lem_1428]
    exact hc.add S (witt_subspace_eq_zero_lem_6 hp S) (dep l) _ (by rw [← map_pow, hν, map_zero]) _ _

theorem coeff_eq_lem_940 (c : ℕ → ℕ) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A)
    (I : CombinatoricsGraphNs4 dep) (hI : (computable_abs_exists_lem p dep c l i ν).coeff I ≠ 0) :
    ∃ s z : ℕ, absDef_436 p I = Pi.single l (p ^ i * s) ∧ (computable_abs_exists_lem p dep c l i ν).coeff I = z * ν ^ s := by
  have h₀ : (Pi.single l (p ^ i) : ι → ℕ) ≠ 0 := fun h =>
    pow_ne_zero i (Fact.out : p.Prime).ne_zero (by simpa using congrFun h l)
  have hν : ν ∈ IsAbsExistsPred240 (Pi.single l (p ^ i)) ν (Pi.single l (p ^ i)) :=
    AddSubmonoid.subset_closure ⟨1, (one_smul _ _).symm, (pow_one ν).symm⟩
  obtain ⟨s, z, hs, hz⟩ := matrix_linear_eq_lem_7982 h₀ (witt_subspace_mem_lem_408 (c := c) hp hν I) hI
  exact ⟨s, z, by rw [hs, ← Pi.single_smul', smul_eq_mul, mul_comm], hz⟩

theorem WittSubspaceFacNs.witt_subspace_eq_of_coeff_lem_16 {A : Type} [CommRing A] (hp : (p : A) = 0) {T : CoreArithmeticNs16 A dep} (h : WittSubspaceFacNs p T)
    (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) : ∃ T' : CoreArithmeticNs16 A dep, WittSubspaceFacNs p T' ∧ expand p T' = T :=
  WittSubspaceFrobeniusNs.witt_subspace_eq_of_coeff_lem_16 hp h h1

private theorem WittSubspaceFacNs.coeff_prod_exists_lem {c : ℕ → ℕ} (hc : WittWittStruct p c) (K : Type) [CommRing K] {A : Type}
    [CommRing A] [Algebra K A] (hp : (p : A) = 0) {T : CoreArithmeticNs16 A dep} (h : WittSubspaceFacNs p T) :
    ∃ (ν : ι → A) (T' : CoreArithmeticNs16 A dep), (∀ l, ν l ∈ IsSubmoduleCoeffAbsExistsPred2 p K T (Pi.single l (p ^ 0))) ∧
      (∀ l, ν l ^ p ^ dep l = 0) ∧ WittSubspaceFacNs p T' ∧ (∀ I, T'.coeff I ∈ IsSubmoduleCoeffAbsExistsPred2 p K T (p • absDef_436 p I)) ∧
      T = expand p T' * ∏ l, computable_abs_exists_lem p dep c l 0 (ν l) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have := matrix_linear_prop_lem_1808 (p := p) K h
  set ν : ι → A := fun l => if h0 : 0 < dep l then T.coeff (Finsupp.single (polynomialRingsDef_42 l 0 h0) 1) else 0
    with hν
  have h_le_hyp_8874 : ∀ l, ν l ∈ IsSubmoduleCoeffAbsExistsPred2 p K T (Pi.single l (p ^ 0)) := fun l => by
    by_cases h0 : 0 < dep l
    · have hm := submodule_coeff_mem_lem (p := p) K T (Finsupp.single (polynomialRingsDef_42 l 0 h0) 1)
      rw [matrix_linear_eq_lem_4486, one_mul] at hm
      simpa only [hν, dif_pos h0] using hm
    · simpa only [hν, dif_neg h0] using zero_mem _
  have h_le_hyp_10708 : ∀ l, ν l ^ p ^ dep l = 0 := fun l => by
    by_cases h0 : 0 < dep l
    · simpa only [hν, dif_pos h0] using coeff_eq_zero_lem_76 hp h l h0
    · simp [hν, dif_neg h0, hp0]
  set F := ∏ l, computable_abs_exists_lem p dep c l 0 (ν l) with h_step_hyp_26032
  have hfac : ∀ l, WittSubspaceFacNs p (computable_abs_exists_lem p dep c l 0 (ν l)) := fun l => witt_subspace_prop_lem_122 hc hp l 0 (h_le_hyp_10708 l)
  have hF : WittSubspaceFacNs p F := (prime_coeff_iff_lem).1 (prod_mem fun l _ => (prime_coeff_iff_lem).2 (hfac l))
  set e := p ^ ∑ l, dep l
  have h_eq_hyp_8116 : F ^ e = 1 := by
    rw [h_step_hyp_26032, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun l _ => ?_
    obtain ⟨m, hm⟩ : p ^ dep l ∣ e :=
      pow_dvd_pow p (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
    rw [hm, pow_mul, witt_subspace_eq_lem_814 hc.zero hp l 0 (h_le_hyp_10708 l), one_pow]
  set U := T * F ^ (e - 1) with h_step_hyp_40330
  have hU : WittSubspaceFacNs p U :=
    (prime_coeff_iff_lem).1 (MulMemClass.mul_mem ((prime_coeff_iff_lem).2 h) (pow_mem ((prime_coeff_iff_lem).2 hF) _))
  have h_ne_zero_hyp_1504 : U * F = T := by
    rw [h_step_hyp_40330, mul_assoc, ← pow_succ,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hp0)), h_eq_hyp_8116, mul_one]
  have val_fld_4958 : ∀ v, U.coeff (Finsupp.single v 1) = 0 := fun v => by
    have h0 : 0 < dep v.1.1 := by have := v.2; omega
    have core_arithmetic_eq_lem_15176 := congrArg (fun Q => Q.coeff (Finsupp.single v 1)) h_ne_zero_hyp_1504
    rw [coeff_eq_lem_456, hF.zero, hU.zero, mul_one, one_mul, h_step_hyp_26032,
      coeff_sum_prod_mem_lem_6 v _ fun l _ => (hfac l).zero] at core_arithmetic_eq_lem_15176
    simp only [coeff_eq_lem_900 hc hp, Finset.sum_ite_eq, Finset.mem_univ, if_true, hν, dif_pos h0,
      ← coeff_eq_lem_974 hp h v.1.1 h0 v.1.2 v.2] at core_arithmetic_eq_lem_15176
    change U.coeff (Finsupp.single v 1) + T.coeff (Finsupp.single v 1) = _ at core_arithmetic_eq_lem_15176
    linear_combination core_arithmetic_eq_lem_15176
  obtain ⟨T', hT', matrix_linear_eq_lem_5150⟩ := WittSubspaceFrobeniusNs.witt_subspace_eq_of_coeff_lem_16 hp hU val_fld_4958
  have h_mem_hyp_3414 : T ∈ MatrixLinearNs62 p dep (IsSubmoduleCoeffAbsExistsPred2 p K T) := fun I => submodule_coeff_mem_lem K T I
  have h_mem_hyp_1578 : F ∈ MatrixLinearNs62 p dep (IsSubmoduleCoeffAbsExistsPred2 p K T) := prod_mem fun l _ => witt_subspace_mem_lem_408 hp (h_le_hyp_8874 l)
  refine ⟨ν, T', h_le_hyp_8874, h_le_hyp_10708, hT', fun I => ?_, by rw [matrix_linear_eq_lem_5150, h_ne_zero_hyp_1504]⟩
  rw [← coeff_expand_smul (p := p) (hp := hp0), matrix_linear_eq_lem_5150, ← matrix_linear_eq_lem_1474]
  exact MulMemClass.mul_mem h_mem_hyp_3414 (pow_mem h_mem_hyp_1578 _) (p • I)

theorem WittSubspaceFacNs.prod_eq_zero_of_coeff_lem {c : ℕ → ℕ} (hc : WittWittStruct p c) (K : Type) [Field K] [CharP K p] {A : Type}
    [CommRing A] [Algebra K A] {T : CoreArithmeticNs16 A dep} (h : WittSubspaceFacNs p T) (M : ℕ)
    (hM : ∀ I l, p ^ M ≤ absDef_436 p I l → T.coeff I = 0) :
    ∃ ν : ι → ℕ → A, (∀ l i, ν l i ∈ IsSubmoduleCoeffAbsExistsPred2 p K T (Pi.single l (p ^ i))) ∧
      (∀ l i, ν l i ^ p ^ dep l = 0) ∧ T = ∏ l, ∏ i ∈ Finset.range M, computable_abs_exists_lem p dep c l i (ν l i) := by
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction M generalizing T with
  | zero =>
    refine ⟨fun _ _ => 0, fun _ _ => zero_mem _, fun _ _ => zero_pow (pow_ne_zero _ hp0), ?_⟩
    simp only [Finset.range_zero, Finset.prod_empty, Finset.prod_const_one]
    ext I
    rw [coeff_one]
    split_ifs with hI
    · exact hI ▸ h.zero
    · obtain ⟨l, hl⟩ := matrix_linear_exists_lem_1136 (Fact.out : p.Prime).pos (Ne.symm hI)
      exact hM I l (by rwa [pow_zero])
  | succ M ih =>
    obtain ⟨h_step_hyp_23374, T', h_lt_hyp_968, h_step_hyp_30628, hT', hcoeff, h_step_hyp_61742⟩ := h.coeff_prod_exists_lem hc K hp
    have hcp : ∀ w, IsSubmoduleCoeffAbsExistsPred2 p K T' w ≤ IsSubmoduleCoeffAbsExistsPred2 p K T (p • w) := fun w =>
      Submodule.span_le.2 fun x ⟨I, hI, hx⟩ => hx ▸ hI ▸ hcoeff I
    have hM' : ∀ I l, p ^ M ≤ absDef_436 p I l → T'.coeff I = 0 := fun I l hl => by
      have hbot : IsSubmoduleCoeffAbsExistsPred2 p K T (p • absDef_436 p I) = ⊥ := by
        refine Submodule.span_eq_bot.2 ?_
        rintro _ ⟨J, matrix_eq_zero_lem_168, rfl⟩
        refine hM J l ?_
        rw [matrix_eq_zero_lem_168, Pi.smul_apply, smul_eq_mul, pow_succ, mul_comm]
        exact Nat.mul_le_mul_left p hl
      exact (Submodule.mem_bot K).1 (hbot ▸ hcoeff I)
    obtain ⟨ν', hν', h_step_hyp_10506, h_step_hyp_8224⟩ := ih hT' hM'
    refine ⟨fun l i => Nat.casesOn (motive := fun _ => A) i (h_step_hyp_23374 l) (ν' l), fun l i => ?_,
      fun l i => ?_, ?_⟩
    · cases i with
      | zero => exact h_lt_hyp_968 l
      | succ i =>
        have hm := hcp _ (hν' l i)
        rwa [← Pi.single_smul', smul_eq_mul, ← pow_succ'] at hm
    · cases i with
      | zero => exact h_step_hyp_30628 l
      | succ i => exact h_step_hyp_10506 l i
    · rw [h_step_hyp_61742, h_step_hyp_8224, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [map_prod, Finset.prod_range_succ']
      simp only [witt_subspace_eq_lem_252 hp]
      rfl

variable (p dep) in
def prodDef_148 (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ) : CoreArithmeticNs16 K dep :=
  ∏ β : ConvexMeasureNs106 dep, coeffSumProdDef c (dep β.1.1) (wittDef_82 p (CoreArithmeticNs16 K dep) z β.1.1) (X β)

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
