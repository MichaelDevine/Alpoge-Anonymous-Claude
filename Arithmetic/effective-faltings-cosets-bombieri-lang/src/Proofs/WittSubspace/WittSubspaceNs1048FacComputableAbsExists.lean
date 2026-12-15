module
public import Proofs.MatrixLinear.WittSubspaceNs1048CommWittSubspaceFac
public import Proofs.WittSubspace.WittSubspaceNs1048CoeffSumProd
import Proofs.WittSubspace.WittSubspaceFrobeniusNsFrobeniusWittCoeffEq
import Proofs.MatrixLinear.WittSubspaceFrobeniusNsIsoPolynomialRings42

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p dep) in
def computable_abs_exists_lem (c : ℕ → ℕ) {A : Type} [CommRing A] (l : ι) (i : ℕ) (ν : A) : CoreArithmeticNs16 A dep :=
  coeffSumProdDef c (dep l) (ArtinGaloisNs1088.convexMeasureDef_12 (fun _ => i) (threeSiteGhzOrWittVar p dep A) l) (C ν)

section coeffSumProdDef
variable {c : ℕ → ℕ} {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} {ν : S}

omit [Fact p.Prime] in
private theorem witt_subspace_eq_of_witt_coeff_lem_6 (h : ∀ k < n, ξ.coeff k = η.coeff k) : coeffSumProdDef c n ξ ν = coeffSumProdDef c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

private theorem prime_coeff_sum_eq_zero_lem (hc : c 0 = 1) (n : ℕ) : ∑ i ∈ Finset.range (p ^ n), (c i : S) * 0 ^ i = 1 := by
  rw [Finset.sum_eq_single 0 (fun i _ hi => by rw [zero_pow hi, mul_zero])
    fun h => absurd (Finset.mem_range.2 (Nat.pow_pos (Fact.out : p.Prime).pos)) h, hc]
  simp

private theorem witt_subspace_eq_zero_of_coeff_lem_2 (hc : c 0 = 1) (h : ∀ k, ξ.coeff k * ν ^ p ^ k = 0) : coeffSumProdDef c n ξ ν = 1 :=
  Finset.prod_eq_one fun k _ => by rw [h k, prime_coeff_sum_eq_zero_lem hc]

private theorem witt_subspace_dvd_lem_22 (hc : c 0 = 1) (hp : (p : S) = 0) (hν : ν ^ p ^ n = 0) : coeffSumProdDef c n ξ ν ^ p ^ n = 1 := by
  have h : ν ∣ coeffSumProdDef c n ξ ν - 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, witt_eq_lem_118,
      witt_subspace_eq_zero_of_coeff_lem_2 hc, sub_self]
    intro k
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ν),
      zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne', mul_zero]
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) 1 (ν * u) n
  rw [eq_add_of_sub_eq' hu, hr, mul_pow, hν, hp]
  simp

end coeffSumProdDef

section fac
variable {c : ℕ → ℕ} {A : Type} [CommRing A]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem coeff_eq_zero_lem_186 (l : ι) (k : ℕ) (h : k < dep l) : (threeSiteGhzOrWittVar p dep A l).coeff k = X (WittSubspaceFrobeniusNs.polynomialRingsDef_42 l k h) :=
  WittSubspaceFrobeniusNs.coeff_eq_lem_622 (WittSubspaceFrobeniusNs.polynomialRingsDef_42 l k h)

omit [Fintype ι] [DecidableEq ι] in
private theorem witt_subspace_eq_lem_2062 (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) {S : Type} [CommRing S] [Algebra A S]
    (z : ArtinGaloisNs1088 p ι S) :
    ev A dep z (computable_abs_exists_lem p dep c l i ν) = coeffSumProdDef c (dep l) (ArtinGaloisNs1088.convexMeasureDef_12 (fun _ => i) z l) (algebraMap A S ν) := by
  have h := witt_eq_lem_118 c (dep l) (ev A dep z : CoreArithmeticNs16 A dep →+* S) (ArtinGaloisNs1088.convexMeasureDef_12 (fun _ => i) (threeSiteGhzOrWittVar p dep A) l) (C ν)
  have hC : (ev A dep z : CoreArithmeticNs16 A dep →+* S) (C ν) = algebraMap A S ν := (ev A dep z).commutes ν
  rw [hC] at h
  refine h.trans (witt_subspace_eq_of_witt_coeff_lem_6 fun k hk => ?_)
  rw [WittVector.map_coeff, WittSubspaceFrobeniusNs.coeff_eq_lem_784 (WittSubspaceFrobeniusNs.witt_subspace_eq_zero_lem_6 hp _), WittSubspaceFrobeniusNs.coeff_eq_lem_784 (WittSubspaceFrobeniusNs.witt_subspace_eq_zero_lem_6 hp _),
    map_pow, coeff_eq_zero_lem_186 l k hk, RingHom.coe_coe, ideal_eq_lem_354]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem sum_mem_of_prod_lem (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    computable_abs_exists_lem p dep c l i ν = ∏ k : Fin (dep l), ∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (WittSubspaceFrobeniusNs.polynomialRingsDef_42 l k k.2) (p ^ i * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) := by
  rw [computable_abs_exists_lem, coeffSumProdDef, Finset.prod_range]
  refine Finset.prod_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [WittSubspaceFrobeniusNs.coeff_eq_lem_784 (WittSubspaceFrobeniusNs.witt_subspace_eq_zero_lem_6 hp _), coeff_eq_zero_lem_186 l k k.2, ← C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, map_natCast]
  ring

omit [Fintype ι] in
private theorem witt_subspace_mem_lem_408 {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A] {Φ : (ι → ℕ) → σ}
    [SetLike.GradedMonoid Φ] (hp : (p : A) = 0) {l : ι} {i : ℕ} {ν : A} (hν : ν ∈ Φ (Pi.single l (p ^ i))) :
    computable_abs_exists_lem p dep c l i ν ∈ WittSubspaceFrobeniusNs.MatrixLinearNs62 p dep Φ := by
  rw [sum_mem_of_prod_lem hp]
  refine prod_mem fun k _ => sum_mem fun j _ => WittSubspaceFrobeniusNs.coeff_mem_lem_148 ?_
  have e : absDef_436 p (Finsupp.single (WittSubspaceFrobeniusNs.polynomialRingsDef_42 l k k.2) (p ^ i * j)) =
      (p ^ (k : ℕ) * j) • (Pi.single l (p ^ i) : ι → ℕ) := by
    rw [WittSubspaceFrobeniusNs.matrix_linear_eq_lem_4486, ← Pi.single_smul, smul_eq_mul]
    congr 1
    ring
  rw [e, ← nsmul_eq_mul, ← pow_mul]
  exact nsmul_mem (SetLike.pow_mem_graded _ hν) _

omit [Fintype ι] [DecidableEq ι] in
private theorem witt_subspace_eq_lem_814 (hc : c 0 = 1) (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A} (hν : ν ^ p ^ dep l = 0) :
    computable_abs_exists_lem p dep c l i ν ^ p ^ dep l = 1 :=
  witt_subspace_dvd_lem_22 hc (WittSubspaceFrobeniusNs.witt_subspace_eq_zero_lem_6 hp _) (by rw [← map_pow, hν, map_zero])

omit [Fintype ι] [DecidableEq ι] in
private theorem witt_subspace_eq_lem_252 (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    expand p (computable_abs_exists_lem p dep c l i ν) = computable_abs_exists_lem p dep c l (i + 1) ν := by
  rw [← witt_subspace_eq_lem_1172 (p := p) (expand p _), ← WittSubspaceFrobeniusNs.witt_subspace_eq_lem_1296 hp, witt_subspace_eq_lem_2062 hp]
  rfl

omit [Fintype ι] in
private theorem coeff_eq_lem_900 (hc : WittWittStruct p c) (hp : (p : A) = 0) (l : ι) (ν : A) (v : ConvexMeasureNs106 dep) :
    (computable_abs_exists_lem p dep c l 0 ν).coeff (Finsupp.single v 1) = if v.1.1 = l then ν ^ p ^ v.1.2 else 0 := by
  have hconst : ∀ k : Fin (dep l), constantCoeff (∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (WittSubspaceFrobeniusNs.polynomialRingsDef_42 l k k.2) (p ^ 0 * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j)) = 1 := fun k => by
    rw [map_sum, ← prime_coeff_sum_eq_zero_lem (p := p) hc.zero (dep l)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp [constantCoeff_monomial, hj]
  have matrixLinearDef_1242 : ∀ k : Fin (dep l), (∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (WittSubspaceFrobeniusNs.polynomialRingsDef_42 l k k.2) (p ^ 0 * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) : CoreArithmeticNs16 A dep).coeff
        (Finsupp.single v 1) = if WittSubspaceFrobeniusNs.polynomialRingsDef_42 l k k.2 = v then ν ^ p ^ (k : ℕ) else 0 := fun k => by
    have h1 : 1 ∈ Finset.range (p ^ dep l) :=
      Finset.mem_range.2 (Nat.one_lt_pow k.pos.ne' (Fact.out : p.Prime).one_lt)
    rw [coeff_sum, Finset.sum_eq_single_of_mem 1 h1]
    · simp [coeff_monomial, hc.one, Finsupp.single_left_inj]
    · intro j _ hj
      simp [coeff_monomial, Finsupp.single_eq_single_iff, hj]
  rw [sum_mem_of_prod_lem hp, WittSubspaceFrobeniusNs.coeff_sum_prod_mem_lem_6 v _ fun k _ => hconst k, Finset.sum_congr rfl fun k _ => matrixLinearDef_1242 k]
  obtain ⟨⟨l', k'⟩, core_arithmetic_eq_lem_15176⟩ := v
  split_ifs with h
  · obtain rfl : l' = l := h
    rw [Finset.sum_eq_single_of_mem ⟨k', core_arithmetic_eq_lem_15176⟩ (Finset.mem_univ _)]
    · exact ite_eq_left rfl
    · exact fun k _ hk => ite_eq_right fun e => hk (Fin.ext (congrArg (fun u : ConvexMeasureNs106 dep => u.1.2) e))
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right fun e => h (congrArg (fun u : ConvexMeasureNs106 dep => u.1.1) e).symm

end fac

theorem witt_subspace_prop_lem_122 {c : ℕ → ℕ} (hc : WittWittStruct p c) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A}
    (hν : ν ^ p ^ dep l = 0) : WittSubspaceFacNs p (computable_abs_exists_lem p dep c l i ν) := by
  refine ⟨?_, fun S _ _ x y => ?_⟩
  · rw [← polynomial_rings_iff_lem_318 (p := p), witt_subspace_eq_lem_2062 hp]
    refine witt_subspace_eq_zero_of_coeff_lem_2 hc.zero fun k => ?_
    rw [WittSubspaceFrobeniusNs.coeff_eq_lem_784 hp, Pi.zero_apply, WittVector.zero_coeff,
      zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne', zero_mul]
  · rw [witt_subspace_eq_lem_2062 hp, witt_subspace_eq_lem_2062 hp, witt_subspace_eq_lem_2062 hp, WittSubspaceFrobeniusNs.witt_subspace_eq_lem_1428, Pi.add_apply]
    exact hc.add S (WittSubspaceFrobeniusNs.witt_subspace_eq_zero_lem_6 hp S) _ _ (by rw [← map_pow, hν, map_zero]) _ _

theorem coeff_eq_lem_940 (c : ℕ → ℕ) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) (I : CombinatoricsGraphNs4 dep)
    (hI : (computable_abs_exists_lem p dep c l i ν).coeff I ≠ 0) :
    ∃ s z : ℕ, absDef_436 p I = Pi.single l (p ^ i * s) ∧ (computable_abs_exists_lem p dep c l i ν).coeff I = z * ν ^ s := by
  have hν : ν ∈ WittSubspaceFrobeniusNs.IsAbsExistsPred240 (Pi.single l (p ^ i)) ν (Pi.single l (p ^ i)) :=
    AddSubmonoid.subset_closure ⟨1, (one_smul _ _).symm, (pow_one _).symm⟩
  have h0 : (Pi.single l (p ^ i) : ι → ℕ) ≠ 0 :=
    Pi.single_ne_zero_iff.2 (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
  obtain ⟨s, z, hs, hz⟩ := WittSubspaceFrobeniusNs.matrix_linear_eq_lem_7982 h0 (witt_subspace_mem_lem_408 hp hν I) hI
  exact ⟨s, z, by rw [hs, ← Pi.single_smul, smul_eq_mul, mul_comm], hz⟩

theorem WittSubspaceFacNs.witt_subspace_eq_of_coeff_lem_16 {A : Type} [CommRing A] (hp : (p : A) = 0) {T : CoreArithmeticNs16 A dep} (h : WittSubspaceFacNs p T)
    (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) : ∃ T' : CoreArithmeticNs16 A dep, WittSubspaceFacNs p T' ∧ expand p T' = T :=
  WittSubspaceFrobeniusNs.witt_subspace_eq_of_coeff_lem_16 hp h h1

private theorem WittSubspaceFacNs.coeff_prod_exists_lem {c : ℕ → ℕ} (hc : WittWittStruct p c) (K : Type) [CommRing K] {A : Type} [CommRing A]
    [Algebra K A] (hp : (p : A) = 0) {T : CoreArithmeticNs16 A dep} (h : WittSubspaceFacNs p T) :
    ∃ (ν : ι → A) (T' : CoreArithmeticNs16 A dep), (∀ l, ν l ∈ IsSubmoduleCoeffAbsExistsPred2 p K T (Pi.single l (p ^ 0))) ∧ (∀ l, ν l ^ p ^ dep l = 0) ∧
      WittSubspaceFacNs p T' ∧ (∀ I, T'.coeff I ∈ IsSubmoduleCoeffAbsExistsPred2 p K T (p • absDef_436 p I)) ∧
      T = expand p T' * ∏ l, computable_abs_exists_lem p dep c l 0 (ν l) := by
  have := WittSubspaceFrobeniusNs.matrix_linear_prop_lem_1808 K h
  let ν : ι → A := fun l => if h0 : 0 < dep l then T.coeff (Finsupp.single (WittSubspaceFrobeniusNs.polynomialRingsDef_42 l 0 h0) 1) else 0
  have hmem : ∀ l, ν l ∈ IsSubmoduleCoeffAbsExistsPred2 p K T (Pi.single l (p ^ 0)) := fun l => by
    simp only [ν]
    split_ifs with h0
    · have := WittSubspaceFrobeniusNs.submodule_coeff_mem_lem (p := p) K T (Finsupp.single (WittSubspaceFrobeniusNs.polynomialRingsDef_42 l 0 h0) 1)
      rwa [WittSubspaceFrobeniusNs.matrix_linear_eq_lem_4486, one_mul] at this
    · exact zero_mem _
  have hnil : ∀ l, ν l ^ p ^ dep l = 0 := fun l => by
    simp only [ν]
    split_ifs with h0
    · exact WittSubspaceFrobeniusNs.coeff_eq_zero_lem_76 hp h l h0
    · exact zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
  have hfac : ∀ l, WittSubspaceFacNs p (computable_abs_exists_lem p dep c l 0 (ν l)) := fun l => witt_subspace_prop_lem_122 hc hp l 0 (hnil l)
  set G : CoreArithmeticNs16 A dep := ∏ l, computable_abs_exists_lem p dep c l 0 (ν l) with hG
  have h_coeff_hyp_2 : ∀ v, G.coeff (Finsupp.single v 1) = T.coeff (Finsupp.single v 1) := fun v => by
    have h0 : 0 < dep v.1.1 := Nat.zero_lt_of_lt v.2
    rw [hG, WittSubspaceFrobeniusNs.coeff_sum_prod_mem_lem_6 v _ fun l _ => (hfac l).zero,
      Finset.sum_congr rfl fun l _ => coeff_eq_lem_900 hc hp l (ν l) v, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ _)]
    simp only [ν, dite_eq_left h0]
    exact (WittSubspaceFrobeniusNs.coeff_eq_lem_974 hp h v.1.1 h0 v.1.2 v.2).symm
  have val_fld_2938 : constantCoeff G = 1 := by rw [hG, map_prod, Finset.prod_eq_one fun l _ => (hfac l).zero]
  let H : CoreArithmeticNs16 A dep := ∏ l, computable_abs_exists_lem p dep c l 0 (ν l) ^ (p ^ dep l - 1)
  have hHG : H * G = 1 := by
    rw [hG, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun l _ => ?_
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pow_pos (Fact.out : p.Prime).pos), witt_subspace_eq_lem_814 hc.zero hp l 0 (hnil l)]
  have hT : T * H * G = T := by rw [mul_assoc, hHG, mul_one]
  have h_step_hyp_36386 : WittSubspaceFacNs p (T * H) :=
    (WittSubspaceFrobeniusNs.card_sum_dvd_lem p dep A).mul_mem h (prod_mem fun l _ => pow_mem (WittSubspaceFrobeniusNs.prime_coeff_iff_lem.2 (hfac l)) _)
  have hiso : T * H ∈ WittSubspaceFrobeniusNs.MatrixLinearNs62 p dep (IsSubmoduleCoeffAbsExistsPred2 p K T) :=
    (WittSubspaceFrobeniusNs.MatrixLinearNs62 p dep _).mul_mem (WittSubspaceFrobeniusNs.submodule_coeff_mem_lem K T) (prod_mem fun l _ => pow_mem (witt_subspace_mem_lem_408 hp (hmem l)) _)
  have matrixLinearDef_1242 : ∀ v, (T * H).coeff (Finsupp.single v 1) = 0 := fun v => by
    have := WittSubspaceFrobeniusNs.coeff_eq_lem_456 v (T * H) G
    rw [hT, val_fld_2938, h_step_hyp_36386.zero, mul_one, one_mul, h_coeff_hyp_2] at this
    exact left_eq_add.1 (this.trans (add_comm _ _))
  obtain ⟨T', hT', e⟩ := h_step_hyp_36386.witt_subspace_eq_of_coeff_lem_16 hp matrixLinearDef_1242
  refine ⟨ν, T', hmem, hnil, hT', fun I => ?_, by rw [e, hT]⟩
  rw [← coeff_expand_smul p (Fact.out : p.Prime).ne_zero, e, ← WittSubspaceFrobeniusNs.matrix_linear_eq_lem_1474]
  exact hiso _

theorem WittSubspaceFacNs.prod_eq_zero_of_coeff_lem {c : ℕ → ℕ} (hc : WittWittStruct p c) (K : Type) [Field K] [CharP K p] {A : Type} [CommRing A]
    [Algebra K A] {T : CoreArithmeticNs16 A dep} (h : WittSubspaceFacNs p T) (M : ℕ) (hM : ∀ I l, p ^ M ≤ absDef_436 p I l → T.coeff I = 0) :
    ∃ ν : ι → ℕ → A, (∀ l i, ν l i ∈ IsSubmoduleCoeffAbsExistsPred2 p K T (Pi.single l (p ^ i))) ∧ (∀ l i, ν l i ^ p ^ dep l = 0) ∧
      T = ∏ l, ∏ i ∈ Finset.range M, computable_abs_exists_lem p dep c l i (ν l i) := by
  have hp : (p : A) = 0 := WittSubspaceFrobeniusNs.witt_subspace_eq_zero_lem_6 (CharP.cast_eq_zero K p) A
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  induction M generalizing T with
  | zero =>
    refine ⟨0, fun _ _ => zero_mem _, fun l _ => zero_pow (Nat.pow_pos hp0).ne', ?_⟩
    simp only [Finset.range_zero, Finset.prod_empty, Finset.prod_const_one]
    ext I
    rw [coeff_one]
    split_ifs with hI
    · exact hI ▸ h.zero
    · obtain ⟨l, hl⟩ := WittSubspaceFrobeniusNs.matrix_linear_exists_lem_1136 hp0 (Ne.symm hI)
      exact hM I l (by rwa [pow_zero])
  | succ M ih =>
    obtain ⟨h_step_hyp_23374, T', hmem, hnil, hT', hcoeff, e⟩ := h.coeff_prod_exists_lem hc K hp
    have hle : ∀ w, IsSubmoduleCoeffAbsExistsPred2 p K T' w ≤ IsSubmoduleCoeffAbsExistsPred2 p K T (p • w) := fun w => Submodule.span_le.2 <| by
      rintro _ ⟨I, rfl, rfl⟩
      exact hcoeff I
    have hM' : ∀ I l, p ^ M ≤ absDef_436 p I l → T'.coeff I = 0 := fun I l hl => by
      have : IsSubmoduleCoeffAbsExistsPred2 p K T (p • absDef_436 p I) ≤ ⊥ := Submodule.span_le.2 <| by
        rintro _ ⟨J, matrix_eq_zero_lem_168, rfl⟩
        refine hM J l ?_
        rw [matrix_eq_zero_lem_168, pow_succ', Pi.smul_apply, smul_eq_mul]
        exact Nat.mul_le_mul_left p hl
      exact this (hcoeff I)
    obtain ⟨ν, hν, h_step_hyp_2848, e'⟩ := ih hT' hM'
    refine ⟨fun l i => Nat.casesOn i (h_step_hyp_23374 l) (ν l), fun l i => ?_, fun l i => ?_, ?_⟩
    · cases i with
      | zero => exact hmem l
      | succ i =>
        have := hle _ (hν l i)
        rwa [← Pi.single_smul, smul_eq_mul, ← pow_succ'] at this
    · cases i with
      | zero => exact hnil l
      | succ i => exact h_step_hyp_2848 l i
    · rw [e, e', map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [Finset.prod_range_succ', map_prod, Finset.prod_congr rfl fun i _ => witt_subspace_eq_lem_252 hp l i (ν l i)]
      rfl

variable (p dep) in
def prodDef_148 (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ) : CoreArithmeticNs16 K dep :=
  ∏ β : ConvexMeasureNs106 dep, coeffSumProdDef c (dep β.1.1) (wittDef_82 p (CoreArithmeticNs16 K dep) z β.1.1) (X β)

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
