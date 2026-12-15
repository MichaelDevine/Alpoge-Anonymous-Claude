import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs3042MvpolyPolyEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial PolynomialRingsNs
noncomputable section

abbrev IsFinrankSubmoduleAbsLePred (V : ValuationSubring ArtinGaloisStruct462) : Type := IsLocalRing.ResidueField V

open Classical in
def mvpolyPolyDef_982 (V : ValuationSubring ArtinGaloisStruct462) (a : ArtinGaloisStruct462) : IsFinrankSubmoduleAbsLePred V :=
  if h : a ∈ V then IsLocalRing.residue V ⟨a, h⟩ else 0

def mvpolyPolyIdealDef_78 {ι : Type} (V : ValuationSubring ArtinGaloisStruct462) (P : MvPolynomial ι ArtinGaloisStruct462) : MvPolynomial ι (IsFinrankSubmoduleAbsLePred V) :=
  ∑ m ∈ P.support, monomial m (mvpolyPolyDef_982 V (P.coeff m))

def IsMvpolyPolyIdealMemPred8 (S : WittSubspaceNs1120 ArtinGaloisStruct462) (V : ValuationSubring ArtinGaloisStruct462) : Ideal (MvPolynomial S.ι (IsFinrankSubmoduleAbsLePred V)) :=
  Ideal.span (mvpolyPolyIdealDef_78 V '' {P | P ∈ S.I ∧ ∀ m, P.coeff m ∈ V})

def PolynomialRingsNs1974 (S : WittSubspaceNs1120 ArtinGaloisStruct462) (V : ValuationSubring ArtinGaloisStruct462) (i : S.ι) : MvPolynomial S.ι (IsFinrankSubmoduleAbsLePred V) := mvpolyPolyIdealDef_78 V (S.F i)

structure MvpolyPolyMvpolyStruct8 (S : WittSubspaceNs1120 ArtinGaloisStruct462) (V : ValuationSubring ArtinGaloisStruct462) : Prop where
  coef : ∀ i m, (S.F i).coeff m ∈ V
  prime : (IsMvpolyPolyIdealMemPred8 S V).IsPrime
  normal : IsIntegrallyClosed (MvPolynomial S.ι (IsFinrankSubmoduleAbsLePred V) ⧸ IsMvpolyPolyIdealMemPred8 S V)
  indep : ∀ P : MvPolynomial (Fin S.n) (IsFinrankSubmoduleAbsLePred V), rename Sum.inl P ∈ IsMvpolyPolyIdealMemPred8 S V → P = 0
  integral : ∀ j, ∃ χ : Polynomial (MvPolynomial (Fin S.n) (IsFinrankSubmoduleAbsLePred V)), χ.Monic ∧
    χ.eval₂ (rename Sum.inl : _ →ₐ[IsFinrankSubmoduleAbsLePred V] MvPolynomial S.ι (IsFinrankSubmoduleAbsLePred V)).toRingHom (X (Sum.inr j)) ∈ IsMvpolyPolyIdealMemPred8 S V
  maps : ∀ P ∈ IsMvpolyPolyIdealMemPred8 S V, bind₁ (PolynomialRingsNs1974 S V) P ∈ IsMvpolyPolyIdealMemPred8 S V
  pole : ∀ (Ω : Type) [Field Ω] [Algebra (IsFinrankSubmoduleAbsLePred V) Ω] (y : S.ι → Ω) (O : ValuationSubring Ω), Over (IsFinrankSubmoduleAbsLePred V) O →
    IsMvpolyPolyIdealMemPred8 S V ≤ polyIdealPrimeDef (IsFinrankSubmoduleAbsLePred V) y →
    max 1 (valDef_34 O fun i => aeval y (PolynomialRingsNs1974 S V (.inl i))) = max 1 (valDef_34 O fun i => y (.inl i)) ^ S.d

def matrixLinearDef_1630 (S : WittSubspaceNs1120 ArtinGaloisStruct462) (V : ValuationSubring ArtinGaloisStruct462) (h : MvpolyPolyMvpolyStruct8 S V) : ArtinGaloisNs1976 (IsFinrankSubmoduleAbsLePred V) where
  n := S.n
  M := S.M
  d := S.d
  two_le := S.two_le
  I := IsMvpolyPolyIdealMemPred8 S V
  prime := h.prime
  normal := h.normal
  indep := h.indep
  integral := h.integral
  F := PolynomialRingsNs1974 S V
  maps := h.maps
  pole := h.pole

theorem poly_eq_lem_240 (V : ValuationSubring ArtinGaloisStruct462) : IsAlgClosed (IsFinrankSubmoduleAbsLePred V) := by
  open Polynomial in
  refine IsAlgClosed.of_exists_root _ (fun p matrix_linear_eq_lem_7668 hirr => ?_)
  obtain ⟨q, h_step_hyp_9986, h_nat_deg_hyp_38, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.map_surjective (IsLocalRing.residue V) IsLocalRing.residue_surjective p) matrix_linear_eq_lem_7668
  have IsPolyCoeffNatDegLePred6 : (q.map (algebraMap V ArtinGaloisStruct462)).degree ≠ 0 := by
    rw [hqm.degree_map, h_nat_deg_hyp_38]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ IsPolyCoeffNatDegLePred6
  have hint : IsIntegral V a := ⟨q, hqm, by rw [← Polynomial.eval_map]; exact ha⟩
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := ArtinGaloisStruct462)).1 hint
  have hy : q.eval y = 0 := by
    have h0 : algebraMap V ArtinGaloisStruct462 (q.eval y) = 0 := by
      rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      exact ha
    exact (map_eq_zero_iff _ (IsFractionRing.injective V ArtinGaloisStruct462)).1 h0
  refine ⟨IsLocalRing.residue V y, ?_⟩
  rw [← h_step_hyp_9986, Polynomial.eval_map, Polynomial.eval₂_at_apply, hy, map_zero]

theorem val_lt_lem_198 (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (O : ValuationSubring Ω) (p : ℕ)
    (h : O.valuation (p : Ω) < 1) : (O.comap (algebraMap ArtinGaloisStruct462 Ω)).valuation (p : ArtinGaloisStruct462) < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have hmem : ((p : ArtinGaloisStruct462)) ∈ O.comap (algebraMap ArtinGaloisStruct462 Ω) := by
    rw [ValuationSubring.mem_comap, map_natCast]
    exact natCast_mem O p
  have h1 : (O.comap (algebraMap ArtinGaloisStruct462 Ω)).valuation (p : ArtinGaloisStruct462) = 1 :=
    le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 hmem) hc
  have hinv : ((p : ArtinGaloisStruct462))⁻¹ ∈ O.comap (algebraMap ArtinGaloisStruct462 Ω) := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, h1, inv_one]
  rw [ValuationSubring.mem_comap, map_inv₀, map_natCast, ← ValuationSubring.valuation_le_one_iff,
    map_inv₀] at hinv
  have hp0 : O.valuation (p : Ω) ≠ 0 := by
    intro h0
    rw [h0, inv_zero] at hinv
    have : (p : ArtinGaloisStruct462) = 0 := by
      rw [← map_eq_zero_iff _ (algebraMap ArtinGaloisStruct462 Ω).injective, map_natCast]
      exact (Valuation.zero_iff _).1 h0
    rw [this, map_zero] at h1
    exact zero_ne_one h1
  have := (inv_le_one₀ (pos_iff_ne_zero.2 hp0)).1 hinv
  exact absurd h (not_lt.2 this)

theorem mvpoly_poly_coeff_exists_lem_34 (V : ValuationSubring ArtinGaloisStruct462) (a : V) : mvpolyPolyDef_982 V (a : ArtinGaloisStruct462) = IsLocalRing.residue V a := by
  simp [mvpolyPolyDef_982, a.2]

theorem mvpoly_poly_eq_lem_506 {ι : Type} (V : ValuationSubring ArtinGaloisStruct462) (P : MvPolynomial ι ArtinGaloisStruct462)
    (hP : ∀ m, P.coeff m ∈ V) :
    ∃ Q : MvPolynomial ι V, map V.subtype Q = P ∧ map (IsLocalRing.residue V) Q = mvpolyPolyIdealDef_78 V P := by
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, hP m⟩, ?_, ?_⟩
  · rw [map_sum]
    simp only [map_monomial]
    exact (MvPolynomial.as_sum P).symm
  · rw [map_sum]
    simp only [map_monomial]
    unfold mvpolyPolyIdealDef_78
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mvpoly_poly_coeff_exists_lem_34 V ⟨P.coeff m, hP m⟩]

theorem matrix_linear_eq_of_mvpoly_poly_lem_388 {ι : Type} (V : ValuationSubring ArtinGaloisStruct462) (P : MvPolynomial ι ArtinGaloisStruct462)
    (hP : ∀ m, P.coeff m ∈ V) (w : ι → ArtinGaloisStruct462) (hw : ∀ i, w i ∈ V) :
    aeval (fun i => mvpolyPolyDef_982 V (w i)) (mvpolyPolyIdealDef_78 V P) = mvpolyPolyDef_982 V (aeval w P) := by
  obtain ⟨Q, h1, h2⟩ := mvpoly_poly_eq_lem_506 V P hP
  set w' : ι → V := fun i => ⟨w i, hw i⟩
  have hw1 : (fun i => mvpolyPolyDef_982 V (w i)) = fun i => IsLocalRing.residue V (w' i) := by
    funext i; exact mvpoly_poly_coeff_exists_lem_34 V (w' i)
  have core_arithmetic_exists_lem_718 : w = fun i => V.subtype (w' i) := by funext i; rfl
  rw [← h2, ← h1, hw1, core_arithmetic_exists_lem_718, aeval_def, eval₂_map, aeval_def, eval₂_map]
  have e1 : eval₂ ((algebraMap (IsFinrankSubmoduleAbsLePred V) (IsFinrankSubmoduleAbsLePred V)).comp (IsLocalRing.residue V))
      (fun i => IsLocalRing.residue V (w' i)) Q = IsLocalRing.residue V (eval w' Q) := by
    rw [eval_eq, eval₂_eq, map_sum]
    simp [map_prod, map_pow]
  have e2 : eval₂ ((algebraMap ArtinGaloisStruct462 ArtinGaloisStruct462).comp V.subtype) (fun i => V.subtype (w' i)) Q =
      ((eval w' Q : V) : ArtinGaloisStruct462) := by
    rw [eval_eq, eval₂_eq]
    simp
  rw [e1, e2, mvpoly_poly_coeff_exists_lem_34]

theorem matrix_linear_eq_lem_4226 (S : WittSubspaceNs1120 ArtinGaloisStruct462) (V : ValuationSubring ArtinGaloisStruct462) (h : MvpolyPolyMvpolyStruct8 S V) (w : S.ι → ArtinGaloisStruct462) (hw : ∀ i, w i ∈ V) :
    (matrixLinearDef_1630 S V h).matrix_linear_exists_lem_20 (fun i => mvpolyPolyDef_982 V (w i)) = fun i => mvpolyPolyDef_982 V (S.matrix_linear_exists_lem_20 w i) := by
  funext j
  show aeval (fun i => mvpolyPolyDef_982 V (w i)) (PolynomialRingsNs1974 S V j) = mvpolyPolyDef_982 V (aeval w (S.F j))
  exact matrix_linear_eq_of_mvpoly_poly_lem_388 V (S.F j) (h.coef j) w hw

theorem matrix_linear_mem_lem_1906 (S : WittSubspaceNs1120 ArtinGaloisStruct462) (V : ValuationSubring ArtinGaloisStruct462) (h : MvpolyPolyMvpolyStruct8 S V) (w : S.ι → ArtinGaloisStruct462)
    (hw : ∀ i, w i ∈ V) (i : S.ι) : S.matrix_linear_exists_lem_20 w i ∈ V := by
  show aeval w (S.F i) ∈ V
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine V.toSubring.sum_mem fun m _ => V.toSubring.mul_mem ?_ ?_
  · simpa using h.coef i m
  · exact V.toSubring.prod_mem fun j _ => V.toSubring.pow_mem (hw j) _

theorem matrix_linear_mem_lem_2196 (S : WittSubspaceNs1120 ArtinGaloisStruct462) (V : ValuationSubring ArtinGaloisStruct462) (h : MvpolyPolyMvpolyStruct8 S V) (x : S.ι → ArtinGaloisStruct462) (hx : ∀ i, x i ∈ V) :
    ∀ n i, S.matrix_linear_exists_lem_20^[n] x i ∈ V := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply']
    exact matrix_linear_mem_lem_1906 S V h _ ih i

theorem abs_exists_of_prime_val_lem_2 (K : IntermediateField ℚ ArtinGaloisStruct462) (hK : FiniteDimensional ℚ K)
    (V : ValuationSubring ArtinGaloisStruct462) (p : ℕ) (hp : p.Prime) (hV : V.valuation (p : ArtinGaloisStruct462) < 1) :
    {r : IsFinrankSubmoduleAbsLePred V | ∃ a : V, (a : ArtinGaloisStruct462) ∈ K ∧ IsLocalRing.residue V a = r}.Finite := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hpk : ((p : ℕ) : IsFinrankSubmoduleAbsLePred V) = 0 := by
    have hm : (p : V) ∈ IsLocalRing.maximalIdeal V := by
      rw [ValuationSubring.valuation_lt_one_iff]; simpa using hV
    rw [← map_natCast (IsLocalRing.residue V)]
    exact (IsLocalRing.residue_eq_zero_iff _).2 hm
  have : CharP (IsFinrankSubmoduleAbsLePred V) p := (CharP.charP_iff_prime_eq_zero hp).2 hpk
  let _ : Algebra (ZMod p) (IsFinrankSubmoduleAbsLePred V) := ZMod.algebra (IsFinrankSubmoduleAbsLePred V) p
  set S0 := {r : IsFinrankSubmoduleAbsLePred V | ∃ a : V, (a : ArtinGaloisStruct462) ∈ K ∧ IsLocalRing.residue V a = r} with hS0
  have key : ∀ t : Finset (IsFinrankSubmoduleAbsLePred V), (LinearIndependent (ZMod p) fun i : t => (i : IsFinrankSubmoduleAbsLePred V)) →
      (t : Set (IsFinrankSubmoduleAbsLePred V)) ⊆ S0 → t.card ≤ Module.finrank ℚ K := by
    intro t ht primeSpectrumIdealPrimeDef
    have hlift : ∀ i : t, ∃ a : V, (a : ArtinGaloisStruct462) ∈ K ∧ IsLocalRing.residue V a = i := fun i => primeSpectrumIdealPrimeDef i.2
    choose a haK matrix_linear_eq_zero_lem_1486 using hlift
    let f : t → K := fun i => ⟨a i, haK i⟩
    have h_lin_indep_hyp_18 : LinearIndependent ℤ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      by_contra coeff_ne_zero_of_val_lem
      push Not at coeff_ne_zero_of_val_lem
      obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := coeff_ne_zero_of_val_lem
      obtain ⟨h, hgh, hgcd⟩ := Finset.extract_gcd g (Finset.univ_nonempty_iff.2 ⟨i0⟩)
      have hd : Finset.univ.gcd g ≠ 0 := by
        intro core_arithmetic_exists_lem_828; apply matrix_linear_eq_zero_lem_1390; rw [Finset.gcd_eq_zero_iff] at core_arithmetic_exists_lem_828; exact core_arithmetic_exists_lem_828 i0 (Finset.mem_univ _)
      have hh : ∑ i, h i • f i = 0 := by
        have h2 : (Finset.univ.gcd g) • ∑ i, h i • f i = 0 := by
          rw [Finset.smul_sum, ← hg]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [hgh i (Finset.mem_univ _), mul_smul]
        exact (smul_eq_zero.1 h2).resolve_left hd
      have hV0 : ∑ i, (h i : V) * a i = 0 := by
        apply Subtype.ext
        have h3 := congrArg (fun z : K => (z : ArtinGaloisStruct462)) hh
        simpa [f, zsmul_eq_mul] using h3
      have hk : ∑ i, ((h i : ZMod p)) • (i : IsFinrankSubmoduleAbsLePred V) = 0 := by
        have h4 := congrArg (IsLocalRing.residue V) hV0
        rw [map_sum, map_zero] at h4
        rw [← h4]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_intCast, matrix_linear_eq_zero_lem_1486 i, Algebra.smul_def, map_intCast]
      have core_arithmetic_eq_lem_7230 : ∀ i, (p : ℤ) ∣ h i := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ((Fintype.linearIndependent_iff.1 ht) (fun i => (h i : ZMod p)) hk i)
      have h5 : (p : ℤ) ∣ Finset.univ.gcd h := Finset.dvd_gcd fun i _ => core_arithmetic_eq_lem_7230 i
      rw [hgcd] at h5
      have core_arithmetic_eq_lem_23628 : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (Int.natCast_nonneg p) h5
      exact hp.ne_one (by exact_mod_cast core_arithmetic_eq_lem_23628)
    have h_mem_hyp_2654 : LinearIndependent ℚ f := (LinearIndependent.iff_fractionRing ℤ ℚ).1 h_lin_indep_hyp_18
    have h7 := h_mem_hyp_2654.fintype_card_le_finrank
    simpa using h7
  obtain ⟨b, h_le_hyp_6578, h_eq_hyp_8328, h_eq_hyp_1432⟩ := exists_linearIndependent (ZMod p) S0
  have h_supp_eq_hyp_14 : b.Finite := by
    by_contra hinf
    obtain ⟨t, val_prod_le_lem_4, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank ℚ K + 1)
    have h_eq_hyp_8232 : LinearIndependent (ZMod p) fun i : t => (i : IsFinrankSubmoduleAbsLePred V) := h_eq_hyp_1432.comp (fun i : t => (⟨i.1, val_prod_le_lem_4 i.2⟩ : b)) (fun i j hij => by simp only [Subtype.mk.injEq] at hij; exact Subtype.ext hij)
    have := key t h_eq_hyp_8232 (val_prod_le_lem_4.trans h_le_hyp_6578)
    omega
  have : FiniteDimensional (ZMod p) (Submodule.span (ZMod p) S0) := by
    rw [← h_eq_hyp_8328]; exact FiniteDimensional.span_of_finite (ZMod p) h_supp_eq_hyp_14
  have : Finite (Submodule.span (ZMod p) S0) := Module.finite_of_finite (ZMod p)
  exact (Set.toFinite ((Submodule.span (ZMod p) S0 : Set (IsFinrankSubmoduleAbsLePred V)))).subset Submodule.subset_span

theorem abs_exists_of_prime_val_lem (S : WittSubspaceNs1120 ArtinGaloisStruct462) (x : S.ι → ArtinGaloisStruct462) (V : ValuationSubring ArtinGaloisStruct462) (p : ℕ) (hp : p.Prime)
    (hV : V.valuation (p : ArtinGaloisStruct462) < 1) : {u : S.ι → IsFinrankSubmoduleAbsLePred V | ∃ n, u = fun i => mvpolyPolyDef_982 V (S.matrix_linear_exists_lem_20^[n] x i)}.Finite := by
  classical
  set G : Set ArtinGaloisStruct462 := Set.range x ∪ ⋃ i, (fun m => (S.F i).coeff m) '' ((S.F i).support : Set _) with hG
  have hGf : G.Finite :=
    (Set.finite_range x).union (Set.finite_iUnion fun i => (Finset.finite_toSet _).image _)
  have : Finite G := hGf.to_subtype
  have hK : FiniteDimensional ℚ (IntermediateField.adjoin ℚ G) :=
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  have h_step_hyp_40776 : ∀ i m, (S.F i).coeff m ∈ IntermediateField.adjoin ℚ G := by
    intro i m
    by_cases hm : m ∈ (S.F i).support
    · exact IntermediateField.subset_adjoin _ _ (Or.inr (Set.mem_iUnion.2 ⟨i, m, hm, rfl⟩))
    · rw [MvPolynomial.notMem_support_iff.1 hm]; exact zero_mem _
  have h_step_hyp_10712 : ∀ n i, S.matrix_linear_exists_lem_20^[n] x i ∈ IntermediateField.adjoin ℚ G := by
    intro n
    induction n with
    | zero => intro i; exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply']
      simp only [ArtinGaloisNs1976.matrix_linear_exists_lem_20]
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      exact sum_mem fun m _ => mul_mem (by simpa using h_step_hyp_40776 i m) (prod_mem fun j _ => pow_mem (ih j) _)
  have hT := (abs_exists_of_prime_val_lem_2 (IntermediateField.adjoin ℚ G) hK V p hp hV).insert 0
  refine (Set.Finite.pi (t := fun _ : S.ι => insert (0 : IsFinrankSubmoduleAbsLePred V)
    {r : IsFinrankSubmoduleAbsLePred V | ∃ a : V, (a : ArtinGaloisStruct462) ∈ IntermediateField.adjoin ℚ G ∧ IsLocalRing.residue V a = r})
    fun _ => hT).subset ?_
  rintro u ⟨n, rfl⟩
  rw [Set.mem_univ_pi]
  intro i
  simp only [mvpolyPolyDef_982]
  split_ifs with h
  · exact Or.inr ⟨⟨_, h⟩, h_step_hyp_10712 n i, rfl⟩
  · exact Or.inl rfl

theorem matrix_linear_eq_of_val_lem_8 (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (O : ValuationSubring Ω) (a c : ArtinGaloisStruct462)
    (ha : a ∈ O.comap (algebraMap ArtinGaloisStruct462 Ω)) (hc : c ∈ O.comap (algebraMap ArtinGaloisStruct462 Ω))
    (h : O.valuation (algebraMap ArtinGaloisStruct462 Ω a - algebraMap ArtinGaloisStruct462 Ω c) < 1) :
    mvpolyPolyDef_982 (O.comap (algebraMap ArtinGaloisStruct462 Ω)) a = mvpolyPolyDef_982 (O.comap (algebraMap ArtinGaloisStruct462 Ω)) c := by
  unfold mvpolyPolyDef_982
  simp only [ha, hc, ↓reduceDIte]
  apply (Ideal.Quotient.eq).2
  by_contra hn
  have hu : IsUnit ((⟨a, ha⟩ : O.comap (algebraMap ArtinGaloisStruct462 Ω)) - ⟨c, hc⟩) := by
    rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hn
  obtain ⟨u, hu⟩ := hu
  have zmodDef_48 : ((u : O.comap (algebraMap ArtinGaloisStruct462 Ω)) : ArtinGaloisStruct462) = a - c := by rw [hu]; rfl
  have hinv : ((u : O.comap (algebraMap ArtinGaloisStruct462 Ω)) : ArtinGaloisStruct462) * (((u⁻¹ : (O.comap (algebraMap ArtinGaloisStruct462 Ω))ˣ) :
      O.comap (algebraMap ArtinGaloisStruct462 Ω)) : ArtinGaloisStruct462) = 1 := by
    have := congrArg Subtype.val u.mul_inv
    exact this
  have hmem : algebraMap ArtinGaloisStruct462 Ω (((u⁻¹ : (O.comap (algebraMap ArtinGaloisStruct462 Ω))ˣ) : O.comap (algebraMap ArtinGaloisStruct462 Ω)) : ArtinGaloisStruct462) ∈ O :=
    ValuationSubring.mem_comap.1 (((u⁻¹ : (O.comap (algebraMap ArtinGaloisStruct462 Ω))ˣ) : O.comap (algebraMap ArtinGaloisStruct462 Ω)).2)
  have hle := (ValuationSubring.valuation_le_one_iff O _).2 hmem
  have h1 := congrArg (fun z => O.valuation (algebraMap ArtinGaloisStruct462 Ω z)) hinv
  simp only [map_mul, map_one, zmodDef_48, map_sub] at h1
  have : O.valuation (algebraMap ArtinGaloisStruct462 Ω a - algebraMap ArtinGaloisStruct462 Ω c) *
      O.valuation (algebraMap ArtinGaloisStruct462 Ω (((u⁻¹ : (O.comap (algebraMap ArtinGaloisStruct462 Ω))ˣ) : O.comap (algebraMap ArtinGaloisStruct462 Ω)) : ArtinGaloisStruct462))
      < 1 :=
    lt_of_le_of_lt (by
      calc _ ≤ O.valuation (algebraMap ArtinGaloisStruct462 Ω a - algebraMap ArtinGaloisStruct462 Ω c) * 1 := by gcongr
        _ = _ := mul_one _) h
  rw [h1] at this
  exact lt_irrefl _ this

theorem val_lt_of_mvpoly_poly_lem_8 (ι : Type) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (O : ValuationSubring Ω)
    (P : MvPolynomial ι ArtinGaloisStruct462) (hP : ∀ m, P.coeff m ∈ O.comap (algebraMap ArtinGaloisStruct462 Ω)) (u v : ι → Ω)
    (hu : ∀ i, u i ∈ O) (core_arithmetic_eq_lem_15176 : ∀ i, v i ∈ O) (huv : ∀ i, O.valuation (u i - v i) < 1) :
    O.valuation (aeval u P - aeval v P) < 1 := by
  obtain ⟨Q, rfl⟩ : P ∈ Set.range (MvPolynomial.map (O.comap (algebraMap ArtinGaloisStruct462 Ω)).subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨m, _, rfl⟩ := mem_coeffs_iff.1 hx
    exact ⟨⟨_, hP m⟩, rfl⟩
  let g : O.comap (algebraMap ArtinGaloisStruct462 Ω) →+* O :=
    ((algebraMap ArtinGaloisStruct462 Ω).comp (O.comap (algebraMap ArtinGaloisStruct462 Ω)).subtype).codRestrict O (fun x => x.2)
  have key : ∀ (w : ι → Ω) (w' : ι → O), (∀ i, (w' i : Ω) = w i) →
      aeval w (MvPolynomial.map (O.comap (algebraMap ArtinGaloisStruct462 Ω)).subtype Q) = ((eval₂ g w' Q : O) : Ω) := by
    intro w w' hw
    have e1 : ((eval₂ g w' Q : O) : Ω) = eval₂ (O.subtype.comp g) (O.subtype ∘ w') Q :=
      eval₂_comp_left O.subtype g w' Q
    rw [e1, aeval_def, eval₂_map]
    congr 1
    funext i
    exact (hw i).symm
  rw [key u (fun i => ⟨u i, hu i⟩) (fun _ => rfl), key v (fun i => ⟨v i, core_arithmetic_eq_lem_15176 i⟩) (fun _ => rfl)]
  show O.valuation ((eval₂ g (fun i => ⟨u i, hu i⟩) Q - eval₂ g (fun i => ⟨v i, core_arithmetic_eq_lem_15176 i⟩) Q : O) : Ω) < 1
  rw [← ValuationSubring.valuation_lt_one_iff, ← Ideal.Quotient.eq, eval₂_comp_left, eval₂_comp_left]
  congr 1
  funext i
  exact Ideal.Quotient.eq.2 ((ValuationSubring.valuation_lt_one_iff O _).2 (huv i))

theorem matrix_linear_eq_of_val_lem_6 (S : WittSubspaceNs1120 ArtinGaloisStruct462) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (O : ValuationSubring Ω)
    (h : MvpolyPolyMvpolyStruct8 S (O.comap (algebraMap ArtinGaloisStruct462 Ω))) (y : ℤ → S.ι → Ω) (w : ℤ → S.ι → ArtinGaloisStruct462)
    (hy : ∀ b, S.matrix_linear_exists_lem_20 (y (b + 1)) = y b)
    (hw : ∀ b i, w b i ∈ O.comap (algebraMap ArtinGaloisStruct462 Ω) ∧ O.valuation (y b i - algebraMap ArtinGaloisStruct462 Ω (w b i)) < 1) (b : ℤ) :
    (fun i => mvpolyPolyDef_982 (O.comap (algebraMap ArtinGaloisStruct462 Ω)) (S.matrix_linear_exists_lem_20 (w (b + 1)) i)) =
      fun i => mvpolyPolyDef_982 (O.comap (algebraMap ArtinGaloisStruct462 Ω)) (w b i) := by
  funext i
  have h_mem_hyp_2612 : ∀ c j, y c j ∈ O := fun c j => by
    have h1 := (hw c j).2
    have h2 := ValuationSubring.mem_comap.1 (hw c j).1
    have e : y c j = (y c j - algebraMap ArtinGaloisStruct462 Ω (w c j)) + algebraMap ArtinGaloisStruct462 Ω (w c j) := by ring
    rw [e]
    exact O.add_mem _ _ ((ValuationSubring.valuation_le_one_iff O _).1 (le_of_lt h1)) h2
  have happ : ∀ c j, S.matrix_linear_exists_lem_20 (w c) j = aeval (w c) (S.F j) := fun _ _ => rfl
  apply matrix_linear_eq_of_val_lem_8 Ω O
  · rw [happ]
    show eval (w (b + 1)) (S.F i) ∈ _
    exact eval_mem (fun m _ => h.coef i m) (fun j => (hw (b + 1) j).1)
  · exact (hw b i).1
  · have e1 : algebraMap ArtinGaloisStruct462 Ω (S.matrix_linear_exists_lem_20 (w (b + 1)) i) =
        aeval (fun j => algebraMap ArtinGaloisStruct462 Ω (w (b + 1) j)) (S.F i) := by
      rw [happ]
      exact (aeval_algebraMap_apply Ω (w (b + 1)) (S.F i)).symm
    have e2 : y b i = aeval (y (b + 1)) (S.F i) := by rw [← hy b]; rfl
    have matrix_linear_eq_lem_9940 : algebraMap ArtinGaloisStruct462 Ω (S.matrix_linear_exists_lem_20 (w (b + 1)) i) - algebraMap ArtinGaloisStruct462 Ω (w b i) =
        (aeval (fun j => algebraMap ArtinGaloisStruct462 Ω (w (b + 1) j)) (S.F i) - aeval (y (b + 1)) (S.F i)) +
          (y b i - algebraMap ArtinGaloisStruct462 Ω (w b i)) := by
      rw [e1, ← e2]; ring
    rw [matrix_linear_eq_lem_9940]
    apply Valuation.map_add_lt _ _ (hw b i).2
    apply val_lt_of_mvpoly_poly_lem_8 _ Ω O (S.F i) (fun m => h.coef i m)
    · exact fun j => ValuationSubring.mem_comap.1 (hw (b + 1) j).1
    · exact h_mem_hyp_2612 (b + 1)
    · intro j
      rw [Valuation.map_sub_swap]
      exact (hw (b + 1) j).2

theorem matrix_linear_eq_lem_8886 {α : Type} (f : α → α) (z : ℤ → α) (h : ∀ b, f (z (b + 1)) = z b)
    (b : ℤ) (k : ℕ) : f^[k] (z (b + k)) = z b := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, show b + ((k + 1 : ℕ) : ℤ) = (b + k) + 1 by push_cast; ring, h, ih]

theorem matrix_linear_lt_lem_58 {α : Type} (f : α → α) (z : ℤ → α) (T : Set α) (hT : T.Finite) (hz : ∀ b, z b ∈ T)
    (h : ∀ b, f (z (b + 1)) = z b) : ∃ π : ℕ, 0 < π ∧ ∀ b, z (b + π) = z b := by
  classical
  set n := hT.toFinset.card with hn
  refine ⟨n.factorial, Nat.factorial_pos _, fun b => ?_⟩
  have key : ∀ i j : ℕ, i < j → j ≤ n →
      z (b + n.factorial + i) = z (b + n.factorial + j) → z (b + n.factorial) = z b := by
    intro i j hij hjn he
    set y := z (b + n.factorial + i) with hy
    have hp : f^[j - i] y = y := by
      have h1 := matrix_linear_eq_lem_8886 f z h (b + n.factorial + i) (j - i)
      rw [show b + (n.factorial : ℤ) + i + ((j - i : ℕ) : ℤ) = b + n.factorial + j by
        push_cast [hij.le]; ring, ← he] at h1
      exact h1
    have hper : Function.IsPeriodicPt f (j - i) y := hp
    have hdvd : j - i ∣ n.factorial := Nat.dvd_factorial (by omega) (by omega)
    obtain ⟨m, hm⟩ := hdvd
    have hfix : f^[n.factorial] y = y := by
      rw [hm]; exact (hper.mul_const m).eq
    have e1 := matrix_linear_eq_lem_8886 f z h (b + n.factorial) i
    have e2 := matrix_linear_eq_lem_8886 f z h b (i + n.factorial)
    rw [show b + ((i + n.factorial : ℕ) : ℤ) = b + n.factorial + i by push_cast; ring,
      Function.iterate_add_apply, ← hy, hfix] at e2
    rw [← e1, ← e2]
  have hmaps : ∀ j ∈ Finset.range (n + 1), z (b + n.factorial + j) ∈ hT.toFinset :=
    fun j _ => by simpa using hz _
  obtain ⟨i, hi, j, hj, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp [hn]) hmaps
  simp only [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt (by omega) heq
  · exact key j i hlt (by omega) heq.symm

end
end ArtinGaloisNs3042
