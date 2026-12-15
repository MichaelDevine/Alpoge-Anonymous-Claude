import Proofs.PolynomialRings.PolynomialRingsNs1992CoreArithmeticValues
import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646Part2
import Proofs.WittSubspace.PolynomialRingsNs1992TensorLiouvilleEqPart2
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22Part2
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354Part2

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

namespace WittSubspaceNs578

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

def mvpolyPolyPrimeDef : CoreArithmeticNs16 K dep →ₐ[K] MvPolynomial (ConvexMeasureNs106 dep) (CoreArithmeticNs16 K dep) := aeval fun v => C (X v) + X v

omit [Fact p.Prime] in
theorem mvpoly_poly_supp_eq_zero_lem_22 (F : CoreArithmeticNs16 K dep) : (mvpolyPolyPrimeDef F).coeff 0 = F := by
  rw [← constantCoeff_eq]
  induction F using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyPrimeDef]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | mul_X f v hf => rw [map_mul, map_mul, hf]; simp [mvpolyPolyPrimeDef]

theorem witt_subspace_eq_of_supp_abs_lem_2 {G : CoreArithmeticNs16 K dep} (hG : G ∈ supported K {v : ConvexMeasureNs106 dep | v.1.2 = 0}) :
    core_arithmetic_eq_of_prime_lem_4 p dep K G = mvpolyPolyPrimeDef G := by
  obtain ⟨G', rfl⟩ := (AlgHom.mem_range _).1
    (show G ∈ (rename ((↑) : {v : ConvexMeasureNs106 dep | v.1.2 = 0} → ConvexMeasureNs106 dep)).range by rwa [← supported_eq_range_rename])
  suffices e : (core_arithmetic_eq_of_prime_lem_4 p dep K).comp (rename Subtype.val) = mvpolyPolyPrimeDef.comp (rename Subtype.val) from
    DFunLike.congr_fun e G'
  refine algHom_ext fun v => ?_
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := v
  have hv' : v.1.2 = 0 := core_arithmetic_eq_lem_15176
  have hu := WittSubspaceNs882.witt_coeff_le_lem_6 (p := p) (K := K) v
  have hu' := WittSubspaceNs882.witt_coeff_le_lem_6 (p := p) (K := CoreArithmeticNs16 K dep) v
  rw [hv'] at hu hu'
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, WittSubspaceNs882.witt_coeff_eq_lem_42, hv', WittVector.add_coeff_zero,
    WittVector.map_coeff, hu, hu', mvpolyPolyPrimeDef, aeval_X]

omit [Fact p.Prime] in
theorem coeff_ne_zero_lem_38 (β : CombinatoricsGraphNs4 dep) :
    (∀ j, (mvpolyPolyPrimeDef (monomial β (1 : K))).coeff j ≠ 0 → j ≤ β) ∧ (mvpolyPolyPrimeDef (monomial β (1 : K))).coeff β = 1 := by
  classical
  have step : ∀ (γ : CombinatoricsGraphNs4 dep) (a : ConvexMeasureNs106 dep),
      ((∀ j, (mvpolyPolyPrimeDef (monomial γ (1 : K))).coeff j ≠ 0 → j ≤ γ) ∧ (mvpolyPolyPrimeDef (monomial γ (1 : K))).coeff γ = 1) →
      ((∀ j, (mvpolyPolyPrimeDef (monomial (γ + single a 1) (1 : K))).coeff j ≠ 0 → j ≤ γ + single a 1) ∧
        (mvpolyPolyPrimeDef (monomial (γ + single a 1) (1 : K))).coeff (γ + single a 1) = 1) := by
    intro γ a ⟨hs, ht⟩
    have hc : ∀ j, (mvpolyPolyPrimeDef (monomial (γ + single a 1) (1 : K))).coeff j =
        (mvpolyPolyPrimeDef (monomial γ (1 : K))).coeff j * X a +
          if a ∈ j.support then (mvpolyPolyPrimeDef (monomial γ (1 : K))).coeff (j - single a 1) else 0 := by
      intro j
      rw [monomial_add_single, pow_one, map_mul, mvpolyPolyPrimeDef, aeval_X, ← mvpolyPolyPrimeDef, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_comm,
        coeff_C_mul, mul_comm, coeff_mul_X']
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [hc] at hj
      by_cases h1 : (mvpolyPolyPrimeDef (monomial γ (1 : K))).coeff j = 0
      · rw [h1, zero_mul, zero_add] at hj
        split_ifs at hj with ha
        · have := hs _ hj
          rw [tsub_le_iff_right] at this
          exact this
        · exact absurd rfl hj
      · exact (hs j h1).trans le_self_add
    · have hn : ¬ γ + single a 1 ≤ γ := fun h => by
        have := h a
        simp at this
      have ha : a ∈ (γ + single a 1).support := by simp
      rw [hc, add_tsub_cancel_right, by_contra fun h => hn (hs _ h), zero_mul, zero_add]
      simp only [ha, ite_true, ht]
  induction β using Finsupp.induction with
  | zero =>
    rw [monomial_zero', C_1, map_one]
    refine ⟨fun j hj => ?_, AddMonoidAlgebra.coeff_one_zero⟩
    rw [coeff_one] at hj
    split_ifs at hj with h
    · exact h ▸ le_rfl
    · exact absurd rfl hj
  | single_add a b f _ hb ih =>
    clear hb
    rw [add_comm]
    induction b with
    | zero => simpa using ih
    | succ b ihb =>
      rw [single_add, ← add_assoc]
      exact step _ a ihb

omit [Fact p.Prime] in
theorem coeff_eq_of_mvpoly_poly_lem_296 {σ A : Type} [CommSemiring A] {q : ℕ} {β : σ →₀ ℕ} (hβ : ∀ v, β v < q)
    (P Q : MvPolynomial σ A) (hQ : ∀ k ∈ Q.support, ∀ v, q ∣ k v) : (P * Q).coeff β = P.coeff β * Q.coeff 0 := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (β, 0)]
  · rintro ⟨j, k⟩ hjk coeff_ne_zero_of_val_lem
    have hjk : j + k = β := by simpa using hjk
    by_cases hk : k = 0
    · subst hk
      exact absurd (by simpa using hjk) coeff_ne_zero_of_val_lem
    by_cases hc : Q.coeff k = 0
    · rw [hc, mul_zero]
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Finsupp.ne_iff.1 hk
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero core_arithmetic_eq_lem_15176) (hQ k (MvPolynomial.mem_support_iff.2 hc) v)
    have h2 : k v ≤ β v := by rw [← hjk]; simp
    exact absurd (hβ v) (by omega)
  · intro h
    simp at h

theorem witt_subspace_dvd_of_supp_lem [CharP K p] (i : ℕ) (b : CombinatoricsGraphNs4 dep) (c : K) {k : CombinatoricsGraphNs4 dep}
    (hk : k ∈ (mvpolyPolyPrimeDef (monomial (PolynomialRingsNs1992.up id (fun _ => p ^ i) b) c)).support) (v : ConvexMeasureNs106 dep) :
    p ^ i ∣ k v := by
  let φK : CoreArithmeticNs16 K dep →ₐ[K] CoreArithmeticNs16 K dep := aeval fun v => X v ^ p ^ i
  let h_mvpoly_poly_hyp_90 : MvPolynomial (ConvexMeasureNs106 dep) (CoreArithmeticNs16 K dep) →ₐ[CoreArithmeticNs16 K dep] MvPolynomial (ConvexMeasureNs106 dep) (CoreArithmeticNs16 K dep) :=
    aeval fun v => X v ^ p ^ i
  let χ : CoreArithmeticNs16 K dep →ₐ[K] MvPolynomial (ConvexMeasureNs106 dep) (CoreArithmeticNs16 K dep) := aeval fun v => C (X v ^ p ^ i) + X v
  have hK : monomial (PolynomialRingsNs1992.up id (fun _ => p ^ i) b) c = φK (monomial b c) :=
    (PolynomialRingsNs1992.polynomial_rings_eq_of_mvpoly_poly_lem_166 (f := id) (fun v => aeval_X _ _) b c).symm
  have hc : mvpolyPolyPrimeDef.comp φK = (h_mvpoly_poly_hyp_90.restrictScalars K).comp χ := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, φK, h_mvpoly_poly_hyp_90, χ, aeval_X, map_pow, mvpolyPolyPrimeDef, map_add,
      aeval_C, algebraMap_eq]
    rw [add_pow_char_pow, ← map_pow]
  rw [hK, ← AlgHom.comp_apply, hc, AlgHom.comp_apply, AlgHom.restrictScalars_apply] at hk
  obtain ⟨a, -, rfl⟩ := PolynomialRingsNs1992.supp_exists_of_mvpoly_poly_lem_12 (f := id) (e := fun _ => p ^ i) (φ := h_mvpoly_poly_hyp_90)
    (fun v => aeval_X _ _) hk
  rw [show v = id v from rfl, PolynomialRingsNs1992.abs_eq_zero_of_inj_lem Function.injective_id]
  exact dvd_mul_right _ _

def IsPrimeLePred86 (q : ℕ) (a : CombinatoricsGraphNs4 dep) : CombinatoricsGraphNs4 dep := a.mapRange (· % q) (Nat.zero_mod q)

omit [Fact p.Prime] in
theorem coeff_le_lem_166 (q : ℕ) (a : CombinatoricsGraphNs4 dep) : IsPrimeLePred86 q a ≤ a := fun v => by
  simp only [IsPrimeLePred86, mapRange_apply]
  exact Nat.mod_le _ _

theorem coeff_eq_lem_454 [Finite ι] [CharP K p] {m : ℕ} {β : CombinatoricsGraphNs4 dep} (hβ : ∀ v, β v < p ^ m)
    (a : CombinatoricsGraphNs4 dep) (c : K) :
    (mvpolyPolyPrimeDef (monomial a c)).coeff β =
      (mvpolyPolyPrimeDef (monomial (IsPrimeLePred86 (p ^ m) a) (1 : K))).coeff β * monomial (a - IsPrimeLePred86 (p ^ m) a) c := by
  obtain ⟨b, hb⟩ := PolynomialRingsNs1992.polynomial_rings_exists_of_inj_lem (f := id) (e := fun _ => p ^ m) (b := a - IsPrimeLePred86 (p ^ m) a)
    Function.injective_id (fun w hw => absurd ⟨w, rfl⟩ hw) fun v => by
      simp only [id, tsub_apply, IsPrimeLePred86, mapRange_apply]
      exact Nat.dvd_sub_mod _
  have hm : monomial a c = monomial (IsPrimeLePred86 (p ^ m) a) (1 : K) * monomial (a - IsPrimeLePred86 (p ^ m) a) c := by
    rw [monomial_mul_monomial, add_tsub_cancel_of_le (coeff_le_lem_166 _ a), one_mul]
  rw [hm, map_mul, ← hb, coeff_eq_of_mvpoly_poly_lem_296 hβ _ _ fun k hk v => witt_subspace_dvd_of_supp_lem m b c hk v,
    mvpoly_poly_supp_eq_zero_lem_22]

end WittSubspaceNs578

open WittSubspaceNs578 in
theorem matrix_linear_eq_lem_7442 : IsMvpolyPolyPrimeExistsPred54 := by
  classical
  intro p _ K _ _ r m G γ hG hs hγ
  have polynomial_rings_eq_lem_1442 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ a ∈ G.support, ∀ w : ConvexMeasureNs106 (primeDef_54 r (m + 1)), w.1.2 ≠ 0 → a w = 0 := fun a ha w hw =>
    by_contra fun h => hw (mem_supported.1 hs (Finset.mem_coe.2 ((mem_vars_iff_mem_support w).2 ⟨a, ha, Finsupp.mem_support_iff.2 h⟩)))
  obtain ⟨β, h_eq_hyp_2298, h_step_hyp_34546⟩ := Finset.exists_maximal ((support_nonempty.2 hG).image (IsPrimeLePred86 (p ^ m)))
  obtain ⟨a₀, ha₀, h_le_hyp_4948⟩ := Finset.mem_image.1 h_eq_hyp_2298
  have h_lt_hyp_2066 : ∀ v, β v < p ^ m := fun v => by
    rw [← h_le_hyp_4948]
    simp only [IsPrimeLePred86, mapRange_apply]
    exact Nat.mod_lt _ polynomial_rings_eq_lem_1442
  have h_step_hyp_3454 : ∀ {a}, IsPrimeLePred86 (p ^ m) a = β → β ≤ a := fun h => h ▸ coeff_le_lem_166 _ _
  set H := ∑ a ∈ G.support.filter (fun a => IsPrimeLePred86 (p ^ m) a = β), monomial (a - β) (G.coeff a) with h_step_hyp_47006
  have hD : D p K β G = H := by
    rw [coeff_eq_lem_280, witt_subspace_eq_of_supp_abs_lem_2 hs]
    conv_lhs => rw [G.as_sum]
    rw [map_sum, coeff_sum, h_step_hyp_47006, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [coeff_eq_lem_454 h_lt_hyp_2066]
    split_ifs with h
    · rw [h, (coeff_ne_zero_lem_38 β).2, one_mul]
    · rw [by_contra fun h' => h ((h_step_hyp_34546 (Finset.mem_image_of_mem _ ha) ((coeff_ne_zero_lem_38 _).1 β h')).antisymm
        ((coeff_ne_zero_lem_38 _).1 β h')), zero_mul]
  have hHs : ∀ b ∈ H.support, ∃ a ∈ G.support, IsPrimeLePred86 (p ^ m) a = β ∧ b = a - β := fun b hb => by
    obtain ⟨a, ha, hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
    exact ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2,
      Finset.mem_singleton.1 (support_monomial_subset hb')⟩
  have h_ne_zero_hyp_280 : H ≠ 0 := by
    have hc : H.coeff (a₀ - β) = G.coeff a₀ := by
      rw [h_step_hyp_47006, coeff_sum, Finset.sum_eq_single a₀]
      · exact (coeff_monomial _ _ _).trans (ite_eq_left rfl)
      · intro a ha coeff_ne_zero_of_val_lem
        refine (coeff_monomial _ _ _).trans (ite_eq_right fun he => coeff_ne_zero_of_val_lem ?_)
        rw [← tsub_add_cancel_of_le (h_step_hyp_3454 (Finset.mem_filter.1 ha).2), he, tsub_add_cancel_of_le (h_step_hyp_3454 h_le_hyp_4948)]
      · exact fun h => absurd (Finset.mem_filter.2 ⟨ha₀, h_le_hyp_4948⟩) h
    exact fun h => MvPolynomial.mem_support_iff.1 ha₀ (by rw [← hc, h]; simp)
  have h0 : ∀ l, 1 ≤ primeDef_54 r (m + 1) l := fun _ => Nat.le_add_left 1 m
  have h_step_hyp_40868 : ∀ l, IsPolynomialRingsExistsPred102 p (primeDef_54 r (m + 1)) K (X l) =
      X (PolynomialRingsNs1992.IsWittSubspaceLePred2 h0 l) ^ (fun l => p ^ (primeDef_54 r (m + 1) l - 1)) l := fun l => by
    rw [IsPolynomialRingsExistsPred102, aeval_X, ← PolynomialRingsNs1992.witt_coeff_le_lem_6 (p := p) (PolynomialRingsNs1992.IsWittSubspaceLePred2 h0 l)]
    rfl
  obtain ⟨h, hh, hsupp⟩ := PolynomialRingsNs1992.supp_exists_of_mvpoly_poly_lem_22 h_step_hyp_40868 (R := H) fun b hb => by
    obtain ⟨a, ha, matrix_linear_mem_lem_2736, rfl⟩ := hHs b hb
    refine PolynomialRingsNs1992.polynomial_rings_exists_of_inj_lem (fun l l' hl => congrArg (fun w : ConvexMeasureNs106 (primeDef_54 r (m + 1)) => w.1.1) hl)
      (fun w hw => ?_) fun l => ?_
    · have hw0 : w.1.2 ≠ 0 := fun h => hw ⟨w.1.1, Subtype.ext (Prod.ext rfl h.symm)⟩
      rw [tsub_apply, polynomial_rings_le_of_mvpoly_poly_lem_152 a ha w hw0, zero_tsub]
    · rw [tsub_apply, ← matrix_linear_mem_lem_2736]
      simp only [primeDef_54, Nat.add_sub_cancel, IsPrimeLePred86, mapRange_apply]
      exact Nat.dvd_sub_mod _
  have IsPolyCoeffNatDegLePred6 : ∀ b ∈ H.support, deg_ne_lem p 1 b = γ - deg_ne_lem p 1 β := fun b hb => by
    obtain ⟨a, ha, matrix_linear_mem_lem_2736, rfl⟩ := hHs b hb
    have e : deg_ne_lem p 1 a = deg_ne_lem p 1 (a - β) + deg_ne_lem p 1 β := by
      conv_lhs => rw [← tsub_add_cancel_of_le (h_step_hyp_3454 matrix_linear_mem_lem_2736)]
      exact map_add _ _ _
    have := supp_iff_lem_32.1 hγ a ha
    linarith
  have h_supp_mem_hyp_64 : ∀ a ∈ h.support, (Finsupp.weight (1 : Fin r → ℕ) a : ℝ) = γ - deg_ne_lem p 1 β := fun a ha => by
    rw [← PolynomialRingsNs1992.witt_subspace_eq_lem_1712 (p := p) h0]
    exact IsPolyCoeffNatDegLePred6 _ (hsupp a ha)
  have coeff_ne_zero_of_val_lem : h ≠ 0 := by
    rintro rfl
    exact h_ne_zero_hyp_280 (by rw [← hh, map_zero])
  obtain ⟨a₁, ha₁⟩ := support_nonempty.2 coeff_ne_zero_of_val_lem
  refine ⟨β, h, Finsupp.weight (1 : Fin r → ℕ) a₁, ?_, coeff_ne_zero_of_val_lem, fun b hb => ?_, ?_, hh.trans hD.symm⟩
  ·
    have h_supp_mem_hyp_42 : ∀ v ∈ β.support, v.1.2 = 0 := fun v core_arithmetic_eq_lem_15176 => by_contra fun h =>
      Finsupp.mem_support_iff.1 core_arithmetic_eq_lem_15176 (Nat.eq_zero_of_le_zero ((h_step_hyp_3454 h_le_hyp_4948 v).trans (polynomial_rings_le_of_mvpoly_poly_lem_152 a₀ ha₀ v h).le))
    have h_abs_hyp_36 : ∀ v ∈ β.support, (β v : ℝ) * ((1 : Fin r → ℝ) v.1.1 * val_iff_lem_160 p v) ≤ 1 := fun v core_arithmetic_eq_lem_15176 => by
      have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
      have hle : (β v : ℝ) * p ≤ (p : ℝ) ^ (m + 1) := by
        rw [pow_succ]
        exact_mod_cast Nat.mul_le_mul_right p (h_lt_hyp_2066 v).le
      simp only [Pi.one_apply, one_mul, val_iff_lem_160, h_supp_mem_hyp_42 v core_arithmetic_eq_lem_15176, zero_add, pow_one, primeDef_54]
      rw [← mul_div_assoc, div_le_one (by positivity)]
      exact hle
    have hcard : β.support.card ≤ r := by
      refine (Finset.card_le_card_of_injOn (fun v => v.1.1) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2
        (Finset.mem_univ _)) fun v core_arithmetic_eq_lem_15176 v' hv' he => Subtype.ext (Prod.ext he ?_)).trans (by simp)
      rw [h_supp_mem_hyp_42 v (Finset.mem_coe.1 core_arithmetic_eq_lem_15176), h_supp_mem_hyp_42 v' (Finset.mem_coe.1 hv')]
    calc deg_ne_lem p 1 β = ∑ v ∈ β.support, (β v : ℝ) * ((1 : Fin r → ℝ) v.1.1 * val_iff_lem_160 p v) := by
          rw [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum]
          exact Finset.sum_congr rfl fun v _ => nsmul_eq_mul _ _
      _ ≤ ∑ _v ∈ β.support, (1 : ℝ) := Finset.sum_le_sum h_abs_hyp_36
      _ ≤ r := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast hcard
  · exact_mod_cast (h_supp_mem_hyp_64 b (MvPolynomial.mem_support_iff.2 hb)).trans (h_supp_mem_hyp_64 a₁ ha₁).symm
  · rw [h_supp_mem_hyp_64 a₁ ha₁]
    linarith [PolynomialRingsNs1992.witt_subspace_le_lem_214 (p := p) β]

end Arithmetic2.PolynomialRingsNs1992
