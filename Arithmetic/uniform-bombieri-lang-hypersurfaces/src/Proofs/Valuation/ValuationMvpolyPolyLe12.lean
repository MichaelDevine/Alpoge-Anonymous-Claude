module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
public import Proofs.General.AuxLemmas1051
import all Proofs.MvPolynomial.MvpolyPolyPowerSeriesEq4
import Proofs.PowerSeries.PowerSeriesZmodPrime2
import Proofs.PowerSeries.PowerSeriesSubringZmodMem
import Proofs.PowerSeries.PowerSeriesComplexDeriv2
import Proofs.Complex.ComplexEq2
import Proofs.Topology.ComplexFilterEq2
import Proofs.Topology.ComplexFilter2

@[expose] public section

namespace AuxNs3019.AuxNs273

open UpperHalfPlane Matrix
open scoped NNReal MatrixGroups Manifold

private lemma aux_le_lem_4310 {K : Subfield ℂ} {v' : Valuation K ℝ≥0} (x : K)
    (hx : IsIntegral (v'.integer.map K.subtype) (x : ℂ)) : v' x ≤ 1 := by
  obtain ⟨q, hqm, hq⟩ := hx
  let e := Subring.equivMapOfInjective v'.integer K.subtype K.subtype_injective
  have he : ∀ s, (((e.symm s : v'.integer) : K) : ℂ) = s := fun s => by
    conv_rhs => rw [← e.apply_symm_apply s]
    rfl
  refine (Valuation.integer.integers v').mem_of_integral ⟨q.map e.symm.toRingHom, hqm.map _, ?_⟩
  apply K.subtype_injective
  rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map, ← hq]
  congr 1
  ext s
  exact he s

private lemma aux_eq_lem_12369 {a b : ℝ≥0} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) :
    a = 1 :=
  le_antisymm ha (by
    calc 1 = a * b := h.symm
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left hb zero_le
      _ = a := mul_one a)

private lemma aux_sym_5099 {K : Subfield ℂ} (v' : Valuation K ℝ≥0) (n : ℕ) :
    v' (n : K) ≤ 1 :=
  (Valuation.mem_integer_iff _ _).1 (natCast_mem _ n)

private lemma eq_of_valuation_subfield_lem_3 {K : Subfield ℂ} {v' : Valuation K ℝ≥0} {p : ℕ}
    (h_step_14477 : v' ((6 * p : ℕ) : K) = 1) : v' (2 : K) = 1 ∧ v' (p : K) = 1 := by
  have h2 : v' (2 : K) ≤ 1 := by simpa using aux_sym_5099 v' 2
  have h_step_25092 : v' ((3 * p : ℕ) : K) ≤ 1 := aux_sym_5099 v' _
  have aux_sym_10106 : v' (6 : K) ≤ 1 := by simpa using aux_sym_5099 v' 6
  refine ⟨aux_eq_lem_12369 h2 h_step_25092 ?_,
    aux_eq_lem_12369 (aux_sym_5099 v' p) aux_sym_10106 ?_⟩ <;>
  · rw [← map_mul, ← h_step_14477]
    congr 1
    push_cast
    ring

private lemma complex_mem_of_valuation_subfield_lem {K : Subfield ℂ} {v' : Valuation K ℝ≥0} (x : K) (hx : v' x ≤ 1) :
    (x : ℂ) ∈ v'.integer.map K.subtype :=
  ⟨x, hx, rfl⟩

private lemma le_of_prime_complex_lem_2 {p : ℕ} [Fact p.Prime] {K : Subfield ℂ}
    {v' : Valuation K ℝ≥0} (hcyc : ∀ x ∈ aux_sym_540 p, x ∈ K) :
    aux_sym_540 p ≤ v'.integer.map K.subtype := by
  refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
  have hz : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ K := hcyc _ (Subring.subset_closure rfl)
  refine complex_mem_of_valuation_subfield_lem ⟨_, hz⟩ ?_
  have aux_sym_5406 : (⟨_, hz⟩ : K) ^ p = 1 := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
    change (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1
    rw [← AddChar.map_nsmul_eq_pow]
    simp
  have h := congrArg v' aux_sym_5406
  rw [map_pow, v'.map_one] at h
  exact ((pow_eq_one_iff_of_nonneg (by positivity) (Fact.out : p.Prime).ne_zero).1 h).le

private lemma aux_eq_zero_lem_2038 (k : Fin 3) (p : ℕ) (τ : ℍ) : zmodComplexDef_17 k p 0 τ = 0 := by
  fin_cases k <;> simp [zmodComplexDef_17, weierstrassZmodComplexDef, aux_sym_728, PeriodPair.weierstrassP_zero]

private lemma of_subring_prime_lem {p : ℕ} [Fact p.Prime] (S : Subring ℂ)
    (hRS : aux_sym_540 p ≤ S) {ι : Type} [Fintype ι] [MulAction SL(2, ℤ) ι] (f : ι → ℍ → ℂ)
    (M : ℕ) (hf : ∀ a, ∃ β : ℕ → ℂ, (∀ k, β k ∈ aux_sym_540 p) ∧ AuxNs6266 p M (f a) β)
    (hinv : ∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ) (τ : ℍ) (hj : aux_sym_10519 τ ∈ S) (a : ι) :
    IsIntegral S (f a τ) := by
  classical
  obtain ⟨H, hH⟩ := aux_lem_5317 (aux_sym_540 p) ι p M f (Fact.out : p.Prime).pos hf hinv
  let φ : MvPolynomial (Option ι) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval fun o => Option.elim o Polynomial.X fun b => if b = a then 1 else 0
  let Q := MvPolynomial.map (Polynomial.eval₂RingHom (aux_sym_540 p).subtype (aux_sym_10519 τ)) H
  have hQ : φ Q = ∏ e ∈ Finset.univ.filter
      (fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a),
      (Polynomial.X - Polynomial.C (f (e a) τ)) := by
    rw [show Q = _ from (hH τ).symm, map_prod]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp [φ, map_sub, map_sum, map_mul, MvPolynomial.aeval_X, Polynomial.algebraMap_eq]
  have hcoeff : ∀ m, Q.coeff m ∈ S := by
    intro m
    rw [MvPolynomial.coeff_map, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    exact S.sum_mem fun i _ => S.mul_mem (hRS ((H.coeff m).coeff i).2) (S.pow_mem hj _)
  have hmem : φ Q ∈ Polynomial.lifts S.subtype := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Subsemiring.sum_mem _ fun d _ => Subsemiring.mul_mem _ ?_ ?_
    · exact ⟨Polynomial.C ⟨_, hcoeff d⟩, by simp⟩
    · refine Subsemiring.prod_mem _ fun o _ => Subsemiring.pow_mem _ ?_ _
      cases o with
      | none => exact Polynomial.X_mem_lifts _
      | some b =>
        by_cases hb : b = a
        · simp only [Option.elim, hb, ite_true]; exact Subsemiring.one_mem _
        · simp only [Option.elim, hb, ite_false]; exact Subsemiring.zero_mem _
  have h_step_16576 : (φ Q).Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hmem h_step_16576
  refine ⟨q, hqm, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map]
  change (q.map S.subtype).eval (f a τ) = 0
  rw [hq, hQ, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (i := 1) ?_ (by simp)
  simpa using ⟨1, fun b => one_smul _ b⟩

theorem le_of_valuation_subfield_lem {p : ℕ} [Fact p.Prime] (K : Subfield ℂ) (v' : Valuation K ℝ≥0)
    (hcyc : ∀ x ∈ aux_sym_540 p, x ∈ K) (h_step_14477 : v' ((6 * p : ℕ) : K) = 1) (τ : ℍ)
    (hj : aux_sym_10519 τ ∈ K) (h_step_9721 : v' ⟨_, hj⟩ ≤ 1) (k : Fin 3) (a : Fin 2 → ZMod p)
    (ha : zmodComplexDef_17 k p a τ ∈ K) : v' ⟨_, ha⟩ ≤ 1 := by
  classical
  let _ := auxDef_12444 p
  let f : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun x σ => (aux_sym_3180 k p : ℂ) * zmodComplexDef_17 k p x.1 σ
  have aux_sym_4200 : ∀ x, ∃ β : ℕ → ℂ, (∀ n, β n ∈ aux_sym_540 p) ∧
      AuxNs6266 p p (f x) β := by
    intro x
    by_cases hx : x.1 = 0
    · have e : f x = fun _ => 0 := funext fun σ => by simp [f, hx, aux_eq_zero_lem_2038]
      rw [e]
      exact ⟨0, fun _ => zero_mem _, mdifferentiable_const, fun σ => by simp [hasSum_zero]⟩
    · exact aux_lem_16417.2.2.1 k p x.1 hx
  have hinv : ∀ (g : SL(2, ℤ)) x σ, f (g • x) (g • σ) = f x σ := by
    intro g x σ
    change (aux_sym_3180 k p : ℂ) *
      zmodComplexDef_17 k p ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1) (g • σ) = _
    rw [aux_lem_16417.2.1]
  have hI := of_subring_prime_lem _ (le_of_prime_complex_lem_2 (v' := v') hcyc) f p aux_sym_4200 hinv
    τ (complex_mem_of_valuation_subfield_lem ⟨_, hj⟩ h_step_9721) (a, a)
  have hm : v' ((aux_sym_3180 k p : ℕ) : K) = 1 := by
    have e : ((aux_sym_3180 k p : ℕ) : K) = (2 * ((6 * p : ℕ) : K)) ^ (k.val + 1) := by
      simp only [aux_sym_3180]
      push_cast
      ring
    rw [e, map_pow, map_mul, (eq_of_valuation_subfield_lem_3 h_step_14477).1, h_step_14477, one_mul, one_pow]
  have hle : v' (((aux_sym_3180 k p : ℕ) : K) * ⟨_, ha⟩) ≤ 1 :=
    aux_le_lem_4310 _ (by simpa [f] using hI)
  rwa [map_mul, hm, one_mul] at hle

private lemma of_zmod_lem_115 (p : ℕ) (a b : Fin 2 → ZMod p) (τ : ℍ) :
    (zmodComplexDef_17 0 p a τ - zmodComplexDef_17 0 p b τ) ^ 12 =
      aux_sym_10519 τ ^ 4 * (aux_sym_10519 τ - 1728) ^ 6 * zmodComplexDef_13 p a b τ := by
  have hΔ := aux_ne_zero_lem_948 τ
  have hj : aux_sym_10519 τ = complexDef_157 τ ^ 3 / complexDef_55 τ := (aux_lem_17339 τ).symm
  have h_step_54219 : complexDef_55 τ = (complexDef_157 τ ^ 3 - complexDef_214 τ ^ 2) / 1728 := rfl
  have hj' : aux_sym_10519 τ - 1728 = complexDef_214 τ ^ 2 / complexDef_55 τ := by
    rw [hj, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    rw [h_step_54219]
    ring
  rw [hj', hj]
  simp only [zmodComplexDef_17, zmodComplexDef_13]
  field_simp

private lemma complex_of_subring_zmod_lem {p : ℕ} [Fact p.Prime] (S : Subring ℂ)
    (hRS : aux_sym_540 p ≤ S) {τ : ℍ} (hj : aux_sym_10519 τ ∈ S) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    IsIntegral S ((p : ℂ) ^ 24 * zmodComplexDef_13 p a b τ) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let _ := auxDef_12444 p
  let good : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → Prop :=
    fun x => x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧ x.1 ≠ -x.2
  let f : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun x σ => if good x then (p : ℂ) ^ 24 * zmodComplexDef_13 p x.1 x.2 σ else 0
  have aux_sym_4200 : ∀ x, ∃ β : ℕ → ℂ, (∀ n, β n ∈ aux_sym_540 p) ∧
      AuxNs6266 p (2 * p) (f x) β := by
    intro x
    by_cases hx : good x
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hx
      obtain ⟨β, -, -, -, hβ, h_step_46198, -⟩ := power_series_complex_eq_zero_of_zmod_lem_2 p x.1 x.2 h₁ h₂ h₃ h₄
      have e : f x = fun σ => (p : ℂ) ^ 24 * zmodComplexDef_13 p x.1 x.2 σ :=
        funext fun σ => ite_eq_left (⟨h₁, h₂, h₃, h₄⟩)
      rw [e]
      exact ⟨fun n => PowerSeries.coeff n β, hβ, h_step_46198.aux_sym_7205 hp, h_step_46198⟩
    · have e : f x = fun _ => 0 := funext fun σ => ite_eq_right hx
      rw [e]
      exact ⟨0, fun _ => zero_mem _, mdifferentiable_const, fun σ => by simp [hasSum_zero]⟩
  have h_step_52168 : ∀ (g : SL(2, ℤ)) x, good (g • x) ↔ good x := by
    intro g x
    set G := g.1.map ((↑) : ℤ → ZMod p) with hG
    have hi : Function.Injective (G *ᵥ ·) := zmod_injective_lem_9 p g
    have h0 : ∀ u, G *ᵥ u = 0 ↔ u = 0 := fun u =>
      ⟨fun h => hi (h.trans (mulVec_zero _).symm), fun h => by rw [h, mulVec_zero]⟩
    have h1 : ∀ u u', G *ᵥ u = G *ᵥ u' ↔ u = u' := fun u u' => hi.eq_iff
    have h2 : ∀ u u', G *ᵥ u = -(G *ᵥ u') ↔ u = -u' := fun u u' => by
      rw [← mulVec_neg]
      exact hi.eq_iff
    change good (G *ᵥ x.1, G *ᵥ x.2) ↔ _
    simp only [good, ne_eq, h0, h1, h2]
  have hinv : ∀ (g : SL(2, ℤ)) x σ, f (g • x) (g • σ) = f x σ := by
    intro g x σ
    by_cases hx : good x
    · simp only [f]
      rw [ite_eq_left ((h_step_52168 g x).2 hx), ite_eq_left hx]
      change (p : ℂ) ^ 24 * zmodComplexDef_13 p ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1)
        ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2) (g • σ) = _
      rw [zmod_eq_of_prime_lem_8]
    · simp only [f]
      rw [ite_eq_right (mt (h_step_52168 g x).1 hx), ite_eq_right hx]
  have h := of_subring_prime_lem S hRS f (2 * p) aux_sym_4200 hinv τ hj (a, b)
  have hfx : f (a, b) τ = (p : ℂ) ^ 24 * zmodComplexDef_13 p a b τ :=
    ite_eq_left (⟨ha, hb, hab, hab'⟩)
  rwa [hfx] at h

private lemma complex_exists_of_subring_zmod_lem {p : ℕ} [Fact p.Prime] (S : Subring ℂ)
    (hRS : aux_sym_540 p ≤ S) {τ : ℍ} (hj : aux_sym_10519 τ ∈ S) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ m : ℕ, IsIntegral S ((p : ℂ) ^ m / zmodComplexDef_13 p a b τ) := by
  classical
  obtain ⟨s, k, m, c, y, aux_sym_10975, hk, hs, hc0, hy, h_step_52055, aux_sym_8200⟩ :=
    zmod_complex_ne_zero_lem_4 aux_lem_5317 aux_lem_7194 p a b ha hb hab hab'
  set t : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℂ :=
    fun x => (p : ℂ) ^ 24 * zmodComplexDef_13 p x.1 x.2 τ with ht
  have hpτ : (∏ x ∈ s, t x) ^ k = c := aux_sym_8200 τ
  have hint : ∀ x ∈ s, IsIntegral S (t x) := fun x hx => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hs x hx
    exact complex_of_subring_zmod_lem S hRS hj h₁ h₂ h₃ h₄
  have hsplit : ∏ x ∈ s, t x = t (a, b) * ∏ x ∈ s.erase (a, b), t x :=
    (Finset.mul_prod_erase s t aux_sym_10975).symm
  have h_step_24489 : t (a, b) ≠ 0 := by
    intro h0
    apply hc0
    rw [← hpτ, hsplit, h0, zero_mul, zero_pow hk.ne']
  have h_step_2030 : (p : ℂ) ^ m / t (a, b) ^ k = y * (∏ x ∈ s.erase (a, b), t x) ^ k := by
    rw [div_eq_iff (pow_ne_zero _ h_step_24489), ← h_step_52055, ← hpτ, hsplit, mul_pow]
    ring
  have hyI : IsIntegral S y := isIntegral_algebraMap (x := (⟨y, hRS hy⟩ : S))
  have hpI : ∀ n : ℕ, IsIntegral S ((p : ℂ) ^ n) := fun n => by
    exact_mod_cast isIntegral_natCast (R := S) (B := ℂ) (p ^ n)
  have hI1 : IsIntegral S ((p : ℂ) ^ m / t (a, b) ^ k) := by
    rw [h_step_2030]
    exact hyI.mul ((IsIntegral.prod _ fun x hx => hint x (Finset.mem_of_mem_erase hx)).pow k)
  have aux_sym_5406 : ((p : ℂ) ^ m / t (a, b)) ^ k =
      ((p : ℂ) ^ m) ^ (k - 1) * ((p : ℂ) ^ m / t (a, b) ^ k) := by
    rw [div_pow, mul_div_assoc', ← pow_succ, Nat.sub_add_cancel hk]
  have hz : IsIntegral S ((p : ℂ) ^ m / t (a, b)) := by
    refine IsIntegral.of_pow hk ?_
    rw [aux_sym_5406, ← pow_mul]
    exact (hpI _).mul hI1
  have hU : zmodComplexDef_13 p a b τ ≠ 0 := fun h => h_step_24489 (by simp [ht, h])
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨m, ?_⟩
  have e : (p : ℂ) ^ m / zmodComplexDef_13 p a b τ = (p : ℂ) ^ 24 * ((p : ℂ) ^ m / t (a, b)) := by
    simp only [ht]
    field_simp
  rw [e]
  exact (hpI 24).mul hz

theorem eq_of_valuation_subfield_lem_2 {p : ℕ} [Fact p.Prime] (K : Subfield ℂ)
    (v' : Valuation K ℝ≥0) (hcyc : ∀ x ∈ aux_sym_540 p, x ∈ K) (h_step_14477 : v' ((6 * p : ℕ) : K) = 1)
    (τ : ℍ) (hj : aux_sym_10519 τ ∈ K) (h_step_47659 : v' ⟨_, hj⟩ = 1) (h_step_32715 : v' (⟨_, hj⟩ - 1728) = 1)
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b)
    (hxa : zmodComplexDef_17 0 p a τ ∈ K) (hxb : zmodComplexDef_17 0 p b τ ∈ K) :
    v' (⟨_, hxa⟩ - ⟨_, hxb⟩) = 1 := by
  have hRS := le_of_prime_complex_lem_2 (v' := v') hcyc
  have h_step_47315 : aux_sym_10519 τ ∈ v'.integer.map K.subtype := complex_mem_of_valuation_subfield_lem ⟨_, hj⟩ h_step_47659.le
  have hp1 := (eq_of_valuation_subfield_lem_3 h_step_14477).2
  have h_step_35628 : (⟨_, hj⟩ : K) ≠ 0 := fun h => by simp [h] at h_step_47659
  have hJ1 : (⟨_, hj⟩ : K) - 1728 ≠ 0 := fun h => by simp [h] at h_step_32715
  have h_step_1737 : aux_sym_10519 τ ≠ 0 := fun h => h_step_35628 (Subtype.ext h)
  have h_step_10572 : aux_sym_10519 τ - 1728 ≠ 0 := fun h => hJ1 (Subtype.ext (by push_cast; exact h))
  set u : K := (⟨_, hxa⟩ - ⟨_, hxb⟩) ^ 12 / ((⟨_, hj⟩ : K) ^ 4 * ((⟨_, hj⟩ : K) - 1728) ^ 6)
    with hu
  have h_step_4437 : (u : ℂ) = zmodComplexDef_13 p a b τ := by
    rw [hu]
    push_cast
    rw [of_zmod_lem_115, show ((1728 : K) : ℂ) = 1728 from map_ofNat K.subtype 1728]
    field_simp
  have h_step_23455 : zmodComplexDef_13 p a b τ ≠ 0 := by
    have hx := (aux_lem_16417.2.2.2.2.2.1 p a b ha hb hab hab').1 τ
    simp only [zmodComplexDef_13]
    exact div_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hx)) (pow_ne_zero _ (aux_ne_zero_lem_948 τ))
  have hu0 : u ≠ 0 := fun h => h_step_23455 (by rw [← h_step_4437, h]; rfl)
  have h_step_22516 : v' ((p : K) ^ 24 * u) ≤ 1 := by
    refine aux_le_lem_4310 _ ?_
    push_cast
    rw [h_step_4437]
    exact complex_of_subring_zmod_lem _ hRS h_step_47315 ha hb hab hab'
  obtain ⟨m, hI⟩ := complex_exists_of_subring_zmod_lem _ hRS h_step_47315 ha hb hab hab'
  have h_step_22545 : v' ((p : K) ^ m / u) ≤ 1 := by
    refine aux_le_lem_4310 _ ?_
    push_cast
    rw [h_step_4437]
    exact hI
  rw [map_mul, map_pow, hp1, one_pow, one_mul] at h_step_22516
  have aux_sym_1561 : 1 ≤ v' u := by
    have e : u * ((p : K) ^ m / u) = (p : K) ^ m := by field_simp
    have h := congrArg v' e
    rw [map_mul, map_pow, hp1, one_pow] at h
    calc 1 = v' u * v' ((p : K) ^ m / u) := h.symm
      _ ≤ v' u * 1 := mul_le_mul_of_nonneg_left h_step_22545 zero_le
      _ = v' u := mul_one _
  have hD : (⟨_, hxa⟩ - ⟨_, hxb⟩ : K) ^ 12 =
      u * ((⟨_, hj⟩ : K) ^ 4 * ((⟨_, hj⟩ : K) - 1728) ^ 6) := by
    rw [hu]
    field_simp
  have h := congrArg v' hD
  rw [map_pow, map_mul, map_mul, map_pow, map_pow, le_antisymm h_step_22516 aux_sym_1561, h_step_47659, h_step_32715] at h
  simp only [one_pow, mul_one] at h
  exact (pow_eq_one_iff_of_nonneg (by positivity) (by norm_num)).1 h

end AuxNs3019.AuxNs273
