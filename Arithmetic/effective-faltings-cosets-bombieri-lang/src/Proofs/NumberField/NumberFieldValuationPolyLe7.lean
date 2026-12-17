module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly120

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs5030

open Polynomial NumberField IsDedekindDomain

private lemma aux_sym_7880 {a : WithZero (Multiplicative ℤ)} (h : a < 1) :
    a ≤ WithZero.exp (-1) := by
  have h1 : WithZero.exp (-1 : ℤ) * WithZero.exp 1 = 1 := by
    rw [← WithZero.exp_add]; simp
  exact (WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero).1 (h1 ▸ h)

private lemma aux_eq_lem_3009 {K : Type} [Field K] [NumberField K] {p : ℕ}
    (hp : p.Prime) (w : HeightOneSpectrum (𝓞 K)) (h_step_38512 : (p : 𝓞 K) ∈ w.asIdeal) {n : ℤ}
    (hn : ¬ (p : ℤ) ∣ n) : w.valuation K (n : K) = 1 := by
  have hcop : IsCoprime (p : ℤ) n := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.2 hn
  obtain ⟨a, b, hab⟩ := hcop
  have hmem : (n : 𝓞 K) ∉ w.asIdeal := by
    intro h_step_36821
    apply w.isPrime.ne_top
    rw [Ideal.eq_top_iff_one]
    have h1 : ((a * p + b * n : ℤ) : 𝓞 K) = 1 := by rw [hab]; simp
    rw [← h1]
    push_cast
    exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ h_step_38512) (w.asIdeal.mul_mem_left _ h_step_36821)
  have hcast : (n : K) = algebraMap (𝓞 K) K (n : 𝓞 K) := by simp
  rw [hcast]
  refine le_antisymm (w.valuation_le_one _) ?_
  exact not_lt.1 fun h => hmem ((w.valuation_lt_one_iff_mem _).1 h)

private lemma aux_le_lem_9178 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (n : ℤ) : w.valuation K (n : K) ≤ 1 := by
  have hcast : (n : K) = algebraMap (𝓞 K) K (n : 𝓞 K) := by simp
  rw [hcast]
  exact w.valuation_le_one _

private lemma aux_lem_1574 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (f : ℤ[X]) (m : ℤ) (x : K) (hx : w.valuation K x ≤ 1) :
    ∃ k : K, w.valuation K k ≤ 1 ∧
      aeval ((m : K) + x) f =
        ((f.eval m : ℤ) : K) + ((f.derivative.eval m : ℤ) : K) * x + k * x ^ 2 := by
  set S := (w.valuation K).integer
  let xs : S := ⟨x, hx⟩
  obtain ⟨k, hk⟩ := binomExpansion (f.map (Int.castRingHom S)) (m : S) xs
  refine ⟨(k : K), k.2, ?_⟩
  have hS : ∀ (g : ℤ[X]) (y : S), ((g.eval₂ (Int.castRingHom S) y : S) : K) =
      g.eval₂ (Int.castRingHom K) (y : K) := by
    intro g y
    exact (Polynomial.hom_eval₂ g (Int.castRingHom S) S.subtype y).trans
      (by congr 1)
  rw [derivative_map, eval_map, eval_map, eval_map] at hk
  have key := congrArg (fun y : S => (y : K)) hk
  simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_pow, hS, Subring.coe_intCast] at key
  rw [aeval_def, algebraMap_int_eq, key, eval₂_at_intCast, eval₂_at_intCast]
  simp [xs]

theorem aux_lem_9954 : numberFieldPolyPrimeDef_3 := by
  intro K _ _ α f u v D m p hp hf h_step_20222 h_step_5827 hp2 w h_step_38512 hlt
  set x := α - (m : K) with h_step_5469
  obtain ⟨c, hc⟩ := hp2
  have aux_sym_2511 : ¬ (p : ℤ) ∣ f.derivative.eval m := by
    intro hd
    apply h_step_5827
    have hb := congrArg (Polynomial.eval m) h_step_20222
    simp only [eval_add, eval_mul, eval_C] at hb
    have hfm : (p : ℤ) ∣ f.eval m := ⟨p * c, by rw [hc]; ring⟩
    exact Dvd.dvd.mul_right (hb ▸ dvd_add (Dvd.dvd.mul_left hfm _) (Dvd.dvd.mul_left hd _)) _
  have hunit := aux_eq_lem_3009 hp w h_step_38512 aux_sym_2511
  have h_step_49394 : w.valuation K (p : K) ≤ WithZero.exp (-1) := by
    apply aux_sym_7880
    have hcast : (p : K) = algebraMap (𝓞 K) K (p : 𝓞 K) := by simp
    rw [hcast]
    exact (w.valuation_lt_one_iff_mem _).2 h_step_38512
  have hx1 : w.valuation K x ≤ WithZero.exp (-1) := aux_sym_7880 hlt
  have h_step_19585 : WithZero.exp (-1 : ℤ) * WithZero.exp (-1) = WithZero.exp (-2) := by
    rw [← WithZero.exp_add]; norm_num
  obtain ⟨k, hk, aux_sym_4200⟩ := aux_lem_1574 w f m x hlt.le
  have hα : (m : K) + x = α := by rw [h_step_5469]; ring
  rw [hα, hf] at aux_sym_4200
  have hfm : w.valuation K ((f.eval m : ℤ) : K) ≤ WithZero.exp (-2) := by
    rw [hc]; push_cast
    rw [map_mul, map_pow, ← h_step_19585, sq]
    calc w.valuation K (p : K) * w.valuation K (p : K) * w.valuation K (c : K)
        ≤ WithZero.exp (-1) * WithZero.exp (-1) * 1 := by
          gcongr
          exact aux_le_lem_9178 w c
      _ = _ := mul_one _
  have hkx : w.valuation K (k * x ^ 2) ≤ WithZero.exp (-2) := by
    rw [map_mul, map_pow, ← h_step_19585, sq]
    calc w.valuation K k * (w.valuation K x * w.valuation K x)
        ≤ 1 * (WithZero.exp (-1) * WithZero.exp (-1)) := by gcongr
      _ = _ := one_mul _
  have aux_sym_8385 : ((f.derivative.eval m : ℤ) : K) * x = -(((f.eval m : ℤ) : K) + k * x ^ 2) := by
    linear_combination -aux_sym_4200
  have aux_sym_1515 : w.valuation K x = w.valuation K (((f.derivative.eval m : ℤ) : K) * x) := by
    rw [map_mul, hunit, one_mul]
  rw [aux_sym_1515, aux_sym_8385, Valuation.map_neg]
  exact (Valuation.map_add _ _ _).trans (max_le hfm hkx)

end AuxNs3019.AuxNs5030
