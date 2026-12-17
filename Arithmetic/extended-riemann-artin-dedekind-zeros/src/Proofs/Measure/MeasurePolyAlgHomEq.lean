module

public import Proofs.Measure.MeasurableMeasureZmodMem
public import Proofs.Polynomial.PolyFinrankSubmodule10
public import Proofs.Polynomial.PolyRingHomAlgHom18
import Proofs.Polynomial.PolyRingHomEq3

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4689

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10033 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214 aux_sym_10207.AuxNs1905

variable {p : ℕ} [Fact p.Prime]

theorem eq_of_zmod_lem_384 (f g : (ZMod p)[X]) (v : OnePoint (ZMod p)) :
    aux_decl_216 f g (aux_sym_138 (K := aux_sym_7932 p) p v) = aux_sym_138 (K := aux_sym_7932 p) p (polyCoeffEvalDef_11 f g v) ∧
      zmodDef_205 f g (aux_sym_138 (K := aux_sym_7932 p) p v) = aux_sym_7900 v (aux_sym_6382 f g) (aux_sym_5435 (polyCoeffEvalDef_11 f g v) f g) := by
  have hr : ∀ u : OnePoint (ZMod p), aux_sym_138 (K := aux_sym_7932 p) p u = u.map (algebraMap (ZMod p) (aux_sym_7932 p)) := fun _ => rfl
  have h1 : aux_decl_216 f g (aux_sym_138 (K := aux_sym_7932 p) p v) = aux_sym_138 (K := aux_sym_7932 p) p (polyCoeffEvalDef_11 f g v) := by
    rw [hr, hr]
    show polyCoeffEvalDef_11 (f.map (algebraMap (ZMod p) (aux_sym_7932 p))) (g.map (algebraMap (ZMod p) (aux_sym_7932 p)))
        (v.map (algebraMap (ZMod p) (aux_sym_7932 p))) = (polyCoeffEvalDef_11 f g v).map (algebraMap (ZMod p) (aux_sym_7932 p))
    exact AuxNs4329.eq_of_poly_lem_172 (algebraMap (ZMod p) (aux_sym_7932 p)) f g v
  refine ⟨h1, ?_⟩
  unfold zmodDef_205
  rw [h1, hr, hr]
  show aux_sym_7900 (v.map (algebraMap (ZMod p) (aux_sym_7932 p))) (aux_sym_6382 f g) (aux_sym_5435 ((polyCoeffEvalDef_11 f g v).map (algebraMap (ZMod p) (aux_sym_7932 p)))
      (f.map (algebraMap (ZMod p) (aux_sym_7932 p))) (g.map (algebraMap (ZMod p) (aux_sym_7932 p)))) = _
  rw [AuxNs4329.eq_of_poly_lem_44, AuxNs4329.eq_of_poly_lem_43]

theorem zmod_sum_ne_zero_of_finset_lem (N : Finset (OnePoint (ZMod p))) (hN : N.card = 3) {e : ℕ} (he : Odd e) :
    ∃ f g : (ZMod p)[X], IsCoprime f g ∧ 1 ≤ aux_sym_6382 f g ∧ ∃ c : OnePoint (ZMod p) → ℕ,
      ∑ v ∈ N, c v + aux_sym_6382 f g ≤ (3 * e - 1) / 2 ∧
      (∀ v ∈ N, e - c v ≠ 0 →
        aux_decl_216 f g (aux_sym_138 (K := aux_sym_7932 p) p v) = aux_sym_138 (K := aux_sym_7932 p) p v ∧ e - c v ≤ zmodDef_205 f g (aux_sym_138 (K := aux_sym_7932 p) p v)) ∧
      ∀ s : AuxNs269, ∃ t : AuxNs269, aux_sym_138 (K := aux_sym_7932 p) p (t.aux_sym_205 p) = aux_decl_216 f g (aux_sym_138 (K := aux_sym_7932 p) p (s.aux_sym_205 p)) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨k, rfl⟩ := he
  have hsum : ∑ v ∈ N, (fun _ => 2 * k + 1) v = 2 * ((3 * (2 * k + 1) - 1) / 2) + 1 := by
    simp only [Finset.sum_const, hN, smul_eq_mul]; omega
  have h_step_16059 : ∀ v ∈ N, ∀ w ∈ N, v ≠ w →
      (3 * (2 * k + 1) - 1) / 2 < (fun _ => 2 * k + 1) v + (fun _ => 2 * k + 1) w := by
    intro v _ w _ _
    show (3 * (2 * k + 1) - 1) / 2 < 2 * k + 1 + (2 * k + 1)
    omega
  obtain ⟨f, g, hfg, h1, hd, c, hc, aux_sym_6589⟩ := aux_sym_10207.AuxNs1905.aux_lem_52 N hN (fun _ => 2 * k + 1) _ hsum h_step_16059
  have h_step_22216 : ∀ x : OnePoint (ZMod p), ∃ t : AuxNs269, t.aux_sym_205 p = x := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact ⟨none, rfl⟩
    | coe a => exact ⟨some (a.val : ℤ), by simp [AuxNs269.aux_sym_205, ZMod.natCast_zmod_val]⟩
  refine ⟨f, g, hfg, h1, c, by omega, ?_, ?_⟩
  · intro v h_step_54789 aux_sym_8036
    obtain ⟨-, aux_sym_3543⟩ := aux_sym_6589 v h_step_54789
    obtain ⟨hfix, h_step_26621⟩ := aux_sym_3543 (show c v < 2 * k + 1 by omega)
    obtain ⟨hr1, aux_sym_4352⟩ := eq_of_zmod_lem_384 f g v
    refine ⟨by rw [hr1, hfix], ?_⟩
    rw [aux_sym_4352, hfix]
    exact h_step_26621
  · intro s
    obtain ⟨t, ht⟩ := h_step_22216 (polyCoeffEvalDef_11 f g (s.aux_sym_205 p))
    refine ⟨t, ?_⟩
    rw [ht, (eq_of_zmod_lem_384 f g (s.aux_sym_205 p)).1]

end aux_sym_10207.AuxNs4689
