import Proofs.Matrix.MatrixComplexNormLe5
import Proofs.MvPolynomial.MvpolyPolyRingHom88
import Proofs.Norm.NormLe3
import Proofs.IntermediateField.IntermediateFieldFinrankRingHom6

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.H
open aux_sym_6671 aux_sym_6671.H AuxNs4961 MvPolynomial AuxNs2420
open aux_sym_9078.aux_sym_3096.aux_sym_787 (aux_lem_8308 aux_lem_19969 aux_sym_10128 aux_sym_2248)
open scoped IntermediateField

theorem aux_sym_9883 : auxDef_6526 := fun D K R aux_sym_8675 hr cl ⟨h_step_10285, a₀, z₀, m, hm, c, hc, aux_sym_10448⟩ => by
  classical
  obtain ⟨-, -, ζ, a1, a2, a3, aux_sym_6438, -⟩ := aux_sym_4729.K.AuxNs366.aux_sym_4696 R {z | aux_sym_1701 R z} aux_sym_8675 fun _ h => h
  have m0 : ℚ⟮h_step_10285⟯ ≤ ℚ⟮ζ⟯ := IntermediateField.adjoin_simple_le_iff.2 (a3 ▸ IntermediateField.subset_adjoin _ _ a₀)
  have r1 : K.r 3 ≤ R := by omega
  have aux_sym_6612 : R ≤ R := le_rfl
  obtain ⟨b, hb⟩ : ∃ b, b = A 1 R := ⟨_, rfl⟩
  have aux_sym_8407 : b ≤ A 1 R := hb.le
  rw [← hb] at aux_sym_6438
  have g : ∀ z, ∃ g : MvPolynomial (Option (Fin (K.r 3))) ℤ, aux_sym_1701 R z → aux_sym_9078.aux_sym_3096.aux_sym_787.AuxNs30 g (b + (b.factorial * b + b * 1)) ∧
      ∀ u, aeval (fun o : Option _ => o.elim ζ u) g = b.factorial * z := fun z => by
    by_cases h : aux_sym_1701 R z
    swap
    · exact ⟨0, fun k => (h k).elim⟩
    obtain ⟨q, aux_sym_1323, aux_sym_1492, rfl⟩ := aux_sym_6438 z h
    have aux_sym_4257 := fun i => (aux_sym_4729.K.AuxNs366.aux_sym_1298 b _ (aux_sym_4729.K.AuxNs6209.aux_sym_2284 (Rat.castHom ℂ) (aux_sym_1492 i))).2.2.2.2.2.2 _ rfl
    choose d hd using fun i => Nat.dvd_factorial (q.coeff i).den_pos (aux_sym_4257 i).1
    refine ⟨∑ i ∈ Finset.range (b + 1), C (d i * (q.coeff i).num) * X none ^ i, fun _ => ⟨sum_of_card_lem_2 (fun i k => aux_lem_8308 (aux_lem_6345 ?_)
      (aux_sym_2248 (aux_lem_19969 (aux_sym_10128 _) i) (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Finset.mem_range.1 k)))))
      ((Finset.card_range _).trans_le Nat.lt_two_pow_self), fun u => ?_⟩⟩
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.le_of_dvd b.factorial_pos (Dvd.intro_left _ (hd i).symm))
        (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (aux_sym_4257 i).2))
    · rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le aux_sym_1323), map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : ((q.coeff i).num : ℂ) = (q.coeff i : ℂ) * (q.coeff i).den := by exact_mod_cast (q.coeff i).mul_den_eq_num.symm
      simp only [map_mul, map_pow, aeval_X, eq_intCast, map_intCast, map_natCast, Option.elim, Algebra.smul_def, eq_ratCast, e]
      rw [hd i]
      push_cast
      ring
  choose g hg using g
  refine ⟨ζ, aux_sym_7446 a1 (aux_le_lem_8047 (by decide)), ⟨a2, m0 z₀.2⟩, fun c₀ => ?_, m, hm, c, hc, fun Z N x y w => (aux_sym_10448 Z N x y w).imp fun l h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.map fun Λ => { Λ with
      aux_sym_7594 := fun σ x x' u e => Λ.aux_sym_7594 σ x x' u ((IntermediateField.adjoin_simple_le_iff
        (K := (σ.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q)).2 e
          (m0 (IntermediateField.mem_adjoin_simple_self ℚ h_step_10285))) }⟩⟩
  obtain ⟨𝓟, p1, p2⟩ := cl c₀
  clear aux_sym_6438 a3 a1 a2 m0 aux_sym_10448 hc hm z₀ a₀ cl hb hr
  let f : MvPolynomial (Fin (K.r 3)) ℂ → MvPolynomial (Option (Fin (K.r 3))) ℤ := fun P =>
    ∑ ν ∈ P.support, g (P.coeff ν) * ∏ i, X (some i) ^ ν i
  have f1 : ∀ P ∈ 𝓟, ∀ u, aeval (fun o : Option _ => o.elim ζ u) (f P) = 0 ↔ eval u P = 0 := fun P k u => by
    have : aeval (fun o : Option _ => o.elim ζ u) (f P) = b.factorial * eval u P := by
      rw [eval_eq', Finset.mul_sum]
      refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun ν _ => ?_)
      rw [map_mul, (hg _ ((p1 P k).2 ν)).2, map_prod, mul_assoc]
      simp only [map_pow, aeval_X]
      rfl
    rw [this, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 b.factorial_ne_zero)]
  obtain ⟨𝓔, e1, e2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial (Option (Fin (K.r 3))) ℤ) (f '' 𝓟)).1
    (IsNoetherian.noetherian _)
  refine ⟨𝓔, fun x k => ?_, fun u o => .trans ⟨fun h P k => (f1 P k u).1 ?_, fun h x k => ?_⟩ (p2 u o)⟩
  · obtain ⟨P, k', rfl⟩ := e1 k
    have dg : ∀ ν ∈ P.support, Finsupp.degree ν ≤ R := fun ν n => (le_totalDegree n).trans (p1 P k').1
    refine aux_sym_2248 (sum_of_card_lem_2 (X := (R + 1) ^ K.r 3) (fun ν n => aux_lem_8308 (hg _ ((p1 P k').2 ν)).1 (prod_mem_lem_28 _ fun i _ => aux_sym_2248
      (aux_lem_19969 (aux_sym_10128 _) _) (Nat.mul_le_mul_right 1 ((Finsupp.le_degree i ν).trans (dg ν n))))) (((Finset.card_le_card fun ν n =>
        N.AuxNs2693.aux_sym_3611.2 (dg ν n)).trans N.AuxNs2693.card_le_lem_342).trans Nat.lt_two_pow_self.le)) ?_
    rw [Finset.card_fin]
    repeat' first | exact aux_sym_151 ‹_› | exact up ‹_› | exact aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply AuxNs4961.ad aux_sym_8675 | apply aux_sym_255 aux_sym_8675 | apply aux_sym_9569 aux_sym_8675 | apply aux_sym_3081 aux_sym_8675
  · exact (Submodule.span_le (p := RingHom.ker (aeval (R := ℤ) fun o : Option _ => o.elim ζ u).toRingHom)).2 h
      (e2 ▸ Submodule.subset_span ⟨P, k, rfl⟩)
  · obtain ⟨P, k', rfl⟩ := e1 k
    exact (f1 P k' u).2 (h P k')
end aux_sym_4729.H
