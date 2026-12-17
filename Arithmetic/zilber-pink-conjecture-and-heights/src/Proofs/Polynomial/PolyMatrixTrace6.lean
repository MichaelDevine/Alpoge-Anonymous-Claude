import Proofs.Polynomial.PolyMatrixTrace8

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs4451
open Matrix Polynomial AuxStruct26 aux_sym_10278.A
open W (aux_sym_816 aux_sym_1372 aux_sym_11009 Pair)
theorem aux_sym_7902 : auxDef_7525 := fun _ m => ⟨0, fun D ρ ψ a z y t e X q _ R aux_sym_5955 => by
  obtain ⟨p, a0, aux_sym_6979⟩ := R.pair
  have hy := R.cut.2.1
  let φ := (aux_sym_822.restrictScalars ℚ).comp (aux_sym_8297 (m := m))
  obtain ⟨s, P, sc, ⟨l₁, h₁⟩, s1, hs⟩ := aux_sym_9907 (α := aux_sym_822 (aux_sym_1372 a)) p.cm.2.2.2.1 (minpoly.monic (Algebra.IsIntegral.isIntegral a))
    ((aeval_algHom_apply φ a _).trans (by rw [minpoly.aeval, map_zero]))
  have α0 : aux_sym_822 (aux_sym_1372 a) ≠ 0 := fun h => a0 (aux_injective_lem_332 (aux_lem_26493 (h.trans (map_zero φ).symm)))
  have hs' : ∀ l ∈ s, aux_sym_1158 (aux_sym_822 (aux_sym_1372 a)) l (P l) ∧ starRingEnd ℂ l ∈ s ∧ l.im ≠ 0 := fun l h => ⟨(hs l h).1, (hs l h).2.1, fun i0 => α0 (by
    have c0 : l.re ≠ 0 := fun aux_sym_6612 => α0 ((hs l h).2.2.1 (Complex.ext aux_sym_6612 i0))
    have : P l = 0 := Matrix.ext fun i j => Complex.ext
      (congrFun (aux_sym_8231 p aux_sym_6979 c0 (v := fun i => (P l i j).re) (funext fun i => by
        simpa [aux_sym_822, Matrix.mul_apply, mulVec, dotProduct, i0] using congrArg Complex.re (congrFun₂ (hs l h).1.1 i j))) i)
      (congrFun (aux_sym_8231 p aux_sym_6979 c0 (v := fun i => (P l i j).im) (funext fun i => by
        simpa [aux_sym_822, Matrix.mul_apply, mulVec, dotProduct, i0] using congrArg Complex.im (congrFun₂ (hs l h).1.1 i j))) i)
    rw [← mul_one (aux_sym_822 _), ← s1, Finset.sum_eq_zero fun l' h' => ?_, mul_zero]
    obtain ⟨σ, rfl⟩ := (hs l h).2.2.2 l' h'
    rw [← ((hs l h).1.map σ (eq_of_ring_hom_complex_lem_35 σ a)).eq (hs _ h').1, this, Matrix.map_zero _ (map_zero σ)])⟩
  by_cases d : ∀ l ∈ s, (aux_sym_822 (aux_sym_3313 ρ z y) * (P l * aux_sym_822 (aux_sym_1372 (e 0)))).trace = (aux_sym_822 (aux_sym_3313 ρ z y) * (P l * aux_sym_822 (aux_sym_1372 (e 1)))).trace
  · obtain ⟨u, hu, -⟩ := mk s1 hs' (ε := fun _ => Complex.I) fun _ _ => Complex.I_mul_I
    refine ⟨fun _ => u, fun _ => hu, fun h e' x H _ => .inl ⟨rfl, fun b k => ?_⟩⟩
    obtain ⟨Q, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℚ a).le k
    have c : ∀ i, ((aux_sym_1372 (aeval a Q) * aux_sym_1372 (e' i) * aux_sym_3313 ρ z x).trace : ℂ) =
        ∑ l ∈ s, (Q.map (algebraMap ℚ ℂ)).eval l * (aux_sym_822 (aux_sym_3313 ρ z y) * (P l * aux_sym_822 (aux_sym_1372 (e i)))).trace := fun i => by
      obtain ⟨-, rfl, A, l, w⟩ := H i
      have n : Commute A (aux_sym_1372 (aeval a Q)) := by
        rw [aux_eq_lem_6269, ← aeval_algHom_apply]
        exact Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℚ _) l.2.1
      have : aux_sym_1372 (aeval a Q) * aux_sym_1372 (e' i) * aux_sym_3313 ρ z (h i *ᵥ y) = A * (aux_sym_1372 (aeval a Q) * aux_sym_1372 (e i) * aux_sym_3313 ρ z y) * A⁻¹ := by
        rw [← mul_assoc, ← mul_assoc, n.eq, mul_assoc _ A, ← w, ← mul_assoc, mul_assoc _ A, aux_eq_lem_1077 p l, ← mul_assoc, mul_assoc _ A,
          (aux_lem_29857 p l).2.1, mul_one]
      rw [this, trace_mul_cycle, (aux_lem_29857 p l).1, one_mul, trace_mul_comm]
      rw [show ∀ M : aux_sym_5046 m ℝ, (M.trace : ℂ) = (aux_sym_822 M).trace from AddMonoidHom.map_trace (algebraMap ℝ ℂ), map_mul, map_mul, show aux_sym_822 (aux_sym_1372 (aeval a Q)) = _ from (aeval_algHom_apply φ a Q).symm, ← aeval_map_algebraMap ℂ,
        ← mul_one (aeval _ _), ← s1, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, trace_sum]
      exact Finset.sum_congr rfl fun l k => by
        rw [show φ a = aux_sym_822 (aux_sym_1372 a) from rfl, ev (hs l k).1.1, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul]
    change (aux_sym_8297 (aeval a Q * _) * _).trace = 0
    rw [map_mul, map_sub, mul_sub, sub_mul, trace_sub, sub_eq_zero]
    exact Complex.ofReal_injective ((c 0).trans ((Finset.sum_congr rfl fun l k => by rw [d l k]).trans (c 1).symm))
  push Not at d
  obtain ⟨l₀, h₀, d⟩ := d
  choose! ε e1 e2 using fun i l => aux_sym_110 p hy R.cut.2.2.2 aux_sym_5955 s1 (fun l h => ⟨(hs l h).1, (hs l h).2.2.2⟩) (l := l) h₀
    (Fin.forall_fin_two.2 ⟨d, d.symm⟩) i
  choose u hu aux_sym_6589 using fun i => mk s1 hs' (e1 i)
  refine ⟨fun i => u (i + 1), fun i => hu _, fun h e' x H k => .inr ?_⟩
  choose g hx A l w using H
  have W : ∀ i, ∀ l ∈ s, 0 < l.im → ∃ w, w ≠ 0 ∧ aux_sym_822 (aux_sym_1372 a) *ᵥ w = l • w ∧ aux_sym_822 (aux_sym_1372 (e' i)) *ᵥ w = w ∧ aux_sym_822 (aux_sym_1372 (e' (i + 1))) *ᵥ w = 0 ∧
      aux_sym_822 (aux_sym_3313 ρ z x - u i) *ᵥ w = 0 := fun i c cs ci => by
    have n := (aux_sym_2952 (g (i + 1))).1.1
    obtain ⟨B, b, b'⟩ := aux_sym_472 p hy (aux_mem_lem_2090 (aux_mem_lem_502 (g (i + 1))) (g i)) (by
      rw [← mulVec_mulVec, hx, ← hx (i + 1), mulVec_mulVec, nonsing_inv_mul _ n, one_mulVec])
    obtain ⟨v, v0, v1, v2, v3, aux_sym_5719⟩ := e2 i c cs _ b' (Commute.map b.2.1 aux_sym_822)
    have l' := aux_lem_264 (l (i + 1)) b
    rw [mul_nonsing_inv_cancel_left _ _ n] at l'
    have mv : ∀ X Y, X * (A (i + 1) * B) = A (i + 1) * B * Y → aux_sym_822 X *ᵥ aux_sym_822 (A (i + 1) * B) *ᵥ v = aux_sym_822 (A (i + 1) * B) *ᵥ aux_sym_822 Y *ᵥ v :=
      fun X Y h => by rw [mulVec_mulVec, mulVec_mulVec, ← map_mul, h, map_mul]
    obtain ⟨aux_sym_7635, aux_sym_4725, -⟩ := aux_lem_29857 p (l i)
    have aux_sym_1850 : ∀ X Y, A i * X = Y * A i → A (i + 1) * B * X = Y * (A (i + 1) * B) →
        (A i)⁻¹ * (A (i + 1) * B) * X = X * ((A i)⁻¹ * (A (i + 1) * B)) := fun X Y f f' => (aux_decl_215 p (l i)).mul_left_cancel (by
      rw [← mul_assoc, ← mul_assoc, aux_sym_4725, one_mul, ← mul_assoc (A i), f, mul_assoc Y, ← mul_assoc (A i), aux_sym_4725, one_mul, f'])
    have ce := aux_sym_6257 (aux_sym_10896 p i) (aux_mem_lem_1234 R.aux_sym_947 (aux_sym_1850 _ _ (l i).2.1 l'.2.1) fun x => aux_sym_1850 _ _ ((l i).2.2 x) (l'.2.2 x))
    have a1 : aux_sym_822 (aux_sym_1372 a) *ᵥ aux_sym_822 (A (i + 1) * B) *ᵥ v = c • aux_sym_822 (A (i + 1) * B) *ᵥ v := by rw [mv _ _ l'.2.1.symm, v1, mulVec_smul]
    refine ⟨_, fun z => v0 (mulVec_injective_iff_isUnit.2 ((aux_decl_215 p l').map aux_sym_822) (z.trans (mulVec_zero _).symm)), a1, ?_, ?_, ?_⟩
    · rw [mv _ (aux_sym_1372 (e i)), v2]
      rw [← one_mul (A (i + 1) * B), ← aux_sym_4725, mul_assoc (A i), ← mul_assoc, w, mul_assoc, ce, mul_assoc (A i)]
    · rw [mulVec_mulVec, ← map_mul, ← mul_assoc, w, map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, aux_sym_5719, mulVec_zero]
    · rw [map_sub, sub_mulVec, aux_sym_6589 i c cs ci _ a1, mv _ _ (hx i ▸ (aux_eq_lem_1077 p l' y).symm), v3, mulVec_smul, sub_self]
  have C := fun i => aux_sym_4293 (s := s) fun c cs => (hs' c cs).2.2.lt_or_gt.elim (fun ci => by
    obtain ⟨w, aux_sym_6643, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648⟩ := W i _ (hs' c cs).2.1 (by simpa using ci)
    exact ⟨star w, star_ne_zero.2 aux_sym_6643, by rw [aux_lem_5212, aux_sym_3055]; simp, by rw [aux_lem_5212, aux_sym_2416], by rw [aux_lem_5212, aux_sym_9490, star_zero],
      by rw [aux_lem_5212, aux_sym_4648, star_zero]⟩) (W i c cs)
  simp only [← map_mul, aux_eq_lem_6269, sc] at C
  simp only [← aux_eq_lem_6269, (aux_eq_lem_11280 _).1] at C
  have r1 : ∀ i, (e' i).rank = (e i).rank := fun i => by rw [← (aux_eq_lem_11280 _).2, aux_sym_332 (aux_decl_215 p (l i)) (w i), (aux_eq_lem_11280 _).2]
  have r2 : (e' 0 * e' 1).rank = (e' 1 * e' 0).rank := by
    rw [← (aux_eq_lem_11280 _).2, ← (aux_eq_lem_11280 (e' 1 * _)).2, ← rank_transpose, aux_eq_lem_6269, aux_eq_lem_6269, map_mul, map_mul]
    exact aux_sym_332 (aux_lem_30602 p) (by rw [transpose_mul, mul_assoc, ← aux_eq_lem_6269, ← aux_eq_lem_6269, aux_decl_76 p (l 0) (w 0), ← mul_assoc, aux_decl_76 p (l 1) (w 1), mul_assoc])
  refine ⟨lt_of_lt_of_le (Nat.lt_add_of_pos_right (sc ▸ Finset.card_pos.2 ⟨_, h₁⟩)) (C 0).1, fun i v v1 v2 => ?_⟩
  have k' : (e' 1).rank ≤ (e' 0 * e' 1).rank + (minpoly ℚ a).natDegree := by rwa [r1, ← p.cross.1, ← r1, r2]
  have := (C i).2 (by fin_cases i; exacts [k, k']) (fun i => v i) (by rw [complex_eq_lem_602, v1]) (by rw [complex_eq_lem_602, v2]; rfl)
  rw [complex_eq_lem_602, sub_mulVec] at this
  show _ = u (i + 1 + 1) *ᵥ v
  rw [show i + 1 + 1 = i by fin_cases i <;> rfl]
  exact sub_eq_zero.1 (funext fun j => Complex.ofReal_injective (congrFun this j))⟩
end aux_sym_6671.aux_sym_6529.AuxNs4451
