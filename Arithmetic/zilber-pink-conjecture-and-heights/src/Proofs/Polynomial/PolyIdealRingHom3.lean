import Proofs.Polynomial.PolyIdealRingHomMem
import Proofs.Prime.RingHomPrimeFinsetEqZero2
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000.AuxNs2729
open MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.AuxNs64 aux_sym_6671.AuxNs462.T
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext

variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem aux_lem_2477 (h : aux_sym_3372 P) (k : ∀ p V, P p V → Q p V) : aux_sym_3372 Q := h.imp fun _ h => ⟨h.1, fun p a b V c => k p V (h.2 p a b V c)⟩
theorem aux_lem_23722 (k : ∀ p V, P p V) : aux_sym_3372 P := ⟨1, one_pos, fun p _ _ V _ => k p V⟩
theorem of_complex_lem_88 {ι : Type} [Finite ι] {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, aux_sym_3372 (P i)) : aux_sym_3372 fun p V => ∀ i, P i p V := by
  have := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p u v V l i =>
    b i p u (fun d => v (d.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))) V l⟩
theorem aux_lem_16788 (h : aux_sym_3372 P) (k : aux_sym_3372 Q) : aux_sym_3372 fun p V => P p V ∧ Q p V :=
  let ⟨N, a, b⟩ := h
  let ⟨M, c, d⟩ := k
  ⟨N * M, mul_pos a c, fun p u v V l => ⟨b p u (fun e => v (e.mul_right _)) V l, d p u (fun e => v (e.mul_left _)) V l⟩⟩
variable {T T₁ : aux_sym_6157} (m : T.aux_sym_6412) {f : T.R}
theorem aux_sym_6180 (S : ValuationSubring ℂ → Subring T.R) (c : ∀ c : aux_sym_4014, aux_sym_3372 fun _ V => algebraMap aux_sym_4014 T.R c ∈ S V) (z : ∀ V i, m.z i ∈ S V)
    (h : f ∈ T.aux_sym_35 m.Γ) : aux_sym_3372 fun _ V => f ∈ S V := by
  refine Algebra.adjoin_induction (p := fun f _ => aux_sym_3372 fun _ V => f ∈ S V) ?_ c (fun _ _ _ _ a b => aux_lem_2477 (aux_lem_16788 a b) fun _ _ k =>
    add_mem k.1 k.2) (fun _ _ _ _ a b => aux_lem_2477 (aux_lem_16788 a b) fun _ _ k => mul_mem k.1 k.2) ((m.full f).1 h)
  rintro _ ⟨i, rfl⟩
  exact aux_lem_23722 fun _ V => z V i
theorem aux_sym_2081 (f : T.R) : aux_sym_3372 fun _ V => f ∈ m.B V ⊥ := by
  obtain ⟨P, a, b, c⟩ := m.aux_decl_124 f
  refine aux_lem_2477 (of_complex_lem_88 fun n : P.support => aux_sym_6180 m (m.A · ⊤) (fun c => aux_lem_2477 (den (mem_algebraicClosure_iff.1 c.2)) fun _ _ => m.aux_sym_3826)
    (fun V => m.aux_mem_lem_1810 V) (c n).1) fun _ V k => m.aux_sym_7997.2 ⟨fun g u => by rw [Subgroup.mem_bot.1 u, map_one]; rfl, of_poly_subring_lem _ a (fun n => ?_) b⟩
  by_cases e : n ∈ P.support
  · exact k ⟨n, e⟩
  · rw [Polynomial.notMem_support_iff.1 e]; exact zero_mem _
theorem aux_eq_lem_8344 (L : aux_sym_8736 T T₁) {a y} {t : ℂˣ} (h : t.1 = L.s a y) (f : T.R) : T₁.ev y (L.lam a f) = T.ev (t • L.l y) f := by
  obtain ⟨N, g, d, rfl⟩ := T.aux_sym_8744 f
  simp only [map_sum]
  exact Finset.sum_congr rfl fun j _ => ((L.ev.2 a j _ (d j)).2 y).trans (h ▸ (d j t _).symm)

theorem aux_sym_9828 (aux_sym_6682 : auxDef_6731) : auxDef_11408 := by
  refine fun T T₁ m m₁ L => ⟨?_, fun V p x I τ a y t τ₁ G k h e c0 f c => ?_⟩
  swap
  · obtain ⟨d, hd, u⟩ := k.2.1
    have c1 : ∀ f, constantCoeff ((τ₁.comp (L.lam a)) f) = T.ev x f := fun f => (c0 _).trans (e ▸ aux_eq_lem_8344 L h f)
    refine (congrArg _ (aux_sym_6682 T m V p G d hd x I τ (fun e => by simp [e] at u) k.2.2 _ _ c1 f)).trans ?_
    rw [coeff_sum_eq_lem_6 fun b => by rw [map_sub, c1, constantCoeff_C, sub_self]]
    simp only [map_sub, aux_lem_24556, sub_zero]; rfl
  let u (i : Fin L.N × m.χ) := L.lam i.1 (m.aux_sym_176 i.2)
  obtain ⟨A, l, fx⟩ := m₁.aux_lem_22754 u
  choose N r e using fun c : m₁.χ => show ∃ N : ℕ, ∃ r : _ → T₁.R, ∑ i, r i * u i = (m₁.aux_sym_176 c * 1) ^ N from
    (m₁.aux_sym_6549 l.op (.range u) (Set.range_subset_iff.2 fx) (fun _ _ => map_one _) (fun y h => by
      obtain ⟨a, n⟩ := L.aux_sym_5928 y
      obtain ⟨c, k, z⟩ := ((m.aux_sym_8060 _).1 ⟨Units.mk0 _ n • L.l y, rfl⟩).1
      exact absurd ((aux_eq_lem_8344 L rfl _).symm.trans (h _ ⟨(a, ⟨c, k⟩), rfl⟩))
        ((m.aux_lem_6059 (T.ev (Units.mk0 _ n • L.l y) : T.R →+* ℂ)).2 z)) c.2).imp fun _ => Ideal.mem_span_range_iff_exists_fun.1
  refine aux_lem_2477 (aux_lem_16788 (of_complex_lem_88 fun i : _ × m.κ => aux_sym_2081 m₁ (L.lam i.1 (m.z i.2))) (of_complex_lem_88 fun i : _ × _ => aux_sym_2081 m₁ (r i.1 i.2))) fun _ V ⟨a, b⟩ => ?_
  have k : ∀ j, ∀ f ∈ m.A V ⊤, L.lam j f ∈ m₁.B V ⊥ := fun j => m.aux_sym_4136 (S := (m₁.B V ⊥).comap (L.lam j : T.R →+* T₁.R))
    (fun c h => show L.lam j _ ∈ m₁.B V ⊥ from (L.lam j).commutes c ▸ m₁.aux_le_lem_1756 bot_le (m₁.aux_sym_3826 h)) fun i => a (j, i)
  refine ⟨fun j f h => m₁.aux_sym_7997.2 ⟨fun g u => by rw [Subgroup.mem_bot.1 u, map_one]; rfl, isIntegral_trans (A := integralClosure (m₁.A V ⊤) T₁.R) _
    ((m.aux_sym_7997.1 h).2.map_of_comp_eq (((L.lam j : T.R →+* T₁.R).comp (m.A V ⊤).subtype).codRestrict _ fun b => (m₁.aux_sym_7997.1 (k j _ b.2)).2)
      (L.lam j : T.R →+* T₁.R) rfl)⟩, fun y h => ?_⟩
  obtain ⟨c, hc, v⟩ := h.2
  obtain ⟨i, w⟩ : ∃ i, V.valuation (T₁.ev y (u i)) = 1 := by
    by_contra! n
    have := V.valuation.map_sum_lt one_ne_zero fun i (_ : i ∈ Finset.univ) => aux_lem_23662 V (aux_mem_lem_769 h (b (⟨c, hc⟩, i)))
      (not_not.1 (mt (aux_iff_lem_1376 V (aux_mem_lem_769 h (k _ _ (m.aux_mem_lem_1651 V _)))).2 (n i)))
    simp only [← map_mul (T₁.ev y), ← map_sum (T₁.ev y)] at this
    rw [e ⟨c, hc⟩, mul_one, map_pow, map_pow, v, one_pow] at this
    exact this.false
  have n : L.s i.1 y ≠ 0 := fun z => by
    rw [(L.ev.2 _ _ _ (m.aux_lem_1806 _)).2, z, m.aux_sym_9719.2 _ i.2.2, zero_pow m.aux_sym_9719.1.ne', zero_mul, map_zero] at w
    exact zero_ne_one w
  exact ⟨i.1, .mk0 _ n, rfl, fun j => aux_eq_lem_8344 L (t := .mk0 _ n) rfl _ ▸ aux_mem_lem_769 h (a (_, j)), _, i.2.2, aux_eq_lem_8344 L (t := .mk0 _ n) rfl _ ▸ w⟩

end aux_sym_6671.aux_sym_3000.AuxNs2729
