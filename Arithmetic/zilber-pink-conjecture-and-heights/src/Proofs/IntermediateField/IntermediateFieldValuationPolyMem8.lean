import Proofs.IntermediateField.IntermediateFieldMvpolyPolyInjective4
import Proofs.MvPolynomial.MvpolyIdealLocalizationEq8

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412
open Polynomial aux_sym_6671.AuxNs462.T
variable {T : aux_sym_6157} {f : T.R} {g : T.G} {A : Subgroup T.G} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {p : ℕ}

theorem mem_of_alg_hom_complex_lem_3 {c : aux_sym_4014} (h : V.valuation (c : ℂ) < 1) (a : m.A V K) (e : a.1 = algebraMap aux_sym_4014 T.R c) : a ∈ m.aux_sym_251 V K :=
  Ideal.subset_span ⟨c, h, e⟩
theorem coeff_mem_lem_5 (h : f ∈ m.B V A) (j : ℕ) : (T.aux_sym_9676 f).coeff j ∈ m.B V A := by
  refine m.aux_sym_7997.2 ⟨coeff_mem_lem_58 (m.aux_sym_7997.1 h).1 j, ?_⟩
  letI := Polynomial.algebra (m.A V ⊤) T.R
  refine isIntegral_iff_isIntegral_coeff.1 (isIntegral_trans (A := integralClosure (m.A V ⊤)[X] T.R[X]) _
    ((m.aux_sym_7997.1 h).2.map_of_comp_eq (((T.aux_sym_9676 : T.R →+* T.R[X]).comp (m.A V ⊤).subtype).codRestrict _ fun a => ?_) (T.aux_sym_9676 : T.R →+* T.R[X]) rfl)) j
  exact isIntegral_iff_isIntegral_coeff.2 fun n => isIntegral_algebraMap (x := (⟨_, m.coeff_mem_lem_2 a.2 n⟩ : m.A V ⊤))
theorem ideal_iff_lem_11 {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ V) : ∃ y : Ideal (m.B V A), y.IsPrime ∧ ∀ b, b ∈ y ↔ V.valuation (T.ev x b.1) < 1 :=
  aux_decl_415 ((T.ev x : T.R →+* ℂ).comp (m.B V A).subtype) V fun b => m.aux_mem_lem_276 (T.ev x : T.R →+* ℂ) V (m.aux_mem_lem_930 h) (m.aux_sym_7997.1 b.2).2
namespace AuxNs417
variable (u : m.AuxNs417 V w)
include u
theorem int (i : IsIntegral (m.A V ⊤) f) : T.ι f ∈ w := m.aux_mem_lem_276 T.ι w (fun a h => (u ⟨a, h⟩).1) i
theorem aux_sym_303 {a : m.A V ⊤} (h : a ∉ m.aux_sym_251 V ⊤) : w.valuation (T.ι a.1) = 1 := (aux_iff_lem_1376 w (u a).1).2 (mt (u a).2.1 h)
theorem aux_sym_2745 (c : aux_sym_4014) : T.ι (algebraMap aux_sym_4014 T.R c) ∈ w ↔ (c : ℂ) ∈ V := by
  refine ⟨fun h => by_contra fun n => ?_, fun h => (u ⟨_, m.aux_sym_3826 h⟩).1⟩
  have l : V.valuation ((c⁻¹ : aux_sym_4014) : ℂ) < 1 := (aux_sym_236 V).2 (.inr (by simpa using n))
  have := (aux_sym_236 w).1 ((u ⟨_, m.aux_sym_3826 ((V.valuation_le_one_iff _).1 l.le)⟩).2.2 (mem_of_alg_hom_complex_lem_3 l _ rfl))
  rw [← RingHom.comp_apply, map_eq_zero, map_inv₀, inv_inv, inv_eq_zero] at this
  exact this.elim (fun z => n (by simp [z])) fun z => z h
theorem alg_hom_complex_iff_lem_2 (c : aux_sym_4014) : w.valuation (T.ι (algebraMap aux_sym_4014 T.R c)) < 1 ↔ V.valuation (c : ℂ) < 1 := by
  rw [aux_sym_236, aux_sym_236, ← RingHom.comp_apply, map_eq_zero, ← map_inv₀, RingHom.comp_apply, u.aux_sym_2745]; simp
theorem aux_sym_254 (a : g ∈ m.Γ) : m.AuxNs417 V (w.comap (T.ext (T.ρ g).toRingEquiv).toRingHom) := fun b => by
  rw [comap_iff_of_ring_hom_lem_10, ValuationSubring.mem_comap, show (T.ext (T.ρ g).toRingEquiv).toRingHom (T.ι b.1) = T.ι b.1 from
    (aux_eq_lem_9955 _ _).trans (congrArg T.ι (m.aux_mem_lem_2490 b.2 g a))]
  exact u b
theorem aux_sym_5619 (A : Subgroup T.G) : ∃ q : Ideal (m.B V A), q.IsPrime ∧ ∀ b, b ∈ q ↔ w.valuation (T.ι b.1) < 1 :=
  aux_decl_415 (T.ι.comp (m.B V A).subtype) w fun b => u.int (m.aux_sym_7997.1 b.2).2
end AuxNs417

namespace aux_sym_8606
variable (h : m.aux_sym_8606 V K π s p)
include h
theorem aux_decl_22 (a : f ∈ T.aux_sym_35 m.Γ) : ∃ (c : aux_sym_4014) (b : m.A V ⊤), b ∉ m.aux_sym_251 V ⊤ ∧ f = c • b.1 := by
  obtain ⟨S, li, e⟩ := h.aux_sym_2410
  replace e := e ⊤ le_top
  have k : ∀ b ∈ m.A V ⊤, b ∈ Submodule.span aux_sym_4014 S := fun b r => Submodule.span_induction (p := fun b _ => b ∈ Submodule.span aux_sym_4014 S)
    (fun _ => (Submodule.subset_span ·)) (zero_mem _) (fun _ _ _ _ => add_mem) (by
      rintro ⟨_, c, q, rfl⟩ x _ r; exact (Algebra.smul_def c x).subst (motive := (· ∈ _)) (Submodule.smul_mem _ c r)) ((e b).1 r)
  have f1 : f ∈ Submodule.span aux_sym_4014 S := Submodule.span_le.2 (fun b r => k b ((Submonoid.closure_le (S := (m.A V ⊤).toSubmonoid)).2
    (Set.range_subset_iff.2 (m.aux_mem_lem_1810 V)) r)) ((Algebra.adjoin_eq_span aux_sym_4014 _).le ((m.full f).1 a))
  obtain ⟨r, hr⟩ := (LinearIndependent.repr li).exists_extend
  have r1 : ∀ x ∈ Submodule.span aux_sym_4014 S, Finsupp.linearCombination aux_sym_4014 (fun i : S => i.1) (r x) = x := fun x q =>
    (congrArg _ (LinearMap.congr_fun hr ⟨x, by simpa using q⟩)).trans (LinearIndependent.linearCombination_repr li _)
  have r2 : ∀ b ∈ m.A V ⊤, ∀ i, (r b i : ℂ) ∈ V := fun b q => Submodule.span_induction (p := fun b _ => ∀ i, (r b i : ℂ) ∈ V)
    (fun x q i => by
      classical
      rw [show r x = Finsupp.single ⟨x, q⟩ 1 from li ((r1 x (Submodule.subset_span q)).trans (by simp)), Finsupp.single_apply]
      split_ifs; exacts [V.one_mem, V.zero_mem]) (by simp) (fun _ _ _ _ a b i => by simpa using add_mem (a i) (b i)) (by
      rintro ⟨_, c, q, rfl⟩ x _ a i
      rw [Subring.smul_def, smul_eq_mul, ← Algebra.smul_def, map_smul]; exact mul_mem q.1 (a i)) ((e b).1 q)
  have aux_sym_1252 : ∀ b ∈ m.aux_sym_251 V ⊤, ∀ (t : m.A V ⊤) i, V.valuation (r (b.1 * t.1) i : ℂ) < 1 := fun b q => by
    induction q using Submodule.span_induction with
    | mem b q =>
      obtain ⟨c, q, e⟩ := q
      intro t i
      rw [e, ← Algebra.smul_def, map_smul]
      exact (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left zero_le q ((V.valuation_le_one_iff _).2 (r2 _ t.2 i)))
    | zero => simp
    | add a b _ _ i j => exact fun t n => by simpa [add_mul] using Valuation.map_add_lt _ (i t n) (j t n)
    | smul a b _ i => exact fun t n => by simpa [mul_assoc, mul_left_comm] using i (a * t) n
  by_cases z : r f = 0
  · exact ⟨0, 1, (Ideal.ne_top_iff_one _).1 h.aux_sym_9431.ne_top, by rw [← r1 f f1, z, map_zero, zero_smul]⟩
  obtain ⟨i, hi, aux_sym_4537⟩ := (r f).support.exists_max_image (fun i => V.valuation (r f i : ℂ)) (Finsupp.support_nonempty_iff.2 z)
  have n := Finsupp.mem_support_iff.1 hi
  refine ⟨r f i, ⟨(r f i)⁻¹ • f, ?_⟩, fun q => ?_, (smul_inv_smul₀ n f).symm⟩
  · rw [← congrArg ((r f i)⁻¹ • ·) (r1 f f1), Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
    refine sum_mem fun j q => ?_
    rw [smul_smul, Algebra.smul_def]
    refine mul_mem (m.aux_sym_3826 ((V.valuation_le_one_iff _).1 ?_)) ((e _).2 (Submodule.subset_span j.2))
    simpa using inv_mul_le_one_of_le₀ (aux_sym_4537 j q) zero_le
  · simpa [n] using aux_sym_1252 _ q 1 i
theorem aux_sym_3533 : ∃ w, m.AuxNs417 V w := haveI := h.aux_sym_9431; aux_sym_195 (f := T.ι.comp (m.A V ⊤).subtype) (aux_injective_lem_259.comp Subtype.val_injective) (m.aux_sym_251 V ⊤)
theorem aux_sym_3942 (u : m.AuxNs417 V w) (a : f ∈ T.aux_sym_35 m.Γ) : ∃ c : aux_sym_4014, w.valuation (T.ι f) = w.valuation (T.ι (algebraMap aux_sym_4014 T.R c)) ∧
    ((c : ℂ) ∈ V → f ∈ m.A V ⊤) := by
  obtain ⟨c, b, n, rfl⟩ := h.aux_decl_22 a
  rw [Algebra.smul_def]
  exact ⟨c, by rw [map_mul, map_mul, u.aux_sym_303 n, mul_one], fun k => mul_mem (m.aux_sym_3826 k) b.2⟩
theorem aux_sym_208 (u : m.AuxNs417 V w) (a : f ∈ T.aux_sym_35 m.Γ) (i : T.ι f ∈ w) : f ∈ m.A V ⊤ :=
  let ⟨c, e, k⟩ := h.aux_sym_3942 u a; k ((u.aux_sym_2745 c).1 ((w.valuation_le_one_iff _).1 (e ▸ (w.valuation_le_one_iff _).2 i)))
theorem aux_sym_8261 (k : ∀ w, m.AuxNs417 V w → T.ι f ∈ w) : IsIntegral (m.A V ⊤) f := by
  obtain ⟨w, u⟩ := h.aux_sym_3533
  obtain ⟨P, a, b, c⟩ := m.aux_decl_124 f
  exact of_poly_subring_lem _ a (fun n => h.aux_sym_208 u (c n).1 ((c n).2 (w.toSubring.comap T.ι) fun g r =>
    (aux_eq_lem_9955 (T.ρ g).toRingEquiv f).subst (motive := (· ∈ w)) (k _ (u.aux_sym_254 r)))) b
theorem val (u : m.AuxNs417 V w) (y : T.Ω) : ∃ c : aux_sym_4014, w.valuation y = w.valuation (T.ι (algebraMap aux_sym_4014 T.R c)) := by
  let κ := T.ι.comp (algebraMap aux_sym_4014 T.R)
  suffices k : ∀ f, ∃ c, w.valuation (T.ι f) = w.valuation (κ c) by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := T.R) y
    obtain ⟨c, e⟩ := k a
    obtain ⟨d, e'⟩ := k b
    exact ⟨c / d, by rw [map_div₀, e, e', ← map_div₀, ← map_div₀]; rfl⟩
  intro f
  by_cases z : f = 0
  · exact ⟨0, by simp [z]⟩
  obtain ⟨P, a, b, c⟩ := m.aux_decl_124 f
  obtain ⟨i, j, l, n, e⟩ := aux_sym_10228 w (fun i => T.ι (P.coeff i * f ^ i)) (by rw [← map_sum, ← eval_eq_sum_range, b, map_zero])
    ⟨_, Nat.lt_succ_self _, by simpa [a] using fun q => absurd q z⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt l
  obtain ⟨d, e1, -⟩ := h.aux_sym_3942 u (c i).1
  obtain ⟨d', e2, -⟩ := h.aux_sym_3942 u (c (i + (r + 1))).1
  obtain ⟨t, aux_sym_7858⟩ := IsAlgClosed.exists_pow_nat_eq (d / d') r.succ_pos
  have n' := e ▸ (map_ne_zero w.valuation).2 n
  simp only [map_mul, map_pow, e1, e2, add_assoc, pow_add _ i, mul_left_comm _ (_ ^ i), mul_comm _ (_ ^ i)] at e n'
  refine ⟨t, (pow_left_inj₀ zero_le zero_le r.succ_ne_zero).1 ?_⟩
  rw [← map_pow _ (κ t), ← map_pow κ, aux_sym_7858, map_div₀, map_div₀, 
    eq_div_iff (show w.valuation (κ d') ≠ 0 from left_ne_zero_of_mul (right_ne_zero_of_mul n')), mul_comm]
  exact (mul_left_cancel₀ (left_ne_zero_of_mul n') e).symm
theorem aux_decl_367 (le : A ≤ m.Γ) (u : m.AuxNs417 V w) {a b : T.R} (ha : a ∈ T.aux_sym_35 A) (hb : b ∈ T.aux_sym_35 A) (aux_sym_3389 : b ≠ 0)
    (t : T.ι a / T.ι b ∈ w) : ∃ s ∈ m.B V A, ∃ r ∈ m.B V A, w.valuation (T.ι s) = 1 ∧ s * a = r * b := by
  obtain ⟨ι, _, g, ⟨i, e⟩, k⟩ := m.norm (C b * Polynomial.X - C a)
  have ne : ∏ i, (C b * Polynomial.X - C a).map (T.ρ (g i) : T.R →+* T.R) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
    (Polynomial.map_ne_zero_iff (T.ρ (g i)).injective).2 fun z => aux_sym_3389 (by simpa using congrArg (coeff · 1) z)
  have aux_sym_8407 := (map_ne_zero_iff _ aux_injective_lem_259).2 aux_sym_3389
  have aux_sym_638 : (∏ i, (C b * Polynomial.X - C a).map (T.ρ (g i) : T.R →+* T.R)).eval₂ T.ι (T.ι a / T.ι b) = 0 := by
    rw [eval₂_finset_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [e, mul_div_cancel₀ _ aux_sym_8407])]
  generalize ∏ i, (C b * Polynomial.X - C a).map (T.ρ (g i) : T.R →+* T.R) = P at k ne aux_sym_638
  obtain ⟨j, hj, aux_sym_4537⟩ := P.support.exists_max_image (fun n => w.valuation (T.ι (P.coeff n))) (support_nonempty.2 ne)
  obtain ⟨c, e1, -⟩ := h.aux_sym_3942 u (k j)
  have c0 := e1 ▸ (map_ne_zero w.valuation).2 ((map_ne_zero_iff _ aux_injective_lem_259).2 (mem_support_iff.1 hj))
  have v : ∀ n, w.valuation (T.ι (c⁻¹ • P.coeff n)) = (w.valuation (T.ι (algebraMap aux_sym_4014 T.R c)))⁻¹ * w.valuation (T.ι (P.coeff n)) :=
    fun n => by rw [Algebra.smul_def, map_mul, map_mul, ← RingHom.comp_apply, map_inv₀, map_inv₀]; rfl
  obtain ⟨s, s1, s2, aux_sym_7098, aux_sym_9858⟩ := AuxNs462.T.aux_decl_367 w ((m.A V ⊤).map T.ι) (by rintro _ ⟨x, q, rfl⟩; exact (u ⟨x, q⟩).1) t (P.natDegree + 1)
    (fun n => T.ι (c⁻¹ • P.coeff n)) (fun n => ⟨_, h.aux_sym_208 u ((aux_sym_4831 m.Γ).smul_mem (k n) _) ((w.valuation_le_one_iff _).1 (by
      by_cases q : n ∈ P.support
      · rw [v]; exact inv_mul_le_one_of_le₀ (e1 ▸ aux_sym_4537 n q) zero_le
      · simp [notMem_support_iff.1 q])), rfl⟩) (by
      simp only [Algebra.smul_def, map_mul, mul_assoc, ← Finset.mul_sum]; rw [← eval₂_eq_sum_range, aux_sym_638, mul_zero])
    ⟨j, Nat.lt_succ_of_le (le_natDegree_of_mem_supp j hj), by rw [v, e1, inv_mul_cancel₀ c0]⟩
  have key : ∀ y ∈ Subring.closure (insert (T.ι a / T.ι b) ((m.A V ⊤).map T.ι : Set T.Ω)), IsIntegral ((m.A V ⊤).map T.ι) y →
      ∃ r ∈ m.B V A, T.ι r = y := fun y q i => by
    have i' : IsIntegral (m.A V ⊤) y := aux_lem_19363 fun O o => mem_of_alg_hom_lem_6 i O (by rintro ⟨_, x, q, rfl⟩; exact o ⟨x, q⟩)
    obtain ⟨r, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := T.R) i'.tower_top
    refine ⟨r, m.aux_sym_7997.2 ⟨fun g o => aux_injective_lem_259 ((aux_eq_lem_9955 (T.ρ g).toRingEquiv r).symm.trans ((Subring.closure_le
      (t := (T.ext (T.ρ g).toRingEquiv).toRingHom.eqLocus (.id _))).2 ?_ q)), isIntegral_algebraMap_iff.1 i'⟩, rfl⟩
    rintro _ (rfl | ⟨x, q, rfl⟩)
    · exact (map_div₀ _ _ _).trans (congrArg₂ _ ((aux_eq_lem_9955 _ _).trans (congrArg _ (ha g o))) ((aux_eq_lem_9955 _ _).trans (congrArg _ (hb g o))))
    · exact (aux_eq_lem_9955 _ _).trans (congrArg _ (m.aux_mem_lem_2490 q g (le o)))
  obtain ⟨s, aux_sym_4813, rfl⟩ := key s s1 aux_sym_7098
  obtain ⟨r, r1, r2⟩ := key _ (mul_mem s1 (Subring.subset_closure (.inl rfl))) aux_sym_9858
  exact ⟨s, aux_sym_4813, r, r1, s2, aux_injective_lem_259 (by rw [map_mul, map_mul, r2, mul_assoc, div_mul_cancel₀ _ aux_sym_8407])⟩
theorem aux_decl_130 (a : f ∈ T.aux_sym_35 m.Γ) (i : IsIntegral (m.A V ⊤) f) : f ∈ m.A V ⊤ := let ⟨_, u⟩ := h.aux_sym_3533; h.aux_sym_208 u a (u.int i)
theorem den (hp : p.Prime) (f : T.R) : ∃ n : ℕ, IsIntegral (m.A V ⊤) (p ^ n * f) := by
  obtain ⟨P, a, b, c⟩ := m.aux_decl_124 f
  choose N k using fun n => show ∃ N : ℕ, (p : T.R) ^ N * P.coeff n ∈ m.A V ⊤ by
    obtain ⟨d, t, -, e⟩ := h.aux_decl_22 (c n).1
    obtain ⟨N, q⟩ := mem_of_prime_lem_74 V hp h.aux_sym_4978.1 (mem_algebraicClosure_iff.1 d.2)
    exact ⟨N, by simpa [e, Algebra.smul_def, mul_assoc] using mul_mem (m.aux_sym_3826 (c := p ^ N * d) (by simpa using q)) t.2⟩
  refine ⟨∑ n ∈ Finset.range P.natDegree, N n, of_poly_subring_lem _ ((monic_scaleRoots_iff _).2 a) (fun n => ?_) (by
    rw [scaleRoots_eval_mul, b, mul_zero])⟩
  rw [coeff_scaleRoots]
  rcases lt_trichotomy n P.natDegree with l | rfl | l
  · obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 l)).trans
      (Nat.le_mul_of_pos_right (∑ n ∈ Finset.range P.natDegree, N n) (Nat.sub_pos_of_lt l)))
    rw [← pow_mul, e, pow_add, ← mul_assoc, mul_comm (P.coeff n)]
    exact mul_mem (k n) (pow_mem (natCast_mem _ p) r)
  · simp [a]
  · simp [coeff_eq_zero_of_natDegree_lt l]
end aux_sym_8606

end aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412
