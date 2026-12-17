import Proofs.IntermediateField.IntermediateFieldValuationMvpoly14

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_3096
open Polynomial

theorem norm_le_of_complex_lem_187 {x : ℂ} {c : ℕ → ℂ} {n : ℕ} {B R : ℝ} (hB : 1 ≤ B) (hR : 1 ≤ R)
    (h : ∑ k ∈ Finset.range n, c k * x ^ k + x ^ n = 0) (hc : ∀ k < n, ‖c k‖ ≤ B * R ^ (n - k)) : ‖x‖ ≤ n * B * R := by
  by_contra hn
  rw [not_le] at hn
  obtain rfl | ⟨m, rfl⟩ := n.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ m, n = m + 1)
  · simp at h
  have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) * B := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos m) hB
  have h2 : R ≤ ‖x‖ := (le_mul_of_one_le_left (by linarith) h1).trans hn.le
  have h3 : ‖x‖ ^ (m + 1) ≤ (m + 1 : ℕ) * (B * R * ‖x‖ ^ m) := by
    rw [← norm_pow, ← neg_eq_of_add_eq_zero_right h, norm_neg, ← nsmul_eq_mul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k hk => ?_).trans_eq (by rw [Finset.card_range]))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    have := hc k (by omega)
    rw [show k + j + 1 - k = j + 1 by omega] at this
    rw [norm_mul, norm_pow]
    calc _ ≤ B * R ^ (j + 1) * ‖x‖ ^ k := by gcongr
      _ = B * R * (R ^ j * ‖x‖ ^ k) := by ring
      _ ≤ B * R * (‖x‖ ^ j * ‖x‖ ^ k) := by gcongr
      _ = _ := by ring
  have h4 : 0 < ‖x‖ ^ m := pow_pos (by linarith) m
  rw [pow_succ] at h3
  nlinarith

variable {σ L : Type} [Field L] {T : σ → L}

theorem aux_sym_4240.aux_sym_256 {D : ℕ} {B : ℝ} (h : 0 ≤ B) : aux_sym_4240 T 0 D B :=
  ⟨zero_mem _, fun φ ρ h1 _ => by rw [aux_sym_290, norm_zero]; positivity⟩

theorem card_coeff_of_multiset_lem_2 (t : L) {D : ℕ} {B : ℝ} (hB : 1 ≤ B) (s : Multiset L) (h : ∀ r ∈ s, aux_sym_4240 T (t * r) D B) (k : ℕ) :
    aux_sym_4240 T (t ^ (s.card - k) * (s.map fun r => X - C r).prod.coeff k) ((s.card - k) * D) ((2 * B) ^ s.card) := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simpa using aux_sym_4240.aux_sym_62
    | succ k => simpa [coeff_one] using aux_sym_4240.aux_sym_256 (T := T) (D := 0) zero_le_one
  | cons r s ih =>
    have ih := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have hr := h r (Multiset.mem_cons_self _ _)
    have p0 : 0 < (2 * B) ^ s.card := by positivity
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comm (X - C r), pow_succ (2 * B)]
    cases k with
    | zero =>
      have := ((ih 0).mul hr).aux_sym_191.mono (D' := (s.card + 1 - 0) * D) (B' := (2 * B) ^ s.card * (2 * B))
        (le_of_eq (by simp [Nat.succ_mul])) (by nlinarith)
      convert this using 1
      simp; ring
    | succ k =>
      rw [coeff_mul_X_sub_C, Nat.add_sub_add_right]
      by_cases hk : k + 1 ≤ s.card
      · have e : s.card - k = s.card - (k + 1) + 1 := by omega
        have := ((ih k).aux_sym_60 (((ih (k + 1)).mul hr).mono (le_of_eq (by rw [e, Nat.succ_mul])) le_rfl)).mono le_rfl
          (B' := (2 * B) ^ s.card * (2 * B)) (by nlinarith)
        convert this using 1
        rw [e]; ring
      · rw [coeff_eq_zero_of_natDegree_lt (n := k + 1) (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega),
          zero_mul, sub_zero]
        exact (ih k).mono le_rfl (by nlinarith)

theorem poly_of_coeff_eval_lem {a : L} {D : ℕ} {B : ℝ} (hB : 1 ≤ B) {p : L[X]} (hp : p.Monic) (h0 : p.eval a = 0)
    (h : ∀ k < p.natDegree, aux_sym_4240 T (p.coeff k) ((p.natDegree - k) * D) B) : aux_sym_4240 T a D (p.natDegree * B) := by
  have ha : a ∈ aux_decl_700 T := mem_of_poly_coeff_lem_13 hp (fun k => by
    rcases lt_trichotomy k p.natDegree with l | rfl | l
    · exact (h k l).1
    · rw [hp.coeff_natDegree]; exact one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt l]; exact zero_mem _) h0
  refine ⟨ha, fun φ ρ h1 h2 => norm_le_of_complex_lem_187 (c := fun k => val φ (p.coeff k)) hB (one_le_pow₀ h1) ?_ fun k hk => ?_⟩
  · have m : ∀ k ∈ Finset.range p.natDegree, p.coeff k * a ^ k ∈ aux_sym_4464 T := fun k hk =>
      mul_mem (h k (Finset.mem_range.1 hk)).aux_sym_6480 (pow_mem (aux_mem_lem_2043 ha) k)
    have := congrArg (val φ) h0
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul, aux_sym_290,
      aux_lem_530 φ (sum_mem m) (pow_mem (aux_mem_lem_2043 ha) _), sum_lem_4 φ _ m, aux_lem_531 φ (aux_mem_lem_2043 ha)] at this
    rw [← this]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by
      rw [aux_lem_585 φ (h k (Finset.mem_range.1 hk)).aux_sym_6480 (pow_mem (aux_mem_lem_2043 ha) k), aux_lem_531 φ (aux_mem_lem_2043 ha)]
  · rw [← pow_mul, mul_comm D]; exact (h k hk).2 φ ρ h1 h2

variable [Fintype σ] [CharZero L] [IsAlgClosed L]

theorem of_mvpoly_lem_237 (h0 : auxDef_6) (hT : IsTranscendenceBasis ℚ T) {f : MvPolynomial σ ℤ} {D : ℕ} {B : ℝ}
    (h : aux_sym_4240 T (aux_sym_1037 T f) D B) : aux_sym_4958 f D B := fun t ρ h1 h2 => by
  obtain ⟨φ, hφ⟩ := (h0 σ L T hT ℂ).1 t
  have := h.2 φ ρ h1 fun i => hφ i ▸ h2 i
  rw [aeval_eq_of_mvpoly_lem_140, aux_sym_10227 φ (aux_sym_1568 T)] at this
  simpa only [hφ] using this

theorem poly_alg_hom_eq_lem_16 {K : Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L] (a : L) : ∃ s : Multiset L,
    s.card = (minpoly K a).natDegree ∧ (minpoly K a).map (algebraMap K L) = (s.map fun r => X - C r).prod ∧
      ∀ r ∈ s, ∃ g : L ≃ₐ[K] L, g a = r := by
  have := aux_lem_24799 (K := K) (L := L)
  have hi : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have hm := (minpoly.monic hi).map (algebraMap K L)
  refine ⟨_, by rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map],
    (IsAlgClosed.splits _).eq_prod_roots_of_monic hm, fun r hr => minpoly.exists_algEquiv_of_root' hi.isAlgebraic ?_⟩
  rw [← eval_map_algebraMap]; exact (mem_roots hm.ne_zero).1 hr

theorem aux_lem_484 (h0 : auxDef_6) (hT : IsTranscendenceBasis ℚ T) {a : L} (ha : a ∈ aux_decl_700 T) :
    ∃ p : (MvPolynomial σ ℤ)[X], p.Monic ∧ p.natDegree = aux_sym_377 T a ∧
    p.map (aux_sym_1037 T) = (minpoly (AuxNs187 T) a).map (algebraMap (AuxNs187 T) L) ∧ ∀ (t : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ), 1 ≤ B →
      aux_sym_4240 T (aux_sym_1037 T t * a) D B → ∀ k, aux_sym_4958 (t ^ (aux_sym_377 T a - k) * p.coeff k) ((aux_sym_377 T a - k) * D) ((2 * B) ^ aux_sym_377 T a) := by
  have := hT.isAlgebraic_field
  have hF := aux_lem_1971 hT.1
  obtain ⟨p, e, hd, hm⟩ := lifts_and_natDegree_eq_and_monic (f := aux_sym_1037 T) ((lifts_iff_coeff_lifts _).2 fun k => by
    rw [coeff_map]
    exact hF.aux_lem_10440 (aux_iff_lem_1957.1 (aux_lem_381 (aux_decl_700 T) (fun g => mem_of_ring_hom_lem_37 (g : L →+* L) (eq_of_alg_hom_lem_170 g) ha) k)))
    ((minpoly.monic (Algebra.IsIntegral.isIntegral (R := AuxNs187 T) a)).map (algebraMap (AuxNs187 T) L))
  refine ⟨p, hm, by rw [hd, natDegree_map]; rfl, e, fun t D B hB h k => of_mvpoly_lem_237 h0 hT ?_⟩
  obtain ⟨s, s1, s2, aux_sym_7098⟩ := poly_alg_hom_eq_lem_16 (K := AuxNs187 T) a
  rw [map_mul, map_pow, ← coeff_map, e, s2, aux_sym_377, ← s1]
  refine card_coeff_of_multiset_lem_2 _ hB s (fun r hr => ?_) k
  obtain ⟨g, rfl⟩ := aux_sym_7098 r hr
  have := h.aux_decl_416 g
  rwa [map_mul, hF.aux_decl_416] at this

theorem aux_lem_21896 (h0 : auxDef_6) : aux_sym_5587 := by
  intro σ L _ _ _ _ T hT a ha
  obtain ⟨p, h1, h2, h3, h4⟩ := aux_lem_484 h0 hT ha
  exact ⟨p, h1, h2, h3, fun D B hB h k => by simpa using h4 1 D B hB (by simpa using h) k⟩

theorem aux_lem_1576 (h0 : auxDef_6) (aux_sym_838 : aux_sym_7320) : aux_sym_9345 := by
  intro σ L _ _ _ _ T hT a D B hB
  refine ⟨fun hK h => ?_, fun p hp e h => poly_of_coeff_eval_lem hB hp e h, fun i m ha h => ?_⟩
  · obtain ⟨f, hf⟩ := (aux_lem_1971 hT.1).aux_lem_10440 (b := ⟨a, hK⟩) (aux_iff_lem_1957.1 h.1)
    exact ⟨f, hf, of_mvpoly_lem_237 h0 hT (hf ▸ h)⟩
  · obtain ⟨p, h1, h2, h3, h4⟩ := aux_lem_484 h0 hT ha
    have hd : (p.map (aux_sym_1037 T)).natDegree = aux_sym_377 T a := (h1.natDegree_map _).trans h2
    have := poly_of_coeff_eval_lem (T := T) (a := a) (D := D) (B := (2 * B) ^ aux_sym_377 T a) (one_le_pow₀ (by linarith)) (h1.map (aux_sym_1037 T))
      (by rw [h3, eval_map_algebraMap, minpoly.aeval]) fun k _ => by
        have := h4 (MvPolynomial.X i ^ m) D B hB (by simpa using h) k
        rw [← pow_mul] at this
        rw [hd, coeff_map]
        exact aux_sym_4240.aux_decl_80 ((aux_sym_838 σ _ _ _ i).2.1 _ this)
    rwa [hd] at this

end aux_sym_9078.aux_sym_3096
