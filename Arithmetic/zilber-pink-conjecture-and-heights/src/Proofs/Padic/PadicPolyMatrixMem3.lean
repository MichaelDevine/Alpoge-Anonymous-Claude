import Proofs.Padic.PadicPolyMatrixEq3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.aux_sym_4990
open Matrix Polynomial
open L (aux_sym_10576)
open E (AuxStruct297)
open aux_sym_10278 (aux_sym_9701)

theorem aux_sym_5615 {D D' : AuxStruct54} {i : AuxStruct101 D D'} {c q : ℕ} {s : AuxNs2662 i c q} (τ : aux_sym_5232 s) :
    ∀ l ∈ τ.𝓛, ∀ ρ, (τ.v l).AuxNs399 ρ → aux_sym_9214 (s.L ⊓ i.F) ρ (.refl ℂ) → aux_sym_9214 s.L ρ (.refl ℂ) := by
  intro l m ρ aux_sym_7769 aux_sym_4870 z hz
  obtain ⟨a, a1, a0, -, a2, a3⟩ := (τ.pl l m).2.2.2.2.2.2.2.1
  have k := a3 ρ ((τ.v l).iso ρ aux_sym_7769) (eq_of_matrix_complex_lem_172 s.fl.2.2.1 aux_sym_4870) (eq_of_matrix_complex_lem_172 s.fl.2.2.2.2.1 aux_sym_4870)
    fun x => ⟨fun h => by simpa [Function.comp_def] using aux_lem_7480 ρ.symm h, aux_lem_7480 ρ⟩
  obtain ⟨j, aux_sym_517⟩ := Function.ne_iff.1 a0
  obtain ⟨st, mem⟩ := s.aux_sym_638.1.aux_sym_8744 c a a1 a2
  replace st : star (a j) = -a j := congrFun st j
  replace k : ρ (a j) = a j := congrFun k j
  have aux_sym_10669 : star z ∈ s.L := (s.aux_sym_638.1.pt.2.2.2.2 starRingAut z hz).1
  have re (y) (m : y ∈ s.L) (e : star y = y) : ρ y = y := aux_sym_4870 y ⟨m, s.fl.2.1 y m e⟩
  have h1 := re _ (add_mem hz aux_sym_10669) (by rw [star_add, star_star, add_comm])
  have h2 := re _ (mul_mem (sub_mem hz aux_sym_10669) (mem j)) (by rw [star_mul', st, star_sub, star_star]; ring)
  rw [map_mul, k, mul_left_inj' aux_sym_517, map_sub] at h2
  rw [map_add] at h1
  show ρ z = z
  linear_combination (h1 + h2) / 2

theorem aux_sym_7180 (hE : auxDef_10730) : auxDef_12483 := by
  refine fun c₁ => ⟨3, fun D D' D₁ i c q q₁ s τ b δ w δ₀ aux_sym_3308 hc aux_sym_6707 h_step_46040 co l m β hβ => ?_⟩
  have sp := aux_sym_5615 τ l m
  refine ⟨fun ρ d g => sp ρ d fun z m => g z m.2, ?_⟩
  obtain ⟨nd, a0, -⟩ := τ.pl l m
  generalize τ.v l = v at sp
  have T := τ.aux_sym_5862.ty
  have M := τ.aux_sym_5862.mem
  have K := s.aux_sym_5284.1
  have hε := K.fa.2.2.1
  have q0 := b.aux_sym_10091.2.1
  have pd := s.pd v.toVal (by
    rw [← Nat.cast_mul, ← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (l.2.coprime_iff_not_dvd.2 nd))
  have ev {y} (h : i.e *ᵥ y = y) : s.ε *ᵥ y = y := by rw [← h, mulVec_mulVec, K.fa.2.1]
  have ex : s.ε *ᵥ τ.x = τ.x := M.2.2.2.2.elim (fun h => by
    rw [eq_add_of_sub_eq h]; simp only [mulVec_add, mulVec_sub, mulVec_mulVec, K.fa.2.1, K.mu.2.1]) ev
  obtain ⟨e₁, t⟩ : ∃ e₁, aux_sym_9729 b v e₁ := matrix_eq_zero_of_complex_lem b b.aux_sym_4775.2.2.1 b.rat.2.1
  obtain ⟨e, r, he⟩ := matrix_eq_zero_of_complex_lem b (v := v) (A₀ := i.e * b.J') (by rw [← Matrix.mul_assoc, K.fa.2.1])
    (aux_lem_18471 (fun x y => (s.fl.2.2.1 x y).2) b.rat.2.1)
  replace he := t.iff_of_matrix_lem_34.2 he
  replace r : aux_sym_3505 b v e i.e := r
  have aux_sym_4565 {y₀} (p : s.ε *ᵥ y₀ = y₀) (g : ∀ j, y₀ j ∈ s.L) : ∃ y, aux_sym_5344 b v y = y₀ ∧ e₁ *ᵥ y = y :=
    (aux_decl_938 b p fun ρ d a => funext fun j => sp ρ d (fun z m => a z m.2) _ (g j)).imp fun y h => ⟨h.1, t.aux_iff_lem_1371.2 h.2⟩
  have aux_sym_8374 {y} (h : y ∈ Set.range s.R.z) (j) : y j ∈ s.L := by obtain ⟨k, rfl⟩ := h; exact (s.aux_sym_638.1.pr k).2.2.2.1 j
  obtain ⟨st, hL⟩ := s.aux_sym_638.1.aux_sym_8744 c _ M.1 T.aux_sym_1289.1
  obtain ⟨h, h1, h2⟩ := aux_sym_4565 (ev T.mem.1) hL
  obtain ⟨x, x1, aux_sym_9368⟩ := aux_sym_4565 ex (s.aux_sym_638.1.aux_sym_8744 2 _ M.2.1 T.aux_sym_1289.2.1).2
  obtain ⟨E, aux_sym_10280, E2⟩ := aux_sym_4565 (ev T.mem.2.1) (aux_sym_8374 M.2.2.1)
  obtain ⟨E', aux_sym_5369, aux_sym_4354⟩ := aux_sym_4565 (ev T.mem.2.2.1) (aux_sym_8374 M.2.2.2.1)
  obtain ⟨h', H⟩ := lift b (v := v) (s.L ⊓ i.F) (fun σ => ¬ aux_sym_7508 v i.F σ ∧ aux_sym_7508 v (s.L ⊓ i.F) σ) inf_le_right s.fl.2.2.2.1
    (fun _ _ g => and_congr (aux_iff_lem_70 g).not (aux_iff_lem_70 fun z m => g z m.2)) (fun _ _ d => and_congr (aux_iff_lem_1746 d).not (aux_iff_lem_1746 d))
    (fun _ => And.right) (ev T.mem.1) fun ρ d a => funext fun j => sp ρ d a _ (hL j)
  have j' : aux_sym_8668 b v h' τ.h (s.L ⊓ i.F) := fun σ => (em _).symm.imp (H σ).2 fun a =>
    a.2.imp fun ρ p => ⟨p.1, p.2, (H σ).1 a ρ p.1 p.2⟩
  have j : aux_sym_8668 b v h τ.h (s.L ⊓ i.F) := h1 ▸ t.aux_sym_4629 h2 inf_le_right
  have Y := t.aux_decl_309 hε (c' := c₁) (h := h) (x := x) (E := E) (E' := E') (by rwa [h1, x1, aux_sym_10280, aux_sym_5369]) (by omega) r K.fa.2.1 he h2 aux_sym_9368 E2 aux_sym_4354
  obtain ⟨t₀, t1, t2, aux_sym_9222⟩ := tor Y.aux_sym_1289.2.1 (pow_ne_zero (τ.a l) (Nat.cast_ne_zero.2 l.2.ne_zero : ((l.1 : ℕ) : ℚ_[l]) ≠ 0))
  have l1 : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.pos
  have aux_sym_8407 : (1 : ℝ) ≤ l.1 ^ q₁.factorization l := one_le_pow₀ l1
  have aux_sym_5404 {z : ℝ} (h : z ≤ l.1 ^ q₁.factorization l * (l.1 ^ q₁.factorization l * l.1 ^ q₁.factorization l)) : z ≤ l.1 ^ β := by
    rw [← pow_add, ← pow_add] at h; exact h.trans (pow_le_pow_right₀ l1 (by omega))
  have aux_sym_9084 : (v.ν q)⁻¹ ≤ l.1 ^ q₁.factorization l := by
    rw [← map_natCast v.κ, v.nm, ← aux_sym_8639 q0, ← Int.cast_natCast q]
    exact (aux_sym_10707 (Int.natCast_dvd_natCast.2 ((mul_assoc q _ _ ▸ dvd_mul_right q _).trans aux_sym_3308)) q0).2
  have aux_sym_1120 {a c'} (p : a ∈ aux_sym_13 i.𝔱) (z : aux_sym_9732 D.L c' a) : AuxNs34 v.toVal (l.1 ^ q₁.factorization l * l.1 ^ q₁.factorization l) a := fun k =>
    (aux_lem_1771 s.R pd.ok.1 pd.aux_sym_2926.2.2.1 p z k).trans (mul_self_le_mul_self (inv_nonneg.2 (v.ν.nonneg _)) aux_sym_9084)
  have aux_sym_6023 : aux_sym_8736 v.toVal (l.1 ^ q₁.factorization l) b.J' := of_matrix_ring_hom_lem_6 v q0 b.rat.2.2.2.1 (.refl ℂ)
  have h_step_19138 := t.iff_of_matrix_lem_34.2 t.2
  have aux_sym_6028 : aux_sym_8265 l δ ∈ G D₁.L ℚ_[l] := aux_sym_5801 _ h_step_46040.1
  have aux_sym_10449 : aux_sym_8265 l w ∈ G D₁.L ℚ_[l] := aux_sym_5801 _ aux_sym_6707.1
  have u0 : s.u ≠ 0 := left_ne_zero_of_mul_eq_one s.un.2.1
  obtain ⟨P, hP⟩ := aux_decl_478 T.aux_sym_1289.1 co (aux_lem_1323 u0 s.un.2.2.2) Int.cast
  obtain ⟨Q, hQ⟩ := aux_decl_478 T.aux_sym_1289.1 (fun _ _ => aux_iff_lem_1775.1) Int.cast_injective.injOn (s.u ^ ·)
  have fx' {y} (p : aux_sym_8668 b v y τ.h (s.L ⊓ i.F)) {k} (g : k ∈ G D₁.L ℚ_[l]) (c : k ∈ aux_decl_411 {(aux_sym_8265 l δ).1}) : k ∈ aux_decl_371 y :=
    aux_iff_lem_665.2 (p.aux_sym_35 T.mem.2.2.2.2.1 (fun x y => ⟨mul_mem (hL x) (hL y), s.fl.2.1 _ (mul_mem (hL x) (hL y)) (by
      rw [star_mul', show star (τ.h x) = -τ.h x from congrFun st x, show star (τ.h y) = -τ.h y from congrFun st y, neg_mul_neg])⟩) h_step_46040
      (aux_decl_456 T.aux_sym_1289.1 fun i _ y m => (hP i y m).trans (aux_iff_lem_1775.1 m).symm) g (aux_iff_lem_1168.1 c))
  refine ⟨t₀, ⟨e₁, e, h, h', x, E, E', t₀, ⟨⟨by have := pd.ok.1.1; omega, ?_⟩, a0⟩, ⟨Y, j'.aux_sym_1289 hε (aux_lem_25887 T.aux_sym_1289.1 (by omega))⟩,
    ⟨fun y p k => aux_sym_5404 ?_, fun x y => aux_sym_5404 (t.aux_decl_389 he (by positivity) ?_ x y), fun x y => aux_sym_5404 (t.aux_decl_389 h_step_19138 (by positivity) ?_ x y), ?_⟩,
    ⟨t.aux_decl_458 hε, h_step_19138, he, aux_sym_9368, (t.aux_eq_lem_5137 (y := 0) (((H (.refl ℂ)).2 fun a => a.1 ⟨_, complex_lem_135, aux_lem_13693⟩).trans aux_eq_zero_lem_1912.symm)).trans (mulVec_zero _)⟩,
    ⟨⟨t1, aux_iff_lem_396.2 ?_⟩, fun _ => rfl, fun i y p => by rw [t2 i y p, _root_.zpow_mul, zpow_natCast]⟩,
    aux_sym_10449, t.aux_eq_lem_6057 (by rw [← mul_assoc, (aux_iff_lem_718.1 aux_sym_10449).2 _ (t.aux_decl_458 hε), mul_assoc, he]) he ((aux_lem_20740 aux_sym_6707).mul r) r K.ww.2.1, fun k g =>
      ⟨fun o f => aux_iff_lem_1168.2 (t.eq_of_poly_complex_lem hε h_step_46040 (P := Q) (h1 ▸ aux_decl_456 T.aux_sym_1289.1 fun i _ y m => (hQ i y m).trans (co i y m).symm) g o (aux_iff_lem_665.1 f)),
        fun c => ⟨fx' j g c, fx' j' g c⟩, fun _ c => ?_⟩⟩, rfl, ⟨t.1, r, h1, x1⟩, fun σ n =>
    ⟨t.2 σ n, fun a => (H σ).1 ⟨n, _, complex_lem_135, fun z m => a z m.1⟩ _ complex_lem_135 fun z m => a z m.1, j' σ⟩⟩
  · obtain ⟨p, p'⟩ := aux_sym_10707 (l := l) (a := (2 * c₁).factorial * (aux_sym_9261 D₁.L ℤ).det) (Int.natAbs_dvd_natAbs.1 (by
      rw [Int.natAbs_mul]; exact (mul_assoc q _ _ ▸ dvd_mul_left _ q).trans aux_sym_3308)) q0
    rw [aux_sym_8639 q0] at p'
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_det] at p p'
    exact (inv_le_iff_one_le_mul₀ p).1 (p'.trans (pow_le_pow_right₀ l1 (by omega)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at p
    rcases p with rfl | rfl | rfl
    exacts [j.aux_sym_326 (by positivity) (aux_sym_1120 M.1 T.aux_sym_1289.1) k, j'.aux_sym_326 (by positivity) (aux_sym_1120 M.1 T.aux_sym_1289.1) k,
      (t.aux_sym_4629 aux_sym_9368 le_rfl).aux_sym_326 (by positivity) (x1 ▸ aux_sym_1120 M.2.1 T.aux_sym_1289.2.1) k]
  · rw [r]; exact aux_sym_8736.mul (fun x y => (pd.aux_sym_2926.1 x y).trans aux_sym_9084) aux_sym_6023 (by positivity) (by positivity)
  · rw [t.1]; exact fun x y => (aux_sym_6023 x y).trans (le_mul_of_one_le_left (by positivity) aux_sym_8407)
  · rw [inv_mul_cancel]
    exact ⟨fun x y => (aux_lem_25994 x y).trans (one_le_pow₀ l1), fun x y => (aux_lem_25994 x y).trans (one_le_pow₀ l1)⟩
  · rintro _ (rfl | rfl) <;> apply aux_sym_9222
    · rw [(aux_iff_lem_718.1 aux_sym_6028).1, t.aux_sym_35 hε aux_sym_6028 (aux_lem_20740 h_step_46040) aux_sym_9368 (by rw [x1, co 0 _ T.aux_sym_1289.2.2.1, zpow_zero, one_smul])]
    · rw [(aux_iff_lem_718.1 aux_sym_10449).1, t.aux_sym_35 hε aux_sym_10449 (aux_lem_20740 aux_sym_6707) aux_sym_9368 (by rw [x1, aux_iff_lem_665.1 (K.ww.2.2.1 _ M.2.1)])]
  · obtain ⟨k₀, g₀, a1, a2⟩ := (hE _ _ _ _ _ b hε).2.2 (.refl ℂ) _ (aux_sym_5801 v.κ g)
    replace a1 : aux_sym_3505 b v k.1 k₀.1 := a1
    have := (K.ww.2.2.2.2.2.2.2 k₀ g₀).2 _ T.mem.2.2.2.2.1 T.mem.1 ⟨aux_iff_lem_1168.2 (aux_eq_lem_6383 ((aux_iff_lem_718.1 g₀).2 _ hε)
      ((aux_iff_lem_718.1 K.ww.1).2 _ hε) a2 (.inr (((aux_lem_20740 aux_sym_6707).mul a1).aux_sym_3790 (aux_iff_lem_1168.1 c.1 ▸ a1.mul (aux_lem_20740 aux_sym_6707))))),
      aux_iff_lem_665.2 (by rw [← h1, ← a1.aux_sym_317, aux_iff_lem_665.1 c.2])⟩
    exact aux_iff_lem_1168.2 (t.aux_eq_lem_6057 (by rw [← mul_assoc, he]) (by rw [← mul_assoc, (aux_iff_lem_718.1 g).2 _ (t.aux_decl_458 hε), mul_assoc, he]) (r.mul a1)
      (a1.mul r) (aux_iff_lem_1168.1 this))
end aux_sym_6671.aux_sym_6929.aux_sym_4990
