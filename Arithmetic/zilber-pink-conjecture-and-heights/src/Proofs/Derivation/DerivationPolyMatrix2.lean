import Proofs.Derivation.DerivationMvpolyPolyEq44

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.AuxNs64.P
open aux_sym_6671.aux_sym_4702 Matrix Polynomial
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext

variable {T : aux_sym_6157} {m m' : T.aux_sym_6412} {V : ValuationSubring ℂ} {p j l : ℕ} {κ κ' : Type} [Field κ] [Field κ'] {r : m.A V ⊤ →+* κ}
  {r' : m'.A V ⊤ →+* κ'} {y y' : κ}
theorem aux_lem_15369 {a : m.A V ⊤} (h : T.aux_sym_235 j a.1) : aux_sym_9604 r j (r a) := ⟨0, a, 1, (zero_add j).symm ▸ h, fun s x => by simp, by simp, by simp⟩
theorem aux_lem_29117 (h : aux_sym_9604 r j y) (h' : aux_sym_9604 r l y') : aux_sym_9604 r (j + l) (y * y') := by
  obtain ⟨⟨d, a, b, a1, a2, a3, aux_sym_6438⟩, d', a', b', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := h, h'
  exact ⟨d + d', a * a', b * b', add_add_add_comm d j d' l ▸ aux_lem_10103 a1 aux_sym_8407, aux_lem_10103 a2 aux_sym_6691, by simp [a3, aux_sym_5404], by
    rw [map_mul, map_mul, ← aux_sym_6438, ← aux_sym_9087]; ring⟩
theorem aux_lem_30745 (h : aux_sym_9604 r j y) (h' : aux_sym_9604 r j y') : aux_sym_9604 r j (y + y') := by
  obtain ⟨⟨d, a, b, a1, a2, a3, aux_sym_6438⟩, d', a', b', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := h, h'
  exact ⟨d + d', a * b' + b * a', b * b', fun s x => by
    simp only [Subring.coe_add, Subring.coe_mul, map_add, map_mul, a1 s x, a2 s x, aux_sym_8407 s x, aux_sym_6691 s x]; ring, aux_lem_10103 a2 aux_sym_6691,
    by simp [a3, aux_sym_5404], by simp only [map_add, map_mul, ← aux_sym_6438, ← aux_sym_9087]; ring⟩
theorem aux_lem_16009 (n : ℤ) : aux_sym_9604 r 0 n := map_intCast r n ▸ aux_lem_15369 fun s x => by simp
theorem aux_lem_31822 (h : aux_sym_9604 r (l + j) y) (h' : aux_sym_9604 r l y') : aux_sym_9604 r j (y / y') := by
  obtain rfl | z := eq_or_ne y' 0
  · rw [div_zero, ← map_zero r]
    exact aux_lem_15369 fun s x => by simp
  obtain ⟨⟨d, a, b, a1, a2, a3, aux_sym_6438⟩, d', a', b', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := h, h'
  exact ⟨d + (d' + l), a * b', b * a', (show d + (l + j) + d' = d + (d' + l) + j by ring) ▸ aux_lem_10103 a1 aux_sym_6691, aux_lem_10103 a2 aux_sym_8407,
    by simp [a3, ← aux_sym_9087, aux_sym_5404, z], by rw [map_mul, map_mul, ← aux_sym_6438, ← aux_sym_9087]; field_simp⟩
theorem aux_lem_4457 (h : aux_sym_9604 r j y) (n : ℕ) : aux_sym_9604 r (j * n) (y ^ n) :=
  n.rec (by simpa using aux_lem_16009 1) fun n ih => by rw [pow_succ]; exact aux_lem_29117 ih h
theorem det_of_matrix_lem_22 {n : ℕ} {A : Matrix (Fin n) (Fin n) κ} (h : ∀ i j, aux_sym_9604 r 0 (A i j)) : aux_sym_9604 r 0 A.det := by
  rw [det_apply']
  exact Finset.sum_induction _ _ (fun _ _ => aux_lem_30745) (by simpa using aux_lem_16009 0) fun σ _ => aux_lem_29117 (aux_lem_16009 _)
    (Finset.prod_induction _ (aux_sym_9604 r 0) (fun _ _ => aux_lem_29117) (by simpa using aux_lem_16009 1) fun i _ => h _ _)

theorem aux_lem_14219 {f g : T.R} (h : T.aux_sym_235 (l + j) (f * g)) (h' : T.aux_sym_235 l g) (z : g ≠ 0) : T.aux_sym_235 j f := fun s x => by
  have : T.aux_sym_9676 f = monomial j f := mul_right_cancel₀ (b := monomial l g) (by simpa) (by
    rw [monomial_mul_monomial, add_comm, ← aux_eq_lem_15515 h, ← aux_eq_lem_15515 h', map_mul])
  exact (ring_hom_complex_eq_lem_5 f x s).symm.trans (by rw [this, eval₂_monomial, mul_comm]; rfl)
theorem aux_lem_23440 (I : aux_sym_6119 m) : T.aux_sym_235 (T.k * (T.n + 1) + 1) (m.J I) := by
  choose t ht using fun b : Fin T.n => (T.aux_sym_1453 _).2 ⟨1, _, _, m.aux_sym_7014 (I b.succ), m.aux_sym_7014 (I 0), rfl⟩
  have e := m.jac I t ht
  rw [aux_sym_10069] at e
  obtain ⟨d, f, g, f1, g1, q⟩ := (T.aux_sym_1453 _).1 ⟨T.h * (of fun a b => T.d a (t b)).det ^ T.k, rfl⟩
  rw [q] at e
  obtain rfl | z := eq_or_ne g 0
  · rw [show m.J I = 0 by simpa using e]
    exact fun s x => by simp
  refine aux_lem_14219 ?_ g1 z
  rw [aux_injective_lem_259 (a₁ := m.J I * g) (a₂ := f * (m.z (I 0) ^ (T.k * (T.n + 1)) * T.ν)) (by
    have : T.ι g ≠ 0 := by simpa using z
    simp only [map_mul, map_pow, e]
    field_simp)]
  simpa using aux_lem_10103 f1 (aux_lem_10103 (aux_lem_17953 (m.aux_sym_7014 (I 0)) _) T.aux_sym_5277.2)
theorem aux_lem_22283 (c : m.κ →₀ ℕ) (I : aux_sym_6119 m) : T.aux_sym_235 (c.degree + (1 + (T.k * (T.n + 1) + 1))) (aux_sym_260 m c I) :=
  aux_lem_10103 (m.aux_lem_1806 c) (aux_lem_10103 (m.aux_sym_7014 _) (aux_lem_23440 I))
theorem aux_eq_lem_11871 (i : m.κ) : aux_decl_234 r (aux_sym_5491 m V i) = monomial 1 (r (aux_sym_5491 m V i)) := aux_eq_lem_3145 (m.aux_sym_7014 i)

theorem lam (R : aux_sym_6687 r) : ∃ Λ : κ →+* RatFunc κ, (∀ a, Λ (r a) = algebraMap _ _ (aux_decl_234 r a)) ∧
    ∀ j y, aux_sym_9604 r j y ↔ Λ y = RatFunc.C y * RatFunc.X ^ j := by
  have i := IsFractionRing.injective κ[X] (RatFunc κ)
  obtain ⟨Λ, h⟩ := aux_sym_4696 R ((algebraMap κ[X] (RatFunc κ)).comp (aux_decl_234 r)) fun a => ((map_eq_zero_iff _ i).trans
    ⟨fun z => by rw [← eval_eq_lem_129, z, eval_zero], fun z => (aux_eq_lem_973 R (z.trans (map_zero r).symm)).trans (map_zero _)⟩).trans (R.1 a)
  refine ⟨Λ, h, fun j y => ?_⟩
  obtain ⟨a, a', z, q⟩ := aux_sym_4111 R y
  rw [← mul_left_inj' ((_root_.map_ne_zero Λ).2 z), ← map_mul, q, h, h, ← RatFunc.algebraMap_monomial, RingHom.comp_apply,
    RingHom.comp_apply, ← map_mul, i.eq_iff]
  exact ⟨fun d => (aux_iff_lem_1636 R).1 d a a' q, aux_lem_32882 R z q⟩
theorem of_ring_hom_lem_117 (R : aux_sym_6687 r) {χ : κ' →+* κ} {N : ℕ} (g : aux_sym_1905 r r' χ N) {y : κ'} (h : aux_sym_9604 r' j y) : aux_sym_9604 r j (χ y) := by
  obtain ⟨Λ, -, k⟩ := lam R
  have e : ∀ j (a : m'.A V ⊤), T.aux_sym_235 j a.1 → aux_sym_9604 r j (χ (r' a)) := fun j a h => (k _ _).2 ((eq_of_ring_hom_lem_70 (f := (Λ.comp χ).comp r')
    (g := (eval₂RingHom (RatFunc.C.comp χ) RatFunc.X).comp (aux_decl_234 r')) (fun a c => by
      obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩
      simpa [aux_eq_lem_3145 (aux_sym_6204 c), aux_sym_6691] using (k _ _).1 (aux_lem_15369 (aux_sym_6204 aux_sym_8407)))
    (fun i => by simpa [aux_eq_lem_11871] using (k _ _).1 (g.1 i)) a).trans (by simp [aux_eq_lem_3145 h]))
  obtain ⟨d, a, b, a1, a2, a3, aux_sym_6438⟩ := h
  rw [eq_div_of_mul_eq a3 aux_sym_6438, map_div₀]
  exact aux_lem_31822 (e _ a a1) (e _ b a2)
theorem aux_decl_721 {L : Type} [Field L] (χ : κ →+* L) (t : L) {O : Subring L} (c : ∀ a, a.1 ∈ T.aux_sym_2745 V ⊤ → χ (r a) ∈ O)
    (z : ∀ i, χ (r (aux_sym_5491 m V i)) * t ∈ O) (a : m.A V ⊤) : (aux_decl_234 r a).eval₂ χ t ∈ O := by
  obtain ⟨b, h, e⟩ := m.aux_sym_4136 (S := (O.comap ((eval₂RingHom χ t).comp (aux_decl_234 r))).map (m.A V ⊤).subtype)
    (fun b k => ⟨⟨_, m.aux_sym_3826 k⟩, by simpa [aux_eq_lem_3145 (a := ⟨_, m.aux_sym_3826 k⟩) (alg_hom_lem_50 b)] using c _ ⟨b, ⟨k, trivial⟩, rfl⟩, rfl⟩)
    (fun i => ⟨aux_sym_5491 m V i, by simpa [aux_eq_lem_11871] using z i, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ h
theorem aux_sym_3204 (G : AuxStruct77 m V p) (cp : m.auxDef_5809 V) {L : Type} [Field L] (χ : κ →+* L) (t : L) {O : ValuationSubring L}
    (c : ∀ a, a.1 ∈ T.aux_sym_2745 V ⊤ → χ (r a) ∈ O) (z : ∀ i, χ (r (aux_sym_5491 m V i)) * t ∈ O) (i : m.κ) (u : O.valuation (χ (r (aux_sym_5491 m V i)) * t) = 1) :
    ∃ c ∈ m.χ, ∃ I, O.valuation ((aux_decl_234 r ⟨_, aux_mem_lem_1971 G c I⟩).eval₂ χ t) = 1 ∧
      O.valuation (χ (r ⟨_, aux_mem_lem_31 G I⟩) * t ^ (T.k * (T.n + 1) + 1)) = 1 := by
  have s := aux_decl_721 (O := O.toSubring) χ t c z
  have h := aux_sym_7565 G ((eval₂RingHom χ t).comp (aux_decl_234 r)) s
  obtain ⟨c₀, hc, k⟩ := h.2 i cp (by simpa [aux_eq_lem_11871] using u)
  obtain ⟨I, k⟩ := h.1 c₀ hc k
  have := (aux_lem_3202 (s (⟨_, m.aux_mem_lem_1651 V c₀⟩ * aux_sym_5491 m V (I 0))) (s ⟨_, aux_mem_lem_31 G I⟩) (by
    rw [← eval₂_mul, ← map_mul, mul_assoc]; exact k)).2
  rw [aux_eq_lem_3145 (a := ⟨_, aux_mem_lem_31 G I⟩) (aux_lem_23440 I), eval₂_monomial] at this
  exact ⟨c₀, hc, I, k, this⟩
theorem aux_lem_7318 (G : AuxStruct77 m V p) (R : aux_sym_6687 r) : ∃ c ∈ m.χ, ∃ I, r ⟨_, aux_mem_lem_1971 G c I⟩ ≠ 0 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨w, u⟩ := g.aux_sym_3533
  obtain ⟨c, hc, I, k⟩ := aux_eq_lem_3607 G u
  exact ⟨c, hc, I, fun z => ((u _).2.2 ((R.1 _).1 z)).ne k⟩
theorem aux_eq_lem_3719 (G : AuxStruct77 m V p) (c) (I : aux_sym_6119 m) : r ⟨_, aux_mem_lem_1971 G c I⟩ = r ⟨_, m.aux_mem_lem_1651 V c⟩ * (r (aux_sym_5491 m V (I 0)) * r ⟨_, aux_mem_lem_31 G I⟩) := by
  rw [← map_mul, ← map_mul]; rfl

variable {c : m.κ →₀ ℕ} {I : aux_sym_6119 m} {D : Fin (T.n + 1) → Derivation ℤ κ κ} (d : aux_sym_10287 p r c I D)
include d
theorem aux_sym_1457 {L : Type} [Field L] (χ : κ →+* L) (δ : Fin (T.n + 1) → Derivation ℤ L L) (u : Fin (T.n + 1) → κ) :
    (of fun i b => δ i (χ (u b))).det = (of fun i b => δ i (χ (r (aux_sym_5491 m V (I b))))).det * χ (of fun i b => D i (u b)).det := by
  rw [χ.map_det, ← det_mul]
  exact congrArg det (Matrix.ext fun i b => d.span L χ ((δ i).toLinearMap.toAddMonoidHom.comp χ.toAddMonoidHom)
    (fun a b => (congrArg (δ i) (map_mul χ a b)).trans ((δ i).leibniz _ _)) (u b))
theorem det_eq_lem_60 {t : κ} (h : aux_sym_9604 r 0 t) {u : Fin (T.n + 1) → κ} (h' : ∀ b, aux_sym_9604 r 1 (u b)) :
    (of fun i b => D i (u b * t)).det = t ^ (T.n + 1) * (of fun i b => D i (u b)).det := by
  obtain rfl | z := eq_or_ne t 0
  · rw [zero_pow T.n.succ_ne_zero, zero_mul]
    exact det_eq_zero_of_row_eq_zero 0 fun j => by simp
  have e := det_one_add_replicateCol_mul_replicateRow (ι := Unit) (fun i => D i t / t) fun i => r (aux_sym_5491 m V (I i))
  rw [dotProduct, Finset.sum_congr rfl fun i _ => mul_div_assoc' _ _ _, ← Finset.sum_div, d.aux_sym_7523 0 t h, Nat.cast_zero, zero_mul,
    zero_div, add_zero] at e
  rw [← one_mul (det (of fun i b => D i (u b))), ← congrArg (· * _) e, ← det_mul, ← congrArg (t ^ ·) (Fintype.card_fin (T.n + 1)),
    ← det_smul, add_mul, one_mul, Matrix.mul_assoc]
  refine congrArg det (Matrix.ext fun i b => ?_)
  simp [mul_apply, d.aux_sym_7523 1 _ (h' b)]
  field_simp
  ring
theorem aux_lem_1523 (G : AuxStruct77 m V p) (R : aux_sym_6687 r) (hc : c ∈ m.χ) (h0 : r ⟨_, aux_mem_lem_1971 G c I⟩ ≠ 0) (h : aux_sym_9604 r (j + 1) y) (i : Fin (T.n + 1)) :
    aux_sym_9604 r j (D i y) := by
  obtain ⟨Λ, k, e⟩ := lam R
  let : Differential κ := ⟨D i⟩
  have s : ∀ j (a : m.A V ⊤), T.aux_sym_235 j a.1 → RatFunc.C (D i (r a)) * RatFunc.X ^ j = RatFunc.X * Λ (D i (r a)) := fun j a h => by
    have := eq_zero_of_ring_hom_lem_6 G R hc h0 Λ (.mk' (fun a => algebraMap _ _ (Differential.mapCoeffs (aux_decl_234 r a)) - RatFunc.X * Λ (D i (r a)))
      fun a b => by simp only [map_add]; ring) (fun a b => by
        simp only [AddMonoidHom.mk'_apply, map_mul, Derivation.leibniz, smul_eq_mul, map_add, k]; ring) (fun b => by
        have : D i (r (aux_sym_5491 m V (I b))) = if i = b then 1 else 0 := congrFun₂ d.dual i b
        rw [AddMonoidHom.mk'_apply, aux_eq_lem_11871, Differential.mapCoeffs_monomial, show Differential.deriv _ = _ from this, this]
        split_ifs <;> simp) a
    rwa [AddMonoidHom.mk'_apply, aux_eq_lem_3145 h, Differential.mapCoeffs_monomial, RatFunc.algebraMap_monomial, sub_eq_zero] at this
  have aux_sym_2778 := (e _ _).1 h
  obtain ⟨n, a, b, a1, a2, a3, aux_sym_6438⟩ := h
  have s1 := s _ a a1
  simp only [← aux_sym_6438, Derivation.leibniz, smul_eq_mul, map_add, map_mul, aux_sym_2778, (e _ _).1 (aux_lem_15369 a2)] at s1
  exact (e _ _).2 (mul_left_cancel₀ (mul_ne_zero ((_root_.map_ne_zero RatFunc.C).2 a3) (pow_ne_zero (n + 1) RatFunc.X_ne_zero)) (by
    linear_combination (RatFunc.C y * RatFunc.X ^ (j + 1)) * s _ b a2 - s1))

end aux_sym_6671.AuxNs64.P
