import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly132

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.AuxNs64.P
open MvPowerSeries aux_sym_6671.aux_sym_4702
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext

theorem aux_decl_445 {Ω σ : Type} [Field Ω] [CharZero Ω] {K L : Subfield Ω} {w : ValuationSubring Ω} {N : ℕ} {π : Ω} (d : AuxNs6552 K L N)
    (h : AuxNs2621 K w π) {Θ : Ω →+* MvPowerSeries σ Ω} (c0 : ∀ y, constantCoeff (Θ y) = y) (cs : Θ π = C π)
    (k : ∀ μ, ∀ a ∈ K, a ∈ w → coeff μ (Θ a) ∈ w) (e : ∀ y ∈ L, y ∈ w → ∃ a ∈ K, w.valuation (y - a) ≤ w.valuation π)
    (μ : σ →₀ ℕ) : ∀ y ∈ L, y ∈ w → coeff μ (Θ y) ∈ w := by
  induction μ using WellFoundedLT.induction with
  | ind μ ih =>
    obtain rfl | aux_sym_3731 := eq_or_ne μ 0
    · exact fun y _ b => by rwa [coeff_zero_eq_constantCoeff_apply, c0]
    obtain ⟨n, hn⟩ := aux_decl_379 Ω K L w π N d h (.mk' (fun y => coeff μ (Θ y)) fun x y => by simp only [map_add])
      (fun a x b y z u => aux_lem_12464 c0 w.toSubring aux_sym_3731 (fun ν l => ih ν l a x z) fun ν l => ih ν l b y u) (k μ)
    induction n with
    | zero => simpa using hn
    | succ n ih' =>
      refine ih' fun y a b => ?_
      obtain ⟨c, c1, c2⟩ := e y a b
      have := add_mem (mul_mem (pow_mem (aux_sym_5023 h.2.2.1) n) (k μ c c1 (sub_sub_cancel y c ▸ sub_mem b (aux_sym_5023 (c2.trans_lt h.2.2.1)))))
        (hn _ (div_mem (sub_mem a (d.1 c1)) (d.1 h.1)) (aux_sym_3308 c2))
      rwa [pow_succ, mul_assoc, ← mul_add, AddMonoidHom.mk'_apply, ← coeff_C_mul, ← cs, ← map_mul, mul_div_cancel₀ _ h.2.1,
        ← map_add, ← map_add, add_sub_cancel] at this

variable {T : aux_sym_6157} {m m' : T.aux_sym_6412} {V : ValuationSubring ℂ} {p : ℕ} {w : ValuationSubring T.Ω} {Φ : T.R ≃ₐ[aux_sym_4014] T.R}
theorem aux_lem_4783 (h : ∀ i, IsIntegral (m'.A V ⊤) (Φ (m.z i))) {f : T.R} (a : f ∈ m.A V ⊤) : IsIntegral (m'.A V ⊤) (Φ f) :=
  m.aux_sym_4136 (S := (integralClosure (m'.A V ⊤) T.R).toSubring.comap (Φ : T.R →+* T.R)) (fun c k => show IsIntegral _ (Φ _) by
    rw [Φ.commutes]; exact isIntegral_algebraMap (x := (⟨_, m'.aux_sym_3826 k⟩ : m'.A V ⊤))) h a

theorem aux_decl_305 (aux_sym_8261 : aux_sym_2654) (le : AuxNs4880) : auxDef_9754 := by
  intro T m m' V p s g Φ ⟨⟨_, G, G', _⟩, ⟨b, _⟩, _⟩ int f hf H x I τ ⟨h, ⟨c, hc, u⟩, t⟩ h' μ
  obtain ⟨Θ, θ⟩ := aux_sym_5344 T m V p G c hc I (aux_sym_8036 u).2
  obtain ⟨N, g₀, e, -⟩ := θ.reg f μ
  obtain ⟨j, hj⟩ := ((aux_sym_8261 T m' V p G').2.1 (Φ.symm g₀)).1
  obtain ⟨M, hM⟩ := ((aux_sym_8261 T m' V p G').2.1 _).2.2 (aux_lem_4783 int (aux_mem_lem_1971 G c I))
  have := m'.aux_mem_lem_276 (T.ev (s • g • x) : T.R →+* ℂ) V (m'.aux_mem_lem_930 h'.1) (((aux_sym_8261 T m' V p G').2.1
    (Φ.symm (aux_sym_260 m c I ^ (M * j) * g₀))).2.1 fun w' u' => by
      by_cases q : w'.valuation (T.ι (Φ.symm (m.z (I 0)))) < 1
      · have := mul_mem (pow_mem (aux_sym_3308 ((map_pow _ _ M).trans_le (hM w' u' (by
          rw [aux_sym_260, mul_left_comm, map_mul, map_mul]
          exact small q (u'.int (aux_lem_4783 int (mul_mem (m.aux_mem_lem_1651 V c) (aux_mem_lem_31 G I)))))))) j) (u'.int hj)
        simp only [map_mul, map_pow, map_natCast, div_pow, ← mul_assoc, pow_mul] at this ⊢
        rwa [div_mul_cancel₀ _ (pow_ne_zero j (Nat.cast_ne_zero.2 G.1.ne_zero))] at this
      obtain ⟨v, aux_sym_7538, aux_sym_6360⟩ := H (aux_sym_6869 Φ.symm w') ((aux_eq_lem_6524 (Φ := Φ.symm) (w := w')).symm ▸ u')
        ⟨_, (aux_sym_4613 (aux_iff_lem_1353.2 (u'.int (int _)))).eq_of_not_lt (mt aux_iff_lem_1143.1 q)⟩
      rw [← aux_iff_lem_1353, map_mul, ← e]
      generalize aux_sym_6869 Φ.symm w' = w at v aux_sym_7538 aux_sym_6360
      have hw := fun n => (v ⟨_, pow_mem (aux_mem_lem_1971 G c I) n⟩).1
      obtain ⟨K, π, ⟨⟨d, q⟩, aux_sym_6360⟩, aux_sym_4889⟩ := le.1 T V p _ G.1 (aux_sym_10943 G) (aux_lem_5499 (le.2 T m V p G _ (comap_mem_lem_3 (m' := m') g) (aux_sym_5578 m' Φ) (by
        rintro _ ⟨i, rfl⟩ γ q; exact aux_sym_10978 b q (m'.aux_sym_961 i)) (Set.finite_range _)) aux_sym_6360) 1 _ _ fun _ => hf
      refine mul_mem (hw _) (mul_mem (hw _) (aux_decl_445 d (q w v).1 θ.c0 (θ.cs π) (fun ν y aux_sym_2778 y2 => ?_) aux_sym_6360 μ _ (aux_sym_4889 0) aux_sym_7538))
      have aux_sym_572 : ∀ ν (a : m.A V ⊤), coeff ν (Θ (T.ι a.1)) ∈ w := fun ν a => by
        obtain ⟨N, g, e, q⟩ := θ.reg a ν
        exact aux_lem_43 (a := T.ι (aux_sym_260 m c I ^ N)) (by
          rw [map_pow, map_pow, v.aux_sym_303 (a := ⟨_, aux_mem_lem_1971 G c I⟩) fun n => (aux_lt_lem_957 h.1 n).ne u, one_pow]) (e ▸ (v ⟨g, q a.2⟩).1)
      obtain ⟨a, a', aux_sym_8407, aux_sym_6691⟩ := (q w v).2 y aux_sym_2778 y2
      induction ν using WellFoundedLT.induction with
      | ind ν ih =>
        obtain rfl | h_step_5294 := eq_or_ne ν 0
        · rwa [coeff_zero_eq_constantCoeff_apply, θ.c0]
        have := aux_lem_12464 θ.c0 w.toSubring h_step_5294 ih fun ν _ => aux_sym_572 ν a'
        rw [aux_sym_6691] at this
        exact aux_lem_43 (v.aux_sym_303 aux_sym_8407) (sub_sub_cancel _ (T.ι a'.1 * _) ▸ sub_mem (sub_mem (aux_sym_572 ν a) (mul_mem y2 (aux_sym_572 ν a'))) this))
  rw [RingHom.coe_coe, ← b, Φ.apply_symm_apply, map_mul, ← coeff_eq_lem_50 G hc (aux_sym_8036 u).1 θ t _ _ _ _ e, ← mul_assoc] at this
  exact aux_lem_43 (by simp [u]) this

end aux_sym_6671.AuxNs64.P
namespace aux_sym_6671.AuxNs64.P
open Polynomial aux_sym_6671.aux_sym_4702
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {p : ℕ} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {a : m.A V ⊤} {j l : ℕ} {y y' : κ}
theorem ring_hom_coeff_eq_lem_3 (r : m.A V ⊤ →+* κ) : ∃ γ : m.A V ⊤ →+* κ[X], ∀ a n, (γ a).coeff n = r ⟨_, m.coeff_mem_lem_2 a.2 n⟩ := by
  have i := map_injective (m.A V ⊤).subtype Subtype.val_injective
  choose P e using fun a : m.A V ⊤ => (lifts_iff_coeff_lifts (f := (m.A V ⊤).subtype) (T.aux_sym_9676 a.1)).2 fun n => ⟨⟨_, m.coeff_mem_lem_2 a.2 n⟩, rfl⟩
  replace e : ∀ a, (P a).map (m.A V ⊤).subtype = T.aux_sym_9676 a.1 := e
  exact ⟨(mapRingHom r).comp ⟨⟨⟨P, i (by simp [e])⟩, fun a b => i (by simp [e])⟩, i (by simp [e]), fun a b => i (by simp [e])⟩,
    fun a n => (coeff_map _ n).trans (congrArg r (Subtype.ext ((coeff_map _ n).symm.trans (congrArg (·.coeff n) (e a)))))⟩
def aux_decl_234 (r : m.A V ⊤ →+* κ) : m.A V ⊤ →+* κ[X] := (ring_hom_coeff_eq_lem_3 r).choose
theorem coeff_eq_lem_101 (a : m.A V ⊤) (n : ℕ) : (aux_decl_234 r a).coeff n = r ⟨_, m.coeff_mem_lem_2 a.2 n⟩ := (ring_hom_coeff_eq_lem_3 r).choose_spec a n
theorem aux_eq_lem_3145 (h : T.aux_sym_235 j a.1) : aux_decl_234 r a = monomial j (r a) := Polynomial.ext fun n => by
  rw [coeff_eq_lem_101, coeff_monomial, ← map_zero r, ← apply_ite r]
  exact congrArg r (Subtype.ext (by rw [apply_ite Subtype.val]; exact (congrArg (·.coeff n) (aux_eq_lem_15515 h)).trans coeff_monomial))
theorem eq_of_ring_hom_lem_70 {S : Type} [Ring S] {f g : m.A V ⊤ →+* S} (c : ∀ a, a.1 ∈ T.aux_sym_2745 V ⊤ → f a = g a) (z : ∀ i, f (aux_sym_5491 m V i) = g (aux_sym_5491 m V i))
    (a : m.A V ⊤) : f a = g a := by
  obtain ⟨b, h, e⟩ := m.aux_sym_4136 (S := (f.eqLocus g).map (m.A V ⊤).subtype) (fun b k => ⟨⟨_, m.aux_sym_3826 k⟩, c _ ⟨b, ⟨k, trivial⟩, rfl⟩, rfl⟩)
    (fun i => ⟨_, z i, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ h
theorem aux_sym_6204 (h : a.1 ∈ T.aux_sym_2745 V ⊤) : T.aux_sym_235 0 a.1 := h.elim fun c e => e.2 ▸ alg_hom_lem_50 c
theorem eval_eq_lem_129 (a : m.A V ⊤) : (aux_decl_234 r a).eval 1 = r a := eq_of_ring_hom_lem_70 (f := (evalRingHom 1).comp (aux_decl_234 r))
  (fun a h => by simp [aux_eq_lem_3145 (aux_sym_6204 h)]) (fun i => by simp [aux_eq_lem_3145 (a := aux_sym_5491 m V i) (m.aux_sym_7014 i)]) a
variable (R : aux_sym_6687 r)
include R
theorem aux_eq_lem_973 {a b : m.A V ⊤} (h : r a = r b) : aux_decl_234 r a = aux_decl_234 r b := by
  have : m.aux_sym_251 V ⊤ ≤ RingHom.ker (aux_decl_234 r) := Ideal.span_le.2 fun a ⟨c, l, e⟩ => show aux_decl_234 r a = 0 by
    rw [aux_eq_lem_3145 (e ▸ alg_hom_lem_50 c), (R.1 a).2 (aux_sym_6412.mem_of_alg_hom_complex_lem_3 l a e), map_zero]
  exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans (this ((R.1 _).1 (by rw [map_sub, h, sub_self]))))
theorem aux_iff_lem_1636 : aux_sym_9604 r j y ↔ ∀ a a', y * r a' = r a → aux_decl_234 r a = monomial j y * aux_decl_234 r a' := by
  refine ⟨fun ⟨d, b, b', h1, h2, h3, h4⟩ a a' e => mul_left_cancel₀ (a := monomial d (r b')) (by simpa) ?_, fun h => ?_⟩
  · rw [← mul_assoc, monomial_mul_monomial, mul_comm _ y, h4, ← aux_eq_lem_3145 h1, ← aux_eq_lem_3145 h2, ← map_mul, ← map_mul]
    exact aux_eq_lem_973 R (by rw [map_mul, map_mul, ← e, ← h4]; ring)
  · obtain ⟨a, a', z, e⟩ := aux_sym_4111 R y
    obtain ⟨d, k⟩ := not_forall.1 (mt Polynomial.ext (show aux_decl_234 r a' ≠ 0 from fun q => z (by rw [← eval_eq_lem_129, q, eval_zero])))
    exact ⟨d, ⟨_, m.coeff_mem_lem_2 a.2 (d + j)⟩, ⟨_, m.coeff_mem_lem_2 a'.2 d⟩, coeff_lem_24 _ _, coeff_lem_24 _ _, coeff_eq_lem_101 (r := r) a' d ▸ k, by
      rw [← coeff_eq_lem_101, ← coeff_eq_lem_101, h a a' e, coeff_monomial_mul]⟩
theorem aux_lem_32882 {a a'} (z : r a' ≠ 0) (e : y * r a' = r a) (h : aux_decl_234 r a = monomial j y * aux_decl_234 r a') : aux_sym_9604 r j y :=
  (aux_iff_lem_1636 R).2 fun b b' e' => mul_left_cancel₀ (show aux_decl_234 r a' ≠ 0 from fun q => z (by rw [← eval_eq_lem_129, q, eval_zero])) (by
    rw [← mul_assoc, mul_comm (aux_decl_234 r a') (monomial j y), ← h, ← map_mul, ← map_mul]
    exact aux_eq_lem_973 R (by rw [map_mul, map_mul, ← e, ← e']; ring))
theorem aux_lem_10239 (G : AuxStruct77 m V p) : ∃ i, r (aux_sym_5491 m V i) ≠ 0 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨x, h⟩ := g.aux_sym_4076
  exact (aux_eq_lem_11235 h).imp fun i e z => (aux_lt_lem_957 h.1 ((R.1 _).1 z)).ne e
theorem of_finset_sum_lem_16 (G : AuxStruct77 m V p) {N : ℕ} (c : ℕ → m.A V ⊤) (h : ∀ i, T.aux_sym_235 (N - i) (c i).1) (z : ∃ i ≤ N, r (c i) ≠ 0)
    (e : ∑ i ∈ Finset.range (N + 1), r (c i) * y ^ i = 0) : aux_sym_9604 r 1 y := by
  classical
  obtain ⟨i, hi⟩ := aux_lem_10239 R G
  have : Infinite κ := .of_injective (fun n : ℕ => r (aux_sym_5491 m V i ^ n)) fun a b e => by
    have := congrArg natDegree (aux_eq_lem_973 R e)
    simpa [aux_eq_lem_3145 (a := aux_sym_5491 m V i) (m.aux_sym_7014 i), hi] using this
  obtain ⟨a, a', z', q⟩ := aux_sym_4111 R y
  have aux_sym_9284 : (∑ i ∈ Finset.range (N + 1), monomial i (r (c i))) ≠ 0 := z.elim fun i k n => k.2 (by
    simpa [coeff_monomial, k.1] using congrArg (·.coeff i) n)
  have k := aux_eq_lem_973 R (a := ∑ i ∈ Finset.range (N + 1), c i * a ^ i * a' ^ (N - i)) (b := 0) (by
    rw [map_zero, ← zero_mul (r a' ^ N), ← e, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i k => ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← q, mul_pow, mul_assoc, mul_assoc, mul_assoc, pow_mul_pow_sub _ (Finset.mem_range_succ_iff.1 k)])
  have v0 : X * aux_decl_234 r a' ≠ 0 := mul_ne_zero X_ne_zero fun q => z' (by rw [← eval_eq_lem_129, q, eval_zero])
  obtain ⟨ρ, -, t⟩ := Finset.prod_eq_zero_iff.1 ((mul_eq_zero.1 (Polynomial.funext (q := 0) (p := X * aux_decl_234 r a' *
    ∏ ρ ∈ (∑ i ∈ Finset.range (N + 1), monomial i (r (c i))).roots.toFinset, (aux_decl_234 r a - C ρ * (X * aux_decl_234 r a'))) fun t => by
      rw [eval_mul, eval_zero, mul_eq_zero, or_iff_not_imp_left, eval_prod]
      refine fun n => Finset.prod_eq_zero (i := (aux_decl_234 r a).eval t / (X * aux_decl_234 r a').eval t) (Multiset.mem_toFinset.2
        ((mem_roots aux_sym_9284).2 (mul_right_cancel₀ (pow_ne_zero N n) (.trans ?_ ((congrArg (eval t) k).trans (by simp))))))
        (by rw [eval_sub, eval_C_mul, div_mul_cancel₀ _ n, sub_self])
      rw [map_sum, eval_finsetSum, eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i k => ?_
      rw [← pow_mul_pow_sub _ (Finset.mem_range_succ_iff.1 k), eval_monomial, mul_assoc, ← mul_assoc (_ ^ i), ← mul_pow,
        div_mul_cancel₀ _ n]
      simp [aux_eq_lem_3145 (h i)]
      ring)).resolve_left v0)
  rw [sub_eq_zero] at t
  obtain rfl : y = ρ := mul_right_cancel₀ z' (q.trans (by simpa [eval_eq_lem_129] using congrArg (eval 1) t))
  exact aux_lem_32882 R z' q (by rw [t, ← mul_assoc, C_mul_X_eq_monomial])

end aux_sym_6671.AuxNs64.P
