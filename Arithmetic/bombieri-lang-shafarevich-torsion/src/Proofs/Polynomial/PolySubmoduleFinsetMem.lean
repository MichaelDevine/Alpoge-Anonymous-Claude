import Mathlib
import Proofs.Polynomial.Poly
import Proofs.Polynomial.PolyFinrankSubmoduleEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs604

open Polynomial

namespace C.AuxNs169

variable {L : Type} [Field L]

theorem poly_mem_lem_20 (h : L[X]) : (C h : L[X][X]) ∈ box h.natDegree 0 := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (C h)).natDegree ≤ h.natDegree
    rw [Bivariate.swap_C]
    exact natDegree_map_le
  · show (C h : L[X][X]).natDegree ≤ 0
    rw [natDegree_C]

theorem poly_mem_lem_9 (q : L[X]) : (q.map C : L[X][X]) ∈ box 0 q.natDegree := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (q.map C)).natDegree ≤ 0
    rw [Bivariate.swap_map_C, natDegree_C]
  · show (q.map C).natDegree ≤ q.natDegree
    exact natDegree_map_le

theorem poly_mem_lem_14 : (1 : L[X][X]) ∈ box 0 0 := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (1 : L[X][X])).natDegree ≤ 0
    rw [map_one, natDegree_one]
  · show (1 : L[X][X]).natDegree ≤ 0
    rw [natDegree_one]

theorem mem_of_poly_lem_6 {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) (n : ℕ) :
    G ^ n ∈ box (n * p) (n * q) := by
  induction n with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact poly_mem_lem_14
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul, add_mul, one_mul]
    exact AuxNs604.C.aux_mem_lem_1640 ih hG

noncomputable def aux_sym_5556 (m : ℕ) (aux_sym_9577 aux_sym_10729 q : L[X]) : L[X] :=
  ∑ i ∈ Finset.range (m + 1), C (q.coeff i) * aux_sym_9577 ^ i * aux_sym_10729 ^ (m - i)

theorem poly_le_lem_21 {m E : ℕ} {aux_sym_9577 aux_sym_10729 : L[X]} (h0 : aux_sym_9577.natDegree ≤ E)
    (h1 : aux_sym_10729.natDegree ≤ E) (q : L[X]) : (aux_sym_5556 m aux_sym_9577 aux_sym_10729 q).natDegree ≤ m * E := by
  unfold aux_sym_5556
  refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc (C (q.coeff i) * aux_sym_9577 ^ i * aux_sym_10729 ^ (m - i)).natDegree
      ≤ (C (q.coeff i) * aux_sym_9577 ^ i).natDegree + (aux_sym_10729 ^ (m - i)).natDegree := natDegree_mul_le
    _ ≤ (0 + i * E) + (m - i) * E :=
        add_le_add (natDegree_mul_le.trans
          (add_le_add (natDegree_C _).le (natDegree_pow_le_of_le i h0)))
          (natDegree_pow_le_of_le _ h1)
    _ = m * E := by rw [zero_add, ← add_mul, Nat.add_sub_cancel' hi']

theorem eval_eq_lem_131 {m : ℕ} {aux_sym_9577 aux_sym_10729 q : L[X]} (hq : q.natDegree ≤ m) (x : L)
    (hx : aux_sym_10729.eval x ≠ 0) :
    (aux_sym_5556 m aux_sym_9577 aux_sym_10729 q).eval x = aux_sym_10729.eval x ^ m * q.eval (aux_sym_9577.eval x / aux_sym_10729.eval x) := by
  unfold aux_sym_5556
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.mul_sum, eval_finsetSum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have aux_sym_5406 : aux_sym_10729.eval x ^ m = aux_sym_10729.eval x ^ i * aux_sym_10729.eval x ^ (m - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi']
  simp only [eval_mul, eval_C, eval_pow]
  rw [aux_sym_5406, div_pow]
  field_simp

noncomputable def subst (m : ℕ) (aux_sym_9577 aux_sym_10729 h_step_32313 h_step_31841 : L[X]) (G : L[X][X]) : L[X][X] :=
  ∑ j ∈ Finset.range (m + 1),
    C (aux_sym_5556 m aux_sym_9577 aux_sym_10729 (G.coeff j)) * (h_step_32313.map C) ^ j * (h_step_31841.map C) ^ (m - j)

theorem mem_of_poly_lem_25 {m E : ℕ} {aux_sym_9577 aux_sym_10729 h_step_32313 h_step_31841 : L[X]} (h0 : aux_sym_9577.natDegree ≤ E)
    (h1 : aux_sym_10729.natDegree ≤ E) (h_step_51736 : h_step_32313.natDegree ≤ E) (h_step_48525 : h_step_31841.natDegree ≤ E)
    (G : L[X][X]) : subst m aux_sym_9577 aux_sym_10729 h_step_32313 h_step_31841 G ∈ box (m * E) (m * E) := by
  rw [← AuxNs604.C.iff_of_poly_lem_24]
  refine Submodule.sum_mem _ (fun j hj => ?_)
  rw [AuxNs604.C.iff_of_poly_lem_24]
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have a1 : (C (aux_sym_5556 m aux_sym_9577 aux_sym_10729 (G.coeff j)) : L[X][X]) ∈ box (m * E) 0 :=
    AuxNs604.C.aux_lem_19508 (poly_le_lem_21 h0 h1 _) le_rfl (poly_mem_lem_20 _)
  have a2 : (h_step_32313.map C) ^ j ∈ box 0 (j * E) :=
    AuxNs604.C.aux_lem_19508 (by simp) (Nat.mul_le_mul_left _ h_step_51736) (mem_of_poly_lem_6 (poly_mem_lem_9 h_step_32313) j)
  have a3 : (h_step_31841.map C) ^ (m - j) ∈ box 0 ((m - j) * E) :=
    AuxNs604.C.aux_lem_19508 (by simp) (Nat.mul_le_mul_left _ h_step_48525)
      (mem_of_poly_lem_6 (poly_mem_lem_9 h_step_31841) (m - j))
  have := AuxNs604.C.aux_mem_lem_1640 (AuxNs604.C.aux_mem_lem_1640 a1 a2) a3
  refine AuxNs604.C.aux_lem_19508 (by simp) ?_ this
  have : 0 + j * E + (m - j) * E = (j + (m - j)) * E := by ring
  rw [this, Nat.add_sub_cancel' hj']

theorem eval_eq_of_poly_lem {m : ℕ} {aux_sym_9577 aux_sym_10729 h_step_32313 h_step_31841 : L[X]} {G : L[X][X]} (hG : G ∈ box m m)
    (x y : L) (hx : aux_sym_10729.eval x ≠ 0) (hy : h_step_31841.eval y ≠ 0) :
    evalEval x y (subst m aux_sym_9577 aux_sym_10729 h_step_32313 h_step_31841 G) = aux_sym_10729.eval x ^ m * h_step_31841.eval y ^ m *
      evalEval (aux_sym_9577.eval x / aux_sym_10729.eval x) (h_step_32313.eval y / h_step_31841.eval y) G := by
  have h_step_52789 : G.natDegree < m + 1 := Nat.lt_succ_of_le hG.2
  have aux_sym_8282 : ∀ j, (G.coeff j).natDegree ≤ m := fun j => (AuxNs604.C.poly_coeff_iff_lem_6.mp hG.1) j
  unfold subst
  rw [evalEval_finsetSum]
  conv_rhs => rw [evalEval, eval_eq_sum_range' h_step_52789, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [evalEval_mul, evalEval_mul, evalEval_C, evalEval_pow, evalEval_pow, evalEval_map_C,
    evalEval_map_C, eval_eq_lem_131 (aux_sym_8282 j) x hx, eval_mul, eval_pow, eval_C]
  have aux_sym_5406 : h_step_31841.eval y ^ m = h_step_31841.eval y ^ j * h_step_31841.eval y ^ (m - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj']
  rw [aux_sym_5406, div_pow]
  field_simp


theorem poly_eq_zero_lem_19 : aux_decl_550 (1 : L[X][X]) = 0 := by
  unfold aux_decl_550
  rw [map_one, natDegree_one]

theorem poly_eq_zero_lem (u : (L[X][X])ˣ) : aux_decl_550 (u : L[X][X]) = 0 ∧ polyDef_208 (u : L[X][X]) = 0 := by
  have h := congrArg (fun G : L[X][X] => (aux_decl_550 G, polyDef_208 G)) u.mul_inv
  simp only [Prod.mk.injEq] at h
  rw [AuxNs604.C.eq_of_poly_lem_222 u.ne_zero u⁻¹.ne_zero, AuxNs604.C.eq_of_poly_lem_174 u.ne_zero u⁻¹.ne_zero, poly_eq_zero_lem_19] at h
  have h2 : polyDef_208 (1 : L[X][X]) = 0 := natDegree_one
  rw [h2] at h
  omega

theorem poly_ne_zero_lem_7 (u : (L[X][X])ˣ) (x y : L) : evalEval x y (u : L[X][X]) ≠ 0 := by
  intro h
  have := congrArg (evalEval x y) u.mul_inv
  rw [evalEval_mul, h, zero_mul, evalEval_one] at this
  exact zero_ne_one this

theorem le_of_poly_lem_88 {f : L[X][X]} (hf : Irreducible f) : 1 ≤ aux_decl_550 f + polyDef_208 f := by
  by_contra h
  have hX : aux_decl_550 f = 0 := by omega
  have hY : polyDef_208 f = 0 := by omega
  have h1 : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hY
  have h2 : (f.coeff 0).natDegree = 0 :=
    Nat.le_zero.mp (AuxNs604.C.poly_coeff_iff_lem_6.mp (le_of_eq hX) 0)
  have h3 : f.coeff 0 = C ((f.coeff 0).coeff 0) := eq_C_of_natDegree_eq_zero h2
  have hc : (f.coeff 0).coeff 0 ≠ 0 := by
    intro hc
    apply hf.ne_zero
    rw [h1, h3, hc, C_0, C_0]
  apply hf.not_isUnit
  rw [h1, h3]
  exact isUnit_C.mpr (isUnit_C.mpr (Ne.isUnit hc))

theorem card_multiset_ne_zero_of_poly_lem (s : Multiset L[X][X]) (hs : ∀ f ∈ s, Irreducible f) :
    s.prod ≠ 0 ∧ Multiset.card s ≤ aux_decl_550 s.prod + polyDef_208 s.prod := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, by simp⟩
  | cons a s ih =>
    have ha : Irreducible a := hs a (Multiset.mem_cons_self a s)
    obtain ⟨h0, hle⟩ := ih (fun f hf => hs f (Multiset.mem_cons_of_mem hf))
    refine ⟨?_, ?_⟩
    · rw [Multiset.prod_cons]
      exact mul_ne_zero ha.ne_zero h0
    · rw [Multiset.prod_cons, Multiset.card_cons, AuxNs604.C.eq_of_poly_lem_222 ha.ne_zero h0,
        AuxNs604.C.eq_of_poly_lem_174 ha.ne_zero h0]
      have := le_of_poly_lem_88 ha
      omega

theorem le_of_poly_lem_5 {f G : L[X][X]} (hG : G ≠ 0) (h : f ∣ G) :
    aux_decl_550 f ≤ aux_decl_550 G ∧ polyDef_208 f ≤ polyDef_208 G := by
  obtain ⟨r, rfl⟩ := h
  have hf : f ≠ 0 := left_ne_zero_of_mul hG
  have hr : r ≠ 0 := right_ne_zero_of_mul hG
  rw [AuxNs604.C.eq_of_poly_lem_222 hf hr, AuxNs604.C.eq_of_poly_lem_174 hf hr]
  omega

theorem le_of_poly_finset_lem_12 {m : ℕ} {f : L[X][X]} (hf : f ≠ 0) (hb : aux_decl_550 f ≤ m)
    (P : Finset (L × L)) (hP : ∀ z ∈ P, z ∈ auxDef_3113 f)
    (hinj : Set.InjOn Prod.fst (↑P : Set (L × L))) (hc : m < P.card) : 1 ≤ polyDef_208 f := by
  classical
  by_contra h
  have hY : polyDef_208 f = 0 := by omega
  have h1 : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hY
  have aux_sym_8921 : (f.coeff 0).natDegree ≤ m := AuxNs604.C.poly_coeff_iff_lem_6.mp hb 0
  have hz : f.coeff 0 = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (P.image Prod.fst)
    · intro x hx
      obtain ⟨z, h_step_7754, rfl⟩ := Finset.mem_image.mp hx
      have := hP z h_step_7754
      change evalEval z.1 z.2 f = 0 at this
      rw [h1, evalEval_C] at this
      exact this
    · rw [Finset.card_image_of_injOn hinj]
      omega
  apply hf
  rw [h1, hz, C_0]

theorem ne_zero_of_poly_lem_10 {f : L[X][X]} (hf : f ≠ 0) : Bivariate.swap f ≠ 0 := by
  intro h
  apply hf
  rw [← Bivariate.swap_swap_apply f, h, map_zero]

theorem le_of_poly_finset_lem_2 {m : ℕ} {f : L[X][X]} (hf : f ≠ 0) (hb : polyDef_208 f ≤ m)
    (P : Finset (L × L)) (hP : ∀ z ∈ P, z ∈ auxDef_3113 f)
    (hinj : Set.InjOn Prod.snd (↑P : Set (L × L))) (hc : m < P.card) : 1 ≤ aux_decl_550 f := by
  classical
  have key := le_of_poly_finset_lem_12 (m := m) (ne_zero_of_poly_lem_10 hf)
    (by rw [AuxNs604.C.eq_of_poly_lem_276]; exact hb) (P.image Prod.swap) ?_ ?_ ?_
  · rwa [AuxNs604.C.eq_of_poly_lem_10] at key
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rw [AuxNs604.C.iff_of_poly_lem_14, Prod.swap_swap]
    exact hP w hw
  · intro a ha b hb' hab
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb')
    have : z = w := hinj (Finset.mem_coe.mpr hz) (Finset.mem_coe.mpr hw) hab
    rw [this]
  · rw [Finset.card_image_of_injective _ Prod.swap_injective]
    exact hc

theorem finset_card_eq_zero_of_poly_lem (G : L[X][X]) (hG : G ≠ 0) :
    ∃ S : Finset L, S.card ≤ aux_decl_550 G ∧ ∀ x : L, G.map (evalRingHom x) = 0 → x ∈ S := by
  classical
  have hlc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hG
  refine ⟨G.leadingCoeff.roots.toFinset, ?_, fun x hx => ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (AuxNs604.C.poly_coeff_iff_lem_6.mp le_rfl G.natDegree))
  · rw [Multiset.mem_toFinset, mem_roots hlc, IsRoot.def]
    have := congrArg (fun P : L[X] => P.coeff G.natDegree) hx
    simpa [coeff_map] using this

theorem coeff_eval_eq_of_poly_lem_8 (G : L[X][X]) (y : L) (i : ℕ) :
    (G.eval (C y)).coeff i = ((Bivariate.swap G).coeff i).eval y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, eval_monomial, ← C_pow, coeff_mul_C]
    simp

end C.AuxNs169

theorem aux_sym_10324 {L : Type} [Field L] {m E : ℕ} {G : L[X][X]} (hG : G ∈ box m m)
    (aux_sym_9577 aux_sym_10729 h_step_32313 h_step_31841 : L[X]) (h0 : aux_sym_9577.natDegree ≤ E) (h1 : aux_sym_10729.natDegree ≤ E)
    (h_step_51736 : h_step_32313.natDegree ≤ E) (h_step_48525 : h_step_31841.natDegree ≤ E) :
    ∃ aux_sym_5986 ∈ box (m * E) (m * E), ∀ x y : L, aux_sym_10729.eval x ≠ 0 → h_step_31841.eval y ≠ 0 →
      evalEval x y aux_sym_5986 = aux_sym_10729.eval x ^ m * h_step_31841.eval y ^ m *
        evalEval (aux_sym_9577.eval x / aux_sym_10729.eval x) (h_step_32313.eval y / h_step_31841.eval y) G :=
  ⟨C.AuxNs169.subst m aux_sym_9577 aux_sym_10729 h_step_32313 h_step_31841 G, C.AuxNs169.mem_of_poly_lem_25 h0 h1 h_step_51736 h_step_48525 G,
    fun x y hx hy => C.AuxNs169.eval_eq_of_poly_lem hG x y hx hy⟩

theorem aux_sym_6541 {L : Type} [Field L] {m : ℕ} {aux_sym_4578 : L[X][X]} (h_step_6216 : aux_sym_4578 ≠ 0) (aux_sym_903 : aux_sym_4578 ∈ box m m) :
    (∃ F : Finset L[X][X], F.card ≤ 2 * m ∧
      (∀ f ∈ F, Irreducible f ∧ f ∣ aux_sym_4578 ∧ f ∈ box m m) ∧
      (∀ f ∈ F, ∀ g ∈ F, Associated f g → f = g) ∧
      (∀ g : L[X][X], Irreducible g → g ∣ aux_sym_4578 → ∃ f ∈ F, Associated g f) ∧
      auxDef_3113 aux_sym_4578 ⊆ ⋃ f ∈ F, auxDef_3113 f ∧
      (∀ f ∈ F, ∀ P : Finset (L × L), (↑P : Set (L × L)) ⊆ auxDef_3113 f →
        Set.InjOn Prod.fst (↑P : Set (L × L)) → Set.InjOn Prod.snd (↑P : Set (L × L)) →
        m < P.card → AuxNs699 m f)) ∧
    (∃ S : Finset L, S.card ≤ m ∧ ∀ x : L, aux_sym_4578.map (evalRingHom x) = 0 → x ∈ S) ∧
    (∃ S : Finset L, S.card ≤ m ∧ ∀ y : L, aux_sym_4578.eval (C y) = 0 → y ∈ S) := by
  classical
  set s := UniqueFactorizationMonoid.factors aux_sym_4578 with hs
  have hirr : ∀ f ∈ s, Irreducible f := UniqueFactorizationMonoid.irreducible_of_factor
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod h_step_6216
  obtain ⟨hp0, h_step_7273⟩ := C.AuxNs169.card_multiset_ne_zero_of_poly_lem s hirr
  have h_step_45997 := (C.AuxNs169.poly_eq_zero_lem u)
  have h_step_23445 : aux_decl_550 s.prod + polyDef_208 s.prod = aux_decl_550 aux_sym_4578 + polyDef_208 aux_sym_4578 := by
    rw [← hu, AuxNs604.C.eq_of_poly_lem_222 hp0 u.ne_zero, AuxNs604.C.eq_of_poly_lem_174 hp0 u.ne_zero, h_step_45997.1, h_step_45997.2]
    omega
  let F : Finset L[X][X] := s.toFinset.image (fun q => Quot.out (Associates.mk q))
  have h_step_735 : ∀ f ∈ F, ∃ q ∈ s, f = Quot.out (Associates.mk q) := by
    intro f hf
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨q, Multiset.mem_toFinset.mp hq, rfl⟩
  have h_step_16814 : ∀ q ∈ s, Quot.out (Associates.mk q) ∈ F := by
    intro q hq
    exact Finset.mem_image.mpr ⟨q, Multiset.mem_toFinset.mpr hq, rfl⟩
  have h_step_1732 : ∀ f ∈ F, Irreducible f ∧ f ∣ aux_sym_4578 ∧ f ∈ box m m := by
    intro f hf
    obtain ⟨q, hq, rfl⟩ := h_step_735 f hf
    have h_step_55061 := Associates.mk_quot_out q
    have hI : Irreducible (Quot.out (Associates.mk q)) := h_step_55061.irreducible_iff.mpr (hirr q hq)
    have hD : Quot.out (Associates.mk q) ∣ aux_sym_4578 :=
      (h_step_55061.dvd_iff_dvd_left).mpr (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
    have aux_sym_8921 := C.AuxNs169.le_of_poly_lem_5 h_step_6216 hD
    exact ⟨hI, hD, aux_sym_8921.1.trans aux_sym_903.1, aux_sym_8921.2.trans aux_sym_903.2⟩
  refine ⟨⟨F, ?_, h_step_1732, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · calc F.card ≤ s.toFinset.card := Finset.card_image_le
      _ ≤ Multiset.card s := Multiset.toFinset_card_le _
      _ ≤ 2 * m := by
        have := aux_sym_903.1
        have := aux_sym_903.2
        omega
  · intro f hf g hg hfg
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.mp hg
    have h : Associates.mk q = Associates.mk q' := Associates.mk_eq_mk_iff_associated.mpr
      (((Associates.mk_quot_out q).symm.trans hfg).trans (Associates.mk_quot_out q'))
    simp only [h]
  · intro g hg hdvd
    obtain ⟨q, hq, hgq⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd h_step_6216 hg hdvd
    exact ⟨Quot.out (Associates.mk q), h_step_16814 q hq, hgq.trans (Associates.mk_quot_out q).symm⟩
  · intro z hz
    change evalEval z.1 z.2 aux_sym_4578 = 0 at hz
    rw [← hu, evalEval_mul, mul_eq_zero] at hz
    rcases hz with hz | hz
    · rw [evalEval_multiset_prod, Multiset.prod_eq_zero_iff] at hz
      obtain ⟨q, hq, aux_sym_2439⟩ := Multiset.mem_map.mp hz
      refine Set.mem_iUnion₂.mpr ⟨Quot.out (Associates.mk q), h_step_16814 q hq, ?_⟩
      obtain ⟨v, aux_sym_6589⟩ := (Associates.mk_quot_out q).symm
      change evalEval z.1 z.2 (Quot.out (Associates.mk q)) = 0
      rw [← aux_sym_6589, evalEval_mul, aux_sym_2439, zero_mul]
    · exact absurd hz (C.AuxNs169.poly_ne_zero_lem_7 u z.1 z.2)
  · intro f hf P hP h1 h2 hc
    obtain ⟨hI, -, hb⟩ := h_step_1732 f hf
    have hP' : ∀ z ∈ P, z ∈ auxDef_3113 f := fun z hz => hP (Finset.mem_coe.mpr hz)
    exact ⟨hI, C.AuxNs169.le_of_poly_finset_lem_2 hI.ne_zero hb.2 P hP' h2 hc, hb.1,
      C.AuxNs169.le_of_poly_finset_lem_12 hI.ne_zero hb.1 P hP' h1 hc, hb.2⟩
  · obtain ⟨S, hS, h_step_15048⟩ := C.AuxNs169.finset_card_eq_zero_of_poly_lem aux_sym_4578 h_step_6216
    exact ⟨S, hS.trans aux_sym_903.1, h_step_15048⟩
  · obtain ⟨S, hS, h_step_15048⟩ := C.AuxNs169.finset_card_eq_zero_of_poly_lem (Bivariate.swap aux_sym_4578) (C.AuxNs169.ne_zero_of_poly_lem_10 h_step_6216)
    refine ⟨S, hS.trans (by rw [AuxNs604.C.eq_of_poly_lem_276]; exact aux_sym_903.2), fun y hy => h_step_15048 y ?_⟩
    ext i
    rw [coeff_map, coe_evalRingHom, ← C.AuxNs169.coeff_eval_eq_of_poly_lem_8, hy]

end AuxNs604
