module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff13

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace aux_sym_6463.V.IntermediateFieldValuationNs10

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [aux_sym_6047 K F] {t : F}
set_option linter.unusedSectionVars false

structure AuxNs4528 (K : Type) {F : Type} [Field K] [Field F] [Algebra K F] (t : F) : Prop where
  tr : Transcendental K t

def expDef (f : F) (D : aux_sym_4569 K F) : Prop := ∀ v : aux_sym_360 K F, v.1 f = WithZero.exp (-D v)

def AuxNs1348 (t : F) (H : aux_sym_4569 K F) : Prop := ∀ v : aux_sym_360 K F, WithZero.exp (H v) = max 1 (v.1 t)

theorem AuxNs4528.fin (h : AuxNs4528 K t) : FiniteDimensional K⟮t⟯ F := aux_lem_9664 h.tr

theorem AuxNs4528.aux_lem_16489 (_ : AuxNs4528 K t) {u : F} (hu : Transcendental K u) : AuxNs4528 K u := ⟨hu⟩

theorem AuxNs4528.aux_decl_130 (h : AuxNs4528 K t) : AuxNs4528 K t⁻¹ := ⟨fun c => h.tr (IsAlgebraic.inv_iff.1 c)⟩

theorem AuxNs4528.aux_lem_5192 (h : AuxNs4528 K t) (a : K) : ∃ P : aux_sym_360 K F, P.1 (t - algebraMap K F a) < 1 :=
  V.aux_lem_5192 h.tr a

theorem AuxNs4528.lead (_ : AuxNs4528 K t) (D : aux_sym_4569 K F) (P : aux_sym_360 K F) : ∃ l : aux_sym_2217 D →ₗ[K] K,
    (∀ f : aux_sym_2217 D, l f = P.ev (f * P.u ^ (D P))) ∧
      ∀ f : aux_sym_2217 D, l f = 0 ↔ (f : F) ∈ aux_sym_2217 (D - aux_sym_283 P) := V.lead D P

theorem AuxNs4528.aux_lem_12156 (_ : AuxNs4528 K t) (P : aux_sym_360 K F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (f - algebraMap K F (P.ev f)) < 1 := P.aux_lem_12156 hf

open WithZero Polynomial

theorem aux_le_lem_931 {X : Type} {D : X →₀ ℤ} (h : 0 ≤ D) : 0 ≤ D.degree :=
  Finset.sum_nonneg fun x _ => h x

theorem aux_sym_294 {X : Type} {p : (X →₀ ℤ) → Prop} (h₀ : p 0)
    (h₁ : ∀ E x, 0 ≤ E → p E → p (E + Finsupp.single x 1)) {D : X →₀ ℤ} (hD : 0 ≤ D) : p D := by
  classical
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (aux_le_lem_931 hD)
  induction N generalizing D with
  | zero =>
    rwa [show D = 0 from Finsupp.ext fun x => by_contra fun e =>
      e ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => hD x).1 hN x (Finsupp.mem_support_iff.2 e))]
  | succ N ih =>
    obtain ⟨x, hx⟩ : ∃ x, D x ≠ 0 := by
      by_contra! e
      rw [show D = 0 from Finsupp.ext e, map_zero] at hN
      omega
    have k : 0 ≤ D - Finsupp.single x 1 := fun y => by
      have : 0 ≤ D y := hD y
      by_cases e : y = x
      · subst e
        simp
        omega
      · simpa [e] using this
    rw [← sub_add_cancel D (Finsupp.single x 1)]
    exact h₁ _ _ k (ih k (by rw [map_sub, hN, Finsupp.degree_single]; omega))

theorem alg_hom_lem_109 (P : aux_sym_360 K F) (a : K) : P.1 (algebraMap K F a) ≤ 1 := by
  by_cases h : a = 0
  · simp [h]
  · exact (P.2.2 a h).le

theorem aux_sym_3192 (K : Type) {F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (f : F) :
    (∃ a, f = algebraMap K F a) ∨ Transcendental K f := by
  refine (em (IsAlgebraic K f)).imp (fun h => ?_) id
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one K f
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible h.isIntegral))
  exact ⟨a, ha.symm⟩

theorem aeval_lem_30 (P : aux_sym_360 K F) {x : F} (h : P.1 x ≤ 1) (q : K[X]) : P.1 (aeval x q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine P.1.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (alg_hom_lem_109 P _) (pow_le_one' h _)

theorem aux_decl_321 (S : Finset (aux_sym_360 K F)) {P Q : aux_sym_360 K F} (hQ : P ≠ Q) :
    ∃ b, P.1 b = 1 ∧ Q.1 b < 1 ∧ ∀ R ∈ S, R.1 b ≤ 1 := by
  classical
  obtain ⟨a, a1, a2⟩ : ∃ a, P.1 a ≤ 1 ∧ 1 < Q.1 a := by
    by_contra! e
    exact hQ (aux_sym_360.aux_eq_lem_13716 e)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((insert P S).image fun R => R.ev a)
  have aux_sym_5336 : ∀ R : aux_sym_360 K F, 1 < R.1 a → 1 < R.1 (a - algebraMap K F c) := fun R e => by
    rwa [R.1.map_sub_eq_of_lt_left ((alg_hom_lem_109 R c).trans_lt e)]
  have aux_sym_5555 : ∀ R ∈ insert P S, R.1 a ≤ 1 → R.1 (a - algebraMap K F c) = 1 := fun R hR e =>
    le_antisymm (R.1.map_sub_le e (alg_hom_lem_109 R c)) (not_lt.1 fun e' =>
      hc (Finset.mem_image.2 ⟨R, hR, R.aux_sym_4299 e'⟩))
  refine ⟨(a - algebraMap K F c)⁻¹, by rw [map_inv₀, aux_sym_5555 P (by simp) a1, inv_one],
    by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (aux_sym_5336 Q a2), fun R hR => ?_⟩
  rw [map_inv₀]
  refine inv_le_one_of_one_le₀ ?_
  rcases le_or_gt (R.1 a) 1 with e | e
  · exact (aux_sym_5555 R (by simp [hR]) e).ge
  · exact (aux_sym_5336 R e).le

theorem aux_lem_166 {x : ℤᵐ⁰} : x < 1 ↔ x ≤ exp (-1) := by
  by_cases h : x = 0
  · simp [h]
  · rw [← exp_log h, ← exp_zero, exp_lt_exp, exp_le_exp]
    omega

theorem approx (S : Finset (aux_sym_360 K F)) (P : aux_sym_360 K F) (n : aux_sym_360 K F → ℤ) :
    ∃ z, P.1 z = exp (n P) ∧ ∀ Q ∈ S, Q.1 z ≤ exp (n Q) := by
  classical
  have u0 : P.u ^ (-n P) ≠ 0 := zpow_ne_zero _ fun e => by simpa [e] using P.exp_ne_zero_lem_2.1.symm
  have k : ∀ Q : aux_sym_360 K F, ∃ b, P.1 b = 1 ∧ Q.1 (P.u ^ (-n P) * b) ≤ exp (n Q) ∧ ∀ R ∈ S, R.1 b ≤ 1 := by
    intro Q
    by_cases e : P = Q
    · refine ⟨1, map_one _, ?_, fun R _ => (map_one _).le⟩
      rw [← e, mul_one, map_zpow₀, P.exp_ne_zero_lem_2.1, ← exp_zsmul]
      simp
    obtain ⟨b, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_decl_321 S e
    refine ⟨b ^ (log (Q.1 (P.u ^ (-n P))) - n Q).toNat, by rw [map_pow, aux_sym_8407, one_pow], ?_,
      fun R hR => by rw [map_pow]; exact pow_le_one' (aux_sym_5404 R hR) _⟩
    rw [map_mul, map_pow, ← exp_log ((map_ne_zero Q.1).2 u0), log_exp]
    refine (mul_le_mul_right (pow_le_pow_left' (aux_lem_166.1 aux_sym_6691) _) _).trans ?_
    rw [← exp_nsmul, ← exp_add, exp_le_exp]
    simp only [smul_neg, nsmul_eq_mul, mul_one]
    omega
  choose b aux_sym_8407 aux_sym_6691 aux_sym_5404 using k
  refine ⟨P.u ^ (-n P) * ∏ Q ∈ S, b Q, ?_, fun Q hQ => ?_⟩
  · rw [map_mul, map_prod, Finset.prod_eq_one fun Q _ => aux_sym_8407 Q, map_zpow₀, P.exp_ne_zero_lem_2.1, ← exp_zsmul]
    simp
  · rw [← Finset.mul_prod_erase _ _ hQ, ← mul_assoc, map_mul, map_prod]
    exact (mul_le_of_le_one_right' (Finset.prod_le_one' fun R _ => aux_sym_5404 R Q hQ)).trans (aux_sym_6691 Q)

theorem aux_sym_104 (S : Finset (aux_sym_360 K F)) {E : aux_sym_4569 K F} (hE : 0 ≤ E) : E.support ⊆ S →
    ∃ (N : ℕ) (z : Fin N → F), E.degree = N ∧ (∀ i, ∀ Q ∈ S, Q.1 (z i) ≤ 1) ∧
      ∀ c : Fin N → K, (∀ Q ∈ S, Q.1 (∑ i, c i • z i) ≤ exp (-E Q)) → c = 0 := by
  refine aux_sym_294 (p := fun E : aux_sym_4569 K F => E.support ⊆ S →
    ∃ (N : ℕ) (z : Fin N → F), E.degree = N ∧ (∀ i, ∀ Q ∈ S, Q.1 (z i) ≤ 1) ∧
      ∀ c : Fin N → K, (∀ Q ∈ S, Q.1 (∑ i, c i • z i) ≤ exp (-E Q)) → c = 0)
    (fun _ => ⟨0, 0, rfl, fun i => i.elim0, fun c _ => Subsingleton.elim _ _⟩)
    (fun E P hE ih hS => ?_) hE
  have le : ∀ Q, E Q ≤ (E + aux_sym_283 P) Q := fun Q => by
    simpa using (Finsupp.single_nonneg (a := 1) (i := P)).2 zero_le_one Q
  have aux_sym_5432 : ∀ Q, 0 ≤ E Q := hE
  have hP : P ∈ S := hS (Finsupp.mem_support_iff.2 (by have := aux_sym_5432 P; simp; omega))
  obtain ⟨N, z, e, aux_sym_7014, aux_sym_619⟩ := ih fun Q hQ => hS (Finsupp.mem_support_iff.2 
    (((aux_sym_5432 Q).lt_of_ne' (Finsupp.mem_support_iff.1 hQ)).trans_le (le Q)).ne')
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := approx S P fun Q => -E Q
  refine ⟨N + 1, Fin.cons w z, by simp [e], fun i Q hQ => ?_, fun c hc => ?_⟩
  · refine Fin.cases ((aux_sym_2416 Q hQ).trans ?_) (fun i => aux_sym_7014 i Q hQ) i
    rw [← exp_zero, exp_le_exp]
    simpa using aux_sym_5432 Q
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hc
  have k := aux_sym_619 (fun i => c i.succ) fun Q hQ => by
    rw [← add_sub_cancel_left (c 0 • w) (∑ i : Fin N, c i.succ • z i)]
    refine Q.1.map_sub_le ((hc Q hQ).trans (exp_le_exp.2 (neg_le_neg (le Q)))) ?_
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (alg_hom_lem_109 Q _)).trans (aux_sym_2416 Q hQ)
  have k' : ∀ i : Fin N, c i.succ = 0 := congrFun k
  funext i
  refine Fin.cases (by_contra fun c0 => ?_) k' i
  have := hc P hP
  simp only [k', zero_smul, Finset.sum_const_zero, add_zero] at this
  rw [Algebra.smul_def, map_mul, P.2.2 _ c0, one_mul, aux_sym_3055, exp_le_exp] at this
  simp at this

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem aux_decl_108 {x : F} (h : AuxNs4528 K x) {E : aux_sym_4569 K F} (hE : 0 ≤ E)
    (hx : ∀ P ∈ E.support, P.1 x ≤ exp (-E P)) : E.degree ≤ finrank K⟮x⟯ F := by
  obtain ⟨N, z, e, aux_sym_7014, aux_sym_619⟩ := aux_sym_104 E.support hE le_rfl
  have x0 : x ≠ 0 := fun e => h.tr (e ▸ isAlgebraic_zero)
  have k : ∀ (n : ℕ) (q : Fin N → K[X]), (∀ i, (q i).natDegree ≤ n) →
      ∑ i, aeval x (q i) * z i = 0 → (∀ i, (q i).coeff 0 = 0) ∧
        ∑ i, aeval x (q i).divX * z i = 0 := fun n q _ hq => by
    have e1 : ∑ i, (q i).coeff 0 • z i + x * ∑ i, aeval x (q i).divX * z i = 0 := by
      rw [← hq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [← divX_mul_X_add (q i)]
      simp only [map_add, map_mul, aeval_X, aeval_C, Algebra.smul_def]
      ring
    have e2 := congrFun (aux_sym_619 (fun i => (q i).coeff 0) fun Q hQ => by
      rw [eq_neg_of_add_eq_zero_left e1, Valuation.map_neg, map_mul]
      refine (mul_le_of_le_one_right' (Q.1.map_sum_le fun i _ => ?_)).trans (hx Q hQ)
      rw [map_mul]
      refine mul_le_one' (aeval_lem_30 Q ((hx Q hQ).trans ?_) _) (aux_sym_7014 i Q hQ)
      rw [← exp_zero, exp_le_exp]
      simpa using hE Q)
    simp only [Pi.zero_apply] at e2
    simp only [e2, zero_smul, Finset.sum_const_zero, zero_add] at e1
    exact ⟨e2, (mul_eq_zero.1 e1).resolve_left x0⟩
  have k' : ∀ (n : ℕ) (q : Fin N → K[X]), (∀ i, (q i).natDegree ≤ n) →
      ∑ i, aeval x (q i) * z i = 0 → ∀ i, q i = 0 := fun n => by
    induction n with
    | zero => exact fun q h1 h2 i => by rw [eq_C_of_natDegree_le_zero (h1 i), (k 0 q h1 h2).1, C_0]
    | succ n ih =>
      intro q h1 h2 i
      obtain ⟨a, b⟩ := k _ q h1 h2
      rw [← divX_mul_X_add (q i), a, ih (fun i => (q i).divX) (fun i => by
        have := h1 i
        rw [natDegree_divX_eq_natDegree_tsub_one]
        omega) b i]
      simp
  have := h.fin
  have li : LinearIndependent (Algebra.adjoin K {x}) z := Fintype.linearIndependent_iff.2
    fun g hg i => by
      choose q hq using fun i => Algebra.adjoin_mem_exists_aeval K x (g i).2
      obtain ⟨n, hn⟩ := Finite.exists_le fun i => (q i).natDegree
      exact Subtype.ext (by rw [← hq, k' n q hn (by simp only [hq]; exact hg) i, map_zero]; rfl)
  rw [e, Nat.cast_le]
  simpa using ((LinearIndependent.iff_fractionRing (Algebra.adjoin K {x}) K⟮x⟯).1
    li).fintype_card_le_finrank

theorem aux_sym_8168 {x : F} (h : AuxNs4528 K x) : {P : aux_sym_360 K F | P.1 x < 1}.Finite := by
  classical
  by_contra i
  obtain ⟨S, hS, c⟩ := Set.Infinite.exists_subset_card_eq i (finrank K⟮x⟯ F + 1)
  have e : ∀ P, (∑ Q ∈ S, aux_sym_283 Q) P = if P ∈ S then 1 else 0 := fun P => by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  have := aux_decl_108 h (E := ∑ Q ∈ S, aux_sym_283 Q) (fun P => by rw [e]; split_ifs <;> simp) fun P hP => by
    rw [Finsupp.mem_support_iff, e] at hP
    rw [e]
    split_ifs at hP ⊢ with k
    · exact aux_lem_166.1 (hS k)
    · exact (hP rfl).elim
  simp [c] at this

theorem aux_lem_32375 {f : F} {D : aux_sym_4569 K F} (h : expDef f D) : AuxNs1348 f ((-D) ⊔ 0) := fun v => by
  rw [h v, ← exp_zero, Finsupp.sup_apply, max_comm]
  exact (Monotone.map_max fun _ _ => exp_le_exp.2)

theorem aux_lem_267 {f : F} {D : aux_sym_4569 K F} (h : expDef f D) : expDef f⁻¹ (-D) := fun v => by
  rw [map_inv₀, h v]
  simp

theorem aux_lem_32442 (h : AuxNs4528 K t) {f : F} {D : aux_sym_4569 K F} (hD : expDef f D) : f ≠ 0 := by
  rintro rfl
  obtain ⟨P, -⟩ := h.aux_lem_5192 0
  simpa using (hD P).symm

theorem aux_decl_76 {x y : F} (h₁ : x ∈ K⟮y⟯) (h₂ : y ∈ K⟮x⟯) : finrank K⟮x⟯ F = finrank K⟮y⟯ F :=
  congrArg (fun K : IntermediateField K F => finrank K F)
    (le_antisymm (adjoin_simple_le_iff.2 h₁) (adjoin_simple_le_iff.2 h₂))

theorem aux_eq_lem_15754 (h : AuxNs4528 K t) (P : aux_sym_360 K F) : aux_sym_2217 (-aux_sym_283 P) = ⊥ := by
  refine eq_bot_iff.2 fun f hf => ?_
  rw [exp_iff_lem_10] at hf
  rcases aux_sym_3192 K f with ⟨a, rfl⟩ | k
  · by_contra e
    have := hf P
    rw [P.2.2 a fun k => e (by simp [k]), ← exp_zero, exp_le_exp] at this
    simp at this
  · obtain ⟨Q, hQ⟩ := (h.aux_lem_16489 k).aux_decl_130.aux_lem_5192 0
    rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (zero_lt_iff.2
      ((map_ne_zero Q.1).2 fun e : f = 0 => k (e ▸ isAlgebraic_zero)))] at hQ
    refine (hQ.not_ge ((hf Q).trans ?_)).elim
    rw [← exp_zero, exp_le_exp]
    simpa using (Finsupp.single_nonneg (a := 1) (i := P)).2 zero_le_one Q

theorem aux_sym_302 (h : AuxNs4528 K t) (D : aux_sym_4569 K F) (P : aux_sym_360 K F) [FiniteDimensional K (aux_sym_2217 (D - aux_sym_283 P))] :
    FiniteDimensional K (aux_sym_2217 D) ∧ aux_sym_284 D ≤ aux_sym_284 (D - aux_sym_283 P) + 1 := by
  obtain ⟨l, -, hl⟩ := h.lead D P
  let e : LinearMap.ker l →ₗ[K] aux_sym_2217 (D - aux_sym_283 P) :=
    ((aux_sym_2217 D).subtype ∘ₗ (LinearMap.ker l).subtype).codRestrict _ fun f => (hl _).1 f.2
  have aux_sym_1889 : Function.Injective e := fun f g k =>
    Subtype.ext (Subtype.ext (congrArg (fun x : aux_sym_2217 (D - aux_sym_283 P) => (x : F)) k))
  have := Module.Finite.of_injective e aux_sym_1889
  have := Module.Finite.equiv l.quotKerEquivRange.symm
  have : FiniteDimensional K (aux_sym_2217 D) := Module.Finite.of_submodule_quotient (LinearMap.ker l)
  refine ⟨this, ?_⟩
  have h1 := l.finrank_range_add_finrank_ker
  have h2 := LinearMap.finrank_le_finrank_of_injective aux_sym_1889
  have h3 := (LinearMap.range l).finrank_le
  rw [finrank_self] at h3
  unfold aux_sym_284
  omega

theorem aux_decl_72 (h : AuxNs4528 K t) {E : aux_sym_4569 K F} (hE : 0 ≤ E) : ∀ D : aux_sym_4569 K F, FiniteDimensional K (aux_sym_2217 (D - E)) →
    FiniteDimensional K (aux_sym_2217 D) ∧ (aux_sym_284 D : ℤ) ≤ aux_sym_284 (D - E) + E.degree := by
  refine aux_sym_294 (p := fun E : aux_sym_4569 K F => ∀ D : aux_sym_4569 K F, FiniteDimensional K (aux_sym_2217 (D - E)) →
    FiniteDimensional K (aux_sym_2217 D) ∧ (aux_sym_284 D : ℤ) ≤ aux_sym_284 (D - E) + E.degree)
    (fun D k => ⟨by rwa [sub_zero] at k, by simp⟩) (fun E P _ ih D k => ?_) hE
  rw [← sub_sub] at k ⊢
  obtain ⟨a, b⟩ := aux_sym_302 h (D - E) P
  obtain ⟨c, d⟩ := ih D a
  refine ⟨c, ?_⟩
  rw [map_add, Finsupp.degree_single]
  simp only [aux_sym_283] at b
  omega

theorem aux_lem_150 (h : Transcendental K t) {n : ℕ} {b : Fin n → F} (hb : LinearIndependent K⟮t⟯ b)
    (r : ℕ) : LinearIndependent K fun q : Fin r × Fin n => t ^ q.1.1 * b q.2 := by
  have l1 : LinearIndependent K fun k : ℕ => AdjoinSimple.gen K t ^ k :=
    .of_comp K⟮t⟯.val.toLinearMap (by
      have := (basisMonomials K).linearIndependent.map' (aeval t).toLinearMap
        (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 h))
      rw [show ⇑(aeval t).toLinearMap ∘ ⇑(basisMonomials K) = fun k => t ^ k from
        funext fun k => by simp [aeval_monomial]] at this
      exact this)
  exact linearIndependent_smul (l1.comp _ (Fin.val_injective (n := r))) hb

theorem aux_lem_451 {ι : Type} [Fintype ι] {s : ι → F} (h : LinearIndependent K s) {D : aux_sym_4569 K F}
    [FiniteDimensional K (aux_sym_2217 D)] (m : ∀ i, s i ∈ aux_sym_2217 D) : Fintype.card ι ≤ aux_sym_284 D :=
  (LinearIndependent.of_comp (v := fun q => (⟨_, m q⟩ : aux_sym_2217 D)) (aux_sym_2217 D).subtype
    h).fintype_card_le_finrank

theorem AuxNs4528.aux_lem_33464 (h : AuxNs4528 K t) {f : F} (hf : f ≠ 0) : ∃ D : aux_sym_4569 K F, expDef f D := by
  have k : (Function.support fun v : aux_sym_360 K F => -log (v.1 f)).Finite := by
    rcases aux_sym_3192 K f with ⟨a, rfl⟩ | k
    · refine Set.finite_empty.subset fun v aux_sym_6589 => aux_sym_6589 ?_
      simp [v.2.2 a fun e => hf (by simp [e])]
    · refine ((aux_sym_8168 (h.aux_lem_16489 k)).union (aux_sym_8168 (h.aux_lem_16489 k).aux_decl_130)).subset fun v aux_sym_6589 => ?_
      have : v.1 f ≠ 1 := fun e => aux_sym_6589 (by simp [e])
      refine this.lt_or_gt.imp id fun e => ?_
      show v.1 f⁻¹ < 1
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ e
  refine ⟨Finsupp.ofSupportFinite _ k, fun v => ?_⟩
  rw [Finsupp.ofSupportFinite_coe, neg_neg, exp_log ((map_ne_zero v.1).2 hf)]

theorem AuxNs1348.aux_sym_189 {H : aux_sym_4569 K F} (hH : AuxNs1348 t H) : 0 ≤ H := fun v =>
  exp_le_exp.1 ((le_max_left _ _).trans (hH v).ge)

theorem AuxNs4528.aux_lem_142 (h : AuxNs4528 K t) (D : aux_sym_4569 K F) : FiniteDimensional K (aux_sym_2217 D) := by
  obtain ⟨P, -⟩ := h.aux_lem_5192 0
  refine (aux_decl_72 h (E := (D + aux_sym_283 P) ⊔ 0) le_sup_right D ?_).1
  have : aux_sym_2217 (D - (D + aux_sym_283 P) ⊔ 0) ≤ ⊥ := aux_eq_lem_15754 h P ▸ aux_le_lem_9854 (by
    rw [sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le]
    exact le_sup_left)
  rw [le_bot_iff.1 this]
  infer_instance

theorem AuxNs4528.aux_le_lem_5832 (h : AuxNs4528 K t) (D : aux_sym_4569 K F) {E : aux_sym_4569 K F} (hE : 0 ≤ E) :
    (aux_sym_284 D : ℤ) ≤ aux_sym_284 (D - E) + E.degree := (aux_decl_72 h hE D (h.aux_lem_142 _)).2

theorem AuxNs4528.aux_le_lem_4985 (h : AuxNs4528 K t) (D : aux_sym_4569 K F) (P : aux_sym_360 K F) :
    aux_sym_284 (D - aux_sym_283 P) ≤ aux_sym_284 D ∧ aux_sym_284 D ≤ aux_sym_284 (D - aux_sym_283 P) + 1 := by
  have := h.aux_lem_142 D
  have := h.aux_lem_142 (D - aux_sym_283 P)
  exact ⟨Submodule.finrank_mono (aux_le_lem_9854 (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one))),
    (aux_sym_302 h D P).2⟩

theorem AuxNs4528.finrank_eq_lem_58 (h : AuxNs4528 K t) {H : aux_sym_4569 K F} (hH : AuxNs1348 t H) :
    H.degree = finrank K⟮t⟯ F := by
  classical
  have := h.fin
  refine le_antisymm ?_ ?_
  · rw [← aux_decl_76 (inv_mem (mem_adjoin_simple_self K t))
      (by simpa using inv_mem (mem_adjoin_simple_self K t⁻¹))]
    refine aux_decl_108 h.aux_decl_130 hH.aux_sym_189 fun P hP => ?_
    rcases max_choice 1 (P.1 t) with e | e
    · exact (Finsupp.mem_support_iff.1 hP (exp_eq_one.1 ((hH P).trans e))).elim
    · rw [map_inv₀, exp_neg, hH P, e]
  let b := finBasis K⟮t⟯ F
  choose D hD using fun i => h.aux_lem_33464 (b.ne_zero i)
  obtain ⟨C, C0, hC⟩ : ∃ C : aux_sym_4569 K F, 0 ≤ C ∧ ∀ i, b i ∈ aux_sym_2217 C :=
    ⟨∑ i, -D i ⊔ 0, Finset.sum_nonneg fun _ _ => le_sup_right, fun i => aux_le_lem_9854
      (le_sup_left.trans (Finset.single_le_sum (f := fun i => -D i ⊔ 0)
        (fun _ _ => le_sup_right) (Finset.mem_univ i))) (exp_iff_lem_10.2 fun v => (hD i v).le)⟩
  obtain ⟨P, -⟩ := h.aux_lem_5192 0
  have key : ∀ r : ℕ, ((r + 1) * finrank K⟮t⟯ F : ℤ) ≤ r * H.degree + C.degree + 1 := fun r => by
    have := h.aux_lem_142 (r • H + C)
    have aux_sym_2187 := aux_lem_451 (aux_lem_150 h.tr b.linearIndependent (r + 1)) (D := r • H + C) fun q =>
      aux_mem_lem_1376 (exp_iff_lem_10.2 fun v => by
        rw [map_pow, Finsupp.smul_apply, exp_nsmul, hH v]
        exact (pow_le_pow_left' (le_max_right _ _) _).trans
          (pow_le_pow_right' (le_max_left _ _) (Nat.lt_succ_iff.1 q.1.2))) (hC _)
    have aux_sym_3490 := h.aux_le_lem_5832 (r • H + C) (E := r • H + C + aux_sym_283 P)
      (add_nonneg (add_nonneg (nsmul_nonneg hH.aux_sym_189 r) C0) (Finsupp.single_nonneg.2 zero_le_one))
    rw [sub_add_cancel_left, aux_sym_284.eq_1 (-_), aux_eq_lem_15754 h P] at aux_sym_3490
    simp only [Fintype.card_prod, Fintype.card_fin] at aux_sym_2187
    simp only [finrank_bot, map_add, map_nsmul, Finsupp.degree_single, nsmul_eq_mul] at aux_sym_3490
    zify at aux_sym_2187
    omega
  by_contra! e
  have aux_sym_5336 := key (C.degree + 1).toNat
  have aux_sym_5555 := aux_le_lem_931 C0
  have aux_sym_3657 := aux_le_lem_931 hH.aux_sym_189
  rw [Int.toNat_of_nonneg (by omega)] at aux_sym_5336
  have aux_sym_9236 := mul_le_mul_of_nonneg_left (Int.add_one_le_iff.2 e) (by omega : 0 ≤ C.degree + 1 + 1)
  linarith

theorem AuxNs4528.aux_eq_zero_lem_1751 (h : AuxNs4528 K t) {f : F} {D : aux_sym_4569 K F} (hD : expDef f D) : D.degree = 0 := by
  rcases aux_sym_3192 K f with ⟨a, rfl⟩ | k
  · rw [show D = 0 from Finsupp.ext fun v => by
      simpa [v.2.2 a fun e => aux_lem_32442 h hD (by simp [e])] using (hD v).symm, map_zero]
  have h1 := (h.aux_lem_16489 k).finrank_eq_lem_58 (aux_lem_32375 hD)
  have h2 := (h.aux_lem_16489 k).aux_decl_130.finrank_eq_lem_58 (aux_lem_32375 (aux_lem_267 hD))
  rw [aux_decl_76 (inv_mem (mem_adjoin_simple_self K f))
    (by simpa using inv_mem (mem_adjoin_simple_self K f⁻¹)), ← h1] at h2
  rw [show D = - -D ⊔ 0 - -D ⊔ 0 from Finsupp.ext fun v => by simp, map_sub, h2, sub_self]

theorem AuxNs4528.aux_eq_lem_15831 (h : AuxNs4528 K t) {D : aux_sym_4569 K F} (hD : D.degree < 0) : aux_sym_2217 D = ⊥ := by
  refine eq_bot_iff.2 fun f hf => by_contra fun e => ?_
  obtain ⟨E, hE⟩ := h.aux_lem_33464 (f := f) e
  have := aux_le_lem_931 (D := D + E) fun v => by
    have := exp_iff_lem_10.1 hf v
    rw [hE v, exp_le_exp] at this
    simp
    omega
  rw [map_add, h.aux_eq_zero_lem_1751 hE] at this
  omega

theorem AuxNs4528.aux_lem_3523 (h : AuxNs4528 K t) {D : aux_sym_4569 K F} (hD : -1 ≤ D.degree) : (aux_sym_284 D : ℤ) ≤ D.degree + 1 := by
  obtain ⟨P, -⟩ := h.aux_lem_5192 0
  have := h.aux_le_lem_5832 D (E := Finsupp.single P (D.degree + 1))
    (Finsupp.single_nonneg.2 (by omega))
  rw [aux_sym_284.eq_1 (D - _), h.aux_eq_lem_15831 (by simp)] at this
  simpa using this

theorem linear_map_eq_lem_31 {f : F} (hf : f ≠ 0) {D : aux_sym_4569 K F} (hD : expDef f D) (E : aux_sym_4569 K F) :
    aux_sym_2217 (E - D) = (aux_sym_2217 E).map (LinearMap.mulLeft K f) := by
  ext g
  refine ⟨fun h => ⟨f⁻¹ * g, ?_, mul_inv_cancel_left₀ hf g⟩, ?_⟩
  · simpa using aux_mem_lem_1376 (exp_iff_lem_10.2 fun v => (aux_lem_267 hD v).le : f⁻¹ ∈ aux_sym_2217 (- -D)) h
  · rintro ⟨g, h, rfl⟩
    rw [sub_eq_neg_add]
    exact aux_mem_lem_1376 (exp_iff_lem_10.2 fun v => (hD v).le) h

theorem finsupp_sum_eq_lem_5 {X : Type} {D : X →₀ ℤ} (hD : 0 ≤ D) {N : ℕ} (hN : D.degree = N) :
    ∃ y : Fin N → X, D = ∑ j, Finsupp.single (y j) 1 := by
  obtain ⟨M, y, rfl⟩ : ∃ (M : ℕ) (y : Fin M → X), D = ∑ j, Finsupp.single (y j) 1 :=
    aux_sym_294 (p := fun D : X →₀ ℤ => ∃ (M : ℕ) (y : Fin M → X), D = ∑ j, Finsupp.single (y j) 1)
      ⟨0, Fin.elim0, rfl⟩ (fun E P _ ⟨M, y, e⟩ =>
        ⟨M + 1, Fin.cons P y, by simp [Fin.sum_univ_succ, e, add_comm]⟩) hD
  obtain rfl : M = N := by simpa using hN
  exact ⟨y, rfl⟩

theorem aux_lem_11301 (h : AuxNs4528 K t) (a : K) : AuxNs4528 K (t - algebraMap K F a) :=
  h.aux_lem_16489 fun e => h.tr (by simpa using e.add (isAlgebraic_algebraMap a))

theorem AuxNs4528.aux_lem_6398 (h : AuxNs4528 K t) {S : Set K} (hS : S.Finite) :
    {P : aux_sym_360 K F | P.ev t ∈ S}.Finite := by
  refine ((aux_sym_8168 h.aux_decl_130).union (hS.biUnion fun a _ => aux_sym_8168 (aux_lem_11301 h a))).subset
    fun P hP => ?_
  rcases lt_or_ge 1 (P.1 t) with e | e
  · refine Or.inl (?_ : P.1 t⁻¹ < 1)
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ e
  · exact Or.inr (Set.mem_biUnion hP (h.aux_lem_12156 P e))

end aux_sym_6463.V.IntermediateFieldValuationNs10

end
