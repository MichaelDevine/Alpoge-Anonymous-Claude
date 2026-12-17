import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEq3
set_option autoImplicit false

namespace AuxNs5267.AuxNs5404
open MvPolynomial IntermediateField aux_sym_10583 aux_sym_10583.aux_sym_5787
noncomputable section
variable {k L L' ι ι' : Type} [Field k] [Field L] [Field L'] [Algebra k L] {x : ι → L} {p : ι → k}

def aux_sym_9184 (x : ι → L) (p : ι → k) : Subalgebra k (L × k) where
  carrier := {b | ∃ G H : MvPolynomial ι k, aeval p H ≠ 0 ∧ aeval x H * b.1 = aeval x G ∧ aeval p H * b.2 = aeval p G}
  mul_mem' := by
    rintro a b ⟨G, H, h1, h2, h3⟩ ⟨G', H', h_step_48525, h2', h_step_54981⟩
    refine ⟨G * G', H * H', by rw [map_mul]; exact mul_ne_zero h1 h_step_48525, ?_, ?_⟩
    · rw [map_mul, map_mul, ← h2, ← h2', Prod.fst_mul]; ring
    · rw [map_mul, map_mul, ← h3, ← h_step_54981, Prod.snd_mul]; ring
  add_mem' := by
    rintro a b ⟨G, H, h1, h2, h3⟩ ⟨G', H', h_step_48525, h2', h_step_54981⟩
    refine ⟨G * H' + G' * H, H * H', by rw [map_mul]; exact mul_ne_zero h1 h_step_48525, ?_, ?_⟩
    · rw [map_add, map_mul, map_mul, map_mul, ← h2, ← h2', Prod.fst_add]; ring
    · rw [map_add, map_mul, map_mul, map_mul, ← h3, ← h_step_54981, Prod.snd_add]; ring
  algebraMap_mem' c := ⟨C c, 1, by simp, by simp, by simp⟩

theorem aux_sym_3469 (i : ι) : (x i, p i) ∈ aux_sym_9184 x p := ⟨X i, 1, by simp, by simp, by simp⟩
theorem aux_eq_lem_12336 (h : aux_sym_407 k x ≤ aux_sym_407 k p) {b : L} {c c' : k} (h1 : (b, c) ∈ aux_sym_9184 x p) (h2 : (b, c') ∈ aux_sym_9184 x p) : c = c' := by
  obtain ⟨G, H, a1, a2, a3⟩ := sub_mem h1 h2
  have : aeval p G = 0 := h (aeval_iff_lem_7.2 (by rw [← a2]; simp))
  rw [this, mul_eq_zero, or_iff_right a1] at a3
  exact sub_eq_zero.1 a3
theorem aeval_lem_50 {u : ι' → L} {z : ι' → k} (h : ∀ j, (u j, z j) ∈ aux_sym_9184 x p) (P : MvPolynomial ι' k) :
    (aeval u P, aeval z P) ∈ aux_sym_9184 x p := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C]; exact (aux_sym_9184 x p).algebraMap_mem a
  | add P Q hP hQ => rw [map_add, map_add]; exact add_mem hP hQ
  | mul_X P i hP => rw [map_mul, map_mul, aeval_X, aeval_X]; exact mul_mem hP (h i)
theorem aux_sym_3962 (h0 : aux_sym_407 k x ≤ aux_sym_407 k p) {u : ι' → L} {z : ι' → k} (h : ∀ j, (u j, z j) ∈ aux_sym_9184 x p) : aux_sym_407 k u ≤ aux_sym_407 k z :=
  fun P hP => aux_eq_lem_12336 h0 (aeval_lem_50 h P) (by rw [aeval_iff_lem_7.1 hP]; exact zero_mem _)
theorem aux_sym_1933 [Algebra k L'] (τ : k →+* k) (ψ : L →+* L') (h : ∀ c, ψ (algebraMap k L c) = algebraMap k L' (τ c)) {y : ι → L'}
    (hy : ∀ i, ψ (x i) = y i) (P : MvPolynomial ι k) : ψ (aeval x P) = aeval y (MvPolynomial.map τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [map_C, aeval_C, aeval_C, h]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, hP, map_X, aeval_X, hy]
theorem aux_lem_7174 (τ : k →+* k) (ψ : L →+* L) (h : ∀ P, ψ (aeval x P) = aeval x (MvPolynomial.map τ P)) (hp : ∀ i, τ (p i) = p i)
    {b : L} {c : k} (hb : (b, c) ∈ aux_sym_9184 x p) : (ψ b, τ c) ∈ aux_sym_9184 x p := by
  obtain ⟨G, H, a1, a2, a3⟩ := hb
  have e := aux_sym_1933 τ τ (fun _ => rfl) hp
  refine ⟨MvPolynomial.map τ G, MvPolynomial.map τ H, ?_, ?_, ?_⟩
  · rw [← e]; exact (map_ne_zero τ).2 a1
  · rw [← h, ← h, ← a2, map_mul]
  · rw [← e, ← e, ← a3, map_mul]

section
variable (h : Top k x) {Y : Set (ι → k)} (hY : ∀ p ∈ Y, aux_sym_407 k x ≤ aux_sym_407 k p) (hd : ∀ G ∉ aux_sym_407 k x, ∃ p ∈ Y, aeval p G ≠ 0)
include h hY hd
theorem Top.aux_ne_zero_lem_184 [Finite ι'] (u : ι' → L) {b : L} (hb : b ≠ 0) :
    ∃ p ∈ Y, ∃ z : ι' → k, (∀ j, (u j, z j) ∈ aux_sym_9184 x p) ∧ ∀ c, (b, c) ∈ aux_sym_9184 x p → c ≠ 0 := by
  haveI := Fintype.ofFinite ι'
  choose G H h1 h2 using fun o : Option ι' => h (o.elim b⁻¹ u)
  obtain ⟨p, hp, h3⟩ := hd (∏ o, H o) (by rw [aeval_iff_lem_7, map_prod]; exact Finset.prod_ne_zero_iff.2 fun o _ => h1 o)
  rw [map_prod, Finset.prod_ne_zero_iff] at h3
  have h4 : ∀ o : Option ι', (o.elim b⁻¹ u, aeval p (G o) / aeval p (H o)) ∈ aux_sym_9184 x p := fun o =>
    ⟨G o, H o, h3 o (Finset.mem_univ _), by rw [h2 o]; exact mul_div_cancel₀ _ (h1 o), mul_div_cancel₀ _ (h3 o (Finset.mem_univ _))⟩
  refine ⟨p, hp, _, fun j => h4 (some j), fun c hc h0 => ?_⟩
  have h5 : (b * b⁻¹, c * _) ∈ aux_sym_9184 x p := mul_mem hc (h4 none)
  rw [mul_inv_cancel₀ hb, h0, zero_mul] at h5
  exact zero_ne_one (aux_eq_lem_12336 (hY p hp) h5 (one_mem _))

theorem Top.aux_sym_288 (V : Submodule k L) [Module.Finite k V] : ∃ (n : ℕ) (w : Module.Basis (Fin n) k V) (p : Fin n → ι → k),
    ∀ i, p i ∈ Y ∧ ∀ b : V, ((b : L), w.repr b i) ∈ aux_sym_9184 x (p i) := by
  let S : Set (V →ₗ[k] k) := {f | ∃ p ∈ Y, ∀ b : V, ((b : L), f b) ∈ aux_sym_9184 x p}
  have h1 : Submodule.span k S = ⊤ := Submodule.span_eq_top_of_ne_zero fun b hb => by
    let β := Module.finBasis k V
    obtain ⟨p, hp, z, a1, a2⟩ := h.aux_ne_zero_lem_184 hY hd (fun j => (β j : L)) (b := b) fun e => hb (Subtype.ext e)
    have a3 : ∀ b : V, ((b : L), β.constr k z b) ∈ aux_sym_9184 x p := fun b => by
      have : (⊤ : Submodule k V) ≤ (Subalgebra.toSubmodule (aux_sym_9184 x p)).comap (V.subtype.prod (β.constr k z)) := by
        rw [← β.span_eq, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        show ((β j : L), β.constr k z (β j)) ∈ aux_sym_9184 x p
        rw [β.constr_basis]; exact a1 j
      exact this (Submodule.mem_top (x := b))
    exact ⟨β.constr k z, ⟨p, hp, a3⟩, a2 _ (a3 b)⟩
  obtain ⟨f, a1, a2, a3⟩ := Submodule.exists_fun_fin_finrank_span_eq k S
  choose p hp hp' using a1
  let β := Module.Basis.mk a3 (a2.trans h1).ge
  refine ⟨_, β.dualBasis.map (Module.evalEquiv k V).symm, p, fun i => ⟨hp i, fun b => ?_⟩⟩
  convert hp' i b using 2
  simp [β]
end

theorem aux_sym_4531 [Fintype ι] {r : ℕ} (hr : ∀ j, r ≤ j → ∀ n, B k x (j + n) ≤ B k x n * B k x j) {w : ι' → L}
    (hw : B k x r ≤ Submodule.span k (Set.range w)) (m : ℕ) :
    B k x (r * (m + 1)) ≤ (homogeneousSubmodule ι' k (m + 1)).map (aeval w : MvPolynomial ι' k →ₐ[k] L).toLinearMap := by
  have h1 : B k x r ≤ (homogeneousSubmodule ι' k 1).map (aeval w : MvPolynomial ι' k →ₐ[k] L).toLinearMap :=
    hw.trans (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact ⟨X j, isHomogeneous_X k j, aeval_X w j⟩))
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    rw [Nat.mul_succ]
    refine (hr _ (Nat.le_mul_of_pos_right _ m.succ_pos) r).trans ((mul_le_mul' h1 ih).trans (Submodule.mul_le.2 ?_))
    rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
    exact ⟨Q * P, IsHomogeneous.mul hQ hP, (map_mul (aeval w) Q P).trans (mul_comm _ _)⟩

theorem aux_sym_308 [IsAlgClosed k] [Fintype ι] (hh : Hom (aux_sym_407 k x)) (hx : x ≠ 0) {δ : ℕ} {F : ι → MvPolynomial ι k}
    (hF : ∀ j, (F j).IsHomogeneous δ) (nd : ∀ v : ι → k, aux_sym_407 k x ≤ aux_sym_407 k v → (fun j => aeval v (F j)) = 0 → v = 0) (i : ι) :
    x i ^ δ ∈ B k (fun j => aeval x (F j)) 1 := fun O hO => by
  obtain ⟨l, h1, h2⟩ := aux_lem_165 O hx
  have hu : ∀ i, (x l)⁻¹ * x i ∈ O := fun i => by
    rw [← O.valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_one₀ ((Valuation.pos_iff _).2 h1), ← h2]
    exact aux_le_lem_10472 O x i
  let ψ : MvPolynomial ι k →+* O :=
    (aeval (fun i => (x l)⁻¹ * x i) : MvPolynomial ι k →ₐ[k] L).toRingHom.codRestrict O (aux_sym_8037 hO hu)
  let J := (IsLocalRing.maximalIdeal O).comap ψ
  have aux_sym_5952 : ∀ P, P ∈ J ↔ O.valuation (aeval (fun i => (x l)⁻¹ * x i) P) < 1 := fun P => O.valuation_lt_one_iff (ψ P)
  obtain ⟨j, hj⟩ : ∃ j, F j ∉ J := by_contra fun hn => by
    have h3 : (X l : MvPolynomial ι k) ∈ J := by
      rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) J, mem_vanishingIdeal_iff]
      intro v aux_sym_6589
      rw [nd v (fun P hP => aux_sym_6589 P ((aux_sym_5952 P).2 (by
        rw [aeval_iff_lem_7.1 (of_mvpoly_lem_378 hh (fun _ _ h _ => h) _ hP), map_zero]; exact zero_lt_one)))
        (funext fun j => aux_sym_6589 _ (by_contra fun e => hn ⟨j, e⟩))]
      simp
    rw [aux_sym_5952, aeval_X, inv_mul_cancel₀ h1, map_one] at h3
    exact lt_irrefl _ h3
  rw [aux_sym_5952, not_lt, aeval_eq_of_mvpoly_lem_2 (hF j), map_mul, inv_pow, map_inv₀,
    one_le_inv_mul₀ ((Valuation.pos_iff _).2 (pow_ne_zero _ h1)), map_pow, ← h2] at hj
  rw [pow_one]
  exact (aux_mem_lem_2075 i δ O hO).trans (hj.trans (aux_le_lem_10472 O (fun j => aeval x (F j)) j))

theorem aux_le_lem_8484 {y : ι' → L} (h : ∀ i, IsIntegral (Algebra.adjoin k (Set.range y)) (x i)) :
    Algebra.trdeg k (MvPolynomial ι k ⧸ aux_sym_407 k x) ≤ Algebra.trdeg k (MvPolynomial ι' k ⧸ aux_sym_407 k y) := by
  rw [(aux_sym_8426.mvpoly_eq_lem_28 x).1, (aux_sym_8426.mvpoly_eq_lem_28 x).2, (aux_sym_8426.mvpoly_eq_lem_28 y).1, (aux_sym_8426.mvpoly_eq_lem_28 y).2]
  exact aux_sym_8426.aux_lem_12023 (by rintro _ ⟨i, rfl⟩; exact aux_sym_8426.aux_sym_4377 (h i))

theorem aux_eq_lem_12931 {y : ι → L} (h : ∀ i, IsIntegral (Algebra.adjoin k (Set.range y)) (x i)) (h1 : aux_sym_407 k x ≤ aux_sym_407 k y) {n : ℕ}
    (hn : Algebra.trdeg k (MvPolynomial ι k ⧸ aux_sym_407 k x) = n) : aux_sym_407 k y = aux_sym_407 k x := le_antisymm (fun g hg => by_contra fun a => by
  haveI : (aux_sym_407 k x).IsPrime := RingHom.ker_isPrime _
  haveI : (aux_sym_407 k y).IsPrime := RingHom.ker_isPrime _
  have := (add_le_add (aux_le_lem_8484 h) le_rfl).trans (aux_sym_8426.le_of_alg_hom_lem_40 (Ideal.Quotient.factorₐ k h1) (Ideal.Quotient.factor_surjective h1)
    (g := Ideal.Quotient.mk _ g) (fun h => a (Ideal.Quotient.eq_zero_iff_mem.1 h)) (Ideal.Quotient.eq_zero_iff_mem.2 hg))
  rw [hn] at this
  exact Nat.not_succ_le_self n (by exact_mod_cast this)) h1

theorem aux_sym_124 [Finite ι'] {w : ι' → L} (h : ∀ j, IsIntegral (Algebra.adjoin k (Set.range x)) (w j)) (v : ι → k) :
    {z : ι' → k | aux_sym_407 k (Sum.elim x w) ≤ aux_sym_407 k (Sum.elim v z)}.Finite := by
  have h1 : ∀ j, ∃ q : Polynomial (MvPolynomial ι k), q.Monic ∧ q.eval₂ (aeval x : MvPolynomial ι k →ₐ[k] L).toRingHom (w j) = 0 :=
    fun j => by
    obtain ⟨p, hm, hp⟩ := h j
    obtain ⟨q, a1, -, a2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := (aeval x : MvPolynomial ι k →ₐ[k] L).toRingHom)
      ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
        rw [Polynomial.coeff_map]; exact (Algebra.adjoin_range_eq_range_aeval k x).le (p.coeff n).2) (hm.map (algebraMap _ L))
    exact ⟨q, a2, by rw [← Polynomial.eval_map, a1, Polynomial.eval_map, hp]⟩
  choose q hm hq using h1
  have h2 : ∀ {K : Type} [Field K] [Algebra k K] (v : ι → K) (z : ι' → K) j, aeval (Sum.elim v z)
      ((q j).eval₂ (rename Sum.inl : MvPolynomial ι k →ₐ[k] MvPolynomial (ι ⊕ ι') k).toRingHom (X (.inr j))) =
      (q j).eval₂ (aeval v : MvPolynomial ι k →ₐ[k] K).toRingHom (z j) := fun {K} _ _ v z j => by
    refine (Polynomial.hom_eval₂ _ _ (aeval (Sum.elim v z) : MvPolynomial (ι ⊕ ι') k →ₐ[k] K).toRingHom _).trans ?_
    congr 1
    · exact MvPolynomial.ringHom_ext (by simp) (by simp)
    · simp
  refine (Set.Finite.pi' fun j => Polynomial.finite_setOf_isRoot
    ((hm j).map (aeval v : MvPolynomial ι k →ₐ[k] k).toRingHom).ne_zero).subset fun z hz j => ?_
  show Polynomial.eval _ _ = 0
  rw [Polynomial.eval_map, ← h2]
  exact hz (aeval_iff_lem_7.2 ((h2 x w j).trans (hq j)))

end
end AuxNs5267.AuxNs5404
