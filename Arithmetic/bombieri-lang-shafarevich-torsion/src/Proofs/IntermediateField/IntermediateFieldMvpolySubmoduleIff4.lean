import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace23
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe
set_option autoImplicit false

namespace AuxNs6005.AuxNs4693
open MvPolynomial IntermediateField aux_sym_10583 aux_sym_10583.aux_sym_5787 AuxNs AuxNs5267 AuxNs5267.AuxNs5404 AuxNs3482 Pointwise
open Fintype (card)
attribute [local irreducible] AuxNs3482.aux_sym_8248
section
variable {k L ι ι' : Type} [Field k] [Field L] [Algebra k L] {x : ι → L}

theorem mvpoly_submodule_iff_lem_3 {n : ℕ} {a : L} :
    a ∈ Submodule.span k (Set.range x) ^ n ↔ ∃ P : MvPolynomial ι k, P.IsHomogeneous n ∧ aeval x P = a := by
  have : Submodule.span k (Set.range x) = (homogeneousSubmodule ι k 1).map (aeval x : MvPolynomial ι k →ₐ[k] L).toLinearMap := by
    rw [homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp]
    congr 2
    ext i
    simp
  rw [this, ← Submodule.map_pow, homogeneousSubmodule_one_pow]
  rfl
theorem aux_lem_451 [Fintype ι] [Fintype ι'] {n : ℕ} {A : ι' → MvPolynomial ι k} (h : ∀ j, (A j).IsHomogeneous n)
    (li : LinearIndependent k fun j => aeval x (A j)) : card ι' ≤ card ι ^ n := by
  classical
  refine (linearIndependent_le_span_aux' _ li ((Finset.univ.image x ^ n : Finset L) : Set L) ?_).trans ?_
  · rintro _ ⟨j, rfl⟩
    rw [Finset.coe_pow, ← Submodule.span_pow, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact mvpoly_submodule_iff_lem_3.2 ⟨_, h j, rfl⟩
  · exact (Fintype.card_of_finset' _ fun _ => Iff.rfl).trans_le (Finset.card_pow_le.trans (Nat.pow_le_pow_left Finset.card_image_le n))
theorem aux_iff_lem_2 : Top k x ↔ adjoin k (Set.range x) = ⊤ := by
  refine ⟨fun h => top_le_iff.1 fun b _ => ?_, fun h b => ?_⟩
  · obtain ⟨G, H, -, e⟩ := h b
    exact (mem_adjoin_range_iff k x b).2 ⟨G, H, e⟩
  · obtain ⟨G, H, e⟩ := (mem_adjoin_range_iff k x b).1 (h.ge mem_top)
    by_cases h0 : aeval x H = 0
    · exact ⟨0, 1, by simp, by simp [e, h0]⟩
    · exact ⟨G, H, h0, e⟩
theorem aux_sym_7269 (U : Submodule k L) (φ : L →ₗ[k] L) (δ : ℕ) : ∃ V ≤ U, V.map φ ≤ V ^ δ ∧ ∀ W ≤ U, W.map φ ≤ W ^ δ → W ≤ V :=
  ⟨sSup {W | W ≤ U ∧ W.map φ ≤ W ^ δ}, sSup_le fun _ h => h.1, Submodule.map_le_iff_le_comap.2 (sSup_le fun _ h =>
    Submodule.map_le_iff_le_comap.1 (h.2.trans (pow_le_pow_left' (le_sSup h) δ))), fun _ a b => le_sSup ⟨a, b⟩⟩
theorem aux_sym_288 {Y : Set (ι → k)} (V : Submodule k L) [Module.Finite k V] (aux_sym_6589 : ∀ p ∈ Y, ∀ b ∈ V, ∃ c, (b, c) ∈ aux_sym_9184 x p)
    (hd : ∀ b ∈ V, b ≠ 0 → ∃ p ∈ Y, ∀ c, (b, c) ∈ aux_sym_9184 x p → c ≠ 0) : ∃ (n : ℕ) (w : Module.Basis (Fin n) k V) (p : Fin n → ι → k),
    ∀ i, p i ∈ Y ∧ ∀ b : V, ((b : L), w.repr b i) ∈ aux_sym_9184 x (p i) := by
  let S : Set (V →ₗ[k] k) := {f | ∃ p ∈ Y, ∀ b : V, ((b : L), f b) ∈ aux_sym_9184 x p}
  have h1 : Submodule.span k S = ⊤ := Submodule.span_eq_top_of_ne_zero fun b hb => by
    let β := Module.finBasis k V
    obtain ⟨p, hp, a2⟩ := hd b b.2 fun e => hb (Subtype.ext e)
    choose z a1 using fun j => aux_sym_6589 p hp _ (β j).2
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
theorem aux_le_lem_9871 [Fintype ι] {L' : Type} [Field L'] [Algebra k L'] {z : ι → L'} (h : aux_sym_407 k x ≤ aux_sym_407 k z) : aux_sym_10004.K.aux_sym_332 k z ≤ aux_sym_10004.K.aux_sym_332 k x := by
  obtain ⟨I, -, a, b⟩ := aux_sym_10004.K.aux_lem_44 (k := k) z (J := ∅) algebraicIndependent_empty_type
  have := aux_sym_10004.K.aeval_of_mvpoly_lem_58 h (fun i : I => X i.1) (by simpa using a)
  exact (aux_sym_10004.K.aux_sym_8621 b).trans ((aux_sym_10004.K.aux_sym_5565 _).trans ((aux_sym_10004.K.aux_iff_lem_877.1 this).trans (aux_sym_10004.K.aux_sym_8621 fun i => aux_sym_10004.K.aux_sym_553 _ _)))

variable [Fintype ι] [IsAlgClosed k] [CharZero k] (h : Top k x) (hh : Hom (aux_sym_407 k x)) {l : ι} (hl : x l ≠ 0)
include h hh hl
theorem aux_sym_5638 {r : ℕ} {w : ι' → L} (hw : ∀ j, w j ∈ B k x (r + 1)) : Hom (aux_sym_407 k w) := fun P hP j => eq_zero_of_mvpoly_lem_3 (fun c hc => by
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c r.succ_pos
  replace hc : c ≠ 0 := fun h => hc (by simp [h])
  obtain ⟨s, hs⟩ := h.aux_sym_226 hh hc
  rw [map_pow, ← funext fun j => h.eq_of_alg_hom_lem_69 hh hl s ((map_ne_zero _).2 hc) hs (hw j), ← comp_aeval_apply,
    show aeval w P = 0 from hP, map_zero]) j
theorem aux_decl_96 {δ : ℕ} (φ : L →ₐ[k] L) (τ : k →+* k) (ψ : L →+* L) (aux_sym_5404 : ∀ c, ψ (algebraMap k L c) = algebraMap k L (τ c))
    (aux_sym_9087 : ∀ i, ψ (x i) = x i) (p1 : ∀ i, φ (x i) ∈ B k x δ) (p2 : ∀ i, x i ^ δ ∈ B k (fun j => φ (x j)) 1)
    (c2 : ∀ i j, ψ (φ (x i)) * φ (x j) = ψ (φ (x j)) * φ (x i)) : ∃ u : k, ∀ b ∈ B k x 1, φ (ψ b) = u • ψ (φ b) := by
  have hx : x ≠ 0 := Function.ne_iff.2 ⟨l, hl⟩
  have c1 := (map_ne_zero φ).2 hl
  have c0 := (map_ne_zero ψ).2 c1
  have aux_sym_7089 : ∀ a ∈ adjoin k (aux_sym_138 x), ψ (φ a) = φ (ψ a) := aux_eq_lem_6709 (ψ.comp φ.toRingHom) (φ.toRingHom.comp ψ)
    (fun c => by show ψ (φ _) = φ (ψ _); rw [φ.commutes, aux_sym_5404, φ.commutes]) fun i i' => by
      show ψ (φ _) = φ (ψ _)
      by_cases h0 : x i' = 0
      · simp [h0]
      have c1 := (map_ne_zero φ).2 h0
      rw [map_div₀, map_div₀, map_div₀, aux_sym_9087, aux_sym_9087, map_div₀, div_eq_div_iff ((map_ne_zero ψ).2 c1) c1]
      exact (c2 i i').trans (mul_comm _ _)
  have aux_sym_7635 : IsIntegral (⊥ : Subalgebra k L) (φ (x l) / ψ (φ (x l))) := of_subalgebra_lem_16 _ fun O hO _ => by
    obtain ⟨m, m0, m1⟩ := aux_lem_165 O (a := fun j => ψ (φ (x j))) (Function.ne_iff.2 ⟨l, c0⟩)
    obtain ⟨i, hi⟩ := aux_sym_7997 hx (p1 m) O hO
    have := mem_of_ring_hom_alg_hom_lem_5 ψ (fun c => ⟨_, aux_sym_5404 c⟩) (Function.ne_iff.2 ⟨l, c1⟩) (p2 i) O hO
    rw [map_pow ψ, aux_sym_9087, pow_one, m1] at this
    rw [(div_eq_div_iff c0 m0).2 ((mul_comm _ _).trans ((c2 m l).trans (mul_comm _ _))), ← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hi.trans this) zero_le
  obtain ⟨u, hu⟩ := minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k
    (minpoly.irreducible (isIntegral_trans (R := k) _ aux_sym_7635)))
  refine ⟨u, fun b hb => ?_⟩
  have := aux_sym_7089 _ (h.aux_mem_lem_1547 hh hl hb (submodule_le_lem_2 (Submodule.subset_span ⟨l, rfl⟩)))
  rw [map_div₀, map_div₀, map_div₀, map_div₀, aux_sym_9087, div_eq_div_iff c0 c1] at this
  rw [Algebra.smul_def, hu, div_mul_eq_mul_div, eq_div_iff c0, ← this, mul_comm]
end

theorem aux_iff_lem_145 {a : aux_sym_7787} : (∃ q : ℚ, a = q) ↔ ∀ τ : aux_sym_7787 ≃+* aux_sym_7787, τ.toRingHom a = a := by
  refine ⟨fun ⟨q, e⟩ τ => by rw [e, map_ratCast], fun h => ?_⟩
  obtain ⟨q, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) a).2 fun t => h t.toRingEquiv
  exact ⟨q, e.symm.trans (eq_ratCast _ q)⟩
theorem aux_sym_9569 {x c y : ℕ} (h : c ≤ Q.T 20 y) (h' : y ≤ 3 * x) : x ^ c ≤ T 6 x := aux_decl_769 6 0 ((Le.aux_decl_256 (aux_le_lem_4708 _ _)).pow (.aux_sym_224 h
  ((((Le.mul Le.aux_sym_373 (Le.aux_decl_256 (aux_le_lem_4708 _ _))).aux_sym_224 h').add Le.aux_sym_373).pow ((Le.mul (a := 1024) (b := 1024) Le.aux_sym_373 Le.aux_sym_373).aux_sym_224 (by norm_num)))))
theorem aux_sym_3939 {L ι κ : Type} [Field L] [Algebra aux_sym_7787 L] [Fintype ι] [Fintype κ] {x : ι → L} {S : Set (MvPolynomial ι aux_sym_7787)} {R : ℕ}
    (two : 2 ≤ R) (d : aux_sym_10004.K.AuxNs6552 S R) (t : aux_sym_10004.K.Top S x) {A : κ → MvPolynomial ι aux_sym_7787} (hA : ∀ j, (A j).totalDegree ≤ R) (l : card ι ≤ R) (l' : card κ ≤ R) :
    ∃ I : Finset κ, aux_sym_9203 aux_sym_7787 (T 6 R) (fun i : I => aeval x (A i)) fun j => aeval x (A j) := by
  obtain ⟨I, -, a, b⟩ := aux_sym_10004.K.aux_lem_44 (k := aux_sym_7787) (fun j => aeval x (A j)) (J := ∅) algebraicIndependent_empty_type
  have n : card I ≤ R := (Fintype.card_subtype_le _).trans l'
  refine ⟨I, a, aux_decl_769 1 0 ((Le.aux_decl_256 (aux_sym_8093 0)).add (Le.aux_decl_256 (aux_sym_8093 0))), fun j => ?_⟩
  obtain ⟨c, c1, g⟩ := aux_sym_10004.K.AuxNs76.aux_lem_14115 ι (Option I)
  have e : (fun o : Option I => aeval x (o.elim (A j) fun i => A i)) = fun o => o.elim (aeval x (A j)) fun i => aeval x (A i) :=
    funext fun o => by cases o <;> rfl
  obtain ⟨χ, x1, aux_sym_9368, aux_sym_9616⟩ := g R S L x (fun o => o.elim (A j) fun i => A i) two d t (fun o => by cases o <;> exact hA _) fun i =>
    (AlgebraicIndependent.option_iff.1 (e ▸ i)).2 (b j)
  exact ⟨χ, x1, aux_sym_9368.trans (aux_sym_9569 c1 (by rw [Fintype.card_option]; omega)), e ▸ aux_sym_9616⟩

variable {M κ δ k G : ℕ} {D : aux_sym_9860 M κ δ} (ok : D.AuxNs149 k G)
include ok
theorem den {H : AuxStruct153 M aux_sym_7787} {e : ℕ} (h : H.IsHomogeneous e) (l : e ≤ G) (z : ∀ p ∈ D.P G, aeval p H = 0) : H ∈ D.I := by_contra fun n =>
  let ⟨p, a, b⟩ := ok.dense H ⟨n, e, l, h⟩; b (z p a)
theorem aux_sym_7594 (l : k ≤ G) (τ : aux_sym_7787 ≃+* aux_sym_7787) {P : AuxStruct153 M aux_sym_7787} (hP : P ∈ D.I) : MvPolynomial.map τ.toRingHom P ∈ D.I := by
  haveI := D.prime
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := aux_sym_7787) D.I, mem_vanishingIdeal_iff]
  intro v aux_sym_6589
  have s := aux_sym_1933 τ.toRingHom τ.toRingHom (fun _ => rfl) (x := fun i => τ.symm (v i)) (y := v) fun i => τ.apply_symm_apply _
  rw [← s, map_eq_zero]
  refine ok.cut _ (fun H m d => (map_eq_zero τ.toRingHom).1 ((s H).trans (aux_sym_6589 _ ?_))) hP
  rw [← sum_homogeneousComponent H, map_sum]
  refine sum_mem fun j hj => den ok ((homogeneousComponent_isHomogeneous j H).map _)
    ((Nat.le_of_lt_succ (Finset.mem_range.1 hj)).trans (d.trans l)) fun p hp => ?_
  rw [← aux_sym_1933 τ.toRingHom τ.toRingHom (fun _ => rfl) fun i => aux_iff_lem_145.1 (hp.2.2.1 i) τ, map_eq_zero]
  exact hp.2.1 (D.hom H m j)
theorem top {L : Type} [Field L] [Algebra aux_sym_7787 L] {x : Fin (M + 1) → L} (e : aux_sym_407 aux_sym_7787 x = D.I) :
    aux_sym_10004.K.Top {P ∈ D.I | P.totalDegree ≤ k} x := ⟨fun _ m => e.ge m.1, fun _ _ _ _ z o _ => aux_le_lem_9871 (e.le.trans fun P m => by
  haveI : (aux_sym_407 aux_sym_7787 z).IsPrime := RingHom.ker_isPrime _
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := aux_sym_7787) (aux_sym_407 aux_sym_7787 z), mem_vanishingIdeal_iff]
  exact fun v aux_sym_6589 => ok.cut v (fun H a b => aux_sym_6589 H (o H ⟨a, b⟩)) m)⟩
end AuxNs6005.AuxNs4693
