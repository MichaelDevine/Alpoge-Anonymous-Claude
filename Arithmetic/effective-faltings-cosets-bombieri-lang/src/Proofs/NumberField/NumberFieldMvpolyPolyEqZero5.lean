module
public import Proofs.Galois.GaloisIntermediateFieldNumberField31
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField MvPolynomial AuxNs3590 Pointwise

namespace AuxNs4302
variable (S : AuxNs1802) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

theorem aeval_eq_zero_of_mvpoly_lem {E : Type} [Field E] [Infinite E] {n : ℕ}
    (h : MvPolynomial (Fin n) E) (z : Fin n → E) (hz : ∀ t : E, t ≠ 0 → aeval (t • z) h = 0) (d : ℕ) :
    aeval z (homogeneousComponent d h) = 0 := by
  classical
  let c : ℕ → E := fun i => aeval z (homogeneousComponent i h)
  let f : Polynomial E := ∑ i ∈ Finset.range (h.totalDegree + 1), Polynomial.C (c i) * Polynomial.X ^ i
  have hf : f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := {t : E | t ≠ 0}) ?_ ?_
    · intro t ht
      simp only [Set.mem_setOf_eq, Polynomial.IsRoot, f, Polynomial.eval_finset_sum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← hz t ht]
      conv_rhs => rw [← sum_homogeneousComponent h]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [AuxNs6160.aeval_eq_of_mvpoly_lem_114 (homogeneousComponent_isHomogeneous i h), mul_comm]
    · exact Set.infinite_of_finite_compl ((Set.finite_singleton (0 : E)).subset fun t ht => by simpa using ht)
  by_cases hd : d ≤ h.totalDegree
  · have := congrArg (fun g => Polynomial.coeff g d) hf
    simpa [f, c, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Nat.lt_succ_of_le hd] using this
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]

theorem aeval_iff_of_mvpoly_lem_7 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.AuxStruct13 M}
    {x y : Fin (S.r + 1) → M} (hx : P.AuxNs346 x) (hy : P.AuxNs346 y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.aux_lem_11091 hy
  rw [AuxNs6160.aeval_eq_of_mvpoly_lem_114 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem aux_eq_lem_9235 (c : S.G.AuxStruct13 S.E) : S.const S.E c = c := by
  have := S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k S.E S.E) (AuxStruct13.aux_lem_21389 c)
  simp only [IsScalarTower.toAlgHom_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact AuxStruct13.AuxNs346.ext this (AuxStruct13.aux_lem_21389 c)

theorem aux_lem_8037 {A : Set (S.G.AuxStruct13 S.E)} {δ : S.G.AuxStruct13 K} (h : S.mvpolyAevalDef_87 A δ) (b : S.G.AuxStruct13 S.E) :
    S.mvpolyAevalDef_87 ((· + b) '' A) (δ + S.const K b) := by
  intro q e hq h_step_17180
  have h_step_50782 : ∀ p ∈ A, aeval (p + b).1.rep q = 0 := fun p hp => h_step_17180 _ ⟨p, hp, rfl⟩
  set y := (-b).1.rep
  have h_step_15471 : (S.const K (-b)).AuxNs346 fun l => algebraMap S.E K (y l) := by
    have := S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (AuxStruct13.aux_lem_21389 (-b))
    simpa [AuxNs1802.const] using this
  obtain ⟨j, l₀, hjl⟩ := S.G.complete K δ _ _ _ (AuxStruct13.aux_lem_21389 δ) h_step_15471
  let g : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l =>
    aeval (Sum.elim X fun m => C (y m)) (S.G.law j l)
  have hg : ∀ {M : Type} [CommRing M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
      (z : Fin (S.r + 1) → M) (l), aeval z (g l) = aeval (Sum.elim z fun m => algebraMap S.E M (y m)) (S.G.law j l) := by
    intro M _ _ _ _ z l
    have := AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5
      ((aeval z : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] M).restrictScalars S.k)
      (Sum.elim X fun m => C (y m)) (S.G.law j l)
    refine this.symm.trans (congrArg (fun w => aeval w (S.G.law j l)) (funext fun s => ?_))
    cases s <;> simp
  have h_step_2060 : ∀ p ∈ A, ∀ t : S.E, t ≠ 0 → aeval (t • p.1.rep) (bind₁ g q) = 0 := by
    intro p hp t ht
    rw [aeval_bind₁]
    simp only [hg, Algebra.algebraMap_self, RingHom.id_apply]
    by_cases hw : ∃ l, aeval (Sum.elim (t • p.1.rep) y) (S.G.law j l) ≠ 0
    · obtain ⟨l, hl⟩ := hw
      have hs := S.G.sound S.E p (-b) _ _ ((AuxStruct13.aux_lem_21389 p).smul ht) (AuxStruct13.aux_lem_21389 (-b)) j l hl
      have hs' : (p + b).AuxNs346 fun l => aeval (Sum.elim (t • p.1.rep) y) (S.G.law j l) := by
        rw [← sub_neg_eq_add]
        exact hs
      exact (aeval_iff_of_mvpoly_lem_7 S (AuxStruct13.aux_lem_21389 _) hs' hq).1 (h_step_50782 p hp)
    · push_neg at hw
      rw [show (fun l => aeval (Sum.elim (t • p.1.rep) y) (S.G.law j l)) = 0 from funext hw]
      have h0 := AuxNs6160.aeval_eq_of_mvpoly_lem_114 hq (0 : S.E) (p + b).1.rep
      rwa [zero_smul, h_step_50782 p hp, mul_zero] at h0
  have hδ : aeval δ.1.rep (bind₁ g q) = 0 := by
    rw [← sum_homogeneousComponent (bind₁ g q), map_sum]
    exact Finset.sum_eq_zero fun d _ => h _ d (homogeneousComponent_isHomogeneous d _) fun p hp =>
      aeval_eq_zero_of_mvpoly_lem _ _ (h_step_2060 p hp) d
  rw [aeval_bind₁] at hδ
  simp only [hg] at hδ
  have hs := S.G.sound K δ _ _ _ (AuxStruct13.aux_lem_21389 δ) h_step_15471 j l₀ hjl
  have hs' : (δ + S.const K b).AuxNs346 fun l =>
      aeval (Sum.elim δ.1.rep fun m => algebraMap S.E K (y m)) (S.G.law j l) := by
    rw [← sub_neg_eq_add, ← map_neg]
    exact hs
  exact (aeval_iff_of_mvpoly_lem_7 S hs' (AuxStruct13.aux_lem_21389 _) hq).1 hδ

theorem aux_mem_lem_1189 {P : S.G.AuxStruct13 K} {u : S.G.AuxStruct13 S.E}
    (h : P.AuxNs3351 S.E (P + S.const K u)) : u ∈ S.aux_sym_9847 P := by
  rw [AuxNs1802.aux_iff_lem_1318]
  intro x hx
  have h2 := AuxNs1802.IntermediateFieldNumberFieldNs17.aux_lem_4870 S hx u
  rw [aux_eq_lem_9235] at h2
  exact fun q e hq h0 => h2 q e hq (h q e hq h0)

end AuxNs4302

theorem aux_lem_30111 : AuxNs4302 := by
  intro S K _ _ _ _ P _
  refine ⟨fun p hp => ?_, fun A U hA hU => ⟨fun p hp => hA.1 hp.1, ?_⟩⟩
  · rw [AuxNs1802.aux_iff_lem_1318]
    intro x hx
    have h1 := AuxNs4302.aux_lem_8037 S hp x
    rw [AuxNs4302.aux_eq_lem_9235] at h1
    have h2 : S.mvpolyAevalDef_87 (S.aux_sym_2671 P) (p + x) := fun q e hq h_step_17180 => h1 q e hq (by
      rintro s ⟨b, hb, rfl⟩
      exact h_step_17180 _ (by show b + x ∈ S.aux_sym_2671 P; rw [add_comm]; exact (S.aux_iff_lem_1318 P b).1 hb x hx))
    rw [AuxNs1802.aux_iff_lem_537] at h2
    rw [add_comm]
    exact h2
  · classical
    have key : ∀ u ∈ U, ∃ (g : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), g.IsHomogeneous e ∧
        (∀ p ∈ S.aux_sym_2671 P, p + u ∈ S.aux_sym_2671 P → aeval p.1.rep g = 0) ∧ aeval P.1.rep g ≠ 0 := by
      intro u hu
      by_contra aux_sym_8036
      push_neg at aux_sym_8036
      apply hU u hu
      apply AuxNs4302.aux_mem_lem_1189 S
      have aux_sym_5944 : S.mvpolyAevalDef_87 {p | p ∈ S.aux_sym_2671 P ∧ p + u ∈ S.aux_sym_2671 P} P := fun q e hq h_step_17180 =>
        aux_sym_8036 q e hq fun p hp hpu => h_step_17180 p ⟨hp, hpu⟩
      have h1 := AuxNs4302.aux_lem_8037 S aux_sym_5944 u
      rw [← AuxNs1802.aux_iff_lem_537]
      exact fun q e hq h_step_17180 => h1 q e hq (by rintro s ⟨p, hp, rfl⟩; exact h_step_17180 _ hp.2)
    choose! g e hg h_step_25692 h_step_12339 using key
    intro f d hf h_step_17180
    have aux_sym_8200 := hA.2 (f * ∏ u ∈ U, g u) (d + ∑ u ∈ U, e u)
      (hf.mul (IsHomogeneous.prod _ _ _ fun u hu => hg u hu)) (by
        intro p hp
        rw [map_mul, map_prod]
        by_cases h_step_47421 : ∀ u ∈ U, p + u ∉ S.aux_sym_2671 P
        · rw [h_step_17180 p ⟨hp, h_step_47421⟩, zero_mul]
        · push_neg at h_step_47421
          obtain ⟨u, hu, hpu⟩ := h_step_47421
          rw [Finset.prod_eq_zero hu (h_step_25692 u hu p (hA.1 hp) hpu), mul_zero])
    rw [map_mul, map_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at aux_sym_8200
    rcases aux_sym_8200 with h | ⟨u, hu, h⟩
    · exact h
    · exact absurd h (h_step_12339 u hu)

end AuxNs3019.AuxNs3294
