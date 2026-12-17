import Proofs.Galois.GaloisIntermediateFieldPlaceNeZero
import Proofs.Derivation.DerivationList
set_option autoImplicit false
set_option maxSynthPendingDepth 3


namespace aux_sym_10583
open MvPolynomial IntermediateField Filter AuxNs ENNReal
noncomputable section

structure AuxNs3324 (S : aux_sym_10109 aux_sym_7787) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] where
  w : ℕ → S.ι → Ω
  on : ∀ u, S.aux_sym_7508 (w u)
  app : ∀ u, S.aux_sym_387 (w (u + 1)) = w u
  hom : ∀ u, Hom (aux_sym_407 aux_sym_7787 (w u))
  alg : Algebra.IsAlgebraic (S.aux_sym_4696 (w 0)) Ω
  Z : Finset Ω
  fld_2964 : ∀ z ∈ Z, IsAlgebraic (adjoin aux_sym_7787 (aux_sym_138 (w 0))) z
  t : ℕ
  aux_sym_2130 : 0 < t
  trdeg : aux_sym_79 aux_sym_7787 (aux_sym_138 (w 0)) = t
  null : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → AuxNs3220 {u | aeval (w u) P = 0}
  s : ℕ → Fin (t + 1) → Ω
  aux_sym_10755 : ∀ u a, s u a ∈ Submodule.span aux_sym_7787 (Set.range (w u))
  aux_sym_3560 : ∀ u i, IsIntegral (Algebra.adjoin aux_sym_7787 (Set.range (s u))) (w u i)
  D : ℕ → Fin (t + 1) → Derivation aux_sym_7787 Ω Ω
  dual : ∀ u a b, D u a (s u b) = if a = b then 1 else 0

namespace AuxNs3324
variable {S : aux_sym_10109 aux_sym_7787} {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (T : AuxNs3324 S Ω)
def Φ (u : ℕ) : IntermediateField aux_sym_7787 Ω := adjoin aux_sym_7787 (aux_sym_138 (T.w u) ∪ T.Z)
def aux_sym_3475 (u : ℕ) : IntermediateField aux_sym_7787 Ω := adjoin aux_sym_7787 (Set.range (T.w u) ∪ T.Z)
def auxDef_11955 (u : ℕ) (g : Ω) (m : ℤ) : Prop := g / T.s u 0 ^ m ∈ T.Φ u
def Int (u : ℕ) (g : Ω) : Prop := IsIntegral (Algebra.adjoin aux_sym_7787 (Set.range (T.s u))) g
def A (u n : ℕ) : Submodule aux_sym_7787 Ω := Submodule.span aux_sym_7787 {x | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ),
  (∀ p ∈ L, T.Int u p.2.1 ∧ T.auxDef_11955 u p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ n ∧
    (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (n : ℤ) ∧ x = (L.map fun p => aux_sym_1508 (T.D u) p.1 p.2.1).prod}
def AuxNs163 (u β : ℕ) : Prop := ∃ c, ∀ n (a : (Fin T.t →₀ ℕ) →₀ Ω), (∀ α ∈ a.support, α.degree + c ≤ β * n) →
  (∀ g ∈ T.A u n, (a.sum fun α r => r * aux_sym_1508 (fun i => T.D u i.succ) α.toMultiset.toList g) = 0) → a = 0
structure AuxStruct113 (s : Set ℕ) (E : ℕ → IntermediateField aux_sym_7787 Ω) (m β : ℕ) : Prop where
  aux_sym_9646 : ¬ AuxNs3220 s
  pos : 0 < m
  le : ∀ u ∈ s, E u ≤ T.Φ u
  tr : ∀ u ∈ s, aux_sym_79 (E u) (aux_sym_138 (T.w u)) = m
  closed : ∀ u ∈ s, ∀ a ∈ T.Φ u, IsAlgebraic (E u) a → a ∈ E u
  rank : ∀ u ∈ s, ∀ n, Module.rank (E u) (Submodule.span (E u) (T.A u n : Set Ω)) ≤ ((β * n + m).choose m : ℕ)
  mono : ∀ b, AuxNs3220 {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}

theorem aeval_eq_of_mvpoly_lem_154 {ι : Type} [Fintype ι] (P : MvPolynomial ι aux_sym_7787) (d : ℕ)
    (hP : P.IsHomogeneous d) (y : ι → Ω) (c : Ω) (hc : c ≠ 0) :
    aeval (fun i => y i / c) P * c ^ d = aeval y P := by
  rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, coe_eval₂Hom, coe_eval₂Hom, eval₂_eq', eval₂_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have aux_sym_8921 : ∑ i, m i = d := by
    have := hP (mem_support_iff.mp hm)
    have h2 : m.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact this
    rw [← h2, Finsupp.degree_eq_sum]
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  field_simp

theorem aeval_mem_of_intermediate_field_mvpoly_lem_5 {ι : Type} (E : IntermediateField aux_sym_7787 Ω)
    (P : MvPolynomial ι aux_sym_7787) (y : ι → Ω) (hy : ∀ i, y i ∈ E) : aeval y P ∈ E := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact E.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact E.mul_mem hp (hy i)

theorem aux_le_lem_3685 (u : ℕ) : T.Φ u ≤ T.Φ (u + 1) := by
  unfold Φ
  rw [adjoin_le_iff]
  rintro a (⟨i, j, rfl⟩ | ha)
  · set y := T.w (u + 1) with hy
    have hw : ∀ l, T.w u l = aeval y (S.F l) := fun l => by rw [← T.app u]; rfl
    by_cases hj : T.w u j = 0
    · rw [hj, _root_.div_zero]; exact zero_mem _
    obtain ⟨k, hk⟩ : ∃ k, y k ≠ 0 := by
      by_contra h
      push Not at h
      apply hj
      rw [hw j, show y = 0 from funext h, aeval_zero]
      have := (S.aux_sym_2222 j).coeff_eq_zero (d := 0) (by have := S.two_le; simp; omega)
      rw [constantCoeff, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at *
      simp [this]
    have hmem : ∀ l, (fun l => y l / y k) l ∈ adjoin aux_sym_7787 (aux_sym_138 y ∪ T.Z) :=
      fun l => subset_adjoin _ _ (Or.inl ⟨l, k, rfl⟩)
    rw [hw i, hw j, ← aeval_eq_of_mvpoly_lem_154 (S.F i) S.d (S.aux_sym_2222 i) y (y k) hk,
      ← aeval_eq_of_mvpoly_lem_154 (S.F j) S.d (S.aux_sym_2222 j) y (y k) hk,
      _root_.mul_div_mul_right _ _ (_root_.pow_ne_zero _ hk)]
    exact div_mem (aeval_mem_of_intermediate_field_mvpoly_lem_5 _ _ _ hmem) (aeval_mem_of_intermediate_field_mvpoly_lem_5 _ _ _ hmem)
  · exact subset_adjoin _ _ (Or.inr ha)

theorem aux_le_lem_5208 (u : ℕ) : T.aux_sym_3475 u ≤ T.aux_sym_3475 (u + 1) := by
  unfold aux_sym_3475
  rw [adjoin_le_iff]
  rintro a (⟨i, rfl⟩ | ha)
  · have hw : T.w u i = aeval (T.w (u + 1)) (S.F i) := by rw [← T.app u]; rfl
    rw [hw]
    exact aeval_mem_of_intermediate_field_mvpoly_lem_5 _ _ _ fun l => subset_adjoin _           _ (Or.inl ⟨l, rfl⟩)
  · exact subset_adjoin _ _ (Or.inr ha)

theorem aux_le_lem_3277 {u u' : ℕ} (h : u ≤ u') : T.Φ u ≤ T.Φ u' :=
  Nat.le_induction le_rfl (fun n _ ih => ih.trans (T.aux_le_lem_3685 n)) u' h
theorem aux_le_lem_5401 {u u' : ℕ} (h : u ≤ u') : T.aux_sym_3475 u ≤ T.aux_sym_3475 u' :=
  Nat.le_induction le_rfl (fun n _ ih => ih.trans (T.aux_le_lem_5208 n)) u' h
theorem aux_le_lem_2705 (u : ℕ) : T.Φ u ≤ T.aux_sym_3475 u := by
  unfold Φ aux_sym_3475
  rw [adjoin_le_iff]
  rintro a (⟨i, j, rfl⟩ | ha)
  · exact div_mem (subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)) (subset_adjoin _ _ (Or.inl ⟨j, rfl⟩))
  · exact subset_adjoin _ _ (Or.inr ha)
theorem aux_sym_3099 (u a) : T.s u a ∈ T.aux_sym_3475 u := by
  have h : Submodule.span aux_sym_7787 (Set.range (T.w u)) ≤ (T.aux_sym_3475 u).toSubalgebra.toSubmodule := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
  exact h (T.aux_sym_10755 u a)
def aux_sym_8803 (u : ℕ) (a : Fin (T.t + 1)) : T.aux_sym_3475 u := ⟨T.s u a, T.aux_sym_3099 u a⟩
def AuxNs5902 (u : ℕ) (v : aux_sym_9762 aux_sym_7787 (T.aux_sym_3475 u)) : Prop := auxDef_10997 (T.aux_sym_8803 u) v ∧ ∃ a : T.aux_sym_3475 u, (a : Ω) ∈ T.Φ u ∧ v.aux_sym_61 a ≠ 0
def aux_sym_8606 (u J e₀ θ : ℕ) (v : aux_sym_9762 aux_sym_7787 (T.aux_sym_3475 u)) : Prop := T.AuxNs5902 u v ∧
  (∀ n (g : T.aux_sym_3475 u), (g : Ω) ∈ T.A u n → v.aux_sym_10637 g (-(θ * n : ℕ))) ∧
  ∃ (s : Finset (aux_sym_9762 aux_sym_7787 (T.aux_sym_3475 (u + J)))) (e f : aux_sym_9762 aux_sym_7787 (T.aux_sym_3475 (u + J)) → ℕ),
    (∀ w ∈ s, algHomDef_30 (inclusion (T.aux_le_lem_5401 (Nat.le_add_right u J))) w v (e w) ∧ 2 ≤ e w ∧ e w ≤ e₀ ∧
      ∃ ψ : AuxNs451 v →ₐ[aux_sym_7787] AuxNs451 w, (∀ a, ψ (aux_sym_27 v a) = aux_sym_27 w (inclusion (T.aux_le_lem_5401 (Nat.le_add_right u J)) a)) ∧
        aux_sym_332 ψ = f w) ∧ (T.aux_sym_3475 u).relfinrank (T.aux_sym_3475 (u + J)) ≤ e₀ * ∑ w ∈ s, e w * f w
def AuxNs6419 (c : ℕ) : Prop := ∀ (u n q : ℕ) (a : Finset Ω) (g : Ω) (m : ℤ), (∀ x ∈ a, x ∈ T.A u n) → 0 < n → 0 < q → g ≠ 0 →
  T.auxDef_11955 u g m → ¬ ∀ O : ValuationSubring Ω, Over aux_sym_7787 O →
    O.valuation g * aux_sym_9734 O (T.s u) ^ (c * n * q) ≤ a.sup O.valuation ^ q
end AuxNs3324

end
end aux_sym_10583
