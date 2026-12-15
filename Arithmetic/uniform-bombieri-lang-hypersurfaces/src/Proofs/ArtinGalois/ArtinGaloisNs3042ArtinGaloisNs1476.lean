import Proofs.ArtinGalois.ArtinGaloisNs3042MvpolyPolyNe
import Proofs.CoreArithmetic.ArtinGaloisNs3042DerivSumEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3


namespace ArtinGaloisNs3042
open MvPolynomial IntermediateField Filter PolynomialRingsNs ENNReal
noncomputable section

structure ArtinGaloisNs1476 (S : WittSubspaceNs1120 ArtinGaloisStruct462) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] where
  w : ℕ → S.ι → Ω
  on : ∀ u, S.ArtinGaloisNs2186 (w u)
  app : ∀ u, S.matrix_linear_exists_lem_20 (w (u + 1)) = w u
  hom : ∀ u, Hom (polyIdealPrimeDef ArtinGaloisStruct462 (w u))
  alg : Algebra.IsAlgebraic (S.polynomialRingsDef_528 (w 0)) Ω
  Z : Finset Ω
  prop_fld_2374 : ∀ z ∈ Z, IsAlgebraic (adjoin ArtinGaloisStruct462 (linear_recurrence_le_lem (w 0))) z
  t : ℕ
  convex_measure_le_lem_750 : 0 < t
  trdeg : mvpoly_poly_eq_lem_4 ArtinGaloisStruct462 (linear_recurrence_le_lem (w 0)) = t
  null : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → ArtinGaloisNs1422 {u | aeval (w u) P = 0}
  s : ℕ → Fin (t + 1) → Ω
  artin_galois_mem_lem_1372 : ∀ u a, s u a ∈ Submodule.span ArtinGaloisStruct462 (Set.range (w u))
  abs_exists_lem_172 : ∀ u i, IsIntegral (Algebra.adjoin ArtinGaloisStruct462 (Set.range (s u))) (w u i)
  D : ℕ → Fin (t + 1) → Derivation ArtinGaloisStruct462 Ω Ω
  dual : ∀ u a b, D u a (s u b) = if a = b then 1 else 0

namespace ArtinGaloisNs1476
variable {S : WittSubspaceNs1120 ArtinGaloisStruct462} {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (T : ArtinGaloisNs1476 S Ω)
def Φ (u : ℕ) : IntermediateField ArtinGaloisStruct462 Ω := adjoin ArtinGaloisStruct462 (linear_recurrence_le_lem (T.w u) ∪ T.Z)
def ConvexMeasureNs736 (u : ℕ) : IntermediateField ArtinGaloisStruct462 Ω := adjoin ArtinGaloisStruct462 (Set.range (T.w u) ∪ T.Z)
def IsArtinGaloisMemPred58 (u : ℕ) (g : Ω) (m : ℤ) : Prop := g / T.s u 0 ^ m ∈ T.Φ u
def Int (u : ℕ) (g : Ω) : Prop := IsIntegral (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u))) g
def A (u n : ℕ) : Submodule ArtinGaloisStruct462 Ω := Submodule.span ArtinGaloisStruct462 {x | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ),
  (∀ p ∈ L, T.Int u p.2.1 ∧ T.IsArtinGaloisMemPred58 u p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ n ∧
    (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (n : ℤ) ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D u) p.1 p.2.1).prod}
def CoreArithmeticNs82 (u β : ℕ) : Prop := ∃ c, ∀ n (a : (Fin T.t →₀ ℕ) →₀ Ω), (∀ α ∈ a.support, α.degree + c ≤ β * n) →
  (∀ g ∈ T.A u n, (a.sum fun α r => r * deriv_sum_eq_of_coeff_lem (fun i => T.D u i.succ) α.toMultiset.toList g) = 0) → a = 0
structure MvpolyPolyAbsStruct20 (s : Set ℕ) (E : ℕ → IntermediateField ArtinGaloisStruct462 Ω) (m β : ℕ) : Prop where
  abs_le_lem_2164 : ¬ ArtinGaloisNs1422 s
  pos : 0 < m
  le : ∀ u ∈ s, E u ≤ T.Φ u
  tr : ∀ u ∈ s, mvpoly_poly_eq_lem_4 (E u) (linear_recurrence_le_lem (T.w u)) = m
  closed : ∀ u ∈ s, ∀ a ∈ T.Φ u, IsAlgebraic (E u) a → a ∈ E u
  rank : ∀ u ∈ s, ∀ n, Module.rank (E u) (Submodule.span (E u) (T.A u n : Set Ω)) ≤ ((β * n + m).choose m : ℕ)
  mono : ∀ b, ArtinGaloisNs1422 {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}

theorem artin_galois_eq_of_mvpoly_poly_lem_272 {ι : Type} [Fintype ι] (P : MvPolynomial ι ArtinGaloisStruct462) (d : ℕ)
    (hP : P.IsHomogeneous d) (y : ι → Ω) (c : Ω) (hc : c ≠ 0) :
    aeval (fun i => y i / c) P * c ^ d = aeval y P := by
  rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, coe_eval₂Hom, coe_eval₂Hom, eval₂_eq', eval₂_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, m i = d := by
    have := hP (mem_support_iff.mp hm)
    have h2 : m.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact this
    rw [← h2, Finsupp.degree_eq_sum]
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  field_simp

theorem artin_galois_mem_of_mvpoly_poly_lem_136 {ι : Type} (E : IntermediateField ArtinGaloisStruct462 Ω)
    (P : MvPolynomial ι ArtinGaloisStruct462) (y : ι → Ω) (hy : ∀ i, y i ∈ E) : aeval y P ∈ E := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact E.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact E.mul_mem hp (hy i)

theorem abs_le_lem_824 (u : ℕ) : T.Φ u ≤ T.Φ (u + 1) := by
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
      have := (S.artin_galois_eq_lem_1890 j).coeff_eq_zero (d := 0) (by have := S.two_le; simp; omega)
      rw [constantCoeff, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at *
      simp [this]
    have hmem : ∀ l, (fun l => y l / y k) l ∈ adjoin ArtinGaloisStruct462 (linear_recurrence_le_lem y ∪ T.Z) :=
      fun l => subset_adjoin _ _ (Or.inl ⟨l, k, rfl⟩)
    rw [hw i, hw j, ← artin_galois_eq_of_mvpoly_poly_lem_272 (S.F i) S.d (S.artin_galois_eq_lem_1890 i) y (y k) hk,
      ← artin_galois_eq_of_mvpoly_poly_lem_272 (S.F j) S.d (S.artin_galois_eq_lem_1890 j) y (y k) hk,
      _root_.mul_div_mul_right _ _ (_root_.pow_ne_zero _ hk)]
    exact div_mem (artin_galois_mem_of_mvpoly_poly_lem_136 _ _ _ hmem) (artin_galois_mem_of_mvpoly_poly_lem_136 _ _ _ hmem)
  · exact subset_adjoin _ _ (Or.inr ha)

theorem abs_le_lem_1182 (u : ℕ) : T.ConvexMeasureNs736 u ≤ T.ConvexMeasureNs736 (u + 1) := by
  unfold ConvexMeasureNs736
  rw [adjoin_le_iff]
  rintro a (⟨i, rfl⟩ | ha)
  · have hw : T.w u i = aeval (T.w (u + 1)) (S.F i) := by rw [← T.app u]; rfl
    rw [hw]
    exact artin_galois_mem_of_mvpoly_poly_lem_136 _ _ _ fun l => subset_adjoin _           _ (Or.inl ⟨l, rfl⟩)
  · exact subset_adjoin _ _ (Or.inr ha)

theorem artin_galois_le_lem_1126 {u u' : ℕ} (h : u ≤ u') : T.Φ u ≤ T.Φ u' :=
  Nat.le_induction le_rfl (fun n _ ih => ih.trans (T.abs_le_lem_824 n)) u' h
theorem artin_galois_le_lem_1866 {u u' : ℕ} (h : u ≤ u') : T.ConvexMeasureNs736 u ≤ T.ConvexMeasureNs736 u' :=
  Nat.le_induction le_rfl (fun n _ ih => ih.trans (T.abs_le_lem_1182 n)) u' h
theorem abs_le_lem_588 (u : ℕ) : T.Φ u ≤ T.ConvexMeasureNs736 u := by
  unfold Φ ConvexMeasureNs736
  rw [adjoin_le_iff]
  rintro a (⟨i, j, rfl⟩ | ha)
  · exact div_mem (subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)) (subset_adjoin _ _ (Or.inl ⟨j, rfl⟩))
  · exact subset_adjoin _ _ (Or.inr ha)
theorem submodule_le_lem_68 (u a) : T.s u a ∈ T.ConvexMeasureNs736 u := by
  have h : Submodule.span ArtinGaloisStruct462 (Set.range (T.w u)) ≤ (T.ConvexMeasureNs736 u).toSubalgebra.toSubmodule := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
  exact h (T.artin_galois_mem_lem_1372 u a)
def artinGaloisDef_1286 (u : ℕ) (a : Fin (T.t + 1)) : T.ConvexMeasureNs736 u := ⟨T.s u a, T.submodule_le_lem_68 u a⟩
def MatrixLinearGenNs (u : ℕ) (v : Place ArtinGaloisStruct462 (T.ConvexMeasureNs736 u)) : Prop := IsArtinGaloisMemPred50 (T.artinGaloisDef_1286 u) v ∧ ∃ a : T.ConvexMeasureNs736 u, (a : Ω) ∈ T.Φ u ∧ v.nat_deg_exists_lem a ≠ 0
def CoreArithmeticNs3170 (u J e₀ θ : ℕ) (v : Place ArtinGaloisStruct462 (T.ConvexMeasureNs736 u)) : Prop := T.MatrixLinearGenNs u v ∧
  (∀ n (g : T.ConvexMeasureNs736 u), (g : Ω) ∈ T.A u n → v.ArtinGaloisNs3068 g (-(θ * n : ℕ))) ∧
  ∃ (s : Finset (Place ArtinGaloisStruct462 (T.ConvexMeasureNs736 (u + J)))) (e f : Place ArtinGaloisStruct462 (T.ConvexMeasureNs736 (u + J)) → ℕ),
    (∀ w ∈ s, IsArtinGaloisPropPred20 (inclusion (T.artin_galois_le_lem_1866 (Nat.le_add_right u J))) w v (e w) ∧ 2 ≤ e w ∧ e w ≤ e₀ ∧
      ∃ ψ : TensorRestricts v →ₐ[ArtinGaloisStruct462] TensorRestricts w, (∀ a, ψ (zmodZmodDef v a) = zmodZmodDef w (inclusion (T.artin_galois_le_lem_1866 (Nat.le_add_right u J)) a)) ∧
        artinGaloisDef_56 ψ = f w) ∧ (T.ConvexMeasureNs736 u).relfinrank (T.ConvexMeasureNs736 (u + J)) ≤ e₀ * ∑ w ∈ s, e w * f w
def MatrixLinearNs2732 (c : ℕ) : Prop := ∀ (u n q : ℕ) (a : Finset Ω) (g : Ω) (m : ℤ), (∀ x ∈ a, x ∈ T.A u n) → 0 < n → 0 < q → g ≠ 0 →
  T.IsArtinGaloisMemPred58 u g m → ¬ ∀ O : ValuationSubring Ω, Over ArtinGaloisStruct462 O →
    O.valuation g * valDef_34 O (T.s u) ^ (c * n * q) ≤ a.sup O.valuation ^ q
end ArtinGaloisNs1476

end
end ArtinGaloisNs3042
