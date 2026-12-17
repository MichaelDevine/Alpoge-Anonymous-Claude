import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix30
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe65
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixLe8
import Proofs.General.AuxLeLemmas198

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.R.aux_sym_8053
open Matrix Filter Topology aux_sym_6671 aux_sym_6671.H aux_sym_6671.Z aux_sym_6671.Z.AuxNs34 aux_sym_6671.Z.aux_sym_1601 IntermediateField NumberField
open aux_sym_9078.F (aux_sym_4014 aux_sym_138)
open aux_sym_2832.aux_sym_7288 (complexDef_631 finrankLogDef_3 ht aux_sym_638 aux_sym_7418 aux_sym_10314 complexDef_221 AuxNs3849 aux_sym_8668)
open Module (finrank)
open aux_sym_4729 (A aux_sym_1701)
open aux_sym_4729.Z (aux_sym_9569 aux_eq_lem_9196)

theorem aux_lem_8764 (hc : AuxNs5875.intermediateFieldNumberFieldFinrankDef_14) (wt : aux_sym_10314) (f1 : aux_sym_2859.aux_sym_5369) : ∀ (K : AuxStruct297) [NumberField K] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
    (S : Finset (κ → ℂ)) (n : ℕ) (Q : ValuationSubring ℂ → Prop) (l : ℝ), S.card ≤ n →
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (fun i => σ (ξ i)) ∈ S) → aux_sym_7418 K Q l →
    (∀ (O : ValuationSubring ℂ) (p : ℕ) (σ τ : ℂ ≃+* ℂ), p.Prime → O.valuation (p : ℂ) < 1 → AuxNs3849 O σ → (∀ i, IsAlgebraic ℚ (ξ i)) →
      (∀ a ∈ K, τ a = a) → (∀ i, τ (ξ i) = σ (ξ i)) → (¬ ∀ i, τ (ξ i) = ξ i) → Q O) →
    ∃ (k : AuxStruct297) (_ : NumberField k), K ≤ k ∧ (∀ i, ξ i ∈ k) ∧ (finrank ℚ k : ℝ) ≤ finrank ℚ K * n ∧
      finrankLogDef_3 k ≤ finrankLogDef_3 K + 2 * (finrank ℚ k : ℝ) ^ 2 + n * l := by
  intro K _ κ _ ξ S n Q l hn hS hQ h
  classical
  obtain ⟨K', _, K0, K1, K2⟩ := f1 K κ ξ S hS
  have le : K ⊔ adjoin ℚ (Set.range ξ) ≤ K' := sup_le K0 (adjoin_le_iff.2 (Set.range_subset_iff.2 K2))
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  haveI aux_sym_1319 : NumberField ↥(K ⊔ adjoin ℚ (Set.range ξ)) := {}
  have key := hc K _ κ ξ (S.filter (· ∈ aux_sym_8668 K ξ \ {ξ})) (fun _ => l) rfl
    (Set.ext fun v => by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨And.right, fun a => ⟨by obtain ⟨⟨σ, s, rfl⟩, -⟩ := a; exact hS σ s, a⟩⟩)
    fun v m k' _ le' _ => aux_lem_11278 wt (((wt K).2.2.2 k' Q l 0 (le_sup_left.trans le')).1 hQ) fun O p a b ⟨σ, i, e⟩ => by
      obtain ⟨⟨τ, s, rfl⟩, ne⟩ := (Finset.mem_filter.1 m).2
      exact h O p σ τ a b i (fun j => isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, K2 j⟩ : K'))) s (congrFun e)
        fun z => ne (funext z)
  refine ⟨_, aux_sym_1319, le_sup_left, fun i => le_sup_right (a := K) (subset_adjoin _ _ ⟨i, rfl⟩), ?_, key.trans (add_le_add le_rfl ?_)⟩
  · exact_mod_cast (LinearMap.finrank_le_finrank_of_injective (f := (inclusion le).toLinearMap) (inclusion le).injective).trans
      (K1.trans (Nat.mul_le_mul_left _ hn))
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans hn)) (aux_le_lem_9073 hQ)

attribute [local irreducible] A
theorem aux_lem_32752 (wt : aux_sym_10314) (f1 : aux_sym_2859.aux_sym_5369) (r2 : numberFieldPrimeComplexDef) (ga : AuxNs6879) (fl : aux_sym_4729.K.auxDef_9620) (fr : aux_sym_4729.Z.auxDef_9714) (aux_sym_7769 : AuxNs5875.intermediateFieldNumberFieldFinrankDef_14) {D : AuxStruct54} {C : D.AuxNs171}
    {b M a : ℕ} {𝒜 : Fin (a + 1) → aux_sym_5046 D.n ℚ} (B : aux_sym_4729.aux_sym_6058 b) (aux_sym_5109 : aux_sym_4729.Z.AuxNs591 C b M 𝒜) {y} {k : AuxStruct297} [NumberField k] {t : ℝ}
    (I : C.AuxStruct101 k y) (aux_sym_8494 : aux_sym_7418 k (aux_sym_9380 C y) t) {x} (m : x ∈ D.X) (p : aux_sym_9078.aux_sym_5591 (C.θ 3 y) (C.θ 3 x)) : ∃ (k' : AuxStruct297) (_ : NumberField k'),
      (∀ c₀ j, aux_sym_36 C M 𝒜 c₀ x j ∈ k') ∧ (∀ z : ℂ, aux_sym_1701 b z → z ∈ k') ∧
        finrankLogDef_3 k' + finrank ℚ k' ≤ A 32 b * (finrankLogDef_3 k + t + (finrank ℚ k : ℝ) ^ 2) := by
  classical
  have L := aux_sym_5109.lv.1
  have aux_sym_7414 := aux_sym_162 L
  have hN := fr D C b M a 𝒜 B aux_sym_5109
  have z := aux_sym_5109.sz.1
  obtain ⟨Δ, h_step_4767, hΔ⟩ := finset_card_le_lem_28 D L.1
  replace h_step_4767 : Δ.card ≤ A 31 b := h_step_4767.trans (aux_sym_4729.AuxNs4961.aux_sym_9569 (j := 30) B (aux_sym_4729.AuxNs4961.aux_sym_9569 (j := 29) B (aux_sym_4729.AuxNs4961.aux_sym_151 (by omega)) (aux_sym_4729.AuxNs4961.aux_sym_151 (by omega)))
    (aux_sym_4729.AuxNs4961.aux_sym_151 (by omega)))
  have hc := aux_lem_8764 aux_sym_7769 wt f1
  obtain ⟨-, -, ζ, ⟨P, P0, aux_sym_2935, -, hP⟩, aux_sym_7502, e, -, aux_sym_4170⟩ := fl b {z | aux_sym_1701 b z} B fun _ => id
  rw [← e] at aux_sym_4170
  haveI := adjoin.finiteDimensional (aux_sym_7502.tower_top (A := ℚ))
  haveI : NumberField ℚ⟮ζ⟯ := {}
  replace aux_sym_4170 : (discr ℚ⟮ζ⟯).natAbs ≤ A 31 b := aux_sym_4729.AuxNs4961.up (j := 1) (Nat.cast_le.1 ((Int.natCast_natAbs _).trans_le aux_sym_4170.2))
  obtain ⟨S, cS, hS⟩ : ∃ S : Finset (Unit → ℂ), S.card ≤ A 31 b ∧ ∀ σ : ℂ ≃+* ℂ, (fun _ => σ ζ) ∈ S :=
    ⟨(P.aroots ℂ).toFinset.image fun z _ => z, Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (aux_sym_4729.AuxNs4961.up aux_sym_2935)))), fun σ => Finset.mem_image.2
        ⟨σ ζ, Multiset.mem_toFinset.2 (Polynomial.mem_aroots.2 ⟨P0, (Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toIntAlgHom _ P).trans
          (by rw [hP, map_zero])⟩), rfl⟩⟩
  have aux_sym_5737 := Int.natAbs_pos.2 (discr_ne_zero ℚ⟮ζ⟯)
  have aux_sym_6360 : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  have v1 : ∀ (O : ValuationSubring ℂ) (q : ℕ), O.valuation (q : ℂ) ≤ 1 := fun O q => (O.valuation_le_one_iff _).2 (natCast_mem O q)
  obtain ⟨k₁, _, l1, aux_sym_7014, d1, aux_sym_8407⟩ := hc k Unit (fun _ => ζ) S _ _ _ cS (fun σ _ => hS σ) ((wt k).2.1 _ aux_sym_5737)
    fun O q σ τ qp v aux_sym_8025 _ _ e ne => by
      obtain ⟨u, hu⟩ := Int.natCast_dvd.1 (r2 _ q O σ qp v aux_sym_8025 ⟨_, mem_adjoin_simple_self ℚ _, fun z => ne fun i => (e i).trans z⟩)
      rw [hu, Nat.cast_mul, map_mul]
      exact (mul_le_of_le_one_right' (v1 O u)).trans_lt v
  have aux_sym_10448 : ∀ z : ℂ, aux_sym_1701 b z → z ∈ k₁ := fun z h => adjoin_simple_le_iff.2 (aux_sym_7014 ()) (e.ge (subset_adjoin _ _ h))
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((aux_sym_5404 C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k₁, σ b = b) → ∃ γ ∈ D.aux_sym_5807 3,
      aux_sym_9078.F.AuxNs39 D.X (C.θ M) σ x (aux_sym_47 γ x) ∧ ∀ c₀ j, σ (aux_sym_36 C M 𝒜 c₀ x j) = aux_sym_36 C M 𝒜 c₀ (aux_sym_47 γ x) j := fun σ s => by
    have aux_sym_10683 := s _ (aux_sym_10448 _ aux_sym_5109.sz.2.1)
    have aux_sym_2634 := s _ (l1 I.2.2.1)
    obtain ⟨γ, g, u, a1, a2⟩ := aux_lem_12954 C L.1 aux_sym_7414 aux_sym_2634 aux_sym_10683 m n1 fun i =>
      s _ (l1 (Set.mem_of_eq_of_mem (aux_lem_26092 p c₁ i) (I.2.2.2 i c₁)))
    exact ⟨γ, g, (C.ex M σ L.1 aux_sym_7414 aux_sym_10683).2 _ _ _ a1 a2, ga D C M _ 𝒜 σ x _ u L aux_sym_2634 aux_sym_10683 a1 a2⟩
  obtain ⟨k₂, aux_sym_1319, aux_sym_1247, aux_sym_619, d2, aux_sym_6691⟩ := hc k₁ _ (fun j : _ × _ => aux_sym_36 C M 𝒜 j.1 x j.2)
    (Δ.image fun δ j => aux_sym_36 C M 𝒜 j.1 (aux_sym_47 δ x) j.2) _ _ _ (Finset.card_image_le.trans h_step_4767)
    (fun σ s => by
      obtain ⟨γ, g, -, h⟩ := key σ s
      obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
      refine Finset.mem_image.2 ⟨δ, d1, funext fun j => ?_⟩
      rw [h, ← aux_eq_lem_13398 C L d3 (aux_sym_3705 d2 m), ← aux_sym_10665.P.aux_sym_10662, inv_mul_cancel_right])
    (aux_lem_12440 wt (((wt k).2.2.2 k₁ _ t 0 l1).1 aux_sym_8494) ((wt k₁).2.1 _ (A 30 b).factorial_pos)) fun O q σ τ qp v aux_sym_8025 al s e ne => by_contra fun h' => by
      obtain ⟨γ, g, j, h⟩ := key τ s
      obtain ⟨s, s1, s2⟩ := aux_lem_12891 O ((C.base M L.1 aux_sym_7414).1.model.ne x m)
      have aux_sym_3479 := hN q qp (not_le.1 fun l => h' (.inr ((v1 O _).lt_of_ne fun z =>
        v.ne (complex_eq_lem_146 O (Nat.dvd_factorial qp.pos l) z)))) O v x m γ g s
        (fun ⟨t, t1, t2, aux_sym_9222⟩ => h' (.inl ⟨t, by simpa only [aux_lem_26092 p] using t1, (aux_lem_28682 p t).1 t2,
          by simpa only [aux_lem_26092 p] using aux_sym_9222⟩)) s1 ((of_complex_lem_913 j s).2 s1) fun i => ⟨s2 i, by
            rw [← eq_of_complex_lem_246 j, show τ (aux_sym_138 (C.θ M) s x i) = σ (aux_sym_138 (C.θ M) s x i) from e (s, .inl i)]
            exact aux_sym_8025 _ (al (s, .inl i)) (s2 i)⟩
      exact ne fun i => (h i.1 i.2).trans (congrFun (aux_eq_lem_13398 C L aux_sym_3479 m i.1) i.2)
  have aux_sym_2679 : (0 : ℝ) ≤ A 31 b := Nat.cast_nonneg _
  have aux_sym_5243 : ∀ {q : ℕ}, q ≤ A 31 b → A 31 b * Real.log q ≤ A 31 b * A 31 b := fun h =>
    mul_le_mul_of_nonneg_left ((Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 h)) aux_sym_2679
  refine ⟨k₂, aux_sym_1319, fun c₀ j => aux_sym_619 (c₀, j), fun z h => aux_sym_1247 (aux_sym_10448 z h), (aux_sym_378 zero_le_two aux_sym_2679 (aux_sym_6360 _) aux_sym_2679 (aux_sym_6360 _) (le_of_number_field_lem_77 k) (aux_le_lem_9073 aux_sym_8494) (aux_lem_16233 k)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) d1 d2 aux_sym_8407 aux_sym_6691).trans (mul_le_mul_of_nonneg_right ?_
      (add_nonneg (add_nonneg (le_of_number_field_lem_77 k) (aux_le_lem_9073 aux_sym_8494)) (sq_nonneg _)))⟩
  have a1 := aux_sym_5243 aux_sym_4170
  have a2 := aux_sym_5243 (aux_sym_4729.AuxNs4961.aux_sym_3081 (j := 30) B le_rfl)
  have a3 : ((A 31 b + 3 : ℕ) : ℝ) ^ 5 ≤ A 32 b := by
    exact_mod_cast (aux_sym_9569 le_rfl (le_add_right (aux_sym_4729.AuxNs4961.aux_sym_2745 B (by decide)))).trans_eq (aux_eq_lem_9196 1 31 b)
  push_cast at a3
  generalize (A 31 b : ℝ) = X at aux_sym_2679 a1 a2 a3 ⊢
  nlinarith [pow_nonneg aux_sym_2679 2, pow_nonneg aux_sym_2679 3, pow_nonneg aux_sym_2679 4, pow_nonneg aux_sym_2679 5]
end AuxNs1671.R.aux_sym_8053
