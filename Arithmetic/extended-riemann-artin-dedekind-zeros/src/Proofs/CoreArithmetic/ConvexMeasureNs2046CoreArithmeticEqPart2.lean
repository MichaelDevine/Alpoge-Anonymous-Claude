module

public import Proofs.MatrixLinear.MatrixLinearNs370ArtinGaloisStruct14Part2

@[expose] public section

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046

variable {p : ℕ} [Fact p.Prime] {L : Type} {ι ι' : ℕ ↪ ℕ}

theorem core_arithmetic_eq_of_zmod_lem_216 {V : Type} [AddCommGroup V] [Module (ZMod p) V] {f g : ArtinGaloisStruct14 p →ₗ[ZMod p] V}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g :=
  Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

private theorem core_arithmetic_eq_zero_lem_340 (φ : PolynomialRingsNs232 p) {x : ArtinGaloisStruct14 p} (hx : ∀ m, x (ι m) = 0) : matrixLinearDef_1534 ι φ x = 0 :=
  (congrArg φ
    (Finsupp.ext hx : Finsupp.lcomapDomain (R := ZMod p) (M := ZMod p) ι ι.injective x = 0)).trans
    (map_zero φ)

theorem core_arithmetic_eq_zero_lem_86 (φ : PolynomialRingsNs232 p) {n : ℕ} (h : n ∉ Set.range ι) : matrixLinearDef_1534 ι φ (e p n) = 0 :=
  core_arithmetic_eq_zero_lem_340 φ fun m => by simp [e, show n ≠ ι m from fun k => h ⟨m, k.symm⟩]

theorem core_arithmetic_eq_zero_of_disjoint_lem (h : Disjoint (Set.range ι) (Set.range ι')) (φ : PolynomialRingsNs232 p) (v : ArtinGaloisStruct14 p) :
    matrixLinearDef_1534 ι φ (zmodDef_72 ι' v) = 0 :=
  core_arithmetic_eq_zero_lem_340 φ fun m => Finsupp.mapDomain_of_notMem_range _ _ (Set.disjoint_left.1 h ⟨m, rfl⟩)

theorem convex_measure_ne_zero_lem_124 {v : ArtinGaloisStruct14 p} (h : v ≠ 0) : zmodDef_72 ι v ≠ 0 := fun h0 =>
  h (Finsupp.mapDomain_injective ι.injective (h0.trans Finsupp.mapDomain_zero.symm))

theorem core_arithmetic_eq_lem_9002 {g : MatrixLinearNs2728 p} (h : ∀ n, g.1 (e p (ι n)) = e p (ι n))
    (v : ArtinGaloisStruct14 p) : g.1 (zmodDef_72 ι v) = zmodDef_72 ι v :=
  LinearMap.congr_fun (core_arithmetic_eq_of_zmod_lem_216 (f := g.1.toLinearMap ∘ₗ zmodDef_72 ι) (g := zmodDef_72 ι) fun n => by
    simp [matrix_linear_eq_lem_4856, h]) v

def CoreArithmeticNs238 (t : L → ℕ ↪ ℕ) (s : Finset L) (δ : MatrixLinearNs2728 p →* MatrixLinearNs2728 p) : Prop := ∀ g,
  (∀ l ∈ s, ∀ v, (δ g).1 (zmodDef_72 (t l) v) = zmodDef_72 (t l) (g.1 v)) ∧
    ∀ n, (∀ l ∈ s, n ∉ Set.range (t l)) → (δ g).1 (e p n) = e p n

abbrev CoreArithmeticNs1634 (t : L → ℕ ↪ ℕ) : Prop :=
  Pairwise fun a b => Disjoint (Set.range (t a)) (Set.range (t b))

theorem core_arithmetic_prop_lem_3372 {t : L → ℕ ↪ ℕ} (ht : CoreArithmeticNs1634 t) (s : Finset L) :
    ∃ δ : MatrixLinearNs2728 p →* MatrixLinearNs2728 p, CoreArithmeticNs238 t s δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun g => ⟨by simp, fun n _ => rfl⟩⟩
  | insert a s convex_measure_prop_lem_1812 ih =>
    obtain ⟨δ, hδ⟩ := ih
    obtain ⟨ρ, hρ⟩ := matrix_linear_eq_lem_2288 (p := p) (t a)
    have h_ne_zero_hyp_1834 : ∀ g v, (δ g).1 (zmodDef_72 (t a) v) = zmodDef_72 (t a) v := fun g =>
      core_arithmetic_eq_lem_9002 fun k => (hδ g).2 _ fun l hl =>
        Set.disjoint_right.1 (ht (ne_of_mem_of_not_mem hl convex_measure_prop_lem_1812)) ⟨k, rfl⟩
    have h_le_hyp_9478 : ∀ g, ∀ l ∈ s, ∀ v, (ρ g).1 (zmodDef_72 (t l) v) = zmodDef_72 (t l) v := fun g l hl =>
      core_arithmetic_eq_lem_9002 fun k => (hρ g).2 _ (Set.disjoint_left.1 (ht (ne_of_mem_of_not_mem hl convex_measure_prop_lem_1812)) ⟨k, rfl⟩)
    have hcomm : ∀ g h, ρ h * δ g = δ g * ρ h := by
      intro g h
      refine Subtype.ext (LinearEquiv.toLinearMap_injective (core_arithmetic_eq_of_zmod_lem_216 fun n => ?_))
      change (ρ h).1 ((δ g).1 _) = (δ g).1 ((ρ h).1 _)
      by_cases hna : n ∈ Set.range (t a)
      · obtain ⟨m, rfl⟩ := hna
        rw [← matrix_linear_eq_lem_4856, h_ne_zero_hyp_1834, (hρ h).1, h_ne_zero_hyp_1834]
      · by_cases hns : ∃ l ∈ s, n ∈ Set.range (t l)
        · obtain ⟨l, hl, m, rfl⟩ := hns
          rw [(hρ h).2 _ hna, ← matrix_linear_eq_lem_4856, (hδ g).1 l hl, h_le_hyp_9478 h l hl]
        · push Not at hns
          rw [(hδ g).2 _ hns, (hρ h).2 _ hna, (hδ g).2 _ hns]
    refine ⟨{ toFun := fun g => ρ g * δ g, map_one' := by simp, map_mul' := fun g h => ?_ },
      fun g => ⟨fun l hl v => ?_, fun n hn => ?_⟩⟩
    · simp only [map_mul, mul_assoc, ← mul_assoc (ρ h), hcomm g h]
    · change (ρ g).1 ((δ g).1 _) = _
      rcases Finset.mem_insert.1 hl with rfl | hl
      · rw [h_ne_zero_hyp_1834, (hρ g).1]
      · rw [(hδ g).1 l hl, h_le_hyp_9478 g l hl]
    · change (ρ g).1 ((δ g).1 _) = _
      rw [(hδ g).2 n fun l hl => hn l (Finset.mem_insert_of_mem hl),
        (hρ g).2 n (hn a (Finset.mem_insert_self a s))]

theorem CoreArithmeticNs238.IsAbsZmodEqPred2 [Fintype L] {t : L → ℕ ↪ ℕ} (ht : CoreArithmeticNs1634 t) {δ : MatrixLinearNs2728 p →* MatrixLinearNs2728 p}
    (h : CoreArithmeticNs238 t Finset.univ δ)
    (g : MatrixLinearNs2728 p) (l : L) (φ : PolynomialRingsNs232 p) : IsAbsZmodEqPred2 (δ g) (matrixLinearDef_1534 (t l) φ) = matrixLinearDef_1534 (t l) (IsAbsZmodEqPred2 g φ) := by
  refine core_arithmetic_eq_of_zmod_lem_216 fun n => ?_
  show matrixLinearDef_1534 (t l) φ ((δ g)⁻¹.1 (e p n)) = matrixLinearDef_1534 (t l) (PlacedTensorLiouville.MatrixLinearNs370.IsAbsZmodEqPred2 g φ) (e p n)
  rw [← map_inv]
  by_cases hb : ∃ l', n ∈ Set.range (t l')
  · obtain ⟨l', m, rfl⟩ := hb
    rw [← matrix_linear_eq_lem_4856, (h g⁻¹).1 l' (Finset.mem_univ l')]
    by_cases hl : l = l'
    · subst hl; rw [inj_eq_lem_268, inj_eq_lem_268]; rfl
    · rw [core_arithmetic_eq_zero_of_disjoint_lem (ht hl), core_arithmetic_eq_zero_of_disjoint_lem (ht hl)]
  · push Not at hb
    rw [(h g⁻¹).2 n fun l' _ => hb l']; simp [core_arithmetic_eq_zero_lem_86 _ (hb l)]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
