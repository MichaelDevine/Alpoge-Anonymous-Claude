module

public import Proofs.MatrixLinear.MatrixLinearNs370ArtinGaloisStruct14

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
variable {p : ℕ} [Fact p.Prime] {L : Type} {ι ι' : ℕ ↪ ℕ}

theorem core_arithmetic_eq_of_zmod_lem_216 {V : Type} [AddCommGroup V] [Module (ZMod p) V] {f g : ArtinGaloisStruct14 p →ₗ[ZMod p] V}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g := Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

theorem core_arithmetic_eq_zero_lem_86 (φ : PolynomialRingsNs232 p) {n : ℕ} (h : n ∉ Set.range ι) : matrixLinearDef_1534 ι φ (e p n) = 0 := by
  have : Finsupp.lcomapDomain (M := ZMod p) (R := ZMod p) ι ι.injective (e p n) = 0 := by
    ext m
    exact Finsupp.single_eq_of_ne fun e => h ⟨m, e⟩
  rw [matrixLinearDef_1534, LinearMap.comp_apply, this, map_zero]

theorem core_arithmetic_eq_zero_of_disjoint_lem (h : Disjoint (Set.range ι) (Set.range ι')) (φ : PolynomialRingsNs232 p) (v : ArtinGaloisStruct14 p) :
    matrixLinearDef_1534 ι φ (zmodDef_72 ι' v) = 0 :=
  LinearMap.congr_fun (f := matrixLinearDef_1534 ι φ ∘ₗ zmodDef_72 ι') (g := 0) (core_arithmetic_eq_of_zmod_lem_216 fun n => by
    rw [LinearMap.comp_apply, matrix_linear_eq_lem_4856]
    exact core_arithmetic_eq_zero_lem_86 φ (Set.disjoint_right.1 h ⟨n, rfl⟩)) v

theorem convex_measure_ne_zero_lem_124 {v : ArtinGaloisStruct14 p} (h : v ≠ 0) : zmodDef_72 ι v ≠ 0 := fun e => h (inj_eq_lem_320 ι (e.trans (map_zero _).symm))

theorem core_arithmetic_eq_lem_9002 {g : MatrixLinearNs2728 p} (h : ∀ n, g.1 (e p (ι n)) = e p (ι n)) (v : ArtinGaloisStruct14 p) : g.1 (zmodDef_72 ι v) = zmodDef_72 ι v :=
  LinearMap.congr_fun (f := g.1.toLinearMap ∘ₗ zmodDef_72 ι) (g := zmodDef_72 ι) (core_arithmetic_eq_of_zmod_lem_216 fun n => by simpa using h n) v

def CoreArithmeticNs238 (t : L → ℕ ↪ ℕ) (s : Finset L) (δ : MatrixLinearNs2728 p →* MatrixLinearNs2728 p) : Prop := ∀ g,
  (∀ l ∈ s, ∀ v, (δ g).1 (zmodDef_72 (t l) v) = zmodDef_72 (t l) (g.1 v)) ∧
    ∀ n, (∀ l ∈ s, n ∉ Set.range (t l)) → (δ g).1 (e p n) = e p n

abbrev CoreArithmeticNs1634 (t : L → ℕ ↪ ℕ) : Prop := Pairwise fun a b => Disjoint (Set.range (t a)) (Set.range (t b))

theorem core_arithmetic_prop_lem_3372 {t : L → ℕ ↪ ℕ} (ht : CoreArithmeticNs1634 t) (s : Finset L) : ∃ δ : MatrixLinearNs2728 p →* MatrixLinearNs2728 p, CoreArithmeticNs238 t s δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun g => ⟨by simp, fun _ _ => rfl⟩⟩
  | insert a s ha ih =>
    obtain ⟨δ, hδ⟩ := ih
    have ne : ∀ l ∈ s, a ≠ l := fun l hl e => ha (e ▸ hl)
    have new : ∀ g v, (δ g).1 (zmodDef_72 (t a) v) = zmodDef_72 (t a) v := fun g => core_arithmetic_eq_lem_9002 fun n =>
      (hδ g).2 _ fun l hl => Set.disjoint_left.1 (ht (ne l hl)) ⟨n, rfl⟩
    have core_arithmetic_eq_lem_15082 : ∀ g, ∀ l ∈ s, ∀ v, (polynomial_rings_eq_lem_944 p (t a) g).1 (zmodDef_72 (t l) v) = zmodDef_72 (t l) v := fun g l hl => core_arithmetic_eq_lem_9002 fun n =>
      matrix_linear_eq_lem_11764 _ g (Set.disjoint_right.1 (ht (ne l hl)) ⟨n, rfl⟩)
    have comm : ∀ g h, Commute (polynomial_rings_eq_lem_944 p (t a) g) (δ h) := fun g h =>
      Subtype.ext (LinearEquiv.toLinearMap_injective (core_arithmetic_eq_of_zmod_lem_216 fun n => by
        change (polynomial_rings_eq_lem_944 p (t a) g).1 ((δ h).1 _) = (δ h).1 ((polynomial_rings_eq_lem_944 p (t a) g).1 _)
        by_cases h₁ : n ∈ Set.range (t a)
        · obtain ⟨m, rfl⟩ := h₁
          rw [← matrix_linear_eq_lem_4856, new, matrix_linear_eq_lem_5276, new]
        by_cases h₂ : ∃ l ∈ s, n ∈ Set.range (t l)
        · obtain ⟨l, hl, m, rfl⟩ := h₂
          rw [← matrix_linear_eq_lem_4856, (hδ h).1 l hl, core_arithmetic_eq_lem_15082 g l hl, core_arithmetic_eq_lem_15082 g l hl, (hδ h).1 l hl]
        · have := (hδ h).2 n (by simpa using h₂)
          rw [this, matrix_linear_eq_lem_11764 _ g h₁, this]))
    refine ⟨MonoidHom.mk' (fun g => polynomial_rings_eq_lem_944 p (t a) g * δ g) fun g h => ?_, fun g => ⟨fun l hl v => ?_, fun n hn => ?_⟩⟩
    · rw [map_mul, map_mul, (comm h g).mul_mul_mul_comm]
    · change (polynomial_rings_eq_lem_944 p (t a) g).1 ((δ g).1 _) = _
      rcases Finset.mem_insert.1 hl with rfl | hl
      · rw [new, matrix_linear_eq_lem_5276]
      · rw [(hδ g).1 l hl, core_arithmetic_eq_lem_15082 g l hl]
    · change (polynomial_rings_eq_lem_944 p (t a) g).1 ((δ g).1 _) = _
      rw [(hδ g).2 n fun l hl => hn l (Finset.mem_insert_of_mem hl), matrix_linear_eq_lem_11764 _ g (hn a (Finset.mem_insert_self a s))]

theorem CoreArithmeticNs238.IsAbsZmodEqPred2 [Fintype L] {t : L → ℕ ↪ ℕ} (ht : CoreArithmeticNs1634 t) {δ : MatrixLinearNs2728 p →* MatrixLinearNs2728 p} (h : CoreArithmeticNs238 t Finset.univ δ)
    (g : MatrixLinearNs2728 p) (l : L) (φ : PolynomialRingsNs232 p) : IsAbsZmodEqPred2 (δ g) (matrixLinearDef_1534 (t l) φ) = matrixLinearDef_1534 (t l) (IsAbsZmodEqPred2 g φ) := core_arithmetic_eq_of_zmod_lem_216 fun n => by
  have inv : ∀ v, (δ g).1.symm v = (δ g⁻¹).1 v := fun v => by rw [map_inv]; rfl
  change matrixLinearDef_1534 (t l) φ ((δ g).1.symm _) = _
  rw [inv]
  by_cases h₁ : ∃ l', n ∈ Set.range (t l')
  · obtain ⟨l', m, rfl⟩ := h₁
    rw [← matrix_linear_eq_lem_4856, (h g⁻¹).1 l' (Finset.mem_univ _)]
    rcases eq_or_ne l l' with rfl | ne
    · rw [inj_eq_lem_268, inj_eq_lem_268]; rfl
    · rw [core_arithmetic_eq_zero_of_disjoint_lem (ht ne), core_arithmetic_eq_zero_of_disjoint_lem (ht ne)]
  · rw [(h g⁻¹).2 n fun l' _ h' => h₁ ⟨l', h'⟩, core_arithmetic_eq_zero_lem_86 _ fun h' => h₁ ⟨l, h'⟩,
      core_arithmetic_eq_zero_lem_86 _ fun h' => h₁ ⟨l, h'⟩]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
