module
public import Proofs.ArtinGalois.LogCotangentPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace ArtinGaloisNs2386
open MvPolynomial PolynomialRingsNs1216
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ}

theorem artin_galois_le_lem_2636 (E : Type) {L : Type} [Field E] [Field L] [Algebra E L] (y : Fin (r + 1) → L) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range y)) ≤ ((r + 1 : ℕ) : Cardinal) := by
  let F := IntermediateField.adjoin E (Set.range y)
  let y' : Fin (r + 1) → F := fun l => ⟨y l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
  have htop : IntermediateField.adjoin E (Set.range y') = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  haveI : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range y')) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    refine ⟨fun a => ?_⟩
    exact isAlgebraic_algebraMap (⟨a, htop ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin E (Set.range y'))
  calc Algebra.trdeg E F ≤ Cardinal.mk (Set.range y') := Algebra.IsAlgebraic.trdeg_le_cardinalMk E (Set.range y')
    _ ≤ Cardinal.mk (Fin (r + 1)) := Cardinal.mk_range_le
    _ = ((r + 1 : ℕ) : Cardinal) := Cardinal.mk_fin _

theorem mvpoly_poly_eq_zero_lem_108 (G : ω.PolynomialRingsNs1508) (hρ : Homogeneous2 ρ) (E : Type) [Field E] [Algebra k E] :
    ∃ (d : ℕ) (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra E L) (_ : IsScalarTower k E L)
      (W : G.CoreArithmeticNs62 L) (b : Fin (r + 1)) (y : Fin (r + 1) → L), ω.IsAbelianHeightsEqZeroPred8 b y ∧ W.ConvexMeasureNs74 y ∧
      (d : Cardinal) ≤ Algebra.trdeg E (IntermediateField.adjoin E (Set.range y)) ∧
      ∀ (L' : Type) [Field L'] [Algebra k L'] [Algebra E L'] [IsScalarTower k E L'] (W' : G.CoreArithmeticNs62 L')
        (b' : Fin (r + 1)) (y' : Fin (r + 1) → L'), W'.ConvexMeasureNs74 y' → ω.IsAbelianHeightsEqZeroPred8 b' y' →
        Algebra.trdeg E (IntermediateField.adjoin E (Set.range y')) ≤ d := by
  classical
  let S : ℕ → Prop := fun n => ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra E L)
    (_ : IsScalarTower k E L) (W : G.CoreArithmeticNs62 L) (b : Fin (r + 1)) (y : Fin (r + 1) → L), ω.IsAbelianHeightsEqZeroPred8 b y ∧ W.ConvexMeasureNs74 y ∧
      (n : Cardinal) ≤ Algebra.trdeg E (IntermediateField.adjoin E (Set.range y))
  have hS0 : S 0 := by
    obtain ⟨b, y, hy, hW⟩ := CoreArithmeticNs62.polynomial_rings_exists_lem_808 hρ (0 : G.CoreArithmeticNs62 E)
    exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, 0, b, y, hy, hW, by simp⟩
  have h_le_hyp_13786 : ∀ n, S n → n ≤ r + 1 := by
    rintro n ⟨L, _, _, _, _, W, b, y, -, -, hn⟩
    exact_mod_cast hn.trans (artin_galois_le_lem_2636 E y)
  have hSd : S (Nat.findGreatest S (r + 1)) := Nat.findGreatest_spec (P := S) (Nat.zero_le _) hS0
  obtain ⟨L, _, _, _, _, W, b, y, hy, hW, hd⟩ := hSd
  refine ⟨Nat.findGreatest S (r + 1), L, inferInstance, inferInstance, inferInstance, inferInstance, W, b, y, hy, hW,
    hd, ?_⟩
  intro L' _ _ _ _ W' b' y' hW' hc'
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 ((artin_galois_le_lem_2636 E y').trans_lt Cardinal.natCast_lt_aleph0)
  rw [hm] at hlt
  have hdm : Nat.findGreatest S (r + 1) < m := by exact_mod_cast hlt
  have hS1 : S (Nat.findGreatest S (r + 1) + 1) :=
    ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, W', b', y', hc', hW', by
      rw [hm]; exact_mod_cast hdm⟩
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (h_le_hyp_13786 _ hS1) hS1

theorem artin_galois_mem_lem_186 (G : ω.PolynomialRingsNs1508) (hρ : Homogeneous2 ρ) {E L : Type} [Field E] [Field L] [Algebra k E]
    [Algebra k L] [Algebra E L] [IsScalarTower k E L] {W : G.CoreArithmeticNs62 L} {x : Fin (r + 1) → L} (hW : W.ConvexMeasureNs74 x)
    (c : G.CoreArithmeticNs62 E) {y : Fin (r + 1) → L} {b : Fin (r + 1)}
    (hy : (G.map hρ (IsScalarTower.toAlgHom k E L) c - W).ConvexMeasureNs74 y) (hb : y b = 1) (l : Fin (r + 1)) :
    y l ∈ IntermediateField.adjoin E (Set.range x) := by
  let F := IntermediateField.adjoin E (Set.range x)
  let polynomial_rings_eq_lem_7034 : Fin (r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
  let cF : Fin (r + 1) → F := fun l => algebraMap E F (c.1.rep l)
  have prop_fld_2202 : (G.map hρ (IsScalarTower.toAlgHom k E L) c).ConvexMeasureNs74 fun l => (F.val.restrictScalars k) (cF l) :=
    G.polynomial_rings_eq_lem_3870 hρ (IsScalarTower.toAlgHom k E L) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 c)
  have hWx : W.ConvexMeasureNs74 fun l => (F.val.restrictScalars k) (polynomial_rings_eq_lem_7034 l) := hW
  obtain ⟨z, hz, -⟩ := G.polynomial_rings_eq_of_inj_lem_20 (F.val.restrictScalars k) Subtype.val_injective
    (F.val.restrictScalars k) cF polynomial_rings_eq_lem_7034 prop_fld_2202 hWx prop_fld_2202 hWx
  obtain ⟨u, -, hyz⟩ := hz.artin_galois_ne_zero_lem_280 hy
  have hb' : u * ((z b : F) : L) = 1 := by
    have := congrFun hyz b
    rw [hb] at this
    simpa using this.symm
  have huF : u ∈ F := by
    rw [eq_inv_of_mul_eq_one_left hb']
    exact inv_mem (z b).2
  rw [congrFun hyz l]
  exact mul_mem huF (z l).2

theorem artin_galois_le_lem_1848 (G : ω.PolynomialRingsNs1508) (hρ : Homogeneous2 ρ) {E L : Type} [Field E] [Field L] [Algebra k E]
    [Algebra k L] [Algebra E L] [IsScalarTower k E L] {W : G.CoreArithmeticNs62 L} {x : Fin (r + 1) → L} (hW : W.ConvexMeasureNs74 x)
    (c : G.CoreArithmeticNs62 E) {y : Fin (r + 1) → L} {b : Fin (r + 1)}
    (hy : (G.map hρ (IsScalarTower.toAlgHom k E L) c - W).ConvexMeasureNs74 y) (hb : y b = 1) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range y)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range x)) :=
  trdeg_le_of_injective (IntermediateField.inclusion (IntermediateField.adjoin_le_iff.2
    (Set.range_subset_iff.2 fun l => artin_galois_mem_lem_186 G hρ hW c hy hb l)))
    (IntermediateField.inclusion_injective _)

end ArtinGaloisNs2386
end Corollaries.LogCotangent
