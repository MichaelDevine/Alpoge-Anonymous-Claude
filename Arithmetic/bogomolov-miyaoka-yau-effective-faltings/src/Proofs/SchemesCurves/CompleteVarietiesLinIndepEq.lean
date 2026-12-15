module
public import Proofs.PolynomialRings.CompleteVarietiesLePred22
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing
public import Proofs.PolynomialRings.WittSubspaceNs1084DerivEqMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties
open AlgebraicGeometry NumberField Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

namespace SchemesCurvesNs148

private theorem lin_indep_eq_of_card_lem {k K : Type} [Field k] [CharZero k]
    [Field K] [CharZero K] [Algebra k K] {n : ℕ} (x : Fin n → K)
    (hx : LinearIndependent K fun l ↦ KaehlerDifferential.D k K (x l)) :
    AlgebraicIndependent ℚ x := by
  classical
  set v : Fin n → Ω[K⁄k] := fun l ↦ KaehlerDifferential.D k K (x l)
  have hs := hx.linearIndepOn_id
  let b := Basis.extend hs
  have hmem : ∀ l, v l ∈ hs.extend (Set.subset_univ _) := fun l ↦ Basis.subset_extend hs ⟨l, rfl⟩
  let E : Fin n → Derivation k K K := fun l ↦
    (b.coord ⟨v l, hmem l⟩).compDer (KaehlerDifferential.D k K)
  refine Arithmetic2.V.WittSubspaceNs1084.polynomial_rings_prop_lem_658 x
    (fun l ↦ (E l).restrictScalars ℚ) fun j i ↦ ?_
  have hb : b ⟨v j, hmem j⟩ = v j := Basis.extend_apply_self hs _
  change b.coord ⟨v i, hmem i⟩ (v j) = _
  rw [← hb, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  simp only [Subtype.mk.injEq, hx.injective.eq_iff]

private theorem schemes_curves_mem_lem_328 {k K : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
    (L : IntermediateField ℚ K) (hk : ∀ a : k, algebraMap k K a ∈ L) {S : Set K}
    (hS : S ⊆ L) {f : K} (hf : f ∈ Algebra.adjoin k S) : f ∈ L :=
  Algebra.adjoin_induction (fun _ h ↦ hS h) hk (fun _ _ _ _ ↦ L.add_mem)
    (fun _ _ _ _ ↦ L.mul_mem) hf

private theorem schemes_curves_mem_lem_260 {k : Type} [Field k] (V : SchemesCurvesPointsNs k) {ι : Type} [Finite ι]
    (D : ι → V.SchemesCurvesNs8) (x : V.X) :
    ∃ U : V.X.affineOpens, x ∈ U.1 ∧ ∀ a, (D a).IsSchemesCurvesMemPred18 U ((D a).eqn x) := by
  choose O h_eq_hyp_5250 hO using fun a ↦ (D a).locally x
  have hopen : IsOpen (⋂ a, (O a : Set V.X)) := isOpen_iInter_of_finite fun a ↦ (O a).isOpen
  have hx : x ∈ ⋂ a, (O a : Set V.X) := Set.mem_iInter.2 h_eq_hyp_5250
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, h_det_mem_hyp_6⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open hx hopen
  exact ⟨⟨W, hW⟩, hxW, fun a y hy ↦ hO a y (Set.mem_iInter.1 (h_det_mem_hyp_6 hy) a)⟩

end SchemesCurvesNs148

open SchemesCurvesNs148 in
theorem schemes_curves_eq_lem_3776 : SchemesCurvesNs148 := by
  intro hprim h_step_hyp_46074 h_eq_hyp_7502 hbasis k _ _ V ι _ D
  classical
  obtain ⟨θ, h_ne_zero_hyp_2022, hθ⟩ := hprim k
  have h_le_hyp_12946 : (θ : k) ≠ 0 := fun h ↦ h_ne_zero_hyp_2022 (by exact_mod_cast h)
  set c : V.K := algebraMap k V.K (θ : k) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact (map_ne_zero_iff _ (algebraMap k V.K).injective).2 h_le_hyp_12946
  choose W hxW h_step_hyp_38784 using schemes_curves_mem_lem_260 V D
  have : CompactSpace V.X := QuasiCompact.compactSpace_of_compactSpace V.toBase
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ ((W x).1 : Set V.X))
    (fun x ↦ (W x).1.isOpen) (fun x _ ↦ Set.mem_iUnion.2 ⟨x, hxW x⟩)
  set q := T.card
  let pt : Fin (q + 1) → V.X := Fin.cons (genericPoint V.X) fun i ↦ (T.equivFin.symm i : V.X)
  let U : Fin (q + 1) → V.X.affineOpens := fun i ↦ W (pt i)
  have coeff_ne_zero_of_val_lem : ∀ i, ∃ x, x ∈ (U i).1 := fun i ↦ ⟨pt i, hxW _⟩
  choose h_step_hyp_15034 core_arithmetic_eq_lem_5630 h_mem_hyp_1378 using fun i ↦ h_step_hyp_46074 k V (U i) (coeff_ne_zero_of_val_lem i)
  set S := Finset.univ.sup h_step_hyp_15034
  have h_step_hyp_59778 : ∀ i, h_step_hyp_15034 i ≤ S := fun i ↦ Finset.le_sup (Finset.mem_univ i)
  let t : Fin (q + 1) → Fin (S + 1) → V.K := fun i j ↦
    if h : (j : ℕ) < h_step_hyp_15034 i then (if core_arithmetic_eq_lem_5630 i ⟨j, h⟩ = 0 then 1 else core_arithmetic_eq_lem_5630 i ⟨j, h⟩) else c
  have hadj : ∀ i, Algebra.adjoin k (Set.range (t i)) = Algebra.adjoin k (Set.range (core_arithmetic_eq_lem_5630 i)) := by
    intro i
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      simp only [t]
      split_ifs
      · exact one_mem _
      · exact Algebra.subset_adjoin ⟨_, rfl⟩
      · exact Subalgebra.algebraMap_mem _ _
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      by_cases h0 : core_arithmetic_eq_lem_5630 i j = 0
      · rw [h0]
        exact zero_mem _
      · have hj : (j : ℕ) < S + 1 := Nat.lt_succ_of_le ((Nat.le_of_lt j.2).trans (h_step_hyp_59778 i))
        refine Algebra.subset_adjoin ⟨⟨j, hj⟩, ?_⟩
        simp [t, j.2, h0]
  have h_step_hyp_10212 : ∀ i, MvpolyPolyIdealStruct80 (U i) (t i) := fun i f ↦ (h_mem_hyp_1378 i f).trans (by rw [hadj])
  obtain ⟨I, hI, -⟩ := hbasis k V (U 0) (S + 1) (t 0) (pt 0) (h_step_hyp_10212 0) (hxW _)
  refine ⟨q, S + 1,
    { U := U, t := t, base := I, covers := ?_, mvpolyPolyDef_1202 := h_step_hyp_10212, ne_zero := ?_,
      schemes_curves_ne_zero_lem_170 := ?_, independent := lin_indep_eq_of_card_lem _ hI },
    coeff_ne_zero_of_val_lem, fun a i ↦ ⟨(D a).eqn (pt i), h_step_hyp_38784 _ a⟩⟩
  · intro x
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ x))
    refine ⟨(T.equivFin ⟨y, hy⟩).succ, ?_⟩
    simpa [U, pt] using hxy
  · intro i j
    simp only [t]
    split_ifs with h1 h2
    · exact one_ne_zero
    · exact h2
    · exact hc0
  · set L := IntermediateField.adjoin ℚ (Set.range (t 0))
    have prop_fld_2202 : c ∈ L := by
      refine IntermediateField.subset_adjoin ℚ _ ⟨⟨S, Nat.lt_succ_self S⟩, ?_⟩
      have : ¬ S < h_step_hyp_15034 0 := not_lt.2 (h_step_hyp_59778 0)
      simp [t, this]
    have h_lt_hyp_880 : ∀ a : k, algebraMap k V.K a ∈ L := by
      let φ : k →ₐ[ℚ] V.K := IsScalarTower.toAlgHom ℚ k V.K
      have hle : IntermediateField.adjoin ℚ {(θ : k)} ≤ L.comap φ :=
        IntermediateField.adjoin_simple_le_iff.2 prop_fld_2202
      intro a
      exact hle (hθ ▸ IntermediateField.mem_top)
    change L = ⊤
    refine eq_top_iff.2 fun f _ ↦ ?_
    obtain ⟨a, b, hab, hb, hbf⟩ := h_eq_hyp_7502 k V (U 0) (genericPoint V.X) f
      (schemes_curves_exists_lem_304 (hxW (pt 0))) (schemes_curves_mem_lem_336 f)
    have hmem : ∀ g : V.K, (∀ y ∈ (U 0).1, PolynomialRingsNs314 y g) → g ∈ L := fun g hg ↦
      schemes_curves_mem_lem_328 L h_lt_hyp_880
        (by rintro _ ⟨j, rfl⟩; exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)
        ((h_step_hyp_10212 0 g).1 hg)
    have hfab : f = a / b := eq_div_of_mul_eq hb.1 (by rw [mul_comm]; exact hbf)
    rw [hfab]
    exact L.div_mem (hmem a fun y hy ↦ (hab y hy).1) (hmem b fun y hy ↦ (hab y hy).2)

end Arithmetic2.CompleteVarieties
