import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

private theorem matrix_linear_prop_lem_1778 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (E : SchemesCurvesNs8 k F)
    (α : Place k F → F) : α ∈ submoduleDef_54 E ↔ ∀ P : Place k F, P.suppSumProdDef (-(E P)) (α P) := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact fun P => P.matrix_linear_le_lem_2294 _
  | add x y _ _ hx hy => exact fun P => hA k F P _ _ _ (hx P) (hy P)
  | smul c x _ hx =>
    intro P
    have h := P.matrix_linear_le_lem_176 hM (P.artin_galois_eq_lem_1500 hC c) (hx P)
    rw [zero_add] at h
    simpa [Algebra.smul_def] using h

private theorem submodule_iff_lem_8 {E E' : SchemesCurvesNs8 k F} (h : E ≤ E') : submoduleDef_54 E ≤ submoduleDef_54 E' :=
  Submodule.span_mono fun _ hα P => P.sum_mem_lem_1812 (by have := h P; omega) (hα P)

omit [MatrixLinearNs232 k F] in
private theorem witt_subspace_le_lem_98 {D : SchemesCurvesNs8 k F} (h : 0 ≤ D) : 0 ≤ D.deg_ne_lem := by
  unfold SchemesCurvesNs8.deg_ne_lem Finsupp.sum
  exact Finset.sum_nonneg fun P _ => by simpa using h P

omit [MatrixLinearNs232 k F] in
private theorem polynomial_rings_eq_lem_1690 (P : Place k F) : SchemesCurvesNs8.deg_ne_lem (Finsupp.single P 1 : SchemesCurvesNs8 k F) = 1 := by
  unfold SchemesCurvesNs8.deg_ne_lem
  exact Finsupp.sum_single_index rfl

private theorem submodule_le_lem_10 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (hV : ArtinGaloisStruct298)
    (hP : ArtinGaloisStruct334) (E : SchemesCurvesNs8 k F) (P : Place k F) :
    ∃ e : Place k F → F,
      submoduleDef_54 (E + Finsupp.single P 1) ≤ submoduleDef_54 E ⊔ Submodule.span k {e} := by
  have hz : P.nat_deg_exists_lem P.polynomial_rings_exists_lem_18 = 1 := P.matrix_linear_exists_lem_1188 hP
  have h_step_hyp_21172 : P.polynomial_rings_exists_lem_18 ≠ 0 := P.matrix_linear_ne_zero_lem_230 hP
  set e : Place k F → F := Pi.single P (P.polynomial_rings_exists_lem_18 ^ (-(E P + 1))) with he
  refine ⟨e, ?_⟩
  rw [submoduleDef_54, Submodule.span_le]
  intro α hα
  have h_step_hyp_43942 : P.suppSumProdDef (-(E P + 1)) (α P) := by simpa using hα P
  have h_norm_sum_le_hyp_2 : P.suppSumProdDef (E P + 1) (P.polynomial_rings_exists_lem_18 ^ (E P + 1)) :=
    Or.inr (by rw [P.artin_galois_eq_zero_lem_668 hM h_step_hyp_21172, hz, mul_one])
  have h_mem_hyp_3560 : P.suppSumProdDef (-(E P + 1)) (P.polynomial_rings_exists_lem_18 ^ (-(E P + 1))) :=
    Or.inr (by rw [P.artin_galois_eq_zero_lem_668 hM h_step_hyp_21172, hz, mul_one])
  have h0 : P.suppSumProdDef 0 (α P * P.polynomial_rings_exists_lem_18 ^ (E P + 1)) := by simpa using P.matrix_linear_le_lem_176 hM h_step_hyp_43942 h_norm_sum_le_hyp_2
  have h1 := P.matrix_linear_prop_lem_254 hV h0
  set c := P.val (α P * P.polynomial_rings_exists_lem_18 ^ (E P + 1))
  have hmem : α - c • e ∈ submoduleDef_54 E := by
    rw [matrix_linear_prop_lem_1778 hM hA hC]
    intro Q
    by_cases hQ : Q = P
    · rw [hQ]
      have heq : (α - c • e) P =
          (α P * P.polynomial_rings_exists_lem_18 ^ (E P + 1) - algebraMap k F c) * P.polynomial_rings_exists_lem_18 ^ (-(E P + 1)) := by
        rw [Pi.sub_apply, Pi.smul_apply, he, Pi.single_eq_same, Algebra.smul_def, sub_mul, mul_assoc,
          ← zpow_add₀ h_step_hyp_21172, add_neg_cancel, zpow_zero, mul_one]
      rw [heq]
      have h2 := P.matrix_linear_le_lem_176 hM h1 h_mem_hyp_3560
      rwa [show (1 : ℤ) + -(E P + 1) = -(E P) by ring] at h2
    · have h_step_hyp_26800 : Q.suppSumProdDef (-((E + Finsupp.single P 1 : SchemesCurvesNs8 k F) Q)) (α Q) := hα Q
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hQ, add_zero] at h_step_hyp_26800
      simpa [he, Pi.single_eq_of_ne hQ] using h_step_hyp_26800
  have hsplit : α = (α - c • e) +
      c • e := by abel
  rw [hsplit]
  exact Submodule.add_mem_sup hmem
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

private theorem submodule_card_le_lem_2 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (hV : ArtinGaloisStruct298)
    (hP : ArtinGaloisStruct334) (n : ℕ) : ∀ E B : SchemesCurvesNs8 k F, E ≤ B → (B - E).deg_ne_lem = n →
      ∃ s : Finset (Place k F → F), (s.card : ℤ) ≤ (B - E).deg_ne_lem ∧
        submoduleDef_54 B ≤ submoduleDef_54 E ⊔ Submodule.span k (s : Set (Place k F → F)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E B h_eq_hyp_3718 IsPolyCoeffNatDegLePred6
  by_cases h_step_hyp_35208 : B = E
  · subst h_step_hyp_35208
    exact ⟨∅, by simp [SchemesCurvesNs8.deg_ne_lem], le_sup_left⟩
  obtain ⟨P, hP'⟩ : ∃ P, E P < B P := by
    by_contra hno
    push Not at hno
    exact h_step_hyp_35208 (Finsupp.ext fun Q => le_antisymm (hno Q) (h_eq_hyp_3718 Q))
  have h_le_hyp_7248 : E + Finsupp.single P 1 ≤ B := by
    intro Q
    rw [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · simpa using h_eq_hyp_3718 Q
  have h_finrank_le_hyp_42 : (B - (E + Finsupp.single P 1)).deg_ne_lem = (B - E).deg_ne_lem - 1 := by
    rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, SchemesCurvesNs8.witt_subspace_le_lem_1044, polynomial_rings_eq_lem_1690, SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258]; ring
  have hnn := witt_subspace_le_lem_98 (sub_nonneg.mpr h_le_hyp_7248)
  obtain ⟨s, hs, hle⟩ := ih (B - (E + Finsupp.single P 1)).deg_ne_lem.toNat (by omega) _ B h_le_hyp_7248
    (by omega)
  obtain ⟨e, he⟩ := submodule_le_lem_10 hM hA hC hV hP E P
  refine ⟨insert e s, ?_, ?_⟩
  · have := Finset.card_insert_le e s
    have : ((insert e s).card : ℤ) ≤ s.card + 1 := by exact_mod_cast this
    omega
  · calc submoduleDef_54 B ≤ submoduleDef_54 (E + Finsupp.single P 1) ⊔ Submodule.span k (s : Set _) := hle
      _ ≤ (submoduleDef_54 E ⊔ Submodule.span k {e}) ⊔ Submodule.span k (s : Set _) := sup_le_sup_right he _
      _ = submoduleDef_54 E ⊔ Submodule.span k ((insert e s : Finset _) : Set (Place k F → F)) := by
        rw [Finset.coe_insert, Submodule.span_insert, sup_assoc]

private theorem matrix_linear_le_lem_574 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412)
    {α : Place k F → F} (hα : α ∈ submoduleDef_68 k F) (B : SchemesCurvesNs8 k F) :
    ∃ B₁ : SchemesCurvesNs8 k F, B ≤ B₁ ∧ α ∈ submoduleDef_54 B₁ := by
  induction hα using Submodule.span_induction with
  | mem x hx =>
    have hfin : (Function.support fun P : Place k F => max 0 (-(P.nat_deg_exists_lem (x P)))).Finite := by
      refine Set.Finite.subset hx fun P hP => ?_
      simp only [Function.mem_support] at hP
      show ¬ P.suppSumProdDef 0 (x P)
      rintro (h | h)
      · rw [h, P.artin_galois_eq_zero_lem_4] at hP
        simp at hP
      · exact hP (max_eq_left (by omega))
    refine ⟨B ⊔ SchemesCurvesNs8.wittCoeffWittDef fun P : Place k F => max 0 (-(P.nat_deg_exists_lem (x P))), le_sup_left, ?_⟩
    rw [matrix_linear_prop_lem_1778 hM hA hC]
    intro P
    have hB : max 0 (-(P.nat_deg_exists_lem (x P))) ≤ (B ⊔ SchemesCurvesNs8.wittCoeffWittDef fun P : Place k F =>
        max 0 (-(P.nat_deg_exists_lem (x P)))) P := by
      rw [Finsupp.sup_apply, SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 _ hfin]
      exact le_sup_right
    have := le_max_right 0 (-(P.nat_deg_exists_lem (x P)))
    exact Or.inr (by omega)
  | zero => exact ⟨B, le_rfl, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨B₁, h₁, hx⟩ := hx
    obtain ⟨B₂, -, hy⟩ := hy
    exact ⟨B₁ ⊔ B₂, le_sup_of_le_left h₁,
      Submodule.add_mem _ (submodule_iff_lem_8 le_sup_left hx) (submodule_iff_lem_8 le_sup_right hy)⟩
  | smul c x _ hx =>
    obtain ⟨B₁, h₁, hx⟩ := hx
    exact ⟨B₁, h₁, Submodule.smul_mem _ c hx⟩

private theorem submodule_finite_lem_8 {V : Type} [AddCommGroup V] [Module k V]
    {M N W : Submodule k V} [FiniteDimensional k W] (h : M ≤ N ⊔ W) :
    FiniteDimensional k (M ⧸ Submodule.comap M.subtype N) := by
  let f : M →ₗ[k] V ⧸ N := N.mkQ ∘ₗ M.subtype
  have det_exists_lem_30 : LinearMap.ker f = Submodule.comap M.subtype N := by
    ext x
    simp [f, Submodule.Quotient.mk_eq_zero]
  have hr : LinearMap.range f ≤ W.map N.mkQ := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h x.2)
    refine ⟨b, hb, ?_⟩
    have ha0 : N.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ha
    simp only [f, LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply, ← hab,
      map_add, ha0, zero_add]
  have : FiniteDimensional k (LinearMap.range f) := Submodule.finiteDimensional_of_le hr
  exact LinearEquiv.finiteDimensional
    ((Submodule.quotEquivOfEq _ _ det_exists_lem_30.symm).trans f.quotKerEquivRange).symm

private theorem matrix_linear_mem_of_finrank_lem (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (hV : ArtinGaloisStruct298)
    (hP : ArtinGaloisStruct334) (hI : ArtinGaloisStruct230) (hL : ArtinGaloisStruct182) {B B₁ : SchemesCurvesNs8 k F} (h_nat_deg_eq_hyp_30 : B ≤ B₁)
    (IsPolyCoeffNatDegLePred6 : (B₁ - B).deg_ne_lem ≤ (Module.finrank k (matrixDef_200 k B₁) : ℤ) - Module.finrank k (matrixDef_200 k B))
    {α : Place k F → F} (hα : α ∈ submoduleDef_54 B₁) : α ∈ submoduleDef_54 B ⊔ prod_eq_lem_8 k F := by
  obtain ⟨s, hs, hle⟩ := submodule_card_le_lem_2 hM hA hC hV hP _ B B₁ h_nat_deg_eq_hyp_30
    (Int.toNat_of_nonneg (witt_subspace_le_lem_98 (sub_nonneg.mpr h_nat_deg_eq_hyp_30))).symm
  let c : F →ₗ[k] (Place k F → F) := LinearMap.pi fun _ => LinearMap.id
  let T := (Submodule.span k (s : Set (Place k F → F))).map (submoduleDef_54 B).mkQ
  have hT : ∀ x ∈ submoduleDef_54 B₁, (submoduleDef_54 B).mkQ x ∈ T := by
    intro x hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hle hx)
    refine ⟨b, hb, ?_⟩
    have ha0 : (submoduleDef_54 B).mkQ a = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ha
    rw [← hab, map_add, ha0, zero_add]
  have h_eq_hyp_5226 : ∀ (D : SchemesCurvesNs8 k F) (f : F), c f ∈ submoduleDef_54 D ↔ f ∈ matrixDef_200 k D := by
    intro D f
    rw [matrix_linear_prop_lem_1778 hM hA hC, hI k F]
    rfl
  let ψ : matrixDef_200 k B₁ →ₗ[k] (Place k F → F) ⧸ submoduleDef_54 B := (submoduleDef_54 B).mkQ ∘ₗ c ∘ₗ (matrixDef_200 k B₁).subtype
  have hrange : LinearMap.range ψ ≤ T := by
    rintro _ ⟨f, rfl⟩
    exact hT _ ((h_eq_hyp_5226 B₁ f).mpr f.2)
  have := hL k F B₁
  have := hL k F B
  have det_exists_lem_30 : (LinearMap.ker ψ).map (matrixDef_200 k B₁).subtype ≤ matrixDef_200 k B := by
    rintro _ ⟨f, hf, rfl⟩
    have hf' : (submoduleDef_54 B).mkQ (c f) = 0 := hf
    exact (h_eq_hyp_5226 B f).mp ((Submodule.Quotient.mk_eq_zero _).mp hf')
  have h_scheme_hyp_20 := Submodule.finrank_mono det_exists_lem_30
  rw [Submodule.finrank_map_subtype_eq] at h_scheme_hyp_20
  have hrk := LinearMap.finrank_range_add_finrank_ker ψ
  have h_le_hyp_6890 : Module.finrank k T ≤ s.card :=
    (Submodule.finrank_map_le _ _).trans (finrank_span_finset_le_card s)
  have heq : LinearMap.range ψ = T := Submodule.eq_of_le_of_finrank_le hrange (by omega)
  obtain ⟨f, hf⟩ : (submoduleDef_54 B).mkQ α ∈ LinearMap.range ψ := heq ▸ hT α hα
  have hdiff : α - c f ∈ submoduleDef_54 B := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    have : (submoduleDef_54 B).mkQ (c f) = (submoduleDef_54 B).mkQ α := hf
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply] at this
    rw [this, sub_self]
  have hsplit : α = (α - c f) + c f := by abel
  rw [hsplit]
  exact Submodule.add_mem_sup hdiff (LinearMap.mem_range_self c f)

theorem matrix_linear_eq_lem_9456 : IsArtinGaloisEqPred1862 := by
  intro hAI h_eq_hyp_8782 hL h_step_hyp_55878 _ hI _ hM hA hC _ hV hP k F _ _ _ _
  obtain ⟨γ, hγ⟩ := h_eq_hyp_8782 k F
  obtain ⟨g, ⟨B₀, hB₀⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ E : SchemesCurvesNs8 k F, z = E.deg_ne_lem + 1 - Module.finrank k (matrixDef_200 k E))
    ⟨γ, by rintro _ ⟨E, rfl⟩; have := hγ E; omega⟩ ⟨_, 0, rfl⟩
  have h_exists_hyp_178 : ∀ B, B₀ ≤ B → (Module.finrank k (matrixDef_200 k B) : ℤ) = B.deg_ne_lem + 1 - g := by
    intro B hB
    have h1 := h_step_hyp_55878 k F B₀ B hB
    have h2 := hmax _ ⟨B, rfl⟩
    rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258] at h1
    omega
  have h_mem_hyp_1406 : ∀ B, B₀ ≤ B → submoduleDef_68 k F ≤ submoduleDef_54 B ⊔ prod_eq_lem_8 k F := by
    intro B hB α hα
    obtain ⟨B₁, h_step_hyp_36798, hα₁⟩ := matrix_linear_le_lem_574 hM hA hC hα B
    refine matrix_linear_mem_of_finrank_lem hM hA hC hV hP hI hL h_step_hyp_36798 ?_ hα₁
    have := h_exists_hyp_178 B hB
    have := h_exists_hyp_178 B₁ (hB.trans h_step_hyp_36798)
    rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258]
    omega
  refine ⟨g, fun E => ?_⟩
  obtain ⟨s, -, hle⟩ := submodule_card_le_lem_2 hM hA hC hV hP _ E (E ⊔ B₀) le_sup_left
    (Int.toNat_of_nonneg (witt_subspace_le_lem_98 (sub_nonneg.mpr le_sup_left))).symm
  have hfd : FiniteDimensional k (mvpolyPolyDef_588 k E) := by
    have h : submoduleDef_68 k F ≤ (submoduleDef_54 E ⊔ prod_eq_lem_8 k F) ⊔ Submodule.span k (s : Set (Place k F → F)) :=
      (h_mem_hyp_1406 _ le_sup_right).trans (sup_le (hle.trans (sup_le_sup_right le_sup_left _))
        (le_sup_right.trans le_sup_left))
    exact submodule_finite_lem_8 h
  refine ⟨hfd, ?_⟩
  obtain ⟨-, hidx⟩ := hAI k F E (E ⊔ B₀) le_sup_left hfd
  have witt_subspace_eq_zero_lem_174 : finrankDef_8 k (E ⊔ B₀) = 0 := by
    unfold finrankDef_8
    have htop := Submodule.comap_subtype_eq_top.mpr (h_mem_hyp_1406 (E ⊔ B₀) le_sup_right)
    have : Subsingleton (mvpolyPolyDef_588 k (E ⊔ B₀)) := ⟨fun a b => by
      induction a using Submodule.Quotient.induction_on with | _ a =>
      induction b using Submodule.Quotient.induction_on with | _ b =>
      rw [Submodule.Quotient.eq, htop]
      exact Submodule.mem_top⟩
    exact Module.finrank_zero_of_subsingleton
  have := h_exists_hyp_178 (E ⊔ B₀) le_sup_right
  rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, witt_subspace_eq_zero_lem_174] at hidx
  push_cast at hidx
  omega

end Arithmetic2.CoreArithmeticNs3662
