import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred16
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.MatrixLinearNs2732

open CoreArithmeticNs3662 IntermediateField

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [Algebra L K]
  [IsScalarTower L Ω K]

def matrixLinearDef_942 (D : Derivation ℤ K K) (h : ∀ c : L, D (algebraMap L K c) = 0) : Derivation L K K where
  toFun := D
  map_add' := D.map_add
  map_smul' c f := by simp [Algebra.smul_def, D.leibniz, h]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem matrix_linear_eq_lem_2134 (D : Derivation ℤ K K) (h : ∀ c : L, D (algebraMap L K c) = 0) (f : K) :
    matrixLinearDef_942 D h f = D f := rfl

theorem matrix_linear_prop_lem_2412 {t : Ω} {x : K} (hL : CoreArithmeticValuesNs L t) (h_step_hyp_61992 : CoreArithmeticValuesNs Ω x) :
    Algebra.IsAlgebraic L⟮algebraMap Ω K t, x⟯ K := by
  set E := L⟮algebraMap Ω K t, x⟯
  have hx : x ∈ E := subset_adjoin L _ (by simp)
  have mvpoly_poly_coeff_eq_lem_106 : ∀ a : L⟮t⟯, algebraMap Ω K a ∈ E := by
    intro a
    have hle : (L⟮t⟯).map (IsScalarTower.toAlgHom L Ω K) ≤ E := by
      rw [adjoin_map, Set.image_singleton]
      exact adjoin.mono _ _ _ (by simp)
    exact hle ⟨a, a.2, rfl⟩
  let f : L⟮t⟯ →+* E := ((algebraMap Ω K).comp (L⟮t⟯).val.toRingHom).codRestrict E mvpoly_poly_coeff_eq_lem_106
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext ((algebraMap Ω K).injective (congrArg Subtype.val hab))
  have h_step_hyp_21886 : ∀ w : Ω, IsAlgebraic E (algebraMap Ω K w) := fun w =>
    (hL.alg.isAlgebraic w).ringHom_of_comp_eq f (algebraMap Ω K) hf (by ext; rfl)
  set E₂ := adjoin E (Set.range (algebraMap Ω K))
  have : Algebra.IsAlgebraic E E₂ := isAlgebraic_adjoin fun y ⟨w, hw⟩ => hw ▸ (h_step_hyp_21886 w).isIntegral
  have hrange : ∀ w : Ω, algebraMap Ω K w ∈ E₂.toSubfield := fun w => subset_adjoin E _ ⟨w, rfl⟩
  have hle : Ω⟮x⟯ ≤ E₂.toSubfield.toIntermediateField hrange :=
    adjoin_le_iff.2 (by simpa using E₂.algebraMap_mem ⟨x, hx⟩)
  let f₂ : Ω⟮x⟯ →+* E₂ := (Ω⟮x⟯).val.toRingHom.codRestrict E₂ fun a => hle a.2
  have hf₂ : Function.Injective f₂ := fun a b hab => by
    have h := congrArg Subtype.val hab
    exact Subtype.ext h
  have : Algebra.IsAlgebraic E₂ K := ⟨fun z =>
    (h_step_hyp_61992.alg.isAlgebraic z).ringHom_of_comp_eq f₂ (RingHom.id K) hf₂ (by ext; rfl)⟩
  exact Algebra.IsAlgebraic.trans E E₂ K

theorem mvpoly_poly_val_le_lem {t : Ω} {x : K} (hL : CoreArithmeticValuesNs L t) (h_step_hyp_61992 : CoreArithmeticValuesNs Ω x) :
    AlgebraicIndependent L fun o : Option Unit => o.elim x fun _ => algebraMap Ω K t := by
  rw [AlgebraicIndependent.option_iff, algebraicIndependent_unique_type_iff]
  refine ⟨hL.trans.ringHom_of_comp_eq (RingHom.id L) (algebraMap Ω K) Function.surjective_id
    (algebraMap Ω K).injective (by ext; simp [IsScalarTower.algebraMap_apply L Ω K]), ?_⟩
  let B := (IsScalarTower.toAlgHom L Ω K).range
  have hB : Transcendental B x :=
    h_step_hyp_61992.trans.ringHom_of_comp_eq (IsScalarTower.toAlgHom L Ω K).rangeRestrict (RingHom.id K)
      (IsScalarTower.toAlgHom L Ω K).rangeRestrict_surjective Function.injective_id (by ext; rfl)
  refine hB.of_tower_top_of_subalgebra_le (Algebra.adjoin_le ?_)
  rintro _ ⟨_, rfl⟩
  exact ⟨t, rfl⟩

theorem matrix_linear_prop_lem_106 (K₀ : IntermediateField L K) (a b : K₀) (h : Algebra.IsAlgebraic L⟮(a : K), (b : K)⟯ K) :
    Algebra.IsAlgebraic L⟮a, b⟯ K₀ := by
  have e : (L⟮a, b⟯).map K₀.val = L⟮(a : K), (b : K)⟯ := by
    rw [adjoin_map, Set.image_pair]; rfl
  let f := ((L⟮a, b⟯).equivMap K₀.val).trans (equivOfEq e)
  exact Algebra.IsAlgebraic.of_ringHom_of_comp_eq f K₀.val.toRingHom f.surjective Subtype.val_injective
    (by ext; rfl)

section WittSubspaceWeightsNs4

variable {k K₀ : Type} [Field k] [Field K₀] [Algebra k K₀]

def mvpolyPolySumDef_66 (t₀ x₀ a : K₀) : K₀ × K₀ →ₗ[K₀] Ω[K₀⁄k] :=
  (LinearMap.fst K₀ K₀ K₀).smulRight (KaehlerDifferential.D k K₀ t₀) +
    (LinearMap.snd K₀ K₀ K₀).smulRight (KaehlerDifferential.D k K₀ x₀ - a • KaehlerDifferential.D k K₀ t₀)

theorem matrix_linear_eq_lem_13920 (t₀ x₀ a : K₀) (v : K₀ × K₀) : mvpolyPolySumDef_66 (k := k) t₀ x₀ a v =
    v.1 • KaehlerDifferential.D k K₀ t₀ + v.2 • (KaehlerDifferential.D k K₀ x₀ - a • KaehlerDifferential.D k K₀ t₀) :=
  rfl

end WittSubspaceWeightsNs4

theorem ideal_exists_of_prime_lem (artin_galois_eq_lem_4258 : MatrixLinearNs1334.LinIndepProdStruct) (htf : ArtinGaloisNs960) (artin_galois_eq_lem_3870 : MatrixLinearNs2346) {t : Ω} {x : K} (hL : CoreArithmeticValuesNs L t)
    (h_step_hyp_61992 : CoreArithmeticValuesNs Ω x) {A A' : Derivation ℤ K K} (hA : MatrixLinearStruct40 L t x A A') (Ψ : Finset K) {ω : K × K} {m : ℕ}
    {s : K} (hω : ω ≠ 0) (hm : 0 < m) (hs : s ≠ 0)
    (h : ∀ V : ValuationSubring K, Over L Ω V → ∃ c : K, c ≠ 0 ∧ c⁻¹ • ω ∈ Submodule.span V (matrixDef_2 A A' '' Ψ) ∧
      s * c ^ m ∈ V ∧ s * c ^ m * algebraMap Ω K t ∈ V ∧ s * c ^ m * x ∈ V) : False := by
  classical
  have := hL.char
  have h_step_hyp_61688 : ∀ c : L, A (algebraMap L K c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply L Ω K]; exact hA.const c
  have h_step_hyp_11444 : ∀ c : L, A' (algebraMap L K c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply L Ω K]; exact hA.vert _
  let S : Finset K := Ψ ∪ Ψ.image A ∪ Ψ.image A' ∪ {algebraMap Ω K t, x, s, ω.1, ω.2, A x}
  let K₀ : IntermediateField L K := adjoin L (S : Set K)
  have mem : ∀ z ∈ S, z ∈ K₀ := fun z hz => subset_adjoin L _ hz
  let pt : K → K₀ := fun z => if hz : z ∈ K₀ then ⟨z, hz⟩ else 0
  have matrix_linear_exists_lem_288 : ∀ z ∈ S, (pt z : K) = z := fun z hz => by simp [pt, mem z hz]
  have hΨ : ∀ f ∈ Ψ, f ∈ S ∧ A f ∈ S ∧ A' f ∈ S := fun f hf =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hf)),
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))),
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))⟩
  have hS : ∀ z ∈ ({algebraMap Ω K t, x, s, ω.1, ω.2, A x} : Finset K), (pt z : K) = z :=
    fun z hz => matrix_linear_exists_lem_288 z (Finset.mem_union_right _ hz)
  have ht₀ : (pt (algebraMap Ω K t) : K) = algebraMap Ω K t := hS _ (by simp)
  have hx₀ : (pt x : K) = x := hS _ (by simp)
  have hs₀ : (pt s : K) = s := hS _ (by simp)
  have ha₀ : (pt (A x) : K) = A x := hS _ (by simp)
  have hω₁ : (pt ω.1 : K) = ω.1 := hS _ (by simp)
  have hω₂ : (pt ω.2 : K) = ω.2 := hS _ (by simp)
  set t₀ := pt (algebraMap Ω K t)
  set x₀ := pt x
  set a₀ := pt (A x)
  let dA : Derivation L K₀ K := (matrixLinearDef_942 A h_step_hyp_61688).compAlgebraMap K₀
  let h_step_hyp_19754 : Derivation L K₀ K := (matrixLinearDef_942 A' h_step_hyp_11444).compAlgebraMap K₀
  have h_sum_le_hyp_20 : ∀ y : K₀, dA.liftKaehlerDifferential (KaehlerDifferential.D L K₀ y) = A y := fun y => by
    rw [Derivation.liftKaehlerDifferential_comp_D]; rfl
  have h_step_hyp_22484 : ∀ y : K₀, h_step_hyp_19754.liftKaehlerDifferential (KaehlerDifferential.D L K₀ y) = A' y := fun y => by
    rw [Derivation.liftKaehlerDifferential_comp_D]; rfl
  have matrix_eq_zero_lem_168 : ∀ v : K₀ × K₀, dA.liftKaehlerDifferential (mvpolyPolySumDef_66 t₀ x₀ a₀ v) = v.1 ∧
      h_step_hyp_19754.liftKaehlerDifferential (mvpolyPolySumDef_66 t₀ x₀ a₀ v) = v.2 := by
    intro v
    simp only [matrix_linear_eq_lem_13920, map_add, map_sub, map_smul, h_sum_le_hyp_20, h_step_hyp_22484, ht₀, hx₀, ha₀, hA.mvpolyPolyDerivDef_50, hA.one, hA.vert,
      Algebra.smul_def, IntermediateField.algebraMap_apply]
    constructor <;> ring
  have h_mem_hyp_2074 := htf L K₀ t₀ x₀ (matrix_linear_prop_lem_106 K₀ t₀ x₀ (by rw [ht₀, hx₀]; exact matrix_linear_prop_lem_2412 hL h_step_hyp_61992))
  have hD : ∀ f ∈ Ψ, KaehlerDifferential.D L K₀ (pt f) = mvpolyPolySumDef_66 t₀ x₀ a₀ (pt (A f), pt (A' f)) := by
    intro f hf
    obtain ⟨h1, h2, h3⟩ := hΨ f hf
    have hmem : KaehlerDifferential.D L K₀ (pt f) ∈
        Submodule.span K₀ {KaehlerDifferential.D L K₀ t₀, KaehlerDifferential.D L K₀ x₀} := by
      rw [h_mem_hyp_2074]; exact Submodule.mem_top
    obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.1 hmem
    have e1 := congrArg dA.liftKaehlerDifferential hpq
    have e2 := congrArg h_step_hyp_19754.liftKaehlerDifferential hpq
    simp only [map_add, map_smul, h_sum_le_hyp_20, h_step_hyp_22484, ht₀, hx₀, matrix_linear_exists_lem_288 f h1, hA.mvpolyPolyDerivDef_50, hA.one, hA.vert,
      Algebra.smul_def, IntermediateField.algebraMap_apply] at e1 e2
    have hq : q = pt (A' f) := Subtype.ext (by rw [matrix_linear_exists_lem_288 _ h3]; linear_combination e2)
    have hp : p = pt (A f) - pt (A' f) * a₀ := Subtype.ext (by
      push_cast
      rw [matrix_linear_exists_lem_288 _ h2, ha₀, ← hq]
      linear_combination e1)
    rw [← hpq, hp, hq, matrix_linear_eq_lem_13920]
    simp only [smul_sub, sub_smul, mul_smul]
    abel
  let g : K → K₀ × K₀ := fun f => (pt (A f) / pt f, pt (A' f) / pt f)
  let h_eq_hyp_2736 : Finset (K₀ × K₀) := Ψ.image g
  have h_le_hyp_9586 : ∀ f ∈ Ψ, mvpolyPolySumDef_66 t₀ x₀ a₀ (g f) = (pt f)⁻¹ • KaehlerDifferential.D L K₀ (pt f) := by
    intro f hf
    rw [hD f hf, matrix_linear_eq_lem_13920, matrix_linear_eq_lem_13920]
    simp only [g, div_eq_inv_mul, mul_smul, smul_add]
  have h_step_hyp_54720 : ∀ V₀ : ValuationSubring K₀, ∀ v ∈ Submodule.span V₀ (h_eq_hyp_2736 : Set (K₀ × K₀)),
      mvpolyPolySumDef_66 t₀ x₀ a₀ v ∈ MatrixLinearNs1334.MatrixLinearNs1324 L V₀ := by
    intro V₀ v core_arithmetic_eq_lem_15176
    induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
    | mem v core_arithmetic_eq_lem_15176 =>
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
      rw [h_le_hyp_9586 f hf]
      exact Submodule.subset_span ⟨pt f, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add v w _ _ core_arithmetic_eq_lem_15176 hw => rw [map_add]; exact add_mem core_arithmetic_eq_lem_15176 hw
    | smul a v _ core_arithmetic_eq_lem_15176 =>
      have e1 : a • v = (a : K₀) • v := rfl
      have e2 : a • mvpolyPolySumDef_66 (k := L) t₀ x₀ a₀ v = (a : K₀) • mvpolyPolySumDef_66 (k := L) t₀ x₀ a₀ v := (algebraMap_smul (A := K₀) a _).symm
      rw [e1, LinearMap.map_smul, ← e2]
      exact Submodule.smul_mem _ a core_arithmetic_eq_lem_15176
  let h_step_hyp_41136 : K₀ × K₀ := (pt ω.1, pt ω.2)
  have h_step_hyp_39608 : Prod.map (algebraMap K₀ K) (algebraMap K₀ K) h_step_hyp_41136 = ω := by
    ext <;> simp [h_step_hyp_41136, hω₁, hω₂]
  have h_step_hyp_61606 : Prod.map (algebraMap K₀ K) (algebraMap K₀ K) '' (h_eq_hyp_2736 : Set (K₀ × K₀)) = matrixDef_2 A A' '' (Ψ : Set K) := by
    rw [Finset.coe_image, Set.image_image]
    refine Set.image_congr fun f hf => ?_
    obtain ⟨h1, h2, h3⟩ := hΨ f hf
    simp [g, matrixDef_2, matrix_linear_exists_lem_288 _ h1, matrix_linear_exists_lem_288 _ h2, matrix_linear_exists_lem_288 _ h3]
  have h_ne_zero_hyp_1736 : h_step_hyp_41136 ≠ 0 := fun h0 => hω (by rw [← h_step_hyp_39608, h0]; ext <;> simp)
  have h_eq_hyp_9780 : pt s ≠ 0 := fun h0 => hs (by rw [← hs₀, h0]; simp)
  let y : Option Unit → K₀ := fun o => o.elim x₀ fun _ => t₀
  have h_eq_hyp_322 : ∀ V₀ : ValuationSubring K₀, (∀ a, algebraMap L K₀ a ∈ V₀) → ∃ c : Unit → K₀,
      (∀ i, c i ≠ 0 ∧ (c i)⁻¹ • (fun _ : Unit => mvpolyPolySumDef_66 t₀ x₀ a₀ h_step_hyp_41136) i ∈ MatrixLinearNs1334.MatrixLinearNs1324 L V₀) ∧
      pt s * ∏ i, c i ^ m ∈ V₀ ∧ ∀ j, (pt s * ∏ i, c i ^ m) * y j ∈ V₀ := by
    intro V₀ h_step_hyp_53970
    obtain ⟨V, hV, hV'⟩ := artin_galois_eq_lem_3870 K₀ K V₀
    have h_submodule_mem_hyp_26 : ∀ z : K₀, z ∈ V₀ ↔ (z : K) ∈ V := fun z => by rw [← hV, ValuationSubring.mem_comap]; rfl
    have val_fld_1804 : Over L Ω V := fun c => by
      have hc := (h_submodule_mem_hyp_26 _).1 (h_step_hyp_53970 c)
      show algebraMap Ω K (algebraMap L Ω c) ∈ V
      rw [← IsScalarTower.algebraMap_apply]
      exact hc
    obtain ⟨c, hc, h_poly_hyp_82, h1, h2, h3⟩ := h V val_fld_1804
    obtain ⟨c₀, hc₀, h_le_hyp_14098, mvpoly_poly_submodule_exists_lem_6⟩ := hV' h_eq_hyp_2736 h_step_hyp_41136 c h_ne_zero_hyp_1736 hc (by rw [h_step_hyp_39608, h_step_hyp_61606]; exact h_poly_hyp_82)
    have hu : (c₀ : K) / c ∈ V := by simpa using h_le_hyp_14098
    have e : s * (c₀ : K) ^ m = s * c ^ m * ((c₀ : K) / c) ^ m := by
      rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero m hc)]
    refine ⟨fun _ => c₀, fun _ => ⟨hc₀, ?_⟩, ?_, ?_⟩
    · show c₀⁻¹ • mvpolyPolySumDef_66 t₀ x₀ a₀ h_step_hyp_41136 ∈ _
      rw [← map_smul]
      exact h_step_hyp_54720 V₀ _ mvpoly_poly_submodule_exists_lem_6
    · rw [h_submodule_mem_hyp_26]
      simp only [Finset.univ_unique, Finset.prod_singleton]
      push_cast
      rw [hs₀, e]
      exact mul_mem h1 (pow_mem hu m)
    · intro j
      rw [h_submodule_mem_hyp_26]
      simp only [Finset.univ_unique, Finset.prod_singleton]
      push_cast
      rw [hs₀, e]
      cases j with
      | none =>
        simp only [y, Option.elim, hx₀]
        rw [mul_right_comm]
        exact mul_mem h3 (pow_mem hu m)
      | some _ =>
        simp only [y, Option.elim, ht₀]
        rw [mul_right_comm]
        exact mul_mem h2 (pow_mem hu m)
  have hind : AlgebraicIndependent L y := by
    refine AlgebraicIndependent.of_comp K₀.val ?_
    convert mvpoly_poly_val_le_lem hL h_step_hyp_61992 using 1
    funext o
    cases o <;> simp [y, hx₀, ht₀]
  have hfg : (⊤ : IntermediateField L K₀).FG := fg_top_iff.2 (essFiniteType_iff.2 (fg_adjoin_finset S))
  have matrixLinearDef_1242 : LinearIndependent K₀ fun _ : Unit => mvpolyPolySumDef_66 (k := L) t₀ x₀ a₀ h_step_hyp_41136 := by
    rw [linearIndependent_unique_iff]
    intro h0
    apply h_ne_zero_hyp_1736
    have e1 := (matrix_eq_zero_lem_168 h_step_hyp_41136).1
    have e2 := (matrix_eq_zero_lem_168 h_step_hyp_41136).2
    rw [h0, map_zero] at e1 e2
    exact Prod.ext (Subtype.ext (by simpa using e1.symm)) (Subtype.ext (by simpa using e2.symm))
  exact artin_galois_eq_lem_4258 L K₀ Unit (fun _ => mvpolyPolySumDef_66 t₀ x₀ a₀ h_step_hyp_41136) m (pt s) y hfg matrixLinearDef_1242 hm h_eq_hyp_9780 h_eq_hyp_322 hind

end Arithmetic2.Parshin.ArtinGaloisNs2.MatrixLinearNs2732

namespace Arithmetic2.Parshin.ArtinGaloisNs2

theorem matrix_linear_eq_lem_2904 : IsMatrixLinearEqPred794 := by
  intro artin_galois_eq_lem_4258 htf artin_galois_eq_lem_3870 L Ω K _ _ _ _ _ t x hL h_step_hyp_61992 A A' hA Ψ ω m s hω hm hs h
  let : Algebra L K := ((algebraMap Ω K).comp (algebraMap L Ω)).toAlgebra
  have : IsScalarTower L Ω K := IsScalarTower.of_algebraMap_eq' rfl
  exact MatrixLinearNs2732.ideal_exists_of_prime_lem artin_galois_eq_lem_4258 htf artin_galois_eq_lem_3870 hL h_step_hyp_61992 hA Ψ hω hm hs h

end Arithmetic2.Parshin.ArtinGaloisNs2
