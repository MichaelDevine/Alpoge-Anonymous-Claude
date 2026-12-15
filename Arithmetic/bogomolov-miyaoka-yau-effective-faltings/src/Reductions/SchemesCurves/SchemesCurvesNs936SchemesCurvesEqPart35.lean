import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936Surj8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart6
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart30
import Reductions.SchemesCurves.SchemesCurvesNs936PermCombinatoricsGraph578
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart9
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936PullbackSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936DetEq138
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq484
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart32
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

section h_step_hyp_38652

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}

private theorem schemes_curves_eq_of_scheme_lem_464 {Y Q : Scheme.{u}} (f : Y ⟶ Q) {A B : Q.Opens}
    (h : B ≤ A) (h' : f ⁻¹ᵁ B ≤ f ⁻¹ᵁ A) (z : Γ(Q, A)) :
    (f.appLE B (f ⁻¹ᵁ B) le_rfl).hom ((Q.presheaf.map (homOfLE h).op).hom z)
      = (Y.presheaf.map (homOfLE h').op).hom ((f.appLE A (f ⁻¹ᵁ A) le_rfl).hom z) := by
  have key : Q.presheaf.map (homOfLE h).op ≫ f.appLE B (f ⁻¹ᵁ B) le_rfl
      = f.appLE A (f ⁻¹ᵁ A) le_rfl ≫ Y.presheaf.map (homOfLE h').op := by
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  have h2 := congrArg (fun φ : Γ(Q, A) ⟶ Γ(Y, f ⁻¹ᵁ B) => CommRingCat.Hom.hom φ z) key
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  exact h2

end h_step_hyp_38652

section h_step_hyp_48826

variable {X : Scheme.{u}}

theorem ideal_iff_lem_102 {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hVU : V ≤ U) {x : X} (hx : x ∈ V) (f : Γ(X, U)) :
    (X.presheaf.map (homOfLE hVU).op).hom f ∈ (hV.primeIdealOf ⟨x, hx⟩).asIdeal ↔
      f ∈ (hU.primeIdealOf ⟨x, hVU hx⟩).asIdeal := by
  have hbo : X.basicOpen ((X.presheaf.map (homOfLE hVU).op).hom f) = V ⊓ X.basicOpen f := by
    simp
  constructor
  · intro hmem
    by_contra hf
    have hxb : x ∈ X.basicOpen f := schemes_curves_mem_of_ideal_scheme_lem_30 hU (hVU hx) f hf
    refine schemes_curves_prop_of_ideal_scheme_lem_368 hV hx _ hmem ?_
    rw [hbo]
    exact ⟨hx, hxb⟩
  · intro hmem
    by_contra hf
    have hxb : x ∈ X.basicOpen ((X.presheaf.map (homOfLE hVU).op).hom f) :=
      schemes_curves_mem_of_ideal_scheme_lem_30 hV hx _ hf
    rw [hbo] at hxb
    exact schemes_curves_prop_of_ideal_scheme_lem_368 hU (hVU hx) f hmem hxb.2

end h_step_hyp_48826

section h_step_hyp_29118

variable {k : Type*} [CommRing k] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem schemes_curves_mem_of_ideal_matrix_lem {B : Type*} [CommRing B] [Algebra k B]
    (δ : ι → Derivation k B B) (v x : ι → B) (m : Ideal B)
    (h : ∀ b : ι, v b = 1 ∨ x b ∈ m) :
    (Matrix.of fun a b : ι => δ a (v b * x b)).det
        - (Matrix.of fun a b : ι => δ a (x b)).det * ∏ b : ι, v b ∈ m := by
  have h_eq_hyp_8270 : (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (v b * x b)))
      = (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (x b)))
        * Matrix.diagonal (fun b : ι => (Ideal.Quotient.mk m) (v b)) := by
    ext a b
    rcases h b with core_arithmetic_eq_lem_15176 | hxb
    · simp [Matrix.mul_diagonal, core_arithmetic_eq_lem_15176]
    · have hx0 : (Ideal.Quotient.mk m) (x b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hxb
      simp [Matrix.mul_diagonal, Derivation.leibniz, hx0, mul_comm]
  have h1 : (Ideal.Quotient.mk m) (Matrix.of fun a b : ι => δ a (v b * x b)).det
      = (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (v b * x b))).det := by
    rw [RingHom.map_det]
    rfl
  have h2 : (Ideal.Quotient.mk m) (Matrix.of fun a b : ι => δ a (x b)).det
      = (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (x b))).det := by
    rw [RingHom.map_det]
    rfl
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_prod, h1, h2, h_eq_hyp_8270,
    Matrix.det_mul, Matrix.det_diagonal, sub_self]

theorem matrix_eq_of_ideal_lem_2 {R S : Type*} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (q : R →+* S) (δ : ι → Derivation k R R)
    (δ' : ι → Derivation k S S)
    (h_eq_hyp_1154 : ∀ (a : ι) (r : R), q (δ a r) = δ' a (q r))
    (f : ι → R) (v : ι → Sˣ) (x : ι → S)
    (hf : ∀ b : ι, q (f b) = (v b : S) * x b)
    (m : Ideal S) (hm : m ≠ ⊤)
    (h : ∀ b : ι, v b = 1 ∨ x b ∈ m)
    (diff_det_eq_of_matrix_lem_6 : IsUnit (Matrix.of fun a b : ι => δ' a (x b)).det) :
    (Matrix.of fun a b : ι => δ a (f b)).det ∉ Ideal.comap q m := by
  intro hcon
  rw [Ideal.mem_comap] at hcon
  have h_eq_hyp_8270 : q.mapMatrix (Matrix.of fun a b : ι => δ a (f b))
      = Matrix.of fun a b : ι => δ' a ((v b : S) * x b) := by
    ext a b
    show q (δ a (f b)) = δ' a ((v b : S) * x b)
    rw [h_eq_hyp_1154, hf]
  have hq : q (Matrix.of fun a b : ι => δ a (f b)).det
      = (Matrix.of fun a b : ι => δ' a ((v b : S) * x b)).det := by
    rw [RingHom.map_det, h_eq_hyp_8270]
  rw [hq] at hcon
  have hv1 : ∀ b : ι, ((v b : S)) = 1 ∨ x b ∈ m := by
    intro b
    rcases h b with hb | hb
    · exact Or.inl (by rw [hb, Units.val_one])
    · exact Or.inr hb
  have h3 := schemes_curves_mem_of_ideal_matrix_lem (k := k) δ' (fun b : ι => ((v b : S))) x m hv1
  have h4 : (Matrix.of fun a b : ι => δ' a (x b)).det * ∏ b : ι, ((v b : S)) ∈ m := by
    have h5 := Ideal.sub_mem m hcon h3
    simpa using h5
  have hp : IsUnit (∏ b : ι, ((v b : S))) :=
    Finset.prod_induction (fun b : ι => ((v b : S))) IsUnit (fun r s hr hs => hr.mul hs)
      isUnit_one fun b _ => (v b).isUnit
  exact hm (Ideal.eq_top_of_isUnit_mem m h4 (diff_det_eq_of_matrix_lem_6.mul hp))

end h_step_hyp_29118

section h_step_hyp_29144

theorem matrix_det_eq_of_mvpoly_poly_lem_16 (k : Type*) [CommRing k] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (S : Type*) [CommRing S] [Algebra (MvPolynomial ι k) S] [Algebra k S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (w : ι → S) :
    (SchemesCurvesNs228.schemesCurvesDef_34 k ι S).det
        (fun i : ι => KaehlerDifferential.D k S (w i)) =
      (Matrix.of fun i j : ι => SchemesCurvesNs228.schemesCurvesDef_188 k ι S i (w j)).det := by
  have hM : (SchemesCurvesNs228.schemesCurvesDef_34 k ι S).toMatrix
        (fun i : ι => KaehlerDifferential.D k S (w i))
      = Matrix.of fun i j : ι => SchemesCurvesNs228.schemesCurvesDef_188 k ι S i (w j) := by
    ext i j
    simp only [Matrix.of_apply, Module.Basis.toMatrix_apply]
    rw [SchemesCurvesNs228.schemes_curves_eq_lem_1416]
  rw [Module.Basis.det_apply, hM]

end h_step_hyp_29144

section ArtinGaloisNs760

private theorem ideal_scheme_eq_lem_42 {Y Q : Scheme.{u}} (f : Y ⟶ Q) {U : Q.Opens}
    (hU : IsAffineOpen U) (hW : IsAffineOpen (f ⁻¹ᵁ U)) {y : Y} (hy : y ∈ f ⁻¹ᵁ U) :
    (hU.primeIdealOf ⟨f.base y, hy⟩).asIdeal
      = Ideal.comap (Scheme.Hom.app f U).hom (hW.primeIdealOf ⟨y, hy⟩).asIdeal := by
  have hbo : ∀ s : Γ(Q, U),
      f ⁻¹ᵁ Q.basicOpen s = Y.basicOpen ((Scheme.Hom.app f U).hom s) := by
    intro s
    simp
  ext s
  simp only [Ideal.mem_comap]
  constructor
  · intro hs
    by_contra hcon
    have hyb : y ∈ Y.basicOpen ((Scheme.Hom.app f U).hom s) :=
      schemes_curves_mem_of_ideal_scheme_lem_30 hW hy _ hcon
    rw [← hbo s] at hyb
    exact schemes_curves_prop_of_ideal_scheme_lem_368 hU hy s hs hyb
  · intro hs
    by_contra hcon
    have hxb : f.base y ∈ Q.basicOpen s :=
      schemes_curves_mem_of_ideal_scheme_lem_30 hU hy s hcon
    have hyb : y ∈ f ⁻¹ᵁ Q.basicOpen s := hxb
    rw [hbo s] at hyb
    exact schemes_curves_prop_of_ideal_scheme_lem_368 hW hy _ hs hyb

private theorem schemes_curves_eq_of_ideal_supp_lem_2 {Q : Scheme.{u}} (H : Q.IdealSheafData)
    {x : ↥Q} (hx : x ∈ H.support) : ∃ y : ↥H.subscheme, H.subschemeι.base y = x :=
  (Scheme.IdealSheafData.range_subschemeι H).ge hx

private theorem schemes_curves_le_of_ideal_scheme_lem_56 {Q : Scheme.{u}} (H : Q.IdealSheafData) {U : Q.Opens}
    (hU : IsAffineOpen U) (V : H.subscheme.Opens) {y : ↥H.subscheme}
    (hyU : y ∈ H.subschemeι ⁻¹ᵁ U) (hyV : y ∈ V) :
    ∃ f : Γ(Q, U), y ∈ H.subschemeι ⁻¹ᵁ (Q.basicOpen f) ∧
      H.subschemeι ⁻¹ᵁ (Q.basicOpen f) ≤ V ∧ Q.basicOpen f ≤ U := by
  have h_step_hyp_50912 : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := schemes_curves_prop_of_ideal_scheme_lem_30 H hU
  obtain ⟨g, h_step_hyp_3412, hyg⟩ :=
    h_step_hyp_50912.exists_basicOpen_le (⟨y, ⟨hyV, hyU⟩⟩ : ↥(V ⊓ H.subschemeι ⁻¹ᵁ U)) hyU
  obtain ⟨f, hf⟩ := Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩ g
  have hpre : H.subschemeι ⁻¹ᵁ (Q.basicOpen f) = H.subscheme.basicOpen g := by
    rw [← hf]
    simp
  refine ⟨f, ?_, ?_, Q.basicOpen_le f⟩
  · rw [hpre]
    exact hyg
  · rw [hpre]
    exact le_trans h_step_hyp_3412 inf_le_left

private theorem ideal_eq_lem_436 {R : Type*} [CommRing R] {ι : Type*} (s : Set ι)
    (a b : ι → R) (h : ∀ i ∈ s, ∃ u : R, IsUnit u ∧ a i = u * b i) :
    Ideal.span (a '' s) = Ideal.span (b '' s) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z ⟨i, hi, rfl⟩
    obtain ⟨u, -, hu⟩ := h i hi
    rw [hu]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)
  · rw [Ideal.span_le]
    rintro z ⟨i, hi, rfl⟩
    obtain ⟨u, hunit, hu⟩ := h i hi
    obtain ⟨u', hu'⟩ := hunit.exists_left_inv
    have hb : b i = u' * a i := by
      rw [hu, ← mul_assoc, hu', one_mul]
    rw [hb]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)

private theorem schemes_curves_prop_lem_1222 {n m : ℕ} (hnm : m + 1 = n) (j₀ : Fin n) (len : ℕ)
    (γ : ℕ → Option (Fin n)) (a' : ℕ → Option (Fin m))
    (h_step_hyp_58760 : ∀ i i' : ℕ, i < len → i' < len → ∀ j : Fin n,
      γ i = some j → γ i' = some j → i = i')
    (h_step_hyp_4432 : ∀ i i' : ℕ, i < len → i' < len → ∀ b : Fin m,
      a' i = some b → a' i' = some b → i = i')
    (prop_fld_236 : ∀ i : ℕ, i < len → γ i ≠ some j₀)
    (h_mem_hyp_1448 : ∀ i : ℕ, i < len → ∀ j : Fin n, γ i = some j → ∃ b : Fin m, a' i = some b) :
    ∃ ρ : Fin m ≃ {j : Fin n // j ≠ j₀},
      ∀ i : ℕ, i < len → ∀ (j : Fin n) (b : Fin m), γ i = some j → a' i = some b →
        ((ρ b : Fin n) = j) := by
  classical
  have hQ : ∀ combinatoricsGraphDef_306 : {combinatoricsGraphDef_306 : {j : Fin n // j ≠ j₀} //
        ∃ i, i < len ∧ γ i = some ((combinatoricsGraphDef_306 : {j : Fin n // j ≠ j₀}) : Fin n)},
      ∃ b : Fin m, ∀ i, i < len →
        γ i = some (((combinatoricsGraphDef_306 : {j : Fin n // j ≠ j₀}) : Fin n)) → a' i = some b := by
    rintro ⟨combinatoricsGraphDef_306, i₀, hi₀, h_step_hyp_46566⟩
    obtain ⟨b, hb⟩ := h_mem_hyp_1448 i₀ hi₀ _ h_step_hyp_46566
    refine ⟨b, ?_⟩
    intro i hi hγ
    have : i₀ = i := h_step_hyp_58760 i₀ i hi₀ hi _ h_step_hyp_46566 hγ
    rw [← this]
    exact hb
  choose g hg using hQ
  have hginj : Function.Injective g := by
    intro j₁ j₂ h_ne_zero_hyp_298
    obtain ⟨i₁, hi₁, he₁⟩ := j₁.2
    obtain ⟨i₂, hi₂, he₂⟩ := j₂.2
    have h1 := hg j₁ i₁ hi₁ he₁
    have h2 : a' i₂ = some (g j₁) := by
      rw [h_ne_zero_hyp_298]
      exact hg j₂ i₂ hi₂ he₂
    have hii : i₁ = i₂ := h_step_hyp_4432 i₁ i₂ hi₁ hi₂ (g j₁) h1 h2
    subst hii
    have : (some (((j₁ : {j : Fin n // j ≠ j₀}) : Fin n)))
        = some (((j₂ : {j : Fin n // j ≠ j₀}) : Fin n)) := by rw [← he₁, ← he₂]
    exact Subtype.ext (Subtype.ext (Option.some.inj this))
  have he1 : ∃ e1 : {combinatoricsGraphDef_306 : {j : Fin n // j ≠ j₀} //
        ∃ i, i < len ∧ γ i = some ((combinatoricsGraphDef_306 : {j : Fin n // j ≠ j₀}) : Fin n)}
      ≃ {b : Fin m // ∃ combinatoricsGraphDef_306, g combinatoricsGraphDef_306 = b}, ∀ combinatoricsGraphDef_306, ((e1 combinatoricsGraphDef_306 : {b : Fin m // ∃ combinatoricsGraphDef_306, g combinatoricsGraphDef_306 = b}) : Fin m)
        = g combinatoricsGraphDef_306 := by
    refine ⟨Equiv.ofBijective (fun combinatoricsGraphDef_306 => ⟨g combinatoricsGraphDef_306, ⟨combinatoricsGraphDef_306, rfl⟩⟩) ⟨?_, ?_⟩, fun combinatoricsGraphDef_306 => rfl⟩
    · intro a b hab
      exact hginj (congrArg Subtype.val hab)
    · rintro ⟨b, combinatoricsGraphDef_306, rfl⟩
      exact ⟨combinatoricsGraphDef_306, rfl⟩
  obtain ⟨e1, h_step_hyp_8230⟩ := he1
  have h_finrank_hyp_70 : Fintype.card {j : Fin n // j ≠ j₀} = m := by
    have h1 : Fintype.card {j : Fin n // ¬ (j = j₀)}
        = Fintype.card (Fin n) - Fintype.card {j : Fin n // j = j₀} :=
      Fintype.card_subtype_compl _
    have h2 : Fintype.card {j : Fin n // j ≠ j₀} = n - 1 := by
      rw [show Fintype.card {j : Fin n // j ≠ j₀}
          = Fintype.card {j : Fin n // ¬ (j = j₀)} from rfl, h1, Fintype.card_subtype_eq,
        Fintype.card_fin]
    omega
  have hA : Fintype.card {combinatoricsGraphDef_306 : {j : Fin n // j ≠ j₀} //
        ¬ ∃ i, i < len ∧ γ i = some ((combinatoricsGraphDef_306 : {j : Fin n // j ≠ j₀}) : Fin n)}
      = Fintype.card {j : Fin n // j ≠ j₀}
        - Fintype.card {combinatoricsGraphDef_306 : {j : Fin n // j ≠ j₀} //
            ∃ i, i < len ∧ γ i = some ((combinatoricsGraphDef_306 : {j : Fin n // j ≠ j₀}) : Fin n)} :=
    Fintype.card_subtype_compl _
  have hB : Fintype.card {b : Fin m // ¬ ∃ combinatoricsGraphDef_306, g combinatoricsGraphDef_306 = b}
      = Fintype.card (Fin m) - Fintype.card {b : Fin m // ∃ combinatoricsGraphDef_306, g combinatoricsGraphDef_306 = b} :=
    Fintype.card_subtype_compl _
  have h_card_hyp_100 := Fintype.card_congr e1
  have h_card_hyp_54 : Fintype.card (Fin m) = m := Fintype.card_fin m
  have hcompl : Fintype.card {combinatoricsGraphDef_306 : {j : Fin n // j ≠ j₀} //
        ¬ ∃ i, i < len ∧ γ i = some ((combinatoricsGraphDef_306 : {j : Fin n // j ≠ j₀}) : Fin n)}
      = Fintype.card {b : Fin m // ¬ ∃ combinatoricsGraphDef_306, g combinatoricsGraphDef_306 = b} := by
    omega
  have e2 := Fintype.equivOfCardEq hcompl
  obtain ⟨σ, hσ⟩ : ∃ σ : {j : Fin n // j ≠ j₀} ≃ Fin m,
      ∀ (combinatoricsGraphDef_306 : {j : Fin n // j ≠ j₀})
        (hQ : ∃ i, i < len ∧ γ i = some ((combinatoricsGraphDef_306 : Fin n))), σ combinatoricsGraphDef_306 = g ⟨combinatoricsGraphDef_306, hQ⟩ := by
    refine ⟨(Equiv.sumCompl (fun combinatoricsGraphDef_306 : {j : Fin n // j ≠ j₀} =>
        ∃ i, i < len ∧ γ i = some ((combinatoricsGraphDef_306 : Fin n)))).symm.trans
      ((e1.sumCongr e2).trans (Equiv.sumCompl (fun b : Fin m => ∃ combinatoricsGraphDef_306, g combinatoricsGraphDef_306 = b))), ?_⟩
    intro combinatoricsGraphDef_306 hQ
    have hsymm : (Equiv.sumCompl (fun combinatoricsGraphDef_306 : {j : Fin n // j ≠ j₀} =>
        ∃ i, i < len ∧ γ i = some ((combinatoricsGraphDef_306 : Fin n)))).symm combinatoricsGraphDef_306 = Sum.inl ⟨combinatoricsGraphDef_306, hQ⟩ := by
      apply (Equiv.sumCompl _).injective
      rw [Equiv.apply_symm_apply]
      rfl
    show (Equiv.sumCompl (fun b : Fin m => ∃ combinatoricsGraphDef_306, g combinatoricsGraphDef_306 = b))
      ((e1.sumCongr e2) ((Equiv.sumCompl (fun combinatoricsGraphDef_306 : {j : Fin n // j ≠ j₀} =>
        ∃ i, i < len ∧ γ i = some ((combinatoricsGraphDef_306 : Fin n)))).symm combinatoricsGraphDef_306)) = g ⟨combinatoricsGraphDef_306, hQ⟩
    rw [hsymm]
    show ((e1 ⟨combinatoricsGraphDef_306, hQ⟩ : {b : Fin m // ∃ combinatoricsGraphDef_306, g combinatoricsGraphDef_306 = b}) : Fin m) = g ⟨combinatoricsGraphDef_306, hQ⟩
    exact h_step_hyp_8230 ⟨combinatoricsGraphDef_306, hQ⟩
  refine ⟨σ.symm, ?_⟩
  intro i hi j b hγ hb
  have h_eq_hyp_7040 : j ≠ j₀ := by
    intro hcon
    exact prop_fld_236 i hi (by rw [hγ, hcon])
  have h_step_hyp_55480 : ∃ i', i' < len ∧ γ i' = some (((⟨j, h_eq_hyp_7040⟩ : {j : Fin n // j ≠ j₀}) : Fin n)) :=
    ⟨i, hi, hγ⟩
  have hgb : g ⟨⟨j, h_eq_hyp_7040⟩, h_step_hyp_55480⟩ = b :=
    Option.some.inj ((hg ⟨⟨j, h_eq_hyp_7040⟩, h_step_hyp_55480⟩ i hi hγ).symm.trans hb)
  have h_step_hyp_22900 : σ ⟨j, h_eq_hyp_7040⟩ = b := by
    rw [hσ ⟨j, h_eq_hyp_7040⟩ h_step_hyp_55480, hgb]
  have hfin : σ.symm b = ⟨j, h_eq_hyp_7040⟩ := by
    rw [← h_step_hyp_22900, Equiv.symm_apply_apply]
  exact congrArg Subtype.val hfin

end ArtinGaloisNs760

section PolynomialRingsNs920

variable {X : Scheme.{u}} {k : Type u} [Field k]

private theorem schemes_curves_eq_of_ideal_card_lem_4 {p : X ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.Smooth p]
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : SchemesCurvesNs632 p U n)
    (H : X.IdealSheafData) [AlgebraicGeometry.Smooth (H.subschemeι ≫ p)] (j₀ : Fin n)
    (hH : idealSchemeIdealDef_4 H U = c.mvpolyPolyIdealDef_54 {j₀})
    (i : Fin (n - ({j₀} : Finset (Fin n)).card)) (r : Γ(X, U)) :
    (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
        (schemesCurvesDef_602 hU c (cardDef_80 n {j₀} i) r)
      = schemesCurvesDef_602 (schemes_curves_prop_of_ideal_scheme_lem_30 H hU)
          (c.cardIdealDef hU H {j₀} hH) i
          ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom r) := by
  classical
  have h_step_hyp_50912 : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := schemes_curves_prop_of_ideal_scheme_lem_30 H hU
  let h_step_hyp_43930 : Algebra k Γ(X, U) := schemesCurvesDef_540 k p U
  let h_step_hyp_31668 : Algebra k Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) :=
    schemesCurvesDef_540 k (H.subschemeι ≫ p) (H.subschemeι ⁻¹ᵁ U)
  let h_step_hyp_38246 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
  have h_step_hyp_30054 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.mvpoly_poly_prop_lem
  have h_step_hyp_56046 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
    c.mvpoly_poly_prop_lem_322 hU
  let h_step_hyp_41500 : Algebra
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) := (c.cardIdealDef hU H {j₀} hH).algebra
  have h_step_hyp_8048 : IsScalarTower k
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) := (c.cardIdealDef hU H {j₀} hH).mvpoly_poly_prop_lem
  have h_step_hyp_59488 : Algebra.FormallyEtale
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) :=
    (c.cardIdealDef hU H {j₀} hH).mvpoly_poly_prop_lem_322 h_step_hyp_50912
  have hcomm : ∀ a : k,
      (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (algebraMap k Γ(X, U) a)
        = algebraMap k Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) a := by
    intro a
    exact schemes_curves_eq_of_scheme_lem_148 k p H.subschemeι U (H.subschemeι ⁻¹ᵁ U) le_rfl a
  let π : Γ(X, U) →ₐ[k] Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) :=
    { (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom with commutes' := hcomm }
  have h_surj_hyp_4 : Function.Surjective π := by
    intro z
    obtain ⟨w, hw⟩ := Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩ z
    refine ⟨w, ?_⟩
    show (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom w = z
    rw [Scheme.Hom.appLE_eq_app]
    exact hw
  have det_exists_lem_30 : RingHom.ker π.toRingHom = Ideal.span ({c.artinGaloisDef_50 j₀} : Set Γ(X, U)) := by
    have h1 : RingHom.ker (Scheme.Hom.app H.subschemeι U).hom = H.ideal ⟨U, hU⟩ :=
      Scheme.IdealSheafData.ker_subschemeι_app H ⟨U, hU⟩
    have h2 : H.ideal ⟨U, hU⟩
        = Ideal.span (c.artinGaloisDef_50 '' ((({j₀} : Finset (Fin n))) : Set (Fin n))) :=
      c.ideal_eq_lem_158 hU H {j₀} hH
    have h3 : (c.artinGaloisDef_50 '' ((({j₀} : Finset (Fin n))) : Set (Fin n)))
        = ({c.artinGaloisDef_50 j₀} : Set Γ(X, U)) := by
      simp
    show RingHom.ker (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom = _
    rw [Scheme.Hom.appLE_eq_app, h1, h2, h3]
  have coeff_ne_zero_of_val_lem : cardDef_80 n {j₀} i ≠ j₀ := by
    have hnm := schemes_curves_prop_of_card_lem_2 n {j₀} i
    simpa using hnm
  have hD0 : (SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(X, U)
      (ULift.up (cardDef_80 n {j₀} i))) (c.artinGaloisDef_50 j₀) = 0 := by
    rw [← c.schemes_curves_eq_lem_2532 j₀]
    refine SchemesCurvesNs228.schemes_curves_eq_zero_lem_90 k (ULift.{u} (Fin n)) Γ(X, U)
      (ULift.up (cardDef_80 n {j₀} i)) (ULift.up j₀) ?_
    intro hcon
    exact coeff_ne_zero_of_val_lem (congrArg ULift.down hcon)
  set δ := SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(X, U)
      (ULift.up (cardDef_80 n {j₀} i)) with h_step_hyp_59250
  set δ' := idealSurjDef π h_surj_hyp_4 (c.artinGaloisDef_50 j₀) det_exists_lem_30 δ hD0 with h_step_hyp_61952
  have hdesc : ∀ z : Γ(X, U), δ' (π z) = π (δ z) := fun z =>
    schemes_curves_eq_of_ideal_surj_lem_4 π h_surj_hyp_4 (c.artinGaloisDef_50 j₀) det_exists_lem_30 δ hD0 z
  have zmodDef_48 : ∀ b : ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)),
      δ' (SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) b)
        = if b = ULift.up i then (1 : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U)) else 0 := by
    intro b
    have hcb : SchemesCurvesNs228.artinGaloisDef_50 k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) b
        = (c.cardIdealDef hU H {j₀} hH).artinGaloisDef_50 b.down :=
      (c.cardIdealDef hU H {j₀} hH).schemes_curves_eq_lem_2532 b.down
    have hcd : (c.cardIdealDef hU H {j₀} hH).artinGaloisDef_50 b.down
        = π (c.artinGaloisDef_50 (cardDef_80 n {j₀} b.down)) :=
      SchemesCurvesNs632.schemes_curves_eq_of_ideal_card_lem c hU H {j₀} hH b.down
    rw [hcb, hcd, hdesc]
    by_cases hb : b.down = i
    · have h1 : δ (c.artinGaloisDef_50 (cardDef_80 n {j₀} b.down)) = 1 := by
        rw [hb, h_step_hyp_59250, ← c.schemes_curves_eq_lem_2532 (cardDef_80 n {j₀} i)]
        exact SchemesCurvesNs228.schemes_curves_eq_lem_2056 k (ULift.{u} (Fin n)) Γ(X, U)
          (ULift.up (cardDef_80 n {j₀} i))
      have h2 : b = ULift.up i := by
        cases b
        exact congrArg ULift.up hb
      rw [h1, h2]
      simp
    · have h1 : δ (c.artinGaloisDef_50 (cardDef_80 n {j₀} b.down)) = 0 := by
        rw [h_step_hyp_59250, ← c.schemes_curves_eq_lem_2532 (cardDef_80 n {j₀} b.down)]
        refine SchemesCurvesNs228.schemes_curves_eq_zero_lem_90 k (ULift.{u} (Fin n)) Γ(X, U)
          (ULift.up (cardDef_80 n {j₀} i)) (ULift.up (cardDef_80 n {j₀} b.down)) ?_
        intro hcon
        exact hb ((cardDef_80 n {j₀}).injective (congrArg ULift.down hcon)).symm
      have h2 : ¬ (b = ULift.up i) := by
        intro hcon
        exact hb (congrArg ULift.down hcon)
      rw [h1, if_neg h2]
      simp
  have h_step_hyp_60210 : δ' = SchemesCurvesNs228.schemesCurvesDef_188 k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) (ULift.up i) := by
    rw [SchemesCurvesNs228.schemes_curves_prop_of_sum_lem_6 k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) δ']
    simp [zmodDef_48]
  show π (δ r) = SchemesCurvesNs228.schemesCurvesDef_188 k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) (ULift.up i) (π r)
  rw [← h_step_hyp_60210]
  exact (hdesc r).symm

end PolynomialRingsNs920

section WittSubspaceWeightNs6

variable {P : Scheme.{u}} {k : Type u} [Field k]

theorem schemes_curves_prop_of_ideal_lem_304 (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (H : P.IdealSheafData) (N : List P.IdealSheafData)
    (Z : H.subscheme.IdealSheafData)
    (hN : SchemesCurvesNs108 p (H :: N))
    (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 (H.subschemeι ≫ p) Z (N.map fun D => D.comap H.subschemeι)) :
    IsIdealPropPred22 p H N Z := by
  classical
  intro x hx
  have hxH : x ∈ H.support :=
    Scheme.IdealSheafData.support_antitone (schemes_curves_le_of_ideal_lem_102 H Z) hx
  have h_step_hyp_39556 : AlgebraicGeometry.Smooth (H.subschemeι ≫ p) := (hN.1 H (by simp)).2
  have h_finite_hyp : AlgebraicGeometry.LocallyOfFiniteType (H.subschemeι ≫ p) := inferInstance
  obtain ⟨y, hyx⟩ := schemes_curves_eq_of_ideal_supp_lem_2 H hxH
  obtain ⟨U₀, h_step_hyp_38870, n₀, c₀, a₀, h_step_hyp_3516, h_step_hyp_36334, h_step_hyp_47046⟩ := hN.2 x
  obtain ⟨U₁, hU₁, h_step_hyp_15262, h_step_hyp_48830⟩ := exists_isAffineOpen_mem_and_subset h_step_hyp_38870
  have h_step_hyp_55908 : ∀ i, ∀ hi : i < (H :: N).length,
      ((a₀ i = none → idealSchemeIdealDef_4 ((H :: N)[i]'hi) U₁ = ⊤) ∧
        ∀ j, a₀ i = some j →
          idealSchemeIdealDef_4 ((H :: N)[i]'hi) U₁ = (c₀.core_arithmetic_prop_of_inj_lem h_step_hyp_48830).mvpolyPolyIdealDef_54 {j}) := by
    intro i hi
    exact ⟨fun hn => schemes_curves_eq_of_ideal_scheme_lem_806 _ h_step_hyp_48830 (h_step_hyp_36334 i hi hn),
      fun j hj => schemes_curves_eq_of_ideal_lem_314 h_step_hyp_48830 c₀ _ {j} (h_step_hyp_47046 i hi j hj)⟩
  obtain ⟨U, hU, hxU, n, c, γ, hdesc, hinj, h_step_hyp_46074⟩ :=
    schemes_curves_exists_of_ideal_lem_32 (H :: N) x U₁ hU₁ h_step_hyp_15262 (c₀.core_arithmetic_prop_of_inj_lem h_step_hyp_48830) a₀ h_step_hyp_55908
      (fun i i' hi hi' j h1 h2 => h_step_hyp_3516 i hi i' hi' j h1 h2)
  have h_lt_hyp_1394 : 0 < (H :: N).length := by simp
  have h_ne_zero_hyp_280 : idealSchemeIdealDef_4 ((H :: N)[0]'h_lt_hyp_1394) U = idealSchemeIdealDef_4 H U := by simp
  obtain ⟨j₀, prop_fld_236⟩ : ∃ j₀ : Fin n, γ 0 = some j₀ := by
    cases hc : γ 0 with
    | none =>
        refine absurd hxH (supp_prop_of_ideal_scheme_lem_6 H U x hxU ?_)
        rw [← h_ne_zero_hyp_280]
        exact (hdesc 0 h_lt_hyp_1394).1 hc
    | some j => exact ⟨j, rfl⟩
  have h_le_hyp_1604 : idealSchemeIdealDef_4 H U = c.mvpolyPolyIdealDef_54 {j₀} := by
    rw [← h_ne_zero_hyp_280]
    exact (hdesc 0 h_lt_hyp_1394).2 j₀ prop_fld_236
  have hyU : y ∈ H.subschemeι ⁻¹ᵁ U := by
    show H.subschemeι.base y ∈ U
    rw [hyx]
    exact hxU
  have h_step_hyp_50912 : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := schemes_curves_prop_of_ideal_scheme_lem_30 H hU
  have hPx : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
      = Ideal.comap (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
          (h_step_hyp_50912.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    rw [Scheme.Hom.appLE_eq_app]
    have matrix_linear_exists_lem_288 : (⟨H.subschemeι.base y, hyU⟩ : ↥U) = ⟨x, hxU⟩ := Subtype.ext hyx
    rw [← matrix_linear_exists_lem_288]
    exact ideal_scheme_eq_lem_42 H.subschemeι hU h_step_hyp_50912 hyU
  have h_step_hyp_43908 : y ∈ Z.support := by
    refine supp_mem_of_ideal_scheme_lem_2 Z h_step_hyp_50912 hyU ?_
    intro a ha
    obtain ⟨b, hb⟩ : ∃ b, (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom b = a := by
      obtain ⟨b, hb⟩ := Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩ a
      refine ⟨b, ?_⟩
      rw [Scheme.Hom.appLE_eq_app]
      exact hb
    have h_mem_hyp_2792 : b ∈ (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ := by
      rw [ideal_eq_lem_24 H Z hU, Ideal.mem_comap, hb]
      exact ha
    have hmem := ideal_le_of_supp_lem (Z.subschemeι ≫ H.subschemeι).ker hU hxU hx h_mem_hyp_2792
    rw [hPx, Ideal.mem_comap, hb] at hmem
    exact hmem
  obtain ⟨V, hyV, m, c', a', S', h_inj_hyp_128, h_mem_hyp_3240, h_step_hyp_56400, h_step_hyp_16490⟩ := IsConvexMeasureExistsPred82 y h_step_hyp_43908
  obtain ⟨V₁, hV₁, h_step_hyp_58262, h_step_hyp_47772⟩ := exists_isAffineOpen_mem_and_subset hyV
  obtain ⟨U', h_scheme_hyp_36, h_step_hyp_54710, h_step_hyp_29484, h_step_hyp_53028⟩ :
      ∃ U' : P.Opens, IsAffineOpen U' ∧ y ∈ H.subschemeι ⁻¹ᵁ U' ∧
        (H.subschemeι ⁻¹ᵁ U') ≤ V₁ ∧ U' ≤ U := by
    obtain ⟨g, hyg, hgV, hgU⟩ := schemes_curves_le_of_ideal_scheme_lem_56 H hU V₁ hyU h_step_hyp_58262
    exact ⟨P.basicOpen g, hU.basicOpen g, hyg, hgV, hgU⟩
  have h_eq_hyp_1782 : x ∈ U' := by
    rw [← hyx]
    exact h_step_hyp_54710
  have h_step_hyp_41334 : IsAffineOpen (H.subschemeι ⁻¹ᵁ U') := schemes_curves_prop_of_ideal_scheme_lem_30 H h_scheme_hyp_36
  have h_step_hyp_16268 : idealSchemeIdealDef_4 H U' = (c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028).mvpolyPolyIdealDef_54 {j₀} :=
    schemes_curves_eq_of_ideal_lem_314 h_step_hyp_53028 c H {j₀} h_le_hyp_1604
  have h_step_hyp_31098 : idealSchemeIdealDef_4 Z (H.subschemeι ⁻¹ᵁ U')
      = ((c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).core_arithmetic_prop_of_inj_lem h_step_hyp_29484).mvpolyPolyIdealDef_54 S' := by
    have h1 : idealSchemeIdealDef_4 Z V₁ = (c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).mvpolyPolyIdealDef_54 S' :=
      schemes_curves_eq_of_ideal_lem_314 h_step_hyp_47772 c' Z S' h_step_hyp_16490
    exact schemes_curves_eq_of_ideal_lem_314 h_step_hyp_29484 (c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772) Z S' h1
  have hmn : m + 1 = n :=
    schemes_curves_eq_of_ideal_lem_180 p H h_scheme_hyp_36 (c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028) j₀ h_step_hyp_16268 h_step_hyp_41334
      ((c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).core_arithmetic_prop_of_inj_lem h_step_hyp_29484) y h_step_hyp_54710 h_step_hyp_54710
  have h_ideal_hyp_48 : (h_scheme_hyp_36.primeIdealOf ⟨x, h_eq_hyp_1782⟩).asIdeal
      = Ideal.comap (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
          (h_step_hyp_41334.primeIdealOf ⟨y, h_step_hyp_54710⟩).asIdeal := by
    rw [Scheme.Hom.appLE_eq_app]
    have matrix_linear_exists_lem_288 : (⟨H.subschemeι.base y, h_step_hyp_54710⟩ : ↥U') = ⟨x, h_eq_hyp_1782⟩ := Subtype.ext hyx
    rw [← matrix_linear_exists_lem_288]
    exact ideal_scheme_eq_lem_42 H.subschemeι h_scheme_hyp_36 h_step_hyp_41334 h_step_hyp_54710
  have h_surj_hyp_4 : Function.Surjective
      (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom := by
    rw [Scheme.Hom.appLE_eq_app]
    exact Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U', h_scheme_hyp_36⟩
  have h_step_hyp_7786 : ∀ D : P.IdealSheafData,
      (D.comap H.subschemeι).ideal ⟨H.subschemeι ⁻¹ᵁ U', h_step_hyp_41334⟩
        = Ideal.map (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
            (D.ideal ⟨U', h_scheme_hyp_36⟩) := fun D =>
    Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 D H.subschemeι ⟨U', h_scheme_hyp_36⟩
      ⟨H.subschemeι ⁻¹ᵁ U', h_step_hyp_41334⟩ le_rfl
  have h_step_hyp_46294 : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      idealSchemeIdealDef_4 (N[i]'hi) U' = (c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028).mvpolyPolyIdealDef_54 {j} := by
    intro i hi j hij
    refine schemes_curves_eq_of_ideal_lem_314 h_step_hyp_53028 c _ {j} ?_
    have h := (hdesc (i + 1) (by simpa using hi)).2 j hij
    simpa using h
  have h_step_hyp_16150 : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      x ∈ (N[i]'hi).support := by
    intro i hi j hij
    refine supp_mem_of_ideal_scheme_lem_2 _ hU hxU ?_
    have coreArithmeticDef_2274 : (N[i]'hi).ideal ⟨U, hU⟩
        = Ideal.span (c.artinGaloisDef_50 '' ((({j} : Finset (Fin n))) : Set (Fin n))) := by
      refine c.ideal_eq_lem_158 hU _ {j} ?_
      have h := (hdesc (i + 1) (by simpa using hi)).2 j hij
      simpa using h
    rw [coreArithmeticDef_2274, Ideal.span_le]
    rintro z ⟨j', hj', rfl⟩
    have h_step_hyp_38906 : j' = j := by simpa using hj'
    subst h_step_hyp_38906
    exact h_step_hyp_46074 (i + 1) (by simpa using hi) j' hij
  have h_step_hyp_10916 : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      y ∈ ((N[i]'hi).comap H.subschemeι).support := by
    intro i hi j hij
    refine supp_mem_of_ideal_scheme_lem_2 _ h_step_hyp_41334 h_step_hyp_54710 ?_
    rw [h_step_hyp_7786, Ideal.map_le_iff_le_comap, ← h_ideal_hyp_48]
    exact ideal_le_of_supp_lem _ h_scheme_hyp_36 h_eq_hyp_1782 (h_step_hyp_16150 i hi j hij)
  have h_step_hyp_63182 : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      ∃ b : Fin m, a' i = some b := by
    intro i hi j hij
    cases hb : a' i with
    | some b => exact ⟨b, rfl⟩
    | none =>
        exfalso
        have h_lt_hyp_1496 : i < (N.map fun D => D.comap H.subschemeι).length := by simpa using hi
        have htop := h_mem_hyp_3240 i h_lt_hyp_1496 hb
        have hE : ((N.map fun D => D.comap H.subschemeι)[i]'h_lt_hyp_1496)
            = (N[i]'hi).comap H.subschemeι := by simp
        rw [hE] at htop
        have h_mem_hyp_2526 : idealSchemeIdealDef_4 ((N[i]'hi).comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U') = ⊤ :=
          schemes_curves_eq_of_ideal_scheme_lem_806 _ (le_trans h_step_hyp_29484 h_step_hyp_47772) htop
        exact supp_prop_of_ideal_scheme_lem_6 _ _ y h_step_hyp_54710 h_mem_hyp_2526 (h_step_hyp_10916 i hi j hij)
  have h_step_hyp_4432 : ∀ i i' : ℕ, i < N.length → i' < N.length → ∀ b : Fin m,
      a' i = some b → a' i' = some b → i = i' := by
    intro i i' hi hi' b h1 h2
    exact h_inj_hyp_128 i (by simpa using hi) i' (by simpa using hi') b h1 h2
  have h_step_hyp_58760 : ∀ i i' : ℕ, i < N.length → i' < N.length → ∀ j : Fin n,
      γ (i + 1) = some j → γ (i' + 1) = some j → i = i' := by
    intro i i' hi hi' j h1 h2
    have h := hinj (i + 1) (i' + 1) (by simpa using hi) (by simpa using hi') j h1 h2
    omega
  have h_step_hyp_58442 : ∀ i : ℕ, i < N.length → γ (i + 1) ≠ some j₀ := by
    intro i hi hcon
    have h := hinj 0 (i + 1) h_lt_hyp_1394 (by simpa using hi) j₀ prop_fld_236 hcon
    omega
  obtain ⟨ρ, hρ⟩ := schemes_curves_prop_lem_1222 hmn j₀ N.length (fun i => γ (i + 1)) a'
    h_step_hyp_58760 h_step_hyp_4432 h_step_hyp_58442 (fun i hi j hij => h_step_hyp_63182 i hi j hij)
  have h_step_hyp_28070 : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n) (b : Fin m),
      γ (i + 1) = some j → a' i = some b →
      (∃ v : (Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))ˣ,
        (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom ((c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028).artinGaloisDef_50 j)
          = (v : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')) *
              ((c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).core_arithmetic_prop_of_inj_lem h_step_hyp_29484).artinGaloisDef_50 b) ∧
      ((c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).core_arithmetic_prop_of_inj_lem h_step_hyp_29484).artinGaloisDef_50 b ∈
        (h_step_hyp_41334.primeIdealOf ⟨y, h_step_hyp_54710⟩).asIdeal := by
    intro i hi j b hij hib
    have h_lt_hyp_1496 : i < (N.map fun D => D.comap H.subschemeι).length := by simpa using hi
    have hE : ((N.map fun D => D.comap H.subschemeι)[i]'h_lt_hyp_1496)
        = (N[i]'hi).comap H.subschemeι := by simp
    have h_step_hyp_59300 : idealSchemeIdealDef_4 ((N[i]'hi).comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U')
        = ((c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).core_arithmetic_prop_of_inj_lem h_step_hyp_29484).mvpolyPolyIdealDef_54 {b} := by
      have h1 := h_step_hyp_56400 i h_lt_hyp_1496 b hib
      rw [hE] at h1
      have h2 := schemes_curves_eq_of_ideal_lem_314 h_step_hyp_47772 c' _ {b} h1
      exact schemes_curves_eq_of_ideal_lem_314 h_step_hyp_29484 (c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772) _ {b} h2
    have h_ideal_hyp_112 : ((N[i]'hi).comap H.subschemeι).ideal ⟨H.subschemeι ⁻¹ᵁ U', h_step_hyp_41334⟩
        = Ideal.span {((c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).core_arithmetic_prop_of_inj_lem h_step_hyp_29484).artinGaloisDef_50 b} := by
      have h := ((c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).core_arithmetic_prop_of_inj_lem h_step_hyp_29484).ideal_eq_lem_158 h_step_hyp_41334 _ {b} h_step_hyp_59300
      simpa using h
    have h_step_hyp_9334 : (N[i]'hi).ideal ⟨U', h_scheme_hyp_36⟩
        = Ideal.span {(c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028).artinGaloisDef_50 j} := by
      have h := (c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028).ideal_eq_lem_158 h_scheme_hyp_36 _ {j} (h_step_hyp_46294 i hi j hij)
      simpa using h
    have h_step_hyp_57948 : Ideal.span {(H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
          ((c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028).artinGaloisDef_50 j)}
        = Ideal.span {((c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).core_arithmetic_prop_of_inj_lem h_step_hyp_29484).artinGaloisDef_50 b} := by
      rw [← h_ideal_hyp_112, h_step_hyp_7786, h_step_hyp_9334, Ideal.map_span, Set.image_singleton]
    refine ⟨schemes_curves_eq_of_ideal_lem_192 (H.subschemeι ≫ p) h_step_hyp_41334
      ((c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).core_arithmetic_prop_of_inj_lem h_step_hyp_29484) b _ h_step_hyp_57948, ?_⟩
    rw [← Ideal.span_singleton_le_iff_mem, ← h_ideal_hyp_112]
    exact ideal_le_of_supp_lem _ h_step_hyp_41334 h_step_hyp_54710 (h_step_hyp_10916 i hi j hij)
  have hlift : ∀ b : Fin m, ∃ (h_step_hyp_38228 : Γ(P, U'))
      (h_step_hyp_2856 : (Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))ˣ),
      (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom h_step_hyp_38228
          = (h_step_hyp_2856 : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')) *
              ((c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).core_arithmetic_prop_of_inj_lem h_step_hyp_29484).artinGaloisDef_50 b ∧
      (h_step_hyp_2856 = 1 ∨ ((c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).core_arithmetic_prop_of_inj_lem h_step_hyp_29484).artinGaloisDef_50 b ∈
        (h_step_hyp_41334.primeIdealOf ⟨y, h_step_hyp_54710⟩).asIdeal) ∧
      (∀ (i : ℕ), i < N.length → ∀ j : Fin n, γ (i + 1) = some j → a' i = some b →
        h_step_hyp_38228 = (c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028).artinGaloisDef_50 j) := by
    intro b
    by_cases hb : ∃ i, ∃ _ : i < N.length, ∃ j : Fin n, γ (i + 1) = some j ∧ a' i = some b
    · obtain ⟨i, hi, j, hij, hib⟩ := hb
      obtain ⟨⟨v, core_arithmetic_eq_lem_15176⟩, hmem⟩ := h_step_hyp_28070 i hi j b hij hib
      refine ⟨(c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028).artinGaloisDef_50 j, v, core_arithmetic_eq_lem_15176, Or.inr hmem, ?_⟩
      intro i' hi' j' hij' h_step_hyp_35732
      have hii : i' = i := h_step_hyp_4432 i' i hi' hi b h_step_hyp_35732 hib
      subst hii
      have h_step_hyp_38906 : j' = j := Option.some.inj (hij'.symm.trans hij)
      rw [h_step_hyp_38906]
    · obtain ⟨h_step_hyp_38228, h_le_hyp_4272⟩ := h_surj_hyp_4 (((c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).core_arithmetic_prop_of_inj_lem h_step_hyp_29484).artinGaloisDef_50 b)
      refine ⟨h_step_hyp_38228, 1, ?_, Or.inl rfl, ?_⟩
      · rw [h_le_hyp_4272]
        simp
      · intro i hi j hij hib
        exact absurd ⟨i, hi, j, hij, hib⟩ hb
  choose IsFinrankHasSumSumExistsPred vb h_val_hyp_314 h_step_hyp_36134 h_step_hyp_43968 using hlift
  obtain ⟨w, hw0, h_norm_lt_hyp_30⟩ : ∃ w : ULift.{u} (Fin n) → Γ(P, U'),
      w (ULift.up j₀) = (c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028).artinGaloisDef_50 j₀ ∧
      ∀ b : Fin m, w (ULift.up ((ρ b : Fin n))) = IsFinrankHasSumSumExistsPred b := by
    refine ⟨fun t => if h : t.down = j₀ then (c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028).artinGaloisDef_50 j₀
      else IsFinrankHasSumSumExistsPred (ρ.symm ⟨t.down, h⟩), ?_, ?_⟩
    · exact dif_pos rfl
    · intro b
      have coeff_ne_zero_of_val_lem : ((ρ b : Fin n)) ≠ j₀ := (ρ b).2
      show (if h : ((ρ b : Fin n)) = j₀ then (c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028).artinGaloisDef_50 j₀
        else IsFinrankHasSumSumExistsPred (ρ.symm ⟨((ρ b : Fin n)), h⟩)) = IsFinrankHasSumSumExistsPred b
      rw [dif_neg coeff_ne_zero_of_val_lem]
      congr 1
      have hsub : (⟨((ρ b : Fin n)), coeff_ne_zero_of_val_lem⟩ : {j : Fin n // j ≠ j₀}) = ρ b := rfl
      rw [hsub, Equiv.symm_apply_apply]
  let h_step_hyp_17538 : Algebra k Γ(P, U') := schemesCurvesDef_540 k p U'
  let h_step_hyp_38246 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(P, U') :=
    (c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028).algebra
  have h_step_hyp_30054 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(P, U') :=
    (c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028).mvpoly_poly_prop_lem
  have h_step_hyp_56046 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(P, U') :=
    (c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028).mvpoly_poly_prop_lem_322 h_scheme_hyp_36
  let h_step_hyp_53874 : Algebra k Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    schemesCurvesDef_540 k (H.subschemeι ≫ p) (H.subschemeι ⁻¹ᵁ U')
  let h_step_hyp_41500 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') := ((c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).core_arithmetic_prop_of_inj_lem h_step_hyp_29484).algebra
  have h_step_hyp_8048 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') := ((c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).core_arithmetic_prop_of_inj_lem h_step_hyp_29484).mvpoly_poly_prop_lem
  have h_step_hyp_59488 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).core_arithmetic_prop_of_inj_lem h_step_hyp_29484).mvpoly_poly_prop_lem_322 h_step_hyp_41334
  let h_step_hyp_26246 : Algebra (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028).cardIdealDef h_scheme_hyp_36 H {j₀} h_step_hyp_16268).algebra
  have h_step_hyp_32786 : IsScalarTower k
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028).cardIdealDef h_scheme_hyp_36 H {j₀} h_step_hyp_16268).mvpoly_poly_prop_lem
  have h_step_hyp_3292 : Algebra.FormallyEtale
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028).cardIdealDef h_scheme_hyp_36 H {j₀} h_step_hyp_16268).mvpoly_poly_prop_lem_322 h_step_hyp_41334
  have hcard : n - ({j₀} : Finset (Fin n)).card = m := by
    rw [Finset.card_singleton]
    omega
  have h_step_hyp_32930 : ∀ b : Fin m, ∃ i : Fin (n - ({j₀} : Finset (Fin n)).card),
      cardDef_80 n {j₀} i = (ρ b : Fin n) := by
    intro b
    exact card_eq_lem_482 n {j₀} (by simpa using (ρ b).2)
  choose core_arithmetic_mem_lem_790 h_step_hyp_30568 using h_step_hyp_32930
  have h_inj_hyp_22 : Function.Injective core_arithmetic_mem_lem_790 := by
    intro a b hab
    have h : (ρ a : Fin n) = (ρ b : Fin n) := by rw [← h_step_hyp_30568 a, ← h_step_hyp_30568 b, hab]
    exact ρ.injective (Subtype.ext h)
  have h_bij_hyp_12 : Function.Bijective core_arithmetic_mem_lem_790 := by
    refine (Fintype.bijective_iff_injective_and_card core_arithmetic_mem_lem_790).mpr ⟨h_inj_hyp_22, ?_⟩
    rw [Fintype.card_fin, Fintype.card_fin, hcard]
  have h_eq_hyp_1154 : ∀ (a : Fin m) (r : Γ(P, U')),
      (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
        (SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(P, U')
          (ULift.up ((ρ a : Fin n))) r)
      = SchemesCurvesNs228.schemesCurvesDef_188 k
          (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
          Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (core_arithmetic_mem_lem_790 a))
          ((H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom r) := by
    intro a r
    have h := schemes_curves_eq_of_ideal_card_lem_4 h_scheme_hyp_36 (c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028) H j₀ h_step_hyp_16268 (core_arithmetic_mem_lem_790 a) r
    rw [h_step_hyp_30568 a] at h
    exact h
  have diff_det_eq_of_matrix_lem_6 : IsUnit (Matrix.of fun a b : Fin m =>
      SchemesCurvesNs228.schemesCurvesDef_188 k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (core_arithmetic_mem_lem_790 a))
        (((c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).core_arithmetic_prop_of_inj_lem h_step_hyp_29484).artinGaloisDef_50 b)).det := by
    have hτ : ∃ τ : ULift.{u} (Fin m) ≃ ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)),
        ∀ t, τ t = ULift.up (core_arithmetic_mem_lem_790 t.down) :=
      ⟨Equiv.ulift.trans ((Equiv.ofBijective core_arithmetic_mem_lem_790 h_bij_hyp_12).trans Equiv.ulift.symm), fun t => rfl⟩
    obtain ⟨τ, h_step_hyp_31866⟩ := hτ
    have h1 : IsUnit (((SchemesCurvesNs228.schemesCurvesDef_34 k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')).reindex τ.symm).det
        ⇑(SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin m))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))) :=
      Module.Basis.isUnit_det _ _
    have h2 : ((SchemesCurvesNs228.schemesCurvesDef_34 k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')).reindex τ.symm).det
        ⇑(SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin m))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))
        = (Matrix.of fun a b : Fin m =>
            SchemesCurvesNs228.schemesCurvesDef_188 k
              (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
              Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (core_arithmetic_mem_lem_790 a))
              (((c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).core_arithmetic_prop_of_inj_lem h_step_hyp_29484).artinGaloisDef_50 b)).det := by
      rw [Module.Basis.det_apply, ← Matrix.det_submatrix_equiv_self Equiv.ulift
        (Matrix.of fun a b : Fin m =>
          SchemesCurvesNs228.schemesCurvesDef_188 k
            (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (core_arithmetic_mem_lem_790 a))
            (((c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).core_arithmetic_prop_of_inj_lem h_step_hyp_29484).artinGaloisDef_50 b))]
      congr 1
      ext s t
      rw [Module.Basis.toMatrix_apply, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
        SchemesCurvesNs228.schemes_curves_eq_lem_2342, h_step_hyp_31866,
        ← SchemesCurvesNs228.schemes_curves_eq_lem_1416,
        ((c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).core_arithmetic_prop_of_inj_lem h_step_hyp_29484).schemes_curves_eq_lem_2532 t.down]
      rfl
    rwa [h2] at h1
  obtain ⟨F, hF0, h_step_hyp_38504⟩ : ∃ F : Fin (m + 1) → ULift.{u} (Fin n),
      F 0 = ULift.up j₀ ∧ ∀ b : Fin m, F b.succ = ULift.up ((ρ b : Fin n)) := by
    refine ⟨fun t => if h : t = 0 then ULift.up.{u} j₀
      else ULift.up.{u} ((ρ (t.pred h) : Fin n)), ?_, ?_⟩
    · show (if h : (0 : Fin (m + 1)) = 0 then ULift.up.{u} j₀
        else ULift.up.{u} ((ρ ((0 : Fin (m + 1)).pred h) : Fin n))) = ULift.up j₀
      exact dif_pos rfl
    · intro b
      show (if h : b.succ = 0 then ULift.up.{u} j₀
        else ULift.up.{u} ((ρ (b.succ.pred h) : Fin n))) = ULift.up ((ρ b : Fin n))
      rw [dif_neg (Fin.succ_ne_zero b), Fin.pred_succ]
  have hbij : Function.Bijective F := by
    refine (Fintype.bijective_iff_injective_and_card F).mpr ⟨?_, ?_⟩
    · intro t₁ t₂ ht
      rcases Fin.eq_zero_or_eq_succ t₁ with rfl | ⟨b₁, rfl⟩
      · rcases Fin.eq_zero_or_eq_succ t₂ with rfl | ⟨b₂, rfl⟩
        · rfl
        · rw [hF0, h_step_hyp_38504] at ht
          exact absurd (congrArg ULift.down ht).symm (ρ b₂).2
      · rcases Fin.eq_zero_or_eq_succ t₂ with rfl | ⟨b₂, rfl⟩
        · rw [hF0, h_step_hyp_38504] at ht
          exact absurd (congrArg ULift.down ht) (ρ b₁).2
        · rw [h_step_hyp_38504, h_step_hyp_38504] at ht
          exact congrArg Fin.succ (ρ.injective (Subtype.ext (congrArg ULift.down ht)))
    · rw [Fintype.card_fin, Fintype.card_ulift, Fintype.card_fin, hmn]
  obtain ⟨e, he0, h_step_hyp_34494⟩ : ∃ e : ULift.{u} (Fin n) ≃ Fin (m + 1),
      e.symm 0 = ULift.up j₀ ∧ ∀ b : Fin m, e.symm b.succ = ULift.up ((ρ b : Fin n)) := by
    refine ⟨(Equiv.ofBijective F hbij).symm, ?_, fun b => ?_⟩
    · rw [Equiv.symm_symm]
      exact hF0
    · rw [Equiv.symm_symm]
      exact h_step_hyp_38504 b
  have hcol : ∀ a : ULift.{u} (Fin n),
      (Matrix.of fun a b : ULift.{u} (Fin n) =>
        SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(P, U') a (w b)) a (e.symm 0)
        = if a = e.symm 0 then (1 : Γ(P, U')) else 0 := by
    intro a
    rw [he0]
    show SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(P, U') a (w (ULift.up j₀))
      = if a = ULift.up j₀ then (1 : Γ(P, U')) else 0
    rw [hw0, ← (c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028).schemes_curves_eq_lem_2532 j₀]
    exact SchemesCurvesNs228.schemes_curves_eq_lem_1696 k (ULift.{u} (Fin n)) Γ(P, U') a (ULift.up j₀)
  have hsub : (Matrix.of fun a b : ULift.{u} (Fin n) =>
        SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(P, U') a (w b)).submatrix
        (fun i : Fin m => e.symm i.succ) (fun i : Fin m => e.symm i.succ)
      = Matrix.of fun a b : Fin m =>
        SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(P, U')
          (ULift.up ((ρ a : Fin n))) (IsFinrankHasSumSumExistsPred b) := by
    ext a b
    show SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(P, U')
        (e.symm a.succ) (w (e.symm b.succ))
      = SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(P, U')
        (ULift.up ((ρ a : Fin n))) (IsFinrankHasSumSumExistsPred b)
    rw [h_step_hyp_34494 a, h_step_hyp_34494 b, h_norm_lt_hyp_30 b]
  have hM : (Matrix.of fun a b : ULift.{u} (Fin n) =>
        SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(P, U') a (w b)).det
      = (Matrix.of fun a b : Fin m =>
        SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(P, U')
          (ULift.up ((ρ a : Fin n))) (IsFinrankHasSumSumExistsPred b)).det := by
    rw [det_eq_of_matrix_lem_206 e _ hcol]
    exact congrArg Matrix.det hsub
  have h_eq_hyp_8134 := matrix_eq_of_ideal_lem_2 (k := k) (ι := Fin m)
    (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
    (fun a : Fin m => SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(P, U')
      (ULift.up ((ρ a : Fin n))))
    (fun a : Fin m => SchemesCurvesNs228.schemesCurvesDef_188 k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (core_arithmetic_mem_lem_790 a)))
    h_eq_hyp_1154 IsFinrankHasSumSumExistsPred vb (fun b => ((c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).core_arithmetic_prop_of_inj_lem h_step_hyp_29484).artinGaloisDef_50 b) h_val_hyp_314
    (h_step_hyp_41334.primeIdealOf ⟨y, h_step_hyp_54710⟩).asIdeal
    (h_step_hyp_41334.primeIdealOf ⟨y, h_step_hyp_54710⟩).isPrime.ne_top h_step_hyp_36134 diff_det_eq_of_matrix_lem_6
  have h_matrix_det_eq_zero_hyp : (Matrix.of fun a b : ULift.{u} (Fin n) =>
      SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(P, U') a (w b)).det
        ∉ (h_scheme_hyp_36.primeIdealOf ⟨x, h_eq_hyp_1782⟩).asIdeal := by
    rw [hM, h_ideal_hyp_48]
    exact h_eq_hyp_8134
  have h_det_hyp_10 : ((SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(P, U')).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(P, U') (w i)) ∉
        (h_scheme_hyp_36.primeIdealOf ⟨x, h_eq_hyp_1782⟩).asIdeal := by
    rw [matrix_det_eq_of_mvpoly_poly_lem_16 k (ULift.{u} (Fin n)) Γ(P, U') w]
    exact h_matrix_det_eq_zero_hyp
  obtain ⟨V', h_step_hyp_21732, h_step_hyp_46632, h_mem_hyp_364, c₃, hc₃⟩ :=
    schemes_curves_prop_lem_1686 h_scheme_hyp_36
      (c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028) h_eq_hyp_1782 w h_det_hyp_10
  have h_le_hyp_10690 : V' ≤ U := le_trans h_step_hyp_46632 h_step_hyp_53028
  have h_le_hyp_6936 : (H.subschemeι ⁻¹ᵁ V') ≤ (H.subschemeι ⁻¹ᵁ U') := fun a ha => h_step_hyp_46632 ha
  refine ⟨V', h_step_hyp_21732, h_mem_hyp_364, n, c₃, j₀, fun i => γ (i + 1),
    S'.image (fun b : Fin m => ((ρ b : Fin n))), ?_, ?_, ?_, ?_, ?_⟩
  · refine schemes_curves_eq_of_ideal_scheme_lem_210 h_step_hyp_21732 c₃ H {j₀} ?_
    have h1 : H.ideal ⟨U', h_scheme_hyp_36⟩ = Ideal.span {(c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028).artinGaloisDef_50 j₀} := by
      have h := (c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028).ideal_eq_lem_158 h_scheme_hyp_36 H {j₀} h_step_hyp_16268
      simpa using h
    have h2 := ideal_eq_of_scheme_lem_54 H h_scheme_hyp_36 h_step_hyp_21732 h_step_hyp_46632 _ h1
    rw [h2]
    congr 1
    rw [Finset.coe_singleton, Set.image_singleton, Set.image_singleton, hc₃ j₀, hw0]
  · intro i hi hnone
    have h := (hdesc (i + 1) (by simpa using hi)).1 hnone
    have h' : idealSchemeIdealDef_4 (N[i]'hi) U = ⊤ := by simpa using h
    exact schemes_curves_eq_of_ideal_scheme_lem_806 _ h_le_hyp_10690 h'
  · intro i hi j hij
    obtain ⟨b, hb⟩ := h_step_hyp_63182 i hi j hij
    have h_step_hyp_53074 : (ρ b : Fin n) = j := hρ i hi j b hij hb
    have h_eq_hyp_1886 : w (ULift.up j) = (c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028).artinGaloisDef_50 j := by
      have h1 : w (ULift.up j) = IsFinrankHasSumSumExistsPred b := by
        rw [← h_step_hyp_53074]
        exact h_norm_lt_hyp_30 b
      rw [h1]
      exact h_step_hyp_43968 b i hi j hij hb
    refine schemes_curves_eq_of_ideal_scheme_lem_210 h_step_hyp_21732 c₃ _ {j} ?_
    have h1 : (N[i]'hi).ideal ⟨U', h_scheme_hyp_36⟩ = Ideal.span {(c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028).artinGaloisDef_50 j} := by
      have h := (c.core_arithmetic_prop_of_inj_lem h_step_hyp_53028).ideal_eq_lem_158 h_scheme_hyp_36 _ {j} (h_step_hyp_46294 i hi j hij)
      simpa using h
    have h2 := ideal_eq_of_scheme_lem_54 (N[i]'hi) h_scheme_hyp_36 h_step_hyp_21732 h_step_hyp_46632 _ h1
    rw [h2]
    congr 1
    rw [Finset.coe_singleton, Set.image_singleton, Set.image_singleton, hc₃ j, h_eq_hyp_1886]
  · intro i i' hi hi' j h1 h2
    exact h_step_hyp_58760 i i' hi hi' j h1 h2
  · have h_step_hyp_44170 : Z.ideal ⟨H.subschemeι ⁻¹ᵁ U', h_step_hyp_41334⟩
        = Ideal.span (((c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).core_arithmetic_prop_of_inj_lem h_step_hyp_29484).artinGaloisDef_50 '' (S' : Set (Fin m))) :=
      ((c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).core_arithmetic_prop_of_inj_lem h_step_hyp_29484).ideal_eq_lem_158 h_step_hyp_41334 Z S' h_step_hyp_31098
    have h_step_hyp_45670 : Z.ideal ⟨H.subschemeι ⁻¹ᵁ V', schemes_curves_prop_of_ideal_scheme_lem_30 H h_step_hyp_21732⟩
        = Ideal.span ((H.subscheme.presheaf.map (homOfLE h_le_hyp_6936).op).hom ''
            (((c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).core_arithmetic_prop_of_inj_lem h_step_hyp_29484).artinGaloisDef_50 '' (S' : Set (Fin m)))) :=
      ideal_eq_of_scheme_lem_54 Z h_step_hyp_41334 (schemes_curves_prop_of_ideal_scheme_lem_30 H h_step_hyp_21732)
        h_le_hyp_6936 _ h_step_hyp_44170
    rw [h_step_hyp_45670, Finset.coe_image, ← Set.image_comp, ← Set.image_comp]
    refine (ideal_eq_lem_436 (S' : Set (Fin m)) _ _ ?_).symm
    intro b hb
    have h1 : (H.subschemeι.appLE V' (H.subschemeι ⁻¹ᵁ V') le_rfl).hom
          (c₃.artinGaloisDef_50 ((ρ b : Fin n)))
        = (H.subscheme.presheaf.map (homOfLE h_le_hyp_6936).op).hom
            ((vb b : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))
              * ((c'.core_arithmetic_prop_of_inj_lem h_step_hyp_47772).core_arithmetic_prop_of_inj_lem h_step_hyp_29484).artinGaloisDef_50 b) := by
      rw [hc₃ ((ρ b : Fin n)), schemes_curves_eq_of_scheme_lem_464 H.subschemeι h_step_hyp_46632 h_le_hyp_6936, h_norm_lt_hyp_30 b,
        h_val_hyp_314 b]
    exact ⟨(H.subscheme.presheaf.map (homOfLE h_le_hyp_6936).op).hom
        ((vb b : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))), IsUnit.map _ (vb b).isUnit,
      h1.trans (map_mul _ _ _)⟩

end WittSubspaceWeightNs6

theorem ideal_eq_of_scheme_lem_78 :
    ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u})
      (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      (H : P.IdealSheafData) (N : List P.IdealSheafData),
      SchemesCurvesNs108 p (H :: N) →
      ∀ Z : H.subscheme.IdealSheafData,
        SchemesCurvesBaseNs2 (H.subschemeι ≫ p) Z (N.map fun D => D.comap H.subschemeι) →
        SchemesCurvesBaseNs2 p (Z.subschemeι ≫ H.subschemeι).ker (H :: N) := by
  intro k _ _ P p _ H N hN Z IsConvexMeasureExistsPred82
  exact schemes_curves_prop_of_ideal_lem_216 p H N Z hN IsConvexMeasureExistsPred82
    (schemes_curves_prop_of_ideal_lem_304 p H N Z hN IsConvexMeasureExistsPred82)

end SchemesCurvesNs936

end
