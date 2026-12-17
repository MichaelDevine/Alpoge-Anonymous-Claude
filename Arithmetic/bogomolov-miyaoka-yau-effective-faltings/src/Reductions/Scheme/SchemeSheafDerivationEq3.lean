import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeSheafSubmoduleSurjective
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Scheme.SchemeSheafDerivation
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Scheme.SchemeSheafDerivation2
import Reductions.Scheme.SchemeSheafKaehler2
import Reductions.Scheme.SchemeDerivationMvpolyMem
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdealEq2
import Reductions.Scheme.SchemeSheafDerivationEq2
import Reductions.Scheme.SchemeSheafMvpolyEq6
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafMvpolyEq5
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafCompact
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

section h_step_34132

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}

private theorem eq_of_scheme_lem_214 {Y Q : Scheme.{u}} (f : Y ⟶ Q) {A B : Q.Opens}
    (h : B ≤ A) (h' : f ⁻¹ᵁ B ≤ f ⁻¹ᵁ A) (z : Γ(Q, A)) :
    (f.appLE B (f ⁻¹ᵁ B) le_rfl).hom ((Q.presheaf.map (homOfLE h).op).hom z)
      = (Y.presheaf.map (homOfLE h').op).hom ((f.appLE A (f ⁻¹ᵁ A) le_rfl).hom z) := by
  have key : Q.presheaf.map (homOfLE h).op ≫ f.appLE B (f ⁻¹ᵁ B) le_rfl
      = f.appLE A (f ⁻¹ᵁ A) le_rfl ≫ Y.presheaf.map (homOfLE h').op := by
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  have h2 := congrArg (fun φ : Γ(Q, A) ⟶ Γ(Y, f ⁻¹ᵁ B) => CommRingCat.Hom.hom φ z) key
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  exact h2

end h_step_34132

section h_step_43212

variable {X : Scheme.{u}}

theorem aux_iff_lem_1442 {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hVU : V ≤ U) {x : X} (hx : x ∈ V) (f : Γ(X, U)) :
    (X.presheaf.map (homOfLE hVU).op).hom f ∈ (hV.primeIdealOf ⟨x, hx⟩).asIdeal ↔
      f ∈ (hU.primeIdealOf ⟨x, hVU hx⟩).asIdeal := by
  have hbo : X.basicOpen ((X.presheaf.map (homOfLE hVU).op).hom f) = V ⊓ X.basicOpen f := by
    simp
  constructor
  · intro hmem
    by_contra hf
    have hxb : x ∈ X.basicOpen f := mem_of_scheme_lem_10 hU (hVU hx) f hf
    refine of_scheme_lem_311 hV hx _ hmem ?_
    rw [hbo]
    exact ⟨hx, hxb⟩
  · intro hmem
    by_contra hf
    have hxb : x ∈ X.basicOpen ((X.presheaf.map (homOfLE hVU).op).hom f) :=
      mem_of_scheme_lem_10 hV hx _ hf
    rw [hbo] at hxb
    exact of_scheme_lem_311 hU (hVU hx) f hmem hxb.2

end h_step_43212

section h_step_25736

variable {k : Type*} [CommRing k] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_det_mem_of_derivation_lem {B : Type*} [CommRing B] [Algebra k B]
    (δ : ι → Derivation k B B) (v x : ι → B) (m : Ideal B)
    (h : ∀ b : ι, v b = 1 ∨ x b ∈ m) :
    (Matrix.of fun a b : ι => δ a (v b * x b)).det
        - (Matrix.of fun a b : ι => δ a (x b)).det * ∏ b : ι, v b ∈ m := by
  have h_step_47478 : (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (v b * x b)))
      = (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (x b)))
        * Matrix.diagonal (fun b : ι => (Ideal.Quotient.mk m) (v b)) := by
    ext a b
    rcases h b with aux_sym_6589 | hxb
    · simp [Matrix.mul_diagonal, aux_sym_6589]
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
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_prod, h1, h2, h_step_47478,
    Matrix.det_mul, Matrix.det_diagonal, sub_self]

theorem matrix_det_of_derivation_lem_4 {R S : Type*} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (q : R →+* S) (δ : ι → Derivation k R R)
    (δ' : ι → Derivation k S S)
    (h_step_6623 : ∀ (a : ι) (r : R), q (δ a r) = δ' a (q r))
    (f : ι → R) (v : ι → Sˣ) (x : ι → S)
    (hf : ∀ b : ι, q (f b) = (v b : S) * x b)
    (m : Ideal S) (hm : m ≠ ⊤)
    (h : ∀ b : ι, v b = 1 ∨ x b ∈ m)
    (aux_sym_6395 : IsUnit (Matrix.of fun a b : ι => δ' a (x b)).det) :
    (Matrix.of fun a b : ι => δ a (f b)).det ∉ Ideal.comap q m := by
  intro hcon
  rw [Ideal.mem_comap] at hcon
  have h_step_47478 : q.mapMatrix (Matrix.of fun a b : ι => δ a (f b))
      = Matrix.of fun a b : ι => δ' a ((v b : S) * x b) := by
    ext a b
    show q (δ a (f b)) = δ' a ((v b : S) * x b)
    rw [h_step_6623, hf]
  have hq : q (Matrix.of fun a b : ι => δ a (f b)).det
      = (Matrix.of fun a b : ι => δ' a ((v b : S) * x b)).det := by
    rw [RingHom.map_det, h_step_47478]
  rw [hq] at hcon
  have hv1 : ∀ b : ι, ((v b : S)) = 1 ∨ x b ∈ m := by
    intro b
    rcases h b with hb | hb
    · exact Or.inl (by rw [hb, Units.val_one])
    · exact Or.inr hb
  have h3 := matrix_det_mem_of_derivation_lem (k := k) δ' (fun b : ι => ((v b : S))) x m hv1
  have h4 : (Matrix.of fun a b : ι => δ' a (x b)).det * ∏ b : ι, ((v b : S)) ∈ m := by
    have h5 := Ideal.sub_mem m hcon h3
    simpa using h5
  have hp : IsUnit (∏ b : ι, ((v b : S))) :=
    Finset.prod_induction (fun b : ι => ((v b : S))) IsUnit (fun r s hr hs => hr.mul hs)
      isUnit_one fun b _ => (v b).isUnit
  exact hm (Ideal.eq_top_of_isUnit_mem m h4 (aux_sym_6395.mul hp))

end h_step_25736

section h_step_25756

theorem kaehler_matrix_of_mvpoly_lem (k : Type*) [CommRing k] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (S : Type*) [CommRing S] [Algebra (MvPolynomial ι k) S] [Algebra k S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (w : ι → S) :
    (AuxNs1605.kaehlerDef k ι S).det
        (fun i : ι => KaehlerDifferential.D k S (w i)) =
      (Matrix.of fun i j : ι => AuxNs1605.derivationDef_29 k ι S i (w j)).det := by
  have hM : (AuxNs1605.kaehlerDef k ι S).toMatrix
        (fun i : ι => KaehlerDifferential.D k S (w i))
      = Matrix.of fun i j : ι => AuxNs1605.derivationDef_29 k ι S i (w j) := by
    ext i j
    simp only [Matrix.of_apply, Module.Basis.toMatrix_apply]
    rw [AuxNs1605.kaehler_eq_lem_6]
  rw [Module.Basis.det_apply, hM]

end h_step_25756

section AuxNs1830

private theorem scheme_ideal_eq_lem_4 {Y Q : Scheme.{u}} (f : Y ⟶ Q) {U : Q.Opens}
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
      mem_of_scheme_lem_10 hW hy _ hcon
    rw [← hbo s] at hyb
    exact of_scheme_lem_311 hU hy s hs hyb
  · intro hs
    by_contra hcon
    have hxb : f.base y ∈ Q.basicOpen s :=
      mem_of_scheme_lem_10 hU hy s hcon
    have hyb : y ∈ f ⁻¹ᵁ Q.basicOpen s := hxb
    rw [hbo s] at hyb
    exact of_scheme_lem_311 hW hy _ hs hyb

private theorem eq_of_scheme_sheaf_lem_20 {Q : Scheme.{u}} (H : Q.IdealSheafData)
    {x : ↥Q} (hx : x ∈ H.support) : ∃ y : ↥H.subscheme, H.subschemeι.base y = x :=
  (Scheme.IdealSheafData.range_subschemeι H).ge hx

private theorem le_of_scheme_sheaf_lem_35 {Q : Scheme.{u}} (H : Q.IdealSheafData) {U : Q.Opens}
    (hU : IsAffineOpen U) (V : H.subscheme.Opens) {y : ↥H.subscheme}
    (hyU : y ∈ H.subschemeι ⁻¹ᵁ U) (hyV : y ∈ V) :
    ∃ f : Γ(Q, U), y ∈ H.subschemeι ⁻¹ᵁ (Q.basicOpen f) ∧
      H.subschemeι ⁻¹ᵁ (Q.basicOpen f) ≤ V ∧ Q.basicOpen f ≤ U := by
  have h_step_45073 : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := of_scheme_sheaf_lem_20 H hU
  obtain ⟨g, h_step_2978, hyg⟩ :=
    h_step_45073.exists_basicOpen_le (⟨y, ⟨hyV, hyU⟩⟩ : ↥(V ⊓ H.subschemeι ⁻¹ᵁ U)) hyU
  obtain ⟨f, hf⟩ := Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩ g
  have hpre : H.subschemeι ⁻¹ᵁ (Q.basicOpen f) = H.subscheme.basicOpen g := by
    rw [← hf]
    simp
  refine ⟨f, ?_, ?_, Q.basicOpen_le f⟩
  · rw [hpre]
    exact hyg
  · rw [hpre]
    exact le_trans h_step_2978 inf_le_left

private theorem ideal_eq_lem_63 {R : Type*} [CommRing R] {ι : Type*} (s : Set ι)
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

private theorem lt_of_option_lem_9 {n m : ℕ} (hnm : m + 1 = n) (j₀ : Fin n) (len : ℕ)
    (γ : ℕ → Option (Fin n)) (a' : ℕ → Option (Fin m))
    (h_step_52011 : ∀ i i' : ℕ, i < len → i' < len → ∀ j : Fin n,
      γ i = some j → γ i' = some j → i = i')
    (h_step_3889 : ∀ i i' : ℕ, i < len → i' < len → ∀ b : Fin m,
      a' i = some b → a' i' = some b → i = i')
    (aux_sym_1391 : ∀ i : ℕ, i < len → γ i ≠ some j₀)
    (h_step_17912 : ∀ i : ℕ, i < len → ∀ j : Fin n, γ i = some j → ∃ b : Fin m, a' i = some b) :
    ∃ ρ : Fin m ≃ {j : Fin n // j ≠ j₀},
      ∀ i : ℕ, i < len → ∀ (j : Fin n) (b : Fin m), γ i = some j → a' i = some b →
        ((ρ b : Fin n) = j) := by
  classical
  have hQ : ∀ aux_sym_4775 : {aux_sym_4775 : {j : Fin n // j ≠ j₀} //
        ∃ i, i < len ∧ γ i = some ((aux_sym_4775 : {j : Fin n // j ≠ j₀}) : Fin n)},
      ∃ b : Fin m, ∀ i, i < len →
        γ i = some (((aux_sym_4775 : {j : Fin n // j ≠ j₀}) : Fin n)) → a' i = some b := by
    rintro ⟨aux_sym_4775, i₀, hi₀, h_step_41139⟩
    obtain ⟨b, hb⟩ := h_step_17912 i₀ hi₀ _ h_step_41139
    refine ⟨b, ?_⟩
    intro i hi hγ
    have : i₀ = i := h_step_52011 i₀ i hi₀ hi _ h_step_41139 hγ
    rw [← this]
    exact hb
  choose g hg using hQ
  have hginj : Function.Injective g := by
    intro j₁ j₂ h_step_9107
    obtain ⟨i₁, hi₁, he₁⟩ := j₁.2
    obtain ⟨i₂, hi₂, he₂⟩ := j₂.2
    have h1 := hg j₁ i₁ hi₁ he₁
    have h2 : a' i₂ = some (g j₁) := by
      rw [h_step_9107]
      exact hg j₂ i₂ hi₂ he₂
    have hii : i₁ = i₂ := h_step_3889 i₁ i₂ hi₁ hi₂ (g j₁) h1 h2
    subst hii
    have : (some (((j₁ : {j : Fin n // j ≠ j₀}) : Fin n)))
        = some (((j₂ : {j : Fin n // j ≠ j₀}) : Fin n)) := by rw [← he₁, ← he₂]
    exact Subtype.ext (Subtype.ext (Option.some.inj this))
  have he1 : ∃ e1 : {aux_sym_4775 : {j : Fin n // j ≠ j₀} //
        ∃ i, i < len ∧ γ i = some ((aux_sym_4775 : {j : Fin n // j ≠ j₀}) : Fin n)}
      ≃ {b : Fin m // ∃ aux_sym_4775, g aux_sym_4775 = b}, ∀ aux_sym_4775, ((e1 aux_sym_4775 : {b : Fin m // ∃ aux_sym_4775, g aux_sym_4775 = b}) : Fin m)
        = g aux_sym_4775 := by
    refine ⟨Equiv.ofBijective (fun aux_sym_4775 => ⟨g aux_sym_4775, ⟨aux_sym_4775, rfl⟩⟩) ⟨?_, ?_⟩, fun aux_sym_4775 => rfl⟩
    · intro a b hab
      exact hginj (congrArg Subtype.val hab)
    · rintro ⟨b, aux_sym_4775, rfl⟩
      exact ⟨aux_sym_4775, rfl⟩
  obtain ⟨e1, h_step_7224⟩ := he1
  have h_step_55692 : Fintype.card {j : Fin n // j ≠ j₀} = m := by
    have h1 : Fintype.card {j : Fin n // ¬ (j = j₀)}
        = Fintype.card (Fin n) - Fintype.card {j : Fin n // j = j₀} :=
      Fintype.card_subtype_compl _
    have h2 : Fintype.card {j : Fin n // j ≠ j₀} = n - 1 := by
      rw [show Fintype.card {j : Fin n // j ≠ j₀}
          = Fintype.card {j : Fin n // ¬ (j = j₀)} from rfl, h1, Fintype.card_subtype_eq,
        Fintype.card_fin]
    omega
  have hA : Fintype.card {aux_sym_4775 : {j : Fin n // j ≠ j₀} //
        ¬ ∃ i, i < len ∧ γ i = some ((aux_sym_4775 : {j : Fin n // j ≠ j₀}) : Fin n)}
      = Fintype.card {j : Fin n // j ≠ j₀}
        - Fintype.card {aux_sym_4775 : {j : Fin n // j ≠ j₀} //
            ∃ i, i < len ∧ γ i = some ((aux_sym_4775 : {j : Fin n // j ≠ j₀}) : Fin n)} :=
    Fintype.card_subtype_compl _
  have hB : Fintype.card {b : Fin m // ¬ ∃ aux_sym_4775, g aux_sym_4775 = b}
      = Fintype.card (Fin m) - Fintype.card {b : Fin m // ∃ aux_sym_4775, g aux_sym_4775 = b} :=
    Fintype.card_subtype_compl _
  have h_step_32069 := Fintype.card_congr e1
  have h_step_18594 : Fintype.card (Fin m) = m := Fintype.card_fin m
  have hcompl : Fintype.card {aux_sym_4775 : {j : Fin n // j ≠ j₀} //
        ¬ ∃ i, i < len ∧ γ i = some ((aux_sym_4775 : {j : Fin n // j ≠ j₀}) : Fin n)}
      = Fintype.card {b : Fin m // ¬ ∃ aux_sym_4775, g aux_sym_4775 = b} := by
    omega
  have e2 := Fintype.equivOfCardEq hcompl
  obtain ⟨σ, hσ⟩ : ∃ σ : {j : Fin n // j ≠ j₀} ≃ Fin m,
      ∀ (aux_sym_4775 : {j : Fin n // j ≠ j₀})
        (hQ : ∃ i, i < len ∧ γ i = some ((aux_sym_4775 : Fin n))), σ aux_sym_4775 = g ⟨aux_sym_4775, hQ⟩ := by
    refine ⟨(Equiv.sumCompl (fun aux_sym_4775 : {j : Fin n // j ≠ j₀} =>
        ∃ i, i < len ∧ γ i = some ((aux_sym_4775 : Fin n)))).symm.trans
      ((e1.sumCongr e2).trans (Equiv.sumCompl (fun b : Fin m => ∃ aux_sym_4775, g aux_sym_4775 = b))), ?_⟩
    intro aux_sym_4775 hQ
    have hsymm : (Equiv.sumCompl (fun aux_sym_4775 : {j : Fin n // j ≠ j₀} =>
        ∃ i, i < len ∧ γ i = some ((aux_sym_4775 : Fin n)))).symm aux_sym_4775 = Sum.inl ⟨aux_sym_4775, hQ⟩ := by
      apply (Equiv.sumCompl _).injective
      rw [Equiv.apply_symm_apply]
      rfl
    show (Equiv.sumCompl (fun b : Fin m => ∃ aux_sym_4775, g aux_sym_4775 = b))
      ((e1.sumCongr e2) ((Equiv.sumCompl (fun aux_sym_4775 : {j : Fin n // j ≠ j₀} =>
        ∃ i, i < len ∧ γ i = some ((aux_sym_4775 : Fin n)))).symm aux_sym_4775)) = g ⟨aux_sym_4775, hQ⟩
    rw [hsymm]
    show ((e1 ⟨aux_sym_4775, hQ⟩ : {b : Fin m // ∃ aux_sym_4775, g aux_sym_4775 = b}) : Fin m) = g ⟨aux_sym_4775, hQ⟩
    exact h_step_7224 ⟨aux_sym_4775, hQ⟩
  refine ⟨σ.symm, ?_⟩
  intro i hi j b hγ hb
  have h_step_40439 : j ≠ j₀ := by
    intro hcon
    exact aux_sym_1391 i hi (by rw [hγ, hcon])
  have h_step_49126 : ∃ i', i' < len ∧ γ i' = some (((⟨j, h_step_40439⟩ : {j : Fin n // j ≠ j₀}) : Fin n)) :=
    ⟨i, hi, hγ⟩
  have hgb : g ⟨⟨j, h_step_40439⟩, h_step_49126⟩ = b :=
    Option.some.inj ((hg ⟨⟨j, h_step_40439⟩, h_step_49126⟩ i hi hγ).symm.trans hb)
  have h_step_20271 : σ ⟨j, h_step_40439⟩ = b := by
    rw [hσ ⟨j, h_step_40439⟩ h_step_49126, hgb]
  have hfin : σ.symm b = ⟨j, h_step_40439⟩ := by
    rw [← h_step_20271, Equiv.symm_apply_apply]
  exact congrArg Subtype.val hfin

end AuxNs1830

section AuxNs2800

variable {X : Scheme.{u}} {k : Type u} [Field k]

private theorem eq_of_scheme_sheaf_lem_175 {p : X ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.Smooth p]
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : AuxNs4495 p U n)
    (H : X.IdealSheafData) [AlgebraicGeometry.Smooth (H.subschemeι ≫ p)] (j₀ : Fin n)
    (hH : schemeSheafComapDef_13 H U = c.finsetDef_119 {j₀})
    (i : Fin (n - ({j₀} : Finset (Fin n)).card)) (r : Γ(X, U)) :
    (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
        (mvpolyDef_235 hU c (finsetCardDef_60 n {j₀} i) r)
      = mvpolyDef_235 (of_scheme_sheaf_lem_20 H hU)
          (c.sheafFinsetCardDef_2 hU H {j₀} hH) i
          ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom r) := by
  classical
  have h_step_45073 : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := of_scheme_sheaf_lem_20 H hU
  let h_step_38808 : Algebra k Γ(X, U) := schemeDef_172 k p U
  let h_step_27927 : Algebra k Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) :=
    schemeDef_172 k (H.subschemeι ≫ p) (H.subschemeι ⁻¹ᵁ U)
  let h_step_33770 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
  have h_step_26541 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.aux_lem_406
  have h_step_49628 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
    c.mvpoly_lem_263 hU
  let h_step_36629 : Algebra
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) := (c.sheafFinsetCardDef_2 hU H {j₀} hH).algebra
  have h_step_7073 : IsScalarTower k
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) := (c.sheafFinsetCardDef_2 hU H {j₀} hH).aux_lem_406
  have h_step_52630 : Algebra.FormallyEtale
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) :=
    (c.sheafFinsetCardDef_2 hU H {j₀} hH).mvpoly_lem_263 h_step_45073
  have hcomm : ∀ a : k,
      (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (algebraMap k Γ(X, U) a)
        = algebraMap k Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) a := by
    intro a
    exact eq_of_scheme_lem_78 k p H.subschemeι U (H.subschemeι ⁻¹ᵁ U) le_rfl a
  let π : Γ(X, U) →ₐ[k] Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) :=
    { (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom with commutes' := hcomm }
  have h_step_5220 : Function.Surjective π := by
    intro z
    obtain ⟨w, hw⟩ := Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩ z
    refine ⟨w, ?_⟩
    show (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom w = z
    rw [Scheme.Hom.appLE_eq_app]
    exact hw
  have aux_sym_5181 : RingHom.ker π.toRingHom = Ideal.span ({c.aux_sym_271 j₀} : Set Γ(X, U)) := by
    have h1 : RingHom.ker (Scheme.Hom.app H.subschemeι U).hom = H.ideal ⟨U, hU⟩ :=
      Scheme.IdealSheafData.ker_subschemeι_app H ⟨U, hU⟩
    have h2 : H.ideal ⟨U, hU⟩
        = Ideal.span (c.aux_sym_271 '' ((({j₀} : Finset (Fin n))) : Set (Fin n))) :=
      c.ideal_eq_of_sheaf_finset_lem hU H {j₀} hH
    have h3 : (c.aux_sym_271 '' ((({j₀} : Finset (Fin n))) : Set (Fin n)))
        = ({c.aux_sym_271 j₀} : Set Γ(X, U)) := by
      simp
    show RingHom.ker (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom = _
    rw [Scheme.Hom.appLE_eq_app, h1, h2, h3]
  have aux_sym_8036 : finsetCardDef_60 n {j₀} i ≠ j₀ := by
    have hnm := of_finset_card_lem_5 n {j₀} i
    simpa using hnm
  have hD0 : (AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(X, U)
      (ULift.up (finsetCardDef_60 n {j₀} i))) (c.aux_sym_271 j₀) = 0 := by
    rw [← c.aux_eq_lem_10288 j₀]
    refine AuxNs1605.aux_eq_zero_lem_1106 k (ULift.{u} (Fin n)) Γ(X, U)
      (ULift.up (finsetCardDef_60 n {j₀} i)) (ULift.up j₀) ?_
    intro hcon
    exact aux_sym_8036 (congrArg ULift.down hcon)
  set δ := AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(X, U)
      (ULift.up (finsetCardDef_60 n {j₀} i)) with h_step_52427
  set δ' := derivationIdealRingHomDef_8 π h_step_5220 (c.aux_sym_271 j₀) aux_sym_5181 δ hD0 with h_step_54848
  have hdesc : ∀ z : Γ(X, U), δ' (π z) = π (δ z) := fun z =>
    eq_of_derivation_ideal_lem_8 π h_step_5220 (c.aux_sym_271 j₀) aux_sym_5181 δ hD0 z
  have aux_sym_1515 : ∀ b : ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)),
      δ' (AuxNs1605.aux_sym_271 k (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) b)
        = if b = ULift.up i then (1 : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U)) else 0 := by
    intro b
    have hcb : AuxNs1605.aux_sym_271 k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) b
        = (c.sheafFinsetCardDef_2 hU H {j₀} hH).aux_sym_271 b.down :=
      (c.sheafFinsetCardDef_2 hU H {j₀} hH).aux_eq_lem_10288 b.down
    have hcd : (c.sheafFinsetCardDef_2 hU H {j₀} hH).aux_sym_271 b.down
        = π (c.aux_sym_271 (finsetCardDef_60 n {j₀} b.down)) :=
      AuxNs4495.of_sheaf_finset_lem_2 c hU H {j₀} hH b.down
    rw [hcb, hcd, hdesc]
    by_cases hb : b.down = i
    · have h1 : δ (c.aux_sym_271 (finsetCardDef_60 n {j₀} b.down)) = 1 := by
        rw [hb, h_step_52427, ← c.aux_eq_lem_10288 (finsetCardDef_60 n {j₀} i)]
        exact AuxNs1605.aux_eq_lem_8308 k (ULift.{u} (Fin n)) Γ(X, U)
          (ULift.up (finsetCardDef_60 n {j₀} i))
      have h2 : b = ULift.up i := by
        cases b
        exact congrArg ULift.up hb
      rw [h1, h2]
      simp
    · have h1 : δ (c.aux_sym_271 (finsetCardDef_60 n {j₀} b.down)) = 0 := by
        rw [h_step_52427, ← c.aux_eq_lem_10288 (finsetCardDef_60 n {j₀} b.down)]
        refine AuxNs1605.aux_eq_zero_lem_1106 k (ULift.{u} (Fin n)) Γ(X, U)
          (ULift.up (finsetCardDef_60 n {j₀} i)) (ULift.up (finsetCardDef_60 n {j₀} b.down)) ?_
        intro hcon
        exact hb ((finsetCardDef_60 n {j₀}).injective (congrArg ULift.down hcon)).symm
      have h2 : ¬ (b = ULift.up i) := by
        intro hcon
        exact hb (congrArg ULift.down hcon)
      rw [h1, if_neg h2]
      simp
  have h_step_53292 : δ' = AuxNs1605.derivationDef_29 k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) (ULift.up i) := by
    rw [AuxNs1605.sum_eq_of_derivation_lem_4 k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) δ']
    simp [aux_sym_1515]
  show π (δ r) = AuxNs1605.derivationDef_29 k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) (ULift.up i) (π r)
  rw [← h_step_53292]
  exact (hdesc r).symm

end AuxNs2800

section AuxNs5739

variable {P : Scheme.{u}} {k : Type u} [Field k]

theorem of_scheme_sheaf_lem_240 (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (H : P.IdealSheafData) (N : List P.IdealSheafData)
    (Z : H.subscheme.IdealSheafData)
    (hN : AuxNs918 p (H :: N))
    (aux_sym_5944 : AuxNs3933 (H.subschemeι ≫ p) Z (N.map fun D => D.comap H.subschemeι)) :
    schemeSheafIdealDef_2 p H N Z := by
  classical
  intro x hx
  have hxH : x ∈ H.support :=
    Scheme.IdealSheafData.support_antitone (le_of_sheaf_lem_22 H Z) hx
  have h_step_34936 : AlgebraicGeometry.Smooth (H.subschemeι ≫ p) := (hN.1 H (by simp)).2
  have h_step_197 : AlgebraicGeometry.LocallyOfFiniteType (H.subschemeι ≫ p) := inferInstance
  obtain ⟨y, hyx⟩ := eq_of_scheme_sheaf_lem_20 H hxH
  obtain ⟨U₀, h_step_34338, n₀, c₀, a₀, h_step_3091, h_step_32058, h_step_41570⟩ := hN.2 x
  obtain ⟨U₁, hU₁, h_step_13484, h_step_43215⟩ := exists_isAffineOpen_mem_and_subset h_step_34338
  have h_step_49517 : ∀ i, ∀ hi : i < (H :: N).length,
      ((a₀ i = none → schemeSheafComapDef_13 ((H :: N)[i]'hi) U₁ = ⊤) ∧
        ∀ j, a₀ i = some j →
          schemeSheafComapDef_13 ((H :: N)[i]'hi) U₁ = (c₀.aux_decl_105 h_step_43215).finsetDef_119 {j}) := by
    intro i hi
    exact ⟨fun hn => eq_of_scheme_sheaf_lem_278 _ h_step_43215 (h_step_32058 i hi hn),
      fun j hj => eq_of_sheaf_finset_lem_3 h_step_43215 c₀ _ {j} (h_step_41570 i hi j hj)⟩
  obtain ⟨U, hU, hxU, n, c, γ, hdesc, hinj, h_step_40667⟩ :=
    option_lt_of_sheaf_list_lem (H :: N) x U₁ hU₁ h_step_13484 (c₀.aux_decl_105 h_step_43215) a₀ h_step_49517
      (fun i i' hi hi' j h1 h2 => h_step_3091 i hi i' hi' j h1 h2)
  have h_step_34081 : 0 < (H :: N).length := by simp
  have h_step_8519 : schemeSheafComapDef_13 ((H :: N)[0]'h_step_34081) U = schemeSheafComapDef_13 H U := by simp
  obtain ⟨j₀, aux_sym_1391⟩ : ∃ j₀ : Fin n, γ 0 = some j₀ := by
    cases hc : γ 0 with
    | none =>
        refine absurd hxH (of_scheme_sheaf_lem_238 H U x hxU ?_)
        rw [← h_step_8519]
        exact (hdesc 0 h_step_34081).1 hc
    | some j => exact ⟨j, rfl⟩
  have h_step_5967 : schemeSheafComapDef_13 H U = c.finsetDef_119 {j₀} := by
    rw [← h_step_8519]
    exact (hdesc 0 h_step_34081).2 j₀ aux_sym_1391
  have hyU : y ∈ H.subschemeι ⁻¹ᵁ U := by
    show H.subschemeι.base y ∈ U
    rw [hyx]
    exact hxU
  have h_step_45073 : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := of_scheme_sheaf_lem_20 H hU
  have hPx : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
      = Ideal.comap (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
          (h_step_45073.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    rw [Scheme.Hom.appLE_eq_app]
    have aux_sym_2202 : (⟨H.subschemeι.base y, hyU⟩ : ↥U) = ⟨x, hxU⟩ := Subtype.ext hyx
    rw [← aux_sym_2202]
    exact scheme_ideal_eq_lem_4 H.subschemeι hU h_step_45073 hyU
  have h_step_38787 : y ∈ Z.support := by
    refine mem_of_scheme_sheaf_lem_3 Z h_step_45073 hyU ?_
    intro a ha
    obtain ⟨b, hb⟩ : ∃ b, (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom b = a := by
      obtain ⟨b, hb⟩ := Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩ a
      refine ⟨b, ?_⟩
      rw [Scheme.Hom.appLE_eq_app]
      exact hb
    have h_step_36208 : b ∈ (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ := by
      rw [ideal_comap_of_sheaf_lem H Z hU, Ideal.mem_comap, hb]
      exact ha
    have hmem := le_of_scheme_sheaf_lem_61 (Z.subschemeι ≫ H.subschemeι).ker hU hxU hx h_step_36208
    rw [hPx, Ideal.mem_comap, hb] at hmem
    exact hmem
  obtain ⟨V, hyV, m, c', a', S', h_step_21209, h_step_41922, h_step_49916, h_step_14523⟩ := aux_sym_5944 y h_step_38787
  obtain ⟨V₁, hV₁, h_step_51561, h_step_42273⟩ := exists_isAffineOpen_mem_and_subset hyV
  obtain ⟨U', h_step_37134, h_step_48449, h_step_26049, h_step_46941⟩ :
      ∃ U' : P.Opens, IsAffineOpen U' ∧ y ∈ H.subschemeι ⁻¹ᵁ U' ∧
        (H.subschemeι ⁻¹ᵁ U') ≤ V₁ ∧ U' ≤ U := by
    obtain ⟨g, hyg, hgV, hgU⟩ := le_of_scheme_sheaf_lem_35 H hU V₁ hyU h_step_51561
    exact ⟨P.basicOpen g, hU.basicOpen g, hyg, hgV, hgU⟩
  have h_step_10222 : x ∈ U' := by
    rw [← hyx]
    exact h_step_48449
  have h_step_36484 : IsAffineOpen (H.subschemeι ⁻¹ᵁ U') := of_scheme_sheaf_lem_20 H h_step_37134
  have h_step_14330 : schemeSheafComapDef_13 H U' = (c.aux_decl_105 h_step_46941).finsetDef_119 {j₀} :=
    eq_of_sheaf_finset_lem_3 h_step_46941 c H {j₀} h_step_5967
  have h_step_27442 : schemeSheafComapDef_13 Z (H.subschemeι ⁻¹ᵁ U')
      = ((c'.aux_decl_105 h_step_42273).aux_decl_105 h_step_26049).finsetDef_119 S' := by
    have h1 : schemeSheafComapDef_13 Z V₁ = (c'.aux_decl_105 h_step_42273).finsetDef_119 S' :=
      eq_of_sheaf_finset_lem_3 h_step_42273 c' Z S' h_step_14523
    exact eq_of_sheaf_finset_lem_3 h_step_26049 (c'.aux_decl_105 h_step_42273) Z S' h1
  have hmn : m + 1 = n :=
    eq_of_scheme_sheaf_lem_140 p H h_step_37134 (c.aux_decl_105 h_step_46941) j₀ h_step_14330 h_step_36484
      ((c'.aux_decl_105 h_step_42273).aux_decl_105 h_step_26049) y h_step_48449 h_step_48449
  have h_step_14991 : (h_step_37134.primeIdealOf ⟨x, h_step_10222⟩).asIdeal
      = Ideal.comap (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
          (h_step_36484.primeIdealOf ⟨y, h_step_48449⟩).asIdeal := by
    rw [Scheme.Hom.appLE_eq_app]
    have aux_sym_2202 : (⟨H.subschemeι.base y, h_step_48449⟩ : ↥U') = ⟨x, h_step_10222⟩ := Subtype.ext hyx
    rw [← aux_sym_2202]
    exact scheme_ideal_eq_lem_4 H.subschemeι h_step_37134 h_step_36484 h_step_48449
  have h_step_5220 : Function.Surjective
      (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom := by
    rw [Scheme.Hom.appLE_eq_app]
    exact Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U', h_step_37134⟩
  have h_step_6841 : ∀ D : P.IdealSheafData,
      (D.comap H.subschemeι).ideal ⟨H.subschemeι ⁻¹ᵁ U', h_step_36484⟩
        = Ideal.map (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
            (D.ideal ⟨U', h_step_37134⟩) := fun D =>
    Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 D H.subschemeι ⟨U', h_step_37134⟩
      ⟨H.subschemeι ⁻¹ᵁ U', h_step_36484⟩ le_rfl
  have h_step_40880 : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      schemeSheafComapDef_13 (N[i]'hi) U' = (c.aux_decl_105 h_step_46941).finsetDef_119 {j} := by
    intro i hi j hij
    refine eq_of_sheaf_finset_lem_3 h_step_46941 c _ {j} ?_
    have h := (hdesc (i + 1) (by simpa using hi)).2 j hij
    simpa using h
  have h_step_14239 : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      x ∈ (N[i]'hi).support := by
    intro i hi j hij
    refine mem_of_scheme_sheaf_lem_3 _ hU hxU ?_
    have aux_sym_8526 : (N[i]'hi).ideal ⟨U, hU⟩
        = Ideal.span (c.aux_sym_271 '' ((({j} : Finset (Fin n))) : Set (Fin n))) := by
      refine c.ideal_eq_of_sheaf_finset_lem hU _ {j} ?_
      have h := (hdesc (i + 1) (by simpa using hi)).2 j hij
      simpa using h
    rw [aux_sym_8526, Ideal.span_le]
    rintro z ⟨j', hj', rfl⟩
    have h_step_34372 : j' = j := by simpa using hj'
    subst h_step_34372
    exact h_step_40667 (i + 1) (by simpa using hi) j' hij
  have h_step_9584 : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      y ∈ ((N[i]'hi).comap H.subschemeι).support := by
    intro i hi j hij
    refine mem_of_scheme_sheaf_lem_3 _ h_step_36484 h_step_48449 ?_
    rw [h_step_6841, Ideal.map_le_iff_le_comap, ← h_step_14991]
    exact le_of_scheme_sheaf_lem_61 _ h_step_37134 h_step_10222 (h_step_14239 i hi j hij)
  have h_step_55964 : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      ∃ b : Fin m, a' i = some b := by
    intro i hi j hij
    cases hb : a' i with
    | some b => exact ⟨b, rfl⟩
    | none =>
        exfalso
        have h_step_36107 : i < (N.map fun D => D.comap H.subschemeι).length := by simpa using hi
        have htop := h_step_41922 i h_step_36107 hb
        have hE : ((N.map fun D => D.comap H.subschemeι)[i]'h_step_36107)
            = (N[i]'hi).comap H.subschemeι := by simp
        rw [hE] at htop
        have h_step_32622 : schemeSheafComapDef_13 ((N[i]'hi).comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U') = ⊤ :=
          eq_of_scheme_sheaf_lem_278 _ (le_trans h_step_26049 h_step_42273) htop
        exact of_scheme_sheaf_lem_238 _ _ y h_step_48449 h_step_32622 (h_step_9584 i hi j hij)
  have h_step_3889 : ∀ i i' : ℕ, i < N.length → i' < N.length → ∀ b : Fin m,
      a' i = some b → a' i' = some b → i = i' := by
    intro i i' hi hi' b h1 h2
    exact h_step_21209 i (by simpa using hi) i' (by simpa using hi') b h1 h2
  have h_step_52011 : ∀ i i' : ℕ, i < N.length → i' < N.length → ∀ j : Fin n,
      γ (i + 1) = some j → γ (i' + 1) = some j → i = i' := by
    intro i i' hi hi' j h1 h2
    have h := hinj (i + 1) (i' + 1) (by simpa using hi) (by simpa using hi') j h1 h2
    omega
  have h_step_51728 : ∀ i : ℕ, i < N.length → γ (i + 1) ≠ some j₀ := by
    intro i hi hcon
    have h := hinj 0 (i + 1) h_step_34081 (by simpa using hi) j₀ aux_sym_1391 hcon
    omega
  obtain ⟨ρ, hρ⟩ := lt_of_option_lem_9 hmn j₀ N.length (fun i => γ (i + 1)) a'
    h_step_52011 h_step_3889 h_step_51728 (fun i hi j hij => h_step_55964 i hi j hij)
  have h_step_24814 : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n) (b : Fin m),
      γ (i + 1) = some j → a' i = some b →
      (∃ v : (Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))ˣ,
        (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom ((c.aux_decl_105 h_step_46941).aux_sym_271 j)
          = (v : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')) *
              ((c'.aux_decl_105 h_step_42273).aux_decl_105 h_step_26049).aux_sym_271 b) ∧
      ((c'.aux_decl_105 h_step_42273).aux_decl_105 h_step_26049).aux_sym_271 b ∈
        (h_step_36484.primeIdealOf ⟨y, h_step_48449⟩).asIdeal := by
    intro i hi j b hij hib
    have h_step_36107 : i < (N.map fun D => D.comap H.subschemeι).length := by simpa using hi
    have hE : ((N.map fun D => D.comap H.subschemeι)[i]'h_step_36107)
        = (N[i]'hi).comap H.subschemeι := by simp
    have h_step_52471 : schemeSheafComapDef_13 ((N[i]'hi).comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U')
        = ((c'.aux_decl_105 h_step_42273).aux_decl_105 h_step_26049).finsetDef_119 {b} := by
      have h1 := h_step_49916 i h_step_36107 b hib
      rw [hE] at h1
      have h2 := eq_of_sheaf_finset_lem_3 h_step_42273 c' _ {b} h1
      exact eq_of_sheaf_finset_lem_3 h_step_26049 (c'.aux_decl_105 h_step_42273) _ {b} h2
    have h_step_41191 : ((N[i]'hi).comap H.subschemeι).ideal ⟨H.subschemeι ⁻¹ᵁ U', h_step_36484⟩
        = Ideal.span {((c'.aux_decl_105 h_step_42273).aux_decl_105 h_step_26049).aux_sym_271 b} := by
      have h := ((c'.aux_decl_105 h_step_42273).aux_decl_105 h_step_26049).ideal_eq_of_sheaf_finset_lem h_step_36484 _ {b} h_step_52471
      simpa using h
    have h_step_8199 : (N[i]'hi).ideal ⟨U', h_step_37134⟩
        = Ideal.span {(c.aux_decl_105 h_step_46941).aux_sym_271 j} := by
      have h := (c.aux_decl_105 h_step_46941).ideal_eq_of_sheaf_finset_lem h_step_37134 _ {j} (h_step_40880 i hi j hij)
      simpa using h
    have h_step_51265 : Ideal.span {(H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
          ((c.aux_decl_105 h_step_46941).aux_sym_271 j)}
        = Ideal.span {((c'.aux_decl_105 h_step_42273).aux_decl_105 h_step_26049).aux_sym_271 b} := by
      rw [← h_step_41191, h_step_6841, h_step_8199, Ideal.map_span, Set.image_singleton]
    refine ⟨eq_of_scheme_ideal_lem_5 (H.subschemeι ≫ p) h_step_36484
      ((c'.aux_decl_105 h_step_42273).aux_decl_105 h_step_26049) b _ h_step_51265, ?_⟩
    rw [← Ideal.span_singleton_le_iff_mem, ← h_step_41191]
    exact le_of_scheme_sheaf_lem_61 _ h_step_36484 h_step_48449 (h_step_9584 i hi j hij)
  have hlift : ∀ b : Fin m, ∃ (h_step_33758 : Γ(P, U'))
      (h_step_2461 : (Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))ˣ),
      (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom h_step_33758
          = (h_step_2461 : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')) *
              ((c'.aux_decl_105 h_step_42273).aux_decl_105 h_step_26049).aux_sym_271 b ∧
      (h_step_2461 = 1 ∨ ((c'.aux_decl_105 h_step_42273).aux_decl_105 h_step_26049).aux_sym_271 b ∈
        (h_step_36484.primeIdealOf ⟨y, h_step_48449⟩).asIdeal) ∧
      (∀ (i : ℕ), i < N.length → ∀ j : Fin n, γ (i + 1) = some j → a' i = some b →
        h_step_33758 = (c.aux_decl_105 h_step_46941).aux_sym_271 j) := by
    intro b
    by_cases hb : ∃ i, ∃ _ : i < N.length, ∃ j : Fin n, γ (i + 1) = some j ∧ a' i = some b
    · obtain ⟨i, hi, j, hij, hib⟩ := hb
      obtain ⟨⟨v, aux_sym_6589⟩, hmem⟩ := h_step_24814 i hi j b hij hib
      refine ⟨(c.aux_decl_105 h_step_46941).aux_sym_271 j, v, aux_sym_6589, Or.inr hmem, ?_⟩
      intro i' hi' j' hij' h_step_31517
      have hii : i' = i := h_step_3889 i' i hi' hi b h_step_31517 hib
      subst hii
      have h_step_34372 : j' = j := Option.some.inj (hij'.symm.trans hij)
      rw [h_step_34372]
    · obtain ⟨h_step_33758, h_step_15637⟩ := h_step_5220 (((c'.aux_decl_105 h_step_42273).aux_decl_105 h_step_26049).aux_sym_271 b)
      refine ⟨h_step_33758, 1, ?_, Or.inl rfl, ?_⟩
      · rw [h_step_15637]
        simp
      · intro i hi j hij hib
        exact absurd ⟨i, hi, j, hij, hib⟩ hb
  choose aux_sym_9191 vb h_step_50608 h_step_31871 h_step_38840 using hlift
  obtain ⟨w, hw0, h_step_23058⟩ : ∃ w : ULift.{u} (Fin n) → Γ(P, U'),
      w (ULift.up j₀) = (c.aux_decl_105 h_step_46941).aux_sym_271 j₀ ∧
      ∀ b : Fin m, w (ULift.up ((ρ b : Fin n))) = aux_sym_9191 b := by
    refine ⟨fun t => if h : t.down = j₀ then (c.aux_decl_105 h_step_46941).aux_sym_271 j₀
      else aux_sym_9191 (ρ.symm ⟨t.down, h⟩), ?_, ?_⟩
    · exact dif_pos rfl
    · intro b
      have aux_sym_8036 : ((ρ b : Fin n)) ≠ j₀ := (ρ b).2
      show (if h : ((ρ b : Fin n)) = j₀ then (c.aux_decl_105 h_step_46941).aux_sym_271 j₀
        else aux_sym_9191 (ρ.symm ⟨((ρ b : Fin n)), h⟩)) = aux_sym_9191 b
      rw [dif_neg aux_sym_8036]
      congr 1
      have hsub : (⟨((ρ b : Fin n)), aux_sym_8036⟩ : {j : Fin n // j ≠ j₀}) = ρ b := rfl
      rw [hsub, Equiv.symm_apply_apply]
  let h_step_15467 : Algebra k Γ(P, U') := schemeDef_172 k p U'
  let h_step_33770 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(P, U') :=
    (c.aux_decl_105 h_step_46941).algebra
  have h_step_26541 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(P, U') :=
    (c.aux_decl_105 h_step_46941).aux_lem_406
  have h_step_49628 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(P, U') :=
    (c.aux_decl_105 h_step_46941).mvpoly_lem_263 h_step_37134
  let h_step_47691 : Algebra k Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    schemeDef_172 k (H.subschemeι ≫ p) (H.subschemeι ⁻¹ᵁ U')
  let h_step_36629 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') := ((c'.aux_decl_105 h_step_42273).aux_decl_105 h_step_26049).algebra
  have h_step_7073 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') := ((c'.aux_decl_105 h_step_42273).aux_decl_105 h_step_26049).aux_lem_406
  have h_step_52630 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c'.aux_decl_105 h_step_42273).aux_decl_105 h_step_26049).mvpoly_lem_263 h_step_36484
  let h_step_23196 : Algebra (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c.aux_decl_105 h_step_46941).sheafFinsetCardDef_2 h_step_37134 H {j₀} h_step_14330).algebra
  have h_step_28894 : IsScalarTower k
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c.aux_decl_105 h_step_46941).sheafFinsetCardDef_2 h_step_37134 H {j₀} h_step_14330).aux_lem_406
  have h_step_2852 : Algebra.FormallyEtale
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c.aux_decl_105 h_step_46941).sheafFinsetCardDef_2 h_step_37134 H {j₀} h_step_14330).mvpoly_lem_263 h_step_36484
  have hcard : n - ({j₀} : Finset (Fin n)).card = m := by
    rw [Finset.card_singleton]
    omega
  have h_step_29022 : ∀ b : Fin m, ∃ i : Fin (n - ({j₀} : Finset (Fin n)).card),
      finsetCardDef_60 n {j₀} i = (ρ b : Fin n) := by
    intro b
    exact card_eq_of_finset_lem_15 n {j₀} (by simpa using (ρ b).2)
  choose aux_sym_6811 h_step_26977 using h_step_29022
  have h_step_3699 : Function.Injective aux_sym_6811 := by
    intro a b hab
    have h : (ρ a : Fin n) = (ρ b : Fin n) := by rw [← h_step_26977 a, ← h_step_26977 b, hab]
    exact ρ.injective (Subtype.ext h)
  have h_step_43003 : Function.Bijective aux_sym_6811 := by
    refine (Fintype.bijective_iff_injective_and_card aux_sym_6811).mpr ⟨h_step_3699, ?_⟩
    rw [Fintype.card_fin, Fintype.card_fin, hcard]
  have h_step_6623 : ∀ (a : Fin m) (r : Γ(P, U')),
      (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
        (AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(P, U')
          (ULift.up ((ρ a : Fin n))) r)
      = AuxNs1605.derivationDef_29 k
          (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
          Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (aux_sym_6811 a))
          ((H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom r) := by
    intro a r
    have h := eq_of_scheme_sheaf_lem_175 h_step_37134 (c.aux_decl_105 h_step_46941) H j₀ h_step_14330 (aux_sym_6811 a) r
    rw [h_step_26977 a] at h
    exact h
  have aux_sym_6395 : IsUnit (Matrix.of fun a b : Fin m =>
      AuxNs1605.derivationDef_29 k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (aux_sym_6811 a))
        (((c'.aux_decl_105 h_step_42273).aux_decl_105 h_step_26049).aux_sym_271 b)).det := by
    have hτ : ∃ τ : ULift.{u} (Fin m) ≃ ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)),
        ∀ t, τ t = ULift.up (aux_sym_6811 t.down) :=
      ⟨Equiv.ulift.trans ((Equiv.ofBijective aux_sym_6811 h_step_43003).trans Equiv.ulift.symm), fun t => rfl⟩
    obtain ⟨τ, h_step_28104⟩ := hτ
    have h1 : IsUnit (((AuxNs1605.kaehlerDef k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')).reindex τ.symm).det
        ⇑(AuxNs1605.kaehlerDef k (ULift.{u} (Fin m))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))) :=
      Module.Basis.isUnit_det _ _
    have h2 : ((AuxNs1605.kaehlerDef k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')).reindex τ.symm).det
        ⇑(AuxNs1605.kaehlerDef k (ULift.{u} (Fin m))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))
        = (Matrix.of fun a b : Fin m =>
            AuxNs1605.derivationDef_29 k
              (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
              Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (aux_sym_6811 a))
              (((c'.aux_decl_105 h_step_42273).aux_decl_105 h_step_26049).aux_sym_271 b)).det := by
      rw [Module.Basis.det_apply, ← Matrix.det_submatrix_equiv_self Equiv.ulift
        (Matrix.of fun a b : Fin m =>
          AuxNs1605.derivationDef_29 k
            (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (aux_sym_6811 a))
            (((c'.aux_decl_105 h_step_42273).aux_decl_105 h_step_26049).aux_sym_271 b))]
      congr 1
      ext s t
      rw [Module.Basis.toMatrix_apply, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
        AuxNs1605.kaehler_eq_lem_10, h_step_28104,
        ← AuxNs1605.kaehler_eq_lem_6,
        ((c'.aux_decl_105 h_step_42273).aux_decl_105 h_step_26049).aux_eq_lem_10288 t.down]
      rfl
    rwa [h2] at h1
  obtain ⟨F, hF0, h_step_33996⟩ : ∃ F : Fin (m + 1) → ULift.{u} (Fin n),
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
        · rw [hF0, h_step_33996] at ht
          exact absurd (congrArg ULift.down ht).symm (ρ b₂).2
      · rcases Fin.eq_zero_or_eq_succ t₂ with rfl | ⟨b₂, rfl⟩
        · rw [hF0, h_step_33996] at ht
          exact absurd (congrArg ULift.down ht) (ρ b₁).2
        · rw [h_step_33996, h_step_33996] at ht
          exact congrArg Fin.succ (ρ.injective (Subtype.ext (congrArg ULift.down ht)))
    · rw [Fintype.card_fin, Fintype.card_ulift, Fintype.card_fin, hmn]
  obtain ⟨e, he0, h_step_30414⟩ : ∃ e : ULift.{u} (Fin n) ≃ Fin (m + 1),
      e.symm 0 = ULift.up j₀ ∧ ∀ b : Fin m, e.symm b.succ = ULift.up ((ρ b : Fin n)) := by
    refine ⟨(Equiv.ofBijective F hbij).symm, ?_, fun b => ?_⟩
    · rw [Equiv.symm_symm]
      exact hF0
    · rw [Equiv.symm_symm]
      exact h_step_33996 b
  have hcol : ∀ a : ULift.{u} (Fin n),
      (Matrix.of fun a b : ULift.{u} (Fin n) =>
        AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(P, U') a (w b)) a (e.symm 0)
        = if a = e.symm 0 then (1 : Γ(P, U')) else 0 := by
    intro a
    rw [he0]
    show AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(P, U') a (w (ULift.up j₀))
      = if a = ULift.up j₀ then (1 : Γ(P, U')) else 0
    rw [hw0, ← (c.aux_decl_105 h_step_46941).aux_eq_lem_10288 j₀]
    exact AuxNs1605.aux_eq_lem_6856 k (ULift.{u} (Fin n)) Γ(P, U') a (ULift.up j₀)
  have hsub : (Matrix.of fun a b : ULift.{u} (Fin n) =>
        AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(P, U') a (w b)).submatrix
        (fun i : Fin m => e.symm i.succ) (fun i : Fin m => e.symm i.succ)
      = Matrix.of fun a b : Fin m =>
        AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(P, U')
          (ULift.up ((ρ a : Fin n))) (aux_sym_9191 b) := by
    ext a b
    show AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(P, U')
        (e.symm a.succ) (w (e.symm b.succ))
      = AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(P, U')
        (ULift.up ((ρ a : Fin n))) (aux_sym_9191 b)
    rw [h_step_30414 a, h_step_30414 b, h_step_23058 b]
  have hM : (Matrix.of fun a b : ULift.{u} (Fin n) =>
        AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(P, U') a (w b)).det
      = (Matrix.of fun a b : Fin m =>
        AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(P, U')
          (ULift.up ((ρ a : Fin n))) (aux_sym_9191 b)).det := by
    rw [det_of_matrix_lem_20 e _ hcol]
    exact congrArg Matrix.det hsub
  have h_step_46687 := matrix_det_of_derivation_lem_4 (k := k) (ι := Fin m)
    (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
    (fun a : Fin m => AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(P, U')
      (ULift.up ((ρ a : Fin n))))
    (fun a : Fin m => AuxNs1605.derivationDef_29 k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (aux_sym_6811 a)))
    h_step_6623 aux_sym_9191 vb (fun b => ((c'.aux_decl_105 h_step_42273).aux_decl_105 h_step_26049).aux_sym_271 b) h_step_50608
    (h_step_36484.primeIdealOf ⟨y, h_step_48449⟩).asIdeal
    (h_step_36484.primeIdealOf ⟨y, h_step_48449⟩).isPrime.ne_top h_step_31871 aux_sym_6395
  have h_step_5008 : (Matrix.of fun a b : ULift.{u} (Fin n) =>
      AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(P, U') a (w b)).det
        ∉ (h_step_37134.primeIdealOf ⟨x, h_step_10222⟩).asIdeal := by
    rw [hM, h_step_14991]
    exact h_step_46687
  have h_step_6268 : ((AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(P, U')).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(P, U') (w i)) ∉
        (h_step_37134.primeIdealOf ⟨x, h_step_10222⟩).asIdeal := by
    rw [kaehler_matrix_of_mvpoly_lem k (ULift.{u} (Fin n)) Γ(P, U') w]
    exact h_step_5008
  obtain ⟨V', h_step_19233, h_step_41209, h_step_4201, c₃, hc₃⟩ :=
    aux_lem_33496 h_step_37134
      (c.aux_decl_105 h_step_46941) h_step_10222 w h_step_6268
  have h_step_38181 : V' ≤ U := le_trans h_step_41209 h_step_46941
  have h_step_24900 : (H.subschemeι ⁻¹ᵁ V') ≤ (H.subschemeι ⁻¹ᵁ U') := fun a ha => h_step_41209 ha
  refine ⟨V', h_step_19233, h_step_4201, n, c₃, j₀, fun i => γ (i + 1),
    S'.image (fun b : Fin m => ((ρ b : Fin n))), ?_, ?_, ?_, ?_, ?_⟩
  · refine eq_of_scheme_sheaf_lem_72 h_step_19233 c₃ H {j₀} ?_
    have h1 : H.ideal ⟨U', h_step_37134⟩ = Ideal.span {(c.aux_decl_105 h_step_46941).aux_sym_271 j₀} := by
      have h := (c.aux_decl_105 h_step_46941).ideal_eq_of_sheaf_finset_lem h_step_37134 H {j₀} h_step_14330
      simpa using h
    have h2 := ideal_eq_of_scheme_sheaf_lem_8 H h_step_37134 h_step_19233 h_step_41209 _ h1
    rw [h2]
    congr 1
    rw [Finset.coe_singleton, Set.image_singleton, Set.image_singleton, hc₃ j₀, hw0]
  · intro i hi hnone
    have h := (hdesc (i + 1) (by simpa using hi)).1 hnone
    have h' : schemeSheafComapDef_13 (N[i]'hi) U = ⊤ := by simpa using h
    exact eq_of_scheme_sheaf_lem_278 _ h_step_38181 h'
  · intro i hi j hij
    obtain ⟨b, hb⟩ := h_step_55964 i hi j hij
    have h_step_46986 : (ρ b : Fin n) = j := hρ i hi j b hij hb
    have h_step_10780 : w (ULift.up j) = (c.aux_decl_105 h_step_46941).aux_sym_271 j := by
      have h1 : w (ULift.up j) = aux_sym_9191 b := by
        rw [← h_step_46986]
        exact h_step_23058 b
      rw [h1]
      exact h_step_38840 b i hi j hij hb
    refine eq_of_scheme_sheaf_lem_72 h_step_19233 c₃ _ {j} ?_
    have h1 : (N[i]'hi).ideal ⟨U', h_step_37134⟩ = Ideal.span {(c.aux_decl_105 h_step_46941).aux_sym_271 j} := by
      have h := (c.aux_decl_105 h_step_46941).ideal_eq_of_sheaf_finset_lem h_step_37134 _ {j} (h_step_40880 i hi j hij)
      simpa using h
    have h2 := ideal_eq_of_scheme_sheaf_lem_8 (N[i]'hi) h_step_37134 h_step_19233 h_step_41209 _ h1
    rw [h2]
    congr 1
    rw [Finset.coe_singleton, Set.image_singleton, Set.image_singleton, hc₃ j, h_step_10780]
  · intro i i' hi hi' j h1 h2
    exact h_step_52011 i i' hi hi' j h1 h2
  · have h_step_39019 : Z.ideal ⟨H.subschemeι ⁻¹ᵁ U', h_step_36484⟩
        = Ideal.span (((c'.aux_decl_105 h_step_42273).aux_decl_105 h_step_26049).aux_sym_271 '' (S' : Set (Fin m))) :=
      ((c'.aux_decl_105 h_step_42273).aux_decl_105 h_step_26049).ideal_eq_of_sheaf_finset_lem h_step_36484 Z S' h_step_27442
    have h_step_40329 : Z.ideal ⟨H.subschemeι ⁻¹ᵁ V', of_scheme_sheaf_lem_20 H h_step_19233⟩
        = Ideal.span ((H.subscheme.presheaf.map (homOfLE h_step_24900).op).hom ''
            (((c'.aux_decl_105 h_step_42273).aux_decl_105 h_step_26049).aux_sym_271 '' (S' : Set (Fin m)))) :=
      ideal_eq_of_scheme_sheaf_lem_8 Z h_step_36484 (of_scheme_sheaf_lem_20 H h_step_19233)
        h_step_24900 _ h_step_39019
    rw [h_step_40329, Finset.coe_image, ← Set.image_comp, ← Set.image_comp]
    refine (ideal_eq_lem_63 (S' : Set (Fin m)) _ _ ?_).symm
    intro b hb
    have h1 : (H.subschemeι.appLE V' (H.subschemeι ⁻¹ᵁ V') le_rfl).hom
          (c₃.aux_sym_271 ((ρ b : Fin n)))
        = (H.subscheme.presheaf.map (homOfLE h_step_24900).op).hom
            ((vb b : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))
              * ((c'.aux_decl_105 h_step_42273).aux_decl_105 h_step_26049).aux_sym_271 b) := by
      rw [hc₃ ((ρ b : Fin n)), eq_of_scheme_lem_214 H.subschemeι h_step_41209 h_step_24900, h_step_23058 b,
        h_step_50608 b]
    exact ⟨(H.subscheme.presheaf.map (homOfLE h_step_24900).op).hom
        ((vb b : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))), IsUnit.map _ (vb b).isUnit,
      h1.trans (map_mul _ _ _)⟩

end AuxNs5739

theorem scheme_sheaf_lem_15 :
    ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u})
      (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      (H : P.IdealSheafData) (N : List P.IdealSheafData),
      AuxNs918 p (H :: N) →
      ∀ Z : H.subscheme.IdealSheafData,
        AuxNs3933 (H.subschemeι ≫ p) Z (N.map fun D => D.comap H.subschemeι) →
        AuxNs3933 p (Z.subschemeι ≫ H.subschemeι).ker (H :: N) := by
  intro k _ _ P p _ H N hN Z aux_sym_5944
  exact of_scheme_sheaf_lem_186 p H N Z hN aux_sym_5944
    (of_scheme_sheaf_lem_240 p H N Z hN aux_sym_5944)

end AuxNs6572

end
