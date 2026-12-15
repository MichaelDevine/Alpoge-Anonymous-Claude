module
public import Proofs.SchemesCurves.SchemeSettingDefsSchemesCurves458

@[expose] public section

noncomputable section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry SchemesCurvesNs610

private theorem schemes_curves_eq_lem_3364 {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} {x z : X}
    (hx : x ∈ U) (hz : z ∈ U) (s : Γ(X, U)) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx s) =
      algebraMap (X.presheaf.stalk z) X.functionField (X.presheaf.germ U z hz s) := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField,
    Scheme.algebraMap_germ_eq_germToFunctionField]

variable {k : Type} [Field k] {V : SchemesCurvesNs610 k}

private def SchemesCurvesNs694 (x : V.X) {n : ℕ} (w : Fin n → Ω[V.K⁄k]) (ω : Ω[V.K⁄k]) : Prop :=
  ∃ c : Fin n → V.X.presheaf.stalk x, ω = ∑ i, algebraMap _ V.K (c i) • w i

private theorem SchemesCurvesNs694.mvpoly_poly_eq_lem_20 {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} :
    SchemesCurvesNs694 x w 0 :=
  ⟨0, by simp⟩

private theorem SchemesCurvesNs694.add {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ω₁ ω₂ : Ω[V.K⁄k]}
    (h₁ : SchemesCurvesNs694 x w ω₁) (h₂ : SchemesCurvesNs694 x w ω₂) : SchemesCurvesNs694 x w (ω₁ + ω₂) := by
  obtain ⟨c₁, rfl⟩ := h₁
  obtain ⟨c₂, rfl⟩ := h₂
  exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩

private theorem SchemesCurvesNs694.core_arithmetic_prop_lem_12 {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ω₁ ω₂ : Ω[V.K⁄k]}
    (h₁ : SchemesCurvesNs694 x w ω₁) (h₂ : SchemesCurvesNs694 x w ω₂) : SchemesCurvesNs694 x w (ω₁ - ω₂) := by
  obtain ⟨c₁, rfl⟩ := h₁
  obtain ⟨c₂, rfl⟩ := h₂
  exact ⟨c₁ - c₂, by simp [sub_smul, Finset.sum_sub_distrib]⟩

private theorem SchemesCurvesNs694.smul {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ω : Ω[V.K⁄k]}
    (a : V.X.presheaf.stalk x) (h : SchemesCurvesNs694 x w ω) :
    SchemesCurvesNs694 x w (algebraMap _ V.K a • ω) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨fun i => a * c i, by simp [Finset.smul_sum, mul_smul]⟩

private theorem schemes_curves_prop_lem_1354 {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ι : Type}
    {g : ι → V.K} (hg : ∀ i, SchemesCurvesNs694 x w (KaehlerDifferential.D k V.K (g i)))
    (hreg : ∀ p ∈ Algebra.adjoin k (Set.range g), PolynomialRingsNs314 x p) {p : V.K}
    (hp : p ∈ Algebra.adjoin k (Set.range g)) :
    SchemesCurvesNs694 x w (KaehlerDifferential.D k V.K p) := by
  induction hp using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact hg i
  | algebraMap r =>
    rw [Derivation.map_algebraMap]
    exact SchemesCurvesNs694.mvpoly_poly_eq_lem_20
  | add y z _ _ ihy ihz =>
    rw [map_add]
    exact ihy.add ihz
  | mul y z hy hz ihy ihz =>
    obtain ⟨a, ha⟩ := hreg y hy
    obtain ⟨b, hb⟩ := hreg z hz
    have h := (ihz.smul a).add (ihy.smul b)
    rwa [ha, hb, ← Derivation.leibniz] at h

private theorem schemes_curves_prop_lem_304 {x : V.X} {b : Fin (V.M + 1)} (hxb : x ∈ (V.artin_galois_eq_lem_7100 b).1)
    {n : ℕ} {w : Fin n → Ω[V.K⁄k]}
    (hg : ∀ i, SchemesCurvesNs694 x w (KaehlerDifferential.D k V.K (V.coord i / V.coord b)))
    (a : V.X.presheaf.stalk x) :
    SchemesCurvesNs694 x w (KaehlerDifferential.D k V.K (algebraMap _ V.K a)) := by
  have hU : IsAffineOpen (V.artin_galois_eq_lem_7100 b).1 := (V.artin_galois_eq_lem_7100 b).2
  have hadj : ∀ p ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b),
      PolynomialRingsNs314 x p := fun p hp => (V.prop_fld_1564 b p).2 hp x hxb
  have h_step_hyp_7254 : ∀ r : Γ(V.X, (V.artin_galois_eq_lem_7100 b).1), SchemesCurvesNs694 x w (KaehlerDifferential.D k V.K
      (algebraMap _ V.K (V.X.presheaf.germ _ x hxb r))) := by
    intro r
    refine schemes_curves_prop_lem_1354 hg hadj ((V.prop_fld_1564 b _).1 fun z hz => ?_)
    exact ⟨V.X.presheaf.germ _ z hz r, schemes_curves_eq_lem_3364 hz hxb r⟩
  let : Algebra Γ(V.X, (V.artin_galois_eq_lem_7100 b).1) (V.X.presheaf.stalk x) :=
    (V.X.presheaf.germ _ x hxb).hom.toAlgebra
  have : IsLocalization.AtPrime (V.X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxb⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hxb⟩
  obtain ⟨⟨r, s⟩, hrs⟩ :=
    IsLocalization.mk'_surjective (hU.primeIdealOf ⟨x, hxb⟩).asIdeal.primeCompl a
  dsimp only at hrs
  have hspec := IsLocalization.mk'_spec (V.X.presheaf.stalk x) r s
  rw [hrs, RingHom.algebraMap_toAlgebra] at hspec
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (IsLocalization.map_units (V.X.presheaf.stalk x) s).exists_left_inv
  rw [RingHom.algebraMap_toAlgebra] at core_arithmetic_eq_lem_15176
  have h_step_hyp_146 := congrArg (algebraMap (V.X.presheaf.stalk x) V.K) hspec
  have hv' := congrArg (algebraMap (V.X.presheaf.stalk x) V.K) core_arithmetic_eq_lem_15176
  rw [map_mul] at h_step_hyp_146 hv'
  rw [map_one] at hv'
  have key : KaehlerDifferential.D k V.K (algebraMap _ V.K a) = algebraMap _ V.K v •
      (KaehlerDifferential.D k V.K (algebraMap _ V.K (V.X.presheaf.germ _ x hxb r)) -
        algebraMap _ V.K a • KaehlerDifferential.D k V.K
          (algebraMap _ V.K (V.X.presheaf.germ _ x hxb s))) := by
    rw [← h_step_hyp_146, Derivation.leibniz, add_sub_cancel_left, smul_smul, hv', one_smul]
  rw [key]
  exact ((h_step_hyp_7254 r).core_arithmetic_prop_lem_12 ((h_step_hyp_7254 s).smul a)).smul v

private theorem schemes_curves_eq_of_ideal_closed_lem_14 [NumberField k] (h_step_hyp_37434 : ClosedSumStruct)
    (V : SchemesCurvesNs610 k) (D : V.X.IdealSheafData) (hD : SchemesCurvesNs636 D) (x' : V.X)
    (polynomial_rings_eq_lem_148 : IsClosed ({x'} : Set V.X)) :
    ∃ (U : V.X.affineOpens) (f : Fin V.dim → Γ(V.X, U.1)) (J : Finset (Fin V.dim))
      (W : Set V.X), IsOpen W ∧ x' ∈ W ∧ W ⊆ U.1 ∧ D.ideal U = Ideal.span {∏ i ∈ J, f i} ∧
      ∀ (x : V.X) (hx : x ∈ U.1), x ∈ W → ∀ a : V.X.presheaf.stalk x,
        SchemesCurvesNs694 x (fun i => KaehlerDifferential.D k V.K
          (algebraMap _ V.K (V.X.presheaf.germ U.1 x hx (f i))))
          (KaehlerDifferential.D k V.K (algebraMap _ V.K a)) := by
  obtain ⟨-, U, hy, n, f, J, h_step_hyp_57462, h_step_hyp_40914⟩ := hD x'
  obtain ⟨rfl, hdiff⟩ := h_step_hyp_37434 k V x' polynomial_rings_eq_lem_148 n _ h_step_hyp_57462
  simp only [Fin.cast_eq_self] at hdiff
  obtain ⟨b, hb⟩ := V.prop_fld_1276 x'
  have hreg : ∀ i, ∃ a : V.X.presheaf.stalk x', algebraMap _ V.K a = V.coord i / V.coord b :=
    fun i => (V.mvpoly_poly_eq_lem_1330 b x').1 hb i
  choose a ha using hreg
  choose e he using fun i => hdiff (a i)
  choose O hO s hs using fun i j => V.X.presheaf.exists_germ_eq (e i j)
  refine ⟨U, f, J, U.1 ∩ (V.artin_galois_eq_lem_7100 b).1 ∩ ⋂ i, ⋂ j, (O i j : Set V.X), ?_,
    ⟨⟨hy, hb⟩, Set.mem_iInter₂.2 hO⟩, fun z hz => hz.1.1, h_step_hyp_40914, ?_⟩
  · exact (U.1.isOpen.inter (V.artin_galois_eq_lem_7100 b).1.isOpen).inter
      (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (O i j).isOpen)
  · intro x hxU hx a'
    have h_eq_hyp_5250 : ∀ i j, x ∈ O i j := Set.mem_iInter₂.1 hx.2
    refine schemes_curves_prop_lem_304 hx.1.2 (fun i => ⟨fun j => V.X.presheaf.germ (O i j) x (h_eq_hyp_5250 i j)
      (s i j), ?_⟩) a'
    rw [← ha i, he i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hs i j, schemes_curves_eq_lem_3364 (hO i j) (h_eq_hyp_5250 i j), schemes_curves_eq_lem_3364 hy hxU]

theorem schemes_curves_exists_of_ideal_lem_6 (h_le_hyp_1434 : ClosedStruct2)
    (h_step_hyp_37434 : ClosedSumStruct) {k : Type} [Field k] [NumberField k]
    (V : SchemesCurvesNs610 k) (D : V.X.IdealSheafData) (hD : SchemesCurvesNs636 D) :
    ∃ (t : ℕ) (u : Fin t → V.K), IsIdealSumIdealExistsPred D u := by
  choose U f J W h_eq_hyp_8942 hxW hWU h_step_hyp_40914 hdiff using
    fun p : {x' : V.X // IsClosed ({x'} : Set V.X)} => schemes_curves_eq_of_ideal_closed_lem_14 h_step_hyp_37434 V D hD p.1 p.2
  have hcomp : IsCompact (Set.univ : Set V.X) := by
    have : (Set.univ : Set V.X) = ⋃ b, ((V.artin_galois_eq_lem_7100 b).1 : Set V.X) := by
      ext x
      simpa using V.prop_fld_1276 x
    rw [this]
    exact isCompact_iUnion fun b => (V.artin_galois_eq_lem_7100 b).2.isCompact
  have hcov : (Set.univ : Set V.X) ⊆ ⋃ p, W p := by
    intro x _
    obtain ⟨x', -, hxx', polynomial_rings_eq_lem_148⟩ := h_le_hyp_1434 k V x ⊤ (by simp)
    exact Set.mem_iUnion.2 ⟨⟨x', polynomial_rings_eq_lem_148⟩, hxx'.mem_open (h_eq_hyp_8942 _) (hxW _)⟩
  obtain ⟨T, hT⟩ := hcomp.elim_finite_subcover W h_eq_hyp_8942 hcov
  let F : T × Fin V.dim → V.K := fun q =>
    algebraMap _ V.K (V.X.presheaf.germ (U q.1.1).1 q.1.1.1 (hWU _ (hxW _)) (f q.1.1 q.2))
  refine ⟨Fintype.card (T × Fin V.dim), F ∘ (Fintype.equivFin _).symm, fun x => ?_⟩
  obtain ⟨p, hpT, hxp⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ x))
  refine ⟨fun i => V.X.presheaf.germ (U p).1 x (hWU p hxp) (f p i), J p, U p, hWU p hxp,
    ∏ i ∈ J p, f p i, hdiff p x (hWU p hxp) hxp, h_step_hyp_40914 p, ⟨1, by simp [map_prod]⟩,
    fun i _ => ⟨Fintype.equivFin _ (⟨p, hpT⟩, i), ?_⟩⟩
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  exact schemes_curves_eq_lem_3364 (X := V.X) _ _ _

end Arithmetic2.V.SchemeSetting
