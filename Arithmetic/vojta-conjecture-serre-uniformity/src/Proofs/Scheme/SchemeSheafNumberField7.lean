module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField4

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry AuxNs4306

private theorem alg_hom_lem_181 {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} {x z : X}
    (hx : x ∈ U) (hz : z ∈ U) (s : Γ(X, U)) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx s) =
      algebraMap (X.presheaf.stalk z) X.functionField (X.presheaf.germ U z hz s) := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField,
    Scheme.algebraMap_germ_eq_germToFunctionField]

variable {k : Type} [Field k] {V : AuxNs4306 k}

private def AuxNs4945 (x : V.X) {n : ℕ} (w : Fin n → Ω[V.K⁄k]) (ω : Ω[V.K⁄k]) : Prop :=
  ∃ c : Fin n → V.X.presheaf.stalk x, ω = ∑ i, algebraMap _ V.K (c i) • w i

private theorem AuxNs4945.aux_sym_256 {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} :
    AuxNs4945 x w 0 :=
  ⟨0, by simp⟩

private theorem AuxNs4945.add {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ω₁ ω₂ : Ω[V.K⁄k]}
    (h₁ : AuxNs4945 x w ω₁) (h₂ : AuxNs4945 x w ω₂) : AuxNs4945 x w (ω₁ + ω₂) := by
  obtain ⟨c₁, rfl⟩ := h₁
  obtain ⟨c₂, rfl⟩ := h₂
  exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩

private theorem AuxNs4945.aux_sym_60 {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ω₁ ω₂ : Ω[V.K⁄k]}
    (h₁ : AuxNs4945 x w ω₁) (h₂ : AuxNs4945 x w ω₂) : AuxNs4945 x w (ω₁ - ω₂) := by
  obtain ⟨c₁, rfl⟩ := h₁
  obtain ⟨c₂, rfl⟩ := h₂
  exact ⟨c₁ - c₂, by simp [sub_smul, Finset.sum_sub_distrib]⟩

private theorem AuxNs4945.smul {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ω : Ω[V.K⁄k]}
    (a : V.X.presheaf.stalk x) (h : AuxNs4945 x w ω) :
    AuxNs4945 x w (algebraMap _ V.K a • ω) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨fun i => a * c i, by simp [Finset.smul_sum, mul_smul]⟩

private theorem kaehler_lem_10 {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ι : Type}
    {g : ι → V.K} (hg : ∀ i, AuxNs4945 x w (KaehlerDifferential.D k V.K (g i)))
    (hreg : ∀ p ∈ Algebra.adjoin k (Set.range g), AuxNs1037 x p) {p : V.K}
    (hp : p ∈ Algebra.adjoin k (Set.range g)) :
    AuxNs4945 x w (KaehlerDifferential.D k V.K p) := by
  induction hp using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact hg i
  | algebraMap r =>
    rw [Derivation.map_algebraMap]
    exact AuxNs4945.aux_sym_256
  | add y z _ _ ihy ihz =>
    rw [map_add]
    exact ihy.add ihz
  | mul y z hy hz ihy ihz =>
    obtain ⟨a, ha⟩ := hreg y hy
    obtain ⟨b, hb⟩ := hreg z hz
    have h := (ihz.smul a).add (ihy.smul b)
    rwa [ha, hb, ← Derivation.leibniz] at h

private theorem kaehler_alg_hom_lem_3 {x : V.X} {b : Fin (V.M + 1)} (hxb : x ∈ (V.aux_sym_7565 b).1)
    {n : ℕ} {w : Fin n → Ω[V.K⁄k]}
    (hg : ∀ i, AuxNs4945 x w (KaehlerDifferential.D k V.K (V.coord i / V.coord b)))
    (a : V.X.presheaf.stalk x) :
    AuxNs4945 x w (KaehlerDifferential.D k V.K (algebraMap _ V.K a)) := by
  have hU : IsAffineOpen (V.aux_sym_7565 b).1 := (V.aux_sym_7565 b).2
  have hadj : ∀ p ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b),
      AuxNs1037 x p := fun p hp => (V.aux_sym_7518 b p).2 hp x hxb
  have h_step_6366 : ∀ r : Γ(V.X, (V.aux_sym_7565 b).1), AuxNs4945 x w (KaehlerDifferential.D k V.K
      (algebraMap _ V.K (V.X.presheaf.germ _ x hxb r))) := by
    intro r
    refine kaehler_lem_10 hg hadj ((V.aux_sym_7518 b _).1 fun z hz => ?_)
    exact ⟨V.X.presheaf.germ _ z hz r, alg_hom_lem_181 hz hxb r⟩
  let : Algebra Γ(V.X, (V.aux_sym_7565 b).1) (V.X.presheaf.stalk x) :=
    (V.X.presheaf.germ _ x hxb).hom.toAlgebra
  have : IsLocalization.AtPrime (V.X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxb⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hxb⟩
  obtain ⟨⟨r, s⟩, hrs⟩ :=
    IsLocalization.mk'_surjective (hU.primeIdealOf ⟨x, hxb⟩).asIdeal.primeCompl a
  dsimp only at hrs
  have hspec := IsLocalization.mk'_spec (V.X.presheaf.stalk x) r s
  rw [hrs, RingHom.algebraMap_toAlgebra] at hspec
  obtain ⟨v, aux_sym_6589⟩ := (IsLocalization.map_units (V.X.presheaf.stalk x) s).exists_left_inv
  rw [RingHom.algebraMap_toAlgebra] at aux_sym_6589
  have h_step_109 := congrArg (algebraMap (V.X.presheaf.stalk x) V.K) hspec
  have hv' := congrArg (algebraMap (V.X.presheaf.stalk x) V.K) aux_sym_6589
  rw [map_mul] at h_step_109 hv'
  rw [map_one] at hv'
  have key : KaehlerDifferential.D k V.K (algebraMap _ V.K a) = algebraMap _ V.K v •
      (KaehlerDifferential.D k V.K (algebraMap _ V.K (V.X.presheaf.germ _ x hxb r)) -
        algebraMap _ V.K a • KaehlerDifferential.D k V.K
          (algebraMap _ V.K (V.X.presheaf.germ _ x hxb s))) := by
    rw [← h_step_109, Derivation.leibniz, add_sub_cancel_left, smul_smul, hv', one_smul]
  rw [key]
  exact ((h_step_6366 r).aux_sym_60 ((h_step_6366 s).smul a)).smul v

private theorem kaehler_ideal_eq_of_sheaf_lem [NumberField k] (h_step_33053 : numberFieldKaehlerAlgHomDef_2)
    (V : AuxNs4306 k) (D : V.X.IdealSheafData) (hD : AuxNs4531 D) (x' : V.X)
    (aux_sym_446 : IsClosed ({x'} : Set V.X)) :
    ∃ (U : V.X.affineOpens) (f : Fin V.dim → Γ(V.X, U.1)) (J : Finset (Fin V.dim))
      (W : Set V.X), IsOpen W ∧ x' ∈ W ∧ W ⊆ U.1 ∧ D.ideal U = Ideal.span {∏ i ∈ J, f i} ∧
      ∀ (x : V.X) (hx : x ∈ U.1), x ∈ W → ∀ a : V.X.presheaf.stalk x,
        AuxNs4945 x (fun i => KaehlerDifferential.D k V.K
          (algebraMap _ V.K (V.X.presheaf.germ U.1 x hx (f i))))
          (KaehlerDifferential.D k V.K (algebraMap _ V.K a)) := by
  obtain ⟨-, U, hy, n, f, J, h_step_50856, h_step_36136⟩ := hD x'
  obtain ⟨rfl, hdiff⟩ := h_step_33053 k V x' aux_sym_446 n _ h_step_50856
  simp only [Fin.cast_eq_self] at hdiff
  obtain ⟨b, hb⟩ := V.fld_1630 x'
  have hreg : ∀ i, ∃ a : V.X.presheaf.stalk x', algebraMap _ V.K a = V.coord i / V.coord b :=
    fun i => (V.aux_sym_5640 b x').1 hb i
  choose a ha using hreg
  choose e he using fun i => hdiff (a i)
  choose O hO s hs using fun i j => V.X.presheaf.exists_germ_eq (e i j)
  refine ⟨U, f, J, U.1 ∩ (V.aux_sym_7565 b).1 ∩ ⋂ i, ⋂ j, (O i j : Set V.X), ?_,
    ⟨⟨hy, hb⟩, Set.mem_iInter₂.2 hO⟩, fun z hz => hz.1.1, h_step_36136, ?_⟩
  · exact (U.1.isOpen.inter (V.aux_sym_7565 b).1.isOpen).inter
      (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (O i j).isOpen)
  · intro x hxU hx a'
    have h_step_30374 : ∀ i j, x ∈ O i j := Set.mem_iInter₂.1 hx.2
    refine kaehler_alg_hom_lem_3 hx.1.2 (fun i => ⟨fun j => V.X.presheaf.germ (O i j) x (h_step_30374 i j)
      (s i j), ?_⟩) a'
    rw [← ha i, he i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hs i j, alg_hom_lem_181 (hO i j) (h_step_30374 i j), alg_hom_lem_181 hy hxU]

theorem exists_of_sheaf_number_field_lem (h_step_5293 : auxDef_5427)
    (h_step_33053 : numberFieldKaehlerAlgHomDef_2) {k : Type} [Field k] [NumberField k]
    (V : AuxNs4306 k) (D : V.X.IdealSheafData) (hD : AuxNs4531 D) :
    ∃ (t : ℕ) (u : Fin t → V.K), sheafKaehlerIdealDef D u := by
  choose U f J W h_step_51250 hxW hWU h_step_36136 hdiff using
    fun p : {x' : V.X // IsClosed ({x'} : Set V.X)} => kaehler_ideal_eq_of_sheaf_lem h_step_33053 V D hD p.1 p.2
  have hcomp : IsCompact (Set.univ : Set V.X) := by
    have : (Set.univ : Set V.X) = ⋃ b, ((V.aux_sym_7565 b).1 : Set V.X) := by
      ext x
      simpa using V.fld_1630 x
    rw [this]
    exact isCompact_iUnion fun b => (V.aux_sym_7565 b).2.isCompact
  have hcov : (Set.univ : Set V.X) ⊆ ⋃ p, W p := by
    intro x _
    obtain ⟨x', -, hxx', aux_sym_446⟩ := h_step_5293 k V x ⊤ (by simp)
    exact Set.mem_iUnion.2 ⟨⟨x', aux_sym_446⟩, hxx'.mem_open (h_step_51250 _) (hxW _)⟩
  obtain ⟨T, hT⟩ := hcomp.elim_finite_subcover W h_step_51250 hcov
  let F : T × Fin V.dim → V.K := fun q =>
    algebraMap _ V.K (V.X.presheaf.germ (U q.1.1).1 q.1.1.1 (hWU _ (hxW _)) (f q.1.1 q.2))
  refine ⟨Fintype.card (T × Fin V.dim), F ∘ (Fintype.equivFin _).symm, fun x => ?_⟩
  obtain ⟨p, hpT, hxp⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ x))
  refine ⟨fun i => V.X.presheaf.germ (U p).1 x (hWU p hxp) (f p i), J p, U p, hWU p hxp,
    ∏ i ∈ J p, f p i, hdiff p x (hWU p hxp) hxp, h_step_36136 p, ⟨1, by simp [map_prod]⟩,
    fun i _ => ⟨Fintype.equivFin _ (⟨p, hpT⟩, i), ?_⟩⟩
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  exact alg_hom_lem_181 (X := V.X) _ _ _

end aux_sym_5167.V.aux_sym_956
