import Proofs.General.AuxLemmas610
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom6
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq29

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.AuxNs376.AuxNs1648

section Spread

variable {σ τ : Type} (ι : τ → σ)

def aux_sym_10485 {L : Type} [Zero L] (y : τ → L) : σ → L := Function.extend ι y 0

def mvpolyAevalDef_3 {R : Type} [CommRing R] (P : MvPolynomial σ R) : MvPolynomial τ R :=
  aeval (aux_sym_10485 ι X) P

variable {ι}

theorem aux_eq_lem_1098 {L : Type} [Zero L] (hι : Function.Injective ι) (y : τ → L) (j : τ) :
    aux_sym_10485 ι y (ι j) = y j :=
  hι.extend_apply y 0 j

theorem aux_eq_zero_lem_1635 {L : Type} [Zero L] (y : τ → L) {i : σ}
    (hi : i ∉ Set.range ι) :
    aux_sym_10485 ι y i = 0 := by
  rw [aux_sym_10485, Function.extend_apply' _ _ _ hi, Pi.zero_apply]

theorem aux_eq_lem_2249 {L : Type} [Zero L] (hι : Function.Injective ι) (x : σ → L)
    (hx : ∀ i ∉ Set.range ι, x i = 0) : aux_sym_10485 ι (x ∘ ι) = x := by
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hi
    exact aux_eq_lem_1098 hι _ j
  · rw [aux_eq_zero_lem_1635 _ hi, hx i hi]

theorem aux_eq_lem_2557 {L : Type} [MulZeroClass L] (hι : Function.Injective ι) (c : L)
    (y : τ → L) :
    aux_sym_10485 ι (c • y) = c • aux_sym_10485 ι y := by
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hi
    simp only [Pi.smul_apply, aux_eq_lem_1098 hι]
  · simp only [Pi.smul_apply, aux_eq_zero_lem_1635 _ hi, smul_zero]

theorem aux_injective_lem_251 {L : Type} [Zero L] (hι : Function.Injective ι) :
    Function.Injective (aux_sym_10485 (L := L) ι) := by
  intro y y' h
  funext j
  rw [← aux_eq_lem_1098 hι y j, ← aux_eq_lem_1098 hι y' j, h]

theorem aeval_eq_of_mvpoly_lem_195 {R L : Type} [CommRing R] [CommRing L] [Algebra R L]
    (hι : Function.Injective ι) (y : τ → L) (P : MvPolynomial σ R) :
    aeval y (mvpolyAevalDef_3 ι P) = aeval (aux_sym_10485 ι y) P := by
  change aeval y (bind₁ (aux_sym_10485 ι X) P) = _
  rw [aeval_bind₁]
  congr 2
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hi
    rw [aux_eq_lem_1098 hι, aux_eq_lem_1098 hι, aeval_X]
  · rw [aux_eq_zero_lem_1635 _ hi, aux_eq_zero_lem_1635 _ hi, map_zero]

theorem of_mvpoly_lem_278 {R : Type} [CommRing R] (hι : Function.Injective ι)
    {P : MvPolynomial σ R} {e : ℕ} (hP : P.IsHomogeneous e) :
    (mvpolyAevalDef_3 ι P).IsHomogeneous e := by
  have h := hP.aeval (aux_sym_10485 ι X) (n := 1) fun i => by
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      rw [aux_eq_lem_1098 hι]
      exact isHomogeneous_X R j
    · rw [aux_eq_zero_lem_1635 _ hi]
      exact isHomogeneous_zero _ _ _
  simpa [mvpolyAevalDef_3] using h

theorem eq_of_mvpoly_lem_219 {R : Type} [CommRing R] (hι : Function.Injective ι)
    (G : MvPolynomial τ R) :
    mvpolyAevalDef_3 ι (rename ι G) = G := by
  rw [mvpolyAevalDef_3, aeval_rename]
  have : (aux_sym_10485 ι X ∘ ι : τ → MvPolynomial τ R) = X := funext fun j => aux_eq_lem_1098 hι _ j
  rw [this, aeval_X_left_apply]

end Spread

section Model

variable {F : Type} [Field F] (V : ProjVarietyInternal F)

theorem aux_iff_lem_625 (i : Fin (V.M + 1)) : V.aux_sym_271 i = 0 ↔ X i ∈ V.ideal := by
  rw [ProjVarietyInternal.aux_sym_271, map_eq_zero_iff _ (IsFractionRing.injective _ _),
    Ideal.Quotient.eq_zero_iff_mem]

theorem aeval_eq_lem_44 (P : MvPolynomial (Fin (V.M + 1)) F) :
    aeval V.aux_sym_271 P = algebraMap _ V.mvpolyLocalizationDef_2 (Ideal.Quotient.mk V.ideal P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, IsScalarTower.algebraMap_apply F (MvPolynomial (Fin (V.M + 1)) F ⧸ V.ideal)
      V.mvpolyLocalizationDef_2]
    rfl
  | add p q hp hq => rw [map_add, hp, hq, map_add, map_add]
  | mul_X p i hp => rw [map_mul, hp, aeval_X, ProjVarietyInternal.aux_sym_271, map_mul, map_mul]

theorem aeval_iff_of_mvpoly_lem_14 (P : MvPolynomial (Fin (V.M + 1)) F) :
    aeval V.aux_sym_271 P = 0 ↔ P ∈ V.ideal := by
  rw [aeval_eq_lem_44, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

variable {m : ℕ} {ι : Fin (m + 1) → Fin (V.M + 1)}

variable (ι) in
def aux_sym_177 : Fin (V.M + 1) → V.mvpolyLocalizationDef_2 := fun i => V.aux_sym_271 i / V.aux_sym_271 (ι 0)

variable (hS : ∀ i, X i ∉ V.ideal ↔ i ∈ Set.range ι)
include hS

theorem aux_ne_zero_lem_803 (j : Fin (m + 1)) : V.aux_sym_271 (ι j) ≠ 0 := fun h =>
  (hS (ι j)).2 ⟨j, rfl⟩ ((aux_iff_lem_625 V _).1 h)

theorem aux_eq_zero_lem_1727 {i : Fin (V.M + 1)} (hi : i ∉ Set.range ι) : V.aux_sym_271 i = 0 :=
  (aux_iff_lem_625 V i).2 (not_not.1 fun h => hi ((hS i).1 h))

theorem aeval_iff_of_mvpoly_lem_9 {P : MvPolynomial (Fin (V.M + 1)) F} {e : ℕ}
    (hP : P.IsHomogeneous e) :
    aeval (aux_sym_177 V ι) P = 0 ↔ P ∈ V.ideal := by
  have hr : aux_sym_177 V ι = (V.aux_sym_271 (ι 0))⁻¹ • V.aux_sym_271 := funext fun i => by
    simp [aux_sym_177, div_eq_inv_mul]
  rw [hr, IntermediateFieldMvpolyNs64.aeval_eq_of_mvpoly_lem_114 hP, mul_eq_zero, aeval_iff_of_mvpoly_lem_14]
  simp [aux_ne_zero_lem_803 V hS 0]

def intermediateFieldDef_5 : Fin (m + 1) → V.auxDef_212 := fun j =>
  ⟨aux_sym_177 V ι (ι j),
    IntermediateField.subset_adjoin F _ ⟨ι j, ι 0, (hS (ι 0)).2 ⟨0, rfl⟩, rfl⟩⟩

theorem aux_eq_lem_12132 (j : Fin (m + 1)) : (intermediateFieldDef_5 V hS j : V.mvpolyLocalizationDef_2) = aux_sym_177 V ι (ι j) := rfl

theorem intermediate_field_eq_lem_31 : IntermediateField.adjoin F (Set.range (intermediateFieldDef_5 V hS)) = ⊤ := by
  set A := IntermediateField.adjoin F (Set.range (intermediateFieldDef_5 V hS)) with hA
  have hle : V.auxDef_212 ≤ A.map V.auxDef_212.val := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨i, j, hj, rfl⟩
    obtain ⟨b, rfl⟩ := (hS j).1 hj
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hi
      refine (IntermediateField.mem_map _).2 ⟨intermediateFieldDef_5 V hS a / intermediateFieldDef_5 V hS b,
        A.div_mem (IntermediateField.subset_adjoin F _ ⟨a, rfl⟩)
          (IntermediateField.subset_adjoin F _ ⟨b, rfl⟩), ?_⟩
      have h0 := aux_ne_zero_lem_803 V hS 0
      have hb := aux_ne_zero_lem_803 V hS b
      rw [map_div₀]
      change aux_sym_177 V ι (ι a) / aux_sym_177 V ι (ι b) = _
      simp only [aux_sym_177]
      field_simp
    · rw [aux_eq_zero_lem_1727 V hS hi, zero_div]
      exact zero_mem _
  rw [eq_top_iff]
  intro y _
  obtain ⟨y', hy', h_step_17688⟩ := (IntermediateField.mem_map _).1 (hle y.2)
  rwa [show y' = y from Subtype.ext h_step_17688] at hy'

abbrev aux_decl_200 : AuxNs400 F V.auxDef_212 where
  M := m
  x := intermediateFieldDef_5 V hS
  x_zero := by
    apply Subtype.ext
    rw [aux_eq_lem_12132]
    simp [aux_sym_177, aux_ne_zero_lem_803 V hS 0]
  x_ne b h := by
    have h' := congrArg Subtype.val h
    rw [aux_eq_lem_12132, ZeroMemClass.coe_zero] at h'
    exact div_ne_zero (aux_ne_zero_lem_803 V hS b) (aux_ne_zero_lem_803 V hS 0) h'
  intermediate_field_fld_3 := intermediate_field_eq_lem_31 V hS

theorem aeval_of_mvpoly_lem_71 (hι : Function.Injective ι) (P : MvPolynomial (Fin (V.M + 1)) F) :
    ((aeval (aux_decl_200 V hS).x (mvpolyAevalDef_3 ι P) : V.auxDef_212) : V.mvpolyLocalizationDef_2) =
      aeval (aux_sym_177 V ι) P := by
  have h := congrArg (fun f => f (mvpolyAevalDef_3 ι P))
    (MvPolynomial.comp_aeval (f := (aux_decl_200 V hS).x) V.auxDef_212.val)
  simp only [AlgHom.comp_apply] at h
  refine h.trans ?_
  change aeval (aux_sym_177 V ι ∘ ι) (mvpolyAevalDef_3 ι P) = _
  rw [aeval_eq_of_mvpoly_lem_195 hι, aux_eq_lem_2249 hι]
  intro i hi
  simp [aux_sym_177, aux_eq_zero_lem_1727 V hS hi]

theorem aeval_iff_of_mvpoly_lem_16 (hι : Function.Injective ι)
    {P : MvPolynomial (Fin (V.M + 1)) F} {e : ℕ} (hP : P.IsHomogeneous e) :
    aeval (aux_decl_200 V hS).x (mvpolyAevalDef_3 ι P) = 0 ↔ P ∈ V.ideal := by
  rw [← aeval_iff_of_mvpoly_lem_9 V hS hP, ← aeval_of_mvpoly_lem_71 V hS hι P]
  simp

theorem aeval_iff_of_mvpoly_lem_25 (hι : Function.Injective ι) {G : MvPolynomial (Fin (m + 1)) F}
    {e : ℕ}
    (hG : G.IsHomogeneous e) : aeval (aux_decl_200 V hS).x G = 0 ↔ rename ι G ∈ V.ideal := by
  rw [← aeval_iff_of_mvpoly_lem_16 V hS hι hG.rename_isHomogeneous,
    eq_of_mvpoly_lem_219 hι]

variable {L : Type} [Field L] [Algebra F L]

omit hS in
theorem of_mvpoly_aeval_lem_2 {x : Fin (V.M + 1) → L} (hx : x ≠ 0)
    (h : ∀ (P : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), P.IsHomogeneous e → P ∈ V.ideal →
      aeval x P = 0) : V.aux_decl_954 x := by
  refine ⟨hx, fun p hp => ?_⟩
  rw [← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_eq_zero fun i _ =>
    h _ i (homogeneousComponent_isHomogeneous i p) (V.homogeneous p hp i)

theorem aux_eq_zero_lem_335 {x : Fin (V.M + 1) → L} (hx : V.aux_decl_954 x) {i : Fin (V.M + 1)}
    (hi : i ∉ Set.range ι) : x i = 0 := by
  have h := hx.2 (X i) (not_not.1 fun h => hi ((hS i).1 h))
  rwa [aeval_X] at h

theorem aux_lem_17116 (hι : Function.Injective ι) {y : Fin (m + 1) → L}
    (hy : AuxNs5216.auxDef_6025 (aux_decl_200 V hS) y) : V.aux_decl_954 (aux_sym_10485 ι y) := by
  refine of_mvpoly_aeval_lem_2 V (fun h => hy.1 ?_) fun P e hP h_step_50880 => ?_
  · funext j
    rw [← aux_eq_lem_1098 hι y j, h]
    rfl
  · rw [← aeval_eq_of_mvpoly_lem_195 hι]
    exact hy.2 _ e (of_mvpoly_lem_278 hι hP)
      ((aeval_iff_of_mvpoly_lem_16 V hS hι hP).2 h_step_50880)

theorem aux_eq_lem_3239 (hι : Function.Injective ι) {x : Fin (V.M + 1) → L}
    (hx : V.aux_decl_954 x) :
    aux_sym_10485 ι (x ∘ ι) = x :=
  aux_eq_lem_2249 hι x fun _ hi => aux_eq_zero_lem_335 V hS hx hi

theorem aux_lem_5009 (hι : Function.Injective ι) {x : Fin (V.M + 1) → L} (hx : V.aux_decl_954 x) :
    AuxNs5216.auxDef_6025 (aux_decl_200 V hS) (x ∘ ι) := by
  refine ⟨fun h => hx.1 ?_, fun G e hG h_step_48548 => ?_⟩
  · rw [← aux_eq_lem_3239 V hS hι hx, h]
    funext i
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      exact aux_eq_lem_1098 hι _ j
    · exact aux_eq_zero_lem_1635 _ hi
  · rw [← aeval_rename]
    exact hx.2 _ ((aeval_iff_of_mvpoly_lem_25 V hS hι hG).1 h_step_48548)

end Model

end aux_sym_5167.AuxNs5459.AuxNs376.AuxNs1648
