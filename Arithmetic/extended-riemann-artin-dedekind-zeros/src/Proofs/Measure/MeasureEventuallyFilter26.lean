module

public import Proofs.Measure.MeasureMatrixTendstoDefs8
public import Proofs.Measure.MeasureMatrixFilterEq5
public import Proofs.Measure.MeasureTendstoEventually17
import Proofs.Topology.EventuallyFilterEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_3844.AuxNs398
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → aux_sym_3844.{u} R}
  {N N' : aux_sym_3844.{u} R}
  (U : AuxNs398 𝒰 M N)
open aux_sym_10020
abbrev aux_decl_25 (x : ∀ i, (M i).F) : N.F := (U.auxDef_7650 Unit).aux_decl_25 x
private def aux_decl_86 (U' : AuxNs398 𝒰 M' N') (φ : ∀ i, (M i).toAuxStruct26.Hom (M' i).toAuxStruct26) (ι : Type)
    [Fintype ι] (A : N.Sub ι) : N'.Sub ι :=
  U'.aux_sym_205 fun i => (φ i).app ι ((U.aux_surjective_lem_46 A).choose i)
private theorem eq_of_eventually_filter_lem_22 (U' : AuxNs398 𝒰 M' N') {φ : ∀ i, (M i).toAuxStruct26.Hom (M' i).toAuxStruct26}
    (h : ∀ᶠ i in (𝒰 : Filter I), AuxNs2400 (φ i)) {ι : Type} [Fintype ι] (S : ∀ i, (M i).Sub ι) :
    U.aux_decl_86 U' φ ι (U.aux_sym_205 S) = U'.aux_sym_205 fun i => (φ i).app ι (S i) :=
  AuxNs5059.eq_of_eventually_filter_lem_18 U U' h (U.aux_surjective_lem_46 _).choose_spec
private def auxDef_10928 (U' : AuxNs398 𝒰 M' N') {φ : ∀ i, (M i).toAuxStruct26.Hom (M' i).toAuxStruct26}
    (h : ∀ᶠ i in (𝒰 : Filter I), AuxNs2400 (φ i)) : N.toAuxStruct26.Hom N'.toAuxStruct26 where
  app ι _ :=
    { toFun := U.aux_decl_86 U' φ ι
      map_sup' := U.aux_surjective_lem_46.forall₂.2 fun S T => by
        simp [← U.aux_sym_7061, U.eq_of_eventually_filter_lem_22 U' h, ← U'.aux_sym_7061, Pi.sup_def]
      map_inf' := U.aux_surjective_lem_46.forall₂.2 fun S T => by
        simp [← U.aux_sym_4040, U.eq_of_eventually_filter_lem_22 U' h, ← U'.aux_sym_4040, Pi.inf_def]
      map_top' := by simp [← U.aux_sym_3237, U.eq_of_eventually_filter_lem_22 U' h, ← U'.aux_sym_3237, Pi.top_def]
      map_bot' := by simp [← U.aux_eq_lem_16212, U.eq_of_eventually_filter_lem_22 U' h, ← U'.aux_eq_lem_16212, Pi.bot_def] }
  aux_sym_2216 t := U.aux_surjective_lem_46.forall.2 fun S => by
    simp [← U.aux_sym_2229, U.eq_of_eventually_filter_lem_22 U' h, ← U'.aux_sym_2229, (φ _).aux_sym_2216]
  matrix_fld_24 t := U.aux_surjective_lem_46.forall.2 fun S => by
    simp [← U.aux_sym_2951, U.eq_of_eventually_filter_lem_22 U' h, ← U'.aux_sym_2951, (φ _).matrix_fld_24]
theorem aux_lem_83 (U' : AuxNs398 𝒰 M' N') (φ : ∀ i, (M i).toAuxStruct26.Hom (M' i).toAuxStruct26)
    (h : ∀ᶠ i in (𝒰 : Filter I), AuxNs2400 (φ i)) : ∃ Φ : N.toAuxStruct26.Hom N'.toAuxStruct26, AuxNs2400 Φ ∧
      ∀ ι [Fintype ι] S, Φ.app ι (U.aux_sym_205 S) = U'.aux_sym_205 fun i => (φ i).app ι (S i) := by
  refine ⟨U.auxDef_10928 U' h, fun ι _ => U.aux_surjective_lem_46.forall.2 fun S => ?_,
    fun _ _ => U.eq_of_eventually_filter_lem_22 U' h⟩
  simpa [auxDef_10928, U.eq_of_eventually_filter_lem_22 U' h, U.aux_sym_3656, U'.aux_sym_3656] using
    aux_eq_lem_694 (h.mono fun i hi => hi ι (S i))
private theorem aux_eq_lem_4727 {G : Type} [Group G] (φ : G → ∀ i, (M i).toAuxStruct26.Hom (M i).toAuxStruct26)
    (hk : ∀ g i, AuxNs2400 (φ g i)) (h1 : ∀ i ι [Fintype ι] A, (φ 1 i).app ι A = A)
    (hm : ∀ g g' i ι [Fintype ι] A, (φ (g * g') i).app ι A = (φ g i).app ι ((φ g' i).app ι A)) :
    ∃ b : AuxStruct247 G N, ∀ g ι [Fintype ι] S,
      (b.hom g).app ι (U.aux_sym_205 S) = U.aux_sym_205 fun i => (φ g i).app ι (S i) := by
  choose Φ h_step_547 hΦ using fun g => U.aux_lem_83 U (φ g) (.of_forall (hk g))
  exact ⟨{ hom := Φ, aux_sym_6360 := h_step_547
           one := fun ι _ => U.aux_surjective_lem_46.forall.2 fun S => by simp [hΦ, h1]
           mul := fun g g' ι _ => U.aux_surjective_lem_46.forall.2 fun S => by simp [hΦ, hm] }, hΦ⟩
theorem aux_lem_23046 {G : I → Type} [∀ i, Group (G i)] (a : ∀ i, AuxStruct247 (G i) (M i)) :
    ∃ b : AuxStruct247 (∀ i, G i) N, ∀ g ι [Fintype ι] S,
      (b.hom g).app ι (U.aux_sym_205 S) = U.aux_sym_205 fun i => ((a i).hom (g i)).app ι (S i) :=
  U.aux_eq_lem_4727 (G := ∀ i, G i) (fun g i => (a i).hom (g i)) (fun g i => (a i).aux_lem_29522 (g i))
    (fun i ι _ A => (a i).one ι A) (fun g g' i ι _ A => (a i).mul (g i) (g' i) ι A)
theorem aux_eq_lem_9003 {G : Type} [Group G] (a : ∀ i, AuxStruct247 G (M i)) : ∃ b : AuxStruct247 G N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.aux_sym_205 S) = U.aux_sym_205 fun i => ((a i).hom g).app ι (S i) :=
  U.aux_eq_lem_4727 (G := G) (fun g i => (a i).hom g) (fun g i => (a i).aux_lem_29522 g)
    (fun i ι _ A => (a i).one ι A) (fun g g' i ι _ A => (a i).mul g g' ι A)
theorem aux_eq_lem_3795 (U' : AuxNs398 𝒰 M' N') (d : ∀ i, AuxStruct334 (M i) (M' i)) : ∃ D : AuxStruct334 N N',
    ∀ ι [Fintype ι] S, D.aux_sym_8744 ι (U.aux_sym_205 S) = U'.aux_sym_205 fun i => (d i).aux_sym_8744 ι (S i) := by
  choose F hF _ using fun ι (_ : Fintype ι) => (U.auxDef_7650 ι).aux_lem_12589 (U'.auxDef_7650 ι)
    (fun i => (d i).aux_sym_8744 ι) 1 (.of_forall fun i => ⟨(d i).aux_sym_8744 ι |>.monotone, fun A B _ => by
      simp [aux_eq_lem_4150, AuxStruct334.aux_sym_6370]⟩)
  simp only [aux_eq_lem_15061] at hF
  refine ⟨⟨F, fun ι _ => U.aux_surjective_lem_46.forall.2 fun S => ?_, fun ι _ => ?_,
    fun t => U.aux_surjective_lem_46.forall.2 fun S => ?_, fun t => U.aux_surjective_lem_46.forall.2 fun S => ?_,
    U.aux_surjective_lem_46.forall.2 fun S => U.aux_surjective_lem_46.forall.2 fun T => ?_⟩, hF⟩
  · simp [hF ι _, U.aux_sym_3656, U'.aux_sym_3656, AuxStruct334.aux_sym_6370]
  · simp [← U.aux_sym_3237, hF, ← U'.aux_sym_3237, Pi.top_def, AuxStruct334.aux_sym_6579]
  · simpa [hF, ← U.aux_sym_2229, ← U'.aux_sym_2229] using U'.aux_lem_19382 fun i => (d i).map_le t (S i)
  · simpa [hF, ← U.aux_sym_2951, ← U'.aux_sym_2951] using U'.aux_lem_19382 fun i => (d i).le_comap t (S i)
  · simp [← U.aux_eq_lem_14950, hF, ← U'.aux_eq_lem_14950, AuxStruct334.aux_sym_8088]
theorem aux_eq_lem_10242 {M₀ : aux_sym_3844.{u} R} (d : ∀ i, AuxStruct334 M₀ (M i)) (ι : Type) [Fintype ι]
    (A : M₀.Sub ι) :
    aux_sym_6360 (U.aux_sym_205 fun i => (d i).aux_sym_8744 ι A) = aux_sym_6360 A := by simp [U.aux_sym_3656, AuxStruct334.aux_sym_6370]
def aux_sym_10573 {M₀ : aux_sym_3844.{u} R} (d : ∀ i, AuxStruct334 M₀ (M i)) : AuxStruct334 M₀ N where
  aux_sym_8744 ι _ := ⟨fun A => U.aux_sym_205 fun i => (d i).aux_sym_8744 ι A,
    fun _ _ h => U.aux_lem_19382 fun i => ((d i).aux_sym_8744 ι).mono h⟩
  aux_sym_6370 := U.aux_eq_lem_10242 d
  aux_sym_6579 ι _ := (congrArg U.aux_sym_205 (funext fun i => (d i).aux_sym_6579 ι)).trans U.aux_sym_3237
  map_le t A := (U.aux_sym_2229 t _).symm.trans_le (U.aux_lem_19382 fun i => (d i).map_le t A)
  le_comap t B := (U.aux_lem_19382 fun i => (d i).le_comap t B).trans_eq (U.aux_sym_2951 t _)
  aux_sym_8088 A B := (congrArg U.aux_sym_205 (funext fun i => (d i).aux_sym_8088 A B)).trans (U.aux_eq_lem_14950 _ _)
theorem aux_eq_lem_4615 {M₀ : aux_sym_3844.{u} R} (d : ∀ i, AuxStruct334 M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.aux_sym_10573 d).aux_sym_8744 ι A = U.aux_sym_205 fun i => (d i).aux_sym_8744 ι A := rfl
theorem aux_lem_33129 {M₀ : aux_sym_3844.{u} R} (d : ∀ i, AuxStruct334 M₀ (M i)) (x : M₀.F) :
    aux_sym_6440.AuxNs2532 𝒰 fun i => (d i).aux_sym_4638 x :=
  aux_sym_6440.AuxNs2532.of_measure_eventually_lem (Filter.Eventually.of_forall fun i => (d i).aux_eq_lem_9047 x)
theorem aux_eq_lem_12887 {M₀ : aux_sym_3844.{u} R} (d : ∀ i, AuxStruct334 M₀ (M i)) (x : M₀.F) :
    (U.aux_sym_10573 d).aux_sym_4638 x = U.aux_decl_25 fun i => (d i).aux_sym_4638 x :=
  (U.auxDef_7650 Unit).aux_eq_lem_3521 _ _ _ _ _ _ (fun _ => (U.aux_eq_lem_15061 _).symm) x
theorem aux_lem_6954 {M₀ : aux_sym_3844.{u} R} (d : ∀ i, AuxStruct334 M₀ (M i)) {G : Type} [Group G] {a₀ : AuxStruct247 G M₀}
    {a : ∀ i, AuxStruct247 G (M i)} (h : ∀ i, (d i).auxDef_12249 a₀ (a i)) {b : AuxStruct247 G N}
    (hb : ∀ g ι [Fintype ι] S,
      (b.hom g).app ι (U.aux_sym_205 S) = U.aux_sym_205 fun i => ((a i).hom g).app ι (S i)) :
    (U.aux_sym_10573 d).auxDef_12249 a₀ b := fun g ι _ A =>
  (congrArg U.aux_sym_205 (funext fun i => h i g ι A)).trans (hb g ι _).symm
def auxDef_219 {M₀ : aux_sym_3844.{u} R} (φ : ∀ i, M₀.toAuxStruct26.Hom (M i).toAuxStruct26) : M₀.toAuxStruct26.Hom N.toAuxStruct26 :=
  U.hom.comp (AuxStruct26.Hom.auxDef_12505 φ)
theorem aux_eq_lem_7885 {M₀ : aux_sym_3844.{u} R} (φ : ∀ i, M₀.toAuxStruct26.Hom (M i).toAuxStruct26) (ι : Type) [Fintype ι]
    (A : M₀.Sub ι) :
    (U.auxDef_219 φ).app ι A = U.aux_sym_205 fun i => (φ i).app ι A := rfl
theorem of_eventually_filter_lem_5 {M₀ : aux_sym_3844.{u} R} {φ : ∀ i, M₀.toAuxStruct26.Hom (M i).toAuxStruct26}
    (h : ∀ᶠ i in (𝒰 : Filter I), AuxNs2400 (φ i)) : AuxNs2400 (U.auxDef_219 φ) := fun ι _ A => by
  rw [aux_eq_lem_7885, U.aux_sym_3656, aux_eq_lem_694 (g := fun _ => aux_sym_6360 A) (h.mono fun i hi => hi ι A), aux_eq_lem_10922]
theorem aux_eq_lem_14121 (U' : AuxNs398 𝒰 M' N') (d : ∀ i, AuxStruct334 (M i) (M' i)) {D : AuxStruct334 N N'}
    (hD : ∀ ι [Fintype ι] S, D.aux_sym_8744 ι (U.aux_sym_205 S) = U'.aux_sym_205 fun i => (d i).aux_sym_8744 ι (S i)) {x : ∀ i, (M i).F}
    (hx : aux_sym_6440.AuxNs2532 𝒰 x) : D.aux_sym_4638 (U.aux_decl_25 x) = U'.aux_decl_25 fun i => (d i).aux_sym_4638 (x i) :=
  (U.auxDef_7650 Unit).aux_eq_lem_5830 (U'.auxDef_7650 Unit) _ _ _ _ _ _ (fun a => by simpa using hD Unit a) hx
theorem aux_eq_lem_13758 {G : Type} [Group G] {b : AuxStruct247 G N} {g : G} {φ : ∀ i, (M i).toAuxStruct26.Hom (M i).toAuxStruct26}
    (h : ∀ i, AuxNs2400 (φ i))
    (hb : ∀ S, (b.hom g).app Unit (U.aux_sym_205 S) = U.aux_sym_205 fun i => (φ i).app Unit (S i))
    {x : ∀ i, (M i).F} (hx : aux_sym_6440.AuxNs2532 𝒰 x) :
    b.aux_sym_4638 g (U.aux_decl_25 x) = U.aux_decl_25 fun i => aux_decl_926 (φ i) (h i Unit) (x i) :=
  (U.auxDef_7650 Unit).aux_eq_lem_5830 (U.auxDef_7650 Unit) _ _ _ _ (b.aux_sym_6360 g Unit) ((b.hom g).app Unit).map_top'
    (fun a => by simpa using hb a) hx
end aux_sym_3844.AuxNs398

end aux_sym_4249
