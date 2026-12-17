module

public import Proofs.Measure.MeasureMatrixTendstoDefs5
public import Proofs.Measure.MeasureMatrixFilterEq
public import Proofs.Measure.MeasureTendstoEventually6
import Proofs.Topology.EventuallyFilterLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_3844.AuxNs398
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → aux_sym_3844.{u} R} {N N' : aux_sym_3844.{u} R}
  (U : AuxNs398 𝒰 M N)
open aux_sym_10020
abbrev aux_decl_25 (x : ∀ i, (M i).F) : N.F := (U.auxDef_7650 Unit).aux_decl_25 x
theorem aux_lem_83 (U' : AuxNs398 𝒰 M' N') (φ : ∀ i, (M i).toAuxStruct26.Hom (M' i).toAuxStruct26)
    (h : ∀ᶠ i in (𝒰 : Filter I), AuxNs2400 (φ i)) : ∃ Φ : N.toAuxStruct26.Hom N'.toAuxStruct26, AuxNs2400 Φ ∧
      ∀ ι [Fintype ι] S, Φ.app ι (U.aux_sym_205 S) = U'.aux_sym_205 fun i => (φ i).app ι (S i) := by
  obtain ⟨π, hπ⟩ := AuxStruct26.Hom.aux_eq_lem_4409 φ
  have h_step_12195 : ∀ ι [Fintype ι] S, (U'.hom.comp π).app ι (AuxStruct26.submoduleLinearMapComapDef_3 S) = U'.aux_sym_205 fun i => (φ i).app ι (S i) :=
    fun ι _ S => congrArg _ (hπ ι S)
  obtain ⟨Φ, hΦ⟩ := U.hom.aux_sym_188 (U'.hom.comp π) U.surj fun ι _ A B e => by
    obtain ⟨S, rfl⟩ := AuxStruct26.aux_bijective_lem_43.2 A
    obtain ⟨T, rfl⟩ := AuxStruct26.aux_bijective_lem_43.2 B
    rw [h_step_12195, h_step_12195, AuxNs5059.eq_of_eventually_filter_lem_18 U U' h e]
  have aux_sym_7704 : ∀ ι [Fintype ι] S, Φ.app ι (U.aux_sym_205 S) = U'.aux_sym_205 fun i => (φ i).app ι (S i) :=
    fun ι _ S => (hΦ ι _).trans (h_step_12195 ι S)
  refine ⟨Φ, fun ι _ A => ?_, aux_sym_7704⟩
  obtain ⟨S, rfl⟩ := U.aux_surjective_lem_46 A
  rw [aux_sym_7704, U'.aux_sym_3656, U.aux_sym_3656]
  exact aux_eq_lem_694 (h.mono fun i hi => hi ι (S i))
theorem aux_lem_23046 {G : I → Type} [∀ i, Group (G i)] (a : ∀ i, AuxStruct247 (G i) (M i)) : ∃ b : AuxStruct247 (∀ i, G i) N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.aux_sym_205 S) = U.aux_sym_205 fun i => ((a i).hom (g i)).app ι (S i) := by
  choose Φ aux_sym_10934 hΦ using fun g : ∀ i, G i =>
    U.aux_lem_83 U (fun i => (a i).hom (g i)) (.of_forall fun i => (a i).aux_lem_29522 (g i))
  refine ⟨⟨⟨Φ, fun ι _ A => ?_, fun g h ι _ A => ?_⟩, aux_sym_10934⟩, hΦ⟩ <;> obtain ⟨S, rfl⟩ := U.aux_surjective_lem_46 A
  · simp only [hΦ, Pi.one_apply, AuxStruct26.AuxStruct247.one]
  · simp only [hΦ, Pi.mul_apply, AuxStruct26.AuxStruct247.mul]
theorem aux_eq_lem_9003 {G : Type} [Group G] (a : ∀ i, AuxStruct247 G (M i)) : ∃ b : AuxStruct247 G N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.aux_sym_205 S) = U.aux_sym_205 fun i => ((a i).hom g).app ι (S i) :=
  let ⟨b, hb⟩ := U.aux_lem_23046 a
  ⟨b.aux_sym_254 (Pi.constMonoidHom I G), fun g => hb fun _ => g⟩
theorem aux_eq_lem_3795 (U' : AuxNs398 𝒰 M' N') (d : ∀ i, AuxStruct334 (M i) (M' i)) : ∃ D : AuxStruct334 N N',
    ∀ ι [Fintype ι] S, D.aux_sym_8744 ι (U.aux_sym_205 S) = U'.aux_sym_205 fun i => (d i).aux_sym_8744 ι (S i) := by
  have pass : ∀ ι [Fintype ι], ∃ F : N.Sub ι →o N'.Sub ι, ∀ S, F (U.aux_sym_205 S) = U'.aux_sym_205 fun i => (d i).aux_sym_8744 ι (S i) :=
    fun ι _ => ((U.auxDef_7650 ι).aux_lem_12589 (U'.auxDef_7650 ι) (fun i => (d i).aux_sym_8744 ι) 1 (.of_forall fun i =>
      ⟨((d i).aux_sym_8744 ι).mono, fun a b _ => by simp only [aux_eq_lem_4150, AuxStruct334.aux_sym_6370, one_mul, le_refl]⟩)).imp fun _ => And.left
  choose F hF using pass
  refine ⟨⟨F, fun ι _ A => ?_, fun ι _ => ?_, fun t A => ?_, fun t A => ?_, fun A B => ?_⟩, hF⟩
  · obtain ⟨S, rfl⟩ := U.aux_surjective_lem_46 A
    simp only [hF, aux_sym_3656, AuxStruct334.aux_sym_6370]
  · rw [← U.aux_sym_3237, hF, ← U'.aux_sym_3237]
    exact congrArg _ (funext fun i => (d i).aux_sym_6579 ι)
  · obtain ⟨S, rfl⟩ := U.aux_surjective_lem_46 A
    rw [← aux_sym_2229, hF, hF, ← aux_sym_2229]
    exact U'.aux_lem_19382 fun i => (d i).map_le t (S i)
  · obtain ⟨S, rfl⟩ := U.aux_surjective_lem_46 A
    rw [← aux_sym_2951, hF, hF, ← aux_sym_2951]
    exact U'.aux_lem_19382 fun i => (d i).le_comap t (S i)
  · obtain ⟨S, rfl⟩ := U.aux_surjective_lem_46 A
    obtain ⟨T, rfl⟩ := U.aux_surjective_lem_46 B
    simp only [← aux_eq_lem_14950, hF, AuxStruct334.aux_sym_8088]
theorem aux_eq_lem_10242 {M₀ : aux_sym_3844.{u} R} (d : ∀ i, AuxStruct334 M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    aux_sym_6360 (U.aux_sym_205 fun i => (d i).aux_sym_8744 ι A) = aux_sym_6360 A := by simp only [U.aux_sym_3656, AuxStruct334.aux_sym_6370, aux_eq_lem_10922]
def aux_sym_10573 {M₀ : aux_sym_3844.{u} R} (d : ∀ i, AuxStruct334 M₀ (M i)) : AuxStruct334 M₀ N where
  aux_sym_8744 ι _ := ⟨fun A => U.aux_sym_205 fun i => (d i).aux_sym_8744 ι A, fun _ _ h => U.aux_lem_19382 fun i => ((d i).aux_sym_8744 ι).mono h⟩
  aux_sym_6370 := U.aux_eq_lem_10242 d
  aux_sym_6579 ι _ := (congrArg U.aux_sym_205 (funext fun i => (d i).aux_sym_6579 ι)).trans U.aux_sym_3237
  map_le t A := (U.aux_sym_2229 t _).ge.trans (U.aux_lem_19382 fun i => (d i).map_le t A)
  le_comap t B := (U.aux_lem_19382 fun i => (d i).le_comap t B).trans (U.aux_sym_2951 t _).le
  aux_sym_8088 A B := (congrArg U.aux_sym_205 (funext fun i => (d i).aux_sym_8088 A B)).trans (U.aux_eq_lem_14950 _ _)
theorem aux_eq_lem_4615 {M₀ : aux_sym_3844.{u} R} (d : ∀ i, AuxStruct334 M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.aux_sym_10573 d).aux_sym_8744 ι A = U.aux_sym_205 fun i => (d i).aux_sym_8744 ι A := rfl
theorem aux_lem_33129 {M₀ : aux_sym_3844.{u} R} (d : ∀ i, AuxStruct334 M₀ (M i)) (x : M₀.F) : aux_sym_6440.AuxNs2532 𝒰 fun i => (d i).aux_sym_4638 x :=
  .of_measure_eventually_lem (.of_forall fun i => (d i).aux_eq_lem_9047 x)
theorem aux_eq_lem_12887 {M₀ : aux_sym_3844.{u} R} (d : ∀ i, AuxStruct334 M₀ (M i)) (x : M₀.F) :
    (U.aux_sym_10573 d).aux_sym_4638 x = U.aux_decl_25 fun i => (d i).aux_sym_4638 x :=
  (U.auxDef_7650 Unit).aux_eq_lem_3521 (fun i => (d i).aux_sym_8744 Unit) _ _ _ _ _ (fun _ => rfl) x
theorem aux_lem_6954 {M₀ : aux_sym_3844.{u} R} (d : ∀ i, AuxStruct334 M₀ (M i)) {G : Type} [Group G] {a₀ : AuxStruct247 G M₀}
    {a : ∀ i, AuxStruct247 G (M i)} (h : ∀ i, (d i).auxDef_12249 a₀ (a i)) {b : AuxStruct247 G N}
    (hb : ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.aux_sym_205 S) = U.aux_sym_205 fun i => ((a i).hom g).app ι (S i)) :
    (U.aux_sym_10573 d).auxDef_12249 a₀ b := fun g ι _ A => by
  rw [aux_eq_lem_4615, aux_eq_lem_4615, hb]; exact congrArg U.aux_sym_205 (funext fun i => h i g ι A)
def auxDef_219 {M₀ : aux_sym_3844.{u} R} (φ : ∀ i, M₀.toAuxStruct26.Hom (M i).toAuxStruct26) : M₀.toAuxStruct26.Hom N.toAuxStruct26 := U.hom.comp (AuxStruct26.Hom.auxDef_12505 φ)
theorem aux_eq_lem_7885 {M₀ : aux_sym_3844.{u} R} (φ : ∀ i, M₀.toAuxStruct26.Hom (M i).toAuxStruct26) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.auxDef_219 φ).app ι A = U.aux_sym_205 fun i => (φ i).app ι A := rfl
theorem of_eventually_filter_lem_5 {M₀ : aux_sym_3844.{u} R} {φ : ∀ i, M₀.toAuxStruct26.Hom (M i).toAuxStruct26}
    (h : ∀ᶠ i in (𝒰 : Filter I), AuxNs2400 (φ i)) : AuxNs2400 (U.auxDef_219 φ) := fun ι _ A => by
  rw [aux_eq_lem_7885, aux_sym_3656, aux_eq_lem_694 (g := fun _ => aux_sym_6360 A) (h.mono fun _ e => e ι A), aux_eq_lem_10922]
theorem aux_eq_lem_14121 (U' : AuxNs398 𝒰 M' N') (d : ∀ i, AuxStruct334 (M i) (M' i)) {D : AuxStruct334 N N'}
    (hD : ∀ ι [Fintype ι] S, D.aux_sym_8744 ι (U.aux_sym_205 S) = U'.aux_sym_205 fun i => (d i).aux_sym_8744 ι (S i)) {x : ∀ i, (M i).F}
    (hx : aux_sym_6440.AuxNs2532 𝒰 x) : D.aux_sym_4638 (U.aux_decl_25 x) = U'.aux_decl_25 fun i => (d i).aux_sym_4638 (x i) :=
  (U.auxDef_7650 Unit).aux_eq_lem_5830 (U'.auxDef_7650 Unit) (fun i => (d i).aux_sym_8744 Unit) _ _ _ _ _ (hD Unit) hx
theorem aux_eq_lem_13758 {G : Type} [Group G] {b : AuxStruct247 G N} {g : G} {φ : ∀ i, (M i).toAuxStruct26.Hom (M i).toAuxStruct26}
    (h : ∀ i, AuxNs2400 (φ i)) (hb : ∀ S, (b.hom g).app Unit (U.aux_sym_205 S) = U.aux_sym_205 fun i => (φ i).app Unit (S i))
    {x : ∀ i, (M i).F} (hx : aux_sym_6440.AuxNs2532 𝒰 x) : b.aux_sym_4638 g (U.aux_decl_25 x) = U.aux_decl_25 fun i => aux_decl_926 (φ i) (h i Unit) (x i) :=
  (U.auxDef_7650 Unit).aux_eq_lem_5830 (U.auxDef_7650 Unit) _ (fun i => h i Unit) (fun i => (φ i).aux_eq_lem_15408) _ (b.aux_sym_6360 g Unit)
    (b.hom g).aux_eq_lem_15408 hb hx
end aux_sym_3844.AuxNs398

end aux_sym_4249
