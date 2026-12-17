module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs11
import Proofs.Ideal.IdealRingHomDistLe
import Proofs.Measure.MeasureFilterDistExists3

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs2966
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {c : FinsetStruct h.toExt} {p : aux_sym_360 L}
  (S : AuxNs2966 h c p)

theorem aux_lem_5077 (g : aux_sym_4202 aux_sym_247) (y : h.W.M.F) : S.aux_sym_27 (g • y) = g • S.aux_sym_27 y := by
  apply aux_sym_6440.ext; funext a
  show (S.res.auxDef_6224 (h.W.aux_sym_192 g y)).step a = (S.aux_sym_4719.aux_sym_4638 g (S.res.auxDef_6224 y)).step a
  simp only [aux_sym_5890.auxDef_6224, aux_sym_6440.aux_sym_824, AuxStruct53.aux_sym_4406, aux_sym_3844.AuxStruct247.aux_sym_1662]
  exact S.aux_sym_510 g _

theorem aux_eq_lem_5341 (g : aux_sym_4202 aux_sym_247) (y : h.W.M.F) (hy : (Set.range y.step).Finite) :
    S.aux_sym_195.fld_2693 (h.W.aux_sym_192 g y) = S.aux_sym_2198.aux_decl_812 g (S.aux_sym_195.fld_2693 y) := by
  have h_step_27897 : (Set.range (h.W.aux_sym_192 g y).step).Finite := by
    have e : Set.range (h.W.aux_sym_192 g y).step = (fun U => (h.W.act.hom g).app Unit U) '' Set.range y.step := by
      ext U; simp [h.W.aux_sym_4406]
    rw [e]; exact hy.image _
  have hu := S.aux_sym_195.fld_791 y hy
  have hw := S.aux_sym_195.fld_791 _ h_step_27897
  have h_step_23694 : ∀ (U : h.W.M.Sub Unit) (β : ℝ), S.aux_sym_7739.T.aux_sym_9569 β (S.aux_sym_7739.aux_sym_2528 U) ∈ S.aux_sym_7739.T.C Unit :=
    fun U β => S.aux_sym_7739.T.aux_sym_7336 β _ (S.aux_sym_7739.fld_288 U).1.1
  have key : ∀ β : ℝ, S.aux_sym_7739.T.aux_sym_9569 (-β) (S.aux_sym_7739.aux_sym_2528 ((h.W.aux_sym_192 g y).step β)) =
      S.aux_sym_2198.app g (S.aux_sym_7739.T.aux_sym_9569 (-β) (S.aux_sym_7739.aux_sym_2528 (y.step β))) := by
    intro β
    rw [h.W.aux_sym_4406, ← S.aux_sym_8677 g]
    exact (S.aux_sym_2198.aux_sym_9569 g (-β) _ (S.aux_sym_7739.fld_288 _).1.1).symm
  set u := (S.aux_sym_195.fld_2693 y).pt.1 with h_step_24134
  set w := (S.aux_sym_195.fld_2693 (h.W.aux_sym_192 g y)).pt.1 with h_step_1823
  have aux_sym_3191 : u ∈ S.aux_sym_7739.T.C Unit := S.aux_sym_7739.T.fld_1412 Unit (S.aux_sym_195.fld_2693 y).pt.2
  have aux_sym_10000 : w ∈ S.aux_sym_7739.T.C Unit := S.aux_sym_7739.T.fld_1412 Unit (S.aux_sym_195.fld_2693 (h.W.aux_sym_192 g y)).pt.2
  have h_step_22516 : w ≤ S.aux_sym_2198.app g u := by
    refine hw.2 ?_
    rintro _ ⟨β, rfl⟩
    show S.aux_sym_7739.T.aux_sym_9569 (-β) (S.aux_sym_7739.aux_sym_2528 ((h.W.aux_sym_192 g y).step β)) ≤ _
    rw [key, S.aux_sym_2198.aux_sym_85 g (h_step_23694 _ _) aux_sym_3191]
    exact hu.1 ⟨β, rfl⟩
  have h_step_49570 : S.aux_sym_2198.app g⁻¹ w ∈ S.aux_sym_7739.T.C Unit := S.aux_sym_2198.mem g⁻¹ _ aux_sym_10000
  have h_step_22545 : S.aux_sym_2198.app g u ≤ w := by
    have e := S.aux_sym_2198.aux_eq_lem_249 g aux_sym_10000
    have : u ≤ S.aux_sym_2198.app g⁻¹ w := by
      refine hu.2 ?_
      rintro _ ⟨β, rfl⟩
      show S.aux_sym_7739.T.aux_sym_9569 (-β) (S.aux_sym_7739.aux_sym_2528 (y.step β)) ≤ _
      rw [← S.aux_sym_2198.aux_sym_85 g (h_step_23694 _ _) h_step_49570, e, ← key]
      exact hw.1 ⟨β, rfl⟩
    rw [← e]
    exact (S.aux_sym_2198.aux_sym_85 g aux_sym_3191 h_step_49570).2 this
  exact AuxNs423.ext (Subtype.ext (le_antisymm h_step_22516 h_step_22545))

theorem aux_eq_lem_5725 (g : aux_sym_4202 aux_sym_247) (y : h.W.M.F) (n : S.X) :
    S.aux_sym_195.aux_sym_344 (h.W.aux_sym_192 g y) = S.aux_sym_2198.aux_decl_812 g (S.aux_sym_195.aux_sym_344 y) ∧
      S.aux_sym_195.b (h.W.aux_sym_192 g y) (S.aux_sym_2198.aux_decl_812 g n) = S.aux_sym_195.b y n := by
  refine S.aux_sym_195.aux_sym_7223 (S.aux_sym_2198.aux_decl_812 g) (S.aux_sym_2198.aux_lem_24831 g) (h.W.aux_sym_192 g)
    (h.W.aux_lem_11934 g).continuous (fun ξ y => h.W.eq_of_nnreal_lem_290 g ξ y) (fun y => ?_)
    (fun y hy => aux_eq_lem_5341 S g y hy) y n
  show h.W.aux_sym_192 g (y.aux_sym_366 (-y.aux_sym_181)) = (h.W.aux_sym_192 g y).aux_sym_366 (-(h.W.aux_sym_192 g y).aux_sym_181)
  rw [h.W.aux_eq_lem_2644, h.W.aux_eq_lem_14757]

theorem aux_sym_3378 (g : aux_sym_4202 aux_sym_247) (y : h.W.M.F) : S.aux_sym_344 (g • y) = g • S.aux_sym_344 y :=
  (aux_eq_lem_5725 S g y AuxNs423.o).1

theorem aux_sym_1591 (g : aux_sym_4202 aux_sym_247) (y : h.W.M.F) (n : S.X) : S.b (g • y) (g • n) = S.b y n :=
  (aux_eq_lem_5725 S g y n).2

theorem le_of_nnreal_lem_171 (y z : h.W.M.F) (s : ℝ≥0) :
    S.b y (S.aux_sym_344 (s • z)) ≤ s * aux_sym_6129 (S.aux_sym_27 y).aux_sym_2728 (S.aux_sym_27 z).aux_sym_2728 + 2 * aux_sym_2804 y.aux_sym_2728 :=
  aux_sym_9833.Field.AuxNs281.le_of_nnreal_lem_67 S.res y z s

theorem aux_eq_lem_12094 {Γ : Type} (g : aux_sym_4202 aux_sym_247) {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) : S.aux_sym_7528 (aux_decl_574 g Z) = g • S.aux_sym_7528 Z := by
  show S.aux_sym_27 (aux_sym_9505 h.W (aux_decl_574 g Z)) = g • S.aux_sym_27 (aux_sym_9505 h.W Z)
  rw [← aux_sym_7913 g aux_sym_5944, aux_lem_5077]

theorem _root_.aux_sym_10207.Indep.mono {𝒢 𝒢' : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ γ' : ℝ} (hS : Indep S 𝒢 A ρ γ)
    (h𝒢 : 𝒢' ⊆ 𝒢) (hγ : γ ≤ γ') : Indep S 𝒢' A ρ γ' := by
  have hA : (A : ℝ) * γ ≤ A * γ' := mul_le_mul_of_nonneg_left hγ A.2
  refine ⟨fun y u hm => hS.size y u (h𝒢 hm), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y u hm z hz hap m hm0 h_step_23904
    linarith [hS.sup y u (h𝒢 hm) z hz hap m hm0 h_step_23904]
  · intro y u hm z hz hap o ho hR
    linarith [hS.aux_sym_8686 y u (h𝒢 hm) z hz hap o ho hR]
  · intro y u hm z w hz hw hap
    exact (hS.aux_sym_4038 y u (h𝒢 hm) z w hz hw hap).trans hA
  · intro y u hm z w hz hw hap
    exact (hS.drop y u (h𝒢 hm) z w hz hw hap).trans hA
  · intro y u hm z w hz hw hap
    linarith [hS.sub y u (h𝒢 hm) z w hz hw hap]
  · intro y u hm z w hz hw hap o ho hR
    linarith [hS.strip y u (h𝒢 hm) z w hz hw hap o ho hR]

end aux_sym_10207.AuxNs2966
