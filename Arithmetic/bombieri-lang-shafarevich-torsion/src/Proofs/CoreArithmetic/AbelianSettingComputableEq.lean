import Proofs.CoreArithmetic.CoreArithmeticNs1384ComputableExists32
import Proofs.SchemesCurves.CoreArithmeticNs1384WellDefined
import Proofs.CoreArithmetic.CoreArithmeticNs1384CoreArithmeticEq
import Proofs.SchemesCurves.AbelianSettingAlgebraic2
import Proofs.CoreArithmetic.CoreArithmeticNs1526CoreArithmeticExistsPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1526MatrixSumExists
import Proofs.CoreArithmetic.CoreArithmeticNs2522PrimeEq264

namespace AbelianSetting

open CategoryTheory NumberField Module CoreArithmeticNs2522 CoreArithmeticNs1526
open CoreArithmeticNs1384 (artinGaloisDef_944)

def IsComputableEqPred : Prop := CMFieldProperties ∧ ∀ e C, (WittSubspaceNs424.PolynomialRingsNs780 e C → PolynomialRingsNs100 (coreArithmeticDef_1784 e C) ∧
  Torsion2 (torsionBound e C) ∧ Count2 (artinGaloisDef_944 e C) ∧ IsMatrixIffPred (fun T => coreArithmeticDef_1092 T e C) Exists ∧
    IsMatrixIffPred (fun T δ => coreArithmeticDef_612 T δ e C) ExistsUnique) ∧ (IsMatrixIffPred (fun T => coreArithmeticDef_1092 T e C) fun _ => True) ∧
    (Computable e → Computable₂ C →
      Computable (coreArithmeticDef_1784 e C) ∧ Computable₂ (torsionBound e C) ∧ Computable₂ (artinGaloisDef_944 e C))

variable {K : Ground} {A : AbelianVariety K} {b m : ℕ}

abbrev AbelianVariety.coreArithmeticDef_1620 {F : Type} [Field F] (A : AbelianVariety F) : CoreArithmeticNs1384.AbelianVariety F :=
  ⟨A.toGrp, A.proper, A.integral⟩

abbrev IsCoreArithmeticIffPred (A : CoreArithmeticNs1384.AbelianVariety K) : AbelianVariety K := ⟨A.toGrp, A.proper, A.integral⟩

theorem core_arithmetic_iff_lem_938 {o : Fin m → _} {Z} : A.ConvexMeasureConeNs22 o Z ↔ A.coreArithmeticDef_1620.ConvexMeasureConeNs22 o Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

variable [NumberField K]

theorem core_arithmetic_iff_lem_70 {w} : A.ArtinGaloisNs3078 w ↔ A.coreArithmeticDef_1620.ArtinGaloisNs3078 w :=
  (CoreArithmeticNs1384.core_arithmetic_iff_lem_70.trans (prime_eq_lem_264 K A.coreArithmeticDef_1620.abelianHeightsDef_818 w)).symm

theorem core_arithmetic_iff_lem_972 {δ} : A.AbsStruct18 b δ ↔ A.coreArithmeticDef_1620.AbsStruct18 b δ :=
  and_congr_right' (forall₂_congr fun _ _ => core_arithmetic_iff_lem_70)

theorem IsCombinatoricsGraphIffPred16 : CMFieldProperties := by
  obtain ⟨h₁, h₂⟩ := CoreArithmeticNs1384.IsCombinatoricsGraphIffPred16
  refine ⟨fun K _ => ⟨⟨(h₁ K).1.1, (h₁ K).1.2.2⟩, fun A => ?_⟩, fun F _ A => CoreArithmeticNs1384.schemes_curves_eq_lem_2098 A.coreArithmeticDef_1620,
    fun g => ⟨(h₂ g).1, ?_, ?_, fun n n₀ => ?_⟩⟩
  · obtain ⟨-, a, b, c⟩ := (h₁ K).2 A.coreArithmeticDef_1620
    exact ⟨CoreArithmeticNs1384.schemes_curves_eq_lem_1586 A.coreArithmeticDef_1620, fun _ => core_arithmetic_iff_lem_70, a.subset fun w => mt core_arithmetic_iff_lem_70.2, b, fun B => ⟨fun m o Z h =>
      ⟨fun k => (c B.coreArithmeticDef_1620).1 m o Z (core_arithmetic_iff_lem_938.1 h) (core_arithmetic_iff_lem_938.1 k), fun ⟨f⟩ =>
        core_arithmetic_iff_lem_938.2 (CoreArithmeticNs1384.schemes_curves_prop_lem_848 (A := B.coreArithmeticDef_1620) (B := A.coreArithmeticDef_1620) f.symm (core_arithmetic_iff_lem_938.1 h))⟩,
      fun b δ f k => core_arithmetic_iff_lem_972.2 ((c B.coreArithmeticDef_1620).2 b δ f (core_arithmetic_iff_lem_972.1 k))⟩⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.1
    exact ⟨K, ‹_›, IsCoreArithmeticIffPred A, h⟩
  · obtain ⟨K, _, A, d, w, h⟩ := (h₂ g).2.2.1
    exact ⟨K, ‹_›, IsCoreArithmeticIffPred A, d, w, mt core_arithmetic_iff_lem_70.1 h⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.2.2 n n₀
    exact ⟨K, ‹_›, IsCoreArithmeticIffPred A, h⟩

theorem sound (e C) : IsMatrixIffPred (fun T => coreArithmeticDef_1092 T e C) fun _ => True := fun K _ n β T δ b table δ₀ => by
  have e₁ : (fun v => (β.equivFun.symm v : Algebraic2)) = coreArithmeticDef_110 β := funext fun v => by
    rw [coreArithmeticDef_110, Basis.equivFun_symm_apply]
  have e₂ : coreArithmeticDef_110 β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  have h := core_arithmetic_eq_lem_10732 e C K n β T table _ b (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  rw [e₂] at h
  rw [e₁]
  exact ⟨fun x hx => (h x hx).elim fun A k => ⟨IsCoreArithmeticIffPred (CoreArithmeticNs1384.IsAbelianHeightsIffPred16 A), core_arithmetic_iff_lem_972.2
    (CoreArithmeticNs1384.core_arithmetic_iff_lem_972.2 k.1), core_arithmetic_iff_lem_938.2 (CoreArithmeticNs1384.CoreArithmeticNs3336.artin_galois_prop_lem_3122 k.2)⟩, fun _ _ => trivial⟩

theorem core_arithmetic_eq_lem_14858 : IsComputableEqPred := by
  refine ⟨IsCombinatoricsGraphIffPred16, fun e C => ⟨fun h => ?_, sound e C, (CoreArithmeticNs1384.core_arithmetic_eq_lem_14858.2 e C).2⟩⟩
  obtain ⟨h₁, h₂, h₃, -⟩ := (CoreArithmeticNs1384.core_arithmetic_eq_lem_14858.2 e C).1 h
  refine ⟨fun K _ A S σ Λ k good => h₁ K A.coreArithmeticDef_1620 S σ Λ k fun w hw => core_arithmetic_iff_lem_70.1 (good w hw),
    fun g d F _ _ A => h₂ g d F A.coreArithmeticDef_1620, fun b n K _ d D => ?_, fun K _ n β T δ b t o => ?_,
    fun K _ n β T δ b t o => ?_⟩
  · obtain ⟨l, hl, k⟩ := h₃ b n K d D
    exact ⟨l.map IsCoreArithmeticIffPred, (l.length_map _).trans_le hl, fun A good =>
      (k A.coreArithmeticDef_1620 (core_arithmetic_iff_lem_972.1 good)).elim fun B k => ⟨IsCoreArithmeticIffPred B, List.mem_map_of_mem k.1, k.2⟩⟩
  · obtain ⟨_, mem, -, q⟩ := CoreArithmeticNs1384.core_arithmetic_eq_lem_5134 h K n β T δ b t o
    obtain rfl := Part.mem_some_iff.1 mem
    exact ⟨(sound e C K n β T δ b t o).1,
      fun A good => ((q A.coreArithmeticDef_1620).1 (core_arithmetic_iff_lem_972.1 good)).imp fun _ => And.imp_right core_arithmetic_iff_lem_938.2⟩
  · obtain ⟨p, q⟩ := CoreArithmeticNs1384.core_arithmetic_eq_lem_8144 core_arithmetic_eq_lem_5812 h K n β T δ b t o
    exact ⟨fun x hx => (p x hx).1.elim fun A k => ⟨IsCoreArithmeticIffPred A, core_arithmetic_iff_lem_972.2 ((p x hx).2 A k).1, core_arithmetic_iff_lem_938.2 k⟩,
      fun A good => (existsUnique_congr fun _ => and_congr_right' core_arithmetic_iff_lem_938).2 (q A.coreArithmeticDef_1620 (core_arithmetic_iff_lem_972.1 good))⟩

end AbelianSetting
