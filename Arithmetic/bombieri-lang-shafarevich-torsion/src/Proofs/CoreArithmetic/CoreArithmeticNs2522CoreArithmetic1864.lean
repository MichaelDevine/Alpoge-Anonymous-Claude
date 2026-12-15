import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGalois1436
import Proofs.AbelianHeights.CoreArithmeticNs2522LogHeightExists

namespace CoreArithmeticNs2522

open WittSubspaceNs424

def coreArithmeticDef_1864 (e C : ℕ → ℕ → ℕ) (g k N d : ℕ) : ℕ :=
  (coreArithmeticDef_522 e C g N (polynomialRingsDef_1084 g k N d) + 1) * polynomialRingsDef_1084 g k N d

def IsComputableLePred10 : Prop :=
  (∀ e C, (PolynomialRingsNs780 e C → ∀ g k N n, IsAbelianHeightsNeZeroPred36 g N →
      ArtinGaloisNs1912 g k N n (artinGaloisDef_1436 e C g k N n) (·.natAbs ≤ n)) ∧ (Computable e → Computable₂ C →
        Computable fun x : (ℕ × ℕ) × ℕ × ℕ => artinGaloisDef_1436 e C x.1.1 x.1.2 x.2.1 x.2.2)) ∧
  ∀ e C : ℕ → ℕ → ℕ, (∀ g k N d, IsAbelianHeightsNeZeroPred36 g N → (∀ t ≤ polynomialRingsDef_1084 g k N d, IsMvpolyPolyFinrankNeZeroPred6 t (e t) (C t)) →
      ArtinGaloisNs1912 g k N d (coreArithmeticDef_1864 e C g k N d) fun _ => True) ∧ (Computable₂ e → Computable₂ C →
        Computable fun x : (ℕ × ℕ) × ℕ × ℕ => coreArithmeticDef_1864 e C x.1.1 x.1.2 x.2.1 x.2.2)

attribute [local irreducible] Computable in
theorem computable_eq_lem_972 : IsComputableLePred10 := by
  refine ⟨fun e C => ⟨fun h _ k _ n level => artin_galois_le_lem_654 h level k n, fun he hC =>
    computable_eq_lem_680 he hC (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)⟩, fun e C =>
    ⟨fun g k N d level h => artin_galois_prop_of_log_height_galois_lem level fun _ _ L _ _ _ _ o η deg _ convexMeasureDef_102 _ =>
      ((abelian_heights_ne_zero_lem_204 e C).1 g N _ level.1 level.2.1).1 (.trans (by decide) level.2.2) h L o η deg trivial convexMeasureDef_102,
      fun he hC => ?_⟩⟩
  have hd : Computable fun x : (ℕ × ℕ) × ℕ × ℕ => polynomialRingsDef_1084 x.1.1 x.1.2 x.2.1 x.2.2 := by
    unfold polynomialRingsDef_1084
    fun_prop
  exact LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (computable_eq_lem_444 (by fun_prop) (by fun_prop) he hC hd) (.const 1)) hd

end CoreArithmeticNs2522
