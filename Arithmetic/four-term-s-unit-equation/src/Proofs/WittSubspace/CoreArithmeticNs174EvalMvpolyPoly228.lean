module
public import Proofs.WittSubspace.CoreArithmeticNs174WittSubspaceNs76

@[expose] public section

noncomputable section
namespace Arithmetic2.V.CoreArithmeticNs174
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)

namespace WittSubspaceEvalNs
variable {γ Φ B : Type} {s : ℕ}

abbrev mvpolyPolyDef_228 : γ ⊕ Fin s → γ ⊕ (Fin s ⊕ Bool) := Sum.map id Sum.inl

def mvpolyPolyDef_554 : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  (MvPolynomial.rename (mvpolyPolyDef_228 (γ := γ) (s := s))).toRingHom

def mvpolyPolyDef_566 (j : Bool) : MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ := MvPolynomial.X (Sum.inr (Sum.inr j))

def mvpolyPolyDerivDef (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) : MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  mvpolyPolyDef_554 dl ^ a * (mvpolyPolyDef_566 false * mvpolyPolyDef_566 true) ^ (b + 1)

def coreArithmeticDef_472 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b k : ℕ) (j : Bool) (z : ℤ)
    (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  Polynomial.C (mvpolyPolyDef_554 dl ^ (a - k) * mvpolyPolyDef_566 (!j) ^ (b + 1) * mvpolyPolyDef_566 j ^ ((b : ℤ) + 1 + z).toNat) * P

def mvpolyPolyAbsDef_60 (𝓜 : ArtinGaloisNs80 γ s Φ B) (g : Φ) : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) := (𝓜.el g).map mvpolyPolyDef_554

def mvpolyPolyAbsDef_46 (𝓜 : ArtinGaloisNs80 γ s Φ B) (a b : ℕ) (κ : WittSubspaceNs76 Φ B s) :
    TowerConstants Φ s → Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)
  | .inl none => coreArithmeticDef_472 𝓜.dl a b 1 κ.side 0 (mvpolyPolyAbsDef_60 𝓜 (𝓜.inv κ.top))
  | .inl (some g) => coreArithmeticDef_472 𝓜.dl a b 2 κ.side 0 (mvpolyPolyAbsDef_60 𝓜 g * mvpolyPolyAbsDef_60 𝓜 (𝓜.inv κ.top))
  | .inr (.inl none) => coreArithmeticDef_472 𝓜.dl a b 0 κ.side 1 1
  | .inr (.inl (some i)) => coreArithmeticDef_472 𝓜.dl a b 1 κ.side (-κ.e i) (mvpolyPolyAbsDef_60 𝓜 (𝓜.fr κ.frame i))
  | .inr (.inr i) => coreArithmeticDef_472 𝓜.dl a b 1 κ.side (κ.e i + κ.ε) (mvpolyPolyAbsDef_60 𝓜 (𝓜.inv (𝓜.fr κ.frame i)))

def mvpolyPolyDef_192 (𝓜 : ArtinGaloisNs80 γ s Φ B) (l D a b : ℕ) (κ : WittSubspaceNs76 Φ B s) : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  coreArithmeticDef_472 𝓜.dl a b (l + D) κ.side (-(κ.N : ℤ)) (mvpolyPolyAbsDef_60 𝓜 (𝓜.absDef_232 κ.frame) ^ l * mvpolyPolyAbsDef_60 𝓜 κ.top ^ D)

def abs_eq_lem_1468 {φ : Type} [Fintype φ] (κ : φ → WittSubspaceNs76 Φ B s) : ℕ := ∑ f, (∑ i, ((κ f).e i).natAbs + (κ f).N)

def SchemesCurvesNs32 (𝓜 : ArtinGaloisNs80 γ s Φ B) {φ : Type} [Fintype φ] (κ : φ → WittSubspaceNs76 Φ B s) (l D : ℕ) :
    CombinatoricsGraphNs30 γ (Fin s ⊕ Bool) (TowerConstants Φ s) φ where
  D := mvpolyPolyDerivDef 𝓜.dl (l + D + 2) (abs_eq_lem_1468 κ)
  W := 𝓜.W.map mvpolyPolyDef_554
  z f := mvpolyPolyAbsDef_46 𝓜 (l + D + 2) (abs_eq_lem_1468 κ) (κ f)
  β f := mvpolyPolyDef_192 𝓜 l D (l + D + 2) (abs_eq_lem_1468 κ) (κ f)
  monic := 𝓜.monic.1.map _

theorem witt_subspace_le_lem_178 {φ : Type} [Fintype φ] (κ : φ → WittSubspaceNs76 Φ B s) (f : φ) (i : Fin s) :
    ((κ f).e i).natAbs ≤ abs_eq_lem_1468 κ :=
  calc ((κ f).e i).natAbs ≤ ∑ i, ((κ f).e i).natAbs :=
        Finset.single_le_sum (f := fun i => ((κ f).e i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ ∑ i, ((κ f).e i).natAbs + (κ f).N := Nat.le_add_right _ _
    _ ≤ abs_eq_lem_1468 κ := Finset.single_le_sum (f := fun f => ∑ i, ((κ f).e i).natAbs + (κ f).N)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)

theorem witt_subspace_le_lem_430 {φ : Type} [Fintype φ] (κ : φ → WittSubspaceNs76 Φ B s) (f : φ) : (κ f).N ≤ abs_eq_lem_1468 κ :=
  (Nat.le_add_left _ _).trans (Finset.single_le_sum (f := fun f => ∑ i, ((κ f).e i).natAbs + (κ f).N)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ f))

section Eval
variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ Bool → S) (Θ : S)

theorem mvpoly_poly_eq_lem_2118 (q : MvPolynomial (γ ⊕ Fin s) ℤ) : abelianHeightsDef_36 c x (mvpolyPolyDef_554 q) = abelianHeightsDef_36 c (x ∘ Sum.inl) q := by
  simp [abelianHeightsDef_36, mvpolyPolyDef_554, MvPolynomial.eval₂_rename, Sum.elim_comp_map]

theorem mvpoly_poly_eq_lem_2616 (j : Bool) : abelianHeightsDef_36 c x (mvpolyPolyDef_566 j) = x (.inr j) := by
  simp [abelianHeightsDef_36, mvpolyPolyDef_566]

theorem witt_subspace_eq_of_mvpoly_poly_lem_352 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) :
    abelianHeightsDef_36 c x (mvpolyPolyDerivDef dl a b) = abelianHeightsDef_36 c (x ∘ Sum.inl) dl ^ a * (x (.inr false) * x (.inr true)) ^ (b + 1) := by
  simp [mvpolyPolyDerivDef, mvpoly_poly_eq_lem_2118, mvpoly_poly_eq_lem_2616]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_388 (P P' : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) :
    mvpolyPolyDef_1352 c x Θ (P * P') = mvpolyPolyDef_1352 c x Θ P * mvpolyPolyDef_1352 c x Θ P' := by
  simp [mvpolyPolyDef_1352]

theorem witt_subspace_eq_of_mvpoly_poly_lem_180 (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) (n : ℕ) :
    mvpolyPolyDef_1352 c x Θ (P ^ n) = mvpolyPolyDef_1352 c x Θ P ^ n := by
  rw [mvpolyPolyDef_1352, mvpolyPolyDef_1352, Polynomial.eval₂_pow]

theorem witt_subspace_eq_of_mvpoly_poly_lem_46 (P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    mvpolyPolyDef_1352 c x Θ (P.map mvpolyPolyDef_554) = mvpolyPolyDef_1352 c (x ∘ Sum.inl) Θ P := by
  rw [mvpolyPolyDef_1352, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext (mvpoly_poly_eq_lem_2118 c x)

variable {c x Θ}

theorem witt_subspace_eq_of_mvpoly_poly_lem_84 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) (dl : MvPolynomial (γ ⊕ Fin s) ℤ) {a b k : ℕ}
    (j : Bool) {z : ℤ} (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) (w : S) (hk : k ≤ a) (hz : -z ≤ b)
    (hP : mvpolyPolyDef_1352 c x Θ P = abelianHeightsDef_36 c (x ∘ Sum.inl) dl ^ k * w) :
    mvpolyPolyDef_1352 c x Θ (coreArithmeticDef_472 dl a b k j z P) = abelianHeightsDef_36 c x (mvpolyPolyDerivDef dl a b) * (w * ((u j ^ z : Sˣ) : S)) := by
  obtain ⟨r, rfl⟩ : ∃ r, a = k + r := ⟨a - k, by omega⟩
  have hm : ((((b : ℤ) + 1 + z).toNat : ℕ) : ℤ) = z + ((b + 1 : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
  have hu : (u j : S) ^ ((b : ℤ) + 1 + z).toNat = ((u j ^ z : Sˣ) : S) * (u j : S) ^ (b + 1) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add, hm]
  rw [coreArithmeticDef_472, polynomial_rings_eq_of_mvpoly_poly_lem_388, hP, mvpolyPolyDef_1352, Polynomial.eval₂_C, witt_subspace_eq_of_mvpoly_poly_lem_352]
  simp only [map_mul, map_pow, mvpoly_poly_eq_lem_2118, mvpoly_poly_eq_lem_2616, hx, Nat.add_sub_cancel_left, hu]
  cases j <;> simp only [Bool.not_false, Bool.not_true] <;> ring

variable (𝓜 : ArtinGaloisNs80 γ s Φ B) {v : Φ → S}
  (core_arithmetic_eq_lem_15176 : ∀ f, abelianHeightsDef_36 c (x ∘ Sum.inl) 𝓜.dl * v f = mvpolyPolyDef_1352 c (x ∘ Sum.inl) Θ (𝓜.el f))
include core_arithmetic_eq_lem_15176

theorem witt_subspace_le_lem_1280 (g : Φ) : mvpolyPolyDef_1352 c x Θ (mvpolyPolyAbsDef_60 𝓜 g) = abelianHeightsDef_36 c (x ∘ Sum.inl) 𝓜.dl * v g := by
  rw [mvpolyPolyAbsDef_60, witt_subspace_eq_of_mvpoly_poly_lem_46, core_arithmetic_eq_lem_15176]

theorem witt_subspace_eq_lem_424 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {a b : ℕ} (κ : WittSubspaceNs76 Φ B s)
    (ha : 2 ≤ a) (hb : ∀ i, (κ.e i).natAbs ≤ b) (i : TowerConstants Φ s) :
    mvpolyPolyDef_1352 c x Θ (mvpolyPolyAbsDef_46 𝓜 a b κ i) = abelianHeightsDef_36 c x (mvpolyPolyDerivDef 𝓜.dl a b) * κ.tower 𝓜 v u i := by
  rcases i with (_ | g) | (_ | i) | i
  · refine (witt_subspace_eq_of_mvpoly_poly_lem_84 u hx 𝓜.dl κ.side _ (v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [witt_subspace_le_lem_1280 𝓜 core_arithmetic_eq_lem_15176, pow_one])).trans ?_
    simp [WittSubspaceNs76.tower]
  · refine (witt_subspace_eq_of_mvpoly_poly_lem_84 u hx 𝓜.dl κ.side _ (v g * v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [polynomial_rings_eq_of_mvpoly_poly_lem_388, witt_subspace_le_lem_1280 𝓜 core_arithmetic_eq_lem_15176, witt_subspace_le_lem_1280 𝓜 core_arithmetic_eq_lem_15176]; ring)).trans ?_
    simp [WittSubspaceNs76.tower]
  · refine (witt_subspace_eq_of_mvpoly_poly_lem_84 u hx 𝓜.dl κ.side _ 1 (by omega) (by omega)
      (by simp [mvpolyPolyDef_1352])).trans ?_
    simp [WittSubspaceNs76.tower]
  · have := hb i
    refine (witt_subspace_eq_of_mvpoly_poly_lem_84 u hx 𝓜.dl κ.side _ (v (𝓜.fr κ.frame i)) (by omega) (by omega)
      (by rw [witt_subspace_le_lem_1280 𝓜 core_arithmetic_eq_lem_15176, pow_one])).trans ?_
    rfl
  · have := hb i
    refine (witt_subspace_eq_of_mvpoly_poly_lem_84 u hx 𝓜.dl κ.side _ (v (𝓜.inv (𝓜.fr κ.frame i))) (by omega) (by omega)
      (by rw [witt_subspace_le_lem_1280 𝓜 core_arithmetic_eq_lem_15176, pow_one])).trans ?_
    rfl

theorem witt_subspace_eq_lem_166 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {l D a b : ℕ} (κ : WittSubspaceNs76 Φ B s)
    (ha : l + D ≤ a) (hN : κ.N ≤ b) :
    mvpolyPolyDef_1352 c x Θ (mvpolyPolyDef_192 𝓜 l D a b κ) = abelianHeightsDef_36 c x (mvpolyPolyDerivDef 𝓜.dl a b) * κ.wittSubspaceDef_534 𝓜 l D v u := by
  refine (witt_subspace_eq_of_mvpoly_poly_lem_84 u hx 𝓜.dl κ.side _ (v (𝓜.absDef_232 κ.frame) ^ l * v κ.top ^ D) ha (by omega)
    (by rw [polynomial_rings_eq_of_mvpoly_poly_lem_388, witt_subspace_eq_of_mvpoly_poly_lem_180, witt_subspace_eq_of_mvpoly_poly_lem_180, witt_subspace_le_lem_1280 𝓜 core_arithmetic_eq_lem_15176, witt_subspace_le_lem_1280 𝓜 core_arithmetic_eq_lem_15176]; ring)).trans ?_
  simp [WittSubspaceNs76.wittSubspaceDef_534, zpow_neg, inv_pow]

end Eval
end WittSubspaceEvalNs

open WittSubspaceEvalNs in
theorem witt_subspace_ne_zero_lem_218 : WittSubspaceEvalNs10 := by
  intro γ Φ B s 𝓜 φ _ κ l D
  refine ⟨SchemesCurvesNs32 𝓜 κ l D, ?_, ?_, ?_⟩
  · intro I hI S _ c x Θ hc hD hW
    have hd : abelianHeightsDef_36 c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD (by
      show abelianHeightsDef_36 c x (mvpolyPolyDerivDef _ _ _) = 0
      rw [witt_subspace_eq_of_mvpoly_poly_lem_352, h, zero_pow (by omega), zero_mul])
    have hW' : mvpolyPolyDef_1352 c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rw [← witt_subspace_eq_of_mvpoly_poly_lem_46]; exact hW
    have h := (hI S c (x ∘ Sum.inl) Θ (fun f => (abelianHeightsDef_36 c (x ∘ Sum.inl) 𝓜.dl)⁻¹ * mvpolyPolyDef_1352 c (x ∘ Sum.inl) Θ (𝓜.el f))
      hc (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    show mvpolyPolyDef_1352 c x Θ (Polynomial.derivative (𝓜.W.map mvpolyPolyDef_554)) ≠ 0
    rw [Polynomial.derivative_map, witt_subspace_eq_of_mvpoly_poly_lem_46]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW IsConvexMeasureExistsPred82 hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S).injective p
    have h_step_hyp_36800 : IsUnit (abelianHeightsDef_36 c' x (SchemesCurvesNs32 𝓜 κ l D).D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have h_step_hyp_59710 := h_step_hyp_36800
    change IsUnit (abelianHeightsDef_36 c' x (mvpolyPolyDerivDef _ _ _)) at h_step_hyp_59710
    rw [witt_subspace_eq_of_mvpoly_poly_lem_352, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega), IsUnit.mul_iff] at h_step_hyp_59710
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := h_step_hyp_59710
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    set u : Bool → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    set v : Φ → WittVector p S := fun f => ↑U⁻¹ * mvpolyPolyDef_1352 c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have core_arithmetic_eq_lem_15176 : ∀ f, abelianHeightsDef_36 c' (x ∘ Sum.inl) 𝓜.dl * v f = mvpolyPolyDef_1352 c' (x ∘ Sum.inl) Θ (𝓜.el f) := fun f => by
      rw [← hU]; exact U.mul_inv_cancel_left _
    have hW' : mvpolyPolyDef_1352 c' (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rw [← witt_subspace_eq_of_mvpoly_poly_lem_46]; exact hW
    have hZ' : Z = (κ f).tower 𝓜 v u := funext fun i => h_step_hyp_36800.mul_left_cancel ((IsConvexMeasureExistsPred82 i).trans
      (witt_subspace_eq_lem_424 𝓜 core_arithmetic_eq_lem_15176 u hx (κ f) (by omega) (witt_subspace_le_lem_178 κ f) i))
    have hβ' : β = (κ f).wittSubspaceDef_534 𝓜 l D v u := h_step_hyp_36800.mul_left_cancel (hβ.trans
      (witt_subspace_eq_lem_166 𝓜 core_arithmetic_eq_lem_15176 u hx (κ f) (by omega) (witt_subspace_le_lem_430 κ f)))
    rw [hZ', hβ']
    exact hF S (fun i => x (.inl i)) Θ v u (hU ▸ U.isUnit) hW' core_arithmetic_eq_lem_15176
  · intro F _ c t ϑ v u hdl hW core_arithmetic_eq_lem_15176 x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have ht : x ∘ Sum.inl = t := rfl
    have hv' : ∀ f, abelianHeightsDef_36 c (x ∘ Sum.inl) 𝓜.dl * v f = mvpolyPolyDef_1352 c (x ∘ Sum.inl) ϑ (𝓜.el f) := by
      rw [ht]; exact core_arithmetic_eq_lem_15176
    have hD : abelianHeightsDef_36 c x (SchemesCurvesNs32 𝓜 κ l D).D ≠ 0 := by
      show abelianHeightsDef_36 c x (mvpolyPolyDerivDef _ _ _) ≠ 0
      rw [witt_subspace_eq_of_mvpoly_poly_lem_352, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl) (pow_ne_zero _ (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)))
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · show mvpolyPolyDef_1352 c x ϑ (𝓜.W.map mvpolyPolyDef_554) = 0
      rw [witt_subspace_eq_of_mvpoly_poly_lem_46]; exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact witt_subspace_eq_lem_424 𝓜 hv' u hx (κ f) (by omega) (witt_subspace_le_lem_178 κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact witt_subspace_eq_lem_166 𝓜 hv' u hx (κ f) (by omega) (witt_subspace_le_lem_430 κ f)

end Arithmetic2.V.CoreArithmeticNs174
