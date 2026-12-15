module
public import Proofs.WittSubspace.PolynomialRingsNs52CoversWittTeichmullerDeriv
public import Proofs.WittSubspace.CoreArithmeticNs174EvalMvpolyPoly228
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart3
public import Proofs.PolynomialRings.PolynomialRingsNs10WittSubspaceMvpolyPart4
public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolySupp

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V.CombinatoricsGraphNs30 Arithmetic2.V.CoreArithmeticNs174 Arithmetic2.V.CoreArithmeticNs174.WittSubspaceEvalNs
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Fintype (card)
open Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.PolynomialRingsNs192 (witt_subspace_prop_of_mvpoly_poly_lem_190 polynomial_rings_prop_of_mvpoly_poly_lem_300 polynomial_rings_prop_of_mvpoly_poly_lem_318)
open Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.WittSubspaceNs218 (polynomial_rings_prop_of_mvpoly_poly_lem_1020)

namespace WittSubspaceNs434
open Polynomial

variable {σ : Type}

theorem mvpoly_poly_le_lem_90 (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) := by
  simp [Bounded2]

theorem mvpoly_poly_eq_lem_34 : Bounded2 0 (1 : MvPolynomial σ ℤ) := by
  simp [Bounded2, MvPolynomial.support_one]

theorem mvpoly_poly_inj_le_lem_8 (i : σ) : Bounded2 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  simp [Bounded2, MvPolynomial.support_X, MvPolynomial.totalDegree_X]

theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {a b : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (h : a ≤ b) (hP : PolynomialRingsNs1488 a P) :
    PolynomialRingsNs1488 b P :=
  ⟨hP.1.trans h, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hP.2 k)⟩

theorem mvpoly_poly_coeff_mem_lem_82 {a c N : ℕ} (f : ℕ → MvPolynomial σ ℤ) (hf : ∀ i, Bounded2 a (f i)) (hN : N + 1 ≤ 2 ^ c) :
    Bounded2 (a + c) (∑ i ∈ Finset.range (N + 1), f i) := by
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => (hf i).1.trans (by omega)), ?_⟩
  refine (Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.sum_le_of_mvpoly_poly_lem_54 _ f).trans ?_
  calc ∑ i ∈ Finset.range (N + 1), Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 (f i) ≤ ∑ _i ∈ Finset.range (N + 1), 2 ^ a :=
        Finset.sum_le_sum fun i _ => (hf i).2
    _ = (N + 1) * 2 ^ a := by simp
    _ ≤ 2 ^ c * 2 ^ a := Nat.mul_le_mul_right _ hN
    _ = 2 ^ (a + c) := by rw [pow_add, mul_comm]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_614 {a b : ℕ} {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : PolynomialRingsNs1488 a P)
    (hQ : PolynomialRingsNs1488 b Q) : PolynomialRingsNs1488 (2 * a + b) (P * Q) := by
  refine ⟨(natDegree_mul_le).trans (by have := hP.1; have := hQ.1; omega), fun k => ?_⟩
  have hsum : (P * Q).coeff k = ∑ i ∈ Finset.range (P.natDegree + 1),
      P.coeff i * (if i ≤ k then Q.coeff (k - i) else 0) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  rw [hsum]
  refine witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (mvpoly_poly_coeff_mem_lem_82 (a := a + b) (c := a) _ (fun i => ?_) ?_)
  · split_ifs
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_300 (hP.2 i) (hQ.2 _)
    · rw [mul_zero]; exact mvpoly_poly_le_lem_90 _
  · exact (Nat.succ_le_succ hP.1).trans (Nat.lt_two_pow_self)

theorem poly_abs_le_lem_2 {a : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (hP : PolynomialRingsNs1488 a P) (k : ℕ) :
    PolynomialRingsNs1488 (k * (2 * a)) (P ^ k) := by
  induction k with
  | zero =>
    refine ⟨by simp, fun j => ?_⟩
    rw [pow_zero, coeff_one]
    split_ifs
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.zero_le _) mvpoly_poly_eq_lem_34
    · exact mvpoly_poly_le_lem_90 _
  | succ k ih =>
    rw [pow_succ']
    exact witt_subspace_prop_of_mvpoly_poly_lem_18 (le_of_eq (by ring)) (polynomial_rings_prop_of_mvpoly_poly_lem_614 hP ih)

theorem poly_prop_of_mvpoly_lem_14 {a b : ℕ} {c : MvPolynomial σ ℤ} {P : Polynomial (MvPolynomial σ ℤ)} (hc : Bounded2 a c)
    (hP : PolynomialRingsNs1488 b P) : PolynomialRingsNs1488 (a + b) (C c * P) :=
  ⟨natDegree_C_mul_le c P |>.trans (hP.1.trans (Nat.le_add_left _ _)), fun k => by
    rw [coeff_C_mul]; exact polynomial_rings_prop_of_mvpoly_poly_lem_300 hc (hP.2 k)⟩


variable {γ Φ B : Type} {s : ℕ}

theorem mvpoly_poly_eq_lem_1430 {g : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ} (h : Bounded2 g q) : Bounded2 g (mvpolyPolyDef_554 q) :=
  polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ h

theorem witt_subspace_prop_of_mvpoly_poly_lem_306 {g : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (h : PolynomialRingsNs1488 g q) :
    PolynomialRingsNs1488 g (q.map mvpolyPolyDef_554) :=
  ⟨natDegree_map_le.trans h.1, fun k => by rw [coeff_map]; exact mvpoly_poly_eq_lem_1430 (h.2 k)⟩

theorem mvpoly_poly_eq_lem_2578 (j : Bool) : Bounded2 1 (mvpolyPolyDef_566 (γ := γ) (s := s) j) :=
  mvpoly_poly_inj_le_lem_8 _

theorem polynomial_rings_prop_lem_1980 {g : ℕ} {dl : MvPolynomial (γ ⊕ Fin s) ℤ} (hdl : Bounded2 g dl) (a b : ℕ) :
    Bounded2 (a * g + 2 * (b + 1)) (mvpolyPolyDerivDef dl a b) :=
  witt_subspace_prop_of_mvpoly_poly_lem_190 (le_of_eq (by ring))
    (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_eq_lem_1430 hdl) a) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_eq_lem_2578 false) (mvpoly_poly_eq_lem_2578 true)) (b + 1)))

theorem witt_subspace_prop_of_mvpoly_poly_lem_66 {g p t : ℕ} {dl : MvPolynomial (γ ⊕ Fin s) ℤ} (hdl : Bounded2 g dl) {a b k : ℕ} (j : Bool)
    {z : ℤ} {P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)} (hP : PolynomialRingsNs1488 p P)
    (ht : ((b : ℤ) + 1 + z).toNat ≤ t) : PolynomialRingsNs1488 (a * g + (b + 1) + t + p) (coreArithmeticDef_472 dl a b k j z P) := by
  have hc : Bounded2 ((a - k) * g + (b + 1) * 1 + ((b : ℤ) + 1 + z).toNat * 1)
      (mvpolyPolyDef_554 dl ^ (a - k) * mvpolyPolyDef_566 (!j) ^ (b + 1) * mvpolyPolyDef_566 j ^ ((b : ℤ) + 1 + z).toNat) :=
    polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_eq_lem_1430 hdl) (a - k)) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_eq_lem_2578 _) (b + 1)))
      (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_eq_lem_2578 j) _)
  have hak : (a - k) * g ≤ a * g := Nat.mul_le_mul_right _ (Nat.sub_le a k)
  exact witt_subspace_prop_of_mvpoly_poly_lem_18 (by omega) (poly_prop_of_mvpoly_lem_14 hc hP)

theorem mvpoly_poly_eq_lem_224 : PolynomialRingsNs1488 0 (1 : Polynomial (MvPolynomial σ ℤ)) := by
  simpa using poly_abs_le_lem_2 (a := 0) (P := (1 : Polynomial (MvPolynomial σ ℤ))) ⟨by simp, fun k => by
    rw [coeff_one]; split_ifs
    · exact mvpoly_poly_eq_lem_34
    · exact mvpoly_poly_le_lem_90 _⟩ 0


theorem witt_subspace_prop_lem_176 [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : ArtinGaloisNs80 γ s Φ B} (hM : PolynomialRingsNs1628 g 𝓜)
    (f : Φ) : PolynomialRingsNs1488 g (mvpolyPolyAbsDef_60 𝓜 f) :=
  witt_subspace_prop_of_mvpoly_poly_lem_306 (hM.2.2.2.1 f)

theorem witt_subspace_prop_lem_540 [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : ArtinGaloisNs80 γ s Φ B}
    (hM : PolynomialRingsNs1628 g 𝓜) {κ : WittSubspaceNs76 Φ B s} (hκ : IsWittSubspaceLePred56 g κ) (a b : ℕ) (i : TowerConstants Φ s) :
    PolynomialRingsNs1488 (a * g + (b + 1) + (b + 2 + 2 * g) + 3 * g) (mvpolyPolyAbsDef_46 𝓜 a b κ i) := by
  rcases i with (_ | f) | (_ | i) | i
  · exact witt_subspace_prop_of_mvpoly_poly_lem_66 hM.2.1 _ (witt_subspace_prop_of_mvpoly_poly_lem_18 (by omega) (witt_subspace_prop_lem_176 hM _)) (by omega)
  · exact witt_subspace_prop_of_mvpoly_poly_lem_66 hM.2.1 _ (witt_subspace_prop_of_mvpoly_poly_lem_18 (by omega)
      (polynomial_rings_prop_of_mvpoly_poly_lem_614 (witt_subspace_prop_lem_176 hM f) (witt_subspace_prop_lem_176 hM _))) (by omega)
  · exact witt_subspace_prop_of_mvpoly_poly_lem_66 hM.2.1 _ (witt_subspace_prop_of_mvpoly_poly_lem_18 (Nat.zero_le _) mvpoly_poly_eq_lem_224) (by omega)
  · have := hκ.1 i
    exact witt_subspace_prop_of_mvpoly_poly_lem_66 hM.2.1 _ (witt_subspace_prop_of_mvpoly_poly_lem_18 (by omega) (witt_subspace_prop_lem_176 hM _)) (by omega)
  · have := hκ.1 i
    have := hκ.2
    exact witt_subspace_prop_of_mvpoly_poly_lem_66 hM.2.1 _ (witt_subspace_prop_of_mvpoly_poly_lem_18 (by omega) (witt_subspace_prop_lem_176 hM _)) (by omega)

theorem witt_subspace_prop_lem_290 [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : ArtinGaloisNs80 γ s Φ B}
    (hM : PolynomialRingsNs1628 g 𝓜) (κ : WittSubspaceNs76 Φ B s) {l D : ℕ} (hl : l ≤ g) (hD : D ≤ g) (a b : ℕ) :
    PolynomialRingsNs1488 (a * g + (b + 1) + (b + 2 + 2 * g) + 6 * g * g) (mvpolyPolyDef_192 𝓜 l D a b κ) := by
  have hP := polynomial_rings_prop_of_mvpoly_poly_lem_614 (poly_abs_le_lem_2 (witt_subspace_prop_lem_176 hM (𝓜.absDef_232 κ.frame)) l)
    (poly_abs_le_lem_2 (witt_subspace_prop_lem_176 hM κ.top) D)
  have hlg := Nat.mul_le_mul_right (2 * g) hl
  have h_eq_hyp_986 := Nat.mul_le_mul_right (2 * g) hD
  exact witt_subspace_prop_of_mvpoly_poly_lem_66 hM.2.1 _ (witt_subspace_prop_of_mvpoly_poly_lem_18 (by nlinarith) hP) (by omega)

theorem witt_subspace_le_lem_798 {φ : Type} [Fintype φ] {κ : φ → WittSubspaceNs76 Φ B s} {g : ℕ} (hs : s ≤ g) (hφ : card φ ≤ g)
    (hκ : ∀ f, IsWittSubspaceLePred56 g (κ f)) : abs_eq_lem_1468 κ ≤ g * (g * g + g) := by
  have hf : ∀ f, ∑ i, ((κ f).e i).natAbs + (κ f).N ≤ g * g + g := fun f => by
    have h1 : ∑ i, ((κ f).e i).natAbs ≤ ∑ _i : Fin s, g := Finset.sum_le_sum fun i _ => (hκ f).1 i
    have h2 : s * g ≤ g * g := Nat.mul_le_mul_right _ hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have := (hκ f).2
    omega
  calc abs_eq_lem_1468 κ ≤ ∑ _f : φ, (g * g + g) := Finset.sum_le_sum fun f _ => hf f
    _ = card φ * (g * g + g) := by simp
    _ ≤ g * (g * g + g) := Nat.mul_le_mul_right _ hφ

def IsWittSubspaceLePred28 (g a b : ℕ) : ℕ := a * g + 2 * (b + 1) + (b + 2 + 2 * g) + 6 * g * g + 3 * g

theorem witt_subspace_prop_lem_866 [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : ArtinGaloisNs80 γ s Φ B} (hM : PolynomialRingsNs1628 g 𝓜)
    {φ : Type} [Fintype φ] (κ : φ → WittSubspaceNs76 Φ B s) {l D : ℕ} (hl : l ≤ g) (hD : D ≤ g) (hκ : ∀ f, IsWittSubspaceLePred56 g (κ f)) :
    PolynomialRingsNs1084 (IsWittSubspaceLePred28 g (l + D + 2) (abs_eq_lem_1468 κ)) (SchemesCurvesNs32 𝓜 κ l D) := by
  unfold IsWittSubspaceLePred28
  refine ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 (by nlinarith) (polynomial_rings_prop_lem_1980 hM.2.1 _ _),
    witt_subspace_prop_of_mvpoly_poly_lem_18 (by nlinarith) (witt_subspace_prop_of_mvpoly_poly_lem_306 hM.2.2.1),
    fun f i => witt_subspace_prop_of_mvpoly_poly_lem_18 (by nlinarith) (witt_subspace_prop_lem_540 hM (hκ f) _ _ i),
    fun f => witt_subspace_prop_of_mvpoly_poly_lem_18 (by nlinarith) (witt_subspace_prop_lem_290 hM (κ f) hl hD _ _)⟩

theorem witt_subspace_le_lem_1276 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g a b : ℕ} (ha : a ≤ g + 2) (hb : b ≤ g * (g * g + g)) :
    IsWittSubspaceLePred28 g a b ≤ G (G g) := by
  have h1 : (g + 2) ^ 2 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h2 := hG.2 (G g)
  have h_le_hyp_8424 := Nat.mul_le_mul_right g ha
  have h3 : IsWittSubspaceLePred28 g a b ≤ 4 * ((g + 2) ^ 2 * (g + 2)) := by unfold IsWittSubspaceLePred28; nlinarith
  have h4 : (g + 2) ^ 2 * (g + 2) ≤ G g * G g := Nat.mul_le_mul h1 (by nlinarith)
  have h5 : G g + 2 ≤ (G g + 2) ^ G g := Nat.le_self_pow (by nlinarith) _
  have core_arithmetic_eq_lem_23628 : G g * G g ≤ (G g + 2) ^ 2 := by nlinarith
  rw [pow_add] at h2
  calc IsWittSubspaceLePred28 g a b ≤ 4 * (G g * G g) := h3.trans (Nat.mul_le_mul_left _ h4)
    _ ≤ (G g + 2) ^ G g * (G g + 2) ^ 2 := Nat.mul_le_mul (by nlinarith) core_arithmetic_eq_lem_23628
    _ ≤ G (G g) := h2


end WittSubspaceNs434

open WittSubspaceNs434 in
theorem witt_subspace_eq_lem_2804 : WittSubspaceNs434 := by
  intro G G' hL γ Φ B _ _ _ s 𝓜 φ _ κ l D g hM hg hκ
  refine ⟨SchemesCurvesNs32 𝓜 κ l D, ?_, ?_, ?_, ?_⟩
  · have hb : abs_eq_lem_1468 κ ≤ g * (g * g + g) := witt_subspace_le_lem_798 (by have := hM.1; omega) (by omega) hκ
    have hle : IsWittSubspaceLePred28 g (l + D + 2) (abs_eq_lem_1468 κ) ≤ G' g :=
      Lift.le hL (i := 2) (witt_subspace_le_lem_1276 hL.1 (by omega) hb) (by norm_num)
    obtain ⟨h1, h2, h3, h4⟩ := witt_subspace_prop_lem_866 hM κ (l := l) (D := D) (by omega) (by omega) hκ
    exact ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 hle h1, witt_subspace_prop_of_mvpoly_poly_lem_18 hle h2, fun f i => witt_subspace_prop_of_mvpoly_poly_lem_18 hle (h3 f i),
      fun f => witt_subspace_prop_of_mvpoly_poly_lem_18 hle (h4 f)⟩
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

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
