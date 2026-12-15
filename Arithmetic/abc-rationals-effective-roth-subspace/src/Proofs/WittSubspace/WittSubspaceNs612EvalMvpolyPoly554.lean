import Proofs.WittSubspace.WittSubspaceNs612WittSubspaceNs338

noncomputable section

namespace ExplicitBounds.WittSubspaceNs612

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

variable {γ Φ B : Type} {s : ℕ}

namespace WittSubspaceEvalNs10

def mvpolyPolyDef_554 : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  (MvPolynomial.rename (Sum.map id Sum.inl)).toRingHom

def mvpolyPolyDef_566 (j : Bool) : MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  MvPolynomial.X (.inr (.inr j))

def mvpolyPolyDerivDef (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  mvpolyPolyDef_554 dl ^ a * (mvpolyPolyDef_566 false * mvpolyPolyDef_566 true) ^ (b + 1)

def coreArithmeticDef_472 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b k : ℕ) (j : Bool) (z : ℤ)
    (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  .C (mvpolyPolyDef_554 dl ^ (a - k) * mvpolyPolyDef_566 (!j) ^ (b + 1) * mvpolyPolyDef_566 j ^ ((b : ℤ) + 1 + z).toNat) * P

def mvpolyPolyAbsDef_60 (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) (g : Φ) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  (𝓜.el g).map mvpolyPolyDef_554

def mvpolyPolyAbsDef_46 (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) (a b : ℕ) (κ : WittSubspaceNs338 Φ B s) :
    TowerConstants Φ s → Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)
  | .inl none => coreArithmeticDef_472 𝓜.dl a b 1 κ.side 0 (mvpolyPolyAbsDef_60 𝓜 (𝓜.inv κ.top))
  | .inl (some g) => coreArithmeticDef_472 𝓜.dl a b 2 κ.side 0 (mvpolyPolyAbsDef_60 𝓜 g * mvpolyPolyAbsDef_60 𝓜 (𝓜.inv κ.top))
  | .inr (.inl none) => coreArithmeticDef_472 𝓜.dl a b 0 κ.side 1 1
  | .inr (.inl (some i)) => coreArithmeticDef_472 𝓜.dl a b 1 κ.side (-κ.e i) (mvpolyPolyAbsDef_60 𝓜 (𝓜.fr κ.frame i))
  | .inr (.inr i) =>
    coreArithmeticDef_472 𝓜.dl a b 1 κ.side (κ.e i + κ.ε) (mvpolyPolyAbsDef_60 𝓜 (𝓜.inv (𝓜.fr κ.frame i)))

def mvpolyPolyDef_192 (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) (l D a b : ℕ) (κ : WittSubspaceNs338 Φ B s) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  coreArithmeticDef_472 𝓜.dl a b (l + D) κ.side (-(κ.N : ℤ)) (mvpolyPolyAbsDef_60 𝓜 (𝓜.absDef_232 κ.frame) ^ l * mvpolyPolyAbsDef_60 𝓜 κ.top ^ D)

def abs_eq_lem_1468 {φ : Type} [Fintype φ] (κ : φ → WittSubspaceNs338 Φ B s) : ℕ :=
  ∑ f, (∑ i, ((κ f).e i).natAbs + (κ f).N)

def SchemesCurvesNs32 (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) {φ : Type} [Fintype φ] (κ : φ → WittSubspaceNs338 Φ B s)
    (l D : ℕ) : WittSubspaceNs526 γ (Fin s ⊕ Bool) (TowerConstants Φ s) φ where
  D := mvpolyPolyDerivDef 𝓜.dl (l + D + 2) (abs_eq_lem_1468 κ)
  W := 𝓜.W.map mvpolyPolyDef_554
  z f := mvpolyPolyAbsDef_46 𝓜 (l + D + 2) (abs_eq_lem_1468 κ) (κ f)
  β f := mvpolyPolyDef_192 𝓜 l D (l + D + 2) (abs_eq_lem_1468 κ) (κ f)
  monic := 𝓜.monic.1.map _

private theorem sum_le_lem_538 {φ : Type} [Fintype φ] (κ : φ → WittSubspaceNs338 Φ B s) (f : φ) :
    ∑ i, ((κ f).e i).natAbs + (κ f).N ≤ abs_eq_lem_1468 κ :=
  Finset.single_le_sum (f := fun f => ∑ i, ((κ f).e i).natAbs + (κ f).N)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)

theorem witt_subspace_le_lem_178 {φ : Type} [Fintype φ] (κ : φ → WittSubspaceNs338 Φ B s) (f : φ)
    (i : Fin s) : ((κ f).e i).natAbs ≤ abs_eq_lem_1468 κ :=
  ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
    (Nat.le_add_right _ _)).trans (sum_le_lem_538 κ f)

theorem witt_subspace_le_lem_430 {φ : Type} [Fintype φ] (κ : φ → WittSubspaceNs338 Φ B s) (f : φ) :
    (κ f).N ≤ abs_eq_lem_1468 κ :=
  (Nat.le_add_left _ _).trans (sum_le_lem_538 κ f)

section Eval

variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ Bool → S) (Θ : S)

private theorem witt_subspace_eq_of_mvpoly_poly_lem_18 (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    mvpolyPolyDef_56 c x (mvpolyPolyDef_554 q) = mvpolyPolyDef_56 c (x ∘ Sum.inl) q := by
  simp [mvpolyPolyDef_56, mvpolyPolyDef_554, MvPolynomial.eval₂_rename, Sum.elim_comp_map]

private theorem mvpoly_poly_eq_lem_602 (j : Bool) : mvpolyPolyDef_56 c x (mvpolyPolyDef_566 j) = x (.inr j) := by
  simp [mvpolyPolyDef_56, mvpolyPolyDef_566]

theorem witt_subspace_eq_of_mvpoly_poly_lem_352 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) :
    mvpolyPolyDef_56 c x (mvpolyPolyDerivDef dl a b) =
      mvpolyPolyDef_56 c (x ∘ Sum.inl) dl ^ a * (x (.inr false) * x (.inr true)) ^ (b + 1) := by
  simp [mvpolyPolyDerivDef, witt_subspace_eq_of_mvpoly_poly_lem_18, mvpoly_poly_eq_lem_602]

private theorem witt_subspace_eq_of_mvpoly_poly_lem_206 (P P' : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) :
    mvpolyPolyDef_1012 c x Θ (P * P') = mvpolyPolyDef_1012 c x Θ P * mvpolyPolyDef_1012 c x Θ P' :=
  Polynomial.eval₂_mul _ _

private theorem witt_subspace_eq_of_mvpoly_poly_lem_472 (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ))
    (n : ℕ) :
    mvpolyPolyDef_1012 c x Θ (P ^ n) = mvpolyPolyDef_1012 c x Θ P ^ n :=
  Polynomial.eval₂_pow _ _ _

theorem witt_subspace_eq_of_mvpoly_poly_lem_46 (P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    mvpolyPolyDef_1012 c x Θ (P.map mvpolyPolyDef_554) = mvpolyPolyDef_1012 c (x ∘ Sum.inl) Θ P := by
  rw [mvpolyPolyDef_1012, Polynomial.eval₂_map]
  exact congrArg (Polynomial.eval₂ · Θ P) (RingHom.ext (witt_subspace_eq_of_mvpoly_poly_lem_18 c x))

variable {c x Θ}

private theorem witt_subspace_eq_of_mvpoly_poly_lem_158 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j)
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ) {a b k : ℕ} (j : Bool) {z : ℤ}
    (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) (w : S) (hk : k ≤ a) (hz : -z ≤ b)
    (hP : mvpolyPolyDef_1012 c x Θ P = mvpolyPolyDef_56 c (x ∘ Sum.inl) dl ^ k * w) :
    mvpolyPolyDef_1012 c x Θ (coreArithmeticDef_472 dl a b k j z P) =
      mvpolyPolyDef_56 c x (mvpolyPolyDerivDef dl a b) * (w * ((u j ^ z : Sˣ) : S)) := by
  obtain ⟨r, rfl⟩ : ∃ r, a = k + r := ⟨a - k, by omega⟩
  have hu : (u j : S) ^ ((b : ℤ) + 1 + z).toNat = ((u j ^ z : Sˣ) : S) * (u j : S) ^ (b + 1) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
      ← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg (by omega)]
    push_cast; ring_nf
  rw [coreArithmeticDef_472, witt_subspace_eq_of_mvpoly_poly_lem_206, hP, mvpolyPolyDef_1012, Polynomial.eval₂_C, witt_subspace_eq_of_mvpoly_poly_lem_352]
  simp only [map_mul, map_pow, witt_subspace_eq_of_mvpoly_poly_lem_18, mvpoly_poly_eq_lem_602, hx,
    Nat.add_sub_cancel_left, hu]
  cases j <;> simp only [Bool.not_false, Bool.not_true] <;> ring

variable (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) {v : Φ → S}
  (core_arithmetic_eq_lem_15176 : ∀ f, mvpolyPolyDef_56 c (x ∘ Sum.inl) 𝓜.dl * v f =
    mvpolyPolyDef_1012 c (x ∘ Sum.inl) Θ (𝓜.el f))
include core_arithmetic_eq_lem_15176

private theorem witt_subspace_eq_lem_1360 (g : Φ) :
    mvpolyPolyDef_1012 c x Θ (mvpolyPolyAbsDef_60 𝓜 g) = mvpolyPolyDef_56 c (x ∘ Sum.inl) 𝓜.dl * v g := by
  rw [mvpolyPolyAbsDef_60, witt_subspace_eq_of_mvpoly_poly_lem_46, core_arithmetic_eq_lem_15176]

theorem witt_subspace_eq_lem_424 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {a b : ℕ}
    (κ : WittSubspaceNs338 Φ B s) (ha : 2 ≤ a) (hb : ∀ i, (κ.e i).natAbs ≤ b) (i : TowerConstants Φ s) :
    mvpolyPolyDef_1012 c x Θ (mvpolyPolyAbsDef_46 𝓜 a b κ i) =
      mvpolyPolyDef_56 c x (mvpolyPolyDerivDef 𝓜.dl a b) * κ.tower 𝓜 v u i := by
  have hl := witt_subspace_eq_lem_1360 𝓜 core_arithmetic_eq_lem_15176
  rcases i with (_ | g) | (_ | i) | i
  · exact (witt_subspace_eq_of_mvpoly_poly_lem_158 u hx _ _ _ (v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [hl, pow_one])).trans (by simp [WittSubspaceNs338.tower])
  · exact (witt_subspace_eq_of_mvpoly_poly_lem_158 u hx _ _ _ (v g * v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [witt_subspace_eq_of_mvpoly_poly_lem_206, hl, hl]; ring)).trans
      (by simp [WittSubspaceNs338.tower])
  · exact (witt_subspace_eq_of_mvpoly_poly_lem_158 u hx _ _ _ 1 (by omega) (by omega)
      (by simp [mvpolyPolyDef_1012])).trans (by simp [WittSubspaceNs338.tower])
  · exact witt_subspace_eq_of_mvpoly_poly_lem_158 u hx _ _ _ (v (𝓜.fr κ.frame i)) (by omega)
      (by have := hb i; omega) (by rw [hl, pow_one])
  · exact witt_subspace_eq_of_mvpoly_poly_lem_158 u hx _ _ _ (v (𝓜.inv (𝓜.fr κ.frame i))) (by omega)
      (by have := hb i; omega) (by rw [hl, pow_one])

theorem witt_subspace_eq_lem_166 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {l D a b : ℕ}
    (κ : WittSubspaceNs338 Φ B s) (ha : l + D ≤ a) (hN : κ.N ≤ b) :
    mvpolyPolyDef_1012 c x Θ (mvpolyPolyDef_192 𝓜 l D a b κ) =
      mvpolyPolyDef_56 c x (mvpolyPolyDerivDef 𝓜.dl a b) * κ.wittSubspaceDef_534 𝓜 l D v u := by
  refine (witt_subspace_eq_of_mvpoly_poly_lem_158 u hx _ _ _ (v (𝓜.absDef_232 κ.frame) ^ l * v κ.top ^ D) ha (by omega)
    ?_).trans (by simp [WittSubspaceNs338.wittSubspaceDef_534, zpow_neg, inv_pow])
  rw [witt_subspace_eq_of_mvpoly_poly_lem_206, witt_subspace_eq_of_mvpoly_poly_lem_472, witt_subspace_eq_of_mvpoly_poly_lem_472,
    witt_subspace_eq_lem_1360 𝓜 core_arithmetic_eq_lem_15176, witt_subspace_eq_lem_1360 𝓜 core_arithmetic_eq_lem_15176]
  ring

end Eval

end WittSubspaceEvalNs10

open WittSubspaceEvalNs10 in
theorem witt_prime_prop_lem (γ Φ B : Type) (s : ℕ) (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) (φ : Type)
    [Finite φ] (κ : φ → WittSubspaceNs338 Φ B s) (l D : ℕ) :
    ∃ 𝒜 : WittSubspaceNs526 γ (Fin s ⊕ Bool) (TowerConstants Φ s) φ,
      (∀ I, IsMvpolyPolyPropPred122 𝓜 I → 𝒜.ConvexMeasureNs2102 I) ∧
      (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (f : φ) Q R,
        (κ f).PolynomialRingsNs232 𝓜 l D p n c Q R → 𝒜.IsMvpolyPolySumExistsPred8 p n c f Q R) ∧
      ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
        mvpolyPolyDef_56 c t 𝓜.dl ≠ 0 → mvpolyPolyDef_1012 c t ϑ 𝓜.W = 0 →
        (∀ f, mvpolyPolyDef_56 c t 𝓜.dl * v f = mvpolyPolyDef_1012 c t ϑ (𝓜.el f)) →
        let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
        mvpolyPolyDef_56 c x 𝒜.D ≠ 0 ∧ mvpolyPolyDef_1012 c x ϑ 𝒜.W = 0 ∧
          (∀ f i, mvpolyPolyDef_1012 c x ϑ (𝒜.z f i) / mvpolyPolyDef_56 c x 𝒜.D =
            (κ f).tower 𝓜 v u i) ∧
          ∀ f, mvpolyPolyDef_1012 c x ϑ (𝒜.β f) / mvpolyPolyDef_56 c x 𝒜.D =
            (κ f).wittSubspaceDef_534 𝓜 l D v u := by
  have := Fintype.ofFinite φ
  refine ⟨SchemesCurvesNs32 𝓜 κ l D, fun I hI S _ c x Θ hc hD hW => ?_, ?_, ?_⟩
  · have hd : mvpolyPolyDef_56 c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD <| by
      change mvpolyPolyDef_56 c x (mvpolyPolyDerivDef _ _ _) = 0
      rw [witt_subspace_eq_of_mvpoly_poly_lem_352, h, zero_pow (by omega), zero_mul]
    have hW' : mvpolyPolyDef_1012 c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rwa [← witt_subspace_eq_of_mvpoly_poly_lem_46]
    have h := (hI S c (x ∘ Sum.inl) Θ
      (fun f => (mvpolyPolyDef_56 c (x ∘ Sum.inl) 𝓜.dl)⁻¹ *
        mvpolyPolyDef_1012 c (x ∘ Sum.inl) Θ (𝓜.el f))
      hc (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    change mvpolyPolyDef_1012 c x Θ (Polynomial.derivative (𝓜.W.map mvpolyPolyDef_554)) ≠ 0
    rw [Polynomial.derivative_map, witt_subspace_eq_of_mvpoly_poly_lem_46]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW IsConvexMeasureExistsPred82 hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S).injective p
    have h_step_hyp_36800 : IsUnit (mvpolyPolyDef_56 c' x (SchemesCurvesNs32 𝓜 κ l D).D) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have h_step_hyp_59710 : IsUnit (mvpolyPolyDef_56 c' x (mvpolyPolyDerivDef _ _ _)) := h_step_hyp_36800
    rw [witt_subspace_eq_of_mvpoly_poly_lem_352, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega),
      IsUnit.mul_iff] at h_step_hyp_59710
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := h_step_hyp_59710
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    let u j := (hxu j).unit
    let v f := ↑U⁻¹ * mvpolyPolyDef_1012 c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have core_arithmetic_eq_lem_15176 : ∀ f, mvpolyPolyDef_56 c' (x ∘ Sum.inl) 𝓜.dl * v f =
        mvpolyPolyDef_1012 c' (x ∘ Sum.inl) Θ (𝓜.el f) :=
      fun f => by rw [← hU]; exact U.mul_inv_cancel_left _
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    have hZ' : Z = (κ f).tower 𝓜 v u := funext fun i => h_step_hyp_36800.mul_left_cancel <| (IsConvexMeasureExistsPred82 i).trans <|
      witt_subspace_eq_lem_424 𝓜 core_arithmetic_eq_lem_15176 u hx (κ f) (by omega) (witt_subspace_le_lem_178 κ f) i
    have hβ' : β = (κ f).wittSubspaceDef_534 𝓜 l D v u := h_step_hyp_36800.mul_left_cancel <| hβ.trans <|
      witt_subspace_eq_lem_166 𝓜 core_arithmetic_eq_lem_15176 u hx (κ f) (by omega) (witt_subspace_le_lem_430 κ f)
    rw [hZ', hβ']
    exact hF S (x ∘ Sum.inl) Θ v u (hU ▸ U.isUnit) (by rwa [← witt_subspace_eq_of_mvpoly_poly_lem_46]) core_arithmetic_eq_lem_15176
  · intro F _ c t ϑ v u hdl hW core_arithmetic_eq_lem_15176 x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have hv' : ∀ f, mvpolyPolyDef_56 c (x ∘ Sum.inl) 𝓜.dl * v f =
        mvpolyPolyDef_1012 c (x ∘ Sum.inl) ϑ (𝓜.el f) := core_arithmetic_eq_lem_15176
    have hD : mvpolyPolyDef_56 c x (SchemesCurvesNs32 𝓜 κ l D).D ≠ 0 := by
      change mvpolyPolyDef_56 c x (mvpolyPolyDerivDef _ _ _) ≠ 0
      rw [witt_subspace_eq_of_mvpoly_poly_lem_352, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl) <|
        pow_ne_zero _ (mul_ne_zero (u _).ne_zero (u _).ne_zero)
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · change mvpolyPolyDef_1012 c x ϑ (𝓜.W.map mvpolyPolyDef_554) = 0
      rw [witt_subspace_eq_of_mvpoly_poly_lem_46]
      exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact witt_subspace_eq_lem_424 𝓜 hv' u hx (κ f) (by omega) (witt_subspace_le_lem_178 κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact witt_subspace_eq_lem_166 𝓜 hv' u hx (κ f) (by omega) (witt_subspace_le_lem_430 κ f)

end ExplicitBounds.WittSubspaceNs612

end
