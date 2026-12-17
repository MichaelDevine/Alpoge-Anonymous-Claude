import Proofs.WittVector.WittNumberFieldPlaceDefs5

noncomputable section

namespace aux_sym_4781.aux_sym_5681

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450

variable {γ Φ B : Type} {s : ℕ}

namespace AuxNs4618

def mvpolyDef_127 : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  (MvPolynomial.rename (Sum.map id Sum.inl)).toRingHom

def mvpolyDef_131 (j : Bool) : MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  MvPolynomial.X (.inr (.inr j))

def aux_decl_84 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  mvpolyDef_127 dl ^ a * (mvpolyDef_131 false * mvpolyDef_131 true) ^ (b + 1)

def aux_sym_1845 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b k : ℕ) (j : Bool) (z : ℤ)
    (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  .C (mvpolyDef_127 dl ^ (a - k) * mvpolyDef_131 (!j) ^ (b + 1) * mvpolyDef_131 j ^ ((b : ℤ) + 1 + z).toNat) * P

def mvpolyPolyDef_25 (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B) (g : Φ) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  (𝓜.el g).map mvpolyDef_127

def mvpolyPolyDef_20 (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B) (a b : ℕ) (κ : AuxNs2085 Φ B s) :
    AuxStruct14 Φ s → Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)
  | .inl none => aux_sym_1845 𝓜.dl a b 1 κ.side 0 (mvpolyPolyDef_25 𝓜 (𝓜.inv κ.top))
  | .inl (some g) => aux_sym_1845 𝓜.dl a b 2 κ.side 0 (mvpolyPolyDef_25 𝓜 g * mvpolyPolyDef_25 𝓜 (𝓜.inv κ.top))
  | .inr (.inl none) => aux_sym_1845 𝓜.dl a b 0 κ.side 1 1
  | .inr (.inl (some i)) => aux_sym_1845 𝓜.dl a b 1 κ.side (-κ.e i) (mvpolyPolyDef_25 𝓜 (𝓜.fr κ.frame i))
  | .inr (.inr i) =>
    aux_sym_1845 𝓜.dl a b 1 κ.side (κ.e i + κ.ε) (mvpolyPolyDef_25 𝓜 (𝓜.inv (𝓜.fr κ.frame i)))

def mvpolyPolyDef_5 (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B) (l D a b : ℕ) (κ : AuxNs2085 Φ B s) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  aux_sym_1845 𝓜.dl a b (l + D) κ.side (-(κ.N : ℤ)) (mvpolyPolyDef_25 𝓜 (𝓜.aux_sym_4184 κ.frame) ^ l * mvpolyPolyDef_25 𝓜 κ.top ^ D)

def aux_decl_993 {φ : Type} [Fintype φ] (κ : φ → AuxNs2085 Φ B s) : ℕ :=
  ∑ f, (∑ i, ((κ f).e i).natAbs + (κ f).N)

def AuxNs334 (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B) {φ : Type} [Fintype φ] (κ : φ → AuxNs2085 Φ B s)
    (l D : ℕ) : AuxNs3197 γ (Fin s ⊕ Bool) (AuxStruct14 Φ s) φ where
  D := aux_decl_84 𝓜.dl (l + D + 2) (aux_decl_993 κ)
  W := 𝓜.W.map mvpolyDef_127
  z f := mvpolyPolyDef_20 𝓜 (l + D + 2) (aux_decl_993 κ) (κ f)
  β f := mvpolyPolyDef_5 𝓜 l D (l + D + 2) (aux_decl_993 κ) (κ f)
  monic := 𝓜.monic.1.map _

private theorem sum_le_lem_157 {φ : Type} [Fintype φ] (κ : φ → AuxNs2085 Φ B s) (f : φ) :
    ∑ i, ((κ f).e i).natAbs + (κ f).N ≤ aux_decl_993 κ :=
  Finset.single_le_sum (f := fun f => ∑ i, ((κ f).e i).natAbs + (κ f).N)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)

theorem aux_le_lem_1475 {φ : Type} [Fintype φ] (κ : φ → AuxNs2085 Φ B s) (f : φ)
    (i : Fin s) : ((κ f).e i).natAbs ≤ aux_decl_993 κ :=
  ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
    (Nat.le_add_right _ _)).trans (sum_le_lem_157 κ f)

theorem aux_le_lem_3511 {φ : Type} [Fintype φ] (κ : φ → AuxNs2085 Φ B s) (f : φ) :
    (κ f).N ≤ aux_decl_993 κ :=
  (Nat.le_add_left _ _).trans (sum_le_lem_157 κ f)

section Eval

variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ Bool → S) (Θ : S)

private theorem eq_of_mvpoly_lem_5 (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aux_sym_416 c x (mvpolyDef_127 q) = aux_sym_416 c (x ∘ Sum.inl) q := by
  simp [aux_sym_416, mvpolyDef_127, MvPolynomial.eval₂_rename, Sum.elim_comp_map]

private theorem aux_eq_lem_3747 (j : Bool) : aux_sym_416 c x (mvpolyDef_131 j) = x (.inr j) := by
  simp [aux_sym_416, mvpolyDef_131]

theorem of_mvpoly_lem_329 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) :
    aux_sym_416 c x (aux_decl_84 dl a b) =
      aux_sym_416 c (x ∘ Sum.inl) dl ^ a * (x (.inr false) * x (.inr true)) ^ (b + 1) := by
  simp [aux_decl_84, eq_of_mvpoly_lem_5, aux_eq_lem_3747]

private theorem eq_of_mvpoly_poly_lem_28 (P P' : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) :
    mvpolyPolyEvalDef_8 c x Θ (P * P') = mvpolyPolyEvalDef_8 c x Θ P * mvpolyPolyEvalDef_8 c x Θ P' :=
  Polynomial.eval₂_mul _ _

private theorem eq_of_mvpoly_poly_lem_60 (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ))
    (n : ℕ) :
    mvpolyPolyEvalDef_8 c x Θ (P ^ n) = mvpolyPolyEvalDef_8 c x Θ P ^ n :=
  Polynomial.eval₂_pow _ _ _

theorem eq_of_mvpoly_poly_lem_5 (P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    mvpolyPolyEvalDef_8 c x Θ (P.map mvpolyDef_127) = mvpolyPolyEvalDef_8 c (x ∘ Sum.inl) Θ P := by
  rw [mvpolyPolyEvalDef_8, Polynomial.eval₂_map]
  exact congrArg (Polynomial.eval₂ · Θ P) (RingHom.ext (eq_of_mvpoly_lem_5 c x))

variable {c x Θ}

private theorem of_mvpoly_poly_lem_37 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j)
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ) {a b k : ℕ} (j : Bool) {z : ℤ}
    (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) (w : S) (hk : k ≤ a) (hz : -z ≤ b)
    (hP : mvpolyPolyEvalDef_8 c x Θ P = aux_sym_416 c (x ∘ Sum.inl) dl ^ k * w) :
    mvpolyPolyEvalDef_8 c x Θ (aux_sym_1845 dl a b k j z P) =
      aux_sym_416 c x (aux_decl_84 dl a b) * (w * ((u j ^ z : Sˣ) : S)) := by
  obtain ⟨r, rfl⟩ : ∃ r, a = k + r := ⟨a - k, by omega⟩
  have hu : (u j : S) ^ ((b : ℤ) + 1 + z).toNat = ((u j ^ z : Sˣ) : S) * (u j : S) ^ (b + 1) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
      ← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg (by omega)]
    push_cast; ring_nf
  rw [aux_sym_1845, eq_of_mvpoly_poly_lem_28, hP, mvpolyPolyEvalDef_8, Polynomial.eval₂_C, of_mvpoly_lem_329]
  simp only [map_mul, map_pow, eq_of_mvpoly_lem_5, aux_eq_lem_3747, hx,
    Nat.add_sub_cancel_left, hu]
  cases j <;> simp only [Bool.not_false, Bool.not_true] <;> ring

variable (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B) {v : Φ → S}
  (aux_sym_6589 : ∀ f, aux_sym_416 c (x ∘ Sum.inl) 𝓜.dl * v f =
    mvpolyPolyEvalDef_8 c (x ∘ Sum.inl) Θ (𝓜.el f))
include aux_sym_6589

private theorem aux_eq_lem_6419 (g : Φ) :
    mvpolyPolyEvalDef_8 c x Θ (mvpolyPolyDef_25 𝓜 g) = aux_sym_416 c (x ∘ Sum.inl) 𝓜.dl * v g := by
  rw [mvpolyPolyDef_25, eq_of_mvpoly_poly_lem_5, aux_sym_6589]

theorem aux_lem_4375 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {a b : ℕ}
    (κ : AuxNs2085 Φ B s) (ha : 2 ≤ a) (hb : ∀ i, (κ.e i).natAbs ≤ b) (i : AuxStruct14 Φ s) :
    mvpolyPolyEvalDef_8 c x Θ (mvpolyPolyDef_20 𝓜 a b κ i) =
      aux_sym_416 c x (aux_decl_84 𝓜.dl a b) * κ.aux_sym_8097 𝓜 v u i := by
  have hl := aux_eq_lem_6419 𝓜 aux_sym_6589
  rcases i with (_ | g) | (_ | i) | i
  · exact (of_mvpoly_poly_lem_37 u hx _ _ _ (v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [hl, pow_one])).trans (by simp [AuxNs2085.aux_sym_8097])
  · exact (of_mvpoly_poly_lem_37 u hx _ _ _ (v g * v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [eq_of_mvpoly_poly_lem_28, hl, hl]; ring)).trans
      (by simp [AuxNs2085.aux_sym_8097])
  · exact (of_mvpoly_poly_lem_37 u hx _ _ _ 1 (by omega) (by omega)
      (by simp [mvpolyPolyEvalDef_8])).trans (by simp [AuxNs2085.aux_sym_8097])
  · exact of_mvpoly_poly_lem_37 u hx _ _ _ (v (𝓜.fr κ.frame i)) (by omega)
      (by have := hb i; omega) (by rw [hl, pow_one])
  · exact of_mvpoly_poly_lem_37 u hx _ _ _ (v (𝓜.inv (𝓜.fr κ.frame i))) (by omega)
      (by have := hb i; omega) (by rw [hl, pow_one])

theorem aux_lem_1883 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {l D a b : ℕ}
    (κ : AuxNs2085 Φ B s) (ha : l + D ≤ a) (hN : κ.N ≤ b) :
    mvpolyPolyEvalDef_8 c x Θ (mvpolyPolyDef_5 𝓜 l D a b κ) =
      aux_sym_416 c x (aux_decl_84 𝓜.dl a b) * κ.aux_sym_5421 𝓜 l D v u := by
  refine (of_mvpoly_poly_lem_37 u hx _ _ _ (v (𝓜.aux_sym_4184 κ.frame) ^ l * v κ.top ^ D) ha (by omega)
    ?_).trans (by simp [AuxNs2085.aux_sym_5421, zpow_neg, inv_pow])
  rw [eq_of_mvpoly_poly_lem_28, eq_of_mvpoly_poly_lem_60, eq_of_mvpoly_poly_lem_60,
    aux_eq_lem_6419 𝓜 aux_sym_6589, aux_eq_lem_6419 𝓜 aux_sym_6589]
  ring

end Eval

end AuxNs4618

open AuxNs4618 in
theorem witt_prime_ne_zero_lem_2 (γ Φ B : Type) (s : ℕ) (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B) (φ : Type)
    [Finite φ] (κ : φ → AuxNs2085 Φ B s) (l D : ℕ) :
    ∃ 𝒜 : AuxNs3197 γ (Fin s ⊕ Bool) (AuxStruct14 Φ s) φ,
      (∀ I, mvpolyPolyIdealDef_13 𝓜 I → 𝒜.AuxNs6535 I) ∧
      (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)) (f : φ) Q R,
        (κ f).AuxNs781 𝓜 l D p n c Q R → 𝒜.auxDef_3387 p n c f Q R) ∧
      ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
        aux_sym_416 c t 𝓜.dl ≠ 0 → mvpolyPolyEvalDef_8 c t ϑ 𝓜.W = 0 →
        (∀ f, aux_sym_416 c t 𝓜.dl * v f = mvpolyPolyEvalDef_8 c t ϑ (𝓜.el f)) →
        let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
        aux_sym_416 c x 𝒜.D ≠ 0 ∧ mvpolyPolyEvalDef_8 c x ϑ 𝒜.W = 0 ∧
          (∀ f i, mvpolyPolyEvalDef_8 c x ϑ (𝒜.z f i) / aux_sym_416 c x 𝒜.D =
            (κ f).aux_sym_8097 𝓜 v u i) ∧
          ∀ f, mvpolyPolyEvalDef_8 c x ϑ (𝒜.β f) / aux_sym_416 c x 𝒜.D =
            (κ f).aux_sym_5421 𝓜 l D v u := by
  have := Fintype.ofFinite φ
  refine ⟨AuxNs334 𝓜 κ l D, fun I hI S _ c x Θ hc hD hW => ?_, ?_, ?_⟩
  · have hd : aux_sym_416 c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD <| by
      change aux_sym_416 c x (aux_decl_84 _ _ _) = 0
      rw [of_mvpoly_lem_329, h, zero_pow (by omega), zero_mul]
    have hW' : mvpolyPolyEvalDef_8 c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rwa [← eq_of_mvpoly_poly_lem_5]
    have h := (hI S c (x ∘ Sum.inl) Θ
      (fun f => (aux_sym_416 c (x ∘ Sum.inl) 𝓜.dl)⁻¹ *
        mvpolyPolyEvalDef_8 c (x ∘ Sum.inl) Θ (𝓜.el f))
      hc (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    change mvpolyPolyEvalDef_8 c x Θ (Polynomial.derivative (𝓜.W.map mvpolyDef_127)) ≠ 0
    rw [Polynomial.derivative_map, eq_of_mvpoly_poly_lem_5]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW aux_sym_5944 hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) S).injective p
    have h_step_32482 : IsUnit (aux_sym_416 c' x (AuxNs334 𝓜 κ l D).D) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have h_step_52837 : IsUnit (aux_sym_416 c' x (aux_decl_84 _ _ _)) := h_step_32482
    rw [of_mvpoly_lem_329, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega),
      IsUnit.mul_iff] at h_step_52837
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := h_step_52837
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    let u j := (hxu j).unit
    let v f := ↑U⁻¹ * mvpolyPolyEvalDef_8 c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have aux_sym_6589 : ∀ f, aux_sym_416 c' (x ∘ Sum.inl) 𝓜.dl * v f =
        mvpolyPolyEvalDef_8 c' (x ∘ Sum.inl) Θ (𝓜.el f) :=
      fun f => by rw [← hU]; exact U.mul_inv_cancel_left _
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    have hZ' : Z = (κ f).aux_sym_8097 𝓜 v u := funext fun i => h_step_32482.mul_left_cancel <| (aux_sym_5944 i).trans <|
      aux_lem_4375 𝓜 aux_sym_6589 u hx (κ f) (by omega) (aux_le_lem_1475 κ f) i
    have hβ' : β = (κ f).aux_sym_5421 𝓜 l D v u := h_step_32482.mul_left_cancel <| hβ.trans <|
      aux_lem_1883 𝓜 aux_sym_6589 u hx (κ f) (by omega) (aux_le_lem_3511 κ f)
    rw [hZ', hβ']
    exact hF S (x ∘ Sum.inl) Θ v u (hU ▸ U.isUnit) (by rwa [← eq_of_mvpoly_poly_lem_5]) aux_sym_6589
  · intro F _ c t ϑ v u hdl hW aux_sym_6589 x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have hv' : ∀ f, aux_sym_416 c (x ∘ Sum.inl) 𝓜.dl * v f =
        mvpolyPolyEvalDef_8 c (x ∘ Sum.inl) ϑ (𝓜.el f) := aux_sym_6589
    have hD : aux_sym_416 c x (AuxNs334 𝓜 κ l D).D ≠ 0 := by
      change aux_sym_416 c x (aux_decl_84 _ _ _) ≠ 0
      rw [of_mvpoly_lem_329, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl) <|
        pow_ne_zero _ (mul_ne_zero (u _).ne_zero (u _).ne_zero)
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · change mvpolyPolyEvalDef_8 c x ϑ (𝓜.W.map mvpolyDef_127) = 0
      rw [eq_of_mvpoly_poly_lem_5]
      exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact aux_lem_4375 𝓜 hv' u hx (κ f) (by omega) (aux_le_lem_1475 κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact aux_lem_1883 𝓜 hv' u hx (κ f) (by omega) (aux_le_lem_3511 κ f)

end aux_sym_4781.aux_sym_5681

end
