module
public import Proofs.WittVector.WittNumberFieldPlaceDefs2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_286
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)

namespace WittMvpolyNs4
variable {γ Φ B : Type} {s : ℕ}

abbrev auxDef_2024 : γ ⊕ Fin s → γ ⊕ (Fin s ⊕ Bool) := Sum.map id Sum.inl

def mvpolyDef_127 : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  (MvPolynomial.rename (auxDef_2024 (γ := γ) (s := s))).toRingHom

def mvpolyDef_131 (j : Bool) : MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ := MvPolynomial.X (Sum.inr (Sum.inr j))

def aux_decl_84 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) : MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  mvpolyDef_127 dl ^ a * (mvpolyDef_131 false * mvpolyDef_131 true) ^ (b + 1)

def aux_sym_1845 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b k : ℕ) (j : Bool) (z : ℤ)
    (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  Polynomial.C (mvpolyDef_127 dl ^ (a - k) * mvpolyDef_131 (!j) ^ (b + 1) * mvpolyDef_131 j ^ ((b : ℤ) + 1 + z).toNat) * P

def mvpolyPolyDef_25 (𝓜 : AuxNs400 γ s Φ B) (g : Φ) : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) := (𝓜.el g).map mvpolyDef_127

def mvpolyPolyDef_20 (𝓜 : AuxNs400 γ s Φ B) (a b : ℕ) (κ : aux_sym_371 Φ B s) :
    AuxStruct14 Φ s → Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)
  | .inl none => aux_sym_1845 𝓜.dl a b 1 κ.side 0 (mvpolyPolyDef_25 𝓜 (𝓜.inv κ.top))
  | .inl (some g) => aux_sym_1845 𝓜.dl a b 2 κ.side 0 (mvpolyPolyDef_25 𝓜 g * mvpolyPolyDef_25 𝓜 (𝓜.inv κ.top))
  | .inr (.inl none) => aux_sym_1845 𝓜.dl a b 0 κ.side 1 1
  | .inr (.inl (some i)) => aux_sym_1845 𝓜.dl a b 1 κ.side (-κ.e i) (mvpolyPolyDef_25 𝓜 (𝓜.fr κ.frame i))
  | .inr (.inr i) => aux_sym_1845 𝓜.dl a b 1 κ.side (κ.e i + κ.ε) (mvpolyPolyDef_25 𝓜 (𝓜.inv (𝓜.fr κ.frame i)))

def mvpolyPolyDef_5 (𝓜 : AuxNs400 γ s Φ B) (l D a b : ℕ) (κ : aux_sym_371 Φ B s) : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  aux_sym_1845 𝓜.dl a b (l + D) κ.side (-(κ.N : ℤ)) (mvpolyPolyDef_25 𝓜 (𝓜.aux_sym_4184 κ.frame) ^ l * mvpolyPolyDef_25 𝓜 κ.top ^ D)

def aux_decl_993 {φ : Type} [Fintype φ] (κ : φ → aux_sym_371 Φ B s) : ℕ := ∑ f, (∑ i, ((κ f).e i).natAbs + (κ f).N)

def AuxNs334 (𝓜 : AuxNs400 γ s Φ B) {φ : Type} [Fintype φ] (κ : φ → aux_sym_371 Φ B s) (l D : ℕ) :
    aux_sym_280 γ (Fin s ⊕ Bool) (AuxStruct14 Φ s) φ where
  D := aux_decl_84 𝓜.dl (l + D + 2) (aux_decl_993 κ)
  W := 𝓜.W.map mvpolyDef_127
  z f := mvpolyPolyDef_20 𝓜 (l + D + 2) (aux_decl_993 κ) (κ f)
  β f := mvpolyPolyDef_5 𝓜 l D (l + D + 2) (aux_decl_993 κ) (κ f)
  monic := 𝓜.monic.1.map _

theorem aux_le_lem_1475 {φ : Type} [Fintype φ] (κ : φ → aux_sym_371 Φ B s) (f : φ) (i : Fin s) :
    ((κ f).e i).natAbs ≤ aux_decl_993 κ :=
  calc ((κ f).e i).natAbs ≤ ∑ i, ((κ f).e i).natAbs :=
        Finset.single_le_sum (f := fun i => ((κ f).e i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ ∑ i, ((κ f).e i).natAbs + (κ f).N := Nat.le_add_right _ _
    _ ≤ aux_decl_993 κ := Finset.single_le_sum (f := fun f => ∑ i, ((κ f).e i).natAbs + (κ f).N)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)

theorem aux_le_lem_3511 {φ : Type} [Fintype φ] (κ : φ → aux_sym_371 Φ B s) (f : φ) : (κ f).N ≤ aux_decl_993 κ :=
  (Nat.le_add_left _ _).trans (Finset.single_le_sum (f := fun f => ∑ i, ((κ f).e i).natAbs + (κ f).N)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ f))

section Eval
variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ Bool → S) (Θ : S)

theorem eq_of_mvpoly_lem_233 (q : MvPolynomial (γ ⊕ Fin s) ℤ) : aux_sym_636 c x (mvpolyDef_127 q) = aux_sym_636 c (x ∘ Sum.inl) q := by
  simp [aux_sym_636, mvpolyDef_127, MvPolynomial.eval₂_rename, Sum.elim_comp_map]

theorem aux_eq_lem_16541 (j : Bool) : aux_sym_636 c x (mvpolyDef_131 j) = x (.inr j) := by
  simp [aux_sym_636, mvpolyDef_131]

theorem of_mvpoly_lem_329 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) :
    aux_sym_636 c x (aux_decl_84 dl a b) = aux_sym_636 c (x ∘ Sum.inl) dl ^ a * (x (.inr false) * x (.inr true)) ^ (b + 1) := by
  simp [aux_decl_84, eq_of_mvpoly_lem_233, aux_eq_lem_16541]

theorem eq_of_mvpoly_poly_lem_15 (P P' : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) :
    mvpolyPolyEvalDef_14 c x Θ (P * P') = mvpolyPolyEvalDef_14 c x Θ P * mvpolyPolyEvalDef_14 c x Θ P' := by
  simp [mvpolyPolyEvalDef_14]

theorem eq_of_mvpoly_poly_lem_23 (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) (n : ℕ) :
    mvpolyPolyEvalDef_14 c x Θ (P ^ n) = mvpolyPolyEvalDef_14 c x Θ P ^ n := by
  rw [mvpolyPolyEvalDef_14, mvpolyPolyEvalDef_14, Polynomial.eval₂_pow]

theorem eq_of_mvpoly_poly_lem_5 (P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    mvpolyPolyEvalDef_14 c x Θ (P.map mvpolyDef_127) = mvpolyPolyEvalDef_14 c (x ∘ Sum.inl) Θ P := by
  rw [mvpolyPolyEvalDef_14, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext (eq_of_mvpoly_lem_233 c x)

variable {c x Θ}

theorem aux_lem_5882 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) (dl : MvPolynomial (γ ⊕ Fin s) ℤ) {a b k : ℕ}
    (j : Bool) {z : ℤ} (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) (w : S) (hk : k ≤ a) (hz : -z ≤ b)
    (hP : mvpolyPolyEvalDef_14 c x Θ P = aux_sym_636 c (x ∘ Sum.inl) dl ^ k * w) :
    mvpolyPolyEvalDef_14 c x Θ (aux_sym_1845 dl a b k j z P) = aux_sym_636 c x (aux_decl_84 dl a b) * (w * ((u j ^ z : Sˣ) : S)) := by
  obtain ⟨r, rfl⟩ : ∃ r, a = k + r := ⟨a - k, by omega⟩
  have hm : ((((b : ℤ) + 1 + z).toNat : ℕ) : ℤ) = z + ((b + 1 : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
  have hu : (u j : S) ^ ((b : ℤ) + 1 + z).toNat = ((u j ^ z : Sˣ) : S) * (u j : S) ^ (b + 1) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add, hm]
  rw [aux_sym_1845, eq_of_mvpoly_poly_lem_15, hP, mvpolyPolyEvalDef_14, Polynomial.eval₂_C, of_mvpoly_lem_329]
  simp only [map_mul, map_pow, eq_of_mvpoly_lem_233, aux_eq_lem_16541, hx, Nat.add_sub_cancel_left, hu]
  cases j <;> simp only [Bool.not_false, Bool.not_true] <;> ring

variable (𝓜 : AuxNs400 γ s Φ B) {v : Φ → S}
  (aux_sym_6589 : ∀ f, aux_sym_636 c (x ∘ Sum.inl) 𝓜.dl * v f = mvpolyPolyEvalDef_14 c (x ∘ Sum.inl) Θ (𝓜.el f))
include aux_sym_6589

theorem aux_eq_lem_15673 (g : Φ) : mvpolyPolyEvalDef_14 c x Θ (mvpolyPolyDef_25 𝓜 g) = aux_sym_636 c (x ∘ Sum.inl) 𝓜.dl * v g := by
  rw [mvpolyPolyDef_25, eq_of_mvpoly_poly_lem_5, aux_sym_6589]

theorem aux_lem_4375 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {a b : ℕ} (κ : aux_sym_371 Φ B s)
    (ha : 2 ≤ a) (hb : ∀ i, (κ.e i).natAbs ≤ b) (i : AuxStruct14 Φ s) :
    mvpolyPolyEvalDef_14 c x Θ (mvpolyPolyDef_20 𝓜 a b κ i) = aux_sym_636 c x (aux_decl_84 𝓜.dl a b) * κ.aux_sym_8097 𝓜 v u i := by
  rcases i with (_ | g) | (_ | i) | i
  · refine (aux_lem_5882 u hx 𝓜.dl κ.side _ (v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [aux_eq_lem_15673 𝓜 aux_sym_6589, pow_one])).trans ?_
    simp [aux_sym_371.aux_sym_8097]
  · refine (aux_lem_5882 u hx 𝓜.dl κ.side _ (v g * v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [eq_of_mvpoly_poly_lem_15, aux_eq_lem_15673 𝓜 aux_sym_6589, aux_eq_lem_15673 𝓜 aux_sym_6589]; ring)).trans ?_
    simp [aux_sym_371.aux_sym_8097]
  · refine (aux_lem_5882 u hx 𝓜.dl κ.side _ 1 (by omega) (by omega)
      (by simp [mvpolyPolyEvalDef_14])).trans ?_
    simp [aux_sym_371.aux_sym_8097]
  · have := hb i
    refine (aux_lem_5882 u hx 𝓜.dl κ.side _ (v (𝓜.fr κ.frame i)) (by omega) (by omega)
      (by rw [aux_eq_lem_15673 𝓜 aux_sym_6589, pow_one])).trans ?_
    rfl
  · have := hb i
    refine (aux_lem_5882 u hx 𝓜.dl κ.side _ (v (𝓜.inv (𝓜.fr κ.frame i))) (by omega) (by omega)
      (by rw [aux_eq_lem_15673 𝓜 aux_sym_6589, pow_one])).trans ?_
    rfl

theorem aux_lem_1883 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {l D a b : ℕ} (κ : aux_sym_371 Φ B s)
    (ha : l + D ≤ a) (hN : κ.N ≤ b) :
    mvpolyPolyEvalDef_14 c x Θ (mvpolyPolyDef_5 𝓜 l D a b κ) = aux_sym_636 c x (aux_decl_84 𝓜.dl a b) * κ.aux_sym_5421 𝓜 l D v u := by
  refine (aux_lem_5882 u hx 𝓜.dl κ.side _ (v (𝓜.aux_sym_4184 κ.frame) ^ l * v κ.top ^ D) ha (by omega)
    (by rw [eq_of_mvpoly_poly_lem_15, eq_of_mvpoly_poly_lem_23, eq_of_mvpoly_poly_lem_23, aux_eq_lem_15673 𝓜 aux_sym_6589, aux_eq_lem_15673 𝓜 aux_sym_6589]; ring)).trans ?_
  simp [aux_sym_371.aux_sym_5421, zpow_neg, inv_pow]

end Eval
end WittMvpolyNs4

open WittMvpolyNs4 in
theorem aux_lem_24348 : AuxNs4618 := by
  intro γ Φ B s 𝓜 φ _ κ l D
  refine ⟨AuxNs334 𝓜 κ l D, ?_, ?_, ?_⟩
  · intro I hI S _ c x Θ hc hD hW
    have hd : aux_sym_636 c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD (by
      show aux_sym_636 c x (aux_decl_84 _ _ _) = 0
      rw [of_mvpoly_lem_329, h, zero_pow (by omega), zero_mul])
    have hW' : mvpolyPolyEvalDef_14 c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rw [← eq_of_mvpoly_poly_lem_5]; exact hW
    have h := (hI S c (x ∘ Sum.inl) Θ (fun f => (aux_sym_636 c (x ∘ Sum.inl) 𝓜.dl)⁻¹ * mvpolyPolyEvalDef_14 c (x ∘ Sum.inl) Θ (𝓜.el f))
      hc (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    show mvpolyPolyEvalDef_14 c x Θ (Polynomial.derivative (𝓜.W.map mvpolyDef_127)) ≠ 0
    rw [Polynomial.derivative_map, eq_of_mvpoly_poly_lem_5]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW aux_sym_5944 hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) S).injective p
    have h_step_32482 : IsUnit (aux_sym_636 c' x (AuxNs334 𝓜 κ l D).D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have h_step_52837 := h_step_32482
    change IsUnit (aux_sym_636 c' x (aux_decl_84 _ _ _)) at h_step_52837
    rw [of_mvpoly_lem_329, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega), IsUnit.mul_iff] at h_step_52837
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := h_step_52837
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    set u : Bool → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    set v : Φ → WittVector p S := fun f => ↑U⁻¹ * mvpolyPolyEvalDef_14 c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have aux_sym_6589 : ∀ f, aux_sym_636 c' (x ∘ Sum.inl) 𝓜.dl * v f = mvpolyPolyEvalDef_14 c' (x ∘ Sum.inl) Θ (𝓜.el f) := fun f => by
      rw [← hU]; exact U.mul_inv_cancel_left _
    have hW' : mvpolyPolyEvalDef_14 c' (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rw [← eq_of_mvpoly_poly_lem_5]; exact hW
    have hZ' : Z = (κ f).aux_sym_8097 𝓜 v u := funext fun i => h_step_32482.mul_left_cancel ((aux_sym_5944 i).trans
      (aux_lem_4375 𝓜 aux_sym_6589 u hx (κ f) (by omega) (aux_le_lem_1475 κ f) i))
    have hβ' : β = (κ f).aux_sym_5421 𝓜 l D v u := h_step_32482.mul_left_cancel (hβ.trans
      (aux_lem_1883 𝓜 aux_sym_6589 u hx (κ f) (by omega) (aux_le_lem_3511 κ f)))
    rw [hZ', hβ']
    exact hF S (fun i => x (.inl i)) Θ v u (hU ▸ U.isUnit) hW' aux_sym_6589
  · intro F _ c t ϑ v u hdl hW aux_sym_6589 x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have ht : x ∘ Sum.inl = t := rfl
    have hv' : ∀ f, aux_sym_636 c (x ∘ Sum.inl) 𝓜.dl * v f = mvpolyPolyEvalDef_14 c (x ∘ Sum.inl) ϑ (𝓜.el f) := by
      rw [ht]; exact aux_sym_6589
    have hD : aux_sym_636 c x (AuxNs334 𝓜 κ l D).D ≠ 0 := by
      show aux_sym_636 c x (aux_decl_84 _ _ _) ≠ 0
      rw [of_mvpoly_lem_329, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl) (pow_ne_zero _ (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)))
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · show mvpolyPolyEvalDef_14 c x ϑ (𝓜.W.map mvpolyDef_127) = 0
      rw [eq_of_mvpoly_poly_lem_5]; exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact aux_lem_4375 𝓜 hv' u hx (κ f) (by omega) (aux_le_lem_1475 κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact aux_lem_1883 𝓜 hv' u hx (κ f) (by omega) (aux_le_lem_3511 κ f)

end aux_sym_5167.V.aux_sym_286
