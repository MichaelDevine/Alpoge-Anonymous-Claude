module
public import Proofs.WittVector.WittNumberFieldPlace
public import Proofs.WittVector.WittMvpolyPoly17
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2
public import Proofs.MvPolynomial.MvpolyPolyRingHom65
public import Proofs.NumberField.NumberFieldMvpolyMatrix51

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V.aux_sym_280 aux_sym_5167.V.aux_sym_286 aux_sym_5167.V.aux_sym_286.WittMvpolyNs4
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open Fintype (card)
open aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs675 (aux_sym_6714 aux_lem_8754 aux_lem_9332)
open aux_sym_5167.V.aux_sym_7037.aux_sym_8946.AuxNs1390 (aux_sym_10023)

namespace AuxNs2632
open Polynomial

variable {σ : Type}

theorem mvpoly_lem_83 (g : ℕ) : aux_sym_388 g (0 : MvPolynomial σ ℤ) := by
  simp [aux_sym_388]

theorem aux_sym_413 : aux_sym_388 0 (1 : MvPolynomial σ ℤ) := by
  simp [aux_sym_388, MvPolynomial.support_one]

theorem mvpoly_lem_226 (i : σ) : aux_sym_388 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  simp [aux_sym_388, MvPolynomial.support_X, MvPolynomial.totalDegree_X]

theorem of_mvpoly_poly_lem_7 {a b : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (h : a ≤ b) (hP : AuxNs4315 a P) :
    AuxNs4315 b P :=
  ⟨hP.1.trans h, fun k => aux_sym_6714 h (hP.2 k)⟩

theorem finset_sum_mem_of_mvpoly_lem_6 {a c N : ℕ} (f : ℕ → MvPolynomial σ ℤ) (hf : ∀ i, aux_sym_388 a (f i)) (hN : N + 1 ≤ 2 ^ c) :
    aux_sym_388 (a + c) (∑ i ∈ Finset.range (N + 1), f i) := by
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => (hf i).1.trans (by omega)), ?_⟩
  refine (aux_sym_5167.aux_sym_10678.AuxNs6472.sum_le_of_mvpoly_finset_lem_16 _ f).trans ?_
  calc ∑ i ∈ Finset.range (N + 1), aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 (f i) ≤ ∑ _i ∈ Finset.range (N + 1), 2 ^ a :=
        Finset.sum_le_sum fun i _ => (hf i).2
    _ = (N + 1) * 2 ^ a := by simp
    _ ≤ 2 ^ c * 2 ^ a := Nat.mul_le_mul_right _ hN
    _ = 2 ^ (a + c) := by rw [pow_add, mul_comm]

theorem aux_lem_18232 {a b : ℕ} {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : AuxNs4315 a P)
    (hQ : AuxNs4315 b Q) : AuxNs4315 (2 * a + b) (P * Q) := by
  refine ⟨(natDegree_mul_le).trans (by have := hP.1; have := hQ.1; omega), fun k => ?_⟩
  have hsum : (P * Q).coeff k = ∑ i ∈ Finset.range (P.natDegree + 1),
      P.coeff i * (if i ≤ k then Q.coeff (k - i) else 0) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  rw [hsum]
  refine aux_sym_6714 (by omega) (finset_sum_mem_of_mvpoly_lem_6 (a := a + b) (c := a) _ (fun i => ?_) ?_)
  · split_ifs
    · exact aux_lem_8754 (hP.2 i) (hQ.2 _)
    · rw [mul_zero]; exact mvpoly_lem_83 _
  · exact (Nat.succ_le_succ hP.1).trans (Nat.lt_two_pow_self)

theorem aux_lem_5247 {a : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (hP : AuxNs4315 a P) (k : ℕ) :
    AuxNs4315 (k * (2 * a)) (P ^ k) := by
  induction k with
  | zero =>
    refine ⟨by simp, fun j => ?_⟩
    rw [pow_zero, coeff_one]
    split_ifs
    · exact aux_sym_6714 (Nat.zero_le _) aux_sym_413
    · exact mvpoly_lem_83 _
  | succ k ih =>
    rw [pow_succ']
    exact of_mvpoly_poly_lem_7 (le_of_eq (by ring)) (aux_lem_18232 hP ih)

theorem aux_lem_15297 {a b : ℕ} {c : MvPolynomial σ ℤ} {P : Polynomial (MvPolynomial σ ℤ)} (hc : aux_sym_388 a c)
    (hP : AuxNs4315 b P) : AuxNs4315 (a + b) (C c * P) :=
  ⟨natDegree_C_mul_le c P |>.trans (hP.1.trans (Nat.le_add_left _ _)), fun k => by
    rw [coeff_C_mul]; exact aux_lem_8754 hc (hP.2 k)⟩


variable {γ Φ B : Type} {s : ℕ}

theorem of_mvpoly_lem_225 {g : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ} (h : aux_sym_388 g q) : aux_sym_388 g (mvpolyDef_127 q) :=
  aux_sym_10023 _ h

theorem of_mvpoly_poly_lem_107 {g : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (h : AuxNs4315 g q) :
    AuxNs4315 g (q.map mvpolyDef_127) :=
  ⟨natDegree_map_le.trans h.1, fun k => by rw [coeff_map]; exact of_mvpoly_lem_225 (h.2 k)⟩

theorem aux_lem_32799 (j : Bool) : aux_sym_388 1 (mvpolyDef_131 (γ := γ) (s := s) j) :=
  mvpoly_lem_226 _

theorem aux_lem_32456 {g : ℕ} {dl : MvPolynomial (γ ⊕ Fin s) ℤ} (hdl : aux_sym_388 g dl) (a b : ℕ) :
    aux_sym_388 (a * g + 2 * (b + 1)) (aux_decl_84 dl a b) :=
  aux_sym_6714 (le_of_eq (by ring))
    (aux_lem_8754 (aux_lem_9332 (of_mvpoly_lem_225 hdl) a) (aux_lem_9332 (aux_lem_8754 (aux_lem_32799 false) (aux_lem_32799 true)) (b + 1)))

theorem of_mvpoly_poly_lem_18 {g p t : ℕ} {dl : MvPolynomial (γ ⊕ Fin s) ℤ} (hdl : aux_sym_388 g dl) {a b k : ℕ} (j : Bool)
    {z : ℤ} {P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)} (hP : AuxNs4315 p P)
    (ht : ((b : ℤ) + 1 + z).toNat ≤ t) : AuxNs4315 (a * g + (b + 1) + t + p) (aux_sym_1845 dl a b k j z P) := by
  have hc : aux_sym_388 ((a - k) * g + (b + 1) * 1 + ((b : ℤ) + 1 + z).toNat * 1)
      (mvpolyDef_127 dl ^ (a - k) * mvpolyDef_131 (!j) ^ (b + 1) * mvpolyDef_131 j ^ ((b : ℤ) + 1 + z).toNat) :=
    aux_lem_8754 (aux_lem_8754 (aux_lem_9332 (of_mvpoly_lem_225 hdl) (a - k)) (aux_lem_9332 (aux_lem_32799 _) (b + 1)))
      (aux_lem_9332 (aux_lem_32799 j) _)
  have hak : (a - k) * g ≤ a * g := Nat.mul_le_mul_right _ (Nat.sub_le a k)
  exact of_mvpoly_poly_lem_7 (by omega) (aux_lem_15297 hc hP)

theorem mvpoly_poly_lem_7 : AuxNs4315 0 (1 : Polynomial (MvPolynomial σ ℤ)) := by
  simpa using aux_lem_5247 (a := 0) (P := (1 : Polynomial (MvPolynomial σ ℤ))) ⟨by simp, fun k => by
    rw [coeff_one]; split_ifs
    · exact aux_sym_413
    · exact mvpoly_lem_83 _⟩ 0


theorem aux_lem_5918 [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : AuxNs400 γ s Φ B} (hM : AuxNs4843 g 𝓜)
    (f : Φ) : AuxNs4315 g (mvpolyPolyDef_25 𝓜 f) :=
  of_mvpoly_poly_lem_107 (hM.2.2.2.1 f)

theorem aux_lem_17993 [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : AuxNs400 γ s Φ B}
    (hM : AuxNs4843 g 𝓜) {κ : aux_sym_371 Φ B s} (hκ : auxDef_3393 g κ) (a b : ℕ) (i : AuxStruct14 Φ s) :
    AuxNs4315 (a * g + (b + 1) + (b + 2 + 2 * g) + 3 * g) (mvpolyPolyDef_20 𝓜 a b κ i) := by
  rcases i with (_ | f) | (_ | i) | i
  · exact of_mvpoly_poly_lem_18 hM.2.1 _ (of_mvpoly_poly_lem_7 (by omega) (aux_lem_5918 hM _)) (by omega)
  · exact of_mvpoly_poly_lem_18 hM.2.1 _ (of_mvpoly_poly_lem_7 (by omega)
      (aux_lem_18232 (aux_lem_5918 hM f) (aux_lem_5918 hM _))) (by omega)
  · exact of_mvpoly_poly_lem_18 hM.2.1 _ (of_mvpoly_poly_lem_7 (Nat.zero_le _) mvpoly_poly_lem_7) (by omega)
  · have := hκ.1 i
    exact of_mvpoly_poly_lem_18 hM.2.1 _ (of_mvpoly_poly_lem_7 (by omega) (aux_lem_5918 hM _)) (by omega)
  · have := hκ.1 i
    have := hκ.2
    exact of_mvpoly_poly_lem_18 hM.2.1 _ (of_mvpoly_poly_lem_7 (by omega) (aux_lem_5918 hM _)) (by omega)

theorem aux_lem_10146 [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : AuxNs400 γ s Φ B}
    (hM : AuxNs4843 g 𝓜) (κ : aux_sym_371 Φ B s) {l D : ℕ} (hl : l ≤ g) (hD : D ≤ g) (a b : ℕ) :
    AuxNs4315 (a * g + (b + 1) + (b + 2 + 2 * g) + 6 * g * g) (mvpolyPolyDef_5 𝓜 l D a b κ) := by
  have hP := aux_lem_18232 (aux_lem_5247 (aux_lem_5918 hM (𝓜.aux_sym_4184 κ.frame)) l)
    (aux_lem_5247 (aux_lem_5918 hM κ.top) D)
  have hlg := Nat.mul_le_mul_right (2 * g) hl
  have h_step_5815 := Nat.mul_le_mul_right (2 * g) hD
  exact of_mvpoly_poly_lem_18 hM.2.1 _ (of_mvpoly_poly_lem_7 (by nlinarith) hP) (by omega)

theorem le_of_card_lem_19 {φ : Type} [Fintype φ] {κ : φ → aux_sym_371 Φ B s} {g : ℕ} (hs : s ≤ g) (hφ : card φ ≤ g)
    (hκ : ∀ f, auxDef_3393 g (κ f)) : aux_decl_993 κ ≤ g * (g * g + g) := by
  have hf : ∀ f, ∑ i, ((κ f).e i).natAbs + (κ f).N ≤ g * g + g := fun f => by
    have h1 : ∑ i, ((κ f).e i).natAbs ≤ ∑ _i : Fin s, g := Finset.sum_le_sum fun i _ => (hκ f).1 i
    have h2 : s * g ≤ g * g := Nat.mul_le_mul_right _ hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have := (hκ f).2
    omega
  calc aux_decl_993 κ ≤ ∑ _f : φ, (g * g + g) := Finset.sum_le_sum fun f _ => hf f
    _ = card φ * (g * g + g) := by simp
    _ ≤ g * (g * g + g) := Nat.mul_le_mul_right _ hφ

def auxDef_1727 (g a b : ℕ) : ℕ := a * g + 2 * (b + 1) + (b + 2 + 2 * g) + 6 * g * g + 3 * g

theorem aux_lem_28426 [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : AuxNs400 γ s Φ B} (hM : AuxNs4843 g 𝓜)
    {φ : Type} [Fintype φ] (κ : φ → aux_sym_371 Φ B s) {l D : ℕ} (hl : l ≤ g) (hD : D ≤ g) (hκ : ∀ f, auxDef_3393 g (κ f)) :
    AuxNs3237 (auxDef_1727 g (l + D + 2) (aux_decl_993 κ)) (AuxNs334 𝓜 κ l D) := by
  unfold auxDef_1727
  refine ⟨aux_sym_6714 (by nlinarith) (aux_lem_32456 hM.2.1 _ _),
    of_mvpoly_poly_lem_7 (by nlinarith) (of_mvpoly_poly_lem_107 hM.2.2.1),
    fun f i => of_mvpoly_poly_lem_7 (by nlinarith) (aux_lem_17993 hM (hκ f) _ _ i),
    fun f => of_mvpoly_poly_lem_7 (by nlinarith) (aux_lem_10146 hM (κ f) hl hD _ _)⟩

theorem aux_le_lem_10049 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g a b : ℕ} (ha : a ≤ g + 2) (hb : b ≤ g * (g * g + g)) :
    auxDef_1727 g a b ≤ G (G g) := by
  have h1 : (g + 2) ^ 2 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h2 := hG.2 (G g)
  have h_step_30175 := Nat.mul_le_mul_right g ha
  have h3 : auxDef_1727 g a b ≤ 4 * ((g + 2) ^ 2 * (g + 2)) := by unfold auxDef_1727; nlinarith
  have h4 : (g + 2) ^ 2 * (g + 2) ≤ G g * G g := Nat.mul_le_mul h1 (by nlinarith)
  have h5 : G g + 2 ≤ (G g + 2) ^ G g := Nat.le_self_pow (by nlinarith) _
  have aux_sym_10106 : G g * G g ≤ (G g + 2) ^ 2 := by nlinarith
  rw [pow_add] at h2
  calc auxDef_1727 g a b ≤ 4 * (G g * G g) := h3.trans (Nat.mul_le_mul_left _ h4)
    _ ≤ (G g + 2) ^ G g * (G g + 2) ^ 2 := Nat.mul_le_mul (by nlinarith) aux_sym_10106
    _ ≤ G (G g) := h2


end AuxNs2632

open AuxNs2632 in
theorem aux_lem_26452 : AuxNs2632 := by
  intro G G' hL γ Φ B _ _ _ s 𝓜 φ _ κ l D g hM hg hκ
  refine ⟨AuxNs334 𝓜 κ l D, ?_, ?_, ?_, ?_⟩
  · have hb : aux_decl_993 κ ≤ g * (g * g + g) := le_of_card_lem_19 (by have := hM.1; omega) (by omega) hκ
    have hle : auxDef_1727 g (l + D + 2) (aux_decl_993 κ) ≤ G' g :=
      Lift.le hL (i := 2) (aux_le_lem_10049 hL.1 (by omega) hb) (by norm_num)
    obtain ⟨h1, h2, h3, h4⟩ := aux_lem_28426 hM κ (l := l) (D := D) (by omega) (by omega) hκ
    exact ⟨aux_sym_6714 hle h1, of_mvpoly_poly_lem_7 hle h2, fun f i => of_mvpoly_poly_lem_7 hle (h3 f i),
      fun f => of_mvpoly_poly_lem_7 hle (h4 f)⟩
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

end aux_sym_5167.V.aux_sym_7037.AuxNs207
