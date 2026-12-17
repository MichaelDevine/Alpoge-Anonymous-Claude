import Proofs.NumberField.NumberFieldMatrixDet60
import Proofs.Padic.PadicPolyMatrix2
import Proofs.Matrix.MatrixSubgroupFinset
import Proofs.Matrix.MatrixLinearMapRingHom12

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs1318
open Matrix L
open aux_sym_7836 (aux_sym_10647)
open W (aux_sym_816 auxDef_194)
section
variable {n : ℕ} {L : MatrixSumStruct n} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g z : aux_sym_5046 n R}
theorem aux_eq_lem_10227 (x : aux_sym_3583 n R) : (ad L R x).map f = ad L S (f ∘ x) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem aux_eq_lem_91 {a b : Type} [Fintype b] (g : Matrix a b R) (x : b → R) : f ∘ (g *ᵥ x) = g.map f *ᵥ (f ∘ x) :=
  funext fun i => f.map_mulVec g x i
theorem aux_eq_lem_3913 (i : Fin n) : ad L R (Pi.single i 1) = (L.c i).map Int.cast := by simp [ad, Pi.single_apply, ite_smul]
theorem aux_lem_29620 (h : aux_sym_10576 L g) : aux_sym_10576 L (g.map f) := fun x => by
  have e : ∀ i, g.map f * aux_sym_5248 L S (Pi.single i 1) = aux_sym_5248 L S (g.map f *ᵥ Pi.single i 1) * g.map f := fun i => by
    have := congrArg (·.map f) (h (Pi.single i 1))
    simp only [Matrix.map_mul, aux_eq_lem_10227, aux_eq_lem_91] at this
    rwa [show f ∘ Pi.single i 1 = (Pi.single i 1 : aux_sym_3583 n S) from funext fun k => by simp [Pi.single_apply]] at this
  rw [aux_eq_lem_15803, aux_eq_lem_15803, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem aux_lem_1673 (i : Function.Injective f) (h : aux_sym_10576 L (g.map f)) : aux_sym_10576 L g := fun x => map_injective i (by
  simp only [Matrix.map_mul, aux_eq_lem_10227, aux_eq_lem_91]; exact h _)
theorem aux_iff_lem_538 : (∀ x, z * ad L R x = ad L R x * z) ↔ ∀ i, z * (L.c i).map Int.cast = (L.c i).map Int.cast * z :=
  ⟨fun h i => by rw [← aux_eq_lem_3913]; exact h _, fun h x => by
    simp only [ad, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h]⟩
theorem aux_lem_21788 (h : ∀ x, z * ad L R x = ad L R x * z) : ∀ x, z.map f * ad L S x = ad L S x * z.map f := aux_iff_lem_538.2 fun i => by
  rw [show (L.c i).map (Int.cast : ℤ → S) = ((L.c i).map Int.cast).map f from Matrix.ext fun _ _ => (map_intCast f _).symm,
    ← Matrix.map_mul, aux_iff_lem_538.1 h, Matrix.map_mul]
theorem aux_eq_lem_4900 (h : ∀ x, z * ad L R x = ad L R x * z) (a : aux_sym_3583 n R) : ad L R (z *ᵥ a) = z * ad L R a := aux_lem_10768 fun u y => by
  rw [aux_eq_lem_10312, mulVec_mulVec, ← h y, ← mulVec_mulVec, aux_eq_lem_10312 y a, mulVec_neg, neg_neg, mulVec_mulVec]
theorem aux_eq_lem_3972 (h : ∀ x, z * ad L R x = ad L R x * z) : zᵀ * aux_sym_9261 L R = aux_sym_9261 L R * z := aux_lem_10768 fun u y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, trace_eq_lem_82, trace_eq_lem_82, aux_eq_lem_4900 h, aux_eq_lem_4900 h, h, mul_assoc]
end
section
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] {v : Val K} {r s b : ℝ} {g k : GL (Fin n) K} {ι κ : Type}
theorem aux_iff_lem_718 : g ∈ G L K ↔ aux_sym_10576 L g.1 ∧ ∀ z ∈ aux_sym_5619 L K, z * g.1 = g.1 * z :=
  ⟨fun h => ⟨((Submonoid.mem_units_iff _ _).1 h.1).1, ((Submonoid.mem_units_iff _ _).1 h.2).1⟩, fun h =>
    ⟨(Submonoid.mem_units_iff _ _).2 ⟨h.1, h.1.aux_decl_130 g.mul_inv⟩, (Submonoid.mem_units_iff _ _).2
      ⟨h.2, fun z a => Commute.units_inv_right (h.2 z a)⟩⟩⟩
theorem of_matrix_lem_337 {A : Matrix ι κ K} (a : aux_sym_8736 v r A) (h : r ≤ s) : aux_sym_8736 v s A := fun i j => (a i j).trans h
theorem of_matrix_lem_243 {A : Matrix ι κ K} (a : aux_sym_8736 v r A) : aux_sym_8736 v r (-A) := fun i j => (v.ν.map_neg _).trans_le (a i j)
theorem of_matrix_lem_118 [Finite κ] {A : aux_sym_5046 n K} {X Y : Matrix (Fin n) κ K} (a : aux_sym_8736 v r (A - 1)) (aux_sym_6612 : 0 ≤ r) (r1 : r < 1) (e : A * X = Y)
    (y : aux_sym_8736 v s Y) : aux_sym_8736 v s X := fun i j => by
  haveI : Nonempty (Fin n × κ) := ⟨(i, j)⟩
  obtain ⟨⟨p, q⟩, m⟩ := Finite.exists_max fun x : Fin n × κ => v.ν (X x.1 x.2)
  have o := v.ν.nonneg (X p q)
  have t : aux_sym_8736 v (max s (r * v.ν (X p q))) (Y + -((A - 1) * X)) := (of_matrix_lem_337 y le_sup_left).add
    (of_matrix_lem_243 (of_matrix_lem_337 (a.mul (fun i j => m (i, j)) aux_sym_6612 o) le_sup_right))
  rw [Matrix.sub_mul, Matrix.one_mul, e, neg_sub, add_sub_cancel] at t
  exact (m (i, j)).trans ((le_max_iff.1 (t p q)).elim id fun c => le_trans (by nlinarith) ((v.ν.nonneg _).trans (y i j)))
theorem aux_mem_lem_2624 (h : k ∈ aux_sym_10459 L v r) : k ∈ G L K := h.1
theorem aux_lem_27778 (h : k ∈ aux_sym_10459 L v r) : aux_sym_5701 v 1 k := ⟨((Submonoid.mem_units_iff _ _).1 h.2).1.1, ((Submonoid.mem_units_iff _ _).1 h.2).2.1⟩
theorem aux_lem_18009 (h : k ∈ aux_sym_10459 L v r) (aux_sym_6612 : 0 ≤ r) : aux_sym_8736 v r (k.1 - 1) :=
  of_matrix_lem_337 ((Submonoid.mem_units_iff _ _).1 h.2).1.2 (abs_of_nonneg aux_sym_6612).le
theorem aux_lem_31666 {A : aux_sym_5046 n K} (p : aux_sym_8736 v r (A - 1)) (r1 : r ≤ 1) : aux_sym_8736 v 1 A := by simpa using (of_matrix_lem_337 p r1).add aux_lem_25994
theorem aux_lem_12616 (aux_sym_6612 : 0 ≤ r) (r1 : r ≤ 1) (a : k ∈ G L K) (p : aux_sym_8736 v r (k.1 - 1)) (q : aux_sym_8736 v 1 k⁻¹.1) : k ∈ aux_sym_10459 L v r :=
  ⟨a, (Submonoid.mem_units_iff _ _).2 ⟨⟨aux_lem_31666 p r1, of_matrix_lem_337 p (le_abs_self r)⟩, q, by
    have := q.mul (of_matrix_lem_243 p) one_pos.le aux_sym_6612
    rw [neg_sub, mul_sub, mul_one, k.inv_mul, one_mul] at this
    exact of_matrix_lem_337 this (le_abs_self r)⟩⟩
theorem aux_le_lem_5754 (aux_sym_6612 : 0 ≤ r) (h : r ≤ s) (s1 : s ≤ 1) : aux_sym_10459 L v r ≤ aux_sym_10459 L v s := fun _ a =>
  aux_lem_12616 (aux_sym_6612.trans h) s1 (aux_mem_lem_2624 a) (of_matrix_lem_337 (aux_lem_18009 a aux_sym_6612) h) (aux_lem_27778 a).2
theorem aux_mem_lem_81 (a : g ∈ G L K) (p : aux_sym_5701 v b g) (aux_sym_3389 : 0 ≤ b) (h : k ∈ aux_sym_10459 L v r) (aux_sym_6612 : 0 ≤ r) (e : b * r * b ≤ s) (s1 : s ≤ 1) :
    g⁻¹ * k * g ∈ aux_sym_10459 L v s := by
  have t : ∀ k ∈ aux_sym_10459 L v r, aux_sym_8736 v s ((g⁻¹ * k * g).1 - 1) := fun k h => by
    have := (p.2.mul (aux_lem_18009 h aux_sym_6612) aux_sym_3389 aux_sym_6612).mul p.1 (mul_nonneg aux_sym_3389 aux_sym_6612) aux_sym_3389
    rw [mul_sub, sub_mul, mul_one, g.inv_mul] at this
    exact of_matrix_lem_337 this e
  refine aux_lem_12616 (le_trans (by positivity) e) s1 (mul_mem (mul_mem (inv_mem a) (aux_mem_lem_2624 h)) a) (t k h) ?_
  rw [show (g⁻¹ * k * g)⁻¹ = g⁻¹ * k⁻¹ * g by group]
  exact aux_lem_31666 (t _ (inv_mem h)) s1
theorem aux_lem_9406 (p : aux_sym_5701 v r g) (q : aux_sym_5701 v s k) (aux_sym_6612 : 0 ≤ r) (s0 : 0 ≤ s) : aux_sym_5701 v (r * s) (g * k) :=
  ⟨p.1.mul q.1 aux_sym_6612 s0, mul_comm s r ▸ q.2.mul p.2 s0 aux_sym_6612⟩
theorem aux_lem_32661 (p : aux_sym_5701 v r g) : aux_sym_5701 v r g⁻¹ := ⟨p.2, p.1⟩
variable [CharZero K]
theorem aux_eq_lem_11517 {J : aux_sym_3583 n ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L) {a c : aux_sym_5046 n K} (p : a ∈ aux_sym_5619 L K) (q : c ∈ aux_sym_5619 L K) : a * c = c * a :=
  ((isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_7 aux_sym_5952).isUnit).mul_left_cancel (by
    rw [← aux_eq_lem_3972 (z := a * c) fun x => by rw [mul_assoc, q, ← mul_assoc, p, mul_assoc], transpose_mul, mul_assoc, aux_eq_lem_3972 p,
      ← mul_assoc, aux_eq_lem_3972 q, mul_assoc])
theorem aux_sym_5801 {g : aux_sym_5566 n} (h : g ∈ G L ℚ) : GeneralLinearGroup.map (Rat.castHom K) g ∈ G L K :=
  aux_iff_lem_718.2 ⟨aux_lem_29620 _ (aux_iff_lem_718.1 h).1, fun z a => Matrix.ext fun i j => sub_eq_zero.1 <| (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    have u : ∀ (q : ℚ) x, φ (q * x) = q * φ x := fun q x => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
    have p : ∀ A : aux_sym_5046 n ℚ, (A.map (Rat.castHom K) * z).map φ = A * z.map φ ∧ (z * A.map (Rat.castHom K)).map φ = z.map φ * A := fun A =>
      ⟨Matrix.ext fun i j => by simp [mul_apply, u], Matrix.ext fun i j => by simp [mul_apply, mul_comm (z _ _), mul_comm (φ _), u]⟩
    have := (aux_iff_lem_718.1 h).2 (z.map φ) fun x => by rw [← (p _).1, ← (p _).2, aux_eq_lem_10227, a]
    rw [← (p _).1, ← (p _).2] at this
    rw [map_sub]
    exact sub_eq_zero.2 (congrFun₂ this i j)⟩
end
theorem of_matrix_lem_320 {ι κ : Type} {l : ℕ} [Fact l.Prime] (c : ℚ) (B : Matrix ι κ ℤ) :
    aux_sym_8736 (aux_sym_10744 l) ‖(c : ℚ_[l])‖ ((c • B.map Int.cast : Matrix ι κ ℚ).map (Rat.castHom _)) := fun i j => by
  change ‖((c * (B i j : ℚ) : ℚ) : ℚ_[l])‖ ≤ _
  rw [Rat.cast_mul, norm_mul, Rat.cast_intCast]
  exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)
theorem aux_iff_lem_1783 {ι κ : Type} {A : Matrix ι κ ℚ} (c : ℚ) (c0 : c ≠ 0) {r : aux_sym_7730 → ℝ} (e : ∀ l : aux_sym_7730, ‖(c : ℚ_[l])‖ = r l) :
    (∀ l : aux_sym_7730, aux_sym_8736 (aux_sym_10744 l) (r l) (A.map (Rat.castHom _))) ↔ ∃ B : Matrix ι κ ℤ, c • B.map Int.cast = A := by
  refine ⟨fun h => ⟨fun i j => (A i j / c).num, Matrix.ext fun i j => ?_⟩, fun ⟨B, h⟩ l => h ▸ e l ▸ of_matrix_lem_320 c B⟩
  have : (A i j / c).den = 1 := Nat.eq_one_iff_not_exists_prime_dvd.2 fun p a => a.coprime_iff_not_dvd.1
    (@coprime_lem_18 p ⟨a⟩ _ (by
      rw [Rat.cast_div, norm_div]; exact div_le_one_of_le₀ ((h ⟨p, a⟩ i j).trans_eq (e ⟨p, a⟩).symm) (norm_nonneg _)))
  change c * ((A i j / c).num : ℚ) = _
  rw [(Rat.den_eq_one_iff _).1 this, mul_div_cancel₀ _ c0]
section
variable {n : ℕ} {g : aux_sym_5566 n} {M : ℕ}
theorem aux_eq_lem_4123 {K : Type} [Field K] [CharZero K] (A : aux_sym_5046 n ℚ) : A.map (Rat.castHom K) - 1 = (A - 1).map (Rat.castHom K) := by
  have := (Rat.castHom K).mapMatrix.map_sub A 1
  rw [map_one] at this
  exact this.symm
theorem aux_iff_lem_142 (m : 0 < M) : (∀ l : aux_sym_7730, aux_sym_5701 (aux_sym_10744 l) ‖(M : ℚ_[l])‖⁻¹ (aux_sym_8265 l g)) ↔ aux_sym_10647 M g.1 := by
  have m0 : (M : ℚ) ≠ 0 := by positivity
  have t := fun A : aux_sym_5046 n ℚ => aux_iff_lem_1783 (A := A) (M : ℚ)⁻¹ (inv_ne_zero m0) (r := fun l => ‖(M : ℚ_[l])‖⁻¹) fun l => by simp
  simp only [inv_smul_eq_iff₀ m0] at t
  refine (forall_and.trans ((t g.1).and (t g⁻¹.1))).trans ?_
  rw [aux_sym_10647, ← coe_units_inv]
  exact ⟨fun ⟨⟨A, a⟩, B, b⟩ => ⟨m, ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero, A, B, a, b⟩, fun ⟨_, _, A, B, a, b⟩ => ⟨⟨A, a⟩, B, b⟩⟩
theorem aux_exists_lem_493 (g : aux_sym_5566 n) : ∃ N, aux_sym_10647 N g.1 := by
  have e : ∀ (z : aux_sym_5046 n ℚ) (k : ℕ), aux_sym_7836.aux_sym_3395 ((k : ℤ) • z.num) = ((k * z.den : ℕ) : ℚ) • z := fun z k => Matrix.ext fun i j => by
    have d : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_ne_zero
    rw [Matrix.smul_apply, ← z.num_div_den, smul_eq_mul, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ d]
    exact (Int.cast_mul _ _).trans (by rw [Int.cast_natCast])
  exact ⟨_, Nat.pos_of_ne_zero (mul_ne_zero g.1⁻¹.den_ne_zero g.1.den_ne_zero), ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero,
    _, _, e _ _, mul_comm g.1.den _ ▸ e _ _⟩
theorem norm_of_prime_coprime_lem {q l : ℕ} [Fact l.Prime] {α : aux_sym_5046 n ℚ} (h : aux_sym_7836.Eqv q M α 1) (c : l.Coprime q) :
    aux_sym_8736 (aux_sym_10744 l) ‖(M : ℚ_[l])‖ (α.map (Rat.castHom _) - 1) := by
  obtain ⟨j, A, e⟩ := h
  have q0 : (q : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by rintro h; simp [Nat.cast_eq_zero.1 h, (Fact.out : l.Prime).ne_one] at c)
  rw [aux_eq_lem_4123, (eq_inv_smul_iff₀ q0).2 e, smul_smul]
  exact of_matrix_lem_337 (of_matrix_lem_320 _ A) (by simp [Padic.norm_natCast_eq_one_iff.2 c])
theorem aux_eq_lem_8987 {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (x : aux_sym_3583 c ℝ) :
    aux_sym_816 (α * β) x = aux_sym_816 α (aux_sym_816 β x) := (congrArg (· *ᵥ x) (aux_eq_lem_15563 α β)).trans (mulVec_mulVec _ _ _).symm
theorem aux_eq_lem_5061 (x : aux_sym_3583 n ℝ) : aux_sym_816 1 x = x := (congrArg (· *ᵥ x) aux_eq_lem_4667).trans (one_mulVec x)
theorem aux_eq_lem_9582 (γ : aux_sym_5527 n) (x : aux_sym_3583 n ℝ) : aux_sym_816 (aux_sym_9587 γ).1 x = aux_sym_47 γ x := congrArg (· *ᵥ x) (Matrix.ext fun _ _ => Rat.cast_intCast _)
end
variable {D : AuxStruct54} {g : aux_sym_5566 D.n} {M : ℕ}
theorem aux_sym_9123 (p : ℕ) [Fact p.Prime] (aux_sym_838 : 3 ≤ p) (h : aux_sym_10576 D.L g.1) (a : aux_sym_8736 (aux_sym_10744 p) ‖(p : ℚ_[p])‖ ((aux_sym_8265 p g).1 - 1)) : g ∈ G D.L ℚ := by
  have c : ∀ z, z ∈ Subalgebra.centralizer ℚ (Set.range (ad D.L ℚ)) ↔ z ∈ aux_sym_5619 D.L ℚ := fun z =>
    ⟨fun a x => (a _ ⟨x, rfl⟩).symm, fun a _ ⟨x, e⟩ => e ▸ (a x).symm⟩
  refine aux_iff_lem_718.2 ⟨h, fun z m => ((Units.mul_inv_eq_iff_eq_mul g).1 (aux_sym_2534 (fun a p b q => aux_eq_lem_11517 D.mem ((c a).1 p) ((c b).1 q))
    (fun z m o => ?_) (fun z m => (c _).2 fun x => ?_) aux_sym_838 aux_lem_26797 (fun i j => ?_)
    (of_matrix_lem_118 a (norm_nonneg _) Padic.norm_p_lt_one (aux_sym_8265 p g).mul_inv aux_lem_25994) z ((c z).2 m))).symm⟩
  · have u := aux_lem_21788 (Rat.castHom ℝ) ((c z).1 m)
    have := aux_lem_13115 D.mem.2 (z := z.map (Rat.castHom ℝ)) (by
      rw [mul_neg, neg_mul, ← mul_assoc, aux_eq_lem_3972 u, mul_assoc, mul_assoc,
        ((Commute.one_right _).add_right ((Commute.pow_right (u _) 2).smul_right _)).eq])
      fun e => o (Matrix.ext fun i j => Rat.cast_eq_zero.1 (congrFun₂ e i j))
    rw [← Matrix.map_mul, show ((z * z).map (Rat.castHom ℝ)).trace = ((z * z).trace : ℚ) by simp [trace]] at this
    exact_mod_cast this
  · rw [← one_mulVec x, ← g.mul_inv, ← mulVec_mulVec, h.aux_eq_lem_13733 g.mul_inv]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc z, (c z).1 m, mul_assoc]
  · have := a i j
    change ‖(((p : ℚ)⁻¹ * (g.1 - 1) i j : ℚ) : ℚ_[p])‖ ≤ 1
    rw [Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ ((congrArg norm (congrFun₂ (aux_eq_lem_4123 g.1) i j)).symm.trans_le this) (norm_nonneg _)
theorem aux_lem_30543 (h : aux_sym_10576 D.L g.1) {x} (a : x ∈ D.X) (b : aux_sym_816 g.1 x ∈ D.X) : D.Hom D g.1 := ⟨h, fun y c => by
  rw [AuxStruct54.X, aux_sym_94, connectedComponentIn_eq b]
  exact (isPreconnected_connectedComponentIn.image (aux_sym_816 g.1) (continuous_const.matrix_mulVec
    continuous_id).continuousOn).subset_connectedComponentIn (F := aux_sym_8060 D.L) ⟨x, a, rfl⟩ (Set.image_subset_iff.2 fun z m =>
      (aux_lem_29620 (Rat.castHom ℝ) h).aux_sym_8060 (GeneralLinearGroup.map (Rat.castHom ℝ) g).mul_inv (connectedComponentIn_subset _ _ m)) ⟨y, c, rfl⟩⟩
theorem aux_iff_lem_1720 : g ∈ Q D ↔ g ∈ G D.L ℚ ∧ D.Hom D g.1 := and_congr_right' ⟨fun h => by
  have o : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  induction h using Subgroup.closure_induction with
  | mem _ h => exact h
  | one => exact ⟨fun x => by simp, fun y a => (congrArg (· ∈ D.X) (aux_eq_lem_5061 y)).mpr a⟩
  | mul a b _ _ p q => exact ⟨aux_sym_10576.mul p.1 q.1, fun y c => (congrArg (· ∈ D.X) (aux_eq_lem_8987 a.1 b.1 y)).mpr (p.2 _ (q.2 y c))⟩
  | inv a _ p => exact aux_lem_30543 (aux_sym_10576.aux_decl_130 p.1 a.mul_inv) (p.2 _ o) ((congrArg (· ∈ D.X)
      ((aux_eq_lem_8987 a⁻¹.1 a.1 _).symm.trans (by rw [a.inv_mul, aux_eq_lem_5061]))).mpr o), fun h => Subgroup.subset_closure h⟩
theorem aux_mem_lem_2223 (h : g ∈ Q D) {x} (a : x ∈ D.X) : aux_sym_816 g.1 x ∈ D.X := (aux_iff_lem_1720.1 h).2.2 x a
theorem mem_of_prime_lem_57 (h : g ∈ Q D) (l : ℕ) [Fact l.Prime] : aux_sym_8265 l g ∈ G D.L ℚ_[l] := aux_sym_5801 h.1
theorem aux_iff_lem_611 (m : 0 < M) (aux_sym_9946 : 3 ∣ M) :
    g ∈ (D.aux_sym_5807 M).map aux_sym_9587 ↔ g ∈ Q D ∧ ∀ l : aux_sym_7730, aux_sym_8265 l g ∈ aux_sym_10459 D.L (aux_sym_10744 l) ‖(M : ℚ_[l])‖ := by
  have t := fun A : aux_sym_5046 D.n ℚ => aux_iff_lem_1783 (A := A) M (by positivity) (r := fun l => ‖(M : ℚ_[l])‖) fun l => by simp
  have u := fun A : aux_sym_5046 D.n ℚ => aux_iff_lem_1783 (A := A) 1 one_ne_zero (r := fun _ => 1) fun l => by simp
  have w : ∀ γ : aux_sym_5527 D.n, aux_sym_2711 M γ.1 1 ↔ ∀ l : aux_sym_7730, aux_sym_8736 (aux_sym_10744 l) ‖(M : ℚ_[l])‖ ((aux_sym_8265 l (aux_sym_9587 γ)).1 - 1) := fun γ => by
    refine Iff.trans ?_ ((t ((aux_sym_9587 γ).1 - 1)).symm.trans (forall_congr' fun l => by rw [← aux_eq_lem_4123]; rfl))
    have e : ∀ i j, ((aux_sym_9587 γ).1 - 1) i j = ((γ.1 - 1) i j : ℤ) := fun i j => by
      simp only [Matrix.sub_apply, one_apply]; push_cast; rfl
    refine ⟨fun h => ?_, fun ⟨B, h⟩ i j => ⟨B i j, ?_⟩⟩
    · choose B h using h
      exact ⟨of B, Matrix.ext fun i j => by simp [e, h]⟩
    · exact_mod_cast (show (M : ℚ) * (B i j : ℚ) = _ from (congrFun₂ h i j).trans (e i j)).symm
  refine ⟨?_, fun ⟨a, b⟩ => ?_⟩
  · rintro ⟨γ, h, rfl⟩
    obtain ⟨a, b⟩ := ((aux_lem_8125 D M).1 γ).1 h
    have q : aux_sym_9587 γ ∈ Q D := aux_iff_lem_1720.2 ⟨aux_sym_9123 3 le_rfl (aux_eq_lem_13218 a) (of_matrix_lem_337 ((w γ).1 b ⟨3, Nat.prime_three⟩) (norm_le_lem_221 aux_sym_9946)), ((aux_lem_8125 D M).2 γ a).2.2⟩
    exact ⟨q, fun l => aux_lem_12616 (norm_nonneg _) (aux_lem_18451 M) (mem_of_prime_lem_57 q l) ((w γ).1 b l) ((u (aux_sym_9587 γ⁻¹).1).2 ⟨_, one_smul _ _⟩ l)⟩
  · obtain ⟨A, p⟩ := (u g.1).1 fun l => (aux_lem_27778 (b l)).1
    obtain ⟨B, q⟩ := (u g⁻¹.1).1 fun l => (aux_lem_27778 (b l)).2
    rw [one_smul] at p q
    have e : A * B = 1 := map_injective (Int.cast_injective (α := ℚ)) ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans
      ((congrArg₂ _ p q).trans (g.mul_inv.trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)))
    obtain ⟨γ, rfl⟩ : ∃ γ, aux_sym_9587 γ = g := ⟨⟨A, B, e, mul_eq_one_comm.1 e⟩, Units.ext p⟩
    refine ⟨γ, Subgroup.subset_closure ⟨⟨aux_lem_1673 (Int.castRingHom ℚ) Int.cast_injective (aux_iff_lem_1720.1 a).2.1, Set.Subset.antisymm
      (Set.image_subset_iff.2 fun y c => ?_) fun y c => ⟨_, aux_mem_lem_2223 (inv_mem a) c, ?_⟩⟩, (w γ).2 fun l => aux_lem_18009 (b l) (norm_nonneg _)⟩, rfl⟩
    · exact (aux_eq_lem_9582 γ y ▸ aux_mem_lem_2223 a c :)
    · rw [← aux_eq_lem_9582, ← aux_eq_lem_8987, Units.mul_inv, aux_eq_lem_5061]
theorem eq_of_prime_coprime_lem_3 (p : ℕ) [Fact p.Prime] (aux_sym_838 : 3 ≤ p) {q : ℕ} {α : aux_sym_5046 D.n ℚ} (h : D.Hom D α) (c : p.Coprime q) (d : p ∣ M)
    (e : aux_sym_7836.Eqv q M α 1) : ∃ g ∈ Q D, g.1 = α := by
  have a := of_matrix_lem_337 (norm_of_prime_coprime_lem e c) (norm_le_lem_221 d)
  obtain ⟨g, rfl⟩ : IsUnit α := (isUnit_iff_isUnit_det _).2 <| Ne.isUnit fun o => by
    obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 o
    refine x0 (funext fun i => (Rat.cast_eq_zero (α := ℚ_[p])).1 (norm_le_zero_iff.1 (of_matrix_lem_118 (X := fun i (_ : Unit) => (x i : ℚ_[p])) (Y := 0) a
      (norm_nonneg _) Padic.norm_p_lt_one (Matrix.ext fun i _ => ?_) (fun _ _ => (aux_sym_10744 p).ν.map_zero.le) i ())))
    exact ((Rat.castHom ℚ_[p]).map_mulVec α x i).symm.trans (by simp [hx])
  exact ⟨g, aux_iff_lem_1720.2 ⟨aux_sym_9123 p aux_sym_838 h.1 a, h⟩, rfl⟩
theorem aux_sym_2094 : coprimeNormDef := fun _ => ⟨fun g h => ⟨fun _ => aux_sym_5801 h, aux_iff_lem_1720.trans ⟨fun a => ⟨(rank_of_isUnit _ g.isUnit).trans (Fintype.card_fin _),
  rfl, a.2⟩, fun a => ⟨h, a.2.2⟩⟩, fun ⟨_, a, b⟩ => aux_iff_lem_1720.2 ⟨h, aux_lem_30543 (aux_iff_lem_718.1 h).1 a b⟩⟩, fun _ _ m => ⟨aux_iff_lem_142 m, aux_iff_lem_611 m⟩,
  fun _ _ h c => eq_of_prime_coprime_lem_3 3 le_rfl h c.symm dvd_rfl⟩
theorem aux_sym_6833 (h : auxDef_194 D) : E.AuxStruct65 D := fun a p => by
  let U : aux_sym_5898 D.n := ⟨⟨⟨{a | ∀ y ∈ D.X, ad D.L ℝ y *ᵥ aux_sym_8218 a = 0}, fun p q y c => by rw [aux_eq_lem_16176, mulVec_add, p y c, q y c, add_zero]⟩,
    fun y _ => by rw [show aux_sym_8218 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]⟩, fun c a p y d => by
      rw [show aux_sym_8218 (c • a) = (c : ℝ) • aux_sym_8218 a from funext fun _ => Rat.cast_mul _ _, mulVec_smul, p y d, smul_zero]⟩
  refine (h.2 U fun x a p y c => ?_).elim (fun e => e.le p) fun e => absurd (aux_eq_zero_lem_300 D.mem (aux_lem_10768 fun u x => ?_)) h.1
  · have := aux_eq_zero_lem_574 (ad D.L ℝ (aux_sym_8218 x)) ((ad D.L ℝ (aux_sym_8218 a)).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip y) fun t => by
      rw [← aux_sym_8511]; exact (aux_eq_lem_10312 _ _).trans (neg_eq_zero.2 (p _ (exp_mem_lem_9 _ c)))
    replace this : ad D.L ℝ (ad D.L ℝ (aux_sym_8218 x) *ᵥ y) *ᵥ aux_sym_8218 a = 0 := (aux_eq_lem_10312 _ _).trans (neg_eq_zero.2 this)
    rwa [aux_eq_lem_5927, sub_mulVec, ← mulVec_mulVec, p y c, mulVec_zero, zero_sub, neg_eq_zero, ← mulVec_mulVec, aux_eq_lem_7051] at this
  · rw [aux_sym_10238 (W := ⊥) (U := ⊤) (fun x m => e.ge m _ (mem_connectedComponentIn D.mem)) x aux_lem_29828, zero_mulVec]
abbrev AuxNs6851 (D : AuxStruct54) (M : ℕ) (l : ℕ) [Fact l.Prime] := aux_sym_10459 D.L (aux_sym_10744 l) ‖(M : ℚ_[l])‖
section
variable {N l : ℕ} [Fact l.Prime] {g k : aux_sym_9710 D.n l}
theorem aux_le_lem_3607 (h : M ∣ N) : AuxNs6851 D N l ≤ AuxNs6851 D M l := aux_le_lem_5754 (norm_nonneg _) (norm_le_lem_221 h) (aux_lem_18451 M)
theorem mem_of_norm_lem_12 (n : 0 < N) (a : g ∈ G D.L ℚ_[l]) (p : aux_sym_5701 (aux_sym_10744 l) ‖(N : ℚ_[l])‖⁻¹ g) (h : k ∈ AuxNs6851 D (M * N ^ 2) l) :
    g⁻¹ * k * g ∈ AuxNs6851 D M l := aux_mem_lem_81 a p (by positivity) h (norm_nonneg _) (by
  have := (aux_lem_9971 (p := l) n).ne'
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]; apply le_of_eq; field_simp) (aux_lem_18451 M)
end
end aux_sym_6671.aux_sym_6929.AuxNs1318
