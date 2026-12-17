import Proofs.Polynomial.PolyMatrixDet61

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_6424
open Matrix
open aux_sym_7836 (AuxNs4060)
open Lie (AuxNs120)
variable {n l p : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k : aux_sym_5046 n A} {x y Z Z' : aux_sym_3583 n A}

theorem aux_sym_35 {ι : Type} (I : Ideal A) [IsAdicComplete I A] (T : (ι → A) → ι → A)
    (h : ∀ k v v', (∀ i, v i - v' i ∈ I ^ k) → ∀ i, T v i - T v' i ∈ I ^ (k + 1)) : ∃! v, T v = v := by
  have m : ∀ k (a b : A), a ≡ b [SMOD (I ^ k • ⊤ : Submodule A A)] ↔ a - b ∈ I ^ k := fun k a b => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have z : ∀ v v' : ι → A, (∀ k i, v i - v' i ∈ I ^ k) → v = v' := fun v v' e => funext fun i => sub_eq_zero.1
    (IsHausdorff.haus (I := I) inferInstance _ fun k => (m k _ _).2 ((sub_zero (v i - v' i)).symm ▸ e k i))
  have it : ∀ k v v' i, T^[k] v i - T^[k] v' i ∈ I ^ k := fun k v v' => by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact h k _ _ ih
  choose v aux_sym_6589 using fun i => IsPrecomplete.prec (I := I) inferInstance (f := fun k => T^[k] 0 i) fun {a b} e => (m _ _ _).2 (by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le e
    rw [Function.iterate_add_apply]; exact it a _ _ i)
  have e : T v = v := z _ _ fun k i => Ideal.pow_le_pow_right k.le_succ (by
    have := sub_mem ((m _ _ _).1 (aux_sym_6589 i (k + 1))) (h k _ _ (fun i => (m _ _ _).1 (aux_sym_6589 i k)) i)
    rwa [Function.iterate_succ_apply', sub_sub_sub_cancel_left] at this)
  exact ⟨v, e, fun w q => z _ _ fun k i => by
    simpa only [Function.iterate_fixed q, Function.iterate_fixed e] using it k w v i⟩
theorem aux_decl_343 {K P P' Q Q' : aux_sym_5046 n A} (u : IsUnit K.det) (hP : Pᵀ * K = K * P') (hQ : Qᵀ * K = K * Q') (hg : gᵀ * K = K * g') :
    Q * (g * P) = g * P ↔ P' * g' * Q' = P' * g' := by
  have e1 : (g * P)ᵀ * K = K * (P' * g') := by rw [transpose_mul, mul_assoc, hg, ← mul_assoc, hP, mul_assoc]
  have e2 : (Q * (g * P))ᵀ * K = K * (P' * g' * Q') := by rw [transpose_mul, mul_assoc, hQ, ← mul_assoc, e1, mul_assoc]
  have v := (isUnit_iff_isUnit_det K).2 u
  exact ⟨fun h => v.mul_left_cancel (by rw [← e2, ← e1, h]), fun h => transpose_injective (v.mul_right_cancel (by rw [e2, e1, h]))⟩
theorem aux_eq_lem_12949 (a : auxDef_3608 H Λ g) : gᵀ * aux_sym_9261 H.L A = aux_sym_9261 H.L A * g⁻¹ :=
  (mul_nonsing_inv_cancel_right g _ (det_lem_27 a)).symm.trans (congrArg (· * g⁻¹) (L.aux_sym_10576.aux_sym_9261 a.1.2 (mul_nonsing_inv _ (det_lem_27 a))))
theorem aux_eq_lem_5308 (a : AuxNs1402 H μ Λ Z) : AuxNs51 H μ A *ᵥ Z = Z := funext fun i => by
  by_cases z : Z i = 0
  · simp [AuxNs51, mulVec_diagonal, z]
  · simp [AuxNs51, mulVec_diagonal, (a i z).1]
theorem aux_lem_22630 (e : AuxNs51 H μ A *ᵥ Z = Z) (a : aux_sym_8288 H Λ Z) : AuxNs1402 H μ Λ Z := fun i z =>
  ⟨by_contra fun c => z (by rw [← e]; simp [AuxNs51, mulVec_diagonal, c]), a i z⟩
theorem aux_eq_lem_9922 : aux_decl_406 H μ g * AuxNs51 H μ A = AuxNs51 H μ A * g * AuxNs51 H μ A ∧ AuxNs51 H μ A * aux_decl_406 H μ g = AuxNs51 H μ A * g * AuxNs51 H μ A := by
  rw [aux_decl_406, add_mul, mul_add, sub_mul, mul_sub, mul_assoc _ _ (AuxNs51 H μ A), ← mul_assoc (AuxNs51 H μ A) (_ * g), ← mul_assoc _ _ g, AuxStruct26]
  simp
theorem eq_of_ring_hom_lem_339 (τ : A →+* B) : (AuxNs51 H μ A).map τ = AuxNs51 H μ B := (diagonal_map (map_zero τ)).trans (by simp [AuxNs51, apply_ite τ])
theorem aux_lem_25242 (τ : A →+* B) : (aux_decl_406 H μ g).map τ = aux_decl_406 H μ (g.map τ) := by
  have : τ.mapMatrix (AuxNs51 H μ A) = AuxNs51 H μ B := eq_of_ring_hom_lem_339 τ
  show τ.mapMatrix _ = _
  rw [aux_decl_406, map_add, map_mul, map_mul, map_sub, map_one, this]; rfl
theorem of_ring_hom_lem_51 (u : IsUnit (aux_decl_406 H μ g)) (τ : A →+* B) : IsUnit (aux_decl_406 H μ (g.map τ)) := by
  rw [← aux_lem_25242]; exact u.map τ.mapMatrix
theorem aux_sym_9398 {I : Ideal A} (j : I ≤ Ideal.jacobson ⊥) {a : A} (h : IsUnit (Ideal.Quotient.mk I a)) : IsUnit a := by
  obtain ⟨b, e⟩ := h.exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have := Ideal.mem_jacobson_bot.1 (j (Ideal.Quotient.eq.1 (show Ideal.Quotient.mk I (a * b) = Ideal.Quotient.mk I 1 from e))) 1
  exact isUnit_of_mul_isUnit_left (y := b) (by simpa using this)
variable (p H μ) in
def aux_sym_76 (f : aux_sym_5046 n A) : aux_sym_5046 n A := of fun i j => (p : A) ^ (H.wt i ⬝ᵥ μ - H.wt j ⬝ᵥ μ).toNat * f i j
theorem aux_lem_13832 (τ : A →+* B) : (aux_sym_76 p H μ f).map τ = aux_sym_76 p H μ (f.map τ) := Matrix.ext fun _ _ => by simp [aux_sym_76]
theorem aux_lem_16939 {S} (a : aux_sym_5458 H S f) : aux_sym_5458 H S (aux_sym_76 p H μ f) := fun i j e => a i j (right_ne_zero_of_mul e)
theorem det_eq_lem_82 : aux_decl_814 H μ (aux_sym_2935 p H μ A * g) = (aux_decl_406 H (-μ) g).det := by
  rw [twoBlockTriangular_det _ (fun i => H.wt i ⬝ᵥ μ = 1) fun i a j b => by
    simp [aux_decl_406, AuxNs51, a, one_apply_ne (ne_of_apply_ne (H.wt · ⬝ᵥ μ) (b ▸ a)), diagonal_apply_ne _ (ne_of_apply_ne (H.wt · ⬝ᵥ μ) (b ▸ a))],
    show toSquareBlockProp (aux_decl_406 H (-μ) g) (fun i => ¬ H.wt i ⬝ᵥ μ = 1) = 1 from Matrix.ext fun i j => by
      simp [aux_decl_406, AuxNs51, toSquareBlockProp_def, i.2, one_apply, diagonal_apply, Subtype.ext_iff], det_one, mul_one]
  exact congrArg det (Matrix.ext fun i j => by
    simp [aux_decl_406, AuxNs51, aux_sym_2935, toSquareBlockProp_def, i.2, j.2, one_apply, diagonal_apply])

namespace AuxStruct77
variable (G : AuxStruct77 H μ A)
include G
theorem aux_iff_lem_1314 : AuxNs6441 H μ f ↔ AuxNs51 H μ A * f * AuxNs51 H μ A = AuxNs51 H μ A * f ∧ AuxNs51 H (-μ) A * (f * AuxNs51 H (-μ) A) = f * AuxNs51 H (-μ) A := by
  simp only [AuxNs6441, ← Matrix.ext_iff, ← forall_and, AuxNs51, diagonal_mul, mul_diagonal, dotProduct_neg, neg_inj]
  refine forall₂_congr fun i j => ?_
  obtain ⟨a, b⟩ := abs_le.1 (G.w i)
  obtain ⟨c, d⟩ := abs_le.1 (G.w j)
  generalize H.wt i ⬝ᵥ μ = u at *
  generalize H.wt j ⬝ᵥ μ = v at *
  interval_cases u <;> interval_cases v <;> simp [eq_comm]
theorem aux_eq_zero_lem_1660 : AuxNs51 H μ A *ᵥ G.h = 0 := funext fun i => by
  by_cases z : G.h i = 0
  · simp [AuxNs51, mulVec_diagonal, z]
  · simp [AuxNs51, mulVec_diagonal, show H.wt i = 0 from G.aux_lem_11758 i z]
theorem aux_eq_zero_lem_1702 (a : AuxNs6441 H μ f) : AuxNs51 H μ A *ᵥ f *ᵥ G.h = 0 := by
  rw [mulVec_mulVec, ← (G.aux_iff_lem_1314.1 a).1, ← mulVec_mulVec, aux_eq_zero_lem_1660, mulVec_zero]
theorem aux_sym_1002 (a : auxDef_3608 H Λ f) (u : IsUnit (aux_decl_406 H μ f)) (z : AuxNs51 H μ A *ᵥ f *ᵥ G.h = 0) : AuxNs6441 H μ f := by
  have y : AuxNs6441 H μ (ad H.L A (f *ᵥ G.h)) := aux_iff_lem_1697.2 (aux_sym_8288.ad fun i e => by
    have : H.wt i ⬝ᵥ μ ≠ -1 := fun c => e (by simpa [AuxNs51, mulVec_diagonal, c] using congrFun z i)
    have := abs_le.1 (G.w i)
    show 0 ≤ _ ⬝ᵥ μ
    omega)
  have aux_sym_2778 := (G.aux_iff_lem_1314.1 y).1
  have e := a.1.2 G.h
  rw [G.aux_eq_lem_6403] at e
  have d : aux_sym_6867 H μ A * AuxNs51 H μ A = -AuxNs51 H μ A := by
    rw [aux_sym_6867, AuxNs51, diagonal_mul_diagonal, diagonal_neg]; congr; ext i; split_ifs with c <;> simp [*]
  have y2 : AuxNs51 H μ A * ad H.L A (f *ᵥ G.h) = -AuxNs51 H μ A := u.mul_right_cancel (by
    rw [← aux_sym_2778, mul_assoc, neg_mul, aux_eq_lem_9922.2, ← mul_assoc, ← mul_assoc, aux_sym_2778, mul_assoc _ _ f, ← e, mul_assoc, mul_assoc, d,
      mul_neg, mul_neg, mul_assoc])
  have h_step_28263 : AuxNs51 H μ A * f * aux_sym_6867 H μ A = -(AuxNs51 H μ A * f) := by rw [mul_assoc, e, ← mul_assoc, y2, neg_mul]
  have aux_sym_9215 : AuxNs51 H μ A * f * AuxNs51 H μ A = AuxNs51 H μ A * f := by
    generalize AuxNs51 H μ A * f = M at h_step_28263
    ext i j
    have := congrFun₂ h_step_28263 i j
    obtain ⟨c, d⟩ := abs_le.1 (G.w j)
    simp only [aux_sym_6867, AuxNs51, mul_diagonal, Matrix.neg_apply] at this ⊢
    generalize H.wt j ⬝ᵥ μ = v at *
    interval_cases v
    · simp
    · simpa [eq_comm] using this
    · rw [Int.cast_one] at this
      simp only [Int.reduceNeg, reduceCtorEq, reduceIte]
      linear_combination (-Ring.inverse 2) * this + M i j * G.aux_sym_105
  refine G.aux_iff_lem_1314.2 ⟨aux_sym_9215, (aux_decl_343 G.k aux_eq_lem_1297 aux_eq_lem_1297 (aux_eq_lem_12949 a)).2 (u.mul_left_cancel ?_)⟩
  rw [← mul_assoc, ← mul_assoc, aux_eq_lem_9922.1, aux_sym_9215, mul_nonsing_inv_cancel_right _ _ (det_lem_27 a), AuxStruct26]
theorem aux_eq_lem_1108 (a : AuxNs1402 H μ Λ Z) : ex H Z * AuxNs51 H μ A = AuxNs51 H μ A := Matrix.ext_of_mulVec_single fun j => by
  rw [← mulVec_mulVec]
  exact G.aux_lem_1198 (Λ := ⊤) (fun i e => ⟨(a i e).1, trivial⟩) (aux_lem_22630 (by rw [mulVec_mulVec, AuxStruct26]) fun _ _ => trivial)
theorem aux_iff_lem_1477 (a : auxDef_3608 H Λ g) (u : IsUnit (aux_decl_406 H μ g)) (z : AuxNs1402 H μ Λ Z) :
    AuxNs6441 H μ (g * ex H Z) ↔ aux_decl_406 H μ g *ᵥ Z = -(AuxNs51 H μ A *ᵥ g *ᵥ G.h) := by
  have e : AuxNs51 H μ A *ᵥ (g * ex H Z) *ᵥ G.h = aux_decl_406 H μ g *ᵥ Z + AuxNs51 H μ A *ᵥ g *ᵥ G.h := by
    rw [← mulVec_mulVec, G.aux_eq_lem_10024 z, mulVec_add, mulVec_add, add_comm, ← aux_eq_lem_5308 z, mulVec_mulVec Z (aux_decl_406 H μ g), aux_eq_lem_9922.1,
      ← mulVec_mulVec, ← mulVec_mulVec]
  rw [eq_neg_iff_add_eq_zero, ← e]
  exact ⟨G.aux_eq_zero_lem_1702, G.aux_sym_1002 (aux_lem_31527 a (G.aux_lem_4144 z)) (by rwa [aux_decl_406, mul_assoc, mul_assoc, G.aux_eq_lem_1108 z, ← mul_assoc])⟩
theorem aux_lem_9450 (a : aux_sym_5458 H Λ g) (u : IsUnit (aux_decl_406 H μ g)) (b : aux_sym_5458 H Λ k) : AuxNs1402 H μ Λ ((aux_decl_406 H μ g)⁻¹ *ᵥ AuxNs51 H μ A *ᵥ k *ᵥ G.h) := by
  have d := (isUnit_iff_isUnit_det _).1 u
  have s : aux_sym_5458 H Λ (AuxNs51 H μ A) := aux_lem_25459 Λ.zero_mem _
  have q : ∀ a ∈ (Λ : Set (Fin l → ℤ)), ∀ b ∈ (Λ : Set (Fin l → ℤ)), a + b ∈ (Λ : Set (Fin l → ℤ)) :=
    fun _ s _ t => Λ.add_mem s t
  have s1 : aux_sym_5458 H Λ (1 - AuxNs51 H μ A) := by rw [AuxNs51, ← diagonal_one, diagonal_sub]; exact aux_lem_25459 Λ.zero_mem _
  have aux_sym_4813 : aux_sym_5458 H Λ (aux_decl_406 H μ g) := ((s.mul a q).mul s q).add s1
  have s2 : aux_sym_5458 H Λ (aux_decl_406 H μ g)⁻¹ := aux_sym_5458.aux_decl_130 Λ.toAddSubmonoid aux_sym_4813 d
  have aux_sym_7098 : aux_sym_8288 H Λ G.h := fun i h => by rw [show H.wt i = 0 from G.aux_lem_11758 i h]; exact Λ.zero_mem
  have e : AuxNs51 H μ A * ((aux_decl_406 H μ g)⁻¹ * AuxNs51 H μ A) = (aux_decl_406 H μ g)⁻¹ * AuxNs51 H μ A := u.mul_left_cancel (by
    rw [← mul_assoc, aux_eq_lem_9922.1.trans aux_eq_lem_9922.2.symm, mul_assoc, mul_nonsing_inv_cancel_left _ _ d, AuxStruct26])
  refine aux_lem_22630 ?_ (s2.aux_sym_192 (s.aux_sym_192 (b.aux_sym_192 aux_sym_7098 q) q) q)
  generalize k *ᵥ G.h = v
  rw [mulVec_mulVec v, mulVec_mulVec v, e]
theorem aux_sym_7269 (a : auxDef_3608 H Λ g) (u : IsUnit (aux_decl_406 H μ g)) : ∃! Z, AuxNs1402 H μ Λ Z ∧ AuxNs6441 H μ (g * ex H Z) := by
  have d := (isUnit_iff_isUnit_det _).1 u
  have z : AuxNs1402 H μ Λ _ := aux_sym_8288.aux_sym_191 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) (G.aux_lem_9450 a.2 u a.2)
  have b := fun Z => G.aux_iff_lem_1477 (Z := Z) a u
  generalize AuxNs51 H μ A *ᵥ g *ᵥ G.h = v at z b
  refine ⟨_, ⟨z, (b _ z).2 (by rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ d, one_mulVec])⟩, fun Z h => ?_⟩
  rw [← mulVec_neg, ← (b Z h.1).1 h.2, mulVec_mulVec, nonsing_inv_mul _ d, one_mulVec]
theorem aux_lem_27439 (a : auxDef_3608 H Λ g) (h : AuxNs6441 H μ g) : IsUnit (aux_decl_406 H μ g) := (isUnit_iff_isUnit_det _).2 <| isUnit_det_of_right_inverse (B := aux_decl_406 H μ g⁻¹) (by
  rw [aux_decl_406, aux_decl_406, (G.aux_iff_lem_1314.1 h).1, add_mul, mul_add, mul_add, ← mul_assoc, ← mul_assoc, (G.aux_iff_lem_1314.1 h).1,
    mul_nonsing_inv_cancel_right _ _ (det_lem_27 a), ← (G.aux_iff_lem_1314.1 h).1]
  simp only [mul_sub, sub_mul, one_mul, mul_one, ← mul_assoc, AuxStruct26, (G.aux_iff_lem_1314.1 h).1]
  abel)
theorem of_ideal_lem_83 {I : Ideal A} (j : I ≤ Ideal.jacobson ⊥) (h : IsUnit (aux_decl_406 H μ (g.map (Ideal.Quotient.mk I)))) : IsUnit (aux_decl_406 H μ g) :=
  (isUnit_iff_isUnit_det _).2 (aux_sym_9398 j (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, aux_lem_25242]; exact (isUnit_iff_isUnit_det _).1 h))
theorem of_det_lem_9 (a : auxDef_3608 H Λ g) (u : IsUnit (aux_decl_406 H (-μ) g).det) : IsUnit (aux_decl_406 H μ g⁻¹) := by
  have : (aux_decl_406 H (-μ) g)ᵀ * aux_sym_9261 H.L A = aux_sym_9261 H.L A * aux_decl_406 H μ g⁻¹ := by
    rw [aux_decl_406, aux_decl_406, transpose_add, transpose_mul, transpose_mul, transpose_sub, transpose_one, add_mul, sub_mul, mul_assoc, mul_assoc,
      aux_eq_lem_1297, ← mul_assoc gᵀ, aux_eq_lem_12949 a, ← mul_assoc, ← mul_assoc, aux_eq_lem_1297, mul_add, mul_sub, one_mul, mul_one, mul_assoc, mul_assoc, mul_assoc]
  have := congrArg det this
  rw [det_mul, det_mul, det_transpose, mul_comm] at this
  exact (isUnit_iff_isUnit_det _).2 (G.k.mul_left_cancel this ▸ u)
theorem exists_of_ideal_lem {π : A} (r : IsRegular π) (j : π ∈ Ideal.jacobson ⊥) (a : auxDef_3608 H Λ g)
    (h : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) : ∃! Z, AuxNs1402 H μ Λ Z ∧ AuxNs6441 H μ (g * ex H (π • Z)) := by
  have G' := G.map (Ideal.Quotient.mk (Ideal.span {π}))
  have h' : AuxNs6441 H μ (g.map (Ideal.Quotient.mk (Ideal.span {π}))) := fun i j e =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (h i j e))
  have u' := G'.aux_lem_27439 (of_ring_hom_lem_48 a _) h'
  obtain ⟨Z, ⟨z, e⟩, u⟩ := G.aux_sym_7269 a (G.of_ideal_lem_83 ((Ideal.span_singleton_le_iff_mem _).2 j) u')
  have := (G'.aux_sym_7269 (of_ring_hom_lem_48 a _) u').unique (y₂ := 0) ⟨aux_sym_8288.map (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z _, by
    rw [← G.aux_eq_lem_8174, ← Matrix.map_mul]; exact aux_decl_667 e _⟩ ⟨fun _ e => (e rfl).elim, by rwa [aux_eq_lem_5043, mul_one]⟩
  choose Y hY using fun i => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun this i))
  obtain rfl : Z = π • Y := funext hY
  exact ⟨Y, ⟨fun i c => z i fun q => c (r.left.mul_left_eq_zero_iff.1 q), e⟩, fun Y' h => funext fun i => r.left
    (congrFun (u (π • Y') ⟨aux_sym_8288.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) h.1 π, h.2⟩) i)⟩
theorem aux_eq_lem_7882 (x : aux_sym_3583 n A) : (p : A) • (aux_sym_2935 p H μ A * ad H.L A x) = ad H.L A (aux_sym_2935 p H μ A *ᵥ x) * aux_sym_2935 p H μ A := by
  rw [← smul_mul_assoc, aux_sym_2935, ← diagonal_smul]
  refine aux_sym_5325 (μ := μ) _ _ _ (fun q i j e => ?_) x
  have := abs_le.1 (G.w q); have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  rw [Pi.smul_apply, smul_eq_mul, ← pow_succ', ← pow_add]
  congr 1; omega
theorem aux_eq_lem_639 : aux_sym_2935 p H μ A * aux_sym_2935 p H (-μ) A = (p : A) ^ 2 • 1 := by
  rw [aux_sym_2935, aux_sym_2935, diagonal_mul_diagonal, smul_one_eq_diagonal]
  congr; ext i
  have := abs_le.1 (G.w i)
  rw [← pow_add, dotProduct_neg]; congr 1; omega
theorem aux_eq_lem_15297 {s : ℤ} {a b : ℕ} (z : aux_sym_8288 H {v | v ⬝ᵥ μ = s} Z) (e : s + b = a) :
    (p : A) ^ a • (aux_sym_2935 p H μ A * ad H.L A Z) = (p : A) ^ b • (ad H.L A Z * aux_sym_2935 p H μ A) := Matrix.ext fun i j => by
  by_cases c : ad H.L A Z i j = 0
  · simp [aux_sym_2935, c]
  have := z.ad i j c
  have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  simp only [Set.mem_setOf, sub_dotProduct, aux_sym_2935, Matrix.smul_apply, diagonal_mul, mul_diagonal, smul_eq_mul] at *
  rw [mul_comm (ad H.L A Z i j), ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  congr 2; omega
theorem aux_eq_lem_1038 (z : AuxNs1402 H μ Λ Z) : aux_sym_2935 p H μ A * ex H Z = ex H ((p : A) • Z) * aux_sym_2935 p H μ A := by
  have := G.aux_eq_lem_15297 (p := p) (a := 0) (b := 1) (fun i e => (z i e).1) rfl
  rw [pow_zero, one_smul, pow_one, ← smul_mul_assoc, ← L.aux_sym_8511] at this
  simp only [ex, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, this]
  rw [mul_assoc _ (aux_sym_2935 p H μ A), this, mul_assoc]
theorem aux_eq_lem_7915 (z : AuxNs1402 H (-μ) Λ Z) : ex H Z * aux_sym_2935 p H μ A = aux_sym_2935 p H μ A * ex H ((p : A) • Z) := by
  have := G.aux_eq_lem_15297 (p := p) (s := 1) (a := 1) (b := 0) (fun i e => neg_inj.1 ((dotProduct_neg _ _).symm.trans (z i e).1)) rfl
  rw [pow_zero, one_smul, pow_one, ← mul_smul_comm, ← L.aux_sym_8511] at this
  simp only [ex, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, this]
  rw [mul_assoc _ (aux_sym_2935 p H μ A), this, mul_assoc]
theorem aux_eq_lem_3176 (a : AuxNs6441 H μ f) : f * aux_sym_2935 p H μ A = aux_sym_2935 p H μ A * aux_sym_76 p H μ f := Matrix.ext fun i j => by
  rw [aux_sym_2935, mul_diagonal, diagonal_mul, aux_sym_76, of_apply]
  by_cases c : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ
  · simp [a i j c]
  have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  rw [mul_comm, ← mul_assoc, ← pow_add]
  congr 2; omega
theorem aux_lem_28637 (r : IsRegular (p : A)) (a : auxDef_3608 H Λ g) (e : g * aux_sym_2935 p H μ A = aux_sym_2935 p H μ A * g') : auxDef_3608 H Λ g' := by
  have d := congrArg det e
  rw [det_mul, det_mul, mul_comm, aux_sym_2935, det_diagonal, Finset.prod_pow_eq_pow_sum] at d
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 ((r.pow _).left d ▸ det_lem_27 a), fun x => aux_eq_lem_12943 (H := H) (μ := μ) r (aux_eq_lem_12856 r ?_)⟩,
    fun i j c => a.2 i j fun z => c ((r.pow _).left.mul_left_eq_zero_iff.1 ((diagonal_mul _ g' i j).symm.trans
      ((congrFun₂ e i j).symm.trans ((mul_diagonal _ g i j).trans (by rw [z, zero_mul])))))⟩
  rw [← mul_assoc, ← e, mul_assoc, ← mul_smul_comm, G.aux_eq_lem_7882, ← mul_assoc, a.1.2, mulVec_mulVec, mul_assoc, e, ← mul_assoc,
    ← mulVec_mulVec, ← G.aux_eq_lem_7882, smul_mul_assoc, mul_assoc]
theorem aux_sym_10918 (r : IsRegular (p : A)) (j : (p : A) ∈ Ideal.jacobson ⊥) (a : auxDef_3608 H Λ g)
    (h : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → (p : A) ∣ g i j) : ∃ g', auxDef_3608 H Λ g' ∧ g * aux_sym_2935 p H μ A = aux_sym_2935 p H μ A * g' := by
  obtain ⟨Z, ⟨z, e⟩, -⟩ := G.exists_of_ideal_lem r j a h
  have := G.aux_eq_lem_3176 (p := p) e
  rw [mul_assoc, ← G.aux_eq_lem_1038 z, ← mul_assoc] at this
  have := (mul_nonsing_inv_cancel_right _ _ (det_lem_27 (G.aux_lem_4144 z))).symm.trans ((congrArg (· * (ex H Z)⁻¹) this).trans (mul_assoc _ _ _))
  exact ⟨_, G.aux_lem_28637 r a this, this⟩
end AuxStruct77

end aux_sym_6671.aux_sym_4504.aux_sym_6424
