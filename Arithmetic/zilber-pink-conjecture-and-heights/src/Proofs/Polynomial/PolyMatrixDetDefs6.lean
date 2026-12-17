import Proofs.MvPolynomial.MvpolyPolyPowerSeries18
import Proofs.Matrix.MatrixDetIdealEq5
import Proofs.Derivation.DerivationMatrixDetDefs2
import Proofs.Matrix.MatrixDetSubmoduleDefs4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_10278
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424
open aux_sym_6671.aux_sym_6522 (AuxNs4585 aux_sym_3139 of_ideal_ring_hom_lem_14 aux_lem_4758 of_ring_hom_lem_98 aux_le_lem of_prime_lem_49 aux_lem_8855 aux_sym_9612 eq_zero_of_ideal_lem_4)
open aux_sym_7836 (AuxNs4060)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ Λ' : aux_sym_5566.AuxStruct24 l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : AuxStruct76 n m R} {b : AuxStruct76 n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : aux_sym_5046 n A}
  {Z Z' : aux_sym_3583 n A}

variable (p H μ) in
structure AuxStruct224 : Prop where
  hp : p.Prime
  o : p ≠ 2
  aux_sym_1573 : ∀ {A : Type} [CommRing A], AuxNs4262 p A → AuxStruct77 H μ A
  aux_sym_8744 : ∀ {A : Type} [CommRing A] {Λ} {g : aux_sym_5046 n A}, AuxNs4262 p A → g ∈ aux_sym_5566.G H Λ ⊤ → auxDef_3608 H Λ g
  wn : ∀ {Λ m} {R A : Type} [CommRing R] [CommRing A] {a : AuxStruct76 n m R} {φ : A →+* A} {x G}, a.AuxNs149 p H μ Λ → AuxNs4262 p A → Lift p φ →
    aux_sym_7528 p H a φ x G → aux_sym_1456 p H μ Λ G ∧ ∀ d, derivationRingHomSumDef H a a d x (φ.comp x) G
  aux_sym_7426 : ∀ {Λ m} {R A : Type} [CommRing R] [CommRing A] {a : AuxStruct76 n m R} {Z}, a.AuxNs149 p H μ Λ → AuxNs4262 p A → AuxNs1402 H μ Λ Z → ∀ x : R →+* A,
    ∃! x', AuxNs462 (aux_sym_6695 p A) x x' ∧ ∃ Y, aux_sym_6522 H a (aux_sym_6695 p A) x x' Y ∧ AuxNs6441 H μ (Y * ex H ((p : A) • Z))
theorem aux_decl_203 (s : aux_sym_5566.Std H) : ∃ c, 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → AuxStruct224 p H μ := by
  obtain ⟨c, c0, h⟩ := aux_decl_173 s
  obtain ⟨c1, -, h1⟩ := aux_sym_6671.aux_sym_6522.aux_sym_304 _ _ H s
  obtain ⟨c2, -, h2⟩ := aux_sym_6671.aux_sym_6522.aux_sym_7426 _ _ H s
  refine ⟨c + c1 + c2, by omega, fun p μ hp u w => ?_⟩
  obtain ⟨o, E⟩ := h p μ hp (by omega) w
  refine ⟨hp, by omega, fun P => E _ _ P.2 (mem_span_singleton_self _), fun {A _ Λ g} P h => ?_, fun ok P aux_sym_4565 f =>
    (((h1 _ p μ hp (by omega) w _ _ _ ok _ _ _ P aux_sym_4565).2 _ f).imp_right And.left), fun ok P z x =>
    (h2 _ p μ hp (by omega) w _ _ _ ok _ _ _ x (of_prime_lem_49 hp (by omega) P)).1 _ z⟩
  have E := E _ _ P.2 (mem_span_singleton_self _)
  have aux_sym_843 : IsUnit (2 * 3 : A) := by convert E.aux_sym_843 using 1; norm_num
  have γ : aux_sym_5566.AuxStruct77 H A := ⟨isUnit_of_mul_isUnit_left aux_sym_843, isUnit_of_mul_isUnit_right aux_sym_843, E.k, fun i hi => by
    have := congrArg (Int.castRingHom A).mapMatrix (s.aux_sym_8728 i hi)
    rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from aux_sym_5566.aux_sym_7816 i] at this
    rw [aux_sym_5566.aux_sym_7816]; exact this⟩
  obtain ⟨g', -, e⟩ := aux_sym_5566.aux_sym_10.aux_lem_3476 γ h
  exact ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse e), aux_sym_5566.aux_sym_10.aux_lem_5962 γ h⟩, fun i j z => by_contra fun c =>
    z (aux_sym_5566.aux_sym_10.aux_mem_lem_1235 h i j c)⟩
theorem aux_sym_6218 {Q : ∀ (_ : ℕ) {n l : ℕ}, AuxNs4060 n l → (Fin l → ℤ) → aux_sym_5566.AuxStruct24 l → ℕ → Prop}
    (h : ∀ p n l (H : AuxNs4060 n l) μ Λ c, AuxStruct224 p H μ → Q p H μ Λ c) : auxDef_4276 Q :=
  fun n l H s => (aux_decl_203 s).imp fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c (a.2 p μ hp b w)⟩

theorem of_ring_hom_lem_8 (h : aux_sym_7528 p H a φ x G) (τ : A →+* B) {ψ : B →+* B} (e : ψ.comp τ = τ.comp φ) : aux_sym_7528 p H a ψ (τ.comp x) (G.map τ) := by
  obtain ⟨Y, t, rfl⟩ := h
  refine ⟨Y.map τ, ?_, Matrix.map_mul⟩
  rw [← RingHom.comp_assoc x τ ψ, e]; exact of_ideal_ring_hom_lem_14 τ (aux_le_lem τ) t
theorem aux_lem_10019 (d : aux_sym_10287 A) : (1 : aux_sym_5046 n A).map d = 0 := by
  ext i j; simp [one_apply, apply_ite d]
theorem aux_lem_9328 {d : aux_sym_10287 A} {y : R' →+* A} (h : derivationRingHomSumDef H a b d x y g) (e : g' * g = 1) : derivationRingHomSumDef H b a d y x g' := by
  have z := aux_sym_6671.aux_sym_6522.aux_sym_10149.aux_eq_lem_12750 d g' g
  rw [e, aux_lem_10019] at z
  rw [derivationRingHomSumDef, ← mul_one (_ + _), ← mul_eq_one_comm.1 e, ← mul_assoc, add_mul, mul_assoc g', ← h, mul_add, ← add_assoc, ← z, zero_add,
    ← mul_assoc, e, one_mul]
theorem det_lem_30 {c : A} (r : IsRegular c) (e : g * g' = c • 1) : IsRegular g.det :=
  (isRegular_mul_iff.1 (by rw [← det_mul, e, det_smul, det_one, mul_one]; exact r.pow _)).1
theorem aux_eq_lem_3120 {c : A} (r : IsRegular c) (e : g * g' = c • 1) (h : G * g = G' * g) : G = G' :=
  aux_eq_lem_12856 r (by rw [← mul_one G, ← mul_one G', ← mul_smul_comm, ← mul_smul_comm, ← e, ← mul_assoc, h, mul_assoc])
theorem aux_sym_8770 {I : Ideal A} [IsHausdorff I A] (u : (p : A) ∈ I) (s : ∀ w : R, ∃ a, (p : R) ∣ w - a ^ p) (h : AuxNs462 I x x') : x' = x := by
  have : ∀ k w, x' w - x w ∈ I ^ (k + 1) := fun k => by
    induction k with
    | zero => rw [zero_add, pow_one]; exact h
    | succ k ih =>
      intro w
      obtain ⟨a, b, e⟩ := s w
      obtain ⟨r, f⟩ := Polynomial.powAddExpansion (x a) (x' a - x a) p
      have : x' w - x w = (x' b - x b) * p + (x' a - x a) * (p * x a ^ (p - 1) + r * (x' a - x a)) := by
        rw [add_sub_cancel] at f
        rw [sub_eq_iff_eq_add.1 e]; simp only [map_add, map_mul, map_pow, map_natCast]
        linear_combination f
      rw [this, pow_succ]
      exact add_mem (Ideal.mul_mem_mul (ih b) u) (Ideal.mul_mem_mul (ih a) (add_mem (I.mul_mem_right _ u) (I.mul_mem_left _ (h a))))
  exact RingHom.ext fun w => sub_eq_zero.1 (eq_zero_of_ideal_lem_4 (I := I) fun k => Ideal.pow_le_pow_right k.le_succ (this k w))
theorem aux_exists_lem_571 (w : aux_sym_4396 p W) (c : W) : ∃ a, (p : W) ∣ c - a ^ p := by
  have := Ideal.Quotient.nontrivial_iff.2 w.2.2.1.ne_top
  have := (Ideal.Quotient.mk (aux_sym_6695 p W)).domain_nontrivial
  obtain ⟨a, e⟩ := w.2.2.2 _ (Polynomial.monic_X_pow_sub_C c w.1.ne_zero) (by
    rw [Polynomial.degree_X_pow_sub_C w.1.pos]; exact_mod_cast w.1.pos)
  exact ⟨a, dvd_sub_comm.1 (by simpa using e)⟩
theorem aux_decl_274 (h : Lie.AuxNs120 H.L g) : auxDef_3608 H ⊤ g := ⟨h, fun _ _ _ => trivial⟩
theorem aux_sym_5807 : auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) g ↔ auxDef_3608 H ⊤ g ∧ AuxNs6441 H μ g ∧ AuxNs6441 H (-μ) g := by
  have z : ∀ i j, H.wt i - H.wt j ∈ aux_sym_5566.aux_sym_1389 ⊤ μ ↔ H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ := fun i j => by
    simp [aux_sym_5566.aux_sym_1389, sub_eq_zero]
  simp only [auxDef_3608, AuxNs6441, z, dotProduct_neg]
  exact ⟨fun h => ⟨⟨h.1, fun _ _ _ => trivial⟩, fun i j c => by_contra fun e => c.ne (h.2 i j e), fun i j c =>
    by_contra fun e => c.ne (by rw [h.2 i j e])⟩, fun h => ⟨h.1.1, fun i j e => by
      have := mt (h.2.1 i j) e; have := mt (h.2.2 i j) e; omega⟩⟩
theorem aux_eq_lem_9048 (h : auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) g) : g * aux_sym_2935 p H μ A = aux_sym_2935 p H μ A * g := by
  ext i j
  rw [aux_sym_2935, mul_diagonal, diagonal_mul, mul_comm]
  by_cases e : g i j = 0
  · rw [e, mul_zero, mul_zero]
  · have := mt ((aux_sym_5807.1 h).2.1 i j) e
    have := mt ((aux_sym_5807.1 h).2.2 i j) e
    rw [dotProduct_neg, dotProduct_neg] at this
    rw [show H.wt j ⬝ᵥ μ = H.wt i ⬝ᵥ μ by omega]
theorem aux_lem_29681 (d : Fin n → A) : AuxNs6441 H μ (diagonal d) := aux_iff_lem_1697.2 (aux_lem_25459 (aux_sym_233 μ).zero_mem d)
theorem aux_eq_lem_15509 (h : g * ad H.L A Z = ad H.L A Z' * g) : g * ex H Z = ex H Z' * g := by
  rw [ex, ex, mul_add, mul_add, add_mul, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, sq, sq, ← mul_assoc, h,
    mul_assoc, h, mul_assoc]

namespace AuxStruct224
variable (K : AuxStruct224 p H μ) (ok : a.AuxNs149 p H μ Λ) (P : AuxNs4262 p A)
include K ok P
theorem aux_exists_lem_380 (h : AuxNs462 (aux_sym_6695 p A) x x') : ∃! Y, aux_sym_6522 H a (aux_sym_6695 p A) x x' Y := (aux_sym_3139 ok).aux_exists_lem_380 K.hp (of_prime_lem_49 K.hp K.o P) h
theorem aux_sym_7843 {x'' Y'} (t : aux_sym_6522 H a (aux_sym_6695 p A) x x' Y) (t' : aux_sym_6522 H a (aux_sym_6695 p A) x' x'' Y') : aux_sym_6522 H a (aux_sym_6695 p A) x x'' (Y' * Y) :=
  (aux_sym_3139 ok).aux_lem_31803 K.hp (of_prime_lem_49 K.hp K.o P) t.1 t t'.1 t'
theorem aux_lem_20795 (t : aux_sym_6522 H a (aux_sym_6695 p A) x x' Y) : auxDef_3608 H Λ Y ∧ ∀ i j, (p : A) ∣ (Y - 1) i j :=
  (aux_sym_3139 ok).aux_lem_20795 K.hp (of_prime_lem_49 K.hp K.o P) t.1 t
theorem of_ring_hom_lem_28 (x : R →+* A) : aux_sym_6522 H a (aux_sym_6695 p A) x x 1 := by
  obtain ⟨Y, t, u⟩ := K.aux_exists_lem_380 ok P (x := x) fun f => (sub_self (x f)).symm ▸ zero_mem _
  exact (K.aux_lem_20795 ok P t).1.1.1.mul_eq_left.1 (u _ (K.aux_sym_7843 ok P t t)) ▸ t
theorem exists_of_ring_hom_lem (aux_sym_4565 : Lift p φ) (x : R →+* A) : ∃! G, aux_sym_7528 p H a φ x G := by
  obtain ⟨Y, t, u⟩ := K.aux_exists_lem_380 ok P (of_ring_hom_lem_98 (x := x) aux_sym_4565 ok.pad.2)
  exact ⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => u Y' t' ▸ e⟩
theorem aux_lem_33511 (e : φ.comp x = x.comp a.φ) : aux_sym_7528 p H a φ x (a.G.map x) := ⟨1, e ▸ K.of_ring_hom_lem_28 ok P _, (one_mul _).symm⟩
theorem aux_lem_22679 (h_step_33489 : b.AuxNs149 p H μ Λ') {η : R' →+* R} {Γ G₀ : aux_sym_5046 n R} (fl : ∀ i, derivationRingHomSumDef H a b (a.d i) (.id R) η Γ)
    (f : aux_sym_7528 p H b a.φ η G₀) (c : AuxNs4985 a.φ a.G G₀ Γ) (f1 : aux_sym_7528 p H a φ x G) (f2 : aux_sym_7528 p H b φ (x.comp η) G') :
    AuxNs4985 φ G G' (Γ.map x) := by
  obtain ⟨aux_sym_3415, t0, rfl⟩ := f
  obtain ⟨aux_sym_6754, t1, rfl⟩ := f1
  obtain ⟨aux_sym_10151, t2, rfl⟩ := f2
  obtain ⟨Y, t, -⟩ := K.aux_exists_lem_380 h_step_33489 P (x := (x.comp a.φ).comp η) (x' := (φ.comp x).comp η) fun f => t1.1 (η f)
  have aux_sym_7858 : aux_sym_3415.map x * b.G.map (x.comp η) * Γ.map x = Γ.map (x.comp a.φ) * a.G.map x := by
    have := congrArg (·.map x) c
    simp only [Matrix.map_mul] at this
    exact this
  rw [AuxNs4985, (K.aux_exists_lem_380 h_step_33489 P t2.1).unique t2 (K.aux_sym_7843 h_step_33489 P (of_ideal_ring_hom_lem_14 x (aux_le_lem x) t0) t), mul_assoc Y, mul_assoc Y, aux_sym_7858, ← mul_assoc,
    (aux_sym_3139 ok).eq_of_ring_hom_lem_372 K.hp (of_prime_lem_49 K.hp K.o P) t1.1 t1 (aux_sym_3139 h_step_33489) fl t, mul_assoc]
  rfl
end AuxStruct224
theorem aux_lem_22679 : ringHomDef_86 := aux_sym_6218 fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ _ _ _ _ _ _ _ _ h_step_33489 fl f c _ _ _ _ P _ => K.aux_lem_22679 ok P h_step_33489 fl f c

end aux_sym_6671.aux_sym_6390.aux_sym_10278
