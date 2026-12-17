import Proofs.Polynomial.PolyMatrixDetEq53
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.PolyMatrixNs11
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4504.PolyMatrixNs28 Polynomial
open aux_sym_6671.aux_sym_5566.aux_sym_5531 (exp_eq_zero_lem_5 aux_lem_14521)
open IsNilpotent (exp)
variable {n ρ : ℕ} {L : MatrixSumStruct n} {R : Type} [CommRing R]
section
variable {V A : Type} [AddCommGroup V] [Module R V] [Ring A] [Algebra R A] {Φ : A →ₗ[R] Module.End R V}
variable (Φ) in
structure aux_sym_1634 : Prop where
  one : Φ 1 = 1
  mul : ∀ {a b}, Commute a b → Φ (a * b) = Φ a * Φ b
theorem aux_sym_1634.pow (h : aux_sym_1634 Φ) (a) (k : ℕ) : Φ (a ^ k) = Φ a ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, h.one]
  | succ k ih => rw [pow_succ, pow_succ, h.mul ((Commute.refl a).pow_left k), ih]
theorem aux_sym_1634.aux_sym_209 (h : aux_sym_1634 Φ) {a} (n : IsNilpotent a) : IsNilpotent (Φ a) := n.imp fun k e => by rw [← h.pow, e, map_zero]
variable [Module ℚ A] [Module ℚ (Module.End R V)]
theorem aux_sym_1634.ex (h : aux_sym_1634 Φ) {a} (n : IsNilpotent a) : Φ (exp a) = exp (Φ a) := by
  obtain ⟨k, e⟩ := n
  rw [IsNilpotent.exp_eq_sum e, IsNilpotent.exp_eq_sum (k := k) (by rw [← h.pow, e, map_zero]), map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_rat_smul, h.pow]
theorem eq_of_exp_lem_4 {a b : Module.End R V} (c : Commute a b) (aux_sym_2268 : IsNilpotent a) (nb : IsNilpotent b) {β : V}
    (h : exp a β = exp b β) : a β = b β := by
  have aux_sym_6544 := c.isNilpotent_sub aux_sym_2268 nb
  rw [← add_sub_cancel b a, IsNilpotent.exp_add_of_commute (c.symm.sub_right rfl) nb aux_sym_6544, Module.End.mul_apply] at h
  replace h := ((Module.End.isUnit_iff _).1 nb.isUnit_exp).1 h
  obtain ⟨d, e, k⟩ := aux_lem_14521 aux_sym_6544
  rw [e, mul_assoc, (k _ rfl).eq, ← mul_assoc, add_assoc, ← one_add_mul, LinearMap.add_apply, Module.End.one_apply, add_eq_left] at h
  exact sub_eq_zero.1 (((Module.End.isUnit_iff _).1 ((k _ rfl).isNilpotent_mul_right aux_sym_6544).isUnit_one_add).1
    (h.trans (map_zero _).symm) : (a - b) β = 0)
end
abbrev aux_sym_1473 (n : ℕ) (R : Type) [CommRing R] := aux_sym_3583 n R →ₗ[R] aux_sym_5046 n R
def aux_sym_3102 : aux_sym_5046 n R →ₗ[R] Module.End R (aux_sym_1473 n R) := LinearMap.mk₂ R (fun A β => LinearMap.mulLeft R A ∘ₗ β)
  (fun _ _ _ => LinearMap.ext fun _ => add_mul _ _ _) (fun _ _ _ => LinearMap.ext fun _ => smul_mul_assoc _ _ _)
  (fun _ _ _ => LinearMap.ext fun _ => mul_add _ _ _) fun _ _ _ => LinearMap.comp_smul _ _ _
def aux_sym_6506 : aux_sym_5046 n R →ₗ[R] Module.End R (aux_sym_1473 n R) := LinearMap.mk₂ R (fun A β => LinearMap.mulRight R A ∘ₗ β)
  (fun _ _ _ => LinearMap.ext fun _ => mul_add _ _ _) (fun _ _ _ => LinearMap.ext fun _ => mul_smul_comm _ _ _)
  (fun _ _ _ => LinearMap.ext fun _ => add_mul _ _ _) fun _ _ _ => LinearMap.comp_smul _ _ _
def aux_sym_8069 : aux_sym_5046 n R →ₗ[R] Module.End R (aux_sym_1473 n R) := LinearMap.mk₂ R (fun A β => β ∘ₗ toLin' A)
  (fun _ _ _ => by rw [map_add, LinearMap.comp_add]) (fun _ _ _ => by rw [map_smul, LinearMap.comp_smul])
  (fun _ _ _ => rfl) fun _ _ _ => rfl
theorem aux_eq_lem_13556 (A : aux_sym_5046 n R) (β x) : aux_sym_3102 A β x = A * β x := rfl
theorem aux_eq_lem_5436 (A : aux_sym_5046 n R) (β x) : aux_sym_6506 A β x = β x * A := rfl
theorem aux_eq_lem_1398 (A : aux_sym_5046 n R) (β x) : aux_sym_8069 A β x = β (A *ᵥ x) := congrArg β (toLin'_apply A x)
theorem aux_eq_lem_5151 {a b : Module.End R (aux_sym_1473 n R)} (h : ∀ β x, a β x = b β x) : a = b := LinearMap.ext fun β => LinearMap.ext (h β)
theorem aux_sym_3518 : aux_sym_1634 (aux_sym_3102 (n := n) (R := R)) := ⟨aux_eq_lem_5151 fun _ _ => by rw [aux_eq_lem_13556, one_mul]; rfl, fun _ => aux_eq_lem_5151 fun _ _ => by
  simp only [Module.End.mul_apply, aux_eq_lem_13556, mul_assoc]⟩
theorem aux_sym_10144 : aux_sym_1634 (aux_sym_6506 (n := n) (R := R)) := ⟨aux_eq_lem_5151 fun _ _ => by rw [aux_eq_lem_5436, mul_one]; rfl, fun c => aux_eq_lem_5151 fun _ _ => by
  rw [c.eq]; simp only [Module.End.mul_apply, aux_eq_lem_5436, mul_assoc]⟩
theorem aux_sym_4410 : aux_sym_1634 (aux_sym_8069 (n := n) (R := R)) := ⟨aux_eq_lem_5151 fun _ _ => by rw [aux_eq_lem_1398, one_mulVec]; rfl, fun c => aux_eq_lem_5151 fun _ _ => by
  rw [c.eq]; simp only [Module.End.mul_apply, aux_eq_lem_1398, mulVec_mulVec]⟩
theorem aux_lem_27534 (a b : aux_sym_5046 n R) : Commute (aux_sym_3102 a) (aux_sym_8069 b) :=
  show aux_sym_3102 a * aux_sym_8069 b = aux_sym_8069 b * aux_sym_3102 a from aux_eq_lem_5151 fun _ _ => by simp only [Module.End.mul_apply, aux_eq_lem_13556, aux_eq_lem_1398]
theorem aux_lem_24795 (a b : aux_sym_5046 n R) : Commute (aux_sym_3102 a) (aux_sym_6506 b) :=
  show aux_sym_3102 a * aux_sym_6506 b = aux_sym_6506 b * aux_sym_3102 a from aux_eq_lem_5151 fun _ _ => by simp only [Module.End.mul_apply, aux_eq_lem_13556, aux_eq_lem_5436, mul_assoc]
theorem aux_sym_6461 (a b : aux_sym_5046 n R) : Commute (aux_sym_8069 a) (aux_sym_6506 b) :=
  show aux_sym_8069 a * aux_sym_6506 b = aux_sym_6506 b * aux_sym_8069 a from aux_eq_lem_5151 fun _ _ => by simp only [Module.End.mul_apply, aux_eq_lem_5436, aux_eq_lem_1398]
section
variable (u : IsUnit (aux_sym_9261 L R).det)
include u
theorem rep (φ : aux_sym_3583 n R →ₗ[R] R) : ∃ y, ∀ x, x ⬝ᵥ aux_sym_9261 L R *ᵥ y = φ x := ⟨(aux_sym_9261 L R)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
  rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
theorem aux_decl_300 {δ : aux_sym_5046 n R} (d : ∀ x, ad L R (δ *ᵥ x) = δ * ad L R x - ad L R x * δ) : ∃ y, δ = ad L R y := by
  obtain ⟨y, e⟩ := rep u (traceLinearMap _ R R ∘ₗ LinearMap.mulRight R δ ∘ₗ aux_sym_5248 L R)
  refine ⟨y, ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (aux_lem_10768 fun a b => ?_)⟩
  have : _ = (ad L R (ad L R b *ᵥ a) * δ).trace := e (ad L R b *ᵥ a)
  rw [trace_eq_lem_82, aux_eq_lem_5927] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, trace_eq_lem_82, trace_eq_lem_82, d, aux_eq_lem_5927]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L R a) _ (ad L R b)] at this ⊢
  exact this.symm
end
def aux_sym_9784 (ρ : ℕ) (M : aux_sym_5046 n R) : Prop :=
  ∀ (P : Matrix (Fin (ρ + 1)) (Fin n) R) (Q : Matrix (Fin n) (Fin (ρ + 1)) R), (P * M * Q).det = 0
theorem aux_sym_9784.mul {M : aux_sym_5046 n R} (h : aux_sym_9784 ρ M) (U V : aux_sym_5046 n R) : aux_sym_9784 ρ (U * M * V) := fun P Q => by
  simpa only [Matrix.mul_assoc] using h (P * U) (V * Q)
theorem of_matrix_lem_205 (B : Matrix (Fin n) (Fin ρ) R) (C : Matrix (Fin ρ) (Fin n) R) : aux_sym_9784 ρ (B * C) := fun P Q => by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc]
  generalize P * B = A, C * Q = A'
  rw [show A * A' = (of fun i => (Fin.cons 0 (A i) : Fin (ρ + 1) → R)) * of (Fin.cons 0 A' : Fin (ρ + 1) → Fin (ρ + 1) → R) by
    ext i k; simp [mul_apply, Fin.sum_univ_succ]; rfl, det_mul, det_eq_zero_of_column_eq_zero 0 fun _ => rfl, zero_mul]
variable (L ρ) in
def aux_sym_8954 (h : aux_sym_3583 n R) : Prop := ∃ (S : aux_sym_5046 n R) (B : Matrix (Fin n) (Fin ρ) R) (C : Matrix (Fin ρ) (Fin n) R), ad L R h = B * C ∧
  ∀ i, ad L R ((1 - ad L R h * S)ᵀ i) * (1 - ad L R h * S) = 0 ∧ ad L R ((1 - ad L R h * S)ᵀ i) *ᵥ h = 0
variable {h : aux_sym_3583 n R} {g g' : aux_sym_5046 n R}
theorem aux_sym_8954.map (r : aux_sym_8954 ρ L h) {R' : Type} [CommRing R'] (φ : R →+* R') : aux_sym_8954 ρ L (φ ∘ h) := by
  obtain ⟨S, B, C, e, c⟩ := r
  refine ⟨φ.mapMatrix S, B.map φ, C.map φ, by rw [← aux_eq_lem_10227, e, RingHom.mapMatrix_apply, Matrix.map_mul], fun i => ?_⟩
  rw [← aux_eq_lem_10227 φ h, ← map_mul, ← map_one φ.mapMatrix, ← map_sub,
    show (φ.mapMatrix (1 - ad L R h * S))ᵀ i = φ ∘ (1 - ad L R h * S)ᵀ i from rfl, ← aux_eq_lem_10227, ← map_mul, PolyMatrixNs28.aux_eq_lem_91, (c i).1, (c i).2]
  exact ⟨map_zero _, funext fun _ => map_zero φ⟩
theorem aux_decl_343 {ε : R} (e : ε * ε = 0) {M N : aux_sym_5046 (ρ + 1) R} (a : ∀ i, M i 0 = 0) (b : ∀ i j, M i (Fin.succ j) = (1 : aux_sym_5046 _ R) i j.succ)
    (c : ∀ i, N i 0 = (1 : aux_sym_5046 _ R) i 0) (z : (M + ε • N).det = 0) : ε = 0 := by
  rw [show M + ε • N = (1 + ε • N) * diagonal (Fin.cons ε fun _ => 1) from Matrix.ext fun i j => by
    rw [mul_diagonal, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine j.cases ?_ fun j => by rw [b, Fin.cons_succ, mul_one]
    rw [a, c, Fin.cons_zero]
    linear_combination -(1 : aux_sym_5046 _ R) i 0 * e, det_mul, ((isUnit_iff_isUnit_det _).1 (IsNilpotent.isUnit_one_add
      ⟨2, by rw [_root_.smul_pow, sq ε, e, zero_smul]⟩)).mul_right_eq_zero] at z
  simpa [Fin.prod_univ_succ] using z
variable (L) in
def AuxNs241 (g : aux_sym_5046 n R) : Prop := ∃ Y : aux_sym_5046 n R[X], aux_sym_10576 L (1 + (X : R[X]) • Y) ∧ (evalRingHom 1).mapMatrix (1 + (X : R[X]) • Y) = g
theorem AuxNs241.mul : AuxNs241 L g → AuxNs241 L g' → AuxNs241 L (g * g') := fun ⟨Y, a, b⟩ ⟨Y', a', b'⟩ => ⟨Y + (1 + (X : R[X]) • Y) * Y', by
  rw [smul_add, ← add_assoc, ← mul_smul_comm, ← mul_one_add, map_mul, b, b']
  exact ⟨a.mul a', rfl⟩⟩
variable [Algebra ℚ R]
theorem exp_lem_72 {y : aux_sym_3583 n R} (z : IsNilpotent (ad L R y)) : AuxNs241 L (exp (ad L R y)) := by
  have z' : IsNilpotent (ad L R[X] ((X : R[X]) • C ∘ y)) := by rw [aux_sym_8511, ← aux_eq_lem_10227]; exact (z.map _).smul _
  obtain ⟨c, e, -⟩ := aux_lem_14521 z'
  refine ⟨ad L R[X] (C ∘ y) * (1 + ad L R[X] ((X : R[X]) • C ∘ y) * c), ?_⟩
  rw [← smul_mul_assoc, ← aux_sym_8511, mul_one_add, ← add_assoc, ← mul_assoc, ← e, z'.map_exp, aux_eq_lem_10227]
  exact ⟨aux_sym_4200 z', congrArg (fun v => exp (ad L R v)) (funext fun i => by simp)⟩
theorem aux_decl_25 (M : aux_sym_5046 n R[X]) (k : ∀ (R' : Type) [CommRing R'] [Algebra ℚ R'] (π : R[X] →+* R'), IsNilpotent (π X) →
    aux_sym_9784 ρ (π.mapMatrix M)) : aux_sym_9784 ρ ((evalRingHom 1).mapMatrix M) := fun P Q => by
  have z : (P.map C * M * Q.map C).det = 0 := Polynomial.ext fun N => X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1
    (Ideal.Quotient.eq_zero_iff_mem.1 (by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul]
      exact k _ _ ⟨N + 1, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)⟩ _ _)))
    N N.lt_succ_self
  have := congrArg (evalRingHom 1) z
  rwa [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul, Matrix.map_map, Matrix.map_map, map_zero,
    show evalRingHom (1 : R) ∘ C = id from funext fun _ => eval_C, Matrix.map_id, Matrix.map_id] at this
theorem aux_lem_33108 (r : aux_sym_8954 ρ L h) (x : aux_sym_3583 n R) : aux_sym_9784 ρ (ad L R x) := by
  have := aux_decl_25 (ρ := ρ) (ad L R[X] (C ∘ h + (X : R[X]) • C ∘ (x - h))) fun R' _ _ π ⟨j, z⟩ => by
    obtain ⟨S, B, B', e, c⟩ := r.map (π.comp C)
    choose m hm using fun i => lift (c i).1 (c i).2 j 0 (by rwa [zero_add]) 0 (π.comp C ∘ (x - h)) (mulVec_zero _)
    rw [aux_eq_lem_10227, show π ∘ (C ∘ h + (X : R[X]) • C ∘ (x - h)) = π.comp C ∘ h + π X • 0 + π X ^ (0 + 1) • π.comp C ∘ (x - h) from
      funext fun i => by simp]
    generalize ad L R' (π.comp C ∘ h + π X • 0 + π X ^ (0 + 1) • π.comp C ∘ (x - h)) = A at hm
    have k : A * (1 - ad L R' (π.comp C ∘ h) * S + π X • (of m)ᵀ) = 0 := Matrix.ext fun a i => congrFun (hm i) a
    obtain ⟨V, hV⟩ := (IsNilpotent.isUnit_one_add (r := π X • (of m)ᵀ) ⟨j, by rw [_root_.smul_pow, z, zero_smul]⟩).exists_right_inv
    rw [sub_add_eq_add_sub, mul_sub, sub_eq_zero, e] at k
    have := (of_matrix_lem_205 B B').mul A (S * V)
    rwa [← mul_assoc, mul_assoc A, ← k, mul_assoc, hV, mul_one] at this
  rwa [aux_eq_lem_10227, show evalRingHom 1 ∘ (C ∘ h + (X : R[X]) • C ∘ (x - h)) = x from funext fun i => by simp] at this
variable (u : (aux_sym_9261 L ℚ).det ≠ 0) (r : aux_sym_8954 ρ L h)
include u r
theorem aux_lem_23035 (a : aux_sym_10576 L (1 + g)) (z : IsNilpotent g) : aux_sym_9784 ρ g := by
  obtain ⟨k, z⟩ := z
  obtain ⟨N, n1, aux_sym_6544, -⟩ := exp_eq_zero_lem_5 k g (by rw [pow_succ, z, zero_mul])
  have q := eq_of_exp_lem_4 ((aux_lem_27534 N N).add_right (aux_lem_24795 N N)) (aux_sym_3518.aux_sym_209 n1) ((aux_sym_6461 N N).isNilpotent_add (aux_sym_4410.aux_sym_209 n1) (aux_sym_10144.aux_sym_209 n1))
    (β := aux_sym_5248 L R) (by
      rw [IsNilpotent.exp_add_of_commute (aux_sym_6461 N N) (aux_sym_4410.aux_sym_209 n1) (aux_sym_10144.aux_sym_209 n1), ← aux_sym_3518.ex n1, ← aux_sym_4410.ex n1, ← aux_sym_10144.ex n1, aux_sym_6544]
      exact LinearMap.ext fun x => by rw [Module.End.mul_apply, aux_eq_lem_13556, aux_eq_lem_1398, aux_eq_lem_5436]; exact a x)
  obtain ⟨y, rfl⟩ := aux_decl_300 (L := L) (δ := N) (by
    rw [show aux_sym_9261 L R = (algebraMap ℚ R).mapMatrix (aux_sym_9261 L ℚ) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ R) _).symm,
      ← RingHom.map_det]
    exact u.isUnit.map _) fun x => eq_sub_of_add_eq (by
      have := (LinearMap.congr_fun q x).symm
      rwa [LinearMap.add_apply, LinearMap.add_apply, aux_eq_lem_13556, aux_eq_lem_1398, aux_eq_lem_5436] at this)
  obtain ⟨c, e, -⟩ := aux_lem_14521 n1
  rw [aux_sym_6544, add_assoc, add_right_inj, mul_assoc, ← mul_one_add] at e
  rw [e, ← one_mul (ad L R y * _), ← mul_assoc]
  exact (aux_lem_33108 r y).mul _ _
theorem aux_lem_11429 (p : AuxNs241 L g) : aux_sym_9784 ρ (g - 1) := by
  obtain ⟨Y, a, rfl⟩ := p
  rw [map_add, map_one, add_sub_cancel_left]
  refine aux_decl_25 _ fun R' _ _ π ⟨j, z⟩ => aux_lem_23035 u (r.map (π.comp C)) (by simpa only [map_add, map_one] using aux_lem_29620 π a) ⟨j, ?_⟩
  rw [show π.mapMatrix ((X : R[X]) • Y) = π X • π.mapMatrix Y from Matrix.ext fun _ _ => map_mul π _ _, _root_.smul_pow, z, zero_smul]
omit u r
variable {F : Type} [Field F]
theorem aux_eq_zero_lem_1328 {M : aux_sym_5046 n F} (s : (minpoly F M).Separable) : ∃ S, M * (1 - M * S) = 0 := by
  obtain ⟨q, ⟨a, b, e⟩, z⟩ : ∃ q : F[X], IsCoprime X q ∧ aeval M (X * q) = 0 := by
    by_cases d : X ∣ minpoly F M
    · obtain ⟨q, e⟩ := d
      exact ⟨q, (e ▸ s).isCoprime, e ▸ minpoly.aeval F M⟩
    · exact ⟨_, irreducible_X.coprime_iff_not_dvd.2 d, by rw [map_mul, minpoly.aeval, mul_zero]⟩
  have := congrArg (aeval M) (show X * (1 - X * a) = b * (X * q) by linear_combination -X * e)
  rw [map_mul _ b, z, mul_zero, map_mul, map_sub, map_one, map_mul, aeval_X] at this
  exact ⟨_, this⟩
theorem aux_sym_111 (M : aux_sym_5046 n F) : ∃ (B : Matrix (Fin n) (Fin M.rank) F) (C : Matrix (Fin M.rank) (Fin n) F), M = B * C := by
  let β := (Module.finBasis F (LinearMap.range M.mulVecLin)).equivFun
  refine ⟨LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ β.symm.toLinearMap),
    LinearMap.toMatrix' (β.toLinearMap ∘ₗ M.mulVecLin.rangeRestrict), ?_⟩
  refine (LinearMap.toMatrix'_toLin' M).symm.trans (.trans (congrArg _ (LinearMap.ext fun x => ?_)) (LinearMap.toMatrix'_comp _ _))
  exact (congrArg Subtype.val (β.symm_apply_apply (M.mulVecLin.rangeRestrict x))).symm
open LinearMap Module in
theorem aux_sym_288 {M H A : aux_sym_5046 n F} (a : H * A = 0) (i : ∀ v, M ^ n *ᵥ v = 0 → A *ᵥ v = 0 → v = 0) {c : aux_sym_3583 n F} (c0 : c ≠ 0)
    (k : M *ᵥ c = 0) : ∃ (P : Matrix (Fin (H.rank + 1)) (Fin n) F) (q : Fin H.rank → aux_sym_3583 n F), P *ᵥ c = Pi.single 0 1 ∧
      ∀ j, P *ᵥ M *ᵥ q j = Pi.single j.succ 1 := by
  have aux_sym_4428 : ∀ j v, M ^ (n + j) *ᵥ v = 0 → M ^ n *ᵥ v = 0 := fun j v z => by
    have := End.ker_pow_eq_ker_pow_finrank_of_le (f := toLin' M) (m := n + j) (by simp)
    rw [finrank_fin_fun, ← toLin'_pow, ← toLin'_pow] at this
    exact this.le z
  have d1 := finrank_le_finrank_of_injective (f := (A.mulVecLin.domRestrict (ker (M ^ (n + 1)).mulVecLin)).codRestrict
    (ker H.mulVecLin) fun v => (mulVec_mulVec v.1 H A).trans (by rw [a, zero_mulVec])) ((injective_iff_map_eq_zero _).2
      fun v z => Subtype.ext (i v (aux_sym_4428 1 v v.2) (congrArg Subtype.val z)))
  have d2 := finrank_range_add_finrank_ker H.mulVecLin
  have d3 := finrank_range_add_finrank_ker (M ^ (n + 1)).mulVecLin
  obtain ⟨p, hp⟩ := exists_linearIndependent_of_le_finrank (R := F) (M := range (M ^ (n + 1)).mulVecLin) (n := H.rank)
    (by rw [Matrix.rank]; omega)
  choose w hw using fun j => (p j).2
  have li := (hp.map' _ (Submodule.ker_subtype _)).finCons (x := c) fun m => by
    obtain ⟨v, e⟩ := Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (p j).2) m
    rw [mulVecLin_apply] at e
    exact c0 (by rw [← e, pow_succ', ← mulVec_mulVec, aux_sym_4428 2 v (by rw [pow_succ', ← mulVec_mulVec, e, k]), mulVec_zero])
  obtain ⟨l, hl⟩ := (Fintype.linearCombination F _).exists_leftInverse_of_injective
    (ker_eq_bot.2 li.fintypeLinearCombination_injective)
  have t := fun j => LinearMap.congr_fun hl (Pi.single j 1)
  simp only [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul, id_apply] at t
  exact ⟨toMatrix' l, fun j => M ^ n *ᵥ w j, (toMatrix'_mulVec _ _).trans (t 0), fun j => (toMatrix'_mulVec _ _).trans
    (.trans (congrArg l (by rw [mulVec_mulVec, ← pow_succ']; exact hw j)) (t j.succ))⟩

theorem aux_sym_9269 : auxDef_12765 := fun D F _ _ g A h i s aux_sym_1303 hA inj a b ga gb => by_contra fun c0 => by
  obtain ⟨R, _, _, ψ, ε, e0, e⟩ : ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℚ R) (_ : AlgebraicClosure F →+* R) (ε : R),
      ε ≠ 0 ∧ ε * ε = 0 := ⟨DualNumber (AlgebraicClosure F), _, inferInstance, algebraMap _ _, DualNumber.eps,
    fun z => one_ne_zero (congrArg TrivSqZeroExt.snd z), DualNumber.eps_mul_eps⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = ψ.comp (algebraMap F _) := ⟨_, rfl⟩
  have p : ∀ x ∈ Submonoid.closure {u | ∃ x, IsNilpotent (ad D.L (AlgebraicClosure F) x) ∧ u = exp (ad D.L (AlgebraicClosure F) x)},
      aux_sym_10576 D.L x ∧ AuxNs241 D.L (ψ.mapMatrix x) := fun x m => by
    induction m using Submonoid.closure_induction with
    | mem _ m =>
      obtain ⟨y, z, rfl⟩ := m
      exact ⟨aux_sym_4200 z, by rw [z.map_exp, aux_eq_lem_10227]; exact exp_lem_72 (aux_eq_lem_10227 ψ y ▸ z.map _)⟩
    | one => exact ⟨fun _ => by simp, 0, fun _ => by simp, by simp⟩
    | mul _ _ _ _ p q => exact ⟨p.1.mul q.1, by rw [map_mul]; exact p.2.mul q.2⟩
  obtain ⟨p1, p2⟩ := p _ i
  have gc : g *ᵥ ad D.L F a *ᵥ b = ad D.L F a *ᵥ b := (algebraMap F (AlgebraicClosure F)).injective.comp_left (by
    have := p1.aux_sym_1028 (algebraMap F _ ∘ a) (algebraMap F _ ∘ b)
    simpa only [← RingHom.mapMatrix_apply, ← aux_eq_lem_10227, PolyMatrixNs28.aux_eq_lem_91, ga, gb] using this)
  obtain ⟨S, hS⟩ := aux_eq_zero_lem_1328 s
  obtain ⟨B, B', f⟩ := aux_sym_111 (ad D.L F h)
  have aux_sym_5653 : ∀ j, ad D.L F h *ᵥ (1 - ad D.L F h * S)ᵀ j = 0 := fun j => funext fun x => congrFun (congrFun hS x) j
  have r : aux_sym_8954 _ D.L h := ⟨S, B, B', f, fun j => ⟨Matrix.ext fun x k => congrFun (aux_sym_1303 _ _ (aux_sym_5653 j) (aux_sym_5653 k)) x,
    by rw [aux_eq_lem_10312, aux_sym_5653, neg_zero]⟩⟩
  obtain ⟨P, q, q0, aux_sym_1323⟩ := aux_sym_288 hA inj c0 (by rw [sub_mulVec, gc, one_mulVec, sub_self])
  have z : ad D.L R (ε • φ ∘ a) ^ 2 = 0 := by rw [aux_sym_8511, _root_.smul_pow, sq ε, e, zero_smul]
  obtain ⟨c, x, -⟩ := aux_lem_14521 ⟨2, z⟩
  have k := aux_lem_11429 (det_ne_zero_lem_7 D.mem) (r.map φ) (p2.mul (exp_lem_72 ⟨2, z⟩)) (P.map φ) ((of (Fin.cons b q))ᵀ.map φ)
  rw [x, ← sq, z, zero_mul, add_zero, show ψ.mapMatrix (g.map _) = φ.mapMatrix g from hφ ▸ rfl, mul_one_add, add_sub_right_comm,
    aux_sym_8511, mul_smul_comm, ← aux_eq_lem_10227, ← map_mul, ← map_one φ.mapMatrix, ← map_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul,
    ← Matrix.map_mul] at k
  have t : ∀ (M : aux_sym_5046 D.n F) x j, (P * M * (of (Fin.cons b q))ᵀ).map φ x j = φ ((P *ᵥ M *ᵥ (Fin.cons b q : _ → aux_sym_3583 D.n F) j) x) :=
    fun M x j => by rw [mulVec_mulVec]; rfl
  refine e0 (aux_decl_343 e (fun x => ?_) (fun x j => ?_) (fun x => ?_) k)
  · rw [t, Fin.cons_zero, sub_mulVec, gb, one_mulVec, sub_self, mulVec_zero, Pi.zero_apply, map_zero]
  · rw [t, Fin.cons_succ, aux_sym_1323, Pi.single_apply, one_apply, apply_ite φ, map_one, map_zero]
  · rw [t, Fin.cons_zero, ← mulVec_mulVec b, gc, q0, Pi.single_apply, one_apply, apply_ite φ, map_one, map_zero]

end aux_sym_6671.aux_sym_4504.PolyMatrixNs11
