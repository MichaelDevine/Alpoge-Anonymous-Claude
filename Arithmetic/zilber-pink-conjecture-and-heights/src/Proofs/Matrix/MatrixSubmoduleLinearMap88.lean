import Proofs.Matrix.MatrixDetTraceEq40

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.aux_sym_5268
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.A aux_sym_6671.aux_sym_10278.U aux_sym_6671.aux_sym_6529.aux_sym_7990 Submodule
open aux_sym_2962.AuxNs4467 (aux_sym_9224 aux_mem_lem_1004 aux_decl_445 aux_sym_3501)
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 aux_sym_2678 AuxNs5263 aux_sym_5458 aux_sym_4831 aux_sym_11009 aux_sym_995)
open N.A (aux_sym_6353 AuxStruct67 aux_eq_lem_14344)
open N.aux_sym_10325 (aux_sym_4428 aux_decl_176 aux_sym_1750)
open NormedSpace (exp)
open scoped N.aux_sym_10325
section
variable {n W : ℕ} {D H : AuxStruct54} {l : aux_sym_5046 D.n ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {c : aux_sym_3583 D.n ℝ} {q : ℚ}
  {y : aux_sym_3583 H.n ℝ} {γ : aux_sym_5527 D.n} {γ' : aux_sym_5527 H.n}
abbrev aux_sym_7081 {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) : Matrix (Fin a) (Fin b) ℚ := A.map (Int.cast : ℤ → ℚ)
theorem aux_lem_29046 {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) (B : Matrix (Fin b) (Fin c) ℤ) : aux_sym_7081 (A * B) = aux_sym_7081 A * aux_sym_7081 B :=
  Matrix.map_mul (f := Int.castRingHom ℚ)
theorem aux_lem_11936 {a b : ℕ} : Function.Injective (aux_sym_7081 : Matrix (Fin a) (Fin b) ℤ → _) := map_injective Int.cast_injective
theorem aux_lem_10846 {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} (h : matrixDef_334 1 A) : ∃ B, aux_sym_7081 B = A := let ⟨q, _, l, k⟩ := h
  ⟨of fun i j => (A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.dvd_one.1 ((by omega : q = 1) ▸ k i j))⟩
theorem aux_iff_lem_1224 {n M : ℕ} {A : aux_sym_5046 n ℤ} : aux_sym_2711 M A 1 ↔ ∃ B, aux_sym_7081 A = 1 + (M : ℚ) • aux_sym_7081 B := ⟨fun h => by
    choose B e using h
    exact ⟨of B, Matrix.ext fun i j => by simp [sub_eq_iff_eq_add'.1 (e i j), one_apply]⟩,
  fun ⟨B, e⟩ i j => ⟨B i j, Int.cast_injective (α := ℚ) (by simpa [one_apply, sub_eq_iff_eq_add'] using congrFun₂ e i j)⟩⟩
theorem aux_eq_lem_12177 {g g' s : aux_sym_5046 D.n ℚ} {M : ℕ} (i : D.Hom D g) (e : g * g' = 1) (d' : matrixDef_334 1 g') (d : matrixDef_334 1 s) (k : g = 1 + (M : ℚ) • s) :
    ∃ γ ∈ D.aux_sym_5807 M, aux_sym_3395 γ = g := by
  obtain ⟨⟨B, rfl⟩, S, rfl⟩ := aux_lem_10846 d', aux_lem_10846 d
  obtain ⟨A, rfl⟩ : ∃ A, aux_sym_7081 A = g := ⟨1 + of fun i j => M * S i j, k ▸ Matrix.ext fun i j => by simp [one_apply]⟩
  have j : D.AuxNs199 D (aux_sym_7081 A) := ⟨aux_sym_303.2 (.of_mul_eq_one _ e), rfl, i⟩
  replace e : A * B = 1 := aux_lem_11936 ((aux_lem_29046 _ _).trans (e.trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm))
  have z : ∀ x, aux_sym_7081 (ad D.L ℤ x) = ad D.L ℚ (aux_sym_7755 x) := fun x => Matrix.ext fun i j => by simp [ad, aux_sym_7755, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨⟨A, B, e, mul_eq_one_comm.1 e⟩, ((aux_lem_8125 D M).1 _).2 ⟨⟨fun x => aux_lem_11936 ?_, ?_⟩, aux_iff_lem_1224.2 ⟨S, k⟩⟩, rfl⟩
  · rw [aux_lem_29046, aux_lem_29046, z, z, i.1]; exact congrArg (ad D.L ℚ · * _) (funext fun i => by simp [aux_sym_7755, mulVec, dotProduct])
  exact (congrArg (·.mulVec '' D.X) (Top.AuxNs5526.aux_eq_lem_14906 A)).symm.trans ((Set.image_subset_iff.2 i.2).antisymm (matrix_subset_lem j).2)
theorem aux_lem_10051 {M : ℕ} (m : γ ∈ D.aux_sym_5807 M) : D.AuxNs199 D (aux_sym_3395 γ) ∧ ∃ B, aux_sym_3395 γ = 1 + (M : ℚ) • aux_sym_7081 B :=
  let a := ((aux_lem_8125 D M).1 γ).1 m; ⟨(aux_lem_8125 D M).2 γ a.1, aux_iff_lem_1224.1 a.2⟩
theorem aux_eq_lem_12538 (γ : aux_sym_5527 n) : aux_sym_3395 γ * aux_sym_3395 γ⁻¹ = 1 ∧ aux_sym_3395 γ⁻¹ * aux_sym_3395 γ = 1 := aux_eq_lem_10532 γ
theorem eq_of_matrix_lem_82 {A : Matrix (Fin D.n) (Fin H.n) ℚ} (e : aux_sym_3395 γ * A = A * aux_sym_3395 γ') : aux_sym_3395 γ⁻¹ * A = A * aux_sym_3395 γ'⁻¹ := by
  rw [← Matrix.mul_one (_ * A), ← (aux_eq_lem_12538 γ').1, ← Matrix.mul_assoc, Matrix.mul_assoc _ A, ← e, ← Matrix.mul_assoc, (aux_eq_lem_12538 γ).2,
    Matrix.one_mul]
theorem eq_of_matrix_lem_305 {A : Matrix (Fin D.n) (Fin H.n) ℚ} {δ δ'} (e : aux_sym_3395 γ * A = A * aux_sym_3395 γ') (f : aux_sym_3395 δ * A = A * aux_sym_3395 δ') :
    aux_sym_3395 (γ * δ) * A = A * aux_sym_3395 (γ' * δ') := by
  rw [show aux_sym_3395 (γ * δ) = aux_sym_3395 γ * aux_sym_3395 δ from aux_eq_lem_4990 _ _, show aux_sym_3395 (γ' * δ') = aux_sym_3395 γ' * aux_sym_3395 δ' from aux_eq_lem_4990 _ _, Matrix.mul_assoc, f,
    ← Matrix.mul_assoc, e, Matrix.mul_assoc]
theorem eq_of_matrix_lem_355 {a b : ℕ} {A : aux_sym_5046 a ℚ} {B : aux_sym_5046 b ℚ} {C : Matrix (Fin a) (Fin b) ℚ} (e : A * C = C * B) (u) :
    aux_sym_4062 A *ᵥ aux_sym_4062 C *ᵥ u = aux_sym_4062 C *ᵥ aux_sym_4062 B *ᵥ u := by rw [mulVec_mulVec, mulVec_mulVec, ← aux_eq_lem_15563, ← aux_eq_lem_15563, e]
theorem aux_sym_4863 (γ : aux_sym_5527 n) (u) : aux_sym_47 γ u = aux_sym_4062 (aux_sym_3395 γ) *ᵥ u := congrArg (· *ᵥ u) (aux_eq_lem_4940 γ).symm
variable (D l) in
def aux_sym_1100 : Submodule ℝ (aux_sym_3583 D.n ℝ) where
  carrier := {z | aux_sym_4062 l *ᵥ z = z ∧ ∀ a, aux_sym_4062 l *ᵥ a = a → ⁅a, z⁆ = 0}
  add_mem' u v := ⟨by rw [mulVec_add, u.1, v.1], fun a e => by rw [lie_add, u.2 a e, v.2 a e, add_zero]⟩
  zero_mem' := ⟨mulVec_zero _, fun a _ => lie_zero a⟩
  smul_mem' _ _ u := ⟨by rw [mulVec_smul, u.1], fun a e => by rw [lie_smul, u.2 a e, smul_zero]⟩
theorem aux_lem_14144 (m : γ ∈ D.aux_sym_5807 3) (e : aux_sym_3395 γ * l = l * aux_sym_3395 γ) {x} (h : x ∈ aux_sym_4831 D (aux_sym_1372 l)) {z} (a : z ∈ aux_sym_1056 D.n) (b : z ∈ aux_sym_1100 D l) :
    aux_sym_4062 (aux_sym_3395 γ) *ᵥ z = z := by
  obtain ⟨i, B, k⟩ := aux_lem_10051 m
  have r := (aux_lem_29334 i).1
  have C := aux_sym_1771 h.1
  have g : ∀ z ∈ aux_sym_1100 D l, aux_sym_4062 (aux_sym_3395 γ) *ᵥ z ∈ aux_sym_1100 D l := fun z b => ⟨by rw [← eq_of_matrix_lem_355 e, b.1], fun a f => by
    rw [← one_mulVec a, ← aux_eq_lem_4667, ← (aux_eq_lem_12538 γ).1, aux_eq_lem_15563, ← mulVec_mulVec]
    exact (aux_eq_lem_10829 r _ _).symm.trans (by rw [b.2 _ (by rw [← eq_of_matrix_lem_355 (eq_of_matrix_lem_82 e), f]), mulVec_zero])⟩
  have q : ∀ u, ∀ z ∈ aux_sym_1100 D l, 𝐐[D, x] (aux_sym_4062 (aux_sym_3395 γ) *ᵥ u) (aux_sym_4062 (aux_sym_3395 γ) *ᵥ z) = 𝐐[D, x] u z := fun u z b => by
    rw [aux_eq_lem_2690 ((g z b).2 x h.2), aux_eq_lem_2690 (b.2 x h.2)]; exact congrArg _ (aux_eq_lem_11831 r u z)
  induction o : ⌊𝐐[D, x] z z⌋₊ using Nat.strong_induction_on generalizing z with | _ o ih =>
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ : ∃ w ∈ aux_sym_1056 D.n, aux_sym_4062 (aux_sym_3395 γ) *ᵥ z - z = (3 : ℝ) • w := ⟨_, aux_mem_lem_712 B a, by
    rw [k, eq_of_matrix_lem_295, aux_eq_lem_4667, eq_of_matrix_lem_110, Top.AuxNs5526.aux_eq_lem_14906, add_mulVec, one_mulVec, add_sub_cancel_left, smul_mulVec]; simp⟩
  have aux_sym_9490 : w ∈ aux_sym_1100 D l := (smul_mem_iff _ three_ne_zero).1 (aux_sym_2416 ▸ sub_mem (g z b) b)
  by_contra d
  have p := C.aux_lt_lem_13 (x := z) fun o => d (by rw [o, mulVec_zero])
  have s := C.aux_lem_975 (aux_sym_4062 (aux_sym_3395 γ) *ᵥ z) z
  obtain ⟨j, t⟩ := aux_eq_lem_14256 a a
  rw [aux_sym_2416, aux_eq_lem_14344, q z z b] at s
  have := q z w aux_sym_9490
  rw [ih _ (o ▸ (Nat.floor_lt (C.aux_sym_4426 w)).2 (by
    rw [natCast_floor_eq_intCast_floor p.le, aux_eq_lem_2690 (b.2 x h.2), t, ← Int.cast_neg, Int.floor_intCast, Int.cast_neg, ← t,
      ← aux_eq_lem_2690 (b.2 x h.2)]; linarith)) aux_sym_3055 aux_sym_9490 rfl, ← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, aux_sym_2416] at this
  exact d (sub_eq_zero.1 (by rw [aux_sym_2416, C.aux_eq_zero_lem_1274 (x := w) (by simpa using this), smul_zero]))
def aux_sym_4529 (D : AuxStruct54) (l : aux_sym_5046 D.n ℚ) (W : ℕ) : Set (aux_sym_3583 D.n ℝ) := {z | z ∈ aux_sym_1056 D.n ∧ z ∈ aux_sym_1100 D l ∧ -aux_sym_4428 D z z ≤ W}
theorem aux_lem_25928 {W' : ℕ} (w : W ≤ W') : span ℝ (aux_sym_4529 D l W) ≤ span ℝ (aux_sym_4529 D l W') :=
  span_mono fun _ a => ⟨a.1, a.2.1, a.2.2.trans (Nat.cast_le.2 w)⟩
variable (n W D H l φ ψ c q) in
structure aux_sym_7591 : Prop where
  L : aux_sym_10140 D H l φ ψ c q
  o : AuxNs149 n W D
  o' : AuxNs149 n W H
  d1 : matrixDef_334 1 φ
  sat : ∀ B : aux_sym_5046 H.n ℚ, matrixDef_334 1 (φ * B) → matrixDef_334 1 B
  dp : matrixDef_334 W ψ
  dl : matrixDef_334 W l
  aux_sym_3055 : q ≤ W
  aux_sym_2416 : 1 ≤ W * q
  z : c ∈ span ℝ (aux_sym_4529 D l W)
namespace aux_sym_7591
variable (I : aux_sym_7591 n W D H l φ ψ c q)
include I
theorem mono {W' : ℕ} (w : W ≤ W') : aux_sym_7591 n W' D H l φ ψ c q := ⟨I.L, I.o.mono w, I.o'.mono w, I.d1, I.sat, aux_lem_9774 I.dp w, aux_lem_9774 I.dl w,
  I.aux_sym_3055.trans (Nat.cast_le.2 w), I.aux_sym_2416.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w) I.L.q0.le), aux_lem_25928 w I.z⟩
theorem aux_sym_9281 (m : γ ∈ D.aux_sym_5807 3) (e : aux_sym_3395 γ * l = l * aux_sym_3395 γ) : aux_sym_4062 (aux_sym_3395 γ) *ᵥ c = c :=
  (span_le (p := LinearMap.eqLocus (aux_sym_4062 (aux_sym_3395 γ)).mulVecLin .id)).2 (fun _ a => aux_lem_14144 m e (I.L.aux_sym_208 aux_mem_lem_1004) a.1 a.2.1) I.z
theorem aux_sym_81 (m : γ ∈ D.aux_sym_5807 3) (e : aux_sym_3395 γ * l = l * aux_sym_3395 γ) : ∃ γ' ∈ H.aux_sym_5807 3, aux_sym_3395 γ * φ = φ * aux_sym_3395 γ' := by
  have Y := I.L
  have j := aux_sym_332.1 Y.S.hom.2.1
  have fx : ∀ γ ∈ D.aux_sym_5807 3, aux_sym_3395 γ * l = l * aux_sym_3395 γ → ∀ x ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_4062 (aux_sym_3395 γ) *ᵥ x ∈ aux_sym_4831 D (aux_sym_1372 l) := fun γ m e x a =>
    ⟨(aux_lem_10051 m).1.2.2.2 x a.1, (eq_of_matrix_lem_355 e x).symm.trans (congrArg _ a.2)⟩
  have k : ∀ γ ∈ D.aux_sym_5807 3, aux_sym_3395 γ * l = l * aux_sym_3395 γ → aux_sym_3395 γ * φ = φ * (ψ * aux_sym_3395 γ * φ) := fun γ m e => aux_sym_3042 fun u => by
    obtain ⟨b, f⟩ := Y.all (A := aux_sym_3395 γ) (fun x a x' a' => Y.aux_sym_78 (fx γ m e x a) (fx γ m e x' a')) u
    simp only [← mulVec_mulVec, ← f, mulVecLin_apply]
    rw [mulVec_mulVec b ψ, Y.aux_decl_182, one_mulVec]
  have aux_sym_5336 := k γ m e
  have aux_sym_5555 := k _ (inv_mem m) (eq_of_matrix_lem_82 e)
  obtain ⟨i, B, b⟩ := aux_lem_10051 m
  have s : ψ * aux_sym_3395 γ * φ = 1 + ((3 : ℕ) : ℚ) • (ψ * aux_sym_7081 B * φ) := by
    rw [b, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Y.aux_decl_182, Matrix.mul_smul, Matrix.smul_mul]
  refine (aux_eq_lem_12177 (g := ψ * aux_sym_3395 γ * φ) ⟨fun x => aux_decl_336 j ?_, fun y a => ?_⟩ (aux_decl_336 j (by
    rw [← Matrix.mul_assoc, ← aux_sym_5336, Matrix.mul_assoc, ← aux_sym_5555, ← Matrix.mul_assoc, (aux_eq_lem_12538 γ).1, Matrix.one_mul, Matrix.mul_one]))
    (I.sat _ (aux_sym_5555 ▸ aux_lem_296 (aux_lem_11501 _) I.d1)) (I.sat _ ?_) s).imp fun _ => And.imp_right fun a => aux_sym_5336.trans (congrArg _ a.symm)
  · rw [← Matrix.mul_assoc, ← aux_sym_5336, Matrix.mul_assoc, (Y.S.hom.2.2 x).1, ← Matrix.mul_assoc, i.2.2.1, Matrix.mul_assoc, aux_sym_5336,
      ← Matrix.mul_assoc φ (ad _ _ _), (Y.S.hom.2.2 _).1, mulVec_mulVec, mulVec_mulVec, ← aux_sym_5336, Matrix.mul_assoc _ φ, ← aux_sym_5336]
  · obtain ⟨y', p, f⟩ := Y.aux_sym_625 (fx γ m e _ (Y.aux_sym_208 a)).1 (fx γ m e _ (Y.aux_sym_208 a)).2
    rw [mulVec_add, I.aux_sym_9281 m e, add_left_inj, eq_of_matrix_lem_355 aux_sym_5336] at f
    exact ((Y.aux_decl_167 _).symm.trans ((congrArg _ f).trans (Y.aux_decl_167 _)) ▸ p :)
  rw [s, b, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, add_right_inj, Matrix.smul_mul, Matrix.mul_smul] at aux_sym_5336
  exact smul_right_injective _ (by norm_num) aux_sym_5336 ▸ aux_lem_296 (aux_lem_11501 B) I.d1
theorem aux_eq_zero_lem_670 (m : y ∈ H.X) {k : ℕ} {S} (s : S ⊆ aux_sym_9112 H y (W ^ k)) (h : y ∈ span ℝ S) : ∃ S' ⊆ aux_sym_9112 D (aux_sym_4062 φ *ᵥ y + c) (W ^ (k + 1) : ℕ),
    aux_sym_4062 φ *ᵥ y + c ∈ span ℝ S' ∧ ((∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ = 0) → ∀ a ∈ S', ∀ b ∈ S', ⁅a, b⁆ = 0) := by
  rw [Nat.cast_pow]
  refine ⟨(aux_sym_4062 φ).mulVecLin '' S ∪ aux_sym_4529 D l W, Set.union_subset (Set.image_subset_iff.2 fun u a => pow_succ' (W : ℝ) k ▸ I.L.up I.d1 I.aux_sym_3055 (s a) m)
    fun z a => ⟨a.1, (aux_eq_lem_2690 (a.2.1.2 _ (I.L.aux_sym_208 m).2)).trans_le (a.2.2.trans ((aux_sym_4613 I.o.aux_sym_105 k).trans_eq (pow_one _)))⟩,
    add_mem (span_mono Set.subset_union_left (apply_mem_span_image_of_mem_span _ h)) (span_mono Set.subset_union_right I.z), fun k => ?_⟩
  rintro _ (⟨a, p, rfl⟩ | p) _ (⟨b, r, rfl⟩ | r)
  exacts [(I.L.aux_eq_lem_124 a b).symm.trans (by rw [k a p b r, mulVec_zero]), r.2.1.2 _ (I.L.aux_lem_50 a), aux_decl_436 (p.2.1.2 _ (I.L.aux_lem_50 b)), r.2.1.2 _ p.2.1.1]
end aux_sym_7591
theorem aux_sym_6591 (w : auxDef_4082) (z : auxDef_961) (n : ℕ) : ∃ k, ∀ W D H l φ ψ c q, aux_sym_7591 n W D H l φ ψ c q → ∀ y ∈ H.X,
    (aux_sym_5458 H W y → aux_sym_5458 D (W ^ k) (aux_sym_4062 φ *ᵥ y + c)) ∧ (aux_sym_5458 D W (aux_sym_4062 φ *ᵥ y + c) → aux_sym_5458 H (W ^ k) y) := by
  obtain ⟨c1, a⟩ := aux_eq_zero_lem_1149 w z n
  obtain ⟨c2, b⟩ := aux_eq_zero_lem_1834 w z n
  refine ⟨(c1 + 3) * c2, fun W D H l φ ψ c q I y m => ⟨fun s => ?_, fun s => ?_⟩⟩ <;> rw [pow_mul]
  · obtain ⟨S, s1, s2, aux_sym_7098⟩ := a H W y (aux_sym_3395 1) I.o' s (aux_lem_10051 (M := 3) (one_mem _)).1 (aux_lem_9774 (aux_lem_11501 _) (one_le_two.trans I.o.2.2.2))
      ((aux_sym_4863 1 y).symm.trans ((congrArg (· *ᵥ y) aux_eq_lem_9070).trans (one_mulVec y)))
    obtain ⟨S', t1, t2, aux_sym_9222⟩ := I.aux_eq_zero_lem_670 (k := c1 + 2) m (s1.trans (aux_subset_lem_18 (aux_sym_5684 I.o.aux_sym_105 (by omega)))) aux_sym_7098
    exact b D _ _ S' (I.o.mono (Nat.le_self_pow (by omega) W)) (I.L.aux_sym_208 m).1 t1 (aux_sym_9222 fun a p => (s2 a p).2) t2
  obtain ⟨S, s1, s2, aux_sym_7098⟩ := a D W _ l I.o s I.L.i I.dl (I.L.aux_sym_208 m).2
  obtain ⟨k, aux_sym_5270, e⟩ := I.L.aux_sym_9054 I.dp I.aux_sym_2416 m
  refine b H _ y ((k • (aux_sym_4062 ψ).mulVecLin) '' S) (I.o'.mono (Nat.le_self_pow (by omega) W)) m (Set.image_subset_iff.2 fun v p => by
    rw [Nat.cast_pow, pow_add, mul_comm]; exact e _ v (s1 p)) ?_ ((smul_mem_iff _ aux_sym_5270).1 ?_)
  · rintro _ ⟨u, p, rfl⟩ _ ⟨v, r, rfl⟩
    change ⁅k • aux_sym_4062 ψ *ᵥ u, k • aux_sym_4062 ψ *ᵥ v⁆ = 0
    rw [smul_lie, lie_smul, ← I.L.aux_sym_2362 (s2 u p).1, (s2 u p).2 v r, mulVec_zero, smul_zero, smul_zero]
  simpa only [LinearMap.smul_apply, mulVecLin_apply, mulVec_add, I.L.aux_decl_167, I.L.aux_sym_6272, add_zero] using
    apply_mem_span_image_of_mem_span (k • (aux_sym_4062 ψ).mulVecLin) aux_sym_7098
end
variable {D H : AuxStruct54} {n W : ℕ} {T r : ℝ}
theorem aux_sym_2930 (l : D.n ≤ n) (t : 2 ≤ T) {p a b} (m : a ∈ D.X) (m' : b ∈ D.X) (u : aux_sym_995 D r p a) (v : aux_sym_995 D r p b) (z : r ^ 2 ≤ 1) :
    𝐐[D, b] (a - b) (a - b) ≤ T ^ (n * 3 + 7) * r ^ 2 := by
  have k := aux_sym_10707 l t
  have n0 : (0 : ℝ) ≤ D.n := Nat.cast_nonneg _
  have f : ∀ a ∈ D.X, aux_sym_995 D r p a → ∀ v, 𝐐[D, p] v v ≤ 5 * T ^ n * 𝐐[D, a] v v := fun a m u v => (aux_sym_158 (aux_sym_1771 m) p v).trans
    (mul_le_mul_of_nonneg_right (by
      have := (aux_sym_1771 m).aux_lem_21772 (p - a) a
      rw [sub_add_cancel, aux_sym_1750 a (p - a)] at this
      linarith [u.2, aux_le_lem_5906 (aux_sym_10142 m)]) ((aux_sym_1771 m).aux_sym_4426 v))
  have g1 := (f b m' v b).trans (mul_le_mul_of_nonneg_left ((aux_le_lem_5906 (aux_sym_10142 m')).trans (aux_le_lem_5953 l t)) (by positivity))
  have g2 := (f a m u (p - a)).trans (mul_le_mul_of_nonneg_left ((aux_sym_1750 _ _ _).trans_le u.2) (by positivity))
  have aux_sym_8244 := (aux_sym_158 (aux_sym_1771 u.1) b (p - a)).trans (mul_le_mul (by nlinarith : _ ≤ 11 * (T ^ n * T ^ n)) g2 ((aux_sym_1771 u.1).aux_sym_4426 _) (by positivity))
  have aux_sym_10718 := (aux_sym_1771 m').aux_lem_975 (p - b) (p - a)
  have aux_sym_1654 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 3) (by linarith : 1 ≤ T ^ n)) (sq_nonneg r)
  have aux_sym_4651 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two t 7) (by positivity : 0 ≤ (T ^ n) ^ 3 * r ^ 2)
  rw [sub_sub_sub_cancel_left, aux_sym_1750 b (p - b)] at aux_sym_10718
  rw [pow_add, pow_mul]
  linarith [v.2, sq_nonneg r]
theorem aux_lem_33133 (t : 2 ≤ W) {a b c i : ℕ} (p : a ≤ W ^ (i + 1)) (q : b ≤ W ^ (i + 1)) (u : c ≤ W ^ (i + 1)) (k : ℕ) :
    (a + b + c + 2) ^ k ≤ W ^ ((i + 3) * k) := by
  have : 2 ≤ W ^ (i + 1) := t.trans (Nat.le_self_pow i.succ_ne_zero W)
  have := Nat.mul_le_mul_left (W ^ (i + 1)) (Nat.mul_le_mul t t)
  exact pow_mul W _ k ▸ Nat.pow_le_pow_left (by rw [pow_succ, pow_succ, mul_assoc]; omega) k
theorem aux_sym_6826 (t : 2 ≤ W) {a b : ℕ} (p : a ≤ W) (q : b ≤ W) (k : ℕ) : (a + b + 2) ^ k ≤ W ^ (3 * k) :=
  aux_lem_33133 (i := 0) (c := 0) t (p.trans_eq (pow_one W).symm) (q.trans_eq (pow_one W).symm) (Nat.zero_le _) k
theorem aux_sym_2858 (h : auxDef_5048) (n : ℕ) : ∃ k, ∀ W D l y, AuxNs149 n W D → D.AuxNs199 D l → matrixDef_334 W l → y ∈ aux_sym_4831 D (aux_sym_1372 l) →
    ∃ x ∈ aux_sym_4831 D (aux_sym_1372 l), AuxNs5263 D (W ^ (k + 1)) x := let ⟨c, h⟩ := h n
  ⟨3 * c, fun W D l y o i d m => (h D W o.1 o.2.1 o.2.2.1 W l y i d m).imp fun _ a => ⟨a.1, aux_lem_18024 a.2.1
    ((aux_sym_6826 o.2.2.2 le_rfl le_rfl c).trans (Nat.pow_le_pow_right (by have := o.2.2.2; omega) (Nat.le_succ _)))⟩⟩
theorem aux_exists_lem_186 (h : auxDef_5048) (n : ℕ) : ∃ k, ∀ W D, AuxNs149 n W D → ∃ x, AuxNs5263 D (W ^ (k + 1)) x := (aux_sym_2858 h n).imp fun _ h W D o =>
  (h W D (aux_sym_3395 1) _ o (aux_lem_10051 (M := 3) (one_mem _)).1 (aux_lem_9774 (aux_lem_11501 _) (one_le_two.trans o.2.2.2))
    ⟨aux_mem_lem_1004, by rw [aux_eq_lem_4940, aux_eq_lem_9070, one_mulVec]⟩).imp fun _ a => a.2
theorem aux_sym_204 (w : auxDef_4082) (h : auxDef_5048) (z : AuxNs539) (n : ℕ) : ∃ k, ∀ W D H l φ ψ c q Γ, aux_sym_7591 n W D H l φ ψ c q → AuxNs5727 D Γ W →
    ∃ Γ', AuxNs5727 H Γ' (W ^ k) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, aux_sym_3395 γ * φ = φ * aux_sym_3395 γ' ∧ aux_sym_3395 γ * l = l * aux_sym_3395 γ := by
  obtain ⟨c0, s⟩ := aux_sym_6682 w n
  obtain ⟨c1, h⟩ := aux_exists_lem_186 h n
  obtain ⟨c2, z⟩ := z n
  obtain ⟨aux_sym_10146, w⟩ := w n
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ : ∃ b, (c0 + 1 + 1) * n ≤ b + 1 ∧ 3 * aux_sym_10146 + (1 + (n * 3 + 7)) ≤ b := ⟨_, (le_max_left _ _).trans (Nat.le_succ _), le_max_right _ _⟩
  refine ⟨(c1 + 1) * ((b + 3) * c2), fun W D H l φ ψ c q Γ I v => ?_⟩
  obtain ⟨y, aux_sym_5344⟩ := h W H I.o'
  have aux_sym_3055 := Nat.le_self_pow c1.succ_ne_zero W
  replace I := I.mono aux_sym_3055
  replace v : AuxNs5727 D Γ _ := ⟨v.1, v.2.1, v.2.2.trans aux_sym_3055⟩
  rw [pow_mul]
  generalize W ^ (c1 + 1) = W at I v aux_sym_5344
  have t := I.o.aux_sym_105
  replace aux_sym_3055 := Nat.le_self_pow b.succ_ne_zero W
  let Γ' : Subgroup (aux_sym_5527 H.n) :=
    { carrier := {γ' | ∃ γ ∈ Γ, aux_sym_3395 γ * φ = φ * aux_sym_3395 γ' ∧ aux_sym_3395 γ * l = l * aux_sym_3395 γ}
      mul_mem' := fun ⟨_, a, e, f⟩ ⟨_, a', e', f'⟩ => ⟨_, mul_mem a a', eq_of_matrix_lem_305 e e', eq_of_matrix_lem_305 f f'⟩
      one_mem' := ⟨1, one_mem _, by simp [aux_sym_3395], by simp [aux_sym_3395]⟩
      inv_mem' := fun ⟨_, a, e, f⟩ => ⟨_, inv_mem a, eq_of_matrix_lem_82 e, eq_of_matrix_lem_82 f⟩ }
  have t1 : ∀ δ : H.aux_sym_5807 3, AuxNs5263 H W (aux_sym_4062 (aux_sym_3395 δ.1⁻¹) *ᵥ y) := fun δ => by
    simpa using! aux_lem_19203 (N := 1) (aux_lem_10051 (inv_mem δ.2)).1 (inv_eq_right_inv (aux_eq_lem_12538 δ.1).2 ▸ aux_lem_11501 _) aux_sym_5344
  obtain ⟨S, s1, s2⟩ := z D W I.o.1 I.o.2.1 I.o.2.2.1 Γ W (W ^ (b + 1)) v
  choose γ g1 p g2 aux_sym_8244 _ aux_sym_10718 using fun δ : H.aux_sym_5807 3 => s2 l _ I.L.i (aux_lem_9774 I.dl aux_sym_3055) (I.L.aux_sym_208 (t1 δ).1).2 (by
    obtain ⟨P, B⟩ := s H W _ I.o' (t1 δ)
    obtain ⟨S', u1, aux_sym_8753, -⟩ := I.aux_eq_zero_lem_670 (t1 δ).1 subset_rfl (aux_le_lem_6771 B trivial)
    exact aux_sym_8070 I.o.1 (I.o.mono (Nat.le_self_pow (Nat.succ_ne_zero _) W)).aux_sym_105 (I.L.aux_sym_208 (t1 δ).1).1 (span_mono u1 aux_sym_8753) (by
      exact_mod_cast (pow_mul _ _ _).ge.trans (aux_sym_5684 t aux_sym_8407)))
  have j : Function.Injective fun a : H.aux_sym_5807 3 ⧸ Γ'.subgroupOf (H.aux_sym_5807 3) => (⟨_, g2 a.out⟩ : S) := fun a a' e => by
    rw [← a.out_eq, ← a'.out_eq]
    replace e : p a.out = p a'.out := congrArg Subtype.val e
    generalize a.out = δ, a'.out = δ' at e
    have m := mul_mem (inv_mem (g1 δ')) (g1 δ)
    have e0 : aux_sym_3395 ((γ δ')⁻¹ * γ δ) = aux_sym_3395 (γ δ')⁻¹ * aux_sym_3395 (γ δ) := aux_eq_lem_4990 _ _
    have e1 : aux_sym_3395 ((γ δ')⁻¹ * γ δ) * l = l * aux_sym_3395 ((γ δ')⁻¹ * γ δ) := by
      rw [e0, mul_assoc, ← aux_sym_8244, e, ← mul_one (p δ').1, ← (aux_eq_lem_12538 (γ δ')).1, ← mul_assoc (p δ').1, aux_sym_8244, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        (aux_eq_lem_12538 _).2, one_mul, mul_assoc]
    obtain ⟨γ', m', e2⟩ := I.aux_sym_81 (v.1 m) e1
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (Set.mem_of_eq_of_mem (eq_inv_of_mul_eq_one_right (a := γ') (by_contra fun d => ?_))
      (Γ'.inv_mem ⟨_, m, e2, e1⟩)))
    have k := ((w H W I.o'.1 I.o'.2.1 I.o'.2.2.1 3 W _ (t1 δ')).2 _ (mul_mem m' (δ⁻¹ * δ').2) d dvd_rfl).1
    have aux_sym_9577 : (1 : ℝ) < W ^ (b + 1) := one_lt_pow₀ (by linarith) b.succ_ne_zero
    have aux_sym_5555 := aux_sym_2930 I.o.1 t ((aux_lem_11007 (v.1 (g1 δ))).2 _ (I.L.aux_sym_208 (t1 δ).1).1) ((aux_lem_11007 (v.1 (g1 δ'))).2 _ (I.L.aux_sym_208 (t1 δ').1).1)
      (e ▸ aux_sym_10718 δ) (aux_sym_10718 δ') (by rw [Nat.cast_pow]; exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 aux_sym_9577.le))
    rw [← mul_inv_cancel_left (γ δ') (γ δ), aux_eq_lem_4990, ← mulVec_mulVec, ← mulVec_sub, aux_eq_lem_3448 (aux_lem_11007 (v.1 (g1 δ'))).1, ← aux_eq_lem_4940,
      show aux_sym_1372 _ *ᵥ (_ + c) = _ from (mulVec_add _ _ _).trans (congrArg₂ _ (eq_of_matrix_lem_355 e2 _) (I.aux_sym_9281 (v.1 m) e1)), add_sub_add_right_eq_sub,
      ← mulVec_sub, I.L.aux_sym_154, I.L.aux_decl_167, Nat.cast_pow, one_div, inv_pow, le_mul_inv_iff₀ (by positivity)] at aux_sym_5555
    rw [aux_decl_452, aux_eq_lem_9594, aux_sym_4863, mulVec_mulVec, ← aux_eq_lem_15563, show aux_sym_3395 _ * aux_sym_3395 δ'.1⁻¹ = aux_sym_3395 γ' * aux_sym_3395 δ.1⁻¹ from (aux_eq_lem_4990 _ _).symm.trans
      ((congrArg _ (by simp [mul_assoc])).trans (aux_eq_lem_4990 _ _)), aux_eq_lem_15563, ← mulVec_mulVec] at k
    have z0 := (aux_sym_1771 (t1 δ').1).aux_sym_4426 (aux_sym_4062 (aux_sym_3395 γ') *ᵥ aux_sym_4062 (aux_sym_3395 δ.1⁻¹) *ᵥ y - aux_sym_4062 (aux_sym_3395 δ'.1⁻¹) *ᵥ y)
    generalize 𝐐[H, _] _ _ = A at k aux_sym_5555 z0
    have aux_sym_3657 : A * (W ^ (b + 1)) ^ 2 ≤ W ^ (1 + (n * 3 + 7)) := (le_mul_of_one_le_left (by positivity) (by exact_mod_cast I.aux_sym_2416 : (1 : ℝ) ≤ W * q)).trans
      ((by ring : _ = W ^ 1 * (q * A * _)).trans_le (pow_add (W : ℝ) 1 _ ▸ mul_le_mul_of_nonneg_left aux_sym_5555 (by positivity)))
    have := (aux_lem_2302 t (by exact_mod_cast aux_sym_6826 I.o.2.2.2 le_rfl le_rfl aux_sym_10146 : (W + W + 2 : ℝ) ^ aux_sym_10146 ≤ _) aux_sym_3657 (by positivity)).trans
      (aux_sym_5684 (j := b + 1) t (aux_sym_6691.trans b.le_succ))
    have aux_sym_9236 := mul_le_mul_of_nonneg_right k (sq_nonneg ((W : ℝ) ^ (b + 1)))
    rw [mul_assoc] at aux_sym_9236
    exact (aux_sym_9236.trans this).not_gt (by nlinarith)
  have := Finite.of_injective _ j
  exact ⟨Γ', ⟨fun _ ⟨_, a, e, f⟩ => let ⟨_, m, e'⟩ := I.aux_sym_81 (v.1 a) f
    Units.ext (aux_lem_11936 (aux_decl_336 (aux_sym_332.1 I.L.S.hom.2.1) (e'.symm.trans e))) ▸ m, Nat.card_pos, (Nat.card_le_card_of_injective _ j).trans
    ((Nat.card_eq_finsetCard S).trans_le (s1.trans (aux_lem_33133 I.o.2.2.2 aux_sym_3055 aux_sym_3055 le_rfl c2)))⟩, fun _ => .rfl⟩

end aux_sym_6671.aux_sym_6529.aux_sym_5268
