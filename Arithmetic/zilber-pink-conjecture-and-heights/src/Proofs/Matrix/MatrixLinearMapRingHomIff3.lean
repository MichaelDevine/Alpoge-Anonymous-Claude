import Proofs.MvPolynomial.MvpolyPolyMatrixDefs2
import Proofs.Matrix.MatrixSubgroupFinset
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLt

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_2902
open Matrix Module aux_sym_6671.L
variable {n m k N : ℕ}

open TensorProduct in
theorem aux_decl_367 (B : Type) [CommRing B] : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (f : B →+* A),
    ∀ b, f b = 0 ↔ ∃ d : ℤ, d ≠ 0 ∧ d • b = 0 :=
  ⟨ℚ ⊗[ℤ] B, inferInstance, inferInstance, (Algebra.TensorProduct.includeRight : B →ₐ[ℤ] ℚ ⊗[ℤ] B).toRingHom, fun _ =>
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ B 1)).trans
      ⟨fun ⟨s, h⟩ => ⟨s, nonZeroDivisors.coe_ne_zero s, h⟩, fun ⟨d, a, h⟩ => ⟨⟨d, mem_nonZeroDivisors_of_ne_zero a⟩, h⟩⟩⟩
structure aux_decl_547 where
  A : Type
  [r : CommRing A]
  [a : Algebra ℚ A]
  h : (ℕ → ℤ) →+* A
  z : ∀ x, h x = 0 ↔ ∃ d : ℤ, d ≠ 0 ∧ ∀ N : ℕ, 0 < N → (N : ℤ) ∣ d * x N
theorem aux_sym_4105 : Nonempty aux_decl_547 := by
  obtain ⟨A, _, _, f, h⟩ := aux_decl_367 (∀ N : ℕ+, ZMod N)
  refine ⟨⟨A, f.comp (Pi.ringHom fun N : ℕ+ => (Int.castRingHom (ZMod N)).comp (Pi.evalRingHom (fun _ : ℕ => ℤ) N)), fun x =>
    (h _).trans (exists_congr fun d => and_congr_right fun _ => ?_)⟩⟩
  have e : ∀ N : ℕ, d • (x N : ZMod N) = 0 ↔ (N : ℤ) ∣ d * x N := fun N => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, zsmul_eq_mul]
  exact ⟨fun a N p => (e N).1 (congrFun a ⟨N, p⟩), fun a => funext fun N => (e N).2 (a N N.2)⟩
def aux_sym_7833 : Type := aux_sym_4105.some.A
instance : CommRing aux_sym_7833 := aux_sym_4105.some.r
instance : Algebra ℚ aux_sym_7833 := aux_sym_4105.some.a
def hat : (ℕ → ℤ) →+* aux_sym_7833 := aux_sym_4105.some.h
theorem aux_sym_7014 (x : ℕ → ℤ) (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ x N) : hat x = 0 :=
  (aux_sym_4105.some.z x).2 ⟨1, one_ne_zero, fun N p => (h N p).mul_left 1⟩
theorem aux_sym_619 (x : ℕ → ℤ) (c : ∀ N N' : ℕ, 0 < N' → N ∣ N' → (N : ℤ) ∣ x N - x N') (h : hat x = 0) (N : ℕ) (p : 0 < N) :
    (N : ℤ) ∣ x N := by
  obtain ⟨d, a, h⟩ := (aux_sym_4105.some.z x).1 h
  have q := Nat.mul_pos (Int.natAbs_pos.2 a) p
  have e : d * N ∣ ((d.natAbs * N : ℕ) : ℤ) := by rw [Nat.cast_mul]; exact mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _
  simpa using dvd_add (c N _ q (Dvd.intro_left _ rfl)) ((mul_dvd_mul_iff_left a).1 (e.trans (h _ q)))
instance : Nontrivial aux_sym_7833 := ⟨1, 0, fun h =>
  absurd (show (2 : ℤ) ∣ 1 from aux_sym_619 1 (fun _ _ _ _ => by simp) ((map_one hat).trans h) 2 two_pos) (by decide)⟩
theorem alg_hom_eq_lem_70 (a : ℤ) : hat (fun _ => a) = algebraMap ℚ aux_sym_7833 a := (map_intCast hat a).trans (map_intCast _ a).symm

abbrev aux_sym_9930 (m n : ℕ) (R : Type) := Matrix (Fin m) (Fin n) R
abbrev aux_sym_3395 (A : aux_sym_9930 m n ℤ) : aux_sym_9930 m n ℚ := A.map (Int.cast : ℤ → ℚ)
section
variable {A B C : aux_sym_9930 m n ℤ}
theorem aux_lem_1067 : aux_sym_2711 N A B ↔ A.map (Int.castRingHom (ZMod N)) = B.map (Int.castRingHom (ZMod N)) :=
  (forall₂_congr fun i j => by
    rw [Matrix.sub_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; rfl).trans Matrix.ext_iff
theorem aux_sym_6933 : aux_sym_2711 N A A := aux_lem_1067.2 rfl
theorem aux_lem_4726 (h : aux_sym_2711 N A B) : aux_sym_2711 N B A := aux_lem_1067.2 (aux_lem_1067.1 h).symm
theorem aux_lem_30736 (h : aux_sym_2711 N A B) (h' : aux_sym_2711 N B C) : aux_sym_2711 N A C := aux_lem_1067.2 ((aux_lem_1067.1 h).trans (aux_lem_1067.1 h'))
theorem aux_sym_6724 {A' B' : aux_sym_9930 n k ℤ} (h : aux_sym_2711 N A B) (h' : aux_sym_2711 N A' B') : aux_sym_2711 N (A * A') (B * B') := aux_lem_1067.2 (by
  rw [Matrix.map_mul, Matrix.map_mul, aux_lem_1067.1 h, aux_lem_1067.1 h'])
theorem aux_sym_9260 {N' : ℕ} (d : N ∣ N') (h : aux_sym_2711 N' A B) : aux_sym_2711 N A B := fun i j => (Int.natCast_dvd_natCast.2 d).trans (h i j)
theorem aux_lem_32960 (h : aux_sym_2711 N A B) (a : aux_sym_3583 n ℤ) (i : Fin m) : (N : ℤ) ∣ (A *ᵥ a - B *ᵥ a) i := by
  rw [← sub_mulVec, mulVec, dotProduct]; exact Finset.dvd_sum fun j _ => (h i j).mul_right _
end
def AuxNs6696 (u : ℕ → aux_sym_9930 m n ℤ) : Prop := ∀ N N', 0 < N' → N ∣ N' → aux_sym_2711 N (u N) (u N')
def aux_sym_41 (u : ℕ → aux_sym_9930 m n ℤ) : aux_sym_9930 m n aux_sym_7833 := (Matrix.of fun i j N => u N i j).map hat
def aux_sym_6589 (x : ℕ → aux_sym_3583 n ℤ) : aux_sym_3583 n aux_sym_7833 := hat ∘ fun i N => x N i
def aux_sym_7848 : aux_sym_9930 m n ℚ →ₗ[ℚ] aux_sym_9930 m n aux_sym_7833 := (Algebra.linearMap ℚ aux_sym_7833).mapMatrix
def aux_sym_4055 : aux_sym_3583 n ℚ →ₗ[ℚ] aux_sym_3583 n aux_sym_7833 := (Algebra.linearMap ℚ aux_sym_7833).compLeft (Fin n)
variable {u v : ℕ → aux_sym_9930 m n ℤ}
theorem AuxNs6696.const (A : aux_sym_9930 m n ℤ) : AuxNs6696 fun _ => A := fun _ _ _ _ => aux_sym_6933
theorem AuxNs6696.mul {w : ℕ → aux_sym_9930 n k ℤ} (a : AuxNs6696 u) (b : AuxNs6696 w) : AuxNs6696 fun N => u N * w N :=
  fun N N' p d => aux_sym_6724 (a N N' p d) (b N N' p d)
theorem AuxNs6696.aux_sym_60 (a : AuxNs6696 u) (b : AuxNs6696 v) : AuxNs6696 fun N => u N - v N := fun N N' p d i j => by
  have := dvd_sub (a N N' p d i j) (b N N' p d i j)
  rwa [Matrix.sub_apply, Matrix.sub_apply, sub_sub_sub_comm] at this
theorem aux_eq_lem_308 (u : ℕ → aux_sym_9930 m n ℤ) (w : ℕ → aux_sym_9930 n k ℤ) : aux_sym_41 (fun N => u N * w N) = aux_sym_41 u * aux_sym_41 w := by
  rw [aux_sym_41, aux_sym_41, aux_sym_41, ← Matrix.map_mul]; congr 1; ext i j N; simp [mul_apply]
theorem aux_eq_lem_4200 (u v : ℕ → aux_sym_9930 m n ℤ) : aux_sym_41 (fun N => u N - v N) = aux_sym_41 u - aux_sym_41 v :=
  Matrix.ext fun i j => map_sub hat (fun N => u N i j) fun N => v N i j
theorem aux_lem_10617 (A : aux_sym_9930 m n ℤ) : aux_sym_41 (fun _ => A) = aux_sym_7848 (aux_sym_3395 A) := Matrix.ext fun i j => alg_hom_eq_lem_70 (A i j)
theorem aux_sym_3133 (h : ∀ N, 0 < N → aux_sym_2711 N (u N) (v N)) : aux_sym_41 u = aux_sym_41 v :=
  sub_eq_zero.1 ((aux_eq_lem_4200 u v).symm.trans (Matrix.ext fun i j => aux_sym_7014 _ fun N p => h N p i j))
theorem aux_iff_lem_1224 (a : AuxNs6696 u) (b : AuxNs6696 v) : (∀ N, 0 < N → aux_sym_2711 N (u N) (v N)) ↔ aux_sym_41 u = aux_sym_41 v :=
  ⟨aux_sym_3133, fun h N p i j => aux_sym_619 (fun N => (u N - v N) i j) (fun N N' p d => a.aux_sym_60 b N N' p d i j)
    (congrFun₂ ((aux_eq_lem_4200 u v).trans (sub_eq_zero.2 h)) i j) N p⟩
theorem aux_lem_12130 (u : ℕ → aux_sym_9930 m n ℤ) (x : ℕ → aux_sym_3583 n ℤ) : aux_sym_6589 (fun N => u N *ᵥ x N) = aux_sym_41 u *ᵥ aux_sym_6589 x := funext fun i => by
  refine .trans (congrArg hat ?_) (hat.map_mulVec (Matrix.of fun i j N => u N i j) (fun j N => x N j) i)
  ext N; simp [mulVec, dotProduct]
theorem aux_eq_lem_5740 (a : aux_sym_3583 n ℤ) : aux_sym_6589 (fun _ => a) = aux_sym_4055 (aux_sym_7755 a) := funext fun i => alg_hom_eq_lem_70 (a i)
theorem aux_eq_lem_1113 {x y : ℕ → aux_sym_3583 n ℤ} (h : ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (x N - y N) i) : aux_sym_6589 x = aux_sym_6589 y := funext fun i =>
  sub_eq_zero.1 ((map_sub hat (fun N => x N i) fun N => y N i).symm.trans (aux_sym_7014 _ fun N p => h N p i))
theorem aux_iff_lem_1245 (c : AuxNs6696 u) {a : aux_sym_3583 n ℤ} {b : aux_sym_3583 m ℤ} :
    (∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - b) i) ↔ aux_sym_41 u *ᵥ aux_sym_4055 (aux_sym_7755 a) = aux_sym_4055 (aux_sym_7755 b) := by
  rw [← aux_eq_lem_5740, ← aux_eq_lem_5740, ← aux_lem_12130]
  exact ⟨aux_eq_lem_1113, fun h N p i => aux_sym_619 (fun N => (u N *ᵥ a - b) i) (fun N N' p d => by simpa using aux_lem_32960 (c N N' p d) a i)
    ((map_sub hat (fun N => (u N *ᵥ a) i) fun _ => b i).trans (sub_eq_zero.2 (congrFun h i))) N p⟩
theorem aux_lem_11929 : aux_sym_7755 (0 : aux_sym_3583 n ℤ) = 0 := funext fun _ => Int.cast_zero
theorem aux_injective_lem_79 : Function.Injective (aux_sym_7755 : aux_sym_3583 n ℤ → _) := fun _ _ h => funext fun i => Int.cast_injective (congrFun h i)
theorem aux_eq_lem_11509 (A : aux_sym_9930 m n ℤ) (a : aux_sym_3583 n ℤ) : aux_sym_7755 (A *ᵥ a) = aux_sym_3395 A *ᵥ aux_sym_7755 a :=
  funext fun i => (Int.castRingHom ℚ).map_mulVec A a i
theorem aux_lem_19343 (c : AuxNs6696 u) {a : aux_sym_3583 n ℤ} : (∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a) i) ↔ aux_sym_41 u *ᵥ aux_sym_4055 (aux_sym_7755 a) = 0 := by
  have := aux_iff_lem_1245 c (a := a) (b := 0)
  simpa only [sub_zero, aux_lem_11929, map_zero] using this
theorem aux_eq_lem_11842 (α : aux_sym_9930 m n ℚ) (β : aux_sym_9930 n k ℚ) : aux_sym_7848 (α * β) = aux_sym_7848 α * aux_sym_7848 β := Matrix.map_mul (f := algebraMap ℚ aux_sym_7833)
theorem aux_eq_lem_885 : aux_sym_7848 (1 : aux_sym_5046 n ℚ) = 1 := Matrix.map_one _ (map_zero (algebraMap ℚ aux_sym_7833)) (map_one (algebraMap ℚ aux_sym_7833))
theorem aux_lem_25729 : aux_sym_41 (fun _ => (1 : aux_sym_5046 n ℤ)) = 1 := by rw [aux_lem_10617, aux_sym_3395, Matrix.map_one _ Int.cast_zero Int.cast_one, aux_eq_lem_885]
theorem aux_sym_587 (α : aux_sym_9930 m n ℚ) (x : aux_sym_3583 n ℚ) : aux_sym_7848 α *ᵥ aux_sym_4055 x = aux_sym_4055 (α *ᵥ x) :=
  funext fun i => ((algebraMap ℚ aux_sym_7833).map_mulVec α x i).symm
theorem aux_lem_30062 : Function.Injective (aux_sym_4055 : aux_sym_3583 n ℚ → aux_sym_3583 n aux_sym_7833) :=
  fun _ _ h => funext fun i => (algebraMap ℚ aux_sym_7833).injective (congrFun h i)
theorem aux_lem_8156 : Function.Injective (aux_sym_7848 : aux_sym_9930 m n ℚ → aux_sym_9930 m n aux_sym_7833) :=
  fun _ _ h => Matrix.ext fun i j => (algebraMap ℚ aux_sym_7833).injective (congrFun₂ h i j)
theorem aux_eq_lem_8346 (j : Fin n) : aux_sym_4055 (aux_sym_7755 (Pi.single j 1)) = Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [aux_sym_4055, aux_sym_7755, h]
theorem aux_lem_4247 (x : ℕ → ℤ) (c : ∀ N N' : ℕ, 0 < N' → N ∣ N' → (N : ℤ) ∣ x N - x N') {q : ℚ} (h : hat x = algebraMap ℚ aux_sym_7833 q) :
    ∃ z : ℤ, q = z := by
  have e : hat ((fun _ => (q.den : ℤ)) * x - fun _ => q.num) = 0 := by
    rw [map_sub, map_mul, alg_hom_eq_lem_70, alg_hom_eq_lem_70, h, ← map_mul, Int.cast_natCast, mul_comm, Rat.mul_den_eq_num, sub_self]
  obtain ⟨z, a⟩ := aux_sym_619 _ (fun N N' p d => by simpa [mul_sub] using (c N N' p d).mul_left (q.den : ℤ)) e q.den q.den_pos
  refine ⟨x q.den - z, mul_right_cancel₀ (Nat.cast_ne_zero.2 q.den_nz) ?_⟩
  have : (q.den : ℚ) * x q.den - q.num = q.den * z := by exact_mod_cast (show (q.den : ℤ) * x q.den - q.num = q.den * z from a)
  rw [Rat.mul_den_eq_num]; push_cast; linear_combination -this
theorem aux_eq_lem_8362 (c : AuxNs6696 u) {β : aux_sym_9930 m n ℚ} (h : aux_sym_41 u = aux_sym_7848 β) : ∃ B, β = aux_sym_3395 B := by
  choose B e using fun i j => aux_lem_4247 (fun N => u N i j) (fun N N' p d => c N N' p d i j) (q := β i j) (congrFun₂ h i j)
  exact ⟨Matrix.of B, Matrix.ext e⟩
theorem aux_eq_lem_284 (c : AuxNs6696 u) {a : aux_sym_3583 n ℤ} {b : aux_sym_3583 m ℚ} (h : aux_sym_41 u *ᵥ aux_sym_4055 (aux_sym_7755 a) = aux_sym_4055 b) : ∃ B, b = aux_sym_7755 B := by
  rw [← aux_eq_lem_5740, ← aux_lem_12130] at h
  choose B e using fun i => aux_lem_4247 (fun N => (u N *ᵥ a) i) (fun N N' p d => aux_lem_32960 (c N N' p d) a i) (q := b i) (congrFun h i)
  exact ⟨B, funext e⟩
theorem aux_decl_336 {M : Type} [AddCommGroup M] [Module ℚ M] {d : ℕ} (h : 0 < d) {x y : M} : (d : ℚ) • x = (d : ℚ) • y ↔ x = y :=
  (Nat.cast_ne_zero.2 h.ne').isUnit.smul_left_cancel
theorem aux_lt_lem_566 (x : aux_sym_3583 n ℚ) (x' : aux_sym_3583 m ℚ) : ∃ (d : ℕ) (A : aux_sym_3583 n ℤ) (A' : aux_sym_3583 m ℤ), 0 < d ∧ aux_sym_7755 A = (d : ℚ) • x ∧
    aux_sym_7755 A' = (d : ℚ) • x' := by
  obtain ⟨d, p, r, h⟩ := aux_sym_9078.aux_sym_918.aux_lem_739 (Sum.elim x x')
  exact ⟨d, r ∘ .inl, r ∘ .inr, p, funext fun i => (h (.inl i)).symm, funext fun i => (h (.inr i)).symm⟩
theorem aux_lt_lem_165 (α β : aux_sym_9930 m n ℚ) : ∃ (d : ℕ) (A B : aux_sym_9930 m n ℤ), 0 < d ∧ aux_sym_3395 A = (d : ℚ) • α ∧ aux_sym_3395 B = (d : ℚ) • β := by
  obtain ⟨d, p, r, h⟩ := aux_sym_9078.aux_sym_918.aux_lem_739 (Sum.elim (fun p : Fin m × Fin n => α p.1 p.2) fun p : Fin m × Fin n => β p.1 p.2)
  exact ⟨d, of fun i j => r (.inl (i, j)), of fun i j => r (.inr (i, j)), p, Matrix.ext fun i j => (h (.inl (i, j))).symm,
    Matrix.ext fun i j => (h (.inr (i, j))).symm⟩

end aux_sym_6671.aux_sym_2902
