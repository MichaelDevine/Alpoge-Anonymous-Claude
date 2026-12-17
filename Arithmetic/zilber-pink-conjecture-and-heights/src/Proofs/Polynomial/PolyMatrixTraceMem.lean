import Proofs.Matrix.MatrixDetSubmodule56
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly100
import Proofs.NumberField.NumberFieldMatrixDetEq22
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs502
open Matrix Finset AuxStruct26 aux_sym_6671.L aux_sym_6671.Top.U
open W (aux_sym_816 aux_sym_1372 auxDef_2239 auxDef_194 Pair)
open aux_sym_10278 (aux_sym_8639)
open E.AuxNs2752 (aux_decl_138 aux_sym_3892)
variable {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] {b c d m : ℕ}
theorem aux_sym_6495 {κ : Type} [Fintype κ] {W : Submodule R (κ → R)} {x : κ → R} (h : ∀ φ : R →ₗ[ℚ] ℚ, (fun i => (φ (x i) : R)) ∈ W) : x ∈ W := by
  classical
  let b := Module.Free.chooseBasis ℚ R
  rw [show x = ∑ j ∈ univ.biUnion fun i => (b.repr (x i)).support, b j • fun i => (b.coord j (x i) : R) from funext fun i => by
    rw [Finset.sum_apply, ← sum_subset (subset_biUnion_of_mem (fun i => (b.repr (x i)).support) (mem_univ i)) fun j _ n => by
      simp [Finsupp.notMem_support_iff.1 n]]
    exact (b.linearCombination_repr (x i)).symm.trans (sum_congr rfl fun j _ => by simp [Rat.smul_def, mul_comm])]
  exact sum_mem fun j _ => W.smul_mem _ (h _)
theorem mem_of_matrix_submodule_lem_18 (W : Submodule R (Matrix (Fin b) (Fin c) R)) {X : Matrix (Fin b) (Fin c) R} (h : ∀ φ : R →ₗ[ℚ] ℚ, aux_sym_3042 R (X.map φ) ∈ W) : X ∈ W :=
  aux_sym_6495 (W := W.comap (LinearEquiv.curry R R _ _).toLinearMap) (x := fun i : Fin b × Fin c => X i.1 i.2) h
theorem pm (φ : R →ₗ[ℚ] ℚ) (x : R) (a : ℚ) : φ (a * x) = a * φ x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem eq_of_linear_map_lem_65 (φ : R →ₗ[ℚ] ℚ) (X : Matrix (Fin b) (Fin c) R) (A : Matrix (Fin c) (Fin d) ℚ) : (X * aux_sym_3042 R A).map φ = X.map φ * A :=
  Matrix.ext fun i k => by simp only [map_apply, mul_apply, aux_sym_3042, map_sum, mul_comm (X i _), pm, mul_comm (φ _)]
theorem eq_of_linear_map_lem_22 (φ : R →ₗ[ℚ] ℚ) (X : Matrix (Fin b) (Fin c) R) (A : Matrix (Fin d) (Fin b) ℚ) : (aux_sym_3042 R A * X).map φ = A * X.map φ :=
  Matrix.ext fun i k => by simp only [map_apply, mul_apply, aux_sym_3042, map_sum, pm]
theorem eq_of_matrix_linear_map_lem_12 (φ : R →ₗ[ℚ] ℚ) (x : aux_sym_3583 b R) (A : Matrix (Fin d) (Fin b) ℚ) : φ ∘ (aux_sym_3042 R A *ᵥ x) = A *ᵥ (φ ∘ x) :=
  funext fun i => by simp only [Function.comp, mulVec, dotProduct, map_apply, aux_sym_3042, map_sum, pm]
theorem aux_eq_lem_10434 (φ : R →ₗ[ℚ] ℚ) {X : aux_sym_5046 m R} {A : aux_sym_5046 m ℚ} (h : X * aux_sym_3042 R A = aux_sym_3042 R A * X) : X.map φ * A = A * X.map φ := by
  rw [← eq_of_linear_map_lem_65, h, eq_of_linear_map_lem_22]
variable (R) in
def aux_sym_7115 : aux_sym_5046 m ℚ →ₐ[ℚ] aux_sym_5046 m R := (Algebra.ofId ℚ R).mapMatrix
theorem aux_eq_lem_2684 (A : aux_sym_5046 m ℚ) : aux_sym_3042 R A = aux_sym_7115 R A := rfl
theorem eq_of_matrix_ring_hom_lem_26 (τ : R →+* R') (A : Matrix (Fin b) (Fin c) ℚ) : (aux_sym_3042 R A).map τ = aux_sym_3042 R' A := Matrix.ext fun _ _ => map_ratCast τ _
theorem aux_mem_lem_554 {a x : aux_sym_5046 m ℚ} (h : x ∈ Algebra.adjoin ℚ {a}) : aux_sym_3042 R x ∈ Algebra.adjoin R {aux_sym_3042 R a} :=
  Algebra.adjoin_le (S := ((Algebra.adjoin R {aux_sym_3042 R a}).restrictScalars ℚ).comap (aux_sym_7115 R)) (Set.singleton_subset_iff.2
    (Algebra.self_mem_adjoin_singleton R _)) h
theorem mem_of_linear_map_lem (φ : R →ₗ[ℚ] ℚ) {a : aux_sym_5046 m ℚ} {x : aux_sym_5046 m R} (h : x ∈ Algebra.adjoin R {aux_sym_3042 R a}) : x.map φ ∈ Algebra.adjoin ℚ {a} := by
  obtain ⟨P, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ h
  rw [Polynomial.aeval_eq_sum_range, show ∀ x : aux_sym_5046 m R, x.map φ = φ.mapMatrix x from fun _ => rfl, map_sum]
  refine sum_mem fun i _ => ?_
  rw [aux_eq_lem_2684, ← map_pow, show φ.mapMatrix (P.coeff i • aux_sym_7115 R (a ^ i)) = φ (P.coeff i) • a ^ i from Matrix.ext fun _ _ =>
    (congrArg φ (mul_comm _ _)).trans ((pm φ _ _).trans (mul_comm _ _))]
  exact Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) _) _
theorem aux_lem_10580 {S A : Type} [CommRing S] [Ring A] [Algebra S A] {a x : A} (h : x ∈ Algebra.adjoin S {a * a}) : x ∈ Algebra.adjoin S {a} :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 (mul_mem (Algebra.self_mem_adjoin_singleton S a) (Algebra.self_mem_adjoin_singleton S a))) h
theorem aux_eq_lem_2994 {S : Type} [CommRing S] {ψ a x : aux_sym_5046 m S} (s : aᵀ * ψ = -(ψ * a)) (h : x ∈ Algebra.adjoin S {a * a}) : xᵀ * ψ = ψ * x := by
  induction h using Algebra.adjoin_induction with
  | mem x h => rw [h, transpose_mul, mul_assoc, s, mul_neg, ← mul_assoc, s, neg_mul, neg_neg, mul_assoc]
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add x y _ _ u v => rw [transpose_add, add_mul, mul_add, u, v]
  | mul x y p q u v => rw [transpose_mul, mul_assoc, u, ← mul_assoc, v, mul_assoc, aux_sym_6257 (aux_sym_6257 rfl p).symm q]
variable (R) in
def aux_sym_4399 (ρ : Fin b → aux_sym_5046 m ℚ) : aux_sym_3583 b R →ₗ[R] aux_sym_5046 m R := Fintype.linearCombination R fun k => aux_sym_3042 R (ρ k)
section
variable (ρ : Fin b → aux_sym_5046 m ℚ)
theorem sum_eq_lem_270 (u : aux_sym_3583 b R) : aux_sym_4399 R ρ u = ∑ k, u k • aux_sym_3042 R (ρ k) := rfl
theorem sum_eq_lem_269 (x : aux_sym_3583 b ℚ) : aux_sym_3042 R (∑ k, x k • ρ k) = aux_sym_4399 R ρ (aux_sym_10744 R x) := Matrix.ext fun i j => by simp [sum_eq_lem_270, aux_sym_3042, aux_sym_10744, Matrix.sum_apply]
theorem sum_eq_of_linear_map_lem_6 (φ : R →ₗ[ℚ] ℚ) (u : aux_sym_3583 b R) : (aux_sym_4399 R ρ u).map φ = ∑ k, φ (u k) • ρ k := Matrix.ext fun i j => by
  simp [sum_eq_lem_270, aux_sym_3042, Matrix.sum_apply, mul_comm (u _), pm, mul_comm (φ _)]
theorem eq_of_ring_hom_lem_311 (τ : R →+* R') (u : aux_sym_3583 b R) : (aux_sym_4399 R ρ u).map τ = aux_sym_4399 R' ρ (τ ∘ u) := Matrix.ext fun i j => by simp [sum_eq_lem_270, aux_sym_3042, Matrix.sum_apply]
theorem aux_eq_lem_8184 (k) : aux_sym_4399 R ρ (Pi.single k 1) = aux_sym_3042 R (ρ k) := by simp [aux_sym_4399]
theorem sum_eq_of_matrix_lem_29 (S : Matrix (Fin b) (Fin c) R) (x : aux_sym_3583 c R) : aux_sym_4399 R ρ (S *ᵥ x) = ∑ k, x k • aux_sym_4399 R ρ (Sᵀ k) := by
  simp only [← map_smul, ← map_sum]; congr 1; ext; simp [mulVec, dotProduct, mul_comm]
variable {ρ} in
theorem aux_sym_378 {ρ' : Fin c → aux_sym_5046 d ℚ} {W : Matrix (Fin m) (Fin d) R} {S : Matrix (Fin b) (Fin c) R}
    (h : ∀ k, W * aux_sym_3042 R (ρ' k) = aux_sym_4399 R ρ (Sᵀ k) * W) (x : aux_sym_3583 c R) : W * aux_sym_4399 R ρ' x = aux_sym_4399 R ρ (S *ᵥ x) * W := by
  simp only [sum_eq_of_matrix_lem_29, sum_eq_lem_270 ρ', Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h]
variable (R) in
def aux_decl_381 : Subalgebra R (aux_sym_5046 b R × aux_sym_5046 m R) where
  carrier := {x | ∀ u, aux_sym_4399 R ρ (x.1 *ᵥ u) = x.2 * aux_sym_4399 R ρ u}
  mul_mem' {x y} p q u := by rw [Prod.fst_mul, Prod.snd_mul, ← mulVec_mulVec, p, q, mul_assoc]
  add_mem' {x y} p q u := by rw [Prod.fst_add, Prod.snd_add, add_mulVec, map_add, p, q, add_mul]
  algebraMap_mem' r u := by simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
variable {ρ} in
theorem mem_of_ring_hom_lem_8 (τ : R →+* R') {X Y} (h : (X, Y) ∈ aux_decl_381 R ρ) : (X.map τ, Y.map τ) ∈ aux_decl_381 R' ρ := fun u => by
  rw [sum_eq_of_matrix_lem_29, sum_eq_lem_270, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, ← eq_of_matrix_ring_hom_lem_26 τ, ← Matrix.map_mul, ← aux_eq_lem_8184, ← h, eq_of_ring_hom_lem_311, mulVec_single_one]; rfl
variable {ρ} in
theorem aux_sym_8673 {B : Fin b → aux_sym_5046 m ℚ} (h : ∑ k, ρ k * B k = 1) {x y : aux_sym_5046 m R} (e : ∀ u, x * aux_sym_4399 R ρ u = y * aux_sym_4399 R ρ u) : x = y := by
  rw [← mul_one x, ← mul_one y, ← aux_eq_lem_9661, ← h]
  simp only [sum_eq_of_matrix_lem_35, eq_of_matrix_lem_643, mul_sum, ← mul_assoc, ← aux_eq_lem_8184, e]
end
variable {D : AuxStruct54} {ρ : Fin D.n → aux_sym_5046 m ℚ} {ψ a : aux_sym_5046 m ℚ} {z : aux_sym_5046 m ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {e : Fin 2 → aux_sym_5046 m ℚ} {y v : aux_sym_3583 D.n ℝ}
theorem mem_of_linear_map_lem_8 (φ : R →ₗ[ℚ] ℚ) {X : aux_sym_5046 D.n R} (h : X ∈ aux_decl_138 D.L R) : X.map φ ∈ auxDef_2239 D := fun x => aux_eq_lem_10434 φ (aux_eq_lem_13835 (R := R) x ▸ aux_sym_3892.1 h _)
theorem aux_eq_lem_9650 (h : aux_sym_8204 D.L y v) (u) : u ⬝ᵥ D.aux_sym_6532 y *ᵥ v = u ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v := by rw [aux_sym_122.aux_lem_31129, h, mulVec_neg, dotProduct_neg, neg_neg]
theorem aux_iff_lem_1288 (h : y ∈ D.X) : v ∈ D.pp y ↔ aux_sym_8204 D.L y v := ⟨fun k => aux_iff_lem_1984.2 (aux_eq_lem_12914 h k), fun k => ⟨-_, (mulVec_neg _ _).trans (neg_eq_iff_eq_neg.2 (aux_iff_lem_1984.1 k))⟩⟩
theorem aux_lem_22192 {T : aux_sym_5046 D.n ℝ} {r : aux_sym_3583 D.n ℝ →ₗ[ℝ] aux_sym_5046 m ℝ} (aux_sym_1028 : ∀ x y, r (ad D.L ℝ x *ᵥ y) = r x * r y - r y * r x) {E ζ : aux_sym_5046 m ℝ} (l : ℝ)
    (aux_sym_2758 : E * E = E) (aux_sym_9789 : ∀ x, T *ᵥ x = x → Commute (r x) E) (h_step_10532 : ∀ x, Commute (r x) ζ) (h_step_6212 : Commute E ζ) {𝔭 : Set (aux_sym_3583 D.n ℝ)}
    (j : ((l • r y + ζ) * E) ^ 3 = -((l • r y + ζ) * E)) {y'} (m : y' ∈ Submodule.span ℝ (Set.image2 (ad D.L ℝ · *ᵥ ·) 𝔭 𝔭))
    (f : T *ᵥ y = y) (f' : T *ᵥ y' = y') (h : ∀ v ∈ 𝔭, T *ᵥ v = v ∧ ad D.L ℝ v *ᵥ (y - y') = 0) :
    ∃ q : ℚ, l ^ 2 * (r y' * r y * E).trace = q := by
  have k : ∀ X, (∀ v ∈ 𝔭, Commute (r v) X) → Commute (r y') X ∧ (r y' * X).trace = 0 := fun X c => by
    clear f' h
    induction m using Submodule.span_induction with
    | mem x m =>
      obtain ⟨v, p, w, q, rfl⟩ := m
      rw [aux_sym_1028, sub_mul, trace_sub, mul_assoc, trace_mul_comm, mul_assoc, ← (c v p).eq, mul_assoc, sub_self]
      exact ⟨((c v p).mul_left (c w q)).sub_left ((c w q).mul_left (c v p)), rfl⟩
    | zero => simp
    | add x y _ _ u v => rw [map_add, add_mul, trace_add, u.2, v.2]; exact ⟨u.1.add_left v.1, add_zero _⟩
    | smul c x _ u => rw [map_smul, smul_mul_assoc, trace_smul, u.2]; exact ⟨u.1.smul_left c, smul_zero _⟩
  have c1 : ∀ v ∈ 𝔭, Commute (r v) ((l • r (y - y') + ζ) * E) := fun v p => (((show Commute (r v) (r (y - y')) from sub_eq_zero.1 (by
    rw [← aux_sym_1028, (h v p).2, map_zero])).smul_right l).add_right (h_step_10532 v)).mul_right (aux_sym_9789 v (h v p).1)
  have c2 : Commute E ((l • r (y - y') + ζ) * E) :=
    (((aux_sym_9789 _ (by rw [mulVec_sub, f, f'])).symm.smul_right l).add_right h_step_6212).mul_right (.refl E)
  have e1 : (l • r y + ζ) * E - (l • r (y - y') + ζ) * E = l • (r y' * E) := by
    rw [← sub_mul, add_sub_add_right_eq_sub, ← smul_sub, ← map_sub, sub_sub_cancel, smul_mul_assoc]
  refine (trace_eq_lem_6 (eq_add_of_sub_eq e1 ▸ (((k _ c1).1.mul_left c2).smul_left l).add_left (.refl _)) j fun i => by
    rw [e1, smul_mul_assoc, mul_assoc, trace_smul, (k _ fun v p => (aux_sym_9789 v (h v p).1).mul_right ((c1 v p).pow_right i)).2, smul_zero]).imp
    fun q e => ?_
  rw [← e, e1, smul_mul_assoc, mul_assoc _ E, ← mul_assoc E, (((aux_sym_9789 y f).symm.smul_right l).add_right h_step_6212).eq, mul_assoc _ E, aux_sym_2758, add_mul, mul_add,
    trace_smul, trace_add, (k _ fun v p => (h_step_10532 v).mul_right (aux_sym_9789 v (h v p).1)).2, add_zero, smul_mul_assoc, mul_smul_comm, trace_smul,
    smul_smul, pow_two, mul_assoc (r y'), smul_eq_mul]
variable (p : Pair D m ρ ψ a z t e)
include p
theorem aux_eq_lem_16322 (x y : aux_sym_3583 D.n R) : aux_sym_4399 R ρ (ad D.L R x *ᵥ y) = aux_sym_4399 R ρ x * aux_sym_4399 R ρ y - aux_sym_4399 R ρ y * aux_sym_4399 R ρ x := aux_sym_4242 _ (fun i j => by
  simpa only [aux_eq_lem_2684, map_sub, map_mul, map_sum, Int.cast_smul_eq_zsmul, map_zsmul] using congrArg (aux_sym_7115 R) (p.lie i j).1) x y
omit p in
theorem aux_lem_32393 {x : aux_sym_5046 m ℚ} (h : xᵀ * ψ + ψ * x = 0) : (aux_sym_3042 R x)ᵀ * aux_sym_3042 R ψ = -(aux_sym_3042 R ψ * aux_sym_3042 R x) := eq_neg_of_add_eq_zero_left (by
  have := congrArg (aux_sym_7115 R) h
  rwa [map_add, map_mul, map_mul, map_zero] at this)
theorem aux_eq_lem_13897 (x : aux_sym_3583 D.n R) : (aux_sym_4399 R ρ x)ᵀ * aux_sym_3042 R ψ = -(aux_sym_3042 R ψ * aux_sym_4399 R ρ x) := by
  simp only [sum_eq_lem_270, transpose_sum, transpose_smul, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← sum_neg_distrib, ← smul_neg,
    fun k => aux_lem_32393 (R := R) (p.lie k k).2.1]
theorem aux_lem_6556 (x : aux_sym_3583 D.n R) : Commute (aux_sym_4399 R ρ x) (aux_sym_3042 R a) := sum_eq_lem_270 ρ x ▸ Commute.sum_left _ _ _ fun k _ => Commute.smul_left
  (Commute.map (p.lie k k).2.2.symm (aux_sym_7115 R)) _
theorem hat : ∃ ω ∈ auxDef_2239 D, (aux_sym_3042 R ω, aux_sym_3042 R a * aux_sym_3042 R a) ∈ aux_decl_381 R ρ ∧ ∀ X ∈ aux_decl_138 D.L R, ∃ Y ∈ Algebra.adjoin R {aux_sym_3042 R a * aux_sym_3042 R a}, (X, Y) ∈ aux_decl_381 R ρ := by
  obtain ⟨ω, c, h, k⟩ := p.cm.2.2.2.2.2.2
  have : (aux_sym_3042 R ω, aux_sym_3042 R a * aux_sym_3042 R a) ∈ aux_decl_381 R ρ := fun u => by
    rw [sum_eq_of_matrix_lem_29, sum_eq_lem_270, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_smul_comm, ← eq_of_matrix_lem_643, ← eq_of_matrix_lem_643, ← h, sum_eq_lem_269]; rfl
  refine ⟨ω, c, this, fun X m => ?_⟩
  obtain ⟨P, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ (mem_of_matrix_submodule_lem_18 (Algebra.adjoin R {aux_sym_3042 R ω}).toSubmodule fun φ => aux_mem_lem_554 (k (mem_of_linear_map_lem_8 φ m)))
  exact ⟨_, Polynomial.aeval_mem_adjoin_singleton _ _, aeval_mem_of_poly_subalgebra_lem this P⟩
theorem aux_iff_lem_1914 (i) (u : aux_sym_3583 D.n R) : aux_sym_3042 R (t i) *ᵥ u = u ↔ Commute (aux_sym_4399 R ρ u) (aux_sym_3042 R (e i)) :=
  have k := (p.inv i).2.2.2.2.2.2
  ⟨fun h => aux_sym_6495 (W := LinearMap.eqLocus (LinearMap.mulRight R (aux_sym_3042 R (e i)) ∘ₗ aux_sym_4399 R ρ) (LinearMap.mulLeft R (aux_sym_3042 R (e i)) ∘ₗ aux_sym_4399 R ρ)) fun φ =>
    (sum_eq_lem_269 (R := R) ρ (φ ∘ u) ▸ Commute.map ((k (φ ∘ u)).1 (by rw [← eq_of_matrix_linear_map_lem_12, h])) (aux_sym_7115 R) : Commute (aux_sym_4399 R ρ _) _),
  fun h => aux_sym_6495 (W := LinearMap.eqLocus (aux_sym_3042 R (t i)).mulVecLin .id) fun φ => (aux_sym_2247 _ _).trans (congrArg (aux_sym_10744 R) ((k (φ ∘ u)).2
    (sum_eq_of_linear_map_lem_6 ρ φ u ▸ aux_eq_lem_10434 φ h)))⟩
theorem trace_lt_lem_5 (hy : y ∈ D.X) (f : ∀ i, aux_sym_816 (t i) y = y) : ∃ q : ℚ, 0 < q ∧ ∀ i, ∀ v ∈ D.pp y, aux_sym_816 (t i) v = v →
    (aux_sym_248 ρ v ^ 2 * aux_sym_1372 (e i)).trace = q * (v ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v) := by
  by_cases o : ∀ i, ∀ v ∈ D.pp y, aux_sym_816 (t i) v = v → v = 0
  · exact ⟨1, one_pos, fun i v a b => by simp [o i v a b, aux_sym_248]⟩
  push Not at o
  obtain ⟨i, v₀, a0, aux_sym_3389, c0⟩ := o
  obtain ⟨q, q0, h⟩ := p.prop
  suffices ∃ q' : ℚ, q = q' by obtain ⟨q, rfl⟩ := this; exact ⟨q, Rat.cast_pos.1 q0, fun i => h i y hy (f i)⟩
  replace h : ∀ v ∈ D.pp y, aux_sym_1372 (t i) *ᵥ v = v → (aux_sym_4399 ℝ ρ v ^ 2 * aux_sym_1372 (e i)).trace = q * (v ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v) := h i y hy (f i)
  let 𝔭 := D.pp y ⊓ LinearMap.eqLocus (aux_sym_1372 (t i)).mulVecLin .id
  have hT : aux_sym_10576 D.L (aux_sym_1372 (t i)) := aux_eq_lem_6556 (p.inv i).1.2.2
  have hθ := aux_lem_19859 (aux_sym_10142 hy).1
  have aux_sym_10730 : aux_sym_1372 (t i) *ᵥ y = y := f i
  have s : ∀ c, aux_sym_2332 D.L y *ᵥ c = c → aux_sym_1372 (t i) *ᵥ c = c → ∀ v ∈ 𝔭, ad D.L ℝ v *ᵥ c ∈ 𝔭 := fun c a b v m =>
    ⟨(aux_iff_lem_1288 hy).2 ((hθ.aux_sym_1028 _ _).trans (by rw [a, (aux_iff_lem_1288 hy).1 m.1, aux_eq_lem_14178, neg_mulVec])), (hT.aux_sym_1028 _ _).trans (by rw [b, show _ *ᵥ v = v from m.2]; rfl)⟩
  have aux_sym_9789 := fun x => (aux_iff_lem_1914 (R := ℝ) p i x).1
  have k : ∀ x ∈ Submodule.span ℝ (Set.image2 (ad D.L ℝ · *ᵥ ·) (𝔭 : Set _) 𝔭), aux_sym_2332 D.L y *ᵥ x = x ∧ aux_sym_1372 (t i) *ᵥ x = x ∧
      (aux_sym_4399 ℝ ρ x * aux_sym_4399 ℝ ρ y * aux_sym_1372 (e i)).trace = q * (x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ y) := fun x m => by
    induction m using Submodule.span_induction with
    | mem x m =>
      obtain ⟨v, a, w, b, rfl⟩ := m
      refine ⟨(hθ.aux_sym_1028 _ _).trans (by rw [(aux_iff_lem_1288 hy).1 a.1, (aux_iff_lem_1288 hy).1 b.1, aux_eq_lem_14178, neg_mulVec, mulVec_neg, neg_neg]),
        (hT.aux_sym_1028 _ _).trans (by rw [show _ *ᵥ v = v from a.2, show _ *ᵥ w = w from b.2]), ?_⟩
      have c := s y aux_eq_lem_13542 aux_sym_10730 v a
      have aux_sym_4960 : ∀ X, (aux_sym_4399 ℝ ρ v * X * aux_sym_1372 (e i)).trace = (X * aux_sym_4399 ℝ ρ v * aux_sym_1372 (e i)).trace := fun X => by
        rw [mul_assoc, trace_mul_comm, mul_assoc, mul_assoc]; exact congrArg (fun Y => (X * Y).trace) (aux_sym_9789 v a.2).symm
      have s2 : (aux_sym_4399 ℝ ρ (ad D.L ℝ v *ᵥ y) * aux_sym_4399 ℝ ρ w * aux_sym_1372 (e i)).trace = (aux_sym_4399 ℝ ρ w * aux_sym_4399 ℝ ρ (ad D.L ℝ v *ᵥ y) * aux_sym_1372 (e i)).trace := by
        rw [mul_assoc, trace_mul_comm, mul_assoc, mul_assoc]; exact congrArg (fun Y => (aux_sym_4399 ℝ ρ w * Y).trace) (aux_sym_9789 _ c.2).symm
      have h1 := h _ (add_mem b c).1 (add_mem b c).2
      have h2 := h _ b.1 b.2
      have h3 := h _ c.1 c.2
      have h4 := congrArg (fun Y => (aux_sym_4399 ℝ ρ w * Y * aux_sym_1372 (e i)).trace) (aux_eq_lem_16322 p v y)
      have := aux_sym_4960 (aux_sym_4399 ℝ ρ w * aux_sym_4399 ℝ ρ y)
      simp only [map_add, pow_two, add_mul, mul_add, trace_add, mulVec_add, add_dotProduct, dotProduct_add, s2, aux_eq_lem_3627 _ w, mul_sub,
        sub_mul, trace_sub, ← mul_assoc] at h1 h2 h3 h4 this
      rw [aux_eq_lem_8861, aux_eq_lem_16322 p, sub_mul, sub_mul, trace_sub]
      linear_combination this - (h1 - h2 - h3) / 2 + h4
    | zero => simp
    | add x y _ _ u v => simp only [map_add, add_mul, mul_add, trace_add, mulVec_add, add_dotProduct, u, v, and_self]
    | smul c x _ u => simp only [map_smul, smul_mul_assoc, trace_smul, mulVec_smul, smul_dotProduct, u, mul_smul_comm, and_self]
  obtain ⟨y', m, o⟩ := proj (aux_sym_122.aux_lem_24295 hy) (Submodule.span ℝ (Set.image2 (ad D.L ℝ · *ᵥ ·) (𝔭 : Set _) 𝔭)) y
  replace o : ∀ x ∈ _, (y - y') ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x = 0 := fun x m => neg_eq_zero.1 ((k x m).1 ▸ aux_sym_122.aux_lem_31129 _ x ▸ o x m)
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := k y' m
  have c : ∀ v ∈ 𝔭, aux_sym_1372 (t i) *ᵥ v = v ∧ ad D.L ℝ v *ᵥ (y - y') = 0 := fun v a => ⟨a.2, by_contra fun n => by
    have b := s (y - y') (by rw [mulVec_sub, aux_eq_lem_13542, aux_sym_5336]) (by rw [mulVec_sub, aux_sym_10730, aux_sym_5555]) v a
    have := (aux_sym_122.aux_lem_24295 hy).dotProduct_mulVec_pos n
    rw [star_trivial, aux_eq_lem_9650 ((aux_iff_lem_1288 hy).1 b.1), aux_eq_lem_8861, o _ (Submodule.subset_span ⟨_, a, _, b, rfl⟩), neg_zero] at this
    exact this.false⟩
  have aux_sym_10896 := Commute.map (p.inv i).2.2.2.2.2.1.symm aux_sym_8297
  have aux_sym_2758 : aux_sym_1372 (e i) * aux_sym_1372 (e i) = aux_sym_1372 (e i) := (map_mul aux_sym_8297 _ _).symm.trans (congrArg aux_sym_8297 (p.inv i).2.2.2.1)
  obtain ⟨aux_sym_1323, e1⟩ := aux_lem_22192 (aux_eq_lem_16322 p) 2 aux_sym_2758 aux_sym_9789 (fun x => aux_sym_6257 (aux_lem_6556 p x) p.cm.2.2.2.2.2.1) (aux_sym_6257 aux_sym_10896 p.cm.2.2.2.2.2.1) (by
    have : Commute (aux_sym_3313 ρ z y) (aux_sym_1372 (e i)) := (aux_lem_18619 p aux_sym_10896 (aux_sym_9789 y aux_sym_10730).symm).symm
    exact (this.mul_pow 3).trans (by
      rw [IsIdempotentElem.pow_succ_eq 2 aux_sym_2758, pow_succ', mul_assoc, show aux_sym_3313 ρ z y ^ 2 * _ = _ from (p.two i y hy (f i)).1, mul_neg]; rfl)) m aux_sym_10730 aux_sym_5555 c
  obtain ⟨aux_sym_1492, e2⟩ := aux_lem_22192 (r := aux_sym_5248 D.L ℝ) aux_eq_lem_5927 1 (mul_one 1) (fun _ _ => .one_right _) (fun _ => .zero_right _) (.zero_right _)
    (by simpa [← aux_eq_lem_15803] using (aux_sym_10142 hy).1) m aux_sym_10730 aux_sym_5555 c
  rw [one_pow, one_mul, mul_one, ← aux_eq_lem_15803, ← aux_eq_lem_15803, ← trace_eq_lem_82] at e2
  refine ⟨aux_sym_1323 / 4 / aux_sym_1492, ?_⟩
  push_cast
  rw [← e1, aux_sym_3657, e2, eq_div_iff fun n => c0 ?_]
  · ring
  have : y' = 0 := by_contra fun n' => by
    have := (aux_sym_122.aux_lem_24295 hy).dotProduct_mulVec_pos n'
    rw [star_trivial, aux_sym_122.aux_lem_31129, aux_sym_5336, ← sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (o _ m)), aux_eq_lem_3627, e2, n, neg_zero] at this
    exact this.false
  have b := (c v₀ ⟨a0, aux_sym_3389⟩).2
  rw [this, sub_zero] at b
  exact neg_eq_zero.1 ((aux_eq_lem_12914 hy a0).symm.trans (by rw [aux_eq_lem_10312 y v₀, b, neg_zero, mulVec_zero]))
variable (k : AuxNs11 ρ ψ z y)
include k
theorem aux_sym_191 (a0 : a ≠ 0) {P : aux_sym_5046 m ℝ} {c : ℝ} (h : aux_sym_1372 a * aux_sym_1372 a * P = c • P) (n : P ≠ 0) : c < 0 := by
  obtain ⟨v, aux_sym_6589⟩ := not_forall.1 (mt ext_iff_mulVec.2 n)
  rw [zero_mulVec] at aux_sym_6589
  have k : (aux_sym_1372 ψ * aux_sym_10634 ρ z y).PosDef := k
  have h1 := k.dotProduct_mulVec_pos (x := aux_sym_1372 a *ᵥ P *ᵥ v) fun e => aux_sym_6589 (mulVec_injective_of_isUnit
    ((aux_sym_4696 p.cm.2.2.2.1 (Algebra.self_mem_adjoin_singleton _ _) a0).map aux_sym_8297) (e.trans (mulVec_zero _).symm))
  rw [star_trivial, ← vecMul_transpose (aux_sym_1372 a) (P *ᵥ v), ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec _ _ᵀ, ← mul_assoc, aux_eq_lem_3069 p, neg_mul,
    mul_assoc, (aux_lem_6290 p (.refl _) (aux_lem_7826 p y).symm).eq, neg_mulVec, ← mul_assoc, ← mulVec_mulVec _ _ (aux_sym_1372 a), mulVec_mulVec _ (aux_sym_1372 a),
    mulVec_mulVec v, h, smul_mulVec, mulVec_smul, dotProduct_neg, dotProduct_smul, neg_pos] at h1
  exact neg_of_mul_neg_left h1 (k.dotProduct_mulVec_pos aux_sym_6589).le
theorem aux_decl_558 (s : ∀ c : aux_sym_5046 m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a}) (aux_sym_3129 : D.y₀ ≠ 0) :
    ∃ B : Fin D.n → aux_sym_5046 m ℚ, ∑ k, ρ k * B k = 1 := by
  let Φ : (Fin D.n → aux_sym_3583 m ℚ) →ₗ[ℚ] aux_sym_3583 m ℚ := ∑ k, (ρ k).mulVecLin ∘ₗ .proj k
  have hΦ : ∀ v, Φ v = ∑ k, ρ k *ᵥ v k := fun v => LinearMap.sum_apply _ _ _
  have h1 : ∀ i v, ρ i *ᵥ v ∈ LinearMap.range Φ := fun i v => ⟨Pi.single i v, by simp [hΦ, Pi.single_apply, apply_ite (mulVec _)]⟩
  rcases aux_sym_6381 p k s (LinearMap.range Φ) (by
    rintro _ ⟨v, rfl⟩
    rw [hΦ, mulVec_sum]
    exact sum_mem fun i _ => by rw [mulVec_mulVec, (p.lie i i).2.2, ← mulVec_mulVec]; exact h1 _ _) fun i v _ => h1 i v with h | h
  · have r : ∀ i, ρ i = 0 := fun i => ext_iff_mulVec.2 fun v => (h.le (h1 i v)).trans (zero_mulVec _).symm
    have f : ∀ u, aux_sym_816 (t 0) u = u := fun u => (aux_iff_lem_1914 p 0 u).2 (by simp [sum_eq_lem_270, r, matrix_eq_zero_lem_18])
    obtain ⟨q, q0, h⟩ := p.prop
    refine (aux_sym_3129 (aux_eq_zero_lem_300 D.mem (ext_iff_mulVec.2 fun w => (zero_mulVec w).symm ▸ by_contra fun n => ?_))).elim
    have := h 0 _ aux_sym_2962.AuxNs4467.aux_mem_lem_1004 (f _) _ ⟨w, rfl⟩ (f _)
    exact (mul_pos q0 ((aux_sym_122.aux_lem_24295 aux_sym_2962.AuxNs4467.aux_mem_lem_1004).dotProduct_mulVec_pos n)).ne' ((congrArg _ (aux_eq_lem_9650 (aux_lem_13238 D.mem w) _)).trans
      (this.symm.trans (by simp [r, aux_sym_1372])))
  choose v aux_sym_6589 using fun j => h.ge (Submodule.mem_top (x := Pi.single j 1))
  exact ⟨fun k => of fun i j => v j k i, Matrix.ext fun i j => by
    simpa [hΦ, Matrix.sum_apply, one_apply, Pi.single_apply, mul_apply, mulVec, dotProduct] using congrFun (aux_sym_6589 j) i⟩

end aux_sym_6671.aux_sym_6529.AuxNs502
