import Proofs.Padic.PadicPolyMatrix4
import Proofs.Matrix.MatrixDetTrace40

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E.AuxNs4262
open Matrix Filter Topology IsUltrametricDist aux_sym_6671.L
open aux_sym_6671.R (aux_sym_1872 aux_iff_lem_423)
open aux_sym_9078 (matrixDef_73 aux_sym_7418)
open scoped Kronecker
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ}

section
variable {R R' : Type} [CommRing R] [CommRing R'] {S : Subring R} {ι κ μ : Type}
variable (S) in
def AuxStruct101 (A : Matrix ι κ R) : Prop := ∀ i j, A i j ∈ S
theorem AuxStruct101.mul [Fintype κ] {A : Matrix ι κ R} {B : Matrix κ μ R} (h : AuxStruct101 S A) (h' : AuxStruct101 S B) : AuxStruct101 S (A * B) := fun i j =>
  S.sum_mem fun k _ => S.mul_mem (h i k) (h' k j)
theorem AuxStruct101.aux_sym_79 {A : Matrix ι κ R} (h : AuxStruct101 S A) : AuxStruct101 S Aᵀ := fun i j => h j i
theorem AuxStruct101.smul {A : Matrix ι κ R} (h : AuxStruct101 S A) {c : R} (m : c ∈ S) : AuxStruct101 S (c • A) := fun i j => S.mul_mem m (h i j)
theorem AuxStruct101.int (A : Matrix ι κ ℤ) : AuxStruct101 S (A.map (Int.cast : ℤ → R)) := fun _ _ => intCast_mem S _
variable (R) in
abbrev aux_sym_364 : aux_sym_5046 n ℤ →+* aux_sym_5046 n R := (Int.castRingHom R).mapMatrix
theorem aux_lem_22779 (d : ℤ) (A : aux_sym_5046 n ℤ) : aux_sym_364 R (d • A) = (d : R) • aux_sym_364 R A :=
  (map_zsmul _ d A).trans (Int.cast_smul_eq_zsmul R d _).symm
variable (L) in
def aux_sym_10990 (T : aux_sym_3583 n ℤ) (e e' : aux_sym_5046 n R) : (Fin n × Fin n × Fin n) ⊕ Fin n → R :=
  Sum.elim (fun p => (e' * aux_sym_1872 L R * (e ⊗ₖ e)) p.1 p.2) (e' *ᵥ fun i => (T i : R))
variable {T : aux_sym_3583 n ℤ} {e e' g g' : aux_sym_5046 n R}
theorem aux_mem_lem_2282 (h : AuxStruct101 S e) (h' : AuxStruct101 S e') (p) : aux_sym_10990 L T e e' p ∈ S := by
  rcases p with p | p
  · exact ((h'.mul (B := aux_sym_1872 L R) fun _ _ => intCast_mem S _).mul (B := e ⊗ₖ e) fun _ _ => S.mul_mem (h _ _) (h _ _)) _ _
  · show ∑ k, e' p k * (T k : R) ∈ S
    exact S.sum_mem fun k _ => S.mul_mem (h' p k) (intCast_mem S _)
theorem eq_of_ring_hom_lem_105 (f : R →+* R') (p) : f (aux_sym_10990 L T e e' p) = aux_sym_10990 L T (f.mapMatrix e) (f.mapMatrix e') p := by
  rcases p with p | p <;> simp [aux_sym_10990, mul_apply, aux_sym_1872, mulVec, dotProduct]
theorem aux_eq_lem_8490 (a : aux_sym_10576 L g) (i : g' * g = 1) (t : (g *ᵥ fun i => (T i : R)) = fun i => (T i : R)) :
    aux_sym_10990 L T (g * e) (e' * g') = aux_sym_10990 L T e e' := by
  have t' : (g' *ᵥ fun i => (T i : R)) = fun i => (T i : R) := by
    conv_lhs => rw [← t, mulVec_mulVec, i, one_mulVec]
  rw [aux_sym_10990, aux_sym_10990, mul_kronecker_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (e' * g'), ← aux_iff_lem_423.1 a, ← Matrix.mul_assoc,
    Matrix.mul_assoc e' g', i, Matrix.mul_one, ← mulVec_mulVec, t']
theorem aux_eq_lem_10277 (i : e * e' = 1) (i' : g * g' = 1) (h : aux_sym_10990 L T e e' = aux_sym_10990 L T g g') :
    aux_sym_10576 L (g * e') ∧ ((g * e') *ᵥ fun i => (T i : R)) = fun i => (T i : R) := by
  have h1 : e' * aux_sym_1872 L R * (e ⊗ₖ e) = g' * aux_sym_1872 L R * (g ⊗ₖ g) := Matrix.ext fun p q => congrFun h (.inl (p, q))
  have h2 : (e' *ᵥ fun i => (T i : R)) = g' *ᵥ fun i => (T i : R) := funext fun p => congrFun h (.inr p)
  refine ⟨aux_iff_lem_423.2 ?_, by rw [← mulVec_mulVec, h2, mulVec_mulVec, i', one_mulVec]⟩
  have h3 := congrArg (fun X => g * (X * (e' ⊗ₖ e'))) h1
  simp only [Matrix.mul_assoc, ← mul_kronecker_mul, i, one_kronecker_one, Matrix.mul_one] at h3
  rw [Matrix.mul_assoc, h3, ← Matrix.mul_assoc, i', Matrix.one_mul]
theorem of_ring_hom_lem_115 (f : R →+* R') (h : aux_sym_10576 L g) : aux_sym_10576 L (f.mapMatrix g) := aux_iff_lem_423.2 (by
  ext k p; simpa [mul_apply, aux_sym_1872] using congrArg f (congrFun (congrFun (aux_iff_lem_423.1 h) k) p))
theorem aux_lem_987 (h : aux_sym_10576 L g) (k : ℕ) : aux_sym_10576 L (g ^ k) := by
  induction k with
  | zero => intro x; simp
  | succ k ih => rw [pow_succ]; exact ih.mul h
theorem aux_sym_8818 {x : aux_sym_3583 n R} (h : g *ᵥ x = x) (k : ℕ) : g ^ k *ᵥ x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, ih]
theorem inv_pow' {Q : aux_sym_5046 n R} (h : gᵀ * Q * g = Q) (k : ℕ) : (g ^ k)ᵀ * Q * g ^ k = Q := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, transpose_mul, ← mul_assoc, mul_assoc gᵀ, mul_assoc gᵀ, ih, h]
end

theorem aux_sym_6672 (X : aux_sym_5046 n ℤ) {d : ℤ} (h : d ≠ 0) : ∃ E P P' R S : aux_sym_5046 n ℤ, E = X * P + d • P' ∧ X = E * R ∧ d • 1 = E * S := by
  obtain ⟨N, hN⟩ : ∃ N : Submodule ℤ (aux_sym_3583 n ℤ), ∀ x, x ∈ N ↔ ∃ a b, x = X *ᵥ a + d • b :=
    ⟨LinearMap.range (X.mulVecLin.coprod (d • LinearMap.id)), fun x =>
      ⟨fun ⟨p, e⟩ => ⟨p.1, p.2, e.symm.trans (by simp)⟩, fun ⟨a, b, e⟩ => ⟨(a, b), by simp [e]⟩⟩⟩
  have r : Module.finrank ℤ N = n := by
    refine le_antisymm (N.finrank_le.trans_eq (by simp)) (le_of_eq_of_le (by simp) (LinearMap.finrank_le_finrank_of_injective
      (f := (d • (LinearMap.id : aux_sym_3583 n ℤ →ₗ[ℤ] aux_sym_3583 n ℤ)).codRestrict N fun x => (hN _).2 ⟨0, x, by simp⟩) fun x y e => ?_))
    exact smul_right_injective _ h (congrArg Subtype.val e)
  let b := Module.finBasisOfFinrankEq ℤ N r
  have k : ∀ Y : aux_sym_5046 n ℤ, (∀ j, (fun i => Y i j) ∈ N) → ∃ R, Y = (of fun i j => (b j).1 i) * R := fun Y m =>
    ⟨of fun i j => b.repr ⟨_, m j⟩ i, Matrix.ext fun i j => by
      have := congrArg (LinearMap.proj i ∘ₗ N.subtype) (b.sum_repr ⟨_, m j⟩)
      rw [map_sum] at this
      exact this.symm.trans (Finset.sum_congr rfl fun k _ => mul_comm (b.repr ⟨_, m j⟩ k) ((b k).1 i))⟩
  obtain ⟨R, hR⟩ := k X fun j => (hN _).2 ⟨Pi.single j 1, 0, by ext i; simp⟩
  obtain ⟨S, hS⟩ := k (d • 1) fun j => (hN _).2 ⟨0, Pi.single j 1, by ext i; simp [one_apply, Pi.single_apply]⟩
  choose p p' hp using fun j => (hN _).1 (b j).2
  exact ⟨_, of fun i j => p j i, of fun i j => p' j i, R, S, Matrix.ext fun i j => congrFun (hp j) i, hR, hS⟩

variable (l) in
def aux_sym_5249 : Subring ℚ where
  carrier := {x | ∃ (j : ℕ) (z : ℤ), (l : ℚ) ^ j * x = z}
  mul_mem' := by
    rintro a b ⟨j, z, e⟩ ⟨j', z', e'⟩
    exact ⟨j + j', z * z', by push_cast; rw [← e, ← e']; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro a b ⟨j, z, e⟩ ⟨j', z', e'⟩
    exact ⟨j + j', l ^ j' * z + l ^ j * z', by push_cast; rw [← e, ← e']; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro a ⟨j, z, e⟩
    exact ⟨j, -z, by push_cast; rw [← e]; ring⟩

def AuxStruct50 : Subring (ℕ → ℚ) where
  carrier := {f | ∃ C : ℝ, ∀ k, |(f k : ℝ)| ≤ C}
  mul_mem' := by
    rintro a b ⟨C, e⟩ ⟨C', e'⟩
    exact ⟨C * C', fun k => by
      rw [Pi.mul_apply, Rat.cast_mul, abs_mul]; exact mul_le_mul (e k) (e' k) (abs_nonneg _) ((abs_nonneg _).trans (e k))⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro a b ⟨C, e⟩ ⟨C', e'⟩
    exact ⟨C + C', fun k => by rw [Pi.add_apply, Rat.cast_add]; exact (abs_add_le _ _).trans (add_le_add (e k) (e' k))⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro a ⟨C, e⟩
    exact ⟨C, by simpa using e⟩

abbrev aux_decl_38 (K : Type) [Field K] [CharZero K] : aux_sym_5046 n ℚ →+* aux_sym_5046 n K := (Rat.castHom K).mapMatrix
section
variable {K : Type} [Field K] [CharZero K]
theorem aux_eq_lem_12512 (A : aux_sym_5046 n ℤ) : aux_decl_38 K (aux_sym_364 ℚ A) = aux_sym_364 K A := by ext i j; simp
theorem aux_eq_lem_5473 (c : ℚ) (A : aux_sym_5046 n ℚ) : aux_decl_38 K (c • A) = (c : K) • aux_decl_38 K A := by ext i j; simp
theorem aux_eq_lem_11507 (A : aux_sym_5046 n ℚ) : aux_decl_38 K Aᵀ = (aux_decl_38 K A)ᵀ := rfl
end

theorem aux_sym_4440 {G H : aux_sym_5046 n ℝ} {c d : ℝ} {χ : Fin n → ℝ} (hc : 0 < c) (w : aux_sym_7418 c G χ) (d0 : d ≠ 0) (e : G * H = d • 1)
    (h1 : ∀ i, G i i ≠ 0 → 1 ≤ |G i i|) (h2 : ∀ i, H i i ≠ 0 → 1 ≤ |H i i|) (i : Fin n) :
    c ≤ χ i ∧ c * (c * G i i) ≤ |d| := by
  obtain ⟨-, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := w
  have k : ∀ (m : Fin n → ℝ) j, c * (χ j * m j ^ 2) ≤ m ⬝ᵥ G *ᵥ m := fun m j => le_trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => χ j * m j ^ 2) (fun j _ => mul_nonneg (aux_sym_3055 j).le (sq_nonneg _)) (Finset.mem_univ j))
    hc.le) (aux_sym_9490 m)
  have a1 : c * χ i ≤ G i i := by simpa using k (Pi.single i 1) i
  have a2 := h1 i ((mul_pos hc (aux_sym_3055 i)).trans_le a1).ne'
  have a3 := aux_sym_2416 i i
  have aux_sym_8407 : (G *ᵥ fun j => H j i) = fun j => (d • (1 : aux_sym_5046 n ℝ)) j i := funext fun j => congrFun (congrFun e j) i
  have aux_sym_6691 : ∀ j, c * (χ j * H j i ^ 2) ≤ H i i * d := fun j => by
    have := k (fun j => H j i) j
    rw [aux_sym_8407] at this
    simpa [dotProduct, one_apply] using this
  have aux_sym_5404 : H i i ≠ 0 := fun z => d0 (by
    have : (fun j => H j i) = 0 := funext fun j => by
      have := aux_sym_6691 j
      rw [z, zero_mul, ← mul_assoc] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (nonpos_of_mul_nonpos_right this (mul_pos hc (aux_sym_3055 j))) (sq_nonneg _))
    rw [this, mulVec_zero] at aux_sym_8407
    simpa using (congrFun aux_sym_8407 i).symm)
  have aux_sym_9087 := h2 i aux_sym_5404
  have aux_sym_7089 : c * χ i * |H i i| ^ 2 ≤ |d| * |H i i| ^ 2 := by
    have := (aux_sym_6691 i).trans (le_abs_self _)
    rw [abs_mul, ← sq_abs] at this
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_9087 (mul_nonneg (abs_nonneg d) (abs_nonneg (H i i)))]
  have aux_sym_4226 := le_of_mul_le_mul_right aux_sym_7089 (by positivity)
  refine ⟨by nlinarith, le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ a3) hc.le) aux_sym_4226⟩
  exact mul_le_mul_of_nonneg_left (le_abs_self _) hc.le

variable [Fact l.Prime]

theorem eq_of_norm_lem_14 {x : ℚ} (h : x ∈ aux_sym_5249 l) (d : ‖(x : ℚ_[l])‖ ≤ 1) : ∃ z : ℤ, x = z := by
  obtain ⟨j, z, e⟩ := h
  have e1 : (z : ℚ_[l]) = (l : ℚ_[l]) ^ j * x := by exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[l]) e.symm
  obtain ⟨w, rfl⟩ := aux_sym_3308 (l := l) (z := z) (j := j) (by
    rw [e1, norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) d)
  refine ⟨w, mul_left_cancel₀ (pow_ne_zero j (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) ?_⟩
  rw [e]; push_cast; rfl

theorem padic_norm_iff_lem_2 {A : aux_sym_5046 n ℚ_[l]} : ‖A‖ ≤ 1 ↔ AuxStruct101 (PadicInt.subring l) A := aux_sym_10707 zero_le_one
theorem nz (A : aux_sym_5046 n ℤ) : ‖aux_sym_364 ℚ_[l] A‖ ≤ 1 := padic_norm_iff_lem_2.2 (AuxStruct101.int A)
theorem aux_sym_95 {A : aux_sym_5046 n ℚ} (h : AuxStruct101 (aux_sym_5249 l) A) (d : ‖aux_decl_38 ℚ_[l] A‖ ≤ 1) (i : Fin n) (z : aux_decl_38 ℝ A i i ≠ 0) : 1 ≤ |aux_decl_38 ℝ A i i| := by
  obtain ⟨w, e⟩ := eq_of_norm_lem_14 (h i i) (padic_norm_iff_lem_2.1 d i i)
  have : aux_decl_38 ℝ A i i = w := by simp [e]
  rw [this] at z ⊢
  exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 z)

structure aux_sym_2504 (g g' : aux_sym_5046 n ℚ_[l]) (e e' : aux_sym_5046 n ℚ) : Prop where
  inv : e * e' = 1
  s : AuxStruct101 (aux_sym_5249 l) e
  s' : AuxStruct101 (aux_sym_5249 l) e'
  b : ‖g' * aux_decl_38 ℚ_[l] e‖ ≤ 1
  b' : ‖aux_decl_38 ℚ_[l] e' * g‖ ≤ 1

theorem aux_sym_5846 {g g' : aux_sym_5046 n ℚ_[l]} (i : g' * g = 1) : ∃ e e', aux_sym_2504 g g' e e' := by
  obtain ⟨m, h1, h2⟩ := ((aux_decl_442 (l := l) ‖g‖ one_pos).and (aux_decl_442 (l := l) ‖g'‖ one_pos)).exists
  rw [← norm_pow, ← norm_smul] at h1 h2
  obtain ⟨t, ht⟩ : ∃ t : ℚ_[l], t = (l : ℚ_[l]) ^ m := ⟨_, rfl⟩
  have t0 : t ≠ 0 := ht ▸ pow_ne_zero m aux_sym_7933
  have q0 : (l : ℚ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have aux_sym_5862 : 0 < ‖t * t‖ := norm_pos_iff.2 (mul_ne_zero t0 t0)
  rw [← ht] at h1 h2
  have ap : ∀ i j, ∃ z : ℤ, ‖(z : ℚ_[l]) - (t • g) i j‖ ≤ ‖t * t‖ := fun i j => by
    obtain ⟨z, hz⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨_, padic_norm_iff_lem_2.1 h1.le i j⟩ : ℤ_[l]) aux_sym_5862
    refine ⟨z, ?_⟩
    have hz' : dist ((t • g) i j) ((z : ℤ_[l]) : ℚ_[l]) < ‖t * t‖ := hz
    rw [dist_comm, dist_eq_norm, PadicInt.coe_intCast] at hz'
    exact hz'.le
  choose X hX using ap
  obtain ⟨E, P, P', R, S, e1, e2, aux_sym_7858⟩ := aux_sym_6672 (of X) (d := l ^ m * l ^ m) (by exact_mod_cast mul_ne_zero q0 q0)
  obtain ⟨Y, aux_sym_2778, y2⟩ : ∃ Y : aux_sym_5046 n ℚ_[l], ‖Y‖ ≤ 1 ∧ aux_sym_364 ℚ_[l] (of X) = t • g + (t * t) • Y :=
    ⟨(t * t)⁻¹ • (aux_sym_364 ℚ_[l] (of X) - t • g), by
      rw [norm_smul, norm_inv, inv_mul_le_iff₀ aux_sym_5862, mul_one]
      exact (aux_sym_10707 aux_sym_5862.le).2 hX, by rw [smul_inv_smul₀ (mul_ne_zero t0 t0), add_sub_cancel]⟩
  have aux_sym_1850 : (((l : ℚ) ^ m)⁻¹ • aux_sym_364 ℚ E) * (((l : ℚ) ^ m)⁻¹ • aux_sym_364 ℚ S) = 1 := by
    rw [smul_mul_smul_comm, ← map_mul, ← aux_sym_7858, aux_lem_22779, map_one, smul_smul]
    push_cast
    rw [← mul_inv, inv_mul_cancel₀ (mul_ne_zero q0 q0), one_smul]
  have c : ∀ A : aux_sym_5046 n ℤ, aux_decl_38 ℚ_[l] (((l : ℚ) ^ m)⁻¹ • aux_sym_364 ℚ A) = t⁻¹ • aux_sym_364 ℚ_[l] A := fun A => by
    rw [aux_eq_lem_5473, aux_eq_lem_12512, ht]; push_cast; rfl
  have mm : ((l : ℚ) ^ m)⁻¹ ∈ aux_sym_5249 l := ⟨m, 1, by rw [mul_inv_cancel₀ q0, Int.cast_one]⟩
  have aux_sym_795 := congrArg (aux_decl_38 ℚ_[l]) (mul_eq_one_comm.1 aux_sym_1850)
  rw [map_mul, c, c, map_one] at aux_sym_795
  have f1 := congrArg (aux_sym_364 ℚ_[l]) e1
  have f2 := congrArg (aux_sym_364 ℚ_[l]) e2
  rw [map_add, map_mul, aux_lem_22779, y2] at f1
  rw [map_mul, y2] at f2
  push_cast at f1
  rw [← ht] at f1
  refine ⟨_, _, aux_sym_1850, (AuxStruct101.int E).smul mm, (AuxStruct101.int S).smul mm, ?_, ?_⟩
  · have : g' * (t⁻¹ • aux_sym_364 ℚ_[l] E) = aux_sym_364 ℚ_[l] P + (t • g') * (Y * aux_sym_364 ℚ_[l] P + aux_sym_364 ℚ_[l] P') := by
      rw [f1]
      simp only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, i, one_mul,
        inv_mul_cancel₀ t0, one_smul, add_assoc]
    rw [c, this]
    exact (norm_add_le_max _ _).trans (max_le (nz _) ((aux_sym_1545 h2.le _).trans ((norm_add_le_max _ _).trans
      (max_le ((aux_sym_1545 aux_sym_2778 _).trans (nz _)) (nz _)))))
  · have : (t⁻¹ • aux_sym_364 ℚ_[l] S) * g = aux_sym_364 ℚ_[l] R + -(aux_sym_364 ℚ_[l] S * Y) := by
      have aux_sym_2616 := congrArg (fun A => (t⁻¹ • aux_sym_364 ℚ_[l] S) * (t⁻¹ • A)) f2
      simp only [← smul_mul_assoc t⁻¹ (aux_sym_364 ℚ_[l] E), ← mul_assoc, aux_sym_795, one_mul] at aux_sym_2616
      rw [← aux_sym_2616]
      simp only [mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, one_mul, inv_mul_cancel₀ t0,
        mul_inv_cancel₀ t0, one_smul, add_neg_cancel_right]
    rw [c, this]
    exact (norm_add_le_max _ _).trans (max_le (nz _) ((norm_neg _).trans_le ((aux_sym_1545 (nz _) _).trans aux_sym_2778)))

def aux_sym_2206 (n : ℕ) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
  ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), aux_sym_7418 c ((matrixDef_73 P.1)ᵀ * Q * matrixDef_73 P.1) χ

theorem aux_sym_27 (mk : aux_sym_2206 n) {Q : aux_sym_5046 n ℤ} (hQ : (aux_sym_364 ℝ Q).PosDef) : ∃ C : ℝ, ∀ g g' : aux_sym_5046 n ℚ_[l], g' * g = 1 →
    gᵀ * aux_sym_364 ℚ_[l] Q * g = aux_sym_364 ℚ_[l] Q → ∃ e e', aux_sym_2504 g g' e e' ∧ ∀ i j, |(e i j : ℝ)| ≤ C ∧ |(e' i j : ℝ)| ≤ C := by
  obtain ⟨c, hc, H⟩ := mk
  obtain ⟨c₀, h0, H0⟩ := aux_sym_9078.AuxNs6879.sum_le_of_matrix_lem_34 hQ
  have d0 : Q.det ≠ 0 := fun z => hQ.det_pos.ne' (by rw [← RingHom.map_det, z, map_zero])
  have aux_sym_10368 : ∀ (K : Type) [Field K], aux_sym_364 K Q * aux_sym_364 K Q.adjugate = (Q.det : K) • 1 := fun K _ => by
    rw [← map_mul, mul_adjugate, aux_lem_22779, map_one]
  refine ⟨|(Q.det : ℝ)| / (c * c * c₀) + (∑ j, |aux_sym_364 ℝ Q j j|) / (c * c) + 1, fun g g' i q => ?_⟩
  obtain ⟨e, e', F, χ, w⟩ : ∃ e e', aux_sym_2504 g g' e e' ∧ ∃ χ, aux_sym_7418 c ((aux_decl_38 ℝ e)ᵀ * aux_sym_364 ℝ Q * aux_decl_38 ℝ e) χ := by
    obtain ⟨e, e', F⟩ := aux_sym_5846 i
    have aux_sym_1850 : aux_decl_38 ℝ e' * aux_decl_38 ℝ e = 1 := by rw [← map_mul, mul_eq_one_comm.1 F.inv, map_one]
    obtain ⟨P, χ, w⟩ := H ((aux_decl_38 ℝ e)ᵀ * aux_sym_364 ℝ Q * aux_decl_38 ℝ e) (by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.conjTranspose_mul_mul_same (B := aux_decl_38 ℝ e)
        fun x y h => by simpa only [mulVec_mulVec, aux_sym_1850, one_mulVec] using congrArg (aux_decl_38 ℝ e' *ᵥ ·) h)
    refine ⟨e * aux_sym_364 ℚ P.1, aux_sym_364 ℚ P⁻¹.1 * e', ⟨?_, F.s.mul (AuxStruct101.int _), (AuxStruct101.int _).mul F.s', ?_, ?_⟩, χ, ?_⟩
    · rw [mul_assoc, ← mul_assoc (aux_sym_364 ℚ P.1), ← map_mul, P.mul_inv, map_one, one_mul, F.inv]
    · rw [map_mul, ← mul_assoc, aux_eq_lem_12512]; exact (aux_sym_10648 (nz _) _).trans F.b
    · rw [map_mul, mul_assoc, aux_eq_lem_12512]; exact (aux_sym_1545 (nz _) _).trans F.b'
    · rw [map_mul, aux_eq_lem_12512, transpose_mul]
      simp only [mul_assoc] at w ⊢
      exact w
  refine ⟨e, e', F, fun a b => ?_⟩
  have i' := mul_eq_one_comm.1 i
  have aux_sym_1850 : ∀ (K : Type) [Field K] [CharZero K], aux_decl_38 K e * aux_decl_38 K e' = 1 := fun K _ _ => by rw [← map_mul, F.inv, map_one]
  have aux_sym_6347 : ∀ (K : Type) [Field K] (u u' : aux_sym_5046 n K), u * u' = 1 →
      uᵀ * aux_sym_364 K Q * u * (u' * aux_sym_364 K Q.adjugate * u'ᵀ) = (Q.det : K) • 1 := fun K _ u u' z => by
    rw [mul_assoc, mul_assoc u', ← mul_assoc u, z, one_mul, mul_assoc, ← mul_assoc (aux_sym_364 K Q), aux_sym_10368, smul_mul_assoc, one_mul,
      mul_smul_comm, ← transpose_mul, mul_eq_one_comm.1 z, transpose_one]
  have u1 : (aux_decl_38 ℚ_[l] e)ᵀ * aux_sym_364 ℚ_[l] Q * aux_decl_38 ℚ_[l] e = (g' * aux_decl_38 ℚ_[l] e)ᵀ * aux_sym_364 ℚ_[l] Q * (g' * aux_decl_38 ℚ_[l] e) := by
    conv_rhs => rw [← q]
    rw [← mul_assoc (g' * _)ᵀ, ← mul_assoc (g' * _)ᵀ, ← transpose_mul, ← mul_assoc g, i', one_mul, mul_assoc _ g, ← mul_assoc g,
      i', one_mul]
  have aux_sym_8753 : aux_decl_38 ℚ_[l] e' * aux_sym_364 ℚ_[l] Q.adjugate * (aux_decl_38 ℚ_[l] e')ᵀ =
      (aux_decl_38 ℚ_[l] e' * g) * aux_sym_364 ℚ_[l] Q.adjugate * (aux_decl_38 ℚ_[l] e' * g)ᵀ := by
    have aux_sym_7014 := aux_sym_6347 _ _ _ (aux_sym_1850 ℚ_[l])
    have aux_sym_619 := aux_sym_6347 _ (g' * aux_decl_38 ℚ_[l] e) (aux_decl_38 ℚ_[l] e' * g) (by rw [mul_assoc, ← mul_assoc (aux_decl_38 _ e), aux_sym_1850, one_mul, i])
    rw [← u1, ← aux_sym_7014] at aux_sym_619
    have aux_sym_2634 := congrArg (((Q.det : ℚ_[l]))⁻¹ • ·) aux_sym_7014
    simp only [← mul_smul_comm, inv_smul_smul₀ (show (Q.det : ℚ_[l]) ≠ 0 from Int.cast_ne_zero.2 d0)] at aux_sym_2634
    exact ((IsUnit.of_mul_eq_one _ aux_sym_2634).mul_left_cancel aux_sym_619).symm
  have B := aux_sym_4440 hc w (Int.cast_ne_zero.2 d0) (aux_sym_6347 ℝ _ _ (aux_sym_1850 ℝ))
    (by simpa only [map_mul, aux_eq_lem_11507, aux_eq_lem_12512] using aux_sym_95 ((F.s.aux_sym_79.mul (B := aux_sym_364 ℚ Q) (AuxStruct101.int Q)).mul F.s) (by
      rw [map_mul, map_mul, aux_eq_lem_11507, aux_eq_lem_12512, u1]; exact padic_norm_iff_lem_2.2 (((padic_norm_iff_lem_2.1 F.b).aux_sym_79.mul (padic_norm_iff_lem_2.1 (nz Q))).mul (padic_norm_iff_lem_2.1 F.b))))
    (by simpa only [map_mul, aux_eq_lem_11507, aux_eq_lem_12512] using aux_sym_95 ((F.s'.mul (B := aux_sym_364 ℚ Q.adjugate) (AuxStruct101.int _)).mul F.s'.aux_sym_79) (by
      rw [map_mul, map_mul, aux_eq_lem_11507, aux_eq_lem_12512, aux_sym_8753]; exact padic_norm_iff_lem_2.2 (((padic_norm_iff_lem_2.1 F.b').mul (padic_norm_iff_lem_2.1 (nz _))).mul (padic_norm_iff_lem_2.1 F.b').aux_sym_79)))
  have dg : ∀ (u G : aux_sym_5046 n ℝ) j, ((fun i => u i j) ⬝ᵥ G *ᵥ fun i => u i j) = (uᵀ * G * u) j j := fun u G j => by
    rw [mul_assoc]; rfl
  have sq : ∀ x : ℝ, |x| ≤ x ^ 2 + 1 := fun x => by rw [← sq_abs]; nlinarith [sq_nonneg (|x| - 1), abs_nonneg x]
  have p1 : 0 ≤ |(Q.det : ℝ)| / (c * c * c₀) := by positivity
  have p2 : 0 ≤ (∑ j, |aux_sym_364 ℝ Q j j|) / (c * c) := by positivity
  constructor
  · have v1 := H0 fun i => aux_decl_38 ℝ e i b
    rw [dg] at v1
    have v2 : c₀ * (e a b : ℝ) ^ 2 ≤ c₀ * ∑ i, aux_decl_38 ℝ e i b ^ 2 := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i => aux_decl_38 ℝ e i b ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)) h0.le
    have v3 : (e a b : ℝ) ^ 2 ≤ |(Q.det : ℝ)| / (c * c * c₀) := by
      rw [le_div_iff₀ (by positivity)]
      have := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (v2.trans v1) hc.le) hc.le).trans (B b).2
      exact le_of_eq_of_le (by ring) this
    linarith [sq (e a b)]
  · have v1 := w.2.2.2 fun i => aux_decl_38 ℝ e' i b
    rw [dg, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, aux_sym_1850, transpose_one, mul_one, one_mul] at v1
    have v2 : c * (e' a b : ℝ) ^ 2 ≤ ∑ i, χ i * aux_decl_38 ℝ e' i b ^ 2 := (mul_le_mul_of_nonneg_right (B a).1 (sq_nonneg _)).trans
      (Finset.single_le_sum (f := fun i => χ i * aux_decl_38 ℝ e' i b ^ 2) (fun i _ => mul_nonneg (w.2.1 i).le (sq_nonneg _))
        (Finset.mem_univ a))
    have v3 : (e' a b : ℝ) ^ 2 ≤ (∑ j, |aux_sym_364 ℝ Q j j|) / (c * c) := by
      rw [le_div_iff₀ (by positivity)]
      have := (((mul_le_mul_of_nonneg_left v2 hc.le).trans v1).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun j => |aux_sym_364 ℝ Q j j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b))
      exact le_of_eq_of_le (by ring) this
    linarith [sq (e' a b)]

theorem aux_sym_216 (mk : aux_sym_2206 n) {Q : aux_sym_5046 n ℤ} (hQ : (aux_sym_364 ℝ Q).PosDef) (T : aux_sym_3583 n ℤ) {s s' : aux_sym_5046 n ℚ_[l]} (i : s' * s = 1) (a : aux_sym_10576 L s)
    (t : (s *ᵥ fun i => (T i : ℚ_[l])) = fun i => (T i : ℚ_[l])) (q : sᵀ * aux_sym_364 ℚ_[l] Q * s = aux_sym_364 ℚ_[l] Q) {ε : ℝ} (h : 0 < ε) :
    ∃ (τ τ' : aux_sym_5046 n ℚ) (k j : ℕ) (w : aux_sym_5046 n ℚ_[l]), 0 < j ∧ τ * τ' = 1 ∧ AuxStruct101 (aux_sym_5249 l) τ ∧ AuxStruct101 (aux_sym_5249 l) τ' ∧ aux_sym_10576 L τ ∧
      ((τ *ᵥ fun i => (T i : ℚ)) = fun i => (T i : ℚ)) ∧ ‖w - 1‖ < ε ∧ w = s' ^ (k + j) * aux_decl_38 ℚ_[l] τ * s ^ k := by
  obtain ⟨C, H⟩ := aux_sym_27 (l := l) mk hQ
  have aux_sym_10199 : ∀ k : ℕ, s' ^ k * s ^ k = 1 := fun k => pow_mul_pow_eq_one k i
  choose e e' F b using fun k : ℕ => H _ _ (aux_sym_10199 k) (inv_pow' q k)
  obtain ⟨X, -, φ, aux_sym_1403, tt⟩ := (isCompact_closedBall (0 : aux_sym_5046 n ℚ_[l]) 1).tendsto_subseq
    (x := fun k : ℕ => s' ^ k * aux_decl_38 ℚ_[l] (e k)) fun k => mem_closedBall_zero_iff.2 (F k).b
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 tt.cauchySeq ε h
  choose B hB using aux_mem_lem_2282 (L := L) (T := T) (S := AuxStruct50) (e := of fun i j k => e k i j) (e' := of fun i j k => e' k i j)
    (fun i j => ⟨C, fun k => (b k i j).1⟩) fun i j => ⟨C, fun k => (b k i j).2⟩
  have mem : ∀ k p, aux_sym_10990 L T (e k) (e' k) p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉ := fun k p => by
    obtain ⟨z, hz⟩ := eq_of_norm_lem_14 (aux_mem_lem_2282 (L := L) (T := T) (F k).s (F k).s' p) (by
      have m := aux_mem_lem_2282 (L := L) (T := T) (padic_norm_iff_lem_2.1 (F k).b) (padic_norm_iff_lem_2.1 (F k).b') p
      rw [← aux_eq_lem_8490 (aux_lem_987 a k) (aux_sym_10199 k) (aux_sym_8818 t k), ← mul_assoc, mul_assoc _ (s ^ k), mul_eq_one_comm.1 (aux_sym_10199 k), one_mul,
        mul_one, ← eq_of_ring_hom_lem_105] at m
      exact m)
    have v := hB p k
    rw [show aux_sym_10990 L T (of fun i j k => e k i j) (of fun i j k => e' k i j) p k = aux_sym_10990 L T (e k) (e' k) p from
      eq_of_ring_hom_lem_105 (Pi.evalRingHom (fun _ : ℕ => ℚ) k) p, hz, Rat.cast_intCast] at v
    refine ⟨z, abs_le.1 ?_, hz.symm⟩
    exact_mod_cast v.trans (Int.le_ceil _)
  obtain ⟨x, y, lt, eq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => aux_sym_10990 L T (e (φ (N + k))) (e' (φ (N + k))))
    (t := {f | ∀ p, f p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉}) (fun k => mem _)
    (Set.Finite.pi' fun p => (Set.finite_Icc _ _).image _)
  have d := hN (N + y) le_self_add (N + x) le_self_add
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (aux_sym_1403 (Nat.add_lt_add_left lt N))
  simp only [Function.comp, dist_eq_norm] at d
  generalize φ (N + x) = k at hj eq d
  generalize φ (N + y) = k' at hj eq d
  obtain ⟨a1, a2⟩ := aux_eq_lem_10277 (F k).inv (F k').inv eq
  refine ⟨e k' * e' k, e k * e' k', k, j + 1, _, j.succ_pos, ?_, (F k').s.mul (F k).s', (F k).s.mul (F k').s', a1, a2, ?_, rfl⟩
  · rw [mul_assoc, ← mul_assoc (e' k), mul_eq_one_comm.1 (F k).inv, one_mul, (F k').inv]
  · refine lt_of_eq_of_lt ?_ ((aux_sym_10648 (F k).b' _).trans_lt d)
    rw [sub_mul, mul_assoc (s' ^ k), ← mul_assoc (aux_decl_38 _ (e k)), ← map_mul, (F k).inv, map_one, one_mul, aux_sym_10199, ← add_assoc, ← hj,
      map_mul]
    simp only [mul_assoc]

end aux_sym_6671.E.AuxNs4262
