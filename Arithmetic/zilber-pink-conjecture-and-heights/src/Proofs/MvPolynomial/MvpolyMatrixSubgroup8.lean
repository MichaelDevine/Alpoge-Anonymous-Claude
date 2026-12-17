import Proofs.MvPolynomial.MvpolyMatrixDet236

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_220
open Matrix Complex aux_sym_9078 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M k : ℕ} {μ : AuxNs4330 r ℚ} {f : aux_sym_3628 (g + r) → ℂ} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}

theorem aux_lem_7253 {κ : Type} {x y : κ → ℂ} (h : aux_sym_5591 x y) : aux_sym_5591 y x :=
  let ⟨s, a, b⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [b, inv_smul_smul₀ a]⟩
theorem aux_lem_29024 {κ : Type} {x y z : κ → ℂ} (h : aux_sym_5591 x y) (h' : aux_sym_5591 y z) : aux_sym_5591 x z :=
  let ⟨s, a, b⟩ := h; let ⟨t, c, d⟩ := h'; ⟨t * s, mul_ne_zero c a, by rw [d, b, mul_smul]⟩
theorem AuxNs165.aux_lem_28887 (H : AuxNs165) {γ : aux_sym_5458 (g + r)} {T : aux_sym_3628 (g + r)} (a : AuxNs3229 γ) (t : T ∈ aux_sym_10858 g r) :
    aux_sym_47 γ.1 (aux_sym_47 γ⁻¹.1 T) = T ∧ aux_sym_47 γ⁻¹.1 (aux_sym_47 γ.1 T) = T :=
  ⟨by rw [← H.aux_lem_31527 (AuxNs3229.aux_decl_130 a) a t, mul_inv_cancel, aux_sym_918.aux_sym_324 H.aux_sym_1247],
    by rw [← H.aux_lem_31527 a (AuxNs3229.aux_decl_130 a) t, inv_mul_cancel, aux_sym_918.aux_sym_324 H.aux_sym_1247]⟩
def aux_sym_35 (H : AuxNs165) {κ : Type} (θ : aux_sym_3628 (g + r) → κ → ℂ) : Subgroup (aux_sym_5458 (g + r)) where
  carrier := {γ | AuxNs3229 γ ∧ ∀ T ∈ aux_sym_10858 g r, aux_sym_5591 (θ T) (θ (aux_sym_47 γ.1 T))}
  one_mem' := ⟨AuxNs3229.aux_sym_62, fun T _ => by rw [aux_sym_918.aux_sym_324 H.aux_sym_1247]; exact aux_sym_10057 _⟩
  mul_mem' := fun a b => ⟨AuxNs3229.mul a.1 b.1, fun T t => by
    rw [H.aux_lem_31527 b.1 a.1 t]; exact aux_lem_29024 (b.2 T t) (a.2 _ (H.aux_sym_7798 b.1 t))⟩
  inv_mem' := fun a => ⟨AuxNs3229.aux_decl_130 a.1, fun T t => aux_lem_7253 (by
    have := a.2 _ (H.aux_sym_7798 (AuxNs3229.aux_decl_130 a.1) t); rwa [(H.aux_lem_28887 a.1 t).1] at this)⟩
theorem mem_of_subgroup_lem_27 {G : Type} [Group G] {Γ Γ₁ : Subgroup G} {S : Set G} (f : S.Finite) (h : ∀ γ ∈ Γ, ∃ δ ∈ S, δ⁻¹ * γ ∈ Γ₁) :
    ∃ S : Set G, S.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ S, γ' ∈ Γ ∧ γ'⁻¹ * γ ∈ Γ₁ := by
  have : ∀ δ : G, ∃ γ' ∈ Γ, ∀ γ ∈ Γ, δ⁻¹ * γ ∈ Γ₁ → δ⁻¹ * γ' ∈ Γ₁ := fun δ => by
    by_cases e : ∃ γ ∈ Γ, δ⁻¹ * γ ∈ Γ₁
    · exact e.imp fun _ a => ⟨a.1, fun _ _ _ => a.2⟩
    · exact ⟨1, Γ.one_mem, fun γ a b => absurd ⟨γ, a, b⟩ e⟩
  choose u a b using this
  refine ⟨_, f.image u, fun γ m => ?_⟩
  obtain ⟨δ, x, y⟩ := h γ m
  exact ⟨_, ⟨δ, x, rfl⟩, a δ, by simpa [mul_assoc] using Γ₁.mul_mem (Γ₁.inv_mem (b δ γ m y)) y⟩

def aux_sym_9138 (g : ℕ) (t : ℚ) (i : Fin (g + r)) : ℂ := Sum.elim (fun _ => 1) (fun _ => (t : ℂ)) (finSumFinEquiv.symm i)
def aux_sym_43 (t : ℚ) (T : aux_sym_3628 (g + r)) : aux_sym_3628 (g + r) := Matrix.of fun i j => aux_sym_9138 g t i * aux_sym_9138 g t j * T i j
theorem aux_eq_lem_7952 {m n : Type} (t : ℝ) (A : Matrix m n ℝ) : aux_sym_267 (t • A) = (t : ℂ) • aux_sym_267 A := by ext i j; simp [aux_sym_267]
theorem eq_of_matrix_lem_110 {m n : Type} (t : ℚ) (A : Matrix m n ℚ) : aux_sym_4062 (t • A) = (t : ℝ) • aux_sym_4062 A := by ext i j; simp [aux_sym_4062]
theorem complex_eq_lem_144 (t : ℚ) (τ : aux_sym_3628 g) (v : aux_sym_8656 g r ℝ) (s : aux_sym_3628 r) :
    aux_sym_43 t (aux_sym_283 τ v s) = aux_sym_283 τ ((t : ℝ) • v) (((t * t : ℚ) : ℂ) • s) := by
  have e : ((t : ℝ) • v).toRows₂ = (t : ℝ) • v.toRows₂ := rfl
  simp only [aux_sym_283, e, aux_eq_lem_7952, Matrix.mul_smul, Matrix.smul_mul, transpose_smul]
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  simp only [aux_sym_43, aux_sym_9138, Matrix.of_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j <;> simp
  ring
theorem aux_sym_10883 {t u : ℚ} (h : t * u = 1) (T : aux_sym_3628 (g + r)) : aux_sym_43 t (aux_sym_43 u T) = T := by
  have : ∀ i : Fin (g + r), aux_sym_9138 g t i * aux_sym_9138 g u i = 1 := fun i => by
    unfold aux_sym_9138; rcases finSumFinEquiv.symm i with i | i <;> simp [← Rat.cast_mul, h]
  ext i j
  simp only [aux_sym_43, Matrix.of_apply]
  linear_combination (aux_sym_9138 g t j * aux_sym_9138 g u j * T i j) * this i + T i j * this j
theorem complex_eq_lem_652 (t : ℚ) (μ : AuxNs4330 r ℚ) (S : aux_sym_3628 r) : aux_sym_6144 μ ((t : ℂ) • S) = aux_sym_6144 (t • μ) S := by
  have : (t • μ).map (Rat.cast : ℚ → ℂ) = (t : ℂ) • μ.map Rat.cast := by ext i j; simp
  rw [aux_sym_6144, aux_sym_6144, this, Matrix.mul_smul, Matrix.smul_mul]
theorem AuxNs165.complex_eq_lem_593 (H : AuxNs165) (t : ℚ) {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) : aux_sym_43 t T ∈ aux_sym_10858 g r ∧ aux_sym_358 (aux_sym_43 t T) = aux_sym_358 T ∧
    aux_sym_9323 (aux_sym_43 t T) = ((t * t : ℚ) : ℂ) • aux_sym_9323 T ∧ aux_sym_43 t T = pull (t • 1) T ∧
    ∀ S, aux_sym_43 t (T + aux_sym_161 g S) = aux_sym_43 t T + aux_sym_161 g (((t * t : ℚ) : ℂ) • S) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep h
  have aux_sym_1323 : aux_sym_267 (aux_sym_4062 (1 : AuxNs4330 r ℚ)) = 1 ∧ aux_sym_4062 (1 : AuxNs4330 r ℚ) = 1 := by simp [aux_sym_267, aux_sym_4062]
  rw [pull, complex_eq_lem_144, H.aux_eq_lem_6941 hτ v hs, H.aux_eq_lem_12786 hτ v hs, H.aux_eq_lem_5798 hτ v hs]
  refine ⟨H.aux_sym_208 hτ _ (hs.smul _), H.aux_eq_lem_6941 hτ _ (hs.smul _), H.aux_eq_lem_5798 hτ _ (hs.smul _), ?_, fun S => ?_⟩
  · rw [eq_of_matrix_lem_110, aux_eq_lem_7952, aux_sym_1323.1, aux_sym_1323.2]; simp [smul_smul]
  · rw [← H.aux_eq_lem_15556 hτ v hs, complex_eq_lem_144, smul_add, H.aux_eq_lem_15556 hτ _ (hs.smul _)]
theorem aux_sym_4396.aux_sym_43 (H : AuxNs165) (t : ℚ) (h : aux_sym_4396 M k μ f) : aux_sym_4396 M k ((t * t) • μ) fun T => f (aux_sym_43 t T) := by
  obtain ⟨C, p, b⟩ := h.aux_sym_2926
  refine ⟨h.aux_sym_5811.comp (f := fun (T : Fin (g + r) → Fin (g + r) → ℂ) i j => aux_sym_9138 g t i * aux_sym_9138 g t j * T i j)
    (by fun_prop) fun T a => (H.complex_eq_lem_593 t a).1, fun T a S s => ?_, C, p, fun T a => ?_⟩
  · rw [(H.complex_eq_lem_593 t a).2.2.2.2, h.idx _ (H.complex_eq_lem_593 t a).1 _ (s.smul _), complex_eq_lem_652]
  · have := b _ (H.complex_eq_lem_593 t a).1
    rwa [(H.complex_eq_lem_593 t a).2.1, (H.complex_eq_lem_593 t a).2.2.1, complex_eq_lem_652] at this
theorem AuxNs165.complex_eq_lem_729 (H : AuxNs165) (t : ℚ) {γ : aux_sym_5458 (g + r)} {γ₀ b c} (d : AuxNs998 γ γ₀ b c) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g)
    (v : aux_sym_8656 g r ℝ) {s : aux_sym_3628 r} (hs : s.IsSymm) : aux_sym_43 t (aux_sym_47 γ.1 (aux_sym_283 τ v s)) = aux_sym_283 (aux_sym_47 γ₀.1 τ)
      (toR (aux_sym_345 γ₀.1) * ((t : ℝ) • v) + aux_sym_4062 (t • aux_sym_6010 b))
      (((t * t : ℚ) : ℂ) • s + aux_sym_267 (aux_sym_76 (aux_sym_345 γ₀.1) (t • aux_sym_6010 b) ((t * t) • c) ((t : ℝ) • v))) := by
  rw [H.aux_lem_22877 hτ v hs d, complex_eq_lem_144, smul_add, smul_add, eq_of_matrix_lem_110, Matrix.mul_smul, ← ofReal_ratCast (t * t), ← aux_eq_lem_7952]
  congr 3
  simp only [aux_sym_76, aux_sym_6869, eq_of_matrix_lem_110, Matrix.mul_smul, Matrix.smul_mul, transpose_smul, Rat.cast_mul]
  module
theorem eq_of_matrix_lem_267 {m n : Type} (N : ℕ) (b : Matrix m n ℤ) : aux_sym_6010 ((N : ℤ) • b) = (N : ℚ) • aux_sym_6010 b := by
  ext i j; simp only [aux_sym_6010, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
theorem AuxNs165.aux_sym_307 (H : AuxNs165) {N : ℕ} (aux_sym_3759 : 0 < N) {γ δ : aux_sym_5458 (g + r)} {γ₀ b c} (d : AuxNs998 δ γ₀ b c)
    (e : AuxNs998 γ γ₀ ((N : ℤ) • b) (((N : ℚ) * N) • c)) {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) :
    aux_sym_43 (N : ℚ)⁻¹ (aux_sym_47 γ.1 T) = aux_sym_47 δ.1 (aux_sym_43 (N : ℚ)⁻¹ T) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep h
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_3759.ne'
  rw [H.complex_eq_lem_729 _ e hτ v hs, complex_eq_lem_144, H.aux_lem_22877 hτ _ (hs.smul _) d, eq_of_matrix_lem_267, inv_smul_smul₀ n, ← mul_inv,
    inv_smul_smul₀ (mul_ne_zero n n)]
theorem aux_sym_5205 (N : ℕ) (b : aux_sym_8656 g r ℤ) (c : AuxNs4330 r ℚ) : ((N : ℚ) * N) • c - (2 : ℚ)⁻¹ • ((aux_sym_6010 ((N : ℤ) • b))ᵀ * J (Fin g) ℚ *
    aux_sym_6010 ((N : ℤ) • b)) = ((N : ℚ) * N) • (c - (2 : ℚ)⁻¹ • ((aux_sym_6010 b)ᵀ * J (Fin g) ℚ * aux_sym_6010 b)) := by
  simp only [eq_of_matrix_lem_267, Matrix.mul_smul, Matrix.smul_mul, transpose_smul]; module
theorem AuxNs165.lift (H : AuxNs165) (N : ℕ) {δ : aux_sym_5458 (g + r)} {γ₀ b c} (d : AuxNs998 δ γ₀ b c) :
    ∃ γ, AuxNs998 γ γ₀ ((N : ℤ) • b) (((N : ℚ) * N) • c) ∧ (AuxNs1940 N γ₀.1 1 → AuxNs1940 N γ.1 1) := by
  obtain ⟨γ, e⟩ := H.aux_sym_8502 γ₀ ((N : ℤ) • b) (d.aux_sym_4960.smul ((N : ℚ) * N)) fun i j =>
    ⟨N * N * δ.1 (aux_sym_7858 g r (.inr (.inl i))) (aux_sym_7858 g r (.inr (.inr j))), by
      rw [aux_sym_5205, Matrix.smul_apply, d.aux_decl_427, smul_eq_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast]⟩
  refine ⟨γ, e, fun h i j => ?_⟩
  obtain ⟨i, rfl⟩ := (aux_sym_7858 g r).surjective i
  obtain ⟨j, rfl⟩ := (aux_sym_7858 g r).surjective j
  have a : ((γ.1 (aux_sym_7858 g r i) (aux_sym_7858 g r j) : ℤ) : ℚ) = _ := congrFun (congrFun e.eq _) _
  have b' : ((δ.1 (aux_sym_7858 g r i) (aux_sym_7858 g r j) : ℤ) : ℚ) = _ := congrFun (congrFun d.eq _) _
  rw [aux_sym_175, aux_sym_5205, eq_of_matrix_lem_267, transpose_smul, Matrix.smul_mul, Matrix.smul_mul] at a
  rw [aux_sym_175] at b'
  simp only [aux_sym_7739, reindex_apply, submatrix_apply, Equiv.symm_apply_apply] at a b'
  have k : ∀ n : ℤ, ((γ.1 (aux_sym_7858 g r i) (aux_sym_7858 g r j) : ℤ) : ℚ) = (if i = j then 1 else 0) + N * n →
      (N : ℤ) ∣ (γ.1 - 1) (aux_sym_7858 g r i) (aux_sym_7858 g r j) := fun n hn => ⟨n, Int.cast_injective (α := ℚ) (by
    simp [Matrix.one_apply, hn])⟩
  rcases i with i | i | i <;> rcases j with j | j | j
  · obtain ⟨n, hn⟩ := h i j
    refine k n (a.trans ?_)
    have := congrArg (Int.cast : ℤ → ℚ) hn
    simpa [aux_sym_345, Matrix.one_apply, sub_eq_iff_eq_add'] using this
  · exact k 0 (by simpa using a)
  · exact k (δ.1 (aux_sym_7858 g r (.inl i)) (aux_sym_7858 g r (.inr (.inr j)))) (by rw [b']; simpa using a)
  · exact k (δ.1 (aux_sym_7858 g r (.inr (.inl i))) (aux_sym_7858 g r (.inl j))) (by rw [b']; simpa using a)
  · exact k 0 (by simpa [Matrix.one_apply] using a)
  · exact k (N * δ.1 (aux_sym_7858 g r (.inr (.inl i))) (aux_sym_7858 g r (.inr (.inr j)))) (by rw [Int.cast_mul, b', a]; simp [mul_assoc])
  · exact k 0 (by simpa using a)
  · exact k 0 (by simpa using a)
  · exact k 0 (by simpa [Matrix.one_apply] using a)
theorem AuxNs165.drop (H : AuxNs165) {N : ℕ} (aux_sym_3759 : 0 < N) {γ : aux_sym_5458 (g + r)} (p : AuxNs3229 γ) (h : AuxNs1940 (N * N) γ.1 1) :
    ∃ δ, AuxNs3229 δ ∧ ∀ T ∈ aux_sym_10858 g r, aux_sym_43 (N : ℚ)⁻¹ (aux_sym_47 γ.1 T) = aux_sym_47 δ.1 (aux_sym_43 (N : ℚ)⁻¹ T) := by
  obtain ⟨γ₀, b, c, d⟩ := H.aux_decl_456 p
  have n : (N : ℚ) * N ≠ 0 := by positivity
  have k : ∀ i j, i ≠ j → ((N * N : ℕ) : ℤ) ∣ γ.1 (aux_sym_7858 g r i) (aux_sym_7858 g r j) := fun i j e => by
    simpa [Matrix.one_apply, e] using h (aux_sym_7858 g r i) (aux_sym_7858 g r j)
  choose b' hb using fun i j => (Int.natCast_dvd_natCast.2 (Dvd.intro N rfl)).trans (k (.inl i) (.inr (.inr j)) (by simp))
  obtain rfl : b = (N : ℤ) • Matrix.of b' := by ext i j; rw [d.hb, hb]; rfl
  obtain ⟨c, rfl⟩ : ∃ c', c = ((N : ℚ) * N) • c' := ⟨_, (smul_inv_smul₀ n c).symm⟩
  obtain ⟨δ, e⟩ := H.aux_sym_8502 γ₀ (Matrix.of b') (c := c) (inv_smul_smul₀ n c ▸ d.aux_sym_4960.smul ((N : ℚ) * N)⁻¹) fun i j => by
    obtain ⟨m, hm⟩ := k (.inr (.inl i)) (.inr (.inr j)) (by simp)
    have := d.aux_decl_427 i j
    rw [aux_sym_5205, hm, Matrix.smul_apply, smul_eq_mul] at this
    exact ⟨m, mul_left_cancel₀ n (by rw [this]; push_cast; rfl)⟩
  exact ⟨δ, e.aux_sym_5410, fun T t => H.aux_sym_307 aux_sym_3759 e d t⟩

def aux_sym_165 (x y : aux_sym_6975 g → ℝ) : ℝ := x ⬝ᵥ J (Fin g) ℝ *ᵥ y
theorem aux_eq_lem_14182 (x y : aux_sym_6975 g → ℝ) : aux_sym_165 x y = ∑ j, (x (.inr j) * y (.inl j) - x (.inl j) * y (.inr j)) := by
  simp [aux_sym_165, J, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Matrix.neg_mulVec, Finset.sum_sub_distrib]
  ring
theorem aux_sym_524 (x y : aux_sym_6975 g → ℝ) : aux_sym_165 y x = -aux_sym_165 x y := by
  rw [aux_eq_lem_14182, aux_eq_lem_14182, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
theorem complex_sum_lem_9 (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℝ) (m : aux_sym_6975 g → ℤ) : auxDef_4665 τ (y + fun i => (m i : ℝ)) =
    ex ((aux_sym_165 (fun i => m i) y + ∑ j, (m (.inl j) : ℂ) * m (.inr j)) / 2) * auxDef_4665 τ y := by
  unfold auxDef_4665
  rw [← tsum_mul_left, ← (Equiv.addRight fun j => m (.inr j)).tsum_eq]
  refine tsum_congr fun n => ?_
  have e : (fun j => ((Equiv.addRight (fun j => m (.inr j)) n j : ℤ) : ℂ) + -((y (.inr j) + m (.inr j) : ℝ) : ℂ)) =
      fun j => (n j : ℂ) + -(y (.inr j) : ℂ) := by
    funext j; simp
  simp only [Pi.add_apply]
  rw [e, ← aux_sym_918.aux_lem_32162, ← mul_one (ex (_ + (_ - _))), ← aux_sym_918.aux_lem_5761 (∑ j, n j * m (.inl j)), ← aux_sym_918.aux_lem_32162, aux_eq_lem_14182]
  congr 1
  generalize (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) ⬝ᵥ τ *ᵥ (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) = q
  push_cast
  simp only [dotProduct, Finset.sum_div, add_div]
  rw [add_sub_assoc, add_sub_assoc, add_left_comm, add_assoc (q / 2)]
  congr 1
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem aux_lem_10001 (hM : 0 < M) (w : aux_sym_6975 g → ℤ) (x : aux_sym_6119 g M) : ∃ (x' : aux_sym_6119 g M) (ζ : ℂ), ∀ (τ : aux_sym_3628 g) y,
    aux_sym_347 M τ (y + fun i => (w i : ℝ) / M) x * ex (-(aux_sym_165 (fun i => (w i : ℝ) / M) y : ℂ) / 2) = ζ * aux_sym_347 M τ y x' := by
  have a : ∀ i, 0 ≤ ((x i : ℕ) + w i) % M := fun i => Int.emod_nonneg _ (by omega)
  have b : ∀ i, ((x i : ℕ) + w i) % M < M := fun i => Int.emod_lt_of_pos _ (by omega)
  let x' : aux_sym_6119 g M := fun i => ⟨(((x i : ℕ) + w i) % M).toNat, by have := a i; have := b i; omega⟩
  obtain ⟨l, e⟩ : ∃ l : aux_sym_6975 g → ℤ, (fun i => (w i : ℝ) / M) = (fun i => ((x' i : ℕ) : ℝ) / M) +
      (fun i => (l i : ℝ)) - fun i => ((x i : ℕ) : ℝ) / M := by
    refine ⟨fun i => ((x i : ℕ) + w i) / M, funext fun i => ?_⟩
    have m0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    have e := congrArg (Int.cast : ℤ → ℝ) (Int.emod_add_mul_ediv ((x i : ℕ) + w i) M)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at e
    simp only [Pi.sub_apply, Pi.add_apply, x']
    rw [← Int.cast_natCast (_ % (M : ℤ)).toNat, Int.toNat_of_nonneg (a i)]
    field_simp; linarith
  rw [e]
  unfold aux_sym_347 aux_sym_117
  generalize (fun i => ((x i : ℕ) : ℝ) / M) = p
  refine ⟨x', ?_⟩
  generalize (fun i => ((x' i : ℕ) : ℝ) / M) = q
  refine ⟨ex ((aux_sym_165 (fun i => l i) q - aux_sym_165 p (q + (fun i => (l i : ℝ)) - p) + ∑ j, (l (.inl j) : ℂ) * l (.inr j)) / 2),
    fun τ y => ?_⟩
  rw [show p + (y + (q + (fun i => (l i : ℝ)) - p)) = q + y + fun i => (l i : ℝ) by abel, complex_sum_lem_9, ← mul_assoc,
    ← mul_assoc, mul_right_comm, ← aux_sym_918.aux_lem_32162, ← aux_sym_918.aux_lem_32162, ← aux_sym_918.aux_lem_32162]
  congr 2
  simp only [aux_sym_165, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct]
  push_cast; ring
theorem complex_lem_283 (o : aux_sym_6554 r) (β v : aux_sym_8656 g r ℝ) : aux_sym_6144 (aux_sym_255 o) (aux_sym_267 ((2 : ℝ)⁻¹ • aux_sym_6869 β v)) =
    ex (-(aux_sym_165 (β *ᵥ fun j => aux_sym_317 o j) (v *ᵥ fun j => aux_sym_317 o j) : ℂ) / 2) := by
  have a : ∀ A : AuxNs4330 r ℝ, (fun j => (aux_sym_317 o j : ℂ)) ⬝ᵥ aux_sym_267 A *ᵥ (fun j => (aux_sym_317 o j : ℂ)) =
      ((fun j => (aux_sym_317 o j : ℝ)) ⬝ᵥ A *ᵥ (fun j => (aux_sym_317 o j : ℝ)) : ℝ) := fun A => by
    simp [aux_sym_267, dotProduct, Matrix.mulVec]
  have b : ∀ (p q : aux_sym_8656 g r ℝ) (m : Fin r → ℝ), m ⬝ᵥ (qᵀ * J (Fin g) ℝ * p) *ᵥ m = aux_sym_165 (q *ᵥ m) (p *ᵥ m) := fun p q m => by
    rw [aux_sym_165, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [complex_eq_lem_190, a, aux_sym_6869, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, b, b, aux_sym_524]
  congr 2; simp; ring

end aux_sym_2832.aux_sym_220
