import Proofs.Matrix.MatrixSubmoduleLinearMapEq61

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.LT.M
open Matrix LieAlgebra LieSubalgebra Set Module Complex
open scoped ComplexOrder
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type} {L : Type} [LieRing L] [LieAlgebra ℂ L] {A : Matrix ι ι ℤ} {e f : ι → L} {c : ι → ℂ} {x : L}

theorem aux_sym_2804 (a : ∀ i, ⁅x, e i⁆ ∈ aux_sym_251 e f ∧ ⁅x, f i⁆ ∈ aux_sym_251 e f) : x ∈ (aux_sym_251 e f).normalizer := (mem_normalizer_iff _ x).2 fun y m => by
  induction m using lieSpan_induction with
  | mem y m => rcases m with ⟨i, rfl⟩ | ⟨i, rfl⟩; exacts [(a i).1, (a i).2]
  | zero => simp
  | add _ _ _ _ u v => rw [lie_add]; exact add_mem u v
  | smul _ _ _ u => rw [lie_smul]; exact LieSubalgebra.smul_mem _ _ u
  | lie _ _ s t u v => rw [leibniz_lie]; exact add_mem (lie_mem _ u t) (lie_mem _ s v)
theorem aux_lem_29753 [FiniteDimensional ℂ L] [IsKilling ℂ L] (a : ∀ x, x ∈ (aux_sym_251 e f).normalizer) (x : L) :
    ∃ y ∈ aux_sym_251 e f, x - y ∈ aux_sym_7755 e f := by
  let S : LieIdeal ℂ L := ⟨(aux_sym_251 e f).toSubmodule, fun {x y} m => (mem_normalizer_iff _ x).1 (a x) y m⟩
  obtain ⟨S', d⟩ := exists_isCompl S
  obtain ⟨y, m, z, m', rfl⟩ := (LieSubmodule.mem_sup _ _ x).1 (d.sup_eq_top.ge trivial)
  have k : ∀ w ∈ S, ⁅z, w⁆ = 0 := fun w q => d.inf_eq_bot.le ⟨S.lie_mem q, lie_mem_left ℂ L S' z w m'⟩
  exact ⟨y, m, by rw [add_sub_cancel_left]; exact fun i => ⟨k _ (aux_sym i).1, k _ (aux_sym i).2⟩⟩
theorem all (top : ∀ x, ∃ y ∈ aux_sym_251 e f, x - y ∈ aux_sym_7755 e f) (W : Submodule ℂ L) (z : ∀ x ∈ aux_sym_7755 e f, x ∈ W) (a : ∀ i, e i ∈ W ∧ f i ∈ W)
    (b : ∀ i, ∀ x ∈ W, ⁅e i, x⁆ ∈ W ∧ ⁅f i, x⁆ ∈ W) (x : L) : x ∈ W := by
  obtain ⟨y, m, q⟩ := top x
  simpa using add_mem (aux_sym_294 W a b m).1 (z _ q)

variable (st : L →ₛₗ[starRingEnd ℂ] L) (aux_sym_6682 : ∀ x y, st ⁅x, y⁆ = ⁅st x, st y⁆) (aux_sym_9323 : ∀ x, st (st x) = x)
  (aux_sym_3644 : ∀ i, st (e i) = c i • f i)
section
include aux_sym_6682 aux_sym_9323 aux_sym_3644
theorem aux_lem_29 (t : ∀ i, A i i = 2) (ne : ∀ i, e i ≠ 0) (he : ∀ i j, ⁅⁅e j, f j⁆, e i⁆ = A i j • e i)
    (aux_sym_2110 : ∀ i j, i ≠ j → ⁅e i, f j⁆ = 0) :
    (∀ i, c i ≠ 0 ∧ star (c i) = c i ∧ st (f i) = (c i)⁻¹ • e i) ∧ AuxNs297 A e f := by
  have c0 : ∀ i, c i ≠ 0 := fun i q => ne i (by rw [← aux_sym_9323 (e i), aux_sym_3644, q, zero_smul, map_zero])
  have sf : ∀ i, st (f i) = (star (c i))⁻¹ • e i := fun i => by
    rw [← aux_sym_9323 (e i), aux_sym_3644, map_smulₛₗ, star_def, inv_smul_smul₀ (by simpa using c0 i)]
  have k : ∀ i j, ((star (c j))⁻¹ * c j) • ⁅⁅e j, f j⁆, f i⁆ = -A i j • f i := fun i j => smul_right_injective L (c0 i) (by
    have := congrArg st (he i j)
    rw [aux_sym_6682, aux_sym_6682, map_zsmul, aux_sym_3644, aux_sym_3644, sf, lie_smul, lie_smul, smul_lie, smul_lie, smul_lie, ← lie_skew (f j), neg_lie] at this
    linear_combination (norm := module) -this)
  have u : ∀ j, (star (c j))⁻¹ * c j = 1 := fun j => by
    have a := congrArg (((star (c j))⁻¹ * c j) • ·) (leibniz_lie ⁅e j, f j⁆ (e j) (f j))
    simp only [lie_self, smul_add, ← lie_smul _ (e j) ⁅_, _⁆, k, he, t, zsmul_lie, lie_zsmul] at a
    have b := congrArg (⁅·, e j⁆) a
    simp only [smul_zero, zero_lie, add_lie, smul_lie, zsmul_lie, he, t] at b
    exact smul_left_injective ℂ (ne j) (by linear_combination (norm := module) (-4⁻¹ : ℂ) • b)
  have v : ∀ j, star (c j) = c j := fun j => (inv_mul_eq_one₀ (by simpa using c0 j)).1 (u j)
  exact ⟨fun i => ⟨c0 i, v i, v i ▸ sf i⟩, he, fun i j => by rw [← k, u, one_smul], aux_sym_2110⟩
variable (sf : ∀ i, c i ≠ 0 ∧ star (c i) = c i ∧ st (f i) = (c i)⁻¹ • e i)
include sf
omit aux_sym_9323 in
theorem aux_mem_lem_691 (m : x ∈ aux_sym_251 e f) : st x ∈ aux_sym_251 e f := by
  induction m using lieSpan_induction with
  | mem y m =>
    rcases m with ⟨i, rfl⟩ | ⟨i, rfl⟩
    exacts [aux_sym_3644 i ▸ LieSubalgebra.smul_mem _ _ (aux_sym i).2, (sf i).2.2 ▸ LieSubalgebra.smul_mem _ _ (aux_sym i).1]
  | zero => simp
  | add _ _ _ _ u v => rw [map_add]; exact add_mem u v
  | smul _ _ _ u => rw [map_smulₛₗ]; exact LieSubalgebra.smul_mem _ _ u
  | lie _ _ _ _ u v => rw [aux_sym_6682]; exact lie_mem _ u v
theorem aux_mem_lem_2088 (m : x ∈ aux_sym_7755 e f) : st x ∈ aux_sym_7755 e f := fun i =>
  ⟨by rw [← aux_sym_9323 (e i), ← aux_sym_6682, aux_sym_3644, lie_smul, (m i).2, smul_zero, map_zero],
    by rw [← aux_sym_9323 (f i), ← aux_sym_6682, (sf i).2.2, lie_smul, (m i).1, smul_zero, map_zero]⟩
omit aux_sym_9323 in
theorem eq_of_complex_lem_404 {i : ι} {γ γ' : ℂ} (s : st x = x) (g : star γ = γ') (a : ⁅x, e i⁆ = γ • e i) : ⁅x, f i⁆ = γ' • f i :=
  smul_right_injective L (sf i).1 (by
    have := congrArg st a
    rw [aux_sym_6682, s, map_smulₛₗ, aux_sym_3644, lie_smul, ← star_def, g, smul_comm γ'] at this
    exact this)
omit aux_sym_9323 in
theorem aux_sym_6061 (r : AuxNs297 A e f) (t : ∀ i, A i i = 2) (ne : ∀ i, e i ≠ 0) (s : st x = x) (B : L →ₗ[ℂ] L →ₗ[ℂ] ℂ)
    (inv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) (pos : ∀ y ≠ 0, 0 < -B (st y) (y + (2 : ℂ) • ⁅x, ⁅x, y⁆⁆)) {i : ι} {μ : ℤ}
    (a : ⁅x, e i⁆ = (I * μ) • e i) : 0 < -c i * (1 - 2 * μ ^ 2) := by
  have b := eq_of_complex_lem_404 st aux_sym_6682 aux_sym_3644 sf s (γ' := -(I * μ)) (by simp) a
  have p := pos _ (r.aux_decl_94 t ne i).h_ne_zero
  have q := pos _ (ne i)
  rw [leibniz_lie x (e i), a, b, smul_lie, lie_smul, neg_smul, add_neg_cancel, lie_zero, smul_zero, add_zero, aux_sym_6682, aux_sym_3644, (sf i).2.2,
    smul_lie, lie_smul, smul_inv_smul₀ (sf i).1, inv, ← lie_skew, r.he, t, map_neg, neg_neg, map_zsmul] at p
  rw [a, lie_smul, a, aux_sym_3644] at q
  simp only [map_add, map_smul, LinearMap.smul_apply, smul_eq_mul, zsmul_eq_mul] at p q
  convert mul_pos (mul_pos q two_pos) (RCLike.inv_pos_of_pos p) using 1
  rw [eq_mul_inv_iff_mul_eq₀ p.ne']
  push_cast
  linear_combination 4 * c i * μ ^ 2 * B (f i) (e i) * I_mul_I
end

variable [Fintype ι] [DecidableEq ι] {s : Finset (ι → ℤ)} {ϖ : ι → ℤ} {ρ : L →ₗ[ℂ] Matrix s s ℂ}
  (top : ∀ x, ∃ y ∈ aux_sym_251 e f, x - y ∈ aux_sym_7755 e f) (lie : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
  (val : ∀ i, ρ (e i) = aux_sym_9407 s i ∧ ρ (f i) = (aux_sym_9407 s i)ᵀ) (z : ∀ x ∈ aux_sym_7755 e f, ρ x = 0)
include lie val z
theorem aux_decl_431 (r : AuxNs297 A e f) (d : A.det ≠ 0) (h : ∀ i, ⁅aux_sym_9407 s i, (aux_sym_9407 s i)ᵀ⁆ = diagonal fun m : s => (((ϖ - m.1 ᵥ* A) i : ℤ) : ℂ))
    {γ : ℂ} {μ : ι → ℤ} (a : ∀ i, ⁅x, e i⁆ = (γ * μ i) • e i ∧ ⁅x, f i⁆ = -(γ * μ i) • f i) :
    ∃ q : ℚ, ρ x = diagonal fun m : s => γ * (q - (m.1 ⬝ᵥ μ : ℤ)) := by
  obtain ⟨u, b⟩ := aux_sym_3958 d fun i => (μ i : ℚ)
  replace b : ∀ i, ∑ j, A i j * (γ * u j) = γ * μ i := fun i => by
    simp only [mul_left_comm _ γ, ← Finset.mul_sum]; congr 1; exact_mod_cast b i
  have := z (x - ∑ j, (γ * u j) • ⁅e j, f j⁆) fun i => by simp only [sub_lie, r.aux_sym_7413, a, b, sub_self, and_self]
  refine ⟨∑ j, ϖ j * u j, ?_⟩
  rw [map_sub, sub_eq_zero, map_sum] at this
  simp only [this, map_smul, lie, val, ← Ring.lie_def, h]
  ext m m'
  simp only [Matrix.sum_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul, vecMul, dotProduct, Pi.sub_apply]
  split_ifs
  · push_cast
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm γ (m.1 _ : ℂ), ← b]
    rw [Finset.sum_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_
    exacts [by ring, Finset.sum_congr rfl fun _ _ => by ring]
  · simp
include top
theorem aux_sym_1558 (x : L) : (ρ x).trace = 0 := by
  have k : ∀ x y, (ρ ⁅x, y⁆).trace = 0 := fun x y => by rw [lie, trace_sub, trace_mul_comm, sub_self]
  have u : ∀ i, (aux_sym_9407 s i).trace = 0 := fun i => by simp [aux_sym_9407, trace]
  exact all top (LinearMap.ker (traceLinearMap s ℂ ℂ ∘ₗ ρ)) (fun x m => by simp [z x m]) (fun i => by simp [val, u])
    (fun i x _ => ⟨k _ _, k _ _⟩) x
omit z in
theorem aux_decl_255 [FiniteDimensional ℂ L] [IsKilling ℂ L] (r : AuxNs297 A e f) (r' : AuxNs297 A (aux_sym_9407 s) fun i => (aux_sym_9407 s i)ᵀ) (d : A.det ≠ 0)
    (t : ∀ i, A i i = 2) (ne : ∀ i, e i ≠ 0) (ne' : ∀ i, aux_sym_9407 s i ≠ 0) (q : ρ x = 0) : x ∈ aux_sym_7755 e f := by
  have inv := LieModule.traceForm_apply_lie_apply ℂ L L
  suffices ∀ y ∈ aux_sym_251 e f, ⁅x, y⁆ = 0 from fun i => ⟨this _ (aux_sym i).1, this _ (aux_sym i).2⟩
  refine fun y m => (IsKilling.killingForm_nondegenerate ℂ L).1 _ fun w => ?_
  obtain ⟨x', a, a'⟩ := top x
  obtain ⟨w', b, b'⟩ := top w
  have := r.aux_decl_178 d t ne (LinearMap.ker ρ) (fun x _ y _ (q : ρ y = 0) => (lie x y).trans (by simp [q])) (fun c (q : ρ _ = 0) =>
    r'.aux_sym_256 d ne' fun i => by simp only [map_sum, map_smul, lie, val, ← Ring.lie_def] at q; rw [q, zero_lie]) _ inv ⁅x, y⁆
    (by rw [sub_eq_zero.1 ((sub_lie _ _ _).symm.trans (aux_eq_zero_lem_1696 a' m))]; exact lie_mem _ a m) ((lie x y).trans (by simp [q])) w' b
  rw [← sub_add_cancel w w', map_add, this, inv, ← lie_skew, aux_eq_zero_lem_1696 b' m]
  simp
include aux_sym_6682 aux_sym_9323 aux_sym_3644 in
theorem aux_sym_3752 (sf : ∀ i, c i ≠ 0 ∧ star (c i) = c i ∧ st (f i) = (c i)⁻¹ • e i) (x : L) :
    (ρ x)ᴴ * (diagonal fun m : s => ∏ i, (-c i)⁻¹ ^ m.1 i) + (diagonal fun m : s => ∏ i, (-c i)⁻¹ ^ m.1 i) * ρ (st x) = 0 := by
  have k : ∀ (m : ι → ℤ) j, ∏ i, (-c i)⁻¹ ^ (m + Pi.single j 1 : ι → ℤ) i = (∏ i, (-c i)⁻¹ ^ m i) * (-c j)⁻¹ := fun m j => by
    simp only [Pi.add_apply, zpow_add₀ (inv_ne_zero (neg_ne_zero.2 (sf _).1)), Finset.prod_mul_distrib]
    rw [Fintype.prod_eq_single (f := fun i => (-c i)⁻¹ ^ (Pi.single j 1 : ι → ℤ) i) j fun i n => by simp [n]]
    simp
  set D := diagonal fun m : s => ∏ i, (-c i)⁻¹ ^ m.1 i
  let W : Submodule ℂ L := ⟨⟨⟨{x | (ρ x)ᴴ * D + D * ρ (st x) = 0}, fun {x y} (u v : _ = _) => show _ = _ by
    simp only [map_add, conjTranspose_add]; linear_combination (norm := noncomm_ring) u + v⟩, by simp⟩, fun a x (u : _ = _) =>
      show _ = _ by rw [map_smul, map_smulₛₗ, map_smul, conjTranspose_smul, smul_mul_assoc, mul_smul_comm, star_def, ← smul_add,
        u, smul_zero]⟩
  have b : ∀ x ∈ W, ∀ y ∈ W, ⁅x, y⁆ ∈ W := fun x (u : _ = _) y (v : _ = _) => show _ = _ by
    rw [aux_sym_6682, lie, lie, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul]
    linear_combination (norm := noncomm_ring) (ρ y)ᴴ * u - (ρ x)ᴴ * v + u * ρ (st y) - v * ρ (st x)
  have a : ∀ i, e i ∈ W ∧ f i ∈ W := fun i => by
    have := (sf i).1
    constructor <;> refine Matrix.ext fun m m' => ?_ <;> simp only [D, aux_sym_3644, sf, map_smul, val, Matrix.add_apply, mul_diagonal,
      diagonal_mul, conjTranspose_apply, Matrix.smul_apply, transpose_apply, aux_sym_9407, of_apply, Matrix.zero_apply] <;> split_ifs with q
    · rw [q, k]; simp; field_simp; ring
    · simp
    · rw [q, k]; simp [mul_comm]
    · simp
  exact all top W (fun x m => show _ = _ by simp [z x m, z _ (aux_mem_lem_2088 st aux_sym_6682 aux_sym_9323 aux_sym_3644 sf m)]) a
    (fun i x m => ⟨b _ (a i).1 x m, b _ (a i).2 x m⟩) x
end aux_sym_6671.LT.M
