import Proofs.Padic.PadicMatrixDet5
import Proofs.Polynomial.PolyMatrixSubmoduleLt2
import Proofs.Matrix.MatrixLinearMapAlgHomMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]
section
variable {K : Type} [Field K] {𝒢 : Set (Matrix ι ι K)} {n n' a a' : Matrix ι ι K}
structure AuxStruct196 (𝒢 : Set (Matrix ι ι K)) (n n' : Matrix ι ι K) : Prop where
  m : n ∈ Algebra.adjoin K 𝒢
  m' : n' ∈ Algebra.adjoin K 𝒢
  i : n * n' = 1
  g : ∀ g ∈ 𝒢, n * g * n' ∈ 𝒢 ∧ n' * g * n ∈ 𝒢
theorem AuxStruct196.symm (h : AuxStruct196 𝒢 n n') : AuxStruct196 𝒢 n' n := ⟨h.m', h.m, mul_eq_one_comm.1 h.i, fun g m => (h.g g m).symm⟩
theorem AuxStruct196.mul (h : AuxStruct196 𝒢 n n') (k : AuxStruct196 𝒢 a a') : AuxStruct196 𝒢 (n * a) (a' * n') :=
  ⟨mul_mem h.m k.m, mul_mem k.m' h.m', by rw [mul_assoc, ← mul_assoc a, k.i, one_mul, h.i], fun g m => by
    simpa only [mul_assoc] using And.intro (h.g _ (k.g g m).1).1 (k.g _ (h.g g m).2).2⟩
theorem aux_lem_32397 (h : a ∈ aux_sym_9224 (Algebra.adjoin K 𝒢)) (h' : a' ∈ Algebra.adjoin K 𝒢) (e : a * a' = 1) : AuxStruct196 𝒢 a a' :=
  ⟨h.1, h', e, fun g m => by
    have := h.2 g (Algebra.subset_adjoin m)
    rw [mul_assoc a', this, ← mul_assoc, mul_eq_one_comm.1 e, ← this, mul_assoc, e, mul_one, one_mul]; exact ⟨m, m⟩⟩
theorem AuxStruct196.aux_decl_224 (h : AuxStruct196 𝒢 n n') {o : Matrix ι ι K} (m : o ∈ Submonoid.closure 𝒢) : n * o * n' ∈ Submonoid.closure 𝒢 := by
  induction m using Submonoid.closure_induction with
  | mem g m => exact Submonoid.subset_closure (h.g g m).1
  | one => rw [mul_one, h.i]; exact one_mem _
  | mul x y _ _ a b => simpa only [mul_assoc, ← mul_assoc n' n, h.symm.i, one_mul] using mul_mem a b
structure AuxNs176 (A : Subalgebra K (Matrix ι ι K)) {Λ : Type} [Fintype Λ] (ε : Λ → Matrix ι ι K) : Prop where
  card : Fintype.card Λ ≤ Fintype.card ι
  sum : ∑ i, ε i = 1
  pm : ∀ i, AuxNs51 A (ε i)
  aux_sym_4253 : Pairwise fun i j => ε i * ε j = 0
theorem matrix_exists_of_subalgebra_lem [CharZero K] (A : Subalgebra K (Matrix ι ι K)) : ∃ (Λ : Type) (_ : Fintype Λ) (ε : Λ → Matrix ι ι K), AuxNs176 A ε := by
  by_cases z : (1 : Matrix ι ι K) = 0
  · exact ⟨Empty, inferInstance, nofun, by simp, by rw [z]; exact Finset.sum_of_isEmpty _, nofun, nofun⟩
  obtain ⟨Λ, _, ε, a, b, c, d⟩ := aux_decl_110 _ 1 (one_mem (aux_sym_9224 A)) (one_mul 1) z trace_one
  exact ⟨Λ, inferInstance, ε, a, b, fun i => (c i).1, d⟩
end
variable {l : ℕ} [Fact l.Prime] {𝒢 : Set (Matrix ι ι ℚ_[l])} {n n' a a' x y e : Matrix ι ι ℚ_[l]}
theorem AuxStruct196.aux_sym_82 (h : AuxStruct196 𝒢 n n') (p : AuxNs51 (Algebra.adjoin ℚ_[l] 𝒢) e) : (n * e + (1 - e)).det ≠ 0 :=
  (aux_ne_zero_lem_551 p h.m' (by rw [h.i, one_mul])).1
theorem AuxStruct196.aux_sym_344 (h : AuxStruct196 𝒢 n n') (k : AuxStruct196 𝒢 a a') (p : AuxNs51 (Algebra.adjoin ℚ_[l] 𝒢) e) : aux_sym_3087 e (n * a) = aux_sym_3087 e n + aux_sym_3087 e a :=
  aux_lem_7907 p k.m (h.aux_sym_82 p) (k.aux_sym_82 p)
theorem aux_lem_15538 {c : ℚ_[l]} (h : c ∈ PadicInt.subring l) (m : x ∈ padicMatrixSubringDef l) : c • x ∈ padicMatrixSubringDef l :=
  fun i j => (PadicInt.subring l).mul_mem h (m i j)
def aux_sym_7932 (𝒢 : Set (Matrix ι ι ℚ_[l])) : Set (Matrix ι ι ℚ_[l]) := {n | (∃ n', AuxStruct196 𝒢 n n') ∧ aux_sym_5800 n}
structure aux_sym_5268 (𝒢 : Set (Matrix ι ι ℚ_[l])) {Λ : Type} [Fintype Λ] (ε : Λ → Matrix ι ι ℚ_[l]) : Prop where
  id : AuxNs176 (Algebra.adjoin ℚ_[l] 𝒢) ε
  du : ∃ b b' : ι × ι → Matrix ι ι ℚ_[l], aux_sym_574 (Algebra.adjoin ℚ_[l] 𝒢).toSubmodule b b'
  aux_sym_2926 : ∃ s : ℕ, ∀ o ∈ Submonoid.closure 𝒢, aux_sym_9445 s o
variable {Λ : Type} [Fintype Λ] {ε : Λ → Matrix ι ι ℚ_[l]} (L : aux_sym_5268 𝒢 ε)
include L
theorem aux_sym_5268.aux_sym_4440 : ∃ s : ℕ, ∀ n n', AuxStruct196 𝒢 n n' → (∀ i, 0 ≤ aux_sym_3087 (ε i) n) → aux_sym_9445 s n := by
  obtain ⟨b, b', d⟩ := L.du
  obtain ⟨s₀, o⟩ := L.aux_sym_2926
  choose s h using fun i => aux_lem_4388 (L.id.pm i) d (Algebra.adjoin_eq_span _ _) s₀
  refine ⟨∑ i, s i, fun n n' k v => ?_⟩
  rw [aux_sym_9445, ← mul_one n, ← L.id.sum, Finset.mul_sum, Finset.smul_sum]
  exact sum_mem fun i m => aux_lem_25928 (h i n k.m n' k.m' k.i (fun a m => o _ (k.aux_decl_224 m)) (v i))
    (Int.ofNat_le.2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) m))
theorem aux_sym_5268.aux_decl_11 (h : AuxStruct196 𝒢 n n') : aux_sym_5800 n ↔ ∀ i, 0 ≤ aux_sym_3087 (ε i) n := by
  refine ⟨fun k i => le_of_det_lem_15 (L.id.pm i) h.m (h.aux_sym_82 (L.id.pm i)) k, fun v => L.aux_sym_4440.imp fun s b k => ?_⟩
  suffices H : AuxStruct196 𝒢 (n ^ k) (n' ^ k) ∧ ∀ i, 0 ≤ aux_sym_3087 (ε i) (n ^ k) from b _ _ H.1 H.2
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact ⟨aux_lem_32397 (one_mem _) (one_mem _) (one_mul 1), fun i => by simp [aux_sym_3087]⟩
  | succ k ih =>
    rw [pow_succ, pow_succ']
    exact ⟨ih.1.mul h, fun i => by rw [ih.1.aux_sym_344 h (L.id.pm i)]; exact add_nonneg (ih.2 i) (v i)⟩
theorem aux_sym_5268.aux_sym_176 : ∃ s : ℕ, ∀ x ∈ Submonoid.closure (𝒢 ∪ aux_sym_7932 𝒢), aux_sym_9445 s x := by
  obtain ⟨s, b⟩ := L.aux_sym_4440
  obtain ⟨s₀, o⟩ := L.aux_sym_2926
  have n1 : AuxStruct196 𝒢 1 1 ∧ ∀ i, 0 ≤ aux_sym_3087 (ε i) 1 := ⟨aux_lem_32397 (one_mem _) (one_mem _) (one_mul 1), fun i => by simp [aux_sym_3087]⟩
  refine ⟨s + s₀, fun x m => ?_⟩
  obtain ⟨n, n', h, w, k, rfl⟩ : ∃ n n', (AuxStruct196 𝒢 n n' ∧ ∀ i, 0 ≤ aux_sym_3087 (ε i) n) ∧ ∃ w ∈ Submonoid.closure 𝒢, x = n * w := by
    induction m using Submonoid.closure_induction with
    | mem g m =>
      obtain m | ⟨⟨n', a⟩, c⟩ := m
      exacts [⟨1, 1, n1, g, Submonoid.subset_closure m, (one_mul g).symm⟩, ⟨g, n', ⟨a, (L.aux_decl_11 a).1 c⟩, 1, one_mem _, (mul_one g).symm⟩]
    | one => exact ⟨1, 1, n1, 1, one_mem _, (one_mul 1).symm⟩
    | mul x y _ _ a c =>
      obtain ⟨n, n', h, w, k, rfl⟩ := a
      obtain ⟨u, u', h', w', k', rfl⟩ := c
      exact ⟨_, _, ⟨h.1.mul h'.1, fun i => by rw [h.1.aux_sym_344 h'.1 (L.id.pm i)]; exact add_nonneg (h.2 i) (h'.2 i)⟩, _,
        mul_mem (h'.1.symm.aux_decl_224 k) k', by simp only [mul_assoc, ← mul_assoc u u', h'.1.i, one_mul]⟩
  exact_mod_cast aux_lem_11898 (b n n' h.1 h.2) (o w k)
theorem aux_sym_5268.aux_sym_205 : ∃ f : Matrix ι ι ℚ_[l] → Fin (Fintype.card ι) → Fin (Fintype.card ι + 1), ∀ n n' u u', AuxStruct196 𝒢 n n' → AuxStruct196 𝒢 u u' →
    f n = f u → ∃ a ∈ aux_sym_9224 (Algebra.adjoin ℚ_[l] 𝒢), ∃ k', a * (n * u') * k' = 1 ∧ a * (n * u') ∈ aux_sym_7932 𝒢 ∧ k' ∈ aux_sym_7932 𝒢 := by
  classical
  choose d d0 d1 _ d2 using fun i => det_trace_ne_zero_lem (L.id.pm i)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (L.id.card.trans_eq (Fintype.card_fin _).symm)
  have r : ∀ i (t : ℤ), 0 ≤ t % d i ∧ t % d i < d i := fun i t =>
    ⟨Int.emod_nonneg _ (by have := d0 i; omega), Int.emod_lt_of_pos _ (by have := d0 i; omega)⟩
  refine ⟨fun n => Function.extend j (fun i => ⟨(aux_sym_3087 (ε i) n % d i).toNat, by have := r i (aux_sym_3087 (ε i) n); have := d1 i; omega⟩) 0,
    fun n n' u u' h k e => ?_⟩
  have w := h.mul k.symm
  have : ∀ i, ∃ t : ℤ, aux_sym_3087 (ε i) (n * u') = d i * t := fun i => by
    have := congrFun e (j i)
    simp only [j.injective.extend_apply, Fin.mk.injEq] at this
    rw [h.aux_sym_344 k.symm (L.id.pm i), eq_neg_of_add_eq_zero_right (aux_eq_zero_lem_894 (L.id.pm i) k.m' (by rw [k.i, one_mul])), ← sub_eq_add_neg]
    exact Int.ModEq.dvd (by have := r i (aux_sym_3087 (ε i) n); have := r i (aux_sym_3087 (ε i) u); unfold Int.ModEq; omega)
  choose t ht using this
  have c : ∀ c : Λ → ℚ_[l], ∑ i, c i • ε i ∈ aux_sym_9224 (Algebra.adjoin ℚ_[l] 𝒢) ∧ ∀ i, (∑ i, c i • ε i) * ε i = c i • ε i := fun c =>
    ⟨sum_mem fun i _ => Subalgebra.smul_mem _ (L.id.pm i).1 _, fun i => by
      rw [Finset.sum_mul, Finset.sum_eq_single i (fun j _ n => by rw [smul_mul_assoc, L.id.aux_sym_4253 n, smul_zero]) (by simp),
        smul_mul_assoc, (L.id.pm i).2.1]⟩
  have q := (aux_lem_32397 (c fun i => l ^ (-t i)).1 (c fun i => l ^ t i).1.1 (by
    rw [Finset.mul_sum, ← L.id.sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_smul_comm, (c _).2, smul_smul, ← zpow_add₀ aux_sym_7933, add_neg_cancel, _root_.zpow_zero, one_smul])).mul w
  have z : ∀ i, aux_sym_3087 (ε i) ((∑ i, (l : ℚ_[l]) ^ (-t i) • ε i) * (n * u')) = 0 := fun i => by
    rw [aux_sym_3087, ← (c _).1.2 _ w.m, mul_assoc, (c _).2, mul_smul_comm, ← smul_mul_assoc, ← aux_sym_3087, (d2 i _ _ w.m (w.aux_sym_82 (L.id.pm i))).2, ht]
    ring
  exact ⟨_, (c _).1, _, q.i, ⟨⟨_, q⟩, (L.aux_decl_11 q).2 fun i => (z i).ge⟩, ⟨_, q.symm⟩, (L.aux_decl_11 q.symm).2 fun i => by
    have := aux_eq_zero_lem_894 (L.id.pm i) q.m' (by rw [q.i, one_mul])
    rw [z, zero_add] at this; exact this.ge⟩
variable (G : ∀ ⦃x⦄, x ∈ aux_sym_7932 𝒢 → x ∈ padicMatrixSubringDef l)
include G
theorem aux_sym_5268.aux_sym_8265 (i : Λ) (m : x ∈ aux_sym_9224 (Algebra.adjoin ℚ_[l] 𝒢)) (n : (x * ε i + (1 - ε i)).det ≠ 0) (v : 0 ≤ aux_sym_3087 (ε i) x) :
    x * ε i ∈ padicMatrixSubringDef l := by
  obtain ⟨b, b', d⟩ := L.du
  have p := L.id.pm i
  have k : ∀ x ∈ aux_sym_9224 (Algebra.adjoin ℚ_[l] 𝒢), (x * ε i + (1 - ε i)).det ≠ 0 → 0 ≤ aux_sym_3087 (ε i) x → x * ε i + (1 - ε i) ∈ padicMatrixSubringDef l :=
    fun x m n v => by
      have e : (x * ε i + (1 - ε i)) * ε i = x * ε i := by rw [add_mul, sub_mul, mul_assoc, p.2.1, one_mul, sub_self, add_zero]
      obtain ⟨y, aux_sym_2778, y2⟩ := p.aux_decl_130 d m fun z => p.2.2.1 (by
        rw [← nonsing_inv_mul_cancel_left _ (ε i) n.isUnit, e, z, mul_zero])
      have o : ∀ x ∈ aux_sym_9224 (Algebra.adjoin ℚ_[l] 𝒢), x * ε i + (1 - ε i) ∈ aux_sym_9224 (Algebra.adjoin ℚ_[l] 𝒢) := fun x m =>
        add_mem (mul_mem m p.1) (sub_mem (one_mem _) p.1)
      have q := (aux_lem_32397 (o y aux_sym_2778) (o x m).1 (by rw [← aux_lem_4168 p m.1, y2, p.2.1, add_sub_cancel])).symm
      refine G ⟨⟨_, q⟩, (L.aux_decl_11 q).2 fun j => ?_⟩
      by_cases z : i = j
      · rwa [← z, aux_sym_3087, e]
      · rw [aux_sym_3087, add_mul, sub_mul, mul_assoc, L.id.aux_sym_4253 z]; simp
  obtain ⟨r, -, -, -, r1⟩ := det_trace_ne_zero_lem p
  have u : 1 ≤ ‖(1 : ℚ_[l]) - l‖ := by
    have := Padic.nonarchimedean (1 - l : ℚ_[l]) l
    rw [sub_add_cancel, norm_one, le_max_iff] at this
    exact this.resolve_right (not_le.2 Padic.norm_p_lt_one)
  have := aux_lem_15538 (c := (1 - l)⁻¹) ((norm_inv _).trans_le (inv_le_one_of_one_le₀ u)) (sub_mem (k x m n v)
    (k _ (Subalgebra.smul_mem _ m _) (r1 1 x m.1 n).1 (by rw [(r1 1 x m.1 n).2]; positivity)))
  rwa [add_sub_add_right_eq_sub, _root_.zpow_one, smul_mul_assoc, show x * ε i - (l : ℚ_[l]) • (x * ε i) = (1 - l : ℚ_[l]) • (x * ε i) by
    rw [sub_smul, one_smul], inv_smul_smul₀ (norm_pos_iff.1 (one_pos.trans_le u))] at this
theorem aux_sym_5268.aux_decl_343 (m : x ∈ aux_sym_9224 (Algebra.adjoin ℚ_[l] 𝒢))
    (h : ∀ y ∈ aux_sym_9224 (Algebra.adjoin ℚ_[l] 𝒢), y ∈ padicMatrixSubringDef l → (y * x).trace ∈ PadicInt.subring l) (s : ℕ)
    (u : s = 1 ∨ ∀ i, (x * ε i + (1 - ε i)).det ≠ 0 → ∃ t : ℤ, aux_sym_3087 (ε i) ((l : ℚ_[l]) ^ t • x) = 0) :
    (((Fintype.card ι).factorial * l ^ s : ℕ) : ℚ_[l]) • x ∈ padicMatrixSubringDef l := by
  obtain ⟨b, b', d⟩ := L.du
  rw [← mul_one x, ← L.id.sum, Finset.mul_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  by_cases z : x * ε i = 0
  · rw [z, smul_zero]; exact zero_mem _
  have p := L.id.pm i
  obtain ⟨y, aux_sym_2778, y2⟩ := p.aux_decl_130 d m z
  obtain ⟨r, aux_sym_6612, r1, r2, aux_sym_1252⟩ := det_trace_ne_zero_lem p
  have e : y * x * ε i = ε i := by rw [y2, p.2.1]
  obtain ⟨n1, aux_sym_6544⟩ := aux_ne_zero_lem_551 p m.1 e
  have v := aux_eq_zero_lem_894 p m.1 e
  obtain ⟨t, t1, t2⟩ : ∃ t : ℤ, t * r + aux_sym_3087 (ε i) x ≤ 0 ∧ 0 ≤ (t + s) * r + aux_sym_3087 (ε i) x := by
    obtain rfl | u := u
    · have a := Int.ediv_mul_le (-aux_sym_3087 (ε i) x) (show (r : ℤ) ≠ 0 by omega)
      have b := Int.lt_ediv_add_one_mul_self (-aux_sym_3087 (ε i) x) (show (0 : ℤ) < r by omega)
      exact ⟨_, by linarith, by push_cast; linarith⟩
    · obtain ⟨t, a⟩ := u i aux_sym_6544
      rw [(aux_sym_1252 t x m.1 aux_sym_6544).2] at a
      exact ⟨t, a.le, by nlinarith [Int.natCast_nonneg (s * r)]⟩
  have k := h _ (mul_mem (Subalgebra.smul_mem _ aux_sym_2778 _) p.1) (L.aux_sym_8265 G i (Subalgebra.smul_mem _ aux_sym_2778 _) (aux_sym_1252 (-t) y aux_sym_2778.1 n1).1
    (by rw [(aux_sym_1252 (-t) y aux_sym_2778.1 n1).2]; linarith))
  rw [mul_assoc, ← p.1.2 x m.1, smul_mul_assoc, ← mul_assoc, e, trace_smul, r2, smul_eq_mul] at k
  obtain ⟨j, f⟩ := Nat.dvd_factorial aux_sym_6612 r1
  convert aux_lem_15538 (mul_mem k (natCast_mem _ j)) (L.aux_sym_8265 G i (Subalgebra.smul_mem _ m _) (aux_sym_1252 (t + s) x m.1 aux_sym_6544).1
    ((aux_sym_1252 (t + s) x m.1 aux_sym_6544).2 ▸ t2)) using 1
  rw [smul_mul_assoc, smul_smul, f, zpow_add₀ aux_sym_7933, _root_.zpow_neg, _root_.zpow_natCast]
  congr 1; have := zpow_ne_zero t (aux_sym_7933 (l := l)); push_cast; field_simp
theorem aux_sym_5268.aux_sym_4978 (P : aux_sym_3199.aux_sym_360 l) (i : Λ) (m : x ∈ aux_sym_9224 (Algebra.adjoin ℚ_[l] 𝒢)) (n : (x * ε i + (1 - ε i)).det ≠ 0)
    (h : ∀ a ∈ spectrum ℂ (x.map P.j), a ≠ 0 → ∃ t : ℤ, P.O.valuation a = P.O.valuation (l : ℂ) ^ t) :
    ∃ t : ℤ, aux_sym_3087 (ε i) ((l : ℚ_[l]) ^ t • x) = 0 := by
  obtain ⟨b, b', d⟩ := L.du
  have p := L.id.pm i
  obtain ⟨r, aux_sym_6612, -, -, aux_sym_1252⟩ := det_trace_ne_zero_lem p
  let f : Matrix ι ι ℚ_[l] →+* Matrix ι ι ℂ := P.j.mapMatrix
  have sp : ∀ {M : Matrix ι ι ℂ} {a : ℂ} {w}, w ≠ 0 → M *ᵥ w = a • w → a ∈ spectrum ℂ M := fun aux_sym_6643 e => by
    rw [← spectrum_toLin']
    exact (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 e, aux_sym_6643⟩).mem_spectrum
  obtain ⟨w, aux_sym_6643, aux_sym_3055, aux_sym_2416⟩ := aux_lem_32432 (Z := f '' aux_sym_9224 (Algebra.adjoin ℚ_[l] 𝒢)) (A := f (ε i)) (a := 1) (by
    rintro _ ⟨A, a, rfl⟩ _ ⟨B, b, rfl⟩; rw [← map_mul, b.2 A a.1, map_mul]) ⟨_, p.1, rfl⟩ (by
      obtain ⟨k, o⟩ : ∃ k, f (ε i) *ᵥ Pi.single k 1 ≠ 0 := by
        by_contra! z
        exact p.2.2.1 (Matrix.map_injective P.j.injective (show f _ = f 0 from ext_of_mulVec_single fun k => by
          rw [z, map_zero, zero_mulVec]))
      exact sp o (by rw [mulVec_mulVec, ← map_mul, p.2.1, one_smul]))
  have aux_sym_2124 : P.O.valuation (l : ℂ) < 1 := by
    rw [← inv_inv (l : ℂ), map_inv₀, inv_lt_one₀ (by simpa [pos_iff_ne_zero] using (Fact.out : l.Prime).ne_zero), ← not_le,
      P.O.valuation_le_one_iff, ← map_natCast P.j, ← map_inv₀, P.int, norm_inv, not_le]
    exact (one_lt_inv₀ (norm_pos_iff.2 aux_sym_7933)).2 Padic.norm_p_lt_one
  have v0 : P.O.valuation (l : ℂ) ≠ 0 := by simpa using (Fact.out : l.Prime).ne_zero
  have fs : ∀ (t : ℤ) M, f ((l : ℚ_[l]) ^ t • M) = (l : ℂ) ^ t • f M := fun t M => by ext; simp [f]
  have key : ∀ x ∈ aux_sym_9224 (Algebra.adjoin ℚ_[l] 𝒢), (x * ε i + (1 - ε i)).det ≠ 0 → ∀ a : ℂ, f x *ᵥ w = a • w →
      P.O.valuation a = 1 → aux_sym_3087 (ε i) x ≤ 0 := fun x m n a e v => by_contra fun c => by
    have k : ∀ k : ℕ, (x ^ k * ε i + (1 - ε i)).det ≠ 0 ∧ aux_sym_3087 (ε i) (x ^ k) = k * aux_sym_3087 (ε i) x ∧ f (x ^ k) *ᵥ w = a ^ k • w :=
      fun k => by
        induction k with
        | zero => simp [aux_sym_3087]
        | succ k ih =>
          rw [pow_succ, aux_lem_7907 p m.1 ih.1 n, aux_lem_4168 p m.1, det_mul, map_mul, ← mulVec_mulVec, e, mulVec_smul, ih.2.2, ih.2.1,
            smul_smul, pow_succ']
          exact ⟨mul_ne_zero ih.1 n, by push_cast; ring, rfl⟩
    have g := aux_sym_1252 (-1) _ (pow_mem m r).1 (k r).1
    have g := L.aux_sym_8265 G i (Subalgebra.smul_mem _ (pow_mem m r) _) g.1 (by rw [g.2, (k r).2.1]; nlinarith)
    have e' : f ((l : ℚ_[l]) ^ (-1 : ℤ) • x ^ r * ε i) *ᵥ w = ((l : ℂ)⁻¹ * a ^ r) • w := by
      rw [map_mul, ← mulVec_mulVec, aux_sym_3055, one_smul, fs, smul_mulVec, (k r).2.2, smul_smul, _root_.zpow_neg_one]
    obtain ⟨s, s0⟩ := Function.ne_iff.1 aux_sym_6643
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => P.O.valuation (w j)) ⟨s, Finset.mem_univ _⟩
    have : P.O.valuation ((l : ℂ)⁻¹ * a ^ r * w j) ≤ P.O.valuation (w j) := (congrArg _ (congrFun e' j)).ge.trans
      (P.O.valuation.map_sum_le fun u _ => by
        rw [map_mul]
        exact (mul_le_of_le_one_left' ((P.O.valuation_le_one_iff _).2 ((P.int _).2 (g j u)))).trans (hj u (Finset.mem_univ _)))
    rw [map_mul, map_mul, map_pow, v, one_pow, mul_one, map_inv₀, mul_le_iff_le_one_left
      (((Valuation.pos_iff _).2 s0).trans_le (hj s (Finset.mem_univ _))), inv_le_one₀ (zero_lt_iff.2 v0)] at this
    exact this.not_gt aux_sym_2124
  obtain ⟨y, aux_sym_2778, y2⟩ := p.aux_decl_130 d m fun z => p.2.2.1 (by
    rw [← nonsing_inv_mul_cancel_left _ (ε i) n.isUnit, z, zero_add, sub_mul, p.2.1, one_mul, sub_self, mul_zero])
  obtain ⟨a, aux_sym_10896⟩ := aux_sym_2416 _ ⟨x, m, rfl⟩
  obtain ⟨c, aux_sym_4538⟩ := aux_sym_2416 _ ⟨y, aux_sym_2778, rfl⟩
  have ac : a * c = 1 := smul_left_injective ℂ aux_sym_6643 (by
    change _ • w = _ • w; rw [← aux_sym_3055, ← y2, map_mul, ← mulVec_mulVec, aux_sym_10896, mulVec_smul, aux_sym_4538, smul_smul])
  obtain ⟨t, ht⟩ := h a (sp aux_sym_6643 aux_sym_10896) (left_ne_zero_of_mul_eq_one ac)
  have e : y * x * ε i = ε i := by rw [y2, p.2.1]
  have aux_sym_1323 := aux_sym_1252 (-t) x m.1 n
  have aux_sym_1492 := aux_sym_1252 t y aux_sym_2778.1 (aux_ne_zero_lem_551 p m.1 e).1
  have aux_sym_5336 := key _ (Subalgebra.smul_mem _ m _) aux_sym_1323.1 _ (by rw [fs, smul_mulVec, aux_sym_10896, smul_smul])
    (by rw [map_mul, map_zpow₀, ht, ← zpow_add₀ v0, neg_add_cancel, _root_.zpow_zero])
  have aux_sym_5555 := key _ (Subalgebra.smul_mem _ aux_sym_2778 _) aux_sym_1492.1 _ (by rw [fs, smul_mulVec, aux_sym_4538, smul_smul])
    (by rw [map_mul, map_zpow₀, ← ht, ← map_mul, ac, map_one])
  exact ⟨-t, by linarith [aux_sym_1323.2, aux_sym_1492.2, aux_eq_zero_lem_894 p m.1 e]⟩

end aux_sym_6671.aux_sym_4958
