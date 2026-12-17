import Proofs.MvPolynomial.MvpolyMatrixFinrank28
import Proofs.Norm.NormLe3
import Proofs.MvPolynomial.MvpolySubmoduleComplexLe

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_4729.aux_sym_5021
open aux_sym_6671 Matrix Finset MvPolynomial aux_sym_4729.AuxNs924
open aux_sym_6671.Top (aux_sym_6424)
open aux_sym_4729.K.AuxNs366 (aux_sym_1298 aux_sym_8548 aux_lem_6471 aux_lem_10622 aux_lem_5573)
variable {F G : Sc} {R R' k n : ℕ} {σ τ υ ι K K' : Type} {L : MatrixSumStruct n} {D : AuxStruct54} {E : aux_sym_6424}

theorem aux_sym_5572 (g : AuxStruct114 F) (R : ℕ) (h : k ≤ 9 := by omega) : A k R ≤ F R := (aux_lem_29977 h R).trans (g.le R)
theorem aux_sym_4613 (g : AuxStruct114 F) (R : ℕ) : R ≤ F R := aux_sym_5572 g R (k := 0)
theorem aux_sym_8675 (g : AuxStruct114 F) (b : aux_sym_6058 R) : aux_sym_6058 (F R) := b.trans (aux_sym_4613 g R)
theorem aux_le_lem_6280 (g : AuxStruct114 F) (b : aux_sym_6058 R) (h : k ≤ 16384 := by omega) : aux_sym_9569^[k] R ≤ F R := (aux_le_lem_5047 b h).trans (aux_sym_5572 g R)
theorem up (g : AuxStruct114 F) (R j k : ℕ) (h : j ≤ k := by omega) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (aux_sym_4613 g) h R
theorem aux_sym_3013 (g : AuxStruct114 F) (b : aux_sym_6058 R) (k : ℕ) : aux_sym_6058 (F^[k] R) := b.trans (up g R 0 k)
theorem aux_sym_10637.aux_sym_333 (h : aux_sym_10637 F G) (R k : ℕ) (l : k ≤ 99 := by omega) : F^[k] R ≤ G R := (up h.1 R k 99).trans (h.2 R)
theorem aux_sym_10637.aux_sym_6807 (h : aux_sym_10637 F G) (R : ℕ) : A 9 R ≤ G R := (h.1.le R).trans (h.aux_sym_333 R 1)
theorem aux_sym_6691 (b : aux_sym_6058 R) (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b

section
variable (l : R ≤ R')
include l
theorem aux_sym_8288.mono [CommRing K] {x : σ → K} (h : aux_sym_8288 R x) : aux_sym_8288 R' x := fun i => aux_sym_8505 (h i) l
theorem aux_sym_10453.mono [CommRing K] {M : Matrix σ τ K} (h : aux_sym_10453 R M) : aux_sym_10453 R' M := fun i j => aux_sym_8505 (h i j) l
theorem aux_sym_9112.mono (h : aux_sym_9112 R L) : aux_sym_9112 R' L := ⟨h.1.trans l, h.2.1.trans l, fun i j k => (h.2.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem aux_lem_32202 (h : aux_sym_2788 D R) : aux_sym_2788 D R' := ⟨h.1.trans l, (aux_sym_9112.mono l ⟨h.1, h.2.1⟩).2, fun j => aux_sym_8505 (h.2.2 j) l⟩
theorem aux_sym_5784.mono {U : aux_sym_5898 n} (h : aux_sym_5784 R U) : aux_sym_5784 R' U := le_trans h (Submodule.span_mono fun _ a => ⟨a.1, a.2.mono l⟩)
theorem AuxNs367.mono (h : AuxNs367 R E) : AuxNs367 R' E := le_trans h (IntermediateField.adjoin.mono _ _ _ fun _ a => ⟨a.1, aux_sym_8505 a.2 l⟩)
theorem aux_sym_5458.mono {J r U} {A : aux_sym_3535 r} {P : Lie.AuxNs2409 L J E A U} (h : aux_sym_5458 R P) : aux_sym_5458 R' P := ⟨h.1.mono l, fun i => (h.2 i).imp (.mono l) (.mono l)⟩
theorem AuxNs1705.mono {P} (h : AuxNs1705 R D E P) : AuxNs1705 R' D E P := ⟨aux_lem_32202 l h.1, h.2.1.mono l, h.2.2.imp fun _ a => ⟨a.1, fun j => (a.2 j).mono l⟩⟩
theorem AuxNs3660.mono {U} (h : AuxNs3660 R D U) : AuxNs3660 R' D U :=
  ⟨h.1.mono l, h.2.1, h.2.2.imp fun _ a => ⟨a.1.mono l, a.2.imp fun _ c => ⟨c.1.trans l, c.2⟩⟩⟩
theorem AuxNs3581.mono (h : AuxNs3581 R D) : AuxNs3581 R' D :=
  let ⟨s, J, j, E, r, A, P, a, b, c, d, e⟩ := h; ⟨aux_lem_32202 l s, J, j, E, r, A, P, a, b, c, d, e.mono l⟩
theorem AuxNs3992.mono {c 𝔱} (h : AuxNs3992 R D c 𝔱) : AuxNs3992 R' D c 𝔱 := ⟨aux_lem_32202 l h.1, h.2.1, h.2.2.1.mono l, h.2.2.2.mono l⟩
theorem AuxNs6845.mono {y t} (h : AuxNs6845 R D y t) : AuxNs6845 R' D y t := ⟨h.1, h.2.1.mono l, h.2.2.1.mono l, fun i => aux_sym_10453.mono l (h.2.2.2 i)⟩
theorem AuxNs3941.mono {t H φ c} (h : AuxNs3941 R D t H φ c) : AuxNs3941 R' D t H φ c := ⟨h.1, aux_lem_32202 l h.2.1, aux_sym_10453.mono l h.2.2.1, h.2.2.2.mono l⟩
variable {m : ℕ} {ρ : Fin D.n → aux_sym_5046 m ℚ} {ψ a : aux_sym_5046 m ℚ} {y : aux_sym_3583 D.n ℝ}
theorem AuxNs6530.mono {φ : Matrix (Fin D.n) (Fin k) ℚ} {e} (h : AuxNs6530 R ρ ψ a y φ e) : AuxNs6530 R' ρ ψ a y φ e :=
  ⟨h.1, aux_sym_10453.mono l h.2.1, h.2.2.imp fun _ a => ⟨fun i j => aux_sym_2248 (a.1 i j) l, a.2⟩⟩
theorem AuxNs3194.mono {z t e} (h : AuxNs3194 R ρ ψ a y z t e) : AuxNs3194 R' ρ ψ a y z t e :=
  let ⟨s1, s2, aux_sym_7098, aux_sym_9858, aux_sym_4813, aux_sym_2697⟩ := h.sz
  ⟨⟨h.aux_sym_10990.1, h.aux_sym_10990.2.mono l⟩, ⟨s1.trans l, fun i => aux_sym_10453.mono l (s2 i), aux_sym_10453.mono l aux_sym_7098, aux_sym_10453.mono l aux_sym_9858, aux_sym_4813.mono l, fun i => aux_sym_10453.mono l (aux_sym_2697 i)⟩, fun i =>
    let ⟨H, φ, c, y', t', p, q, u⟩ := h.sub i
    ⟨H, φ, c, y', t', p.mono l, q.mono l, fun j => let ⟨H', φ', c', e', p, q, v, w⟩ := u j; ⟨H', φ', c', e', p.mono l, q, v, w.mono l⟩⟩⟩
theorem aux_sym_2857.mono {t} (h : aux_sym_2857 R D y t) : aux_sym_2857 R' D y t := let ⟨m, ρ, ψ, a, z, e, d⟩ := h; ⟨m, ρ, ψ, a, z, e, d.mono l⟩
theorem AuxNs363.mono (h : AuxNs363 R D) : AuxNs363 R' D := let ⟨y, t, c⟩ := h; ⟨y, t, c.mono l⟩
theorem aux_sym_5292.mono [Fintype ι] {J} {ρ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_5183.aux_sym_9930 ι} (h : aux_sym_5292 R E D J ρ) : aux_sym_5292 R' E D J ρ :=
  ⟨aux_lem_32202 l h.1, h.2.1.mono l, h.2.2.1.mono l, h.2.2.2.1.trans l, fun k => (h.2.2.2.2 k).mono l⟩
end
theorem aux_iff_lem_965 : aux_sym_2788 D R ↔ aux_sym_9112 R D.L ∧ aux_sym_8288 R D.y₀ := ⟨fun h => ⟨⟨h.1, h.2.1⟩, aux_sym_1496.1 h.2.2⟩, fun h => ⟨h.1.1, h.1.2, aux_sym_1496.2 h.2⟩⟩
theorem AuxNs3660.aux_sym_6542 {U} (h : AuxNs3660 R D U) : Top.AuxNs3660 D U := let ⟨_, f, E, ⟨_, _, p, a, _⟩, r, _, c⟩ := h; ⟨f, E, p, a, r, c⟩
theorem AuxNs3581.aux_sym_6542 (h : AuxNs3581 R D) : aux_sym_10278.AuxNs3581 D := let ⟨_, J, j, E, r, A, P, a, b, c, d, _⟩ := h; ⟨J, j, E, r, A, P, a, b, c, d⟩
theorem aux_sym_2857.aux_sym_6542 {y t} (h : aux_sym_2857 R D y t) : aux_sym_10278.aux_sym_2857 D y t := let ⟨m, ρ, ψ, a, z, e, d⟩ := h; ⟨m, ρ, ψ, a, z, e, d.aux_sym_10990.1⟩
theorem AuxNs363.aux_sym_6542 (h : AuxNs363 R D) : aux_sym_10278.AuxNs363 D := let ⟨y, t, c⟩ := h; ⟨y, t, c.aux_sym_6542⟩

section
variable [CommRing K] [CommRing K'] {x y : K}
theorem aux_sym_2284 (f : K →+* K') (h : aux_sym_1701 R x) : aux_sym_1701 R (f x) := h.imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply f.toIntAlgHom x P).trans ((congrArg _ p.2.2.2).trans (map_zero _))⟩
theorem aux_sym_7484 (f : K →+* K') (i : Function.Injective f) (h : aux_sym_1701 R (f x)) : aux_sym_1701 R x := h.imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  i (((Polynomial.aeval_algHom_apply f.toIntAlgHom x P).symm.trans p.2.2.2).trans (map_zero f).symm)⟩
theorem aux_lem_14744 (b : aux_sym_6058 R) : aux_sym_1701 R (1 : K) := Int.cast_one (R := K) ▸ aux_lem_17504 (Int.ofNat_le.2 (aux_sym_6691 b (k := 1))) (aux_sym_6691 b)
theorem aux_le_lem_3384 {c : ℤ} (h : aux_sym_1701 R c) : |c| ≤ R := by
  simpa using ((aux_sym_1298 R c (aux_sym_2284 (Int.castRingHom ℂ) h)).2.2.2.2.2.2 c (by simp)).2
theorem aux_lem_11772 [DecidableEq σ] (b : aux_sym_6058 R) (i : σ) : aux_sym_8288 R (Pi.single i 1 : σ → K) := fun j => by
  rw [Pi.single_apply]; split_ifs; exacts [aux_lem_14744 b, aux_sym_738 (aux_sym_6691 b)]
theorem aux_sym_10453.map (f : K →+* K') {M : Matrix σ τ K} (h : aux_sym_10453 R M) : aux_sym_10453 R (M.map f) := fun i j => aux_sym_2284 f (h i j)
variable (g : AuxStruct114 F) (b : aux_sym_6058 R)
include g b
theorem aux_lem_11234 (h : aux_sym_1701 R x) (h' : aux_sym_1701 R y) : aux_sym_1701 (F R) (x + y) := aux_sym_8505 (aux_lem_16060 h h' (aux_sym_6691 b)) (aux_le_lem_6280 g b)
theorem aux_lem_2683 (h : aux_sym_1701 R x) (h' : aux_sym_1701 R y) : aux_sym_1701 (F R) (x * y) := aux_sym_8505 (aux_lem_24486 h h' (aux_sym_6691 b)) (aux_le_lem_6280 g b)
theorem aux_lem_21782 (h : aux_sym_1701 R x) (h' : aux_sym_1701 R y) : aux_sym_1701 (F R) (x - y) := by
  have := aux_lem_16060 (aux_sym_8505 h (aux_sym_2349 4 R)) (aux_lem_24486 (aux_lem_17504 (c := -1) (by simpa using aux_sym_6691 b (k := 1)) (aux_sym_6691 b)) h' (aux_sym_6691 b)) ((aux_sym_6691 b).trans (aux_sym_2349 4 R))
  rw [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at this
  exact aux_sym_8505 this (aux_le_lem_6280 g b (k := 8))
theorem aux_lem_2588 (h : aux_sym_1701 R x) : aux_sym_1701 (F R) (-x) := zero_sub x ▸ aux_lem_21782 g b (aux_sym_738 (aux_sym_6691 b)) h
theorem sum_mem_of_finset_lem_30 {s : Finset ι} {f : ι → K} (c : #s ≤ R) (h : ∀ a ∈ s, aux_sym_1701 R (f a)) : aux_sym_1701 (F R) (∑ a ∈ s, f a) := aux_sym_8505 (sum_mem_of_card_lem_2 c h) (aux_le_lem_6280 g b)
theorem prod_mem_of_finset_lem_21 {s : Finset ι} {f : ι → K} (c : #s ≤ R) (h : ∀ a ∈ s, aux_sym_1701 R (f a)) : aux_sym_1701 (F R) (∏ a ∈ s, f a) := aux_sym_8505 (prod_lem_103 c h) (aux_le_lem_6280 g b)
theorem sum_mem_of_finset_lem_21 {s : Finset ι} {u v : ι → K} (c : #s ≤ R) (h : aux_sym_8288 R u) (h' : aux_sym_8288 R v) : aux_sym_1701 (F R) (∑ a ∈ s, u a * v a) :=
  aux_sym_8505 (sum_mem_of_card_lem_2 (c.trans (aux_sym_2349 4 R)) fun a _ => aux_lem_24486 (h a) (h' a) (aux_sym_6691 b)) (aux_le_lem_6280 g b (k := 8))
theorem sum_mem_of_finset_lem_18 {s : Finset ι} {f : ι → σ → K} (c : #s ≤ R) (h : ∀ a ∈ s, aux_sym_8288 R (f a)) : aux_sym_8288 (F R) (∑ a ∈ s, f a) := fun i =>
  (Finset.sum_apply i s f).symm ▸ sum_mem_of_finset_lem_30 g b c fun a m => h a m i
theorem sum_mem_of_matrix_finset_lem {s : Finset ι} {f : ι → Matrix σ τ K} (c : #s ≤ R) (h : ∀ a ∈ s, aux_sym_10453 R (f a)) : aux_sym_10453 (F R) (∑ a ∈ s, f a) := fun i j =>
  (Matrix.sum_apply i j s f).symm ▸ sum_mem_of_finset_lem_30 g b c fun a m => h a m i j
theorem of_matrix_card_lem_8 [Fintype τ] (c : Fintype.card τ ≤ R) {M : Matrix σ τ K} {v : τ → K} (h : aux_sym_10453 R M) (h' : aux_sym_8288 R v) : aux_sym_8288 (F R) (M *ᵥ v) :=
  fun i => sum_mem_of_finset_lem_21 g b c (h i) h'
theorem aux_lem_2140 [Fintype τ] (c : Fintype.card τ ≤ R) {M : Matrix σ τ K} {N : Matrix τ υ K} (h : aux_sym_10453 R M) (h' : aux_sym_10453 R N) : aux_sym_10453 (F R) (M * N) :=
  fun i j => sum_mem_of_finset_lem_21 g b c (h i) (h' · j)
theorem det_lem_22 [Fintype τ] [DecidableEq τ] (c : Fintype.card τ ≤ R) {M : Matrix τ τ K} (h : aux_sym_10453 R M) : aux_sym_1701 (F R) M.det := by
  rw [det_apply']
  refine aux_sym_8505 (sum_mem_of_card_lem_2 (R := aux_sym_9569^[8] R) ?_ fun p _ => aux_lem_24486 (aux_lem_17504 ?_ ((aux_sym_6691 b).trans (aux_sym_2349 4 R))) (prod_lem_103 c fun i _ => h _ i)
    ((aux_sym_6691 b).trans (aux_sym_2349 4 R))) (aux_le_lem_6280 g b (k := 12))
  · rw [card_univ, Fintype.card_perm]
    exact ((Nat.factorial_le c).trans (aux_lem_14268 R)).trans (aux_lem_25700 (k := 1) (by omega) R)
  · rw [Int.isUnit_iff_abs_eq.1 (Units.isUnit _)]
    exact Int.ofNat_le.2 ((aux_sym_6691 b (k := 1)).trans (aux_sym_2349 4 R))
theorem aux_le_lem_439 (h : k ≤ R) : 3 ^ k ≤ F R := (aux_sym_32 ((aux_sym_6691 b).trans (Nat.le_add_right _ _)) (h.trans (Nat.le_add_right _ _))).trans (aux_le_lem_6280 g b (k := 1))
theorem aux_sym_5847 (h : k ≤ R) (h' : n ≤ R) : k + n ≤ F R := le_trans (show _ ≤ aux_sym_9569 R by nlinarith [aux_le_lem_4 R]) (aux_le_lem_6280 g b (k := 1))
omit b
theorem aux_sym_8405 (s : aux_sym_9112 R L) {v : aux_sym_3583 n K} (h : aux_sym_8288 R v) : aux_sym_10453 (F R) (ad L K v) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact sum_mem_of_finset_lem_21 g s.1 ((card_fin n).trans_le s.2.1) h fun a => aux_lem_17504 (s.2.2 a i j) (aux_sym_6691 s.1)
theorem aux_lem_1749 (s : aux_sym_9112 R L) {v w : aux_sym_3583 n K} (h : aux_sym_8288 R v) (h' : aux_sym_8288 R w) : aux_sym_8288 (F (F R)) (ad L K v *ᵥ w) :=
  of_matrix_card_lem_8 g (aux_sym_8675 g s.1) (((Fintype.card_fin n).trans_le s.2.1).trans (aux_sym_4613 g R)) (aux_sym_8405 g s h) (h'.mono (aux_sym_4613 g R))
theorem aux_lem_4616 (s : aux_sym_9112 R L) : aux_sym_10453 (F^[3] R) (aux_sym_9261 L K) := fun i j => by
  have c := fun k => ((Fintype.card_fin n).trans_le s.2.1).trans (up g R 0 k)
  have := aux_sym_6671.L.trace_eq_lem_82 (L := L) (R := K) (Pi.single i 1) (Pi.single j 1)
  rw [single_one_dotProduct, mulVec_single_one] at this
  exact (show aux_sym_9261 L K i j = _ from this) ▸ sum_mem_of_finset_lem_30 g (aux_sym_3013 g s.1 2) (c 2) fun a _ =>
    aux_lem_2140 g (aux_sym_8675 g s.1) (c 1) (aux_sym_8405 g s (aux_lem_11772 s.1 i)) (aux_sym_8405 g s (aux_lem_11772 s.1 j)) a a
end
theorem linear_map_of_matrix_lem {m : ℕ} {φ : Matrix (Fin n) (Fin m) ℚ} (h : AuxNs4330 R φ) : aux_sym_5784 R (LinearMap.range φ.mulVecLin) :=
  (range_mulVecLin φ).le.trans (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨⟨Pi.single j 1, mulVec_single_one φ j⟩, (h · j)⟩))

end aux_sym_4729.aux_sym_5021
