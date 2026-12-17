import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix74
import Proofs.MvPolynomial.MvpolySubmoduleComplexLe
import Proofs.Norm.NormLe3
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleIff3
import Proofs.IntermediateField.IntermediateFieldPolyMatrix30

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5021.AuxNs5482
open aux_sym_6671 Matrix Complex aux_sym_6671.L aux_sym_6671.Lie aux_sym_6671.LT.A aux_sym_4729.AuxNs924 Submodule
variable {F G : Sc} {R R' k n r : ℕ} {L : MatrixSumStruct n} {J : aux_sym_3583 n ℝ} {E : Top.aux_sym_6424} {M : aux_sym_3535 r} {U : aux_sym_5898 n} {x y : aux_sym_3583 n ℂ} {z : ℂ}

theorem aux_sym_6691 (b : aux_sym_6058 R) (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b
theorem aux_sym_624 (g : AuxStruct114 F) (R : ℕ) : A 1 R ≤ F R := (aux_lem_29977 (by omega) R).trans (g.le R)
theorem aux_sym_4613 (g : AuxStruct114 F) (R : ℕ) : R ≤ F R := (aux_le_lem_2368 1 R).trans (aux_sym_624 g R)
theorem aux_sym_6514 (g : AuxStruct114 F) (b : aux_sym_6058 R) (k : ℕ) (h : k ≤ 16384 := by omega) : aux_sym_9569^[k] R ≤ F R := (aux_le_lem_5047 b h).trans (aux_sym_624 g R)
theorem up (g : AuxStruct114 F) (R j k : ℕ) (h : j ≤ k := by omega) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (aux_sym_4613 g) h R
theorem aux_lem_28825 {σ K : Type} [CommRing K] {x : σ → K} (h : aux_sym_8288 R x) (l : R ≤ R') : aux_sym_8288 R' x := fun i => aux_sym_8505 (h i) l
theorem aux_sym_6578 (h : aux_sym_9112 R L) (l : R ≤ R') : aux_sym_9112 R' L := ⟨h.1.trans l, h.2.1.trans l, fun i j k => (h.2.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem aux_sym_9592 {K : Type} [CommRing K] (f : K →+* ℂ) (i : Function.Injective f) {x : K} : aux_sym_1701 R (f x) ↔ aux_sym_1701 R x :=
  exists_congr fun P => by rw [show Polynomial.aeval (f x) P = f _ from Polynomial.aeval_algHom_apply f.toIntAlgHom x P, map_eq_zero_iff f i]
theorem aux_lem_27691 (σ : aux_sym_5908) (h : aux_sym_1701 R z) : aux_sym_1701 R (σ z) := (aux_sym_9592 σ.toRingHom σ.injective).2 h
open Polynomial in
theorem aux_lem_13968 (l : 2 ≤ R) : aux_sym_1701 R I := by
  refine ⟨.X ^ 2 + .C 1, (monic_X_pow_add_C (1 : ℤ) two_ne_zero).ne_zero, by rwa [natDegree_X_pow_add_C], fun i => ?_, by simp⟩
  rw [coeff_add, coeff_X_pow, coeff_C, abs_le]
  split_ifs <;> omega
theorem aux_decl_262 {u v : Fin n → ℂ} (l : 2 ≤ R) (c : n ≤ R) (h : aux_sym_8288 R u) (h' : aux_sym_8288 R v) : aux_sym_1701 (aux_sym_9569^[8] R) (∑ a, u a * v a) :=
  sum_mem_of_card_lem_2 (R := aux_sym_9569^[4] R) (((Finset.card_fin n).trans_le c).trans (aux_sym_2349 4 R)) fun a _ => aux_lem_24486 (h a) (h' a) l
theorem aux_lem_19021 (s : aux_sym_9112 R L) (h : aux_sym_8288 R x) : aux_sym_10453 (aux_sym_9569^[8] R) (ad L ℂ x) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact aux_decl_262 (aux_sym_6691 s.1) s.2.1 h fun a => aux_lem_17504 (s.2.2 a i j) (aux_sym_6691 s.1)
theorem aux_lem_16305 (s : aux_sym_9112 R L) (h : aux_sym_8288 R x) (h' : aux_sym_8288 R y) : aux_sym_8288 (aux_sym_9569^[16] R) (B L x y) := fun i =>
  aux_decl_262 (R := aux_sym_9569^[8] R) ((aux_sym_6691 s.1).trans (aux_sym_2349 8 R)) (s.2.1.trans (aux_sym_2349 8 R)) (aux_lem_19021 s h i) (aux_lem_28825 h' (aux_sym_2349 8 R))
theorem aux_sym_4680 (s : aux_sym_9112 R L) {W : Submodule ℂ (aux_sym_3583 n ℂ)} (w : Lie.Sub L W) : ∃ k ≤ n, Lie.Sub L (span ℂ {x ∈ W | aux_sym_8288 (aux_sym_9569^[16 * k] R) x}) := by
  by_contra! c
  have : ∀ k ≤ n + 1, k ≤ Module.finrank ℂ (span ℂ {x ∈ W | aux_sym_8288 (aux_sym_9569^[16 * k] R) x}) := fun k => by
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih =>
      refine fun l => (ih (by omega)).trans_lt (finrank_lt_finrank_of_lt (lt_of_le_of_ne (span_mono fun x a =>
        ⟨a.1, aux_lem_28825 a.2 (aux_lem_25700 (by omega) R)⟩) fun e => c k (by omega) fun x a y b => e.ge ?_))
      refine (span_le (p := comap ((B L).flip y) (span ℂ {x ∈ W | aux_sym_8288 (aux_sym_9569^[16 * (k + 1)] R) x}))).2 (fun x a => ?_) a
      refine (span_le (p := comap (B L x) (span ℂ {x ∈ W | aux_sym_8288 (aux_sym_9569^[16 * (k + 1)] R) x}))).2
        (fun y b => subset_span ⟨w x a.1 y b.1, ?_⟩) b
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]
      exact aux_lem_16305 (aux_sym_6578 s (aux_sym_2349 _ R)) a.2 b.2
  exact absurd (((this _ le_rfl).trans (finrank_le _)).trans_eq (Module.finrank_fin_fun ℂ)) (by omega)
theorem det_lem_24 (c : aux_sym_7490 M) : M.det ≠ 0 := fun z => by
  obtain ⟨d, -, p⟩ := c.pos
  obtain ⟨v, a, e⟩ := exists_vecMul_eq_zero_iff.2 z
  exact (p.dotProduct_mulVec_pos a).ne' (by rw [star_trivial, dotProduct_mulVec, ← vecMul_vecMul, e, zero_vecMul, zero_dotProduct])
variable (P : AuxNs2409 L J E M U)
include P
theorem aux_le_lem_32 : r ≤ n := by
  have t := aux_sym_9805 P
  have li : LinearIndependent ℂ fun j => B L (P.e j) (P.f j) := Fintype.linearIndependent_iff.2 fun c z => congrFun
    (eq_zero_of_mulVec_eq_zero (M := (Int.castRingHom ℂ).mapMatrix M)
      (by rw [← RingHom.map_det]; exact Int.cast_ne_zero.2 (det_lem_24 P.aux_sym_1814.1)) (funext fun i => by
        have := congrArg (B L · (P.e i)) z
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, t.he, smul_smul, ← Finset.sum_smul, map_zero,
          LinearMap.zero_apply] at this
        exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans ((smul_eq_zero.1 this).resolve_right (t.e0 i))))
  simpa using li.fintype_card_le_finrank
theorem aux_lem_4078 (h : J ∈ aux_sym_8060 L) (a : x ∈ aux_sym_13 U) (b : ∀ σ i, B L x (S σ (P.e i)) = 0) : x = 0 := by
  have s : Lie.Sub L (aux_sym_13 U) := P.gen.1.1
  have aux_sym_5495 := fun σ i => aux_mem_lem_754 σ _ (aux_le_lem_3582 P (aux_mem_lem_1976 i))
  refine aux_sym_115 h (aux_mem_lem_754 aux_sym_4629) (fun w a => (gen P (aux_sym_1508 s s (aux_sym_135 J)) (fun σ i => ⟨aux_sym_5495 σ i,
    mem_comap.2 (by rw [aux_sym_4448]; exact smul_mem _ _ (aux_sym_5495 σ i))⟩) a).2) x a fun u c => ?_
  have k : ∀ u ∈ aux_sym_13 U, ∀ y, toBilin' (aux_sym_9261 L ℂ) x (B L u y) = 0 := fun u c y => by
    rw [toBilin'_apply', complex_eq_lem_416, ← neg_eq_zero, ← aux_eq_lem_8861, ← complex_eq_lem_416, aux_sym_144,
      show B L x u = 0 from (gen P (aux_sym_1508 s aux_lem_33340 x) (fun σ i => ⟨aux_sym_5495 σ i, b σ i⟩) c).2, neg_zero, zero_dotProduct]
  refine (toBilin'_apply' _ _ _).symm.trans (gen P (W := aux_sym_13 U ⊓ LinearMap.ker (toBilin' (aux_sym_9261 L ℂ) x))
    (fun u d v e => ⟨s u d.1 v e.1, k u d.1 v⟩) (fun σ i => ⟨aux_sym_5495 σ i, ?_⟩) c).2
  have := k _ (aux_mem_lem_754 σ _ (aux_le_lem_3582 P (aux_mem_lem_252 (aux_mem_lem_1976 i) (aux_mem_lem_1644 i)))) (S σ (P.e i))
  rw [← aux_eq_lem_8101, (aux_sym_9805 P).aux_decl_116, eq_of_complex_lem_864, map_smul, map_ofNat] at this
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero
theorem aux_sym_2328 (h : J ∈ aux_sym_8060 L) (σ : aux_sym_5908) (i : Fin r) : |P.μ σ i| ≤ 1 := by
  obtain ⟨m, a, b⟩ := LT.aux_sym_7358 h (aux_ne_zero_lem_852 ((aux_sym_9805 P).e0 i)) (aux_sym_4448 P σ i)
  rwa [Int.cast_injective (mul_left_cancel₀ I_ne_zero b)]
theorem aux_lem_28930 (s : aux_sym_9112 R L) {i : Fin r} (h : aux_sym_8288 R (P.e i)) : aux_sym_8288 (aux_sym_9569^[40] R) (P.f i) := fun k => by
  have t := aux_sym_9805 P
  have l : ∀ j, 2 ≤ aux_sym_9569^[j] R := fun j => (aux_sym_6691 s.1).trans (aux_sym_2349 j R)
  have c : aux_sym_8288 R (S aux_sym_4629 (P.e i)) := fun k => aux_lem_27691 aux_sym_4629 (h k)
  obtain ⟨j, a⟩ := Function.ne_iff.1 (t.e0 i)
  have := aux_lem_24486 (aux_lem_24486 (aux_sym_8505 (aux_lem_16060 (h j) (h j) (l 0)) (aux_lem_25700 (l := 32) (by omega) R))
    (aux_lem_4805 (aux_lem_16305 (aux_sym_6578 s (aux_sym_2349 16 R)) (aux_lem_16305 s h c) (aux_lem_28825 h (aux_sym_2349 16 R)) j)) (l 32)) (aux_sym_8505 (c k) (aux_sym_2349 36 R)) (l 36)
  rw [t.aux_sym_3644, map_smul, map_smul, LinearMap.smul_apply, t.aux_decl_116] at this
  have e : P.f i k = (P.e i j + P.e i j) * (P.c i * (2 * P.e i j))⁻¹ * (P.c i * P.f i k) := by
    have := t.aux_sym_65 i
    replace a : P.e i j ≠ 0 := a
    field_simp <;> ring
  exact (congrArg (aux_sym_1701 _) e).mpr this
omit P

theorem aux_lem_27420 (g : AuxStruct114 F) (h : ∀ R, aux_sym_8270 F R ≤ G R) (lin : aux_sym_556 F) (aux_sym_9323 : aux_sym_8373 F) : aux_sym_8800 G := fun D R J E r M U P s aux_sym_5952 _ p => by
  have t := aux_sym_9805 P
  have hp : J ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ aux_sym_5952
  have aux_sym_6553 : ∀ k, k ≤ 99 → F^[k] R ≤ G R := fun k l => (up g R k 99).trans (h R)
  have sl := fun k => aux_sym_6578 s (up g R 0 k)
  have aux_sym_3644 : ∀ σ i, aux_sym_8288 R (S σ (P.e i)) := fun σ i k => aux_lem_27691 σ ((p.2 i).1 k)
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := aux_sym_4680 s (W := aux_sym_13 U) P.gen.1.1
  have aux_sym_1247 : aux_sym_9569^[16 * k] R ≤ F^[2] R := ((aux_sym_4375.iterate _ (aux_sym_4613 g R)).trans (aux_le_lem_3538 (((mul_assoc 4 16 k).ge.trans
    (aux_sym_351 (aux_sym_6691 s.1) (aux_sym_5336.trans s.2.1))).trans (aux_sym_6514 g s.1 1)))).trans (aux_sym_624 g _)
  have sp : aux_sym_13 U ≤ span ℂ {x ∈ aux_sym_13 U | aux_sym_8288 (F^[2] R) x} := (gen P aux_sym_5555 fun σ i => subset_span
    ⟨aux_mem_lem_754 σ _ (aux_le_lem_3582 P (aux_mem_lem_1976 i)), aux_lem_28825 (aux_sym_3644 σ i) (aux_sym_2349 _ R)⟩).trans (span_mono fun _ a => ⟨a.1, aux_lem_28825 a.2 aux_sym_1247⟩)
  refine ⟨aux_le_lem_32 P, fun i => ?_, le_trans ((aux_sym_9323 D _ U U (sl 2)).1 sp) (span_mono fun _ a => ⟨a.1, aux_lem_28825 a.2 (aux_sym_6553 3 (by omega))⟩), fun hj => ?_⟩
  · obtain ⟨k, a⟩ := Function.ne_iff.1 (t.aux_sym_1305 i)
    rw [(eq_mul_inv_iff_mul_eq₀ a).2 (congrFun (t.aux_sym_3644 i) k).symm]
    exact aux_sym_8505 (aux_lem_24486 (aux_sym_3644 aux_sym_4629 i k) (aux_lem_4805 ((p.2 i).2 k)) (aux_sym_6691 s.1)) ((aux_sym_6514 g s.1 4).trans (aux_sym_6553 1 (by omega)))
  obtain ⟨u, u1, aux_sym_8753, -⟩ := exists_fun_fin_finrank_span_eq ℂ {x ∈ aux_sym_13 U | aux_sym_8288 (F^[2] R) x}
  have c := ((finrank_le (span ℂ {x ∈ aux_sym_13 U | aux_sym_8288 (F^[2] R) x})).trans_eq (Module.finrank_fin_fun ℂ)).trans s.2.1
  obtain ⟨w, hw⟩ := (mem_span_range_iff_exists_fun ℂ).1 (aux_sym_8753.ge (sp (aux_lem_1289.2 hj)))
  have mv : ∀ w (q : aux_sym_5908 × Fin r × Fin D.n), (of (fun (q : aux_sym_5908 × Fin r × Fin D.n) a => B D.L (u a) (S q.1 (P.e q.2.1)) q.2.2) *ᵥ w) q =
      B D.L (∑ a, w a • u a) (S q.1 (P.e q.2.1)) q.2.2 := fun w q => by
    simp only [mulVec, dotProduct, of_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  obtain ⟨v, v1, v2, -⟩ := ((lin (F^[3] R) _ _ _ (fun q : aux_sym_5908 × Fin r × Fin D.n => B D.L (aux_sym_135 J) (S q.1 (P.e q.2.1)) q.2.2) ⊤ (sl 3).1
    (((Fintype.card_fin _).trans_le c).trans (up g R 0 3))
    (fun q a => aux_sym_8505 (aux_lem_16305 (sl 2) (u1 a).2 (aux_lem_28825 (aux_sym_3644 _ _) (up g R 0 2)) q.2.2) (aux_sym_6514 g (sl 2).1 16)) fun q => by
      beta_reduce
      rw [aux_sym_4448 P]
      exact aux_sym_8505 (aux_lem_24486 (aux_lem_24486 (aux_lem_13968 (aux_sym_6691 s.1)) (aux_lem_17504 ((aux_sym_2328 P hp _ _).trans (Int.ofNat_le.2 (aux_sym_6691 s.1 (k := 1)))) (aux_sym_6691 s.1)) (aux_sym_6691 s.1))
        (aux_sym_8505 (aux_sym_3644 _ _ _) (aux_sym_2349 4 R)) ((aux_sym_6691 s.1).trans (aux_sym_2349 4 R))) ((aux_sym_6514 g s.1 8).trans (up g R 1 3))).1
    fun _ => ⟨trivial, fun _ => trivial⟩).2 w (funext fun q => (mv w q).trans (by rw [hw]))
  have e := sub_eq_zero.1 (aux_lem_4078 P hp (sub_mem (aux_lem_1289.2 hj) (sum_mem fun a (_ : a ∈ Finset.univ) => smul_mem _ (v a) (u1 a).1)) fun σ i => by
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact funext fun l => ((mv v (σ, i, l)).symm.trans (congrFun v1 _)).symm)
  refine fun l => (aux_sym_9592 ofRealHom ofReal_injective).1 ?_
  rw [show ofRealHom (J l) = ∑ a, v a * u a l from (congrFun e l).trans (Finset.sum_apply _ _ _)]
  exact aux_sym_8505 (aux_decl_262 (aux_sym_6691 (sl 4).1) (c.trans (up g R 0 4)) v2 fun a => aux_sym_8505 ((u1 a).2 l) (up g R 2 4))
    ((aux_sym_6514 g (sl 4).1 8).trans (aux_sym_6553 5 (by omega)))

theorem aux_sym_3010 (b : aux_sym_6058 R) : ∃ E, aux_sym_3590 E ∧ AuxNs367 R E ∧ ∀ l, aux_sym_1701 R l → (∀ σ : aux_sym_5908, star (σ l) = -σ l) → l ∈ E := by
  have m : ∀ l, aux_sym_1701 R l → (∀ σ : aux_sym_5908, star (σ l) = -σ l) → l ∈ IntermediateField.adjoin ℚ {l : ℂ | aux_sym_1701 R l ∧ ∀ σ : aux_sym_5908, star (σ l) = -σ l} :=
    fun l a c => IntermediateField.subset_adjoin ℚ _ (by exact ⟨a, c⟩)
  have : Finite {l : ℂ | aux_sym_1701 R l ∧ ∀ σ : aux_sym_5908, star (σ l) = -σ l} := (K.AuxNs366.aux_sym_4696 R _ b fun _ a => a.1).1
  refine ⟨IntermediateField.adjoin ℚ {l : ℂ | aux_sym_1701 R l ∧ ∀ σ : aux_sym_5908, star (σ l) = -σ l}, ⟨IntermediateField.finiteDimensional_adjoin fun l ⟨⟨P, k⟩, _⟩ => (IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective
    ⟨P, k.1, k.2.2.2⟩).isIntegral, ⟨I, m I (aux_lem_13968 (aux_sym_6691 b)) fun σ => ?_, by simp⟩, fun σ a k => ?_⟩,
    IntermediateField.adjoin.mono _ _ _ fun l a => ⟨m l a.1 a.2, a.1⟩, m⟩
  · obtain e | e := sq_eq_sq_iff_eq_or_eq_neg.1 (show σ I ^ 2 = I ^ 2 by rw [← map_pow, I_sq, map_neg, map_one]) <;> simp [e]
  induction k using IntermediateField.adjoin_induction with
  | mem a k => exact ⟨m _ (aux_lem_27691 σ k.1) fun τ => k.2 (σ.trans τ), by rw [k.2 σ, show star a = -a from k.2 (.refl ℂ), map_neg]⟩
  | algebraMap a => simp
  | add _ _ _ _ u v => exact ⟨map_add σ _ _ ▸ add_mem u.1 v.1, by simp only [star_add, map_add, u.2, v.2]⟩
  | inv _ _ u => exact ⟨map_inv₀ σ _ ▸ inv_mem u.1, by simp only [star_inv₀, map_inv₀, u.2]⟩
  | mul _ _ _ _ u v => exact ⟨map_mul σ _ _ ▸ mul_mem u.1 v.1, by simp only [star_mul', map_mul, u.2, v.2]⟩
end aux_sym_4729.aux_sym_5021.AuxNs5482

namespace aux_sym_4729.aux_sym_5021.AuxNs5482
open aux_sym_6671 Matrix Complex aux_sym_6671.L aux_sym_6671.Lie aux_sym_6671.LT aux_sym_4729.AuxNs924 Module
variable {F G : Sc} {R n : ℕ} {L : MatrixSumStruct n} {y : aux_sym_3583 n ℝ} {E : Top.aux_sym_6424}
def AuxNs6420 (F : Sc) : Prop := ∀ R n (M : aux_sym_5046 n ℂ) (l : ℂ) x, aux_sym_6058 R → n ≤ R → aux_sym_10453 R M → x ≠ 0 → M *ᵥ x = l • x → aux_sym_1701 (F R) l
variable (L y E) in
def aux_sym_3296 (H : Submodule ℂ (aux_sym_3583 n ℂ)) (Q : aux_sym_3583 n ℂ → Prop) : Prop := aux_sym_135 y ∈ H ∧ (∀ σ : ℂ ≃+* ℂ, ∀ x ∈ H, σ ∘ x ∈ H) ∧
  (∀ x ∈ H, ∀ z ∈ H, ad L ℂ x *ᵥ z = 0) ∧ (∀ z, (∀ x ∈ H, ad L ℂ x *ᵥ ad L ℂ x *ᵥ z = 0) → z ∈ H) ∧
  ∀ (β : aux_sym_3583 n ℂ →ₗ[ℂ] ℂ) z, z ≠ 0 → (∀ x ∈ H, ad L ℂ x *ᵥ z = β x • z) → ∃ w : aux_sym_3583 n ℂ, w ≠ 0 ∧ (∀ k, w k ∈ E) ∧ Q w ∧
    ∀ x ∈ H, ad L ℂ x *ᵥ w = β x • w ∧ ad L ℂ x *ᵥ star w = -β x • star w
theorem aux_exists_lem_347 (g : AuxStruct114 F) (ln : aux_sym_556 F) (ev : AuxNs6420 F) (s : aux_sym_9112 R L) (h : y ∈ aux_sym_8060 L) {a : aux_sym_5898 n} (a0 : aux_sym_5784 R a) (a1 : y ∈ aux_sym_4713 a)
    (a2 : ∀ z, z ∈ a ↔ ∀ x ∈ a, ad L ℚ x *ᵥ z = 0) : ∃ H E, aux_sym_3590 E ∧ AuxNs367 (F^[2] R) E ∧ aux_sym_3296 L y E H (aux_sym_8288 (F^[4] R)) := by
  have hc : ∀ x, x ∈ Submodule.span ℂ (aux_sym_5937 n '' a) ↔ ∀ t ∈ a, ad L ℂ (aux_sym_5937 n t) *ᵥ x = 0 := fun x =>
    (aux_sym_4674 (R := ℂ)).trans ⟨fun k t u => funext fun i => (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ =>
      congrFun ((aux_sym_10566 t ▸ alg_hom_eq_of_linear_map_lem_4 φ _ x :).trans ((a2 _).1 (k φ) t u)) i, fun k φ => (a2 _).2 fun t u => by
      rw [← alg_hom_eq_of_linear_map_lem_4, ← aux_sym_10566, k t u]; exact funext fun _ => φ.map_zero⟩
  have lin : ∀ (T : Set (aux_sym_3583 n ℚ)) (β : aux_sym_3583 n ℂ →ₗ[ℂ] ℂ) z, (∀ t ∈ T, ad L ℂ (aux_sym_5937 n t) *ᵥ z = β (aux_sym_5937 n t) • z) →
      ∀ x ∈ Submodule.span ℂ (aux_sym_5937 n '' T), ad L ℂ x *ᵥ z = β x • z := fun T β z k x u => (aux_eq_lem_10312 x z).trans
    ((Submodule.span_le (p := LinearMap.eqLocus (-(ad L ℂ z).mulVecLin) (β.smulRight z))).2
      (Set.image_subset_iff.2 fun t v => (aux_eq_lem_10312 _ z).symm.trans (k t v)) u)
  have ty : ∀ t ∈ a, ad L ℝ (aux_sym_8218 t) *ᵥ y = 0 := fun t u => aux_sym_10238 (W := ⊥) (fun x v => by
    rw [aux_eq_lem_7051, (a2 x).1 v t u]; exact funext fun _ => Rat.cast_zero) y a1
  have sk := fun t u x l => aux_sym_3752 (x := x) (l := l) h ((aux_eq_lem_10312 _ _).trans (neg_eq_zero.2 (ty t u)))
  simp only [← aux_eq_lem_16066] at sk
  have sl := fun k => aux_sym_6578 s (up g R 0 k)
  obtain ⟨E, cm, sf, m⟩ := aux_sym_3010 (sl 2).1
  refine ⟨_, E, cm, sf, (hc _).2 fun t u => by rw [aux_eq_lem_16066, complex_eq_lem_106, ← eq_of_matrix_lem_759, ty t u]; exact funext fun _ => ofReal_zero,
    fun σ x u => (hc _).2 fun t v => by rw [← aux_eq_lem_2510 σ, ← complex_eq_lem_235, (hc x).1 u t v]; exact funext fun _ => map_zero σ,
    fun x u z v => (lin _ 0 z (fun t k => ((hc z).1 v t k).trans (zero_smul ℂ z).symm) x u).trans (zero_smul ℂ z),
    fun z k => (hc z).2 fun t u => (sk t u z 0).2 (k _ (Submodule.subset_span ⟨t, u, rfl⟩)), fun β z d k => ?_⟩
  replace k := fun t u => k _ (Submodule.subset_span ⟨t, u, rfl⟩)
  have aux_sym_6198 : ∀ t, aux_sym_8288 R t → aux_sym_10453 (F R) (ad L ℂ (aux_sym_5937 n t)) := fun t u i =>
    aux_lem_28825 (aux_lem_19021 s (fun j => (aux_sym_9592 (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).2 (u j)) i) (aux_sym_6514 g s.1 8)
  have aux_sym_6682 : ∀ t ∈ a, aux_sym_8288 R t → aux_sym_1701 (F^[2] R) (β (aux_sym_5937 n t)) := fun t u v => ev _ _ _ _ _ (sl 1).1 (sl 1).2.1 (aux_sym_6198 t v) d (k t u)
  have e : ∀ t w, (ad L ℂ (aux_sym_5937 n t) + diagonal fun _ => -β (aux_sym_5937 n t)) *ᵥ w = 0 ↔ ad L ℂ (aux_sym_5937 n t) *ᵥ w = β (aux_sym_5937 n t) • w := fun t w => by
    rw [add_mulVec, diagonal_const_mulVec, neg_smul, add_neg_eq_zero]
  let N : Matrix ({t // t ∈ a ∧ aux_sym_8288 R t} × Fin n) (Fin n) ℂ := of fun q j => ad L ℂ (aux_sym_5937 n q.1) q.2 j + diagonal (fun _ => -β (aux_sym_5937 n q.1)) q.2 j
  have mv : ∀ w, N *ᵥ w = 0 ↔ ∀ t ∈ {t | t ∈ a ∧ aux_sym_8288 R t}, ad L ℂ (aux_sym_5937 n t) *ᵥ w = β (aux_sym_5937 n t) • w := fun w =>
    ⟨fun o t v => (e t w).1 (funext fun i => by exact congrFun o (⟨t, v⟩, i)),
      fun o => funext fun q => by exact congrFun ((e _ w).2 (o _ q.1.2)) q.2⟩
  have n1 : aux_sym_10453 (F^[3] R) N := fun q j => by
    refine aux_sym_8505 (aux_lem_16060 (R := F^[2] R) (aux_sym_8505 (aux_sym_6198 _ q.1.2.2 q.2 j) (up g R 1 2)) ?_ (aux_sym_6691 (sl 2).1)) (aux_sym_6514 g (sl 2).1 4)
    rw [diagonal_apply]
    split_ifs
    · rw [← (sk _ q.1.2.1 z _).1 d (k _ q.1.2.1)]
      exact aux_lem_27691 starRingAut (aux_sym_6682 _ q.1.2.1 q.1.2.2)
    · exact aux_sym_738 (aux_sym_6691 (sl 2).1)
  have aux_sym_6544 : ∀ q j, N q j ∈ E := fun q j => by
    refine add_mem (complex_mem_lem_72 (fun _ => E.algebraMap_mem _) _ j) ?_
    rw [diagonal_apply]
    split_ifs
    · refine neg_mem (m _ (aux_sym_6682 _ q.1.2.1 q.1.2.2) fun σ => (sk _ q.1.2.1 _ _).1 (aux_lem_14509 σ d) (complex_eq_lem_476 σ ?_))
      rw [aux_eq_lem_2510]
      exact k _ q.1.2.1
    · exact zero_mem E
  have sp := ((ln (F^[3] R) (Fin n) _ N 0 E (sl 3).1 ((Fintype.card_fin n).trans_le (sl 3).2.1) n1 fun _ => aux_sym_738 (aux_sym_6691 (sl 3).1)).1
    fun q => ⟨zero_mem E, aux_sym_6544 q⟩).1 z ((mv z).2 fun t v => k t v.1)
  obtain ⟨w, aux_sym_6643⟩ := not_forall.1 (mt Submodule.span_eq_bot.2 fun q => d (q.le sp))
  obtain ⟨⟨aux_sym_6643, aux_sym_4648, aux_sym_2416⟩, aux_sym_3055⟩ := Classical.not_imp.1 aux_sym_6643
  have aux_sym_9490 : ∀ t ∈ a, ad L ℂ (aux_sym_5937 n t) *ᵥ w = β (aux_sym_5937 n t) • w := fun t u => lin _ β w ((mv w).1 aux_sym_6643) _ ((Submodule.span_le
    (p := ((Submodule.span ℂ (aux_sym_5937 n '' {t | t ∈ a ∧ aux_sym_8288 R t})).restrictScalars ℚ).comap (aux_sym_5937 n))).2
    (fun t v => Submodule.subset_span ⟨t, v, rfl⟩) (a0 u))
  exact ⟨w, aux_sym_3055, aux_sym_2416, aux_sym_4648, fun x u => ⟨lin _ β w aux_sym_9490 x u, lin _ (-β) _ (fun t v => (complex_eq_lem_476 starRingAut ((aux_eq_lem_2510 _ t).symm ▸ aux_sym_9490 t v)).trans
    (congrArg (· • star w) ((sk t v w _).1 aux_sym_3055 (aux_sym_9490 t v)))) x u⟩⟩

theorem aux_exists_lem_65 (aut : aux_sym_9078.F.auxDef_11238) (p : y ∈ aux_sym_8060 L) (aux_sym_947 : AuxNs46 L) (cm : aux_sym_3590 E) {H Q} (t : aux_sym_3296 L y E H Q) :
    ∃ r A, ∃ P : AuxNs2409 L y E (r := r) A ⊤, (∀ σ, auxDef_4564 A (P.μ σ)) ∧ ∀ i, Q (P.e i) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := t
  obtain ⟨r, A, e, f, α, S, aux_sym_1814, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654⟩ : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (e f : Fin r → aux_sym_3583 n ℂ)
      (α : Fin r → aux_sym_3583 n ℂ →ₗ[ℂ] ℂ) (s : Set (aux_sym_3583 n ℂ)), (aux_sym_7490 A ∧ 0 < r) ∧
      (∀ i, e i ≠ 0 ∧ e i ∈ s ∧ ad L ℂ (e i) *ᵥ f i ∈ H ∧ (∀ x ∈ H, ad L ℂ x *ᵥ e i = α i x • e i) ∧
        (∀ y, (∀ x ∈ H, ad L ℂ x *ᵥ y = α i x • y) → ∃ c : ℂ, c • e i = y) ∧
        ∀ y, (∀ x ∈ H, ad L ℂ x *ᵥ y = -α i x • y) → ∃ c : ℂ, c • f i = y) ∧
      (∀ i j, ad L ℂ (ad L ℂ (e j) *ᵥ f j) *ᵥ e i = A i j • e i ∧ (i ≠ j → ad L ℂ (e i) *ᵥ f j = 0)) ∧
      (∀ x, ∀ y ∈ s, ad L ℂ x *ᵥ y ∈ s) ∧ (∀ W, Sub L W → (∀ i, e i ∈ W ∧ f i ∈ W) → s ⊆ W) ∧
      ∀ v, AuxNs153 A v → ∃ y : aux_sym_3583 n ℂ, y ≠ 0 ∧ ∀ x ∈ H, ad L ℂ x *ᵥ y = (∑ k, v k * α k x) • y := by
    letI := aux_sym_8942 L ℂ; letI := la L ℂ
    have := aux_lem_29580 L ℂ p
    have := Fin.pos_iff_nonempty.1 aux_sym_947.1
    exact matrix_submodule_ne_zero_lem (H := ⟨H, fun u v => Set.mem_of_eq_of_mem (h3 _ u _ v) (zero_mem H)⟩) h3 h4
  choose w aux_sym_3055 aux_sym_2416 aux_sym_4648 aux_sym_9490 using fun i => h5 _ _ (g1 i).1 (g1 i).2.2.2.1
  choose s hs using fun i => (g1 i).2.2.2.2.1 _ fun x u => (aux_sym_9490 i x u).1
  choose c hc using fun i => (g1 i).2.2.2.2.2 _ fun x u => (aux_sym_9490 i x u).2
  have s0 : ∀ i, s i ≠ 0 := fun i => left_ne_zero_of_smul (hs i ▸ aux_sym_3055 i)
  have c0 : ∀ i, c i ≠ 0 := fun i => left_ne_zero_of_smul (hc i ▸ star_ne_zero.2 (aux_sym_3055 i))
  have aux_sym_8407 : ∀ i j, ad L ℂ (w i) *ᵥ (s j)⁻¹ • f j = (s i / s j) • ad L ℂ (e i) *ᵥ f j := fun i j => by
    rw [← hs, aux_sym_8511, smul_mulVec, mulVec_smul, smul_smul, div_eq_mul_inv]
  have aux_sym_6691 : ∀ i, ad L ℂ (w i) *ᵥ (s i)⁻¹ • f i = ad L ℂ (e i) *ᵥ f i := fun i => by rw [aux_sym_8407, div_self (s0 i), one_smul]
  have aux_sym_5404 : ∀ i j, ad L ℂ (ad L ℂ (e j) *ᵥ f j) *ᵥ w i = A i j • w i := fun i j => by
    rw [← hs, mulVec_smul, (g2 i j).1, smul_comm]
  have aux_sym_9087 : ∀ i, star (w i) = (c i * s i) • (s i)⁻¹ • f i := fun i => by rw [mul_smul, smul_inv_smul₀ (s0 i), hc]
  have aux_sym_8248 := fun (σ : ℂ ≃+* ℂ) i => complex_eq_lem_476 σ (aux_sym_9490 i _ (h2 σ.symm _ h1)).1
  choose μ _ hμ using fun σ i => aux_sym_7358 p (aux_lem_14509 σ (aux_sym_3055 i)) (aux_sym_8248 σ i)
  have aux_sym_6682 : ∀ W, Sub L W → (∀ i, w i ∈ W ∧ (s i)⁻¹ • f i ∈ W) → S ⊆ W := fun W u v => aux_sym_10718 W u fun i =>
    ⟨(W.smul_mem_iff (s0 i)).1 (hs i ▸ (v i).1), (W.smul_mem_iff (inv_ne_zero (s0 i))).1 (v i).2⟩
  refine ⟨r, A, ⟨w, fun i => (s i)⁻¹ • f i, fun i => c i * s i, μ, aux_sym_1814, fun i => ⟨aux_sym_3055 i, fun k => ⟨aux_sym_2416 i k, ?_⟩, aux_sym_9087 i⟩,
    fun i j => ⟨(congrArg (ad L ℂ · *ᵥ _) (aux_sym_6691 j)).trans (aux_sym_5404 i j), fun d => (aux_sym_8407 i j).trans (smul_eq_zero_of_right _ ((g2 i j).2 d))⟩,
    fun σ i => hμ σ i ▸ aux_sym_8248 σ i, fun σ i j => h3 _ (h2 σ _ ((aux_sym_6691 i).symm ▸ (g1 i).2.2.1 :)) _ ((aux_sym_6691 j).symm ▸ (g1 j).2.2.1 :),
    ⟨⟨fun _ _ _ _ => aux_sym_4674.2 fun _ => trivial, fun _ _ => aux_sym_4674.2 fun _ => trivial⟩, fun W u => ?_⟩,
    fun W u v σ i j => ?_⟩, fun σ v k => ?_, aux_sym_4648⟩
  · have st : ∀ k, star (w i) k ∈ E := fun k => (cm.2.2 starRingAut _ (aux_sym_2416 i k)).1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (aux_sym_3055 i)
    have := div_mem (complex_mem_lem_39 (L := L) (complex_mem_lem_39 (L := L) (aux_sym_2416 i) st) (aux_sym_2416 i) j) (add_mem (aux_sym_2416 i j) (aux_sym_2416 i j))
    rw [aux_sym_9087, mulVec_smul, aux_sym_6691, aux_sym_8511, smul_mulVec, aux_sym_5404, aux_sym_1814.1.two, two_smul, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      mul_div_cancel_right₀ _ (add_self_eq_zero.not.2 hj)] at this
    have := div_mem (st k) this
    rwa [aux_sym_9087, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ (mul_ne_zero (c0 i) (s0 i))] at this
  · let V := Submodule.span ℂ {z | ∃ σ : ℂ ≃+* ℂ, ∃ x ∈ S, z = σ ∘ x}
    have le : V ≤ W := Submodule.span_le.2 fun _ ⟨σ, x, m, q⟩ => q ▸ aux_sym_6682 ⟨⟨⟨{x | ∀ σ : ℂ ≃+* ℂ, σ ∘ x ∈ W}, fun a b σ =>
      Set.mem_of_eq_of_mem (funext fun _ => map_add σ _ _) (add_mem (a σ) (b σ))⟩, fun σ => Set.mem_of_eq_of_mem
      (funext fun _ => map_zero σ) W.zero_mem⟩, fun c x a σ => aux_eq_lem_16489 σ c x ▸ W.smul_mem _ (a σ)⟩
      (fun x a z b σ => Set.mem_of_eq_of_mem (complex_eq_lem_235 σ x z) (u.1 _ (a σ) _ (b σ))) (fun i => ⟨fun σ => u.2 σ i,
        (Submodule.smul_mem_iff _ (mul_ne_zero (c0 i) (s0 i))).1 (aux_sym_9087 i ▸ fun σ => u.2 (starRingAut.trans σ) i)⟩) m σ
    have := cm.1
    obtain ⟨t, t0, t1⟩ := aux_lem_10987 aut (aux_sym_3055 ⟨0, aux_sym_1814.2⟩) (aux_sym_2416 _) (W := V) fun σ => by
      rw [← hs, aux_eq_lem_16489]; exact V.smul_mem _ (Submodule.subset_span ⟨σ, _, (g1 _).2.1, rfl⟩)
    refine Submodule.span_le.2 (Set.image_subset_iff.2 fun x _ => le (((aux_sym_947.2 ((V.restrictScalars ℚ).comap (aux_sym_5937 n))
      fun x z m => ?_).resolve_left fun q => t0 (q.le t1)).ge (Submodule.mem_top (x := x))))
    change aux_sym_5937 n (ad L ℚ x *ᵥ z) ∈ V
    rw [complex_eq_lem_688]
    refine (Submodule.span_le (p := V.comap (ad L ℂ (aux_sym_5937 n x)).mulVecLin)).2 ?_ m
    rintro _ ⟨σ, v, k, rfl⟩
    exact Submodule.subset_span ⟨σ, _, aux_sym_8244 (aux_sym_5937 n x) v k, by rw [complex_eq_lem_235, aux_eq_lem_2510]; rfl⟩
  · rw [aux_sym_1028, ← hs j, mulVec_smul]
    exact W.smul_mem _ (aux_sym_6682 W u v (aux_sym_8244 _ _ (g1 j).2.1))
  · obtain ⟨z, z0, aux_sym_7014⟩ := aux_sym_1654 v k
    obtain ⟨m, m1, aux_sym_1112⟩ := aux_sym_7358 p (aux_lem_14509 σ z0) (complex_eq_lem_476 σ (aux_sym_7014 _ (h2 σ.symm _ h1)))
    simp only [map_sum, map_mul, map_intCast, hμ, mul_left_comm _ I, ← Finset.mul_sum, mul_right_inj' I_ne_zero] at aux_sym_1112
    exact (show v ⬝ᵥ μ σ = m by exact_mod_cast aux_sym_1112) ▸ m1

theorem aux_lem_3368 (aut : aux_sym_9078.F.auxDef_11238) (g : AuxStruct114 F) (h : ∀ R, aux_sym_8270 F R ≤ G R) (ln : aux_sym_556 F) (ev : AuxNs6420 F) (tor : auxDef_11570 F) : auxDef_10986 G := fun D R s aux_sym_947 => by
  have aux_sym_6553 : ∀ k, k ≤ 99 → F^[k] R ≤ G R := fun k l => (up g R k 99).trans (h R)
  have sl := fun k => aux_sym_6578 (L := D.L) ⟨s.1, s.2.1⟩ (up g R 0 k)
  obtain ⟨y, -, a, aux_sym_2778, a2, a0, y2⟩ := tor D R Set.univ s isOpen_univ (fun _ _ _ _ _ _ => trivial)
    ⟨D.y₀, trivial, mem_connectedComponentIn D.4⟩
  have p : y ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ aux_sym_2778.1
  obtain ⟨H, E, cm, sf, t⟩ := aux_exists_lem_347 g ln ev (sl 1) p a0 aux_sym_2778.2.2 fun z => (SetLike.ext_iff.1 a2 z).symm.trans aux_iff_lem_1823
  obtain ⟨r, M, P, m, q⟩ := aux_exists_lem_65 aut p aux_sym_947 cm t
  exact ⟨y, aux_sym_2778.1, E, r, M, cm, P, m, ⟨le_trans sf (IntermediateField.adjoin.mono _ _ _ fun _ a => ⟨a.1, aux_sym_8505 a.2 (aux_sym_6553 3 (by omega))⟩),
    fun i => ⟨aux_lem_28825 (q i) (aux_sym_6553 5 (by omega)), aux_lem_28825 (aux_lem_28930 P (sl 5) (q i)) ((aux_sym_6514 g (sl 5).1 40).trans (aux_sym_6553 6 (by omega)))⟩⟩, aux_lem_28825 y2 (aux_sym_6553 1 (by omega))⟩
end aux_sym_4729.aux_sym_5021.AuxNs5482
