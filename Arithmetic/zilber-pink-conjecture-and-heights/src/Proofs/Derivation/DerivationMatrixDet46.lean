import Proofs.Polynomial.PolyMatrixDetDefs6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_10278
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424
open aux_sym_6671.aux_sym_6522 (AuxNs4585 aux_sym_3139 of_ideal_ring_hom_lem_14 aux_lem_4758 of_ring_hom_lem_98 aux_le_lem of_prime_lem_49 aux_lem_8855 aux_sym_9612 eq_zero_of_ideal_lem_4)
open aux_sym_7836 (AuxNs4060)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ Λ' : aux_sym_5566.AuxStruct24 l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : AuxStruct76 n m R} {b : AuxStruct76 n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : aux_sym_5046 n A}
  {Z Z' : aux_sym_3583 n A}

variable (H μ) in
def aux_sym_4569 (s : ℤ) (c : A) (g : aux_sym_5046 n A) : Prop := ∀ i j, s ≤ H.wt i ⬝ᵥ μ - H.wt j ⬝ᵥ μ → c ∣ g i j
variable {s : ℤ} {c : A} {u : aux_sym_5046 n A} {ν : Fin l → ℤ}
theorem aux_sym_4569.aux_sym_2765 (f : AuxNs6441 H (-μ) g) (h : aux_sym_4569 H μ s c g') : aux_sym_4569 H μ s c (g * g') := fun i j q => by
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum fun r _ => ?_
  by_cases e : g i r = 0
  · rw [e, zero_mul]; exact dvd_zero _
  · have := mt (f i r) e
    rw [dotProduct_neg, dotProduct_neg] at this
    exact (h r j (by omega)).mul_left _
theorem aux_sym_4569.aux_sym_1372 (h : aux_sym_4569 H μ s c g) (f : AuxNs6441 H (-μ) g') : aux_sym_4569 H μ s c (g * g') := fun i j q => by
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum fun r _ => ?_
  by_cases e : g' r j = 0
  · rw [e, mul_zero]; exact dvd_zero _
  · have := mt (f r j) e
    rw [dotProduct_neg, dotProduct_neg] at this
    exact (h i r (by omega)).mul_right _
theorem aux_sym_4569.add (h : aux_sym_4569 H μ s c g) (h' : aux_sym_4569 H μ s c g') : aux_sym_4569 H μ s c (g + g') := fun i j q => (h i j q).add (h' i j q)
theorem aux_sym_9242 (f : AuxNs6441 H (-μ) g) : aux_sym_4569 H μ 1 c g := fun i j q => by
  rw [f i j (by simp only [dotProduct_neg]; omega)]; exact dvd_zero c
theorem aux_sym_4569.aux_lem_5231 (P : AuxNs4262 p A) (h : ∀ k, aux_sym_4569 H μ 1 ((p : A) ^ k) g) : AuxNs6441 H (-μ) g := fun i j q => by
  have := P.2
  refine eq_zero_of_ideal_lem_4 (I := aux_sym_6695 p A) fun k => ?_
  rw [dotProduct_neg, dotProduct_neg] at q
  rw [Ideal.span_singleton_pow, mem_span_singleton]; exact h k i j (by omega)
theorem aux_sym_4569.aux_lem_26666 (P : AuxNs4262 p A) (h : ∀ k, aux_sym_4569 H μ 1 ((p : A) ^ k) (g - 1)) : AuxNs6441 H (-μ) g :=
  sub_add_cancel g 1 ▸ aux_sym_4569.aux_lem_5231 P fun k => (h k).add (aux_sym_9242 (aux_lem_29681 _))
theorem aux_lem_13548 (d : aux_sym_10287 A) (h : (p : A) ^ k ∣ c) : (p : A) ^ k ∣ d c := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨d z, by rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]⟩
theorem aux_lem_30097 (f : A →+* B) (h : (p : A) ^ k ∣ c) : (p : B) ^ k ∣ f c := by simpa using map_dvd f h
theorem aux_lem_28595 (P : AuxNs4262 p A) (z : AuxNs1402 H μ Λ Z) : AuxNs6441 H (-μ) (ex H Z) ∧ aux_sym_4569 H μ 0 c (ex H Z - 1) := by
  have h : ∀ c, aux_sym_4569 H μ 0 c (ad H.L A Z) := fun c i j q => by
    rw [show ad H.L A Z i j = 0 from by_contra fun e => by
      have : _ ⬝ᵥ μ = -1 := AuxStruct77.lo z i j e
      rw [sub_dotProduct] at this; omega]
    exact dvd_zero c
  have h' : ∀ c, aux_sym_4569 H μ 0 c (ex H Z - 1) := fun c => by
    rw [ex, add_assoc, add_sub_cancel_left, sq]
    exact (h c).add fun i j q => ((h c).aux_sym_1372 (aux_sym_4569.aux_lem_5231 P fun _ i j q => h _ i j (by omega)) i j q).mul_left _
  exact ⟨aux_sym_4569.aux_lem_26666 P fun _ i j q => h' _ i j (by omega), h' c⟩
theorem aux_sym_281 (ok : a.AuxNs149 p H μ Λ) (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) {u : aux_sym_5046 n R} (hu : auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) u) (e : a.G = aux_sym_2935 p H μ R * u)
    (s0 : 0 ≤ s) (k : ℕ) (h : ∀ i, aux_sym_4569 H μ s ((p : R) ^ k) (u.map (a.d i))) (i) : aux_sym_4569 H μ s ((p : R) ^ k) (ad H.L R (a.A i)) := by
  induction k generalizing i with
  | zero => exact fun _ _ _ => (pow_zero (p : R)).symm ▸ one_dvd _
  | succ k ih =>
    have ih := ih fun i a b q => (pow_dvd_pow _ k.le_succ).trans (h i a b q)
    choose r hr using fun j => show (p : R) ∣ a.d i (a.φ (a.t j)) by
      obtain ⟨v, aux_sym_6589⟩ := mem_span_singleton.1 (ok.pad.2 (a.t j))
      rw [sub_eq_iff_eq_add.1 aux_sym_6589, map_add, Derivation.leibniz_pow, ← nsmul_eq_mul, map_nsmul, ← smul_add, nsmul_eq_mul]
      exact dvd_mul_right _ _
    have f := ok.flat i
    rw [e, aux_sym_6671.aux_sym_6522.aux_sym_10149.aux_eq_lem_12750, show (aux_sym_2935 p H μ R).map (a.d i) = 0 by ext; simp [aux_sym_2935, diagonal_apply, apply_ite (a.d i)], zero_mul, zero_add,
      mul_assoc, ← mul_add, aux_sym_6671.aux_sym_6522.sum_eq_lem_902 (x := a.φ), ← aux_eq_lem_9048 hu, ← mul_assoc] at f
    simp only [hr, mul_smul, ← Finset.smul_sum, smul_mul_assoc (p : R) _ u] at f
    have hM := aux_sym_4569.aux_sym_1372 (s := s) (g := ∑ j, r j • (ad H.L R (a.A j)).map a.φ) (fun b c q => by
      rw [Matrix.sum_apply]; exact Finset.dvd_sum fun j _ => (aux_lem_30097 a.φ (ih j b c q)).mul_left _) (aux_sym_5807.1 hu).2.2
    rw [← nonsing_inv_mul_cancel_left u (ad H.L R (a.A i)) (det_lem_27 hu)]
    refine .aux_sym_2765 (aux_lem_100 (aux_sym_5807.1 hu).2.2 (det_lem_27 hu)) fun b c q => (dvd_add_right (h i b c q)).1 ?_
    have f := congrFun (congrFun f b) c
    have := abs_le.1 (w b)
    rw [aux_sym_2935, diagonal_mul, mul_diagonal, show (1 - H.wt c ⬝ᵥ μ).toNat = (H.wt b ⬝ᵥ μ - H.wt c ⬝ᵥ μ).toNat + (1 - H.wt b ⬝ᵥ μ).toNat by
      omega, pow_add, ← mul_assoc, mul_comm] at f
    rw [← Matrix.add_apply, (ok.pad.1.1.pow _).2 f, pow_succ']
    exact (mul_dvd_mul_left _ (hM b c q)).mul_right _
theorem aux_sym_5969 (f : ∀ i, AuxNs6441 H (-μ) (ad H.L R (a.A i))) (h : ∀ i, aux_sym_4569 H μ s ((p : R) ^ k) (ad H.L R (a.A i))) (w) :
    (AuxNs6441 H (-μ) (aux_sym_3864 H a w) ∧ ∀ d : aux_sym_10287 R, aux_sym_4569 H μ s ((p : R) ^ k) ((aux_sym_3864 H a w).map d)) ∧
      (w ≠ [] → aux_sym_4569 H μ s ((p : R) ^ k) (aux_sym_3864 H a w)) := by
  induction w with
  | nil => exact ⟨⟨aux_lem_29681 _, fun d => by rw [aux_sym_3864, aux_lem_10019]; exact fun _ _ _ => dvd_zero _⟩, fun c => (c rfl).elim⟩
  | cons i w ih =>
    have z := (ih.1.2 (a.d i)).add (.aux_sym_2765 ih.1.1 (h i))
    exact ⟨⟨fun b c q => by rw [aux_sym_3864, Matrix.add_apply, Matrix.map_apply, ih.1.1 b c q, map_zero, aux_sym_3805 ih.1.1 (f i) b c q, add_zero],
      fun d b c q => aux_lem_13548 d (z b c q)⟩, fun _ => z⟩
theorem aux_lem_16340 (t : aux_sym_6522 H a (aux_sym_6695 p A) x x' Y) (h : ∀ w ≠ [], aux_sym_4569 H μ s ((p : R) ^ k) (aux_sym_3864 H a w)) : aux_sym_4569 H μ s ((p : A) ^ k) (Y - 1) := by
  intro i j e
  obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := t.2
  obtain ⟨M, u, v⟩ := ((aux_sym_1492 k).and (Filter.eventually_gt_atTop 0)).exists
  have u := u i j
  rw [Ideal.span_singleton_pow, mem_span_singleton, ← Finset.add_sum_erase _ _ (a := 0) (by simp [v]), show q 0 = 1 by simpa using aux_sym_1323 0,
    show ((List.finRange m).flatMap fun i => List.replicate ((0 : Fin m → ℕ) i) i) = [] by simp, aux_sym_3864,
    Matrix.map_one _ (map_zero x) (map_one x), one_smul, ← sub_sub, Matrix.sub_apply, Matrix.sum_apply] at u
  exact (dvd_sub_left (Finset.dvd_sum fun J aux_sym_5952 => (aux_lem_30097 x (h _ (fun c => Finset.ne_of_mem_erase aux_sym_5952 (funext fun r =>
    List.replicate_eq_nil_iff r |>.1 (List.flatMap_eq_nil_iff.1 c r (List.mem_finRange r)))) i j e)).mul_left _)).1 u
theorem aux_lem_31598 (h : aux_sym_7783 p k g 1) (h' : aux_sym_7783 p k g' 1) : aux_sym_7783 p k (g * g') 1 := fun i j => by
  rw [← sub_add_sub_cancel _ (1 * g'), ← sub_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
  exact add_mem (sum_mem fun r _ => Ideal.mul_mem_right _ _ (h i r)) (h' i j)
theorem of_ring_hom_lem_183 (h : aux_sym_7783 p k g 1) (f : A →+* B) : aux_sym_7783 p k (g.map f) 1 := fun i j => by
  rw [← Matrix.map_one f (map_zero f) (map_one f), ← Matrix.map_sub _ (map_sub f)]
  exact mem_span_singleton.2 (aux_lem_30097 f (mem_span_singleton.1 (h i j)))
theorem aux_sym_4380 (z : AuxNs1402 H μ Λ Z) : AuxNs1402 H μ Λ (-Z) := fun i e => z i (neg_ne_zero.1 e)
theorem aux_lem_32316 (z : AuxNs1402 H μ Λ Z) (c : A) : AuxNs1402 H μ Λ (c • Z) := fun i e => z i (right_ne_zero_of_mul e)
theorem AuxStruct224.aux_eq_lem_1376 (K : AuxStruct224 p H μ) (ok : a.AuxNs149 p H μ ⊤) (P : AuxNs4262 p A) (s : AuxNs4126 p H μ k a.G) (f : aux_sym_7528 p H a φ x G) :
    ∃ Z u, AuxNs1402 H μ ⊤ Z ∧ auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) u ∧ aux_sym_7783 p k u 1 ∧ G = aux_sym_2935 p H μ A * ex H Z * u := by
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939⟩ := s
  obtain ⟨Y, t, rfl⟩ := f
  have E := K.aux_sym_1573 P
  have c1 := fun k => aux_sym_281 ok E.w u1 aux_sym_10939 zero_le_one k fun i => aux_sym_9242 fun b c q =>
    (congrArg (a.d i) ((aux_sym_5807.1 u1).2.2 b c q)).trans (map_zero _)
  have f := fun i => aux_sym_4569.aux_lem_5231 ok.pad.1 (c1 · i)
  have aux_sym_3129 := aux_lem_16340 t fun w => (aux_sym_5969 f (aux_sym_281 ok E.w u1 aux_sym_10939 le_rfl k fun i b c _ => by
    rw [← sub_zero (u.map _), ← aux_lem_10019 (a.d i), ← Matrix.map_sub _ (map_sub _)]
    exact aux_lem_13548 (a.d i) (mem_span_singleton.1 (aux_sym_8753 b c))) w).2
  obtain ⟨y2, h_step_28263⟩ := K.aux_lem_20795 ok P t
  obtain ⟨Z, ⟨z, aux_sym_7014⟩, -⟩ := E.exists_of_ideal_lem P.1 (aux_sym_211 P) y2 (aux_sym_6671.aux_sym_6522.low h_step_28263)
  obtain ⟨e1, e0⟩ := aux_lem_28595 P (aux_lem_32316 z p)
  have hm := aux_sym_5807.2 ⟨aux_lem_31527 y2 (E.aux_lem_4144 (aux_lem_32316 z p)), aux_sym_7014, aux_sym_3805 (aux_sym_4569.aux_lem_26666 P fun k => aux_lem_16340 t fun w => (aux_sym_5969 f (c1 k) w).2) e1⟩
  have m1 := (aux_sym_3129.aux_sym_1372 e1).add e0
  have aux_sym_1112 : Y * ex H ((p : A) • Z) * ex H ((p : A) • -Z) = Y := by
    rw [mul_assoc, ← E.aux_lem_32162 (aux_lem_32316 z p) (aux_lem_32316 (aux_sym_4380 z) p), smul_neg, add_neg_cancel, AuxStruct77.aux_eq_lem_5043, mul_one]
  rw [sub_mul, one_mul, sub_add_sub_cancel] at m1
  generalize Y * ex H ((p : A) • Z) = v at aux_sym_7014 hm m1 aux_sym_1112
  refine ⟨_, _, E.aux_lem_7469 (aux_sym_5807.1 hm).1 (aux_sym_5807.1 hm).2.2 (aux_sym_4380 z), aux_lem_31527 hm (of_ring_hom_lem_48 u1 x), aux_lem_31598 (fun i j => ?_) (of_ring_hom_lem_183 aux_sym_8753 x), ?_⟩
  · obtain q | q := lt_or_ge (H.wt i ⬝ᵥ μ) (H.wt j ⬝ᵥ μ)
    · rw [Matrix.sub_apply, aux_sym_7014 i j q, show (1 : aux_sym_5046 n A) i j = 0 from aux_lem_29681 _ i j q, sub_zero]; exact zero_mem _
    · exact mem_span_singleton.2 (m1 i j (by omega))
  · rw [aux_sym_10939, Matrix.map_mul, eq_of_ring_hom_lem_222, ← mul_assoc, ← mul_assoc, mul_assoc _ _ v, ← aux_eq_lem_15509 (hm.1.2 _), ← mul_assoc, ← aux_eq_lem_9048 hm,
      mul_assoc v, E.aux_eq_lem_1038 (aux_sym_4380 z), ← mul_assoc, aux_sym_1112]
theorem aux_lem_935 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) : aux_sym_10408 p H ⊤ (2 * N) (aux_sym_2809 p H μ N ν A) := by
  have b : ∀ i, -(2 * N) ≤ H.wt i ⬝ᵥ (ν + (N : ℤ) • μ) ∧ _ := fun i => abs_le.1 (by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, two_mul]
    refine (abs_add_le _ _).trans (add_le_add (h i) ?_)
    rw [abs_mul, Nat.abs_cast]; exact mul_le_of_le_one_right (Int.natCast_nonneg N) (w i))
  refine ⟨fun x => ?_, ⟨diagonal fun i => (p : A) ^ (2 * N + H.wt i ⬝ᵥ (ν + (N : ℤ) • μ)).toNat, ?_⟩, fun _ _ _ => trivial⟩
  · rw [aux_sym_2809, ← smul_mul_assoc, ← diagonal_smul]
    refine aux_sym_5325 (μ := ν + (N : ℤ) • μ) _ _ _ (fun q i j e => ?_) x
    have := b q; have := b i; have := b j
    rw [Pi.smul_apply, smul_eq_mul, ← pow_add, ← pow_add]; congr 1; omega
  · rw [aux_sym_2809, diagonal_mul_diagonal, smul_one_eq_diagonal]
    refine congrArg _ (funext fun i => ?_)
    have := b i
    rw [← pow_add]; congr 1; omega
theorem aux_lem_6495 (r : IsRegular (p : A)) (U : aux_sym_10408 p H Λ N Γ) (h : auxDef_3608 H Λ' g) (e : g' * Γ = Γ * g) : auxDef_3608 H ⊤ g' := by
  obtain ⟨Γ', q⟩ := U.2.1
  refine aux_decl_274 ⟨(isUnit_iff_isUnit_det _).2 (((aux_sym_5810 r U).2 (show g'.det * _ = g.det * _ by
    rw [← det_mul, e, det_mul, mul_comm])).symm ▸ det_lem_27 h), fun y => aux_eq_lem_12856 (r.pow (2 * N)) (aux_eq_lem_3120 (r.pow _) q ?_)⟩
  rw [← mul_smul_comm, ← smul_mul_assoc, ← L.aux_sym_8511, ← L.aux_sym_8511, ← mulVec_smul, ← one_mulVec y, ← smul_mulVec, ← q,
    ← mulVec_mulVec, mul_assoc, ← U.1, mul_assoc, e, mulVec_mulVec _ g', e, ← mulVec_mulVec, ← mul_assoc, ← U.1, mul_smul_comm,
    ← mul_assoc, e, mul_assoc, h.1.2, smul_mul_assoc, mul_assoc]
theorem AuxStruct224.exists_of_ring_hom_lem_3 (K : AuxStruct224 p H μ) (ok : a.AuxNs149 p H μ ⊤) (P : AuxNs4262 p A) (s : AuxNs4126 p H μ k a.G) (f : aux_sym_7528 p H a φ x G) (q : 4 * N < k)
    (P' : AuxNs4262 p W) {σ : W →+* W} {j : W →+* A} (e : φ.comp j = j.comp σ) {Γ} (h : Γ ∈ AuxNs420 p H μ σ N) :
    aux_sym_10408 p H ⊤ (2 * N) (Γ.map j) ∧ ∃ G', aux_sym_1456 p H μ ⊤ G' ∧ AuxNs4985 φ G G' (Γ.map j) := by
  obtain ⟨Z, u, z, u1, aux_sym_8753, rfl⟩ := K.aux_eq_lem_1376 ok P s f
  obtain ⟨ν, g, ⟨v, v'⟩, h, rfl⟩ := h
  have E := K.aux_sym_1573 P
  have aux_sym_3558 : ∀ {B : Type} [CommRing B] (j : W →+* B), (aux_sym_2809 p H μ N ν W * g).map j = aux_sym_2809 p H μ N ν B * g.map j := fun j => by
    rw [Matrix.map_mul, aux_sym_2809, diagonal_map (map_zero j)]; simp only [map_pow, map_natCast, aux_sym_2809]
  have v := of_ring_hom_lem_48 (K.aux_sym_8744 P' v) j
  simp only [AuxNs4985]
  rw [show (Matrix.map _ j).map φ = (Matrix.map _ σ).map j from congrArg (fun f : W →+* A => Matrix.map _ f) e, aux_sym_3558 σ, v', aux_sym_3558 j]
  have U : aux_sym_10408 p H ⊤ (2 * N) _ := aux_lem_9223 (aux_lem_935 E.w h) (aux_lem_9638 (aux_sym_5807.1 v).1)
  have c : aux_sym_2935 p H μ A * (aux_sym_2809 p H μ N ν A * g.map j) = aux_sym_2809 p H μ N ν A * g.map j * aux_sym_2935 p H μ A := by
    rw [mul_assoc, aux_eq_lem_9048 v, ← mul_assoc, ← mul_assoc]; exact congrArg (· * _) (commute_diagonal _ _)
  choose Z' aux_sym_5944 using fun i => show (p : A) ^ (2 * N) ∣ ((aux_sym_2809 p H μ N ν A * g.map j) *ᵥ Z) i by
    rw [← mulVec_mulVec, aux_sym_2809, mulVec_diagonal]
    by_cases o : (g.map j *ᵥ Z) i = 0
    · rw [o, mul_zero]; exact dvd_zero _
    have := abs_le.1 (h i)
    rw [dotProduct_add, dotProduct_smul, (E.aux_lem_7469 (aux_sym_5807.1 v).1 (aux_sym_5807.1 v).2.2 z i o).1, smul_eq_mul]
    exact (pow_dvd_pow _ (by omega)).mul_right _
  generalize aux_sym_2809 p H μ N ν A * g.map j = Γ at U c aux_sym_5944
  obtain ⟨Γ', e⟩ := U.2.1
  choose M hM using fun i j => mem_span_singleton.1 (aux_sym_8753 i j)
  have e' : Γ' * Γ = _ := (isRegular_of_isLeftRegular_det (aux_sym_5810 P.1 U).1).1 (show Γ * _ = Γ * (p : A) ^ (2 * (2 * N)) • 1 by
    rw [← mul_assoc, e, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
  have e1 : ex H Z' * (1 + (p : A) ^ (k - 2 * (2 * N)) • (Γ * of M * Γ')) * Γ = Γ * (ex H Z * u) := by
    rw [← mul_assoc Γ (ex H Z), aux_eq_lem_15509 (Z' := Z') (aux_eq_lem_12856 (P.1.pow (2 * N)) (by
      rw [U.1, show Γ *ᵥ Z = (p : A) ^ (2 * N) • Z' from funext aux_sym_5944, L.aux_sym_8511, smul_mul_assoc])), mul_assoc, mul_assoc (ex H Z'),
      sub_eq_iff_eq_add'.1 (show u - 1 = (p : A) ^ k • of M from Matrix.ext hM), add_mul, mul_add Γ, smul_mul_assoc, mul_assoc _ Γ', e',
      mul_smul_comm, smul_smul, ← pow_add, Nat.sub_add_cancel (by omega), mul_smul_comm, one_mul, mul_one, mul_one]
  exact ⟨U, _, ⟨_, aux_lem_6495 P.1 U (aux_lem_31527 (E.aux_lem_4144 z) (aux_sym_5807.1 u1).1) e1, rfl⟩, by
    rw [mul_assoc, e1, ← mul_assoc, c, mul_assoc, mul_assoc]⟩

theorem aux_lem_20044 : ringHomDef_58 := aux_sym_6218 fun _ _ _ _ _ _ _ K _ _ _ _ _ _ _ _ _ _ w aux_sym_4565 _ I _ _ _ _ _ P h_step_53607 f =>
  ⟨K.aux_eq_lem_1376 I.ok.1 P I.ok.2.2 f, fun _ q _ h => have := P.2
    (K.exists_of_ring_hom_lem_3 I.ok.1 P I.ok.2.2 f q w.2.1 (aux_sym_8770 (mem_span_singleton_self _) (aux_exists_lem_571 w) (of_ring_hom_lem_98 h_step_53607 aux_sym_4565)) h).2⟩

end aux_sym_6671.aux_sym_6390.aux_sym_10278
