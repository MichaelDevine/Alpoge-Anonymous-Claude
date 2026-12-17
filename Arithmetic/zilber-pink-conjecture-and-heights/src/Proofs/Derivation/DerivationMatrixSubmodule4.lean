import Proofs.MvPolynomial.MvpolyMatrixDetLe37
import Proofs.Polynomial.PolyMatrixDet61

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_10933
open Matrix aux_sym_6424 Filter
open aux_sym_7836 (AuxNs4060)
variable {n l m m' p : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : AuxStruct76 n m R} {a' : AuxStruct76 n m' R'} {I J : Ideal A} {x x' x'' : R →+* A} {Y Y' : aux_sym_5046 n A} {π : A}

theorem aux_lem_8257 (x : R →+* A) : AuxNs462 I x x := fun _ => (sub_self (x _)).symm ▸ I.zero_mem
theorem aux_lem_33138 (h : AuxNs462 I x x') : AuxNs462 I x' x := fun f => neg_sub (x' f) _ ▸ I.neg_mem (h f)
theorem aux_decl_537 (h : AuxNs462 I x x') (k : AuxNs462 I x' x'') : AuxNs462 I x x'' := fun f => sub_add_sub_cancel (x'' f) (x' f) _ ▸ I.add_mem (k f) (h f)
theorem aux_lem_3113 (h : aux_sym_6522 H a I x x' Y) (m : AuxNs462 J x x') {k : ℕ} (e : I ^ k ≤ J) : aux_sym_6522 H a J x x' Y :=
  ⟨m, h.2.imp fun _ c => ⟨c.1, fun j => (c.2 (k * j)).mono fun _ c i i' => Ideal.pow_right_mono e j (pow_mul I k j ▸ c i i')⟩⟩
theorem of_ring_hom_lem_90 {J : Ideal B} (τ : A →+* B) (h : aux_sym_6522 H a I x x' Y) (e : I.map τ ≤ J) : aux_sym_6522 H a J (τ.comp x) (τ.comp x') (Y.map τ) := by
  obtain ⟨h, q, c, d⟩ := h
  refine ⟨fun f => e (map_sub τ (x' f) _ ▸ Ideal.mem_map_of_mem τ (h f) :), τ ∘ q, fun K => by simpa using congrArg τ (c K),
    fun k => (d k).mono fun N c i j => ?_⟩
  have := Ideal.pow_right_mono e k (Ideal.map_pow τ I k ▸ Ideal.mem_map_of_mem τ (c i j))
  simpa [Matrix.sum_apply] using this
theorem of_ring_hom_lem_25 (τ : A →+* B) : (Ideal.span {(p : A)}).map τ ≤ Ideal.span {(p : B)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
theorem aux_lem_27110 (h : aux_sym_6522 H a I x x' Y) (φ G) : aux_sym_6522 H ⟨a.t, a.d, a.A, φ, G⟩ I x x' Y := by
  have : aux_sym_3864 H ⟨a.t, a.d, a.A, φ, G⟩ = aux_sym_3864 H a := funext fun w => by
    induction w with
    | nil => rfl
    | cons i w ih => simp only [aux_sym_3864, ih]
  unfold aux_sym_6522
  rw [this]
  exact h
theorem aux_lem_32548 (h : IsAdicComplete J A) (l : J ≤ I) {k : ℕ} (e : I ^ k ≤ J) : IsAdicComplete I A := by
  have e' : ∀ j, I ^ ((k + 1) * j) ≤ J ^ j := fun j => pow_mul I _ j ▸ Ideal.pow_right_mono
    ((Ideal.pow_le_pow_right k.le_succ).trans e) j
  have : IsHausdorff I A := ⟨fun x c => h.haus x fun j => (c _).mono (Submodule.smul_mono_left (e' j))⟩
  have : IsPrecomplete I A := ⟨fun f c => (h.prec (f := fun j => f ((k + 1) * j)) fun u =>
    (c (Nat.mul_le_mul_left _ u)).mono (Submodule.smul_mono_left (e' _))).imp fun L u j =>
      (c (Nat.le_mul_of_pos_left j k.succ_pos)).trans ((u j).mono (Submodule.smul_mono_left (Ideal.pow_right_mono l j)))⟩
  constructor
theorem aux_lem_465 (h : IsAdicComplete I A) {z : A} (e : ∀ k, z ∈ I ^ k) : z = 0 := h.haus z fun k => by simpa [SModEq.zero] using e k
theorem aux_sym_5020 (h : IsAdicComplete I A) {z : A} (e : z - 1 ∈ I) : IsUnit z := by
  simpa using Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I e) 1
theorem of_prime_lem_118 (hp : p.Prime) (r : IsRegular (p : A)) (r' : IsRegular π) (h : IsAdicComplete I A) (m : (p : A) ∈ I) (m' : π ∈ I)
    (e : ∀ j v, (p - 1) * v ≤ j → ∃ c ∈ I ^ ((j + 1) / 2), π ^ j = p ^ v * c) : aux_sym_6279 p I π := by
  have : ∀ j, ∃ q ∈ I ^ ((j + 1) / 2), (j + 1).factorial • q = π ^ j := fun j => by
    have := Fact.mk hp
    obtain ⟨c, c1, c2⟩ := e j _ (Nat.le_of_lt_succ (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p j.succ_ne_zero))
    obtain ⟨s, t, st⟩ := (Nat.isCoprime_iff_coprime.2 (Nat.coprime_ordCompl hp (Nat.factorial_ne_zero (j + 1)))).intCast (R := A)
    obtain ⟨u, hu⟩ := (isUnit_of_mul_isUnit_right (aux_sym_5020 h (z := t * _) (by
      rw [← st, sub_add_cancel_right, Int.cast_natCast]; exact I.neg_mem (I.mul_mem_left s m)))).exists_right_inv
    refine ⟨u * c, Ideal.mul_mem_left _ u c1, ?_⟩
    rw [c2, nsmul_eq_mul, ← Nat.factorization_def _ hp]
    nth_rw 1 [← Nat.ordProj_mul_ordCompl_eq_self (j + 1).factorial p]
    rw [Int.cast_natCast] at hu
    rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, ← mul_assoc _ u, hu, one_mul]
  choose q h1 h2 using this
  exact ⟨r, r', h, m, m', q, h2, fun j => Ideal.pow_le_self (by omega) (h1 _), fun k => eventually_atTop.2 ⟨2 * k, fun j e =>
    Ideal.pow_le_pow_right (by omega) (h1 j)⟩⟩
theorem ideal_of_prime_lem_6 (hp : p.Prime) (h3 : 3 < p) (h : AuxNs4262 p A) : aux_sym_6279 p (Ideal.span {(p : A)}) p :=
  have m := Ideal.mem_span_singleton_self (p : A)
  of_prime_lem_118 hp h.1 h.1 h.2 m m fun j v e => have : 2 * v ≤ j := (Nat.mul_le_mul_right v (by omega)).trans e
    ⟨p ^ (j - v), Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow m _), by rw [← pow_add, Nat.add_sub_cancel' (by omega)]⟩
theorem ideal_of_ring_hom_lem_4 {φ : R →+* R} {ψ : A →+* A} (h : Lift p φ) (k : Lift p ψ) : AuxNs462 (Ideal.span {(p : A)}) (x.comp φ) (ψ.comp x) := fun f => by
  have := sub_mem (k (x f)) (of_ring_hom_lem_25 x (Ideal.mem_map_of_mem x (h f)))
  rwa [map_sub, map_pow, sub_sub_sub_cancel_right] at this
theorem aux_sym_6762 (o : a.AuxNs149 p H μ Λ) (m : (p : A) ∈ I) (h : AuxNs462 I x x') {k : ℕ} (e : I ^ k ≤ Ideal.span {π ^ 2})
    (d : ∀ i, π ∣ x' (a.t i) - x (a.t i)) (f : R) : π ^ 2 ∣ x' f - (x f + ∑ i, x (a.d i f) * (x' (a.t i) - x (a.t i))) := by
  let q := Ideal.Quotient.mk (Ideal.span {π ^ 2})
  let y : R →+* A ⧸ Ideal.span {π ^ 2} :=
    { toFun f := q (x f + ∑ i, x (a.d i f) * (x' (a.t i) - x (a.t i)))
      map_one' := by simp
      map_zero' := by simp
      map_add' f g := by simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
      map_mul' f g := (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (by
        convert sq π ▸ mul_dvd_mul (Finset.dvd_sum fun i (_ : i ∈ Finset.univ) => (d i).mul_left (x (a.d i f)))
          (Finset.dvd_sum fun i (_ : i ∈ Finset.univ) => (d i).mul_left (x (a.d i g))) using 1
        simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        ring))).symm }
  have c : ∀ z ∈ I, q z ∈ I.map q := fun _ => Ideal.mem_map_of_mem q
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (DFunLike.congr_fun ((o.aux_sym_4369 _ (I.map q) (aux_lem_32548 (J := ⊥) (k := k)
    inferInstance bot_le (by rw [← Ideal.map_pow]; exact Ideal.map_le_iff_le_comap.2 (e.trans Ideal.mk_ker.ge)))
    (map_natCast q p ▸ c _ m) (q.comp x) (fun i => q (x' (a.t i))) fun i => c _ (h _)).unique (y₁ := q.comp x') (y₂ := y)
      ⟨fun f => c _ (h f), fun _ => rfl⟩ ⟨fun f => c (x f + _ - x f) (by
        rw [add_sub_cancel_left]; exact I.sum_mem fun i _ => I.mul_mem_left _ (h _)), fun j => congrArg q (by simp [o.dt])⟩) f))

variable (p H μ Λ) in
structure AuxStruct224 : Prop where
  hp : p.Prime ∧ 3 < p
  aux_sym_1573 : ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → AuxStruct77 H μ A
  ty : ∀ m (R : Type) [CommRing R] (a : AuxStruct76 n m R), a.AuxNs149 p H μ Λ → ∀ (A : Type) [CommRing A] I (π : A) x x', aux_sym_6279 p I π →
    AuxNs462 (Ideal.span {π}) x x' → (∃! Y, aux_sym_6522 H a I x x' Y) ∧ ∀ Y, aux_sym_6522 H a I x x' Y → auxDef_3608 H Λ Y ∧ aux_sym_5566.idealDef_9 (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', auxDef_3608 H Λ Y' ∧ Y * aux_sym_2935 p H μ A = aux_sym_2935 p H μ A * Y') ∧
    ∀ x'' Y', AuxNs462 (Ideal.span {π}) x' x'' → aux_sym_6522 H a I x' x'' Y' → aux_sym_6522 H a I x x'' (Y' * Y)
  nat : ∀ m (R : Type) [CommRing R] (a : AuxStruct76 n m R), a.AuxNs149 p H μ Λ → ∀ (A : Type) [CommRing A] m' (R' : Type) [CommRing R']
    (a' : AuxStruct76 _ m' R') Λ' (η : R' →+* R) Γ, a'.AuxNs149 p H μ Λ' → (∀ i, derivationRingHomSumDef H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) x x' Y Y',
    aux_sym_6279 p I π → AuxNs462 (Ideal.span {π}) x x' → aux_sym_6522 H a I x x' Y → aux_sym_6522 H a' I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
  aux_sym_7426 : ∀ m (R : Type) [CommRing R] (a : AuxStruct76 n m R), a.AuxNs149 p H μ Λ → ∀ (A : Type) [CommRing A] I (π : A) x, aux_sym_6279 p I π →
    (∀ Z, AuxNs1402 H μ Λ Z → ∃! x', AuxNs462 (Ideal.span {π}) x x' ∧ ∃ Y, aux_sym_6522 H a I x x' Y ∧ AuxNs6441 H μ (Y * ex H (π • Z))) ∧
    ∀ g : aux_sym_5046 _ A, auxDef_3608 H Λ g → (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) → ∃! Z, AuxNs1402 H μ Λ Z ∧ AuxNs6441 H μ (g * ex H (π • Z))
theorem aux_decl_203 (ty : aux_sym_1345) (nat : auxDef_9725) (aux_sym_7426 : AuxNs2885) : auxDef_4276 fun p _ _ H μ Λ _ => AuxStruct224 p H μ Λ := fun n l H s => by
  obtain ⟨c0, p0, h0⟩ := aux_decl_173 s
  obtain ⟨c1, -, h1⟩ := ty n l H s
  obtain ⟨c2, -, h2⟩ := nat n l H s
  obtain ⟨aux_sym_10146, -, h3⟩ := aux_sym_7426 n l H s
  exact ⟨c0 + c1 + c2 + aux_sym_10146, by omega, fun Λ p μ hp c w => ⟨⟨hp, (h0 p μ hp (by omega) w).1⟩, (h0 p μ hp (by omega) w).2,
    h1 Λ p μ hp (by omega) w, h2 Λ p μ hp (by omega) w, h3 Λ p μ hp (by omega) w⟩⟩

theorem aux_lem_30365 : AuxNs6441 H μ (1 : aux_sym_5046 n A) := fun _ _ h => one_apply_ne fun e => h.ne (by rw [e])
variable (K : AuxStruct224 p H μ Λ) (o : a.AuxNs149 p H μ Λ) (d : aux_sym_6279 p I π)
include K o d
theorem AuxStruct224.aux_sym_62 (x : R →+* A) : aux_sym_6522 H a I x x 1 := by
  obtain ⟨⟨Y, h, u⟩, c⟩ := K.ty _ _ a o A I π x x d (aux_lem_8257 x)
  rwa [(c Y h).1.1.1.mul_right_cancel ((u _ ((c Y h).2.2.2 x Y (aux_lem_8257 x) h)).trans (one_mul Y).symm)] at h
theorem AuxStruct224.aux_sym_2534 (m : AuxNs462 (Ideal.span {π}) x x') (h : aux_sym_6522 H a I x x' Y) (f : AuxNs6441 H μ Y) : x = x' := by
  have := (K.aux_sym_7426 _ _ a o A I π x d).1 0 fun i e => (e rfl).elim
  rw [smul_zero, show ex H (0 : aux_sym_3583 n A) = 1 by simp [ex, L.aux_eq_zero_lem_1359]] at this
  simp only [mul_one] at this
  exact this.unique ⟨aux_lem_8257 x, 1, K.aux_sym_62 o d x, aux_lem_30365⟩ ⟨m, Y, h, f⟩
theorem AuxStruct224.aux_lem_15459 {η : R' →+* R} {Γ : aux_sym_5046 n R} (o' : a'.AuxNs149 p H μ Λ) (u : auxDef_3608 H Λ Γ) (f : AuxNs6441 H μ Γ)
    (fl : ∀ i, derivationRingHomSumDef H a a' (a.d i) (RingHom.id R) η Γ) (x : R →+* A) (y : R' →+* A) (m : AuxNs462 (Ideal.span {π}) (x.comp η) y) :
    ∃ x', AuxNs462 (Ideal.span {π}) x x' ∧ x'.comp η = y := by
  obtain ⟨⟨Y, h, -⟩, c⟩ := K.ty _ _ a' o' A I π _ y d m
  obtain ⟨c1, c2, -, aux_sym_10146⟩ := c Y h
  have u' := aux_lem_31527 c1 (of_ring_hom_lem_48 u x)
  obtain ⟨Z, ⟨aux_sym_7014, aux_sym_619⟩, -⟩ := (K.aux_sym_7426 _ _ a o A I π x d).2 _ u' fun i j e => by
    rw [← sub_add_cancel Y 1, add_mul, one_mul, Matrix.add_apply, aux_decl_667 f x i j e, add_zero, mul_apply]
    exact Finset.dvd_sum fun k _ => (Ideal.mem_span_singleton.1 (c2 i k)).mul_right _
  obtain ⟨x', ⟨m', Y₁, h₁, f₁⟩, -⟩ := (K.aux_sym_7426 _ _ a o A I π x d).1 Z aux_sym_7014
  have aux_sym_1112 : AuxNs462 _ y (x'.comp η) := aux_decl_537 (aux_lem_33138 m) fun f => m' (η f)
  obtain ⟨⟨T, t, -⟩, -⟩ := K.ty _ _ a' o' A I π _ _ d aux_sym_1112
  refine ⟨x', m', (K.aux_sym_2534 o' d aux_sym_1112 t (of_det_lem_7 aux_sym_619 (det_lem_27 (aux_lem_31527 u' ((K.aux_sym_1573 A I d.2.2.1 d.2.2.2.1).aux_lem_4144 fun i e =>
    aux_sym_7014 i (right_ne_zero_of_mul e)))).isRegular ?_)).symm⟩
  rw [← mul_assoc, ← mul_assoc, K.nat _ _ a o A _ _ a' Λ η Γ o' fl I π x x' _ _ d m' h₁ (aux_sym_10146 _ T aux_sym_1112 t), mul_assoc]
  exact aux_sym_3805 (aux_decl_667 f x') f₁
omit K o d in
theorem aux_lem_15459 : auxDef_3695 := fun _ _ ty nat aux_sym_7426 n l H s => (aux_decl_203 ty nat aux_sym_7426 n l H s).imp fun _ h => ⟨h.1,
  fun Λ p μ hp c w _ _ _ _ o _ _ _ _ _ _ _ _ o' u f fl _ _ x y d => (h.2 Λ p μ hp c w).aux_lem_15459 o d o' u f fl x y⟩

omit K o d
theorem aux_sym_6537 (s : AuxStruct242) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]
  omega
theorem aux_lem_15716 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (r : IsRegular (p : A)) {g : aux_sym_5046 n A}
    (h : ∀ v, (p : A) • (aux_sym_2935 p H μ A * g * ad H.L A v) = ad H.L A ((aux_sym_2935 p H μ A * g) *ᵥ v) * (aux_sym_2935 p H μ A * g)) : L.aux_sym_10576 H.L g := fun v => by
  refine aux_eq_lem_12943 (H := H) (μ := μ) r (aux_eq_lem_12856 r ?_)
  rw [← mul_assoc, h, ← mulVec_mulVec, ← mul_assoc, aux_sym_2935, ← aux_sym_5325 (μ := μ) (fun i => (p : A) * p ^ (1 - H.wt i ⬝ᵥ μ).toNat) _ _ fun q i j e => by
    have := abs_le.1 (w q); have := abs_le.1 (w i); have := abs_le.1 (w j)
    rw [← pow_succ', ← pow_add]; congr 1; omega, ← mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, ← diagonal_smul]
  rfl
variable {D : AuxStruct54} {C : D.AuxNs171} [Fact p.Prime] (e : aux_sym_6649 D C p) {M : ℕ} {c : AuxNs6498.AuxStruct121 e.w C e.s M}
theorem aux_lem_7800 (h : c ∈ e.𝒜 M) {φ} (f : AuxNs6498.Lift c φ) : (e.aux_sym_78 c φ).AuxNs149 p e.H e.μ ⊤ := by
  obtain ⟨f1, f2, g, aux_sym_2616⟩ := (e.fld_1150.phi M c h).2.2 φ f
  have w := e.hH.2.2
  replace aux_sym_2616 : e.Φ c φ = aux_sym_2935 p e.H e.μ c.R * g := aux_sym_2616.trans (congrArg (diagonal · * _) (funext fun i => congrArg _ (by
    have := w i; omega)))
  refine ⟨⟨⟨c.aux_sym_6746, c.aux_sym_7045⟩, f⟩, fun B _ I aux_sym_2016 m x τ t => (existsUnique_congr fun y => and_congr_left' (show
    (Ideal.Quotient.mk I).comp y = _ ↔ AuxNs462 I x y from DFunLike.ext_iff.trans (forall_congr' fun r => Ideal.Quotient.eq))).1 (MvpolyMatrixNs36.aux_sym_9957 p _ _ c.t ⟨c.aux_sym_6746, c.aux_sym_7045⟩ c.aux_sym_4369 B I aux_sym_2016 m ((Ideal.Quotient.mk I).comp x) τ
      fun i => Ideal.Quotient.eq.2 (t i)), c.dt, fun _ _ _ => trivial, e.hH.2.1 ▸ c.aux_sym_7285,
    ⟨e.s.low.trans (Equiv.subtypeEquivRight fun i => ?_), c.aux_sym_1211⟩, e.hH.2.1 ▸ f1, g, ⟨⟨g.isUnit, aux_lem_15716 (aux_sym_6537 e.toAuxStruct242) c.aux_sym_6746 ?_⟩,
      fun _ _ _ => trivial⟩, aux_sym_2616⟩
  · have := w i
    rw [Fin.ext_iff, and_iff_left (AddSubgroup.mem_top _)]
    change _ = 0 ↔ _
    omega
  · rw [← aux_sym_2616, e.hH.2.1]
    exact f2
theorem aux_exists_lem_184 (h : c ∈ e.𝒜 M) : ∃ φ, AuxNs6498.Lift c φ := by
  have := (e.fld_1150.phi M c h).1
  have m := Ideal.mem_span_singleton_self (p : c.R)
  have : CharP (c.R ⧸ Ideal.span {(p : c.R)}) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 m)
  exact (MvpolyMatrixNs36.aux_sym_9957 p _ _ c.t ⟨c.aux_sym_6746, c.aux_sym_7045⟩ c.aux_sym_4369 _ _ c.aux_sym_7045 m ((frobenius _ p).comp (Ideal.Quotient.mk _)) (fun i => c.t i ^ p)
    fun i => rfl).exists.imp fun φ h f => Ideal.Quotient.eq.1 (DFunLike.congr_fun h.1 f)
theorem of_ring_hom_lem_70 (K : AuxStruct224 p e.H e.μ ⊤) (h : c ∈ e.𝒜 M) {φ φ'} (f : AuxNs6498.Lift c φ) (f' : AuxNs6498.Lift c φ') {ψ : A →+* A} {x G} (d : AuxNs4262 p A)
    (k : Lift p ψ) (b : aux_sym_7528 p e.H (e.aux_sym_78 c φ) ψ x G) : aux_sym_7528 p e.H (e.aux_sym_78 c φ') ψ x G := by
  obtain ⟨Y, y, rfl⟩ := b
  have o := aux_lem_7800 e h f
  obtain ⟨⟨Z, z, -⟩, -⟩ := K.ty _ _ _ o _ _ _ φ φ' (ideal_of_prime_lem_6 K.hp.1 K.hp.2 o.pad.1) fun r =>
    sub_sub_sub_cancel_right (φ' r) (φ r) (r ^ p) ▸ sub_mem (f' r) (f r)
  have j : aux_sym_3864 e.H (e.aux_sym_78 c φ) = AuxNs6498.aux_sym_3864 c := funext fun w => by
    induction w with
    | nil => rfl
    | cons i w ih => rw [aux_sym_3864, ih, e.hH.2.1]; rfl
  have z' : e.Φ c φ' = Z * e.Φ c φ := sub_eq_zero.1 (Matrix.ext fun i i' => aux_lem_465 c.aux_sym_7045 fun k => by
    obtain ⟨-, q, aux_sym_1323, aux_sym_1492⟩ := z
    obtain ⟨N, ⟨Q, n1⟩, aux_sym_6544⟩ := ((e.fld_1150.aux_sym_8814 M c h φ φ' f f' q aux_sym_1323 k).and (aux_sym_1492 k)).exists
    rw [j] at aux_sym_6544
    rw [← sub_sub_sub_cancel_right _ _ (_ * e.Φ c φ), n1, ← sub_mul, Matrix.sub_apply, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_pow,
      mul_apply]
    exact sub_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) k))
      (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (aux_sym_6544 i l)))
  have d' := ideal_of_prime_lem_6 K.hp.1 K.hp.2 d
  have m := ideal_of_ring_hom_lem_4 (x := x) f' k
  obtain ⟨⟨T, t, -⟩, -⟩ := K.ty _ _ _ o _ _ _ _ _ d' m
  have aux_sym_6799 := of_ring_hom_lem_90 x z (of_ring_hom_lem_25 x)
  exact ⟨T, aux_lem_27110 t _ _, by
    rw [(K.ty _ _ _ o _ _ _ _ _ d' y.1).1.unique y (((K.ty _ _ _ o _ _ _ _ _ d' aux_sym_6799.1).2 _ aux_sym_6799).2.2.2 _ T m t), mul_assoc,
      ← Matrix.map_mul]
    exact congrArg (T * Matrix.map · x) z'.symm⟩
omit e in
theorem aux_sym_2674 (ty : aux_sym_1345) (nat : auxDef_9725) (aux_sym_7426 : AuxNs2885) : ringHomDef_31 := fun D C g _ => (aux_decl_203 ty nat aux_sym_7426 _ _ g.H g.hH.1).imp fun _ h => ⟨h.1, by
  rintro p _ e rfl c M a m
  exact ⟨aux_exists_lem_184 e m, fun φ f => ⟨aux_lem_7800 e m f, fun φ' f' A _ ψ x G => of_ring_hom_lem_70 e (h.2 ⊤ p _ Fact.out c (aux_sym_6537 e.toAuxStruct242)) m f f'⟩⟩⟩

end aux_sym_6671.aux_sym_4504.aux_sym_10933
