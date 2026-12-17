import Proofs.Derivation.DerivationPowerSeriesMatrix
import Proofs.Derivation.DerivationMatrixIdeal4
import Proofs.Matrix.MatrixDetSubmoduleEq54

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6522
open Matrix Filter aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424
open aux_sym_7836 (AuxNs4060)
variable {n l m m' m'' p : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ Λ' : aux_sym_5566.AuxStruct24 l} {R R' R'' A A' : Type} [CommRing R] [CommRing R']
  [CommRing R''] [CommRing A] [CommRing A'] {a : AuxStruct76 n m R} {b : AuxStruct76 n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A}
  {Y Y' : aux_sym_5046 n A} {u : Fin m → A}

variable (p H Λ a) in
structure AuxNs4585 : Prop where
  pad : AuxNs4262 p R
  aux_sym_4369 : aux_sym_9612 p a.t
  dt : ∀ i j, a.d i (a.t j) = if i = j then 1 else 0
  sub : ∀ i c, a.A i c ≠ 0 → H.wt c ∈ Λ
  aux_sym_7285 : ∀ i j c, a.d i (a.A j c) - a.d j (a.A i c) = (ad H.L R (a.A i) *ᵥ a.A j) c
theorem aux_sym_3139 (h : a.AuxNs149 p H μ Λ) : AuxNs4585 p H Λ a := ⟨h.pad.1, h.aux_sym_4369, h.dt, h.sub, h.aux_sym_7285⟩
theorem sum_eq_lem_902 (c : Fin m → A) : ad H.L A (∑ j, c j • fun r => x (a.A j r)) = ∑ j, c j • (ad H.L R (a.A j)).map x := by
  simp only [L.sum_eq_of_finset_lem_161, L.aux_sym_8511, ← aux_eq_lem_10227]; rfl
theorem of_ideal_ring_hom_lem_14 (f : A →+* A') {I' : Ideal A'} (l : I ≤ I'.comap f) (h : aux_sym_6522 H a I x x' Y) :
    aux_sym_6522 H a I' (f.comp x) (f.comp x') (Y.map f) := ⟨fun r => by simpa using l (h.1 r), h.2.elim fun q h =>
  ⟨f ∘ q, fun J => by simpa using congrArg f (h.1 J), fun k => (h.2 k).mono fun N t i j => by
    simpa [Matrix.sum_apply] using Ideal.le_comap_pow f k (Ideal.pow_right_mono l k (t i j))⟩⟩
theorem aux_lem_4758 {c : AuxStruct76 n m'' R''} {d : aux_sym_10287 A} {y z} (h : derivationRingHomSumDef H a b d x y Y) (k : derivationRingHomSumDef H b c d y z Y') :
    derivationRingHomSumDef H a c d x z (Y' * Y) := by
  rw [derivationRingHomSumDef, aux_sym_10149.aux_eq_lem_12750, ← mul_assoc, ← k, add_mul, mul_assoc Y' _ Y, ← h, mul_add, add_assoc, mul_assoc]
theorem of_ring_hom_lem_98 {φ : A →+* A} {ψ : R →+* R} (h : Lift p φ) (k : Lift p ψ) : AuxNs462 (.span {(p : A)}) (x.comp ψ) (φ.comp x) :=
  fun f => by simpa using sub_mem (h (x f)) (Ideal.mem_span_singleton.2
    (by simpa using map_dvd x (Ideal.mem_span_singleton.1 (k f))) : x (ψ f) - x f ^ p ∈ _)
theorem aux_le_lem (f : A →+* A') : Ideal.span {(p : A)} ≤ (Ideal.span {(p : A')}).comap f :=
  (Ideal.span_singleton_le_iff_mem _).2 (by simp)
theorem of_prime_lem_49 (hp : p.Prime) (o : p ≠ 2) (h : AuxNs4262 p A) : aux_sym_6279 p (.span {(p : A)}) (p : A) := by
  have := h.2
  obtain ⟨q, hq⟩ := aux_decl_266 hp (Ideal.mem_span_singleton_self (p : A)) o
  exact ⟨h.1, h.1, h.2, Ideal.mem_span_singleton_self _, Ideal.mem_span_singleton_self _, q, fun j => (hq j).1,
    fun j => Ideal.mem_span_singleton.2 ((dvd_pow_self _ (by omega)).trans (hq _).2), fun k =>
      (eventually_ge_atTop (2 * k)).mono fun j l => by
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact (pow_dvd_pow _ (by omega)).trans (hq j).2⟩
def aux_decl_298 (hp : p.Prime) (h : aux_sym_6279 p I π) : aux_sym_8188 A :=
  have := h.2.2.1
  filter_aux hp h.2.2.2.1 h.1 h.2.1 h.2.2.2.2.2.choose_spec.1 h.2.2.2.2.2.choose_spec.2.2
namespace AuxNs4585
variable (o : AuxNs4585 p H Λ a)
include o
theorem aux_decl_49 [IsHausdorff I A] (aux_sym_6695 : (p : A) ∈ I) (δ : aux_sym_10287 A) (f : R) : δ (x f) = ∑ j, δ (x (a.t j)) * x (a.d j f) :=
  o.aux_sym_4369.aux_decl_49 aux_sym_6695 (δ := δ.toLinearMap.toAddMonoidHom.comp x) (fun f g => (congrArg δ (map_mul x f g)).trans (δ.leibniz _ _)) o.dt f
def aux_decl_458 : aux_sym_10149 R (Fin n) m where
  d := a.d
  B i := ad H.L R (a.A i)
  aux_sym_1126 i j f := have := o.pad.2
    sub_eq_zero.1 ((o.aux_decl_49 (x := .id R) (Ideal.mem_span_singleton_self _) ⁅a.d i, a.d j⁆ f).trans (by
      simp [Derivation.commutator_apply, o.dt, apply_ite (a.d _)]))
  aux_sym_7285 i j := by
    have e : ∀ i j, (ad H.L R (a.A j)).map (a.d i) = ad H.L R (a.d i ∘ a.A j) := fun i j => by
      ext; simp [sum_eq_lem_148, mul_comm]
    rw [e, e, add_comm _ (ad H.L R (a.A i) * _), ← sub_eq_sub_iff_add_eq_add, ← L.aux_sym_6328, ← L.aux_eq_lem_5927]
    exact congrArg _ (funext (o.aux_sym_7285 i j))
theorem aux_sym_2515 : ∀ w, aux_sym_4504.aux_sym_3864 H a w = o.aux_decl_458.aux_sym_3864 w
  | [] => rfl
  | i :: w => by rw [aux_sym_4504.aux_sym_3864, aux_sym_2515 w]; rfl
theorem aux_lem_31348 [IsHausdorff I A] (aux_sym_6695 : (p : A) ∈ I) {η : R' →+* R} {Γ : aux_sym_5046 n R}
    (h : ∀ i, derivationRingHomSumDef H a b (a.d i) (.id R) η Γ) (d : aux_sym_10287 A) : derivationRingHomSumDef H a b d x (x.comp η) (Γ.map x) := by
  simp only [derivationRingHomSumDef, sum_eq_lem_902, RingHom.id_apply, o.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, RingHom.coe_id, Matrix.map_id] at h ⊢
  rw [show (Γ.map x).map d = ∑ j, d (x (a.t j)) • (Γ.map (a.d j)).map x by
    ext i j; simpa [Matrix.sum_apply] using o.aux_decl_49 aux_sym_6695 d _, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [mul_smul_comm, ← smul_add, ← Matrix.map_mul, ← Matrix.map_add _ (map_add x), h, RingHom.comp_apply,
    o.aux_decl_49 aux_sym_6695 d (η _), Finset.sum_smul]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.map_mul, ← smul_mul_assoc]
  congr 1; ext i j; simp [Matrix.sum_apply, Finset.mul_sum, mul_assoc]
theorem aux_decl_416 (F : aux_sym_8188 A) : auxDef_3608 H Λ (o.aux_decl_458.Y F x u) := by
  have j : ∀ w, aux_sym_5458 H Λ (o.aux_decl_458.aux_sym_3864 w) := fun w => by
    induction w with
    | nil => exact aux_lem_28096.2
    | cons i w ih => exact aux_sym_5458.add (fun r s e => ih r s fun z => e ((congrArg (a.d i) z).trans (map_zero _)))
                      (ih.mul (aux_sym_8288.ad (o.sub i)) fun _ s _ t => add_mem s t)
  have s : ∀ (B : Type) [CommRing B] (M : aux_sym_5046 n B) k, ∑ l, M l k • aux_sym_7081 (H.L.c l) = ad H.L B (M *ᵥ Pi.single k 1) :=
    fun B _ M k => by simp [ad]
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse ((o.aux_decl_458.aux_sym_7843 o.dt (-u)).2.symm.trans
    (by rw [add_neg_cancel, aux_sym_10149.aux_sym_6181]))), fun v => ?_⟩, fun r c e =>
    by_contra fun z => e ((o.aux_decl_458.aux_sym_8968 F x u r c).trans ((congrArg (F.S u) (funext fun J => (congrArg x
      (by_contra fun t => z (j _ r c t))).trans (map_zero x))).trans (map_zero _)))⟩
  have := o.aux_decl_458.sum_eq_of_matrix_lem_37 F x u H.L.c fun i k => by
    rw [s, ← show ad H.L R (Pi.single k 1) = aux_sym_7081 (H.L.c k) by simp [ad, Pi.single_apply]]; exact (L.aux_eq_lem_5927 _ _).symm
  simp only [s] at this
  conv_rhs => rw [pi_eq_sum_univ' v, mulVec_sum, L.sum_eq_of_finset_lem_161, Finset.sum_mul]
  simp only [mulVec_smul, L.aux_sym_8511, smul_mul_assoc, ← this]
  simp only [ad, Finset.mul_sum, mul_smul_comm]
variable (hp : p.Prime) (h : aux_sym_6279 p I π)
include hp h
theorem aux_sym_110 (aux_sym_5355 : AuxNs462 I x x') (hu : ∀ i, x' (a.t i) = x (a.t i) + π * u i) :
    o.aux_decl_458.aux_decl_309 (aux_decl_298 hp h) x u = x' ∧ ∀ Y, aux_sym_6522 H a I x x' Y ↔ Y = o.aux_decl_458.Y (aux_decl_298 hp h) x u := by
  have := h.2.2.1
  have q : ∀ J, (∏ i, (J i).factorial) • ((aux_decl_298 hp h).co J * aux_sym_8188.aux_sym_1403 u J) = ∏ i, (x' (a.t i) - x (a.t i)) ^ J i := fun J => by
    rw [← smul_mul_assoc, aux_sym_8188.aux_sym_8282, ← Finset.prod_pow_eq_pow_sum, aux_sym_8188.aux_sym_1403, ← Finset.prod_mul_distrib]
    simp only [hu, add_sub_cancel_left, mul_pow]; rfl
  have t : ∀ k, ∀ᶠ N in atTop, aux_sym_5566.idealDef_9 (I ^ k) (o.aux_decl_458.Y (aux_decl_298 hp h) x u) (∑ J ∈ Fintype.piFinset fun _ => Finset.range N,
      ((aux_decl_298 hp h).co J * aux_sym_8188.aux_sym_1403 u J) • (aux_sym_4504.aux_sym_3864 H a (aux_sym_133 J)).map x) := fun k => eventually_all.2 fun i => eventually_all.2 fun j =>
    ((tendsto_atTop_finset_of_monotone (fun _ _ l => Fintype.piFinset_subset _ _ fun _ => Finset.range_mono l) fun J =>
      ⟨∑ i, J i + 1, Fintype.mem_piFinset.2 fun i => Finset.mem_range_succ_iff.2
        (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))⟩).eventually
      ((aux_decl_298 hp h).aux_sym_5784 u (fun J => x (o.aux_decl_458.aux_sym_3864 (aux_sym_133 J) i j)) k)).mono fun N e => by
        simpa only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, aux_sym_10149.aux_sym_8968, o.aux_sym_2515, smul_eq_mul,
          mul_assoc] using! e
  refine ⟨o.aux_sym_4369.ext h.2.2.2.1 (fun f => by
    simpa using sub_mem (I.mem_of_dvd ((o.aux_decl_458.aux_lem_33234 (aux_decl_298 hp h) x u).1 f) h.2.2.2.2.1) (aux_sym_5355 f))
    fun i => (o.aux_decl_458.aux_eq_lem_2680 _ x u o.dt i).trans (hu i).symm, fun Y => ⟨fun ⟨_, q', e, s⟩ => ?_, fun e => e ▸ ⟨aux_sym_5355, _, q, t⟩⟩⟩
  obtain rfl : q' = _ := funext fun J => (aux_decl_298 hp h).aux_lem_7641 (Finset.prod_ne_zero_iff.2 fun i _ => (J i).factorial_ne_zero)
    ((e J).trans (q J).symm)
  exact Matrix.ext fun i j => sub_eq_zero.1 (eq_zero_of_ideal_lem_4 (I := I) fun k => ((s k).and (t k)).exists.elim fun N c =>
    (congrArg (· ∈ I ^ k) (sub_sub_sub_cancel_right _ _ _)).mp (sub_mem (c.1 i j) (c.2 i j)))
theorem aux_sym_4918 (aux_sym_5355 : AuxNs462 (.span {π}) x x') : ∃ u, (∀ i, x' (a.t i) = x (a.t i) + π * u i) ∧
    o.aux_decl_458.aux_decl_309 (aux_decl_298 hp h) x u = x' ∧ ∀ Y, aux_sym_6522 H a I x x' Y ↔ Y = o.aux_decl_458.Y (aux_decl_298 hp h) x u := by
  choose u hu using fun i => Ideal.mem_span_singleton.1 (aux_sym_5355 (a.t i))
  exact ⟨u, fun i => eq_add_of_sub_eq' (hu i), o.aux_sym_110 hp h (fun f => (Ideal.span_singleton_le_iff_mem _).2 h.2.2.2.2.1 (aux_sym_5355 f))
    fun i => eq_add_of_sub_eq' (hu i)⟩
variable (aux_sym_5355 : AuxNs462 (.span {π}) x x')
include aux_sym_5355
theorem aux_exists_lem_380 : ∃! Y, aux_sym_6522 H a I x x' Y := (o.aux_sym_4918 hp h aux_sym_5355).elim fun _ k => ⟨_, (k.2.2 _).2 rfl, fun _ => (k.2.2 _).1⟩
variable (t : aux_sym_6522 H a I x x' Y)
include t
theorem aux_lem_20795 : auxDef_3608 H Λ Y ∧ ∀ i j, π ∣ (Y - 1) i j := (o.aux_sym_4918 hp h aux_sym_5355).elim fun u k => (k.2.2 _).1 t ▸
  ⟨o.aux_decl_416 _, (o.aux_decl_458.aux_lem_33234 (aux_decl_298 hp h) x u).2⟩
theorem aux_lem_31803 (md' : AuxNs462 (.span {π}) x' x'') (t' : aux_sym_6522 H a I x' x'' Y') : aux_sym_6522 H a I x x'' (Y' * Y) := by
  obtain ⟨u, a1, rfl, a2⟩ := o.aux_sym_4918 hp h aux_sym_5355
  obtain ⟨v, aux_sym_8407, -, aux_sym_6691⟩ := o.aux_sym_4918 hp h md'
  refine ((o.aux_sym_110 hp h (u := u + v) (fun f => by simpa using add_mem (t'.1 f) (t.1 f)) fun i => ?_).2 _).2 ?_
  · rw [aux_sym_8407, a1, Pi.add_apply, mul_add, add_assoc]
  · rw [(a2 _).1 t, (aux_sym_6691 _).1 t', (o.aux_decl_458.aux_sym_7843 o.dt v).2]
theorem eq_of_ring_hom_lem_372 (o' : AuxNs4585 p H Λ' b) {η : R' →+* R} {Γ : aux_sym_5046 n R} (fl : ∀ i, derivationRingHomSumDef H a b (a.d i) (.id R) η Γ)
    (t' : aux_sym_6522 H b I (x.comp η) (x'.comp η) Y') : Y' * Γ.map x = Γ.map x' * Y := by
  obtain ⟨v, aux_sym_8407, -, aux_sym_6691⟩ := o'.aux_sym_4918 hp h (x := x.comp η) (x' := x'.comp η) fun f => aux_sym_5355 (η f)
  obtain ⟨u, -, rfl, a2⟩ := o.aux_sym_4918 hp h aux_sym_5355
  have := o.pad.2
  rw [(a2 _).1 t, (aux_sym_6691 _).1 t']
  exact (o.aux_decl_458.aux_sym_121 o'.aux_decl_458 η (fun k => η (b.t k)) (fun i => o'.aux_decl_49 (Ideal.mem_span_singleton_self _) (a.d i))
    (fun i => by simpa [derivationRingHomSumDef, sum_eq_lem_902, o.dt] using! fl i) aux_sym_8407).2
theorem aux_lem_20093 {d : aux_sym_10287 A} (c : d π = 0) (l : ∀ k, ∀ z ∈ I ^ k, d z ∈ I ^ k) : derivationRingHomSumDef H a a d x x' Y := by
  obtain ⟨u, a1, rfl, a2⟩ := o.aux_sym_4918 hp h aux_sym_5355
  have := h.2.2.1
  rw [derivationRingHomSumDef, (a2 _).1 t, (o.aux_decl_458.sum_eq_lem_588 ⟨c, l⟩ (o.aux_decl_49 h.2.2.2.1 d)).2, sum_eq_lem_902, sum_eq_lem_902]
  simp only [a1, map_add, d.leibniz, c, smul_zero, add_zero]
  exact sub_add_cancel _ _
theorem sum_eq_of_ideal_lem_2 {𝔟 : Ideal A} {k : ℕ} (l : I ^ k ≤ 𝔟) (hu : ∀ i, x' (a.t i) = x (a.t i) + π * u i)
    (s : ∀ i j, ∀ r ∈ I, r * (u i * u j) ∈ 𝔟) : (∀ f, ∃ e ∈ 𝔟, x' f = x f + π * (∑ j, u j * x (a.d j f) + e)) ∧
      ∃ e : aux_sym_5046 n A, (∀ i j, e i j ∈ 𝔟) ∧ Y = 1 + π • (ad H.L A (∑ j, u j • fun r => x (a.A j r)) + e) := by
  obtain ⟨rfl, a2⟩ := o.aux_sym_110 hp h t.1 hu
  rw [(a2 _).1 t, sum_eq_lem_902]
  exact o.aux_decl_458.matrix_sum_eq_of_ideal_lem (aux_decl_298 hp h) x u l fun i j K r e =>
    s i j r ((aux_decl_298 hp h).mem_of_ideal_lem_22 h.2.2.2.2.1 h.2.2.2.2.2.choose_spec.2.1 i j K r e)
end AuxNs4585
theorem ideal_mem_lem_28 (d : aux_sym_10287 A) (k : ℕ) : ∀ z ∈ Ideal.span {(p : A)} ^ k, d z ∈ Ideal.span {(p : A)} ^ k := by
  simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rintro _ ⟨z, rfl⟩
  exact ⟨d z, by rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]⟩
theorem low (h : ∀ i j, π ∣ (Y - 1) i j) (i j : Fin n) (l : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ) : π ∣ Y i j := by
  simpa [one_apply_ne (ne_of_apply_ne (H.wt · ⬝ᵥ μ) l.ne)] using h i j

theorem aux_decl_309 : aux_sym_1345 := fun _ _ H s => (aux_decl_173 s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x x' h aux_sym_5355 => by
  have o := aux_sym_3139 ok
  refine ⟨o.aux_exists_lem_380 hp h aux_sym_5355, fun Y t => ?_⟩
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := o.aux_lem_20795 hp h aux_sym_5355 t
  have := h.2.2.1
  exact ⟨aux_sym_8407, fun i j => Ideal.mem_span_singleton.2 (aux_sym_6691 i j), fun e => ((g.2 p μ hp l w).2 A I this h.2.2.2.1).aux_sym_10918 h.1
    (IsAdicComplete.le_jacobson_bot I h.2.2.2.1) aux_sym_8407 (low (e ▸ aux_sym_6691)), fun _ _ => o.aux_lem_31803 hp h aux_sym_5355 t⟩⟩
theorem aux_sym_121 : auxDef_9725 := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ hp _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ h_step_33489 fl _ _ _ _ _ _ h aux_sym_5355 t =>
  (aux_sym_3139 ok).eq_of_ring_hom_lem_372 hp h aux_sym_5355 t (aux_sym_3139 h_step_33489) fl⟩
theorem aux_lem_8855 (h : a.AuxNs149 p H μ Λ) (i : Fin m) : derivationRingHomSumDef H a a (a.d i) (.id R) a.φ a.G := by
  simpa [derivationRingHomSumDef, h.dt] using h.flat i
theorem aux_sym_304 : aux_sym_10213 := fun _ _ H s => (aux_decl_173 s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ φ x pa aux_sym_4565 => by
  have o := aux_sym_3139 ok
  have h := of_prime_lem_49 hp (by have := (g.2 p μ hp l w).1; omega) pa
  have aux_sym_5355 := fun x : R →+* A => of_ring_hom_lem_98 (x := x) aux_sym_4565 ok.pad.2
  have := pa.2
  obtain ⟨Y, t, un⟩ := o.aux_exists_lem_380 hp h (aux_sym_5355 x)
  refine ⟨⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => un Y' t' ▸ e⟩, ?_⟩
  rintro _ ⟨Y, t, rfl⟩
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := o.aux_lem_20795 hp h (aux_sym_5355 x) t
  obtain ⟨Y', c1, c2⟩ := ((g.2 p μ hp l w).2 A _ this h.2.2.2.1).aux_sym_10918 h.1 (IsAdicComplete.le_jacobson_bot _ h.2.2.2.1) aux_sym_8407 (low aux_sym_6691)
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := ok.wn
  refine ⟨⟨_, aux_lem_31527 c1 (of_ring_hom_lem_48 aux_sym_5336 x), by rw [aux_sym_5555, Matrix.map_mul, eq_of_ring_hom_lem_222, ← mul_assoc, c2, mul_assoc]⟩, fun d => aux_lem_4758
    (o.aux_lem_31348 h.2.2.2.1 (aux_lem_8855 ok) d) (o.aux_lem_20093 hp h (aux_sym_5355 x) t (d.map_natCast p) (ideal_mem_lem_28 d)), ?_⟩
  rintro x' _ Z ⟨Y₁, t₁, rfl⟩ z
  have aux_sym_1112 : AuxNs462 _ (x.comp a.φ) (x'.comp a.φ) := fun f => z.1 (a.φ f)
  obtain ⟨Y₂, t₂, -⟩ := o.aux_exists_lem_380 hp h aux_sym_1112
  have z' := of_ideal_ring_hom_lem_14 φ (aux_le_lem φ) z
  have t₃ := o.aux_lem_31803 hp h aux_sym_1112 t₂ (aux_sym_5355 x') t₁
  rw [AuxNs4985, mul_assoc, ← o.eq_of_ring_hom_lem_372 hp h z.1 z o (aux_lem_8855 ok) t₂, ← mul_assoc, ← mul_assoc,
    (o.aux_exists_lem_380 hp h t₃.1).unique t₃ (o.aux_lem_31803 hp h (aux_sym_5355 x) t z'.1 z')]⟩
theorem AuxNs4585.aux_lem_18544 (o : AuxNs4585 p H Λ a) (hp : p.Prime) (h : aux_sym_6279 p I π) (G : AuxStruct77 H μ A) (e : Fin m ≃ {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ})
    (he : IsUnit (of fun i j => a.A i (e j).1).det) (x : R →+* A) (Z : aux_sym_3583 n A) (lo : AuxNs1402 H μ Λ Z) :
    ∃! x', AuxNs462 (Ideal.span {π}) x x' ∧ ∃ Y, aux_sym_6522 H a I x x' Y ∧ AuxNs6441 H μ (Y * ex H (π • Z)) := by
  have := h.2.2.1
  have j := IsAdicComplete.le_jacobson_bot I
  have h_step_8305 : ∀ {r}, π ∣ r → r ∈ I := fun t => I.mem_of_dvd t h.2.2.2.2.1
  have mv : ∀ (J : Ideal A) (M : aux_sym_5046 n A) v i, (∀ r, M i r * v r ∈ J) → (M *ᵥ v) i ∈ J := fun J M v i t => by
    rw [mulVec, dotProduct]; exact sum_mem fun r _ => t r
  have aux_sym_7392 : AuxNs1402 H μ Λ (π • Z) := fun i t => lo i (right_ne_zero_of_mul t)
  have h0 : ∀ i, G.h (e i).1 = 0 := fun i => by_contra fun t => by simpa [show H.wt _ = 0 from G.aux_lem_11758 _ t] using (e i).2.1
  have aux_sym_5355 : ∀ x u, AuxNs462 (.span {π}) x (o.aux_decl_458.aux_decl_309 (aux_decl_298 hp h) x u) := fun x u f =>
    Ideal.mem_span_singleton.2 ((o.aux_decl_458.aux_lem_33234 (aux_decl_298 hp h) x u).1 f)
  have k := fun x u => ((o.aux_sym_110 hp h (fun f => h_step_8305 (Ideal.mem_span_singleton.1 (aux_sym_5355 x u f))) (o.aux_decl_458.aux_eq_lem_2680 _ x u o.dt)).2 _).2 rfl
  have d : ∀ u i, π ∣ (o.aux_decl_458.Y (aux_decl_298 hp h) x u *ᵥ (G.h + π • Z) - G.h) i := fun u i => by
    rw [show o.aux_decl_458.Y (aux_decl_298 hp h) x u *ᵥ (G.h + π • Z) - G.h = (o.aux_decl_458.Y (aux_decl_298 hp h) x u - 1) *ᵥ (G.h + π • Z) + π • Z by
      rw [sub_mulVec, one_mulVec]; abel]
    refine dvd_add ?_ ⟨Z i, rfl⟩
    rw [mulVec, dotProduct]
    refine Finset.dvd_sum fun r _ => Dvd.dvd.mul_right ?_ _
    exact (o.aux_decl_458.aux_lem_33234 (aux_decl_298 hp h) x u).2 i r
  choose F hF using fun u i => d u (e i).1
  simp only [Pi.sub_apply, h0, sub_zero] at hF
  have q : ∀ u, AuxNs6441 H μ (o.aux_decl_458.Y (aux_decl_298 hp h) x u * ex H (π • Z)) ↔ F u = 0 := fun u => by
    have b := aux_lem_31527 (o.aux_decl_416 (x := x) (u := u) (aux_decl_298 hp h)) (G.aux_lem_4144 aux_sym_7392)
    have v := fun i => (congrFun ((mulVec_mulVec _ _ _).symm.trans (congrArg _ (G.aux_eq_lem_10024 aux_sym_7392))) _).trans (hF u i)
    refine ⟨fun t => funext fun i => h.2.1.1 ((v i).symm.trans ?_), fun t => G.aux_sym_1002 b (G.of_ideal_lem_83 j ?_) (funext fun i => ?_)⟩
    · simpa only [AuxNs51, mulVec_diagonal, (e i).2.1, if_true, one_mul, Pi.zero_apply, mul_zero] using congrFun (G.aux_eq_zero_lem_1702 t) (e i).1
    · rw [Matrix.map_mul, G.aux_eq_lem_8174, show Ideal.Quotient.mk I ∘ (π • Z) = 0 from funext fun i =>
        Ideal.Quotient.eq_zero_iff_mem.2 (h_step_8305 ⟨_, rfl⟩), show (o.aux_decl_458.Y (aux_decl_298 hp h) x u).map (Ideal.Quotient.mk I) =
          (1 : aux_sym_5046 _ A).map (Ideal.Quotient.mk I) from Matrix.ext fun r c => Ideal.Quotient.eq.2
            (h_step_8305 ((o.aux_decl_458.aux_lem_33234 (aux_decl_298 hp h) x u).2 r c))]
      simp [ex, L.aux_eq_zero_lem_1359, aux_decl_406, AuxStruct26]
    · rw [AuxNs51, mulVec_diagonal, Pi.zero_apply]
      split_ifs with c
      · refine mul_eq_zero_of_right _ (by_contra fun z => z ?_)
        obtain ⟨r, rfl⟩ : ∃ r, (e r).1 = i := ⟨e.symm ⟨i, c, aux_sym_5458.aux_sym_192 (U := Λ) b.2 G.aux_lem_11758 (fun _ s _ t => by
          rwa [Set.mem_singleton_iff.1 t, add_zero]) i z⟩, by simp⟩
        rw [v, t, Pi.zero_apply, mul_zero]
      · exact zero_mul _
  obtain ⟨u, u1, aux_sym_8753⟩ := aux_sym_962 (I := I) F (L := ((of fun i j => a.A i (e j).1).map x)ᵀ)
    (by rw [det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact he.map x) fun N u z t i => by
      obtain ⟨-, E, e1, e2⟩ := o.sum_eq_of_ideal_lem_2 hp h (aux_sym_5355 _ z) (k (o.aux_decl_458.aux_decl_309 (aux_decl_298 hp h) x u) z) (𝔟 := I ^ (N + 1)) le_rfl
        (o.aux_decl_458.aux_eq_lem_2680 _ _ z o.dt) fun i j r s => by
          rw [pow_succ']; exact Ideal.mul_mem_mul s (Ideal.mul_mem_right _ _ (t i))
      have := hF (u + z) i
      rw [(o.aux_decl_458.aux_sym_7843 o.dt z).2, ← mulVec_mulVec, e2, add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, hF, Pi.smul_apply,
        smul_eq_mul, ← mul_add] at this
      rw [Pi.sub_apply, Pi.sub_apply, ← h.2.1.1 this, add_sub_cancel_left, add_mulVec, Pi.add_apply, add_sub_right_comm,
        sum_eq_lem_902, sum_mulVec, Finset.sum_apply, show (((of fun i j => a.A i (e j).1).map x)ᵀ *ᵥ z) i = ∑ r, x (a.A r (e i).1) * z r from rfl,
        ← Finset.sum_sub_distrib]
      refine add_mem (sum_mem fun r _ => ?_) (mv _ _ _ _ fun r => Ideal.mul_mem_right _ _ (e1 _ r))
      rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm _ (z r), ← mul_sub, pow_succ]
      refine Ideal.mul_mem_mul (t r) ?_
      rw [← aux_eq_lem_10227, eq_add_of_sub_eq (rfl : o.aux_decl_458.Y (aux_decl_298 hp h) x u *ᵥ (G.h + π • Z) - G.h = _), mulVec_add, L.aux_eq_lem_10312 _ G.h,
        G.aux_eq_lem_6403, aux_sym_6867, Pi.add_apply, Pi.neg_apply, mulVec_diagonal, (e i).2.1, add_sub_assoc]
      exact add_mem (mv _ _ _ _ fun s => I.mul_mem_left _ (h_step_8305 (d u s)))
        (by simpa using h_step_8305 (Ideal.mem_span_singleton.1 (aux_sym_5355 x u (a.A r (e i).1))))
  refine ⟨_, ⟨aux_sym_5355 x u, _, k x u, (q u).2 u1⟩, fun x' ⟨aux_sym_8407, Y, aux_sym_6691, aux_sym_5404⟩ => ?_⟩
  obtain ⟨v, -, rfl, aux_sym_9087⟩ := o.aux_sym_4918 hp h aux_sym_8407
  rw [aux_sym_8753 v ((q v).1 ((aux_sym_9087 _).1 aux_sym_6691 ▸ aux_sym_5404))]
theorem aux_sym_7426 : AuxNs2885 := fun _ _ H s => (aux_decl_173 s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x h =>
  have := h.2.2.1
  have G := (g.2 p μ hp l w).2 A I this h.2.2.2.1
  ⟨ok.aux_sym_1211.elim fun e he => (aux_sym_3139 ok).aux_lem_18544 hp h G e he x, fun _ => G.exists_of_ideal_lem h.2.1 (IsAdicComplete.le_jacobson_bot I h.2.2.2.2.1)⟩⟩

end aux_sym_6671.aux_sym_6522
