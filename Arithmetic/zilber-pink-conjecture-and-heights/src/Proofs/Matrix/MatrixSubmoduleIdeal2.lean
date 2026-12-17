import Proofs.Matrix.MatrixDetIdealEq4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_6424
open Matrix MvPowerSeries
open aux_sym_7836 (AuxNs4060)
variable {n l p m : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A R : Type} [CommRing A] [CommRing R] {a : AuxStruct76 n m R}

variable (m A) in
abbrev aux_sym_2169 : Ideal (aux_sym_4890 m A) := Ideal.span (Set.range X)
theorem coeff_sum_iff_lem (r : ℕ) (f : aux_sym_4890 m A) : f ∈ aux_sym_2169 m A ^ r ↔ ∀ d : Fin m →₀ ℕ, ∑ i, d i < r → coeff d f = 0 := by
  classical
  have aux_sym_822 : ∀ i (g : aux_sym_4890 m A) d, coeff d (X i * g) = if Finsupp.single i 1 ≤ d then coeff (d - Finsupp.single i 1) g else 0 :=
    fun i g d => by rw [X_def, coeff_monomial_mul, one_mul]
  have dg : ∀ i (d : Fin m →₀ ℕ), ∑ j, (d + Finsupp.single i 1 : Fin m →₀ ℕ) j = ∑ j, d j + 1 := fun i d => by
    simp [Finset.sum_add_distrib, Finsupp.single_apply]
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    rw [pow_succ']
    refine ⟨fun h => Submodule.mul_induction_on (C := fun f => ∀ d : Fin m →₀ ℕ, ∑ i, d i < r + 1 → coeff d f = 0) h
      (fun u hu v aux_sym_6589 d e => ?_) fun u v a b d e => by rw [map_add, a d e, b d e, add_zero],
      fun h => ?_⟩
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hu
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [mul_comm (c i), mul_assoc, aux_sym_822]
      split_ifs with q
      · refine (ih _).1 (Ideal.mul_mem_left _ _ aux_sym_6589) _ ?_
        have := dg i (d - Finsupp.single i 1)
        rw [tsub_add_cancel_of_le q] at this
        omega
      · rfl
    obtain ⟨g, hg⟩ : ∃ g : Fin m → aux_sym_4890 m A, ∀ i d, coeff d (g i) = if ∀ j < i, d j = 0 then coeff (d + Finsupp.single i 1) f else 0 :=
      ⟨fun i d => _, fun _ _ => rfl⟩
    have e : f = ∑ i, X i * g i := MvPowerSeries.ext fun d => by
      have t : ∀ i, coeff d (X i * g i) = if d i ≠ 0 ∧ ∀ j < i, d j = 0 then coeff d f else 0 := fun i => by
        rw [aux_sym_822, hg, ite_and]
        refine ite_congr (by rw [Finsupp.single_le_iff, Nat.one_le_iff_ne_zero]) (fun q => ite_congr (propext (forall₂_congr
          fun j c => by simp [c.ne])) (fun _ => ?_) fun _ => rfl) fun _ => rfl
        rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 q))]
      simp only [map_sum, t]
      by_cases z : ∃ i, d i ≠ 0
      · obtain ⟨i, aux_sym_7635, aux_sym_4725⟩ := (wellFounded_lt (α := Fin m)).has_min {i | d i ≠ 0} z
        have aux_sym_5959 : ∀ j < i, d j = 0 := fun j c => by_contra fun q => aux_sym_4725 j q c
        rw [Finset.sum_eq_single i (fun j _ c => ite_eq_right fun q => (lt_or_gt_of_ne c).elim (fun c => q.1 (aux_sym_5959 j c))
          fun c => aux_sym_7635 (q.2 i c)) (by simp), ite_eq_left ⟨aux_sym_7635, aux_sym_5959⟩]
      · simp [h d (by simp [fun i => not_not.1 (not_exists.1 z i)])]
    rw [e]
    refine sum_mem fun i _ => Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) ((ih _).2 fun d c => ?_)
    rw [hg, h _ (by rw [dg]; omega), ite_self]
theorem aux_iff_lem_1869 (f : aux_sym_4890 m A) : f ∈ aux_sym_2169 m A ↔ constantCoeff f = 0 := by
  rw [← pow_one (aux_sym_2169 m A), coeff_sum_iff_lem]
  refine ⟨fun h => h 0 (by simp), fun h d c => ?_⟩
  rwa [show d = 0 from Finsupp.ext fun i => Finset.sum_eq_zero_iff.1 (Nat.lt_one_iff.1 c) i (Finset.mem_univ i)]
theorem aux_lem_22557 (P : AuxNs4262 p A) (r : ℕ) : AuxNs4262 p (aux_sym_4890 m A ⧸ aux_sym_2169 m A ^ r) := by
  classical
  refine aux_lem_9676 (ι := {d : Fin m →₀ ℕ // ∑ i, d i < r}) (AddEquiv.ofBijective (QuotientAddGroup.lift (aux_sym_2169 m A ^ r).toAddSubgroup
    (Pi.addMonoidHom fun d : {d : Fin m →₀ ℕ // ∑ i, d i < r} => (coeff d.1).toAddMonoidHom)
    fun f h => funext fun d => (coeff_sum_iff_lem r f).1 h d.1 d.2) ⟨?_, fun v => ?_⟩) P
  · refine (injective_iff_map_eq_zero _).2 fun f h => ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((coeff_sum_iff_lem r f).2 fun d c => congrFun h ⟨d, c⟩)
  · exact ⟨Ideal.Quotient.mk _ fun d => if c : ∑ i, d i < r then v ⟨d, c⟩ else 0, funext fun d => dif_pos d.2⟩

variable (p H μ Λ a) in
def idealDef_49 : Prop := ∀ (A : Type) [CommRing A] I (π : A) x x', aux_sym_6279 p I π → AuxNs462 (Ideal.span {π}) x x' →
  (∃! Y, aux_sym_6522 H a I x x' Y) ∧ ∀ Y, aux_sym_6522 H a I x x' Y → auxDef_3608 H Λ Y ∧ aux_sym_5566.idealDef_9 (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', auxDef_3608 H Λ Y' ∧ Y * aux_sym_2935 p H μ A = aux_sym_2935 p H μ A * Y') ∧
    ∀ x'' Y', AuxNs462 (Ideal.span {π}) x' x'' → aux_sym_6522 H a I x' x'' Y' → aux_sym_6522 H a I x x'' (Y' * Y)
variable (p H μ Λ a) in
def idealDef_108 : Prop := ∀ (A : Type) [CommRing A] I (π : A) x, aux_sym_6279 p I π →
  ∀ Z, AuxNs1402 H μ Λ Z → ∃! x', AuxNs462 (Ideal.span {π}) x x' ∧ ∃ Y, aux_sym_6522 H a I x x' Y ∧ AuxNs6441 H μ (Y * ex H (π • Z))
variable (p H μ Λ) in
structure aux_sym_4778 : Prop where
  hp : p.Prime ∧ 3 < p
  aux_sym_1573 : ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → AuxStruct77 H μ A
  ch : ∀ m (R : Type) [CommRing R] (a : AuxStruct76 n m R), a.AuxNs149 p H μ Λ → idealDef_49 p H μ Λ a ∧ derivationIdealRingHomDef_6 p H μ Λ a ∧ idealDef_108 p H μ Λ a
theorem aux_decl_3 (ty : aux_sym_1345) (fb : aux_sym_10213) (aux_sym_7426 : AuxNs2885) : auxDef_4276 fun p _ _ H μ Λ _ => aux_sym_4778 p H μ Λ :=
  both ty (both fb (both aux_sym_7426 (of_ideal_prime_lem_8 fun _ _ _ _ _ _ _ hp o E aux_sym_7426 fb ty => ⟨⟨hp, o⟩, E, fun m R _ a k =>
    ⟨ty m R a k, fb m R a k, fun A _ I π x h => (aux_sym_7426 m R a k A I π x h).1⟩⟩)))
namespace aux_sym_4778
variable (W : aux_sym_4778 p H μ Λ) (o : a.AuxNs149 p H μ Λ)
include W
theorem aux_decl_187 (P : AuxNs4262 p A) : AuxStruct77 H μ A := W.aux_sym_1573 A _ P.2 (Ideal.mem_span_singleton_self _)
include o
theorem aux_sym_3679 {I : Ideal A} {π : A} (d : aux_sym_6279 p I π) (x : R →+* A) {k : aux_sym_5046 n A} (aux_sym_5336 : auxDef_3608 H Λ k)
    (h : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ k i j) : ∃! s : (R →+* A) × aux_sym_5046 n A, AuxNs462 (Ideal.span {π}) x s.1 ∧
      aux_sym_6522 H a I x s.1 s.2 ∧ AuxNs6441 H μ (k * s.2⁻¹) := by
  obtain ⟨ty, -, aux_sym_7426⟩ := W.ch _ _ a o
  have := d.2.2.1
  have E := W.aux_sym_1573 A I this d.2.2.2.1
  obtain ⟨Z, ⟨z, f⟩, -⟩ := E.exists_of_ideal_lem d.2.1 (IsAdicComplete.le_jacobson_bot I d.2.2.2.2.1) aux_sym_5336 h
  obtain ⟨x', ⟨m1, Y, t, y⟩, u⟩ := aux_sym_7426 A I π x d Z z
  have e := E.aux_lem_4144 (aux_sym_8288.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z π)
  refine ⟨(x', Y), ⟨m1, t, ?_⟩, fun s ⟨aux_sym_1112, t', y'⟩ => ?_⟩
  · have := aux_sym_3805 f (aux_lem_100 y (det_lem_27 (aux_lem_31527 ((ty A I π x x' d m1).2 Y t).1 e)))
    rwa [Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_lem_27 e)] at this
  have b := ((ty A I π x _ d aux_sym_1112).2 _ t').1
  have := aux_sym_3805 (aux_lem_100 y' (det_lem_27 (aux_lem_31527 aux_sym_5336 (aux_lem_28887 b)))) f
  rw [Matrix.mul_inv_rev, mul_assoc, nonsing_inv_mul_cancel_left _ _ (det_lem_27 aux_sym_5336), nonsing_inv_nonsing_inv _ (det_lem_27 b)] at this
  obtain rfl := u _ ⟨aux_sym_1112, _, t', this⟩
  exact Prod.ext rfl ((ty A I π x _ d aux_sym_1112).1.unique t' t)
theorem move {φ : A →+* A} (P : AuxNs4262 p A) (L' : Lift p φ) (r : auxDef_5292 p A) {x : R →+* A} {G₀ G k : aux_sym_5046 n A} (b : aux_sym_7528 p H a φ x G₀)
    (w : aux_sym_1456 p H μ Λ G) (aux_sym_5336 : auxDef_3608 H Λ k) (c : AuxNs4985 φ G₀ G k) : ∃! s : (R →+* A) × aux_sym_5046 n A, AuxStruct302 p H μ Λ a φ G s.1 s.2 ∧
      ∃ Y, aux_sym_6522 H a (Ideal.span {(p : A)}) x s.1 Y ∧ s.2 * Y = k := by
  obtain ⟨ty, fb, -⟩ := W.ch _ _ a o
  have d := aux_decl_266 W.hp.1 W.hp.2 P
  obtain ⟨⟨x', Y⟩, ⟨m1, t, y⟩, u⟩ := W.aux_sym_3679 o d x aux_sym_5336 fun i j h => aux_sym_27 L' r (by
    obtain ⟨g, -, rfl⟩ := w
    obtain ⟨g₀, g1, rfl⟩ := ((fb A φ x P L').2 _ b).1
    have e : aux_sym_2935 p H μ A * (g * k * g₀⁻¹) = k.map φ * aux_sym_2935 p H μ A := by
      rw [← mul_assoc, ← mul_assoc, c, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (det_lem_27 g1)]
    have e := congrFun₂ e i j
    have := abs_le.1 ((W.aux_decl_187 P).w i); have := abs_le.1 ((W.aux_decl_187 P).w j)
    obtain ⟨d, hd⟩ : ∃ d, (1 - H.wt i ⬝ᵥ μ).toNat = (1 - H.wt j ⬝ᵥ μ).toNat + (d + 1) :=
      ⟨(H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ - 1).toNat, by omega⟩
    rw [aux_sym_2935, diagonal_mul, mul_diagonal, hd, pow_add, mul_assoc, mul_comm (k.map φ i j), pow_succ', mul_assoc] at e
    exact ⟨_, ((P.1.pow _).left e).symm⟩)
  have aux_sym_2778 := ((ty A _ _ x _ d m1).2 _ t).1
  obtain ⟨G₁, aux_sym_8407, -⟩ := (fb A φ x' P L').1
  refine ⟨(x', k * Y⁻¹), ⟨⟨aux_lem_31527 aux_sym_5336 (aux_lem_28887 aux_sym_2778), y, G₁, aux_sym_8407, aux_sym_828 (aux_sym_7539 (((fb A φ x P L').2 _ b).2.2 _ _ _ aux_sym_8407 t) (det_lem_27 aux_sym_2778)) c⟩, Y, t,
    nonsing_inv_mul_cancel_right _ _ (det_lem_27 aux_sym_2778)⟩, ?_⟩
  rintro ⟨x₂, k₂⟩ ⟨f, Y₂, t₂, rfl⟩
  have e := mul_nonsing_inv_cancel_right Y₂ k₂ (det_lem_27 ((ty A _ _ x _ d t₂.1).2 _ t₂).1)
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (u (x₂, Y₂) ⟨t₂.1, t₂, e.symm ▸ f.2.1⟩)
  exact Prod.ext rfl e.symm
theorem aux_lem_2414 (aux_sym_6886 : powerSeriesIdealRingHomDef) {m' : ℕ} {φ₀ : A →+* A} {φ : aux_sym_4890 m' A →+* aux_sym_4890 m' A} (w : ringHomDef_14 p φ₀ φ) {G : aux_sym_5046 n (aux_sym_4890 m' A)} (wn : aux_sym_1456 p H μ Λ G)
    {x : R →+* A} {k : aux_sym_5046 n A} (f : AuxStruct302 p H μ Λ a φ₀ (G.map constantCoeff) x k) : ∃! s : (R →+* aux_sym_4890 m' A) × aux_sym_5046 n (aux_sym_4890 m' A),
      AuxStruct302 p H μ Λ a φ G s.1 s.2 ∧ constantCoeff.comp s.1 = x ∧ s.2.map constantCoeff = k := by
  obtain ⟨-, l', P, -, -, c1, c2, -⟩ := aux_sym_6886 p m' A φ₀ W.hp.1 w.1 w.2.1
  obtain ⟨-, fb, -⟩ := W.ch _ _ a o
  obtain ⟨aux_sym_5336, aux_sym_5555, G₁, b, c⟩ := of_ring_hom_lem_96 f C (RingHom.ext w.2.2.2)
  rw [Ideal.span_insert] at c2
  have j : aux_sym_2169 m' A ≤ (aux_sym_2169 m' A ^ 2).comap φ := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact show φ (X i) ∈ _ from w.2.2.1 i ▸ Ideal.pow_le_pow_right W.hp.1.two_le (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) p))
  refine (existsUnique_congr fun s => and_congr_right' (and_congr ?_ ?_)).1 (aux_sym_216 o fb (W.aux_decl_187 P) (aux_sym_2169 m' A) c2 P
    (aux_lem_22557 w.1) (l' φ w) (fun r => (Ideal.pow_right_mono j _).trans ((Ideal.le_comap_pow φ _).trans (Ideal.comap_mono (by
      rw [← pow_mul]; exact Ideal.pow_le_pow_right (by omega))))) wn (z₀ := C.comp x) aux_sym_5336 aux_sym_5555 fun G₂ b' => ?_)
  · exact (forall_congr' fun f => (aux_iff_lem_1869 _).trans (by rw [map_sub, sub_eq_zero]; rfl)).trans RingHom.ext_iff.symm
  · exact (forall₂_congr fun i j => (aux_iff_lem_1869 _).trans (by rw [Matrix.sub_apply, map_sub, sub_eq_zero]; rfl)).trans Matrix.ext_iff
  · rw [(fb _ φ _ P (l' φ w)).1.unique b' b, ← c, Matrix.map_mul, Matrix.map_mul]
    exact congrArg (· * _) (Matrix.ext fun i j => Ideal.Quotient.eq.2 (by rw [pow_one, aux_iff_lem_1869]; simp))
end aux_sym_4778

theorem aux_sym_445 (ty : aux_sym_1345) (fb : aux_sym_10213) (aux_sym_7426 : AuxNs2885) (aux_sym_6886 : powerSeriesIdealRingHomDef) : idealRingHomDef_10 := both (aux_decl_3 ty fb aux_sym_7426) (of_ideal_prime_lem_8 fun p _ _ _ _ _ _ hp _ _ W _ _ _ a o
    A _ m' φ₀ φ x₀ G₀ G k₀ w r b wn aux_sym_5336 c => by
  obtain ⟨s, ⟨f, t⟩, u⟩ := W.move o w.1 w.2.1 (fun a h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    (IsReduced.eq_zero _ ⟨p, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)⟩))) b (of_ring_hom_lem_53 wn _) aux_sym_5336 c
  obtain ⟨z, ⟨f', e1, e2⟩, u'⟩ := W.aux_lem_2414 o aux_sym_6886 w wn f
  refine ⟨z, ⟨f'.1, f'.2.1, f'.2.2, e1 ▸ e2 ▸ t⟩, fun y ⟨aux_sym_2778, y2, h_step_28263, aux_sym_9215⟩ => ?_⟩
  have := Prod.ext_iff.1 (u (_, _) ⟨of_ring_hom_lem_96 ⟨aux_sym_2778, y2, h_step_28263⟩ constantCoeff (eq_of_ring_hom_lem_23 aux_sym_6886 hp w).symm, aux_sym_9215⟩)
  exact u' y ⟨⟨aux_sym_2778, y2, h_step_28263⟩, this⟩)

end aux_sym_6671.aux_sym_4504.aux_sym_6424
