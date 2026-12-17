import Proofs.Matrix.MatrixSubmoduleIdeal2
import Proofs.Matrix.MatrixDetIdealEq5
import Proofs.PowerSeries.PowerSeriesLaurentIdeal2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_6424
open Matrix
open aux_sym_7836 (AuxNs4060)
variable {n l p m N : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {a : AuxStruct76 n m R} {I : Ideal A} {π : A} {x x₁ x₂ : R →+* A} {g Γ Y₁ Y₂ : aux_sym_5046 n A}

abbrev aux_sym_5374 := ∀ {p : ℕ}, Loc p → Prop
theorem aux_lem_30575 {P Q : aux_sym_5374} (a : auxDef_3532 fun e _ => P e) (b : auxDef_3532 fun e _ => P e → Q e) : auxDef_3532 fun e _ => Q e := fun s =>
  let ⟨c, h, u⟩ := a s
  let ⟨c', _, v⟩ := b s
  ⟨c + c', by omega, fun p e t l => v p e t (by omega) (u p e t (by omega))⟩
theorem aux_sym_1102 {Q : ∀ (_ : ℕ) {n l : ℕ}, AuxNs4060 n l → (Fin l → ℤ) → aux_sym_5566.AuxStruct24 l → Prop} (h : auxDef_4276 fun p _ _ H μ Λ _ => Q p H μ Λ) {P : aux_sym_5374}
    (k : ∀ p (e : Loc p), (∀ Λ, Q p e.H e.μ Λ) → P e) : auxDef_3532 fun e _ => P e := fun s =>
  (h _ _ s.H s.hH.1).imp fun c u => ⟨u.1, fun p e t l => k p e fun Λ => by
    subst t
    exact u.2 Λ p _ e.v.hp.1 l fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; rw [abs_le]; omega⟩
theorem aux_sym_111 (j : A →+* B) (i : Function.Injective j) (y : R →+* B) (h : ∀ f, ∃ s, j s = y f) : ∃ x, j.comp x = y := by
  choose s hs using h
  exact ⟨⟨⟨⟨s, i (by simp [hs])⟩, fun _ _ => i (by simp [hs])⟩, i (by simp [hs]), fun _ _ => i (by simp [hs])⟩, RingHom.ext hs⟩
theorem ideal_lem_38 [IsAdicComplete I A] (h : π ∈ I) : IsAdicComplete (Ideal.span {π}) A := by
  have h1 : IsHausdorff (Ideal.span {π}) A := ⟨fun b c => aux_sym_6671.aux_sym_6522.eq_zero_of_ideal_lem_4 (I := I) fun k => by
    obtain ⟨w, e⟩ := (aux_sym_7689.aux_lem_2476 k _ _).1 (c k)
    exact sub_zero b ▸ e ▸ Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow h k)⟩
  have h2 : IsPrecomplete (Ideal.span {π}) A := ⟨fun f c => by
    choose w hw using fun k => (aux_sym_7689.aux_lem_2476 k _ _).1 (c k.le_succ)
    obtain ⟨v, e, -⟩ := aux_sym_35 I (fun v k => w k + π * v (k + 1)) fun k v v' e i => by
      rw [add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
      exact Ideal.mul_mem_mul h (e _)
    refine ⟨f 0 - v 0, fun k => (aux_sym_7689.aux_lem_2476 k _ _).2 ⟨v k, ?_⟩⟩
    induction k with
    | zero => simp
    | succ k ih => linear_combination ih - hw k - π ^ k * congrFun e k⟩
  exact ⟨⟩
theorem AuxStruct77.of_ring_hom_lem_67 (E : AuxStruct77 H μ A) (τ : A →+* B) (i : Function.Injective τ) (h : auxDef_3608 H Λ (g.map τ)) : auxDef_3608 H Λ g := by
  have k : gᵀ * aux_sym_9261 H.L A * g = aux_sym_9261 H.L A := Matrix.map_injective i (by
    simp only [Matrix.map_mul, aux_eq_lem_6327]; exact L.aux_sym_10576.aux_sym_9261 h.1.2 (mul_nonsing_inv _ (det_lem_27 h)))
  refine ⟨⟨isUnit_of_mul_isUnit_right (k.symm ▸ (isUnit_iff_isUnit_det _).2 E.k), fun v => Matrix.map_injective i ?_⟩,
    fun u v c => h.2 u v fun z => c (i (z.trans (map_zero τ).symm))⟩
  simp only [Matrix.map_mul, ← aux_eq_lem_10227, ← aux_eq_lem_1058]
  exact h.1.2 _
namespace aux_sym_4778
variable (W : aux_sym_4778 p H μ Λ) (o : a.AuxNs149 p H μ Λ) (d : aux_sym_6279 p I π) (u : IsRegular Γ.det)
include W o d u
theorem eq_of_ideal_lem_16 (m₁ : AuxNs462 (Ideal.span {π}) x x₁) (t₁ : aux_sym_6522 H a I x x₁ Y₁) (f₁ : AuxNs6441 H μ (Y₁ * Γ)) (m₂ : AuxNs462 (Ideal.span {π}) x x₂)
    (t₂ : aux_sym_6522 H a I x x₂ Y₂) (f₂ : AuxNs6441 H μ (Y₂ * Γ)) : x₁ = x₂ ∧ Y₁ = Y₂ := by
  obtain ⟨a₁, c, -⟩ := ((W.ch _ _ a o).1 A I π x _ d m₁).2 _ t₁
  have a₂ := det_lem_27 (((W.ch _ _ a o).1 A I π x _ d m₂).2 _ t₂).1
  exact Prod.ext_iff.1 ((W.aux_sym_3679 o d x a₁ fun i j h => by
    simpa [one_apply_ne (ne_of_apply_ne (H.wt · ⬝ᵥ μ) h.ne), Ideal.mem_span_singleton] using c i j).unique (y₁ := (x₁, Y₁))
      (y₂ := (x₂, Y₂)) ⟨m₁, t₁, (mul_nonsing_inv _ (det_lem_27 a₁)).symm ▸ aux_iff_lem_1697.2 (aux_lem_25459 (aux_sym_233 μ).zero_mem _)⟩ ⟨m₂, t₂,
        of_det_lem_7 f₂ (det_mul Y₂ Γ ▸ a₂.isRegular.mul u) (by rwa [mul_assoc, nonsing_inv_mul_cancel_left _ _ a₂])⟩)
omit u in
theorem ideal_exists_of_ring_hom_lem_2 (x : R →+* A) {Z : aux_sym_3583 n A} (z : AuxNs1402 H μ Λ Z) (f : AuxNs6441 H μ (ex H (π • Z) * Γ)) :
    ∃ x' Y, AuxNs462 (Ideal.span {π}) x x' ∧ aux_sym_6522 H a I x x' Y ∧ AuxNs6441 H μ (Y * Γ) := by
  have E := W.aux_sym_1573 A I d.2.2.1 d.2.2.2.1
  have z' := aux_sym_8288.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z π
  obtain ⟨x', ⟨m1, Y, t, y⟩, -⟩ := (W.ch _ _ a o).2.2 A I π x d _ (aux_sym_8288.aux_sym_191 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z)
  refine ⟨x', Y, m1, t, ?_⟩
  have := aux_sym_3805 y f
  rwa [mul_assoc, ← mul_assoc (ex H _), smul_neg, E.aux_eq_lem_14751 z', one_mul] at this
end aux_sym_4778

theorem aux_sym_1523 (ty : aux_sym_1345) (fb : aux_sym_10213) (aux_sym_7426 : AuxNs2885) (aux_sym_6886 : powerSeriesIdealRingHomDef) (aux_sym_6011 : idealDef_100) (aux_sym_10558 : coeffFinsuppDef) (ext : auxDef_10730) : idealDef_74 :=
  aux_lem_30575 aux_sym_6011 (aux_lem_30575 aux_sym_10558 (aux_lem_30575 ext (aux_sym_1102 (aux_decl_3 ty fb aux_sym_7426) fun p e W ext aux_sym_10558 aux_sym_6011 r m R _ a x G₂ G g o aux_sym_10448 aux_sym_6129 al h_step_41827 aux_sym_1524 wn b c => by
  replace W := W ⊤
  obtain ⟨ty, fb, -⟩ := W.ch _ _ a o
  obtain ⟨-, l', P, -⟩ := aux_sym_6886 p 1 _ _ W.hp.1 r.aux_sym_9569.1.1 r.aux_sym_9569.1.2.1
  replace l' := l' _ r.aux_sym_9569.1
  obtain ⟨h_step_21536, aux_sym_2277, aux_sym_4537, st⟩ := r.aux_sym_3807
  have := aux_sym_7689.aux_sym_94 r
  have inj : Function.Injective r.ι := (injective_iff_map_eq_zero _).2 fun s h => aux_sym_7689.aux_sym_6847 P.2 (α := {s // r.ι s = 0}) (·.1)
    (fun s => let ⟨s', e⟩ := st s.1 (by rw [s.2]; exact dvd_zero _); ⟨1, ⟨s', h_step_21536.1.left.mul_left_eq_zero_iff.1 (by
      rw [← map_natCast r.ι, ← map_mul, ← e, s.2])⟩, by rw [mul_one]; exact e⟩) ⟨s, h⟩
  obtain ⟨y, hy⟩ := aux_sym_111 (Ideal.quotientMap _ r.ι (aux_sym_5684 (p := p) _)) (Ideal.quotientMap_injective' fun s h =>
    Ideal.mem_span_singleton.2 (st s (Ideal.mem_span_singleton.1 h))) ((Ideal.Quotient.mk _).comp x) fun f =>
      let ⟨s, h⟩ := (r.res.2.2.2 _).1 (aux_sym_6129 f); ⟨Ideal.Quotient.mk _ s, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 h)).symm⟩
  choose τ hτ using fun i => Ideal.Quotient.mk_surjective (y (a.t i))
  obtain ⟨x₁, ⟨rfl, -⟩, -⟩ := aux_sym_10448 _ _ P.2 (Ideal.mem_span_singleton_self _) y τ hτ
  have m1 : AuxNs462 (Ideal.span {(p : r.O)}) (r.ι.comp x₁) x := fun f => Ideal.Quotient.eq.1 (DFunLike.congr_fun hy f).symm
  choose w hw using fun i => Ideal.mem_span_singleton.1 (m1 (a.t i))
  choose D J aux_sym_5952 using fun i : Fin m ⊕ Fin e.s.N × Fin e.s.N => (aux_sym_10558 r).1 (Sum.elim w (fun q : _ × _ => g q.1 q.2) i) (by
    rcases i with i | q
    · exact IsAlgebraic.of_smul (y := (p : r.ι.range)) (mem_nonZeroDivisors_of_ne_zero fun z => h_step_21536.1.ne_zero
        (congrArg Subtype.val z)) ((hw i ▸ (al i).sub (isAlgebraic_algebraMap (⟨_, x₁ (a.t i), rfl⟩ : r.ι.range)) :
          IsAlgebraic r.ι.range (p * w i)))
    · exact h_step_41827 _ _)
  obtain ⟨aux_sym_1403, iA, -, ad⟩ := aux_sym_6011 r
  obtain ⟨j, d, aux_sym_1282, hj⟩ : ∃ j d, 2 * j ≤ d ∧ ∀ i, r.τ.1 ^ j * Sum.elim w (fun q : _ × _ => g q.1 q.2) i ∈ r.A d :=
    ⟨∑ i, J i, 2 * ∑ i, J i + ∑ i, D i, by omega, fun i => by
      obtain ⟨c, e⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (fun i _ => (J i).zero_le) (Finset.mem_univ i))
      have := Finset.single_le_sum (fun i _ => (D i).zero_le) (Finset.mem_univ i)
      exact aux_sym_1403 (show D i ≤ _ by omega) (by rw [e, pow_add, mul_assoc]; exact mul_mem (aux_sym_7689.aux_sym_6289 r _ _) (aux_sym_5952 i))⟩
  obtain ⟨u, π, hu, hπ, pd', -⟩ := ad d j aux_sym_1282
  have := pd'.2.2.1
  have h_step_19738 : ∀ z : r.O, π.1 * (r.τ.1 ^ j * z) = p * z := fun z => by
    rw [hπ, mul_assoc, ← mul_assoc _ _ z, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  have le : ∀ (v : r.A d) z, v.1 = p * z → Ideal.span {v} ≤ (Ideal.span {(p : r.O)}).comap (r.A d).subtype := fun v z h =>
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton.2 ⟨z, h⟩)
  obtain ⟨x₂, ⟨aux_sym_1112, t2⟩, -⟩ := o.aux_sym_4369 _ _ (ideal_lem_38 pd'.2.2.2.2.1) (Ideal.mem_span_singleton.2 ⟨⟨_, aux_sym_7689.aux_sym_6289 r d j⟩, Subtype.ext
    (by simpa using (h_step_19738 1).symm)⟩) ((r.ι.codRestrict _ (iA d)).comp x₁) (fun i => ⟨_, iA d (x₁ (a.t i))⟩ + π * ⟨_, hj (.inl i)⟩)
    fun i => Ideal.mem_span_singleton.2 ⟨_, add_sub_cancel_left _ _⟩
  obtain rfl : (r.A d).subtype.comp x₂ = x := (o.aux_sym_4369 _ _ h_step_21536.2 (Ideal.mem_span_singleton_self _) _ _ fun i => m1 _).unique
    ⟨fun f => le π _ hπ (aux_sym_1112 f), fun i => (congrArg Subtype.val (t2 i)).trans ((congrArg (r.ι (x₁ (a.t i)) + ·)
      ((h_step_19738 _).trans (hw i).symm)).trans (add_sub_cancel _ _))⟩ ⟨m1, fun _ => rfl⟩
  obtain ⟨⟨Y, t, -⟩, ty2⟩ := ty _ _ π _ x₂ pd' aux_sym_1112
  have aux_sym_10625 := (ty2 Y t).1
  have h_step_15089 : aux_sym_6522 e.H a _ (r.ι.comp x₁) _ _ := of_ring_hom_lem_90 t (r.A d).subtype (le u _ hu)
  obtain ⟨G₁, aux_sym_8407, -⟩ := (fb _ r.φ₁ x₁ P l').1
  have aux_sym_7411 := of_ring_hom_lem_48 aux_sym_10625 (r.A d).subtype
  have c1 := aux_sym_828 c (aux_sym_7539 (((fb _ _ _ h_step_21536 aux_sym_2277).2 _ (aux_lem_18129 aux_sym_8407 r.ι r.aux_sym_9569.2.1)).2.2 _ _ _ b h_step_15089) (det_lem_27 aux_sym_7411))
  obtain ⟨G', hG'⟩ := ((W.aux_decl_187 P).aux_lem_18806 wn).2.1
  obtain ⟨c₀, hc⟩ := ext r _ ((Y.map (r.A d).subtype)⁻¹ * g) G₁ G' d j (fun s t => by
    rw [← aux_lem_25977 (det_lem_27 aux_sym_10625), mul_apply, Finset.mul_sum]
    exact sum_mem fun q _ => mul_left_comm (Y⁻¹ s q).1 _ _ ▸ mul_mem (Y⁻¹ s q).2 (hj (.inr (q, t)))) (by
      rw [c1, mul_assoc, ← Matrix.map_mul, hG']
      ext s t
      simp [mul_apply, one_apply, apply_ite r.ι, mul_comm])
  have a0 : auxDef_3608 e.H ⊤ c₀ := (W.aux_decl_187 P).of_ring_hom_lem_67 r.ι inj (hc ▸ aux_lem_31527 (aux_lem_28887 aux_sym_7411) ⟨aux_sym_1524, fun _ _ _ => trivial⟩)
  have c0 : AuxNs4985 r.φ₁ G G₁ c₀ := Matrix.map_injective inj (by
    rw [hc] at c1
    simp only [Matrix.map_mul]
    exact c1.trans (congrArg (· * _) (Matrix.ext fun s t => DFunLike.congr_fun r.aux_sym_9569.2.1 _)))
  obtain ⟨⟨f, k⟩, ⟨F, Y₁, t1, e1⟩, -⟩ := W.move o P l' (fun s h => st s (Ideal.mem_span_singleton.1 (aux_sym_4537.isPrime.mem_of_pow_mem p
    (Ideal.mem_span_singleton.2 (by simpa using map_dvd r.ι h))))) aux_sym_8407 wn (aux_lem_28887 a0) (aux_sym_7539 c0 (det_lem_27 a0))
  have h_step_41795 := aux_decl_266 W.hp.1 W.hp.2 h_step_21536
  have t1 := of_ring_hom_lem_90 t1 r.ι (aux_sym_5684 _)
  have aux_sym_9946 : AuxNs462 (Ideal.span {(p : r.O)}) (r.ι.comp f) ((r.A d).subtype.comp x₂) := fun s => by
    simpa only [sub_sub_sub_cancel_right] using sub_mem (m1 s) (t1.1 s)
  obtain ⟨Y', t', -⟩ := (ty _ _ _ _ _ h_step_41795 aux_sym_9946).1
  obtain ⟨a1, -, -, co⟩ := (ty _ _ _ _ _ h_step_41795 t1.1).2 _ t1
  refine ⟨f, k, F, (a1.1.1.mul_right_cancel ?_ : Y' = g * k.map r.ι) ▸ t'⟩
  rw [(ty _ _ _ _ _ h_step_41795 m1).1.unique (co _ _ aux_sym_9946 t') h_step_15089, mul_assoc, ← Matrix.map_mul, e1, aux_lem_25977 (det_lem_27 a0), ← hc, Matrix.mul_inv_rev,
    mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det g).1 aux_sym_1524.1), nonsing_inv_nonsing_inv _ (det_lem_27 aux_sym_7411)])))

end aux_sym_6671.aux_sym_4504.aux_sym_6424
