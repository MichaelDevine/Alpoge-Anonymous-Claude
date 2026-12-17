import Proofs.Matrix.MatrixSubmoduleIdeal3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.AuxNs4163
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424
open aux_sym_7836 (AuxNs4060)
open Lie (AuxNs120)
open aux_sym_5566 (G AuxStruct242 aux_sym_8465)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : aux_sym_5046 n A}
variable {m : ℕ} {R : Type} [CommRing R] {φ : A →+* A} {u u' : aux_sym_5046 n A}

theorem of_ring_hom_lem_92 {a : AuxStruct76 n m R} {ψ : B →+* B} {x : R →+* A} (h : aux_sym_7528 p H a φ x g) (f : A →+* B) (e : f.comp φ = ψ.comp f) :
    aux_sym_7528 p H a ψ (f.comp x) (g.map f) := by
  obtain ⟨Y, ⟨h1, q, h2, h3⟩, rfl⟩ := h
  rw [aux_sym_7528, ← RingHom.comp_assoc x f ψ, ← e]
  refine ⟨Y.map f, ⟨fun r => Set.mem_of_eq_of_mem (map_sub f _ _).symm (pm f (h1 r)), fun J => f (q J), fun J => by simpa using congrArg f (h2 J),
    fun k => (h3 k).mono fun N h i j => ?_⟩, Matrix.map_mul⟩
  simpa [Matrix.sum_apply] using aux_sym_5200.mem_of_ideal_ring_hom_lem (pm f) (h i j)
theorem aux_eq_lem_3120 (d : IsUnit u.det) (e : g * u = g' * u) : g = g' := ((isUnit_iff_isUnit_det _).2 d).mul_right_cancel e
theorem aux_eq_lem_14699 (d : aux_sym_10287 A) (x : aux_sym_3583 n A) : (ad H.L A x).map d = ad H.L A (d ∘ x) := Matrix.ext fun i j => by
  simp [sum_eq_lem_148, mul_comm]
theorem aux_lem_12151 (γ : aux_sym_8465 H A) (a : AuxNs120 H.L g) (d : aux_sym_10287 A) : ∃ y, g⁻¹ * g.map d = ad H.L A y := γ.toAuxStruct77.aux_decl_300 fun i => by
  have v := det_lem_27 (aux_iff_lem_1595.2 a)
  have z : d ∘ (Pi.single i 1 : aux_sym_3583 n A) = 0 := funext fun j => by by_cases e : j = i <;> simp [e]
  have y : d ∘ (g *ᵥ Pi.single i 1) = g.map d *ᵥ Pi.single i 1 := funext fun j => by simp
  have := congrArg (·.map d) (a.2 (Pi.single i 1))
  simp only [aux_lem_23233, aux_eq_lem_14699, z, y, L.aux_eq_zero_lem_1359, mul_zero, add_zero] at this
  rw [← mulVec_mulVec, L.aux_sym_10576.aux_eq_lem_13733 (aux_lem_28887 (aux_iff_lem_1595.2 a)).1.2 (nonsing_inv_mul _ v), mul_assoc, mul_assoc, this,
    L.aux_sym_10576.aux_eq_lem_13733 a.2 (mul_nonsing_inv _ v), mul_add, mul_assoc, mul_assoc, nonsing_inv_mul_cancel_left _ _ v, add_sub_cancel_right]
theorem aux_sym_156 (γ : aux_sym_8465 H A) (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) {b : AuxStruct76 n m A} (o : b.AuxNs149 p H μ ⊤)
    (ch : ∀ (x : A →+* A) (d : aux_sym_10287 A) f, d (x f) = ∑ i, x (b.d i f) * d (x (b.t i))) (a : AuxNs120 H.L g) (f : AuxNs6441 H μ g)
    (wn : aux_sym_1456 p H μ ⊤ g') (e : AuxNs4985 b.φ b.G g' g) : ∃ A', AuxStruct76.AuxNs149 p H μ ⊤ ⟨b.t, b.d, A', b.φ, g'⟩ ∧
      ∀ (x : A →+* A) d, derivationRingHomSumDef H b ⟨b.t, b.d, A', b.φ, g'⟩ d x x (g.map x) := by
  have v := det_lem_27 (aux_iff_lem_1595.2 a)
  choose y hy using fun i => aux_lem_12151 γ a (b.d i)
  have E : ∀ i, g.map (b.d i) + g * ad H.L A (b.A i) = ad H.L A (g *ᵥ (y i + b.A i)) * g := fun i => by
    rw [← a.2, L.aux_sym_5935, ← hy, mul_add, mul_nonsing_inv_cancel_left _ _ v]
  have aux_sym_3875 : ∀ (x : A →+* A) d, derivationRingHomSumDef H b ⟨b.t, b.d, fun i => g *ᵥ (y i + b.A i), b.φ, g'⟩ d x x (g.map x) := fun x d => by
    have : (g.map x).map d = ∑ j, d (x (b.t j)) • (g.map (b.d j)).map x := Matrix.ext fun r s => by
      rw [Matrix.sum_apply]; exact (ch x d _).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    rw [derivationRingHomSumDef, this, L.sum_eq_of_finset_lem_161, L.sum_eq_of_finset_lem_161, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg (·.map x) (E j)
    simp only [Matrix.map_add _ (map_add x), Matrix.map_mul, ← aux_eq_lem_10227] at this
    rw [L.aux_sym_8511, L.aux_sym_8511, mul_smul_comm, smul_mul_assoc, ← smul_add]
    exact congrArg _ this
  refine ⟨fun i => g *ᵥ (y i + b.A i), ⟨o.pad, o.aux_sym_4369, o.dt, fun _ _ _ => trivial, fun i j => congrFun (sub_eq_zero.1 (γ.toAuxStruct77.inj
    (y := b.d i ∘ (g *ᵥ (y j + b.A j)) - b.d j ∘ (g *ᵥ (y i + b.A i)) - _) ?_)), ?_, fun i => aux_eq_lem_3120 v ?_, wn⟩, aux_sym_3875⟩
  · rw [L.aux_sym_6328, L.aux_sym_6328, L.aux_eq_lem_5927, ← aux_eq_lem_14699, ← aux_eq_lem_14699, sub_eq_zero]
    refine aux_eq_lem_3120 v (aux_decl_554 (fun x => sub_eq_zero.1 ((Derivation.commutator_apply x).symm.trans ((ch (.id A) _ x).trans
      (Finset.sum_eq_zero fun r _ => ?_)))) (E i) (E j) ?_)
    · simp [Derivation.commutator_apply, o.dt, apply_ite (b.d i), apply_ite (b.d j)]
    · rw [aux_eq_lem_14699, aux_eq_lem_14699, ← L.aux_eq_lem_5927, ← L.aux_sym_6328]; exact congrArg _ (funext (o.aux_sym_7285 i j))
  · obtain ⟨ε, hε⟩ := o.aux_sym_1211
    have aux_sym_10448 : ∀ (x : aux_sym_3583 n A) j, ∑ r, g (ε j) (ε r) * x (ε r) = ∑ s, g (ε j) s * x s := fun x j =>
      Fintype.sum_of_injective (fun r => (ε r).1) (Subtype.val_injective.comp ε.injective) _ _ (fun s z => by
        rw [f _ s ((ε j).2.1.trans_lt (lt_of_le_of_ne (abs_le.1 (w s)).1 fun t =>
          z ⟨ε.symm ⟨s, t.symm, trivial⟩, by simp⟩)), zero_mul]) fun _ => rfl
    have : (of fun i j => (g *ᵥ (y i + b.A i)) (ε j).1) = (of fun i j => b.A i (ε j).1) * (of fun i j => g (ε i) (ε j))ᵀ :=
      Matrix.ext fun i j => (aux_sym_10448 _ j).symm.trans (Finset.sum_congr rfl fun r _ => by
        have aux_sym_7479 : ad H.L A (y i) ∈ AuxStruct242 H A (aux_sym_233 μ) := by
          rw [← hy]
          exact aux_iff_lem_1332.2 (aux_iff_lem_1697.1 (aux_sym_3805 (aux_lem_100 f v) fun r s z => (congrArg (b.d i) (f r s z)).trans (map_zero _)))
        rw [Pi.add_apply, γ.toAuxStruct77.aux_decl_429 aux_sym_7479 (i := ε r) fun z => absurd (le_of_le_of_eq z (ε r).2.1 : (0 : ℤ) ≤ -1) (by omega), zero_add]
        exact mul_comm _ _)
    refine ⟨ε, (congrArg (fun M => IsUnit (det M)) this).mpr ?_⟩
    rw [det_mul, det_transpose]
    refine hε.mul (isUnit_det_of_right_inverse (B := of fun i j => g⁻¹ (ε i) (ε j))
      (Matrix.ext fun i j => (aux_sym_10448 (g⁻¹ · (ε j)) i).trans ((congrFun₂ (mul_nonsing_inv g v) _ _).trans ?_)))
    simp [one_apply, Subtype.val_inj]
  · show (g'.map (b.d i) + g' * ad H.L A (g *ᵥ (y i + b.A i))) * g = _ * g' * g
    rw [← aux_lem_13614 (E i), mul_assoc _ g' g, show g' * g = _ from e, aux_lem_13614 (o.flat i), ← mul_assoc]
    exact congrArg (· * b.G) (aux_sym_3875 b.φ (b.d i))

theorem aux_eq_lem_6141 (a : auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) g) : aux_sym_2935 p H μ A * g = g * aux_sym_2935 p H μ A := Matrix.ext fun i j => by
  rw [aux_sym_2935, diagonal_mul, mul_diagonal, mul_comm]
  by_cases z : g i j = 0
  · rw [z, zero_mul, zero_mul]
  · rw [sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (aux_iff_lem_1787.1 (a.2 i j z)))]
theorem aux_lem_24115 (a : auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) g) : AuxNs6441 H μ g := aux_iff_lem_1697.2 fun i j z => (aux_iff_lem_1787.1 (a.2 i j z)).ge
theorem aux_lem_18061 : AuxNs6441 H μ (aux_sym_2935 p H μ A) := aux_iff_lem_1697.2 (aux_lem_25459 (zero_mem _) _)
theorem aux_sym_6447 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (P : AuxNs4262 p A) (a : auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) u) (a' : auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) u') (f : AuxNs6441 H μ g)
    (e : AuxNs4985 φ (aux_sym_2935 p H μ A * u) (aux_sym_2935 p H μ A * u') g) : aux_sym_5458 H (aux_sym_5566.aux_sym_1389 ⊤ μ) g := by
  have e' : aux_sym_2935 p H μ A * g = u'⁻¹ * (g.map φ * u) * aux_sym_2935 p H μ A := by
    rw [mul_assoc, mul_assoc, ← aux_eq_lem_6141 a, ← e, aux_eq_lem_6141 a', mul_assoc, nonsing_inv_mul_cancel_left _ _ (det_lem_27 a')]
  have : ∀ N, g.map (mk (span {(p : A) ^ N})) ∈ AuxStruct242 H _ (aux_sym_5566.aux_sym_1389 ⊤ μ) := fun N => by
    induction N with
    | zero => exact fun _ _ _ => Ideal.Quotient.eq_zero_iff_mem.2 (by simp)
    | succ N ih =>
      have x : (u'⁻¹ * (g.map φ * u)).map (mk (span {(p : A) ^ N})) ∈ AuxStruct242 H _ (aux_sym_5566.aux_sym_1389 ⊤ μ) := by
        rw [Matrix.map_mul, Matrix.map_mul]
        refine aux_sym_5566.aux_mem_lem_1909 (aux_iff_lem_1332.2 (of_ring_hom_lem_48 (aux_lem_28887 a') _).2) (aux_sym_5566.aux_mem_lem_1909 (S := aux_sym_5566.aux_sym_1389 ⊤ μ) (fun i j z => ?_) (aux_iff_lem_1332.2 (of_ring_hom_lem_48 a _).2)
          fun _ x _ => add_mem x) fun _ x _ => add_mem x
        exact Ideal.Quotient.eq_zero_iff_dvd _ _ |>.2 (by simpa using map_dvd φ ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 (ih i j z)))
      refine fun i j z => (Ideal.Quotient.eq_zero_iff_dvd _ _).2 ?_
      rcases lt_or_gt_of_ne fun t : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ => z (aux_iff_lem_1787.2 (by rw [sub_dotProduct, t, sub_self])) with t | t
      · rw [f i j t]; exact dvd_zero _
      obtain ⟨s, hs⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (x i j z)
      obtain ⟨r, hr⟩ : ∃ r, (1 - H.wt j ⬝ᵥ μ).toNat = (1 - H.wt i ⬝ᵥ μ).toNat + r + 1 :=
        Nat.exists_eq_add_of_lt (by have := (abs_le.1 (w i)).2; omega)
      have := congrFun₂ e' i j
      rw [aux_sym_2935, diagonal_mul, mul_diagonal, hs, hr] at this
      exact ⟨s * p ^ r, (P.1.pow _).left (this.trans (by ring))⟩
  exact aux_iff_lem_1332.1 fun i j z => aux_decl_381 P fun N => this N i j z
theorem mem_of_ideal_lem_29 (P : AuxNs4262 p A) {M : Ideal A} (h : M.IsMaximal) : (p : A) ∈ M := Ideal.mem_sInf.1 (aux_sym_211 P) ⟨bot_le, h⟩
theorem aux_sym_7331 (hp : p.Prime) (hc : c < p) (κ : aux_sym_3755 H c) (σ : B →+* B) (Q : AuxNs4262 p B) (m : (aux_sym_6695 p B).IsMaximal) (j : B →+* A) (P : AuxNs4262 p A)
    (q : (aux_sym_6695 p A).IsPrime) (a : auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) g) (o : ringHomSubringDef H g) {z : aux_sym_5046 n ℤ} (e : aux_sym_7783 p (k + 1) g (z.map (Int.castRingHom A))) :
    ∃ g' ∈ aux_sym_7044 H μ σ, aux_sym_7783 p (k + 1) g (g'.map j) := by
  obtain ⟨P₀, s⟩ := of_ring_hom_lem_216 σ Q.1 Q.2
  have γ := (κ.aux_sym_9587 _ (of_prime_lem_152 hp hc (aux_sym_211 P₀))).1
  let τ := j.comp (σ.eqLocus (.id B)).subtype
  have aux_sym_7081 : (z.map (Int.castRingHom _)).map τ = z.map (Int.castRingHom A) := Matrix.ext fun _ _ => map_intCast τ _
  obtain ⟨x, b, e'⟩ := aux_exists_lem_354 (Λ := aux_sym_5566.aux_sym_1389 ⊤ μ) (k := k) (g := z.map (Int.castRingHom _)) γ P₀ ((aux_iff_lem_1592 (γ.map (mk _))).1 fun t => by
    have := (aux_iff_lem_1592 ((γ.map τ).map (mk _))).2 (aux_iff_lem_1207.1 e ▸ of_ring_hom_lem_48 a _) t
    rw [eq_of_ring_hom_lem_90, ← aux_sym_7081, eq_of_ring_hom_lem_90] at this
    rw [eq_of_ring_hom_lem_90]
    exact Matrix.ext fun r r' => (Ideal.Quotient.eq_zero_iff_dvd _ _).2 (s _ _ (of_ring_hom_lem_11 (f := j) m q.ne_top P.1 _ _
      ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 (congrFun₂ this r r')))))
  have e2 : aux_sym_7783 p (k + 1) g (x.map τ) := aux_lem_28918 e (aux_sym_7081 ▸ aux_lem_28225 (aux_lem_25242 e' τ))
  have : IsLocalRing B := .of_unique_max_ideal ⟨_, m, fun M h =>
    (m.eq_of_le h.ne_top ((Ideal.span_singleton_le_iff_mem _).2 (mem_of_ideal_lem_29 Q h))).symm⟩
  have v := of_prime_lem_152 hp hc (aux_sym_211 Q)
  obtain ⟨F, _, _, f, hf⟩ := aux_sym_9066 _ q
  have b' := of_ring_hom_lem_48 b (σ.eqLocus (.id B)).subtype
  refine ⟨_, ⟨aux_sym_5807 (κ.aux_sym_9587 B v).1 (κ.aux_sym_9587 B v).2 (κ.loc B v _ b'.1 F (f.comp j) ?_) b', Matrix.ext fun r r' => (x r r').2⟩, e2⟩
  have := o.2 F f
  rwa [eq_of_ring_hom_lem_192 e2 ((map_natCast f p).symm.trans (hf.ge (Ideal.mem_span_singleton_self _)))] at this
theorem aux_decl_110 (hp : p.Prime) (hc : c < p) (κ : aux_sym_3755 H c) (P : AuxNs4262 p A) (a : AuxNs120 H.L g) {ε : Fin m → A}
    (o : CompleteOrthogonalIdempotents ε) (q : ∀ i, (span {(p : A), 1 - ε i}).IsPrime) : ∃ η : A, η * η = η ∧
      ∀ (F : Type) [Field F] (f : A →+* F), (f η ≠ 0 → g.map f ∈ G H ⊤ ⊤) ∧ ((p : F) = 0 → g.map f ∈ G H ⊤ ⊤ → f η ≠ 0) := by
  classical
  have v := of_prime_lem_152 hp hc (aux_sym_211 P)
  let s := Finset.univ.filter fun i => ∃ (F : Type) (_ : Field F) (f : A →+* F), (p : F) = 0 ∧ f (ε i) ≠ 0 ∧ g.map f ∈ G H ⊤ ⊤
  have t : ∀ {F : Type} [Field F] (f : A →+* F) {i}, f (ε i) ≠ 0 → f (1 - ε i) = 0 := fun f i z =>
    (mul_eq_zero.1 (by rw [← map_mul, (o.idem i).mul_one_sub_self, map_zero])).resolve_left z
  have t' : ∀ {F : Type} [Field F] (f : A →+* F) {i}, f p = 0 → f (1 - ε i) = 0 → span {(p : A), 1 - ε i} ≤ RingHom.ker f :=
    fun f i x y => Ideal.span_le.2 (Set.pair_subset x y)
  refine ⟨∑ i ∈ s, ε i, o.isIdempotentElem_sum, fun F _ f => ⟨fun z => ?_, fun z h e => ?_⟩⟩
  · obtain ⟨i, hi, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (map_sum f ε s ▸ z)
    obtain ⟨F₀, _, f₀, x1, aux_sym_9368, aux_sym_9616⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal _ (RingHom.ker_isPrime f).ne_top
    obtain ⟨F₁, _, _, f₁, rfl⟩ := aux_sym_9066 M hM.isPrime
    exact κ.aux_sym_9431 v a (RingHom.ker_isPrime f) le (fun _ => id)
      (κ.aux_sym_9431 v a (q i) (t' f₀ ((map_natCast f₀ p).trans x1) (t f₀ aux_sym_9368)) (t' f₁ (mem_of_ideal_lem_29 P hM) (le (t f z))) aux_sym_9616)
  · obtain ⟨i, -, x⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun i => f (ε i))
      (by rw [← map_sum, o.complete, map_one]; exact one_ne_zero)
    exact x (by rw [← o.mul_sum_of_mem (s := s) (Finset.mem_filter.2 ⟨Finset.mem_univ i, F, _, f, z, x, h⟩), map_mul, e, mul_zero])

end aux_sym_6671.aux_sym_6390.AuxNs4163
