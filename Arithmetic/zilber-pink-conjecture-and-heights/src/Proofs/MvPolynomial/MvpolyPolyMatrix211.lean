import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix55

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_604
open aux_sym_9078 Matrix MvPolynomial AuxNs893
open aux_sym_3620 (aux_sym_6058 E AuxNs6792 AuxNs781 Le aux_sym_302 aux_sym_10407 aux_le_lem_6896 aux_le_lem_9176 aux_eq_lem_9873)
open aux_sym_9078.aux_sym_3096 (aux_sym_4958)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem of_subfield_complex_lem_9 {κ : Type} {K : Subfield ℂ} {f : (Option κ → ℂ) → ℂ} (h : aux_sym_7729 K f) {x : κ → ℂ} (hx : ∀ i, x i ∈ K) {y t : ℂ}
    (h0 : f (fun o => o.elim y x) = 0) (h1 : f (fun o => o.elim t x) ≠ 0) : IsAlgebraic K y := by
  obtain ⟨_, o, e⟩ := h
  obtain ⟨Q, rfl⟩ := aux_iff_lem_10.1 o
  let u : Option κ → Polynomial K := fun o => o.elim Polynomial.X fun i => Polynomial.C ⟨x i, hx i⟩
  have ev : ∀ t : ℂ, Polynomial.aeval t (aeval u Q) = f fun o => o.elim t x := fun t => by
    rw [e, eval_map, ← AlgHom.comp_apply, comp_aeval, aeval_def]
    congr 1
    ext (_ | i) <;> simp [u]; rfl
  exact ⟨aeval u Q, fun z => h1 (by rw [← ev, z, map_zero]), (ev y).trans h0⟩
theorem of_subfield_complex_lem_2 {σ : Type} {K : Subfield ℂ} {f : (σ → ℂ) → ℂ} (h : aux_sym_7729 K f) (n : ℕ) : aux_sym_7729 K fun x => f x ^ n := by
  simpa using aux_sym_7729.aux_decl_100 (Finset.range n) fun _ => h
theorem complex_eval_eq_of_mvpoly_lem_5 {κ : Type} [Fintype κ] [DecidableEq κ] {δ : ℕ} {P : MvPolynomial κ ℂ} (h : P.totalDegree ≤ δ) :
    ∃ a : (κ → Fin (δ + 1)) → ℂ, ∀ x, eval x P = ∑ m, a m * ∏ i, x i ^ (m i : ℕ) := by
  choose k aux_sym_5336 aux_sym_5555 using fun i : Fin (P.totalDegree + 1) => (⟨i, Nat.le_of_lt_succ i.2 |>.trans h,
    homogeneousComponent_isHomogeneous i P⟩ : ∃ k ≤ δ, (homogeneousComponent i P).IsHomogeneous k)
  refine ⟨fun m => ∑ i : Fin (P.totalDegree + 1), (homogeneousComponent i P).coeff
    (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)), fun x => ?_⟩
  conv_lhs => rw [← sum_homogeneousComponent P, map_sum, Finset.sum_range]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => AuxNs893.aux_sym_220.aeval_sum_eq_lem_9 (aux_sym_5555 i) (aux_sym_5336 i) x
theorem mvpoly_aeval_ne_zero_of_complex_lem_4 {σ : Type} {Z : ℕ} {f : MvPolynomial σ ℤ} (aux_sym_1305 : f ≠ 0) (b : aux_sym_8115 Z f) {u : σ → ℂ}
    (h : ∀ t : ℂ, aeval (t • u) f = 0) (s : ℂ) : ∃ f : MvPolynomial σ ℤ, f ≠ 0 ∧ aux_sym_8115 Z f ∧ (∃ k, f.IsHomogeneous k) ∧
      aeval (s • u) f = 0 := by
  classical
  have hs : ∀ (k : ℕ) (t : ℂ), aeval (t • u) (homogeneousComponent k f) = t ^ k * aeval u (homogeneousComponent k f) :=
    fun k t => by rw [← aux_lem_6541, ← aux_lem_6541, aux_lem_5346 ((homogeneousComponent_isHomogeneous k f).map _)]
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_homogeneousComponent f).trans_ne aux_sym_1305)
  have z : (∑ i ∈ Finset.range (f.totalDegree + 1), Polynomial.monomial i (aeval u (homogeneousComponent i f))) = 0 :=
    Polynomial.funext fun t => by
      rw [Polynomial.eval_zero, ← h t]
      conv_rhs => rw [← sum_homogeneousComponent f, map_sum]
      simp only [Polynomial.eval_finset_sum, Polynomial.eval_monomial, hs, mul_comm]
  have z' := congrArg (Polynomial.coeff · k) z
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', aux_sym_5336, if_true,
    Polynomial.coeff_zero] at z'
  refine ⟨_, aux_sym_5555, ⟨(homogeneousComponent_isHomogeneous k f).totalDegree_le.trans
    ((Nat.le_of_lt_succ (Finset.mem_range.1 aux_sym_5336)).trans b.1), fun m => ?_⟩, ⟨k, homogeneousComponent_isHomogeneous k f⟩,
    by rw [hs, z', mul_zero]⟩
  rw [coeff_homogeneousComponent]
  split_ifs
  exacts [b.2 m, by rw [abs_zero]; positivity]

section
variable {A κ : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ}
theorem mvpoly_complex_iff_of_card_lem {V : Set A} {δ R : ℕ} (h : AuxNs6792 Y θ Set.univ δ V) (h1 : δ + 1 ≤ R) (h2 : (δ + 1) ^ Fintype.card κ ≤ R) :
    ∃ μ ≤ R * R, ∃ (n : ℕ) (e : Fin n → κ) (a : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin n) ℤ)),
      (∀ F ∈ 𝒢, aux_sym_4958 F R (2 ^ R)) ∧ ∀ T ∈ Y, ∀ x, aux_sym_5591 (θ T) x →
        (T ∈ V ↔ ∀ F ∈ 𝒢, aeval (Sum.elim a fun i => x (e i)) F = 0) := by
  classical
  obtain ⟨𝒢, g1, rfl⟩ := h
  obtain ⟨μ, m1, a, 𝒢', aux_sym_1112, -, aux_sym_3185⟩ := AuxNs893.aux_sym_220.aux_sym_350 (Fintype.equivFin κ).symm 𝒢 (fun P h => (g1 P h).1) h1 h2
  refine ⟨μ, m1.trans (Nat.mul_le_mul h2 h2), _, _, a, 𝒢', fun F h => (aux_sym_1112 F h).1, fun T t x ⟨s, s0, aux_sym_4847⟩ =>
    ((and_iff_right t).trans (forall₂_congr fun P h => ?_)).trans (aux_sym_3185 x).symm⟩
  obtain ⟨k, -, y⟩ := (g1 P h).1
  change _ ↔ eval x P = 0
  simp [aux_sym_4847, aux_lem_5346 y, s0]
end

theorem aux_eq_lem_5110 {M : ℕ} (hM : 0 < M) : aux_sym_7288.aux_sym_9820 M ^ (8 * M ^ 2) = 1 := by
  have h0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [aux_sym_7288.aux_sym_9820, ← eq_of_complex_lem_1085, show ((8 * M ^ 2 : ℕ) : ℂ) * (1 / (8 * M ^ 2)) = 1 by push_cast; field_simp, ex, mul_one]
  exact Complex.exp_two_pi_mul_I
def aux_sym_212 {α₀ α β : Type} {j M : ℕ} (c : aux_sym_3063 g r M) (a₀ : α₀ → ℂ) (a : α → ℂ) (b : β → ℂ) (p : Fin j → aux_sym_3628 (g + r)) :
    (α₀ ⊕ α) ⊕ β ⊕ Fin j × aux_sym_3063 g r M → ℂ := Sum.elim (Sum.elim a₀ a) (Sum.elim b fun x => F.aux_sym_138 (co M) c (p x.1) x.2)
theorem aux_sym_6351 (aux_sym_1573 : AuxNs4987) (aux_sym_6713 : F.mvpolyIdealComplexDef_41) {α₀ α β : Type} [Fintype α₀] [Fintype α] [Fintype β] {R j M : ℕ} (h_step_33566 : aux_sym_3620.aux_sym_6058 R)
    (hM : 0 < M) (aux_sym_9404 : DetComplexDerivStruct g r M (aux_sym_1465 g M)) (eq : AuxNs5032 g r M R) (c0 : 8 * M ^ 2 ≤ R) (c1 : Fintype.card (α₀ ⊕ α) ≤ R)
    (c2 : Fintype.card β + j * Fintype.card (aux_sym_3063 g r M) + 1 ≤ R) (K : Subfield ℂ) [Countable K] [IsAlgClosed K]
    (c : aux_sym_3063 g r M) (a₀ : α₀ → ℂ) (a : α → ℂ) (b : β → ℂ) {p : Fin j → aux_sym_3628 (g + r)}
    (hp : ∀ i, p i ∈ aux_sym_10858 g r ∧ co M (p i) c ≠ 0) : (∃ f : MvPolynomial (α₀ ⊕ α) ℤ, aux_sym_4958 f (E 2 R) (2 ^ E 2 R) ∧
      aeval (Sum.elim a₀ a) f = 0 ∧ ∃ y, aeval (Sum.elim a₀ y) f ≠ 0) ∨ ∃ a' b' p', AlgebraicIndependent K a' ∧
      (∀ i, p' i ∈ aux_sym_10858 g r ∧ co M (p' i) c ≠ 0) ∧ (∀ f, aux_sym_4033 R f → f (aux_sym_212 c a₀ a b p) = 0 → f (aux_sym_212 c a₀ a' b' p') = 0) ∧
      ∀ f, aux_sym_7729 K f → f (aux_sym_212 c a₀ a' b' p') = 0 → f (aux_sym_212 c a₀ a b p) = 0 := by
  refine (aux_sym_660 aux_sym_1573 aux_sym_6713 h_step_33566 c1 (β := Option (β ⊕ Fin j × aux_sym_3063 g r M)) (by simpa using c2) K a₀ a
    fun o => o.elim (aux_sym_7288.aux_sym_9820 M) (Sum.elim b fun x => F.aux_sym_138 (co M) c (p x.1) x.2)).imp_right ?_
  rintro ⟨a', b', h1, h2, h3⟩
  have aux_sym_6736 : 1 ≤ R := le_trans (by norm_num) h_step_33566
  have aux_sym_7014 : b' none ^ (8 * M ^ 2) - 1 = 0 := h2 _ (aux_sym_4033.aux_sym_60 (((aux_sym_5746.aux_sym_353 (Sum.inr none)).pow _).mono c0)
    (aux_sym_5746.aux_sym_62.mono (Nat.zero_le _)) aux_sym_6736) (sub_eq_zero.2 (aux_eq_lem_5110 hM))
  have aux_sym_619 : aux_sym_7288.aux_sym_9820 M - b' none = 0 := h3 _ ((aux_sym_7729.aux_sym_353 (Sum.inr none)).aux_sym_60 (aux_sym_7729.const (le_of_complex_lem_46 K (iff_of_complex_lem_70.2
    (IsAlgebraic.of_pow (by positivity : 0 < 8 * M ^ 2) (by rw [sub_eq_zero.1 aux_sym_7014]; exact isAlgebraic_one)))))) (sub_self _)
  obtain ⟨𝓔, e1, e2⟩ := eq c
  choose p' p1 p2 aux_sym_838 using fun i => e2 (fun k => b' (some (Sum.inr (i, k)))) (fun f hf => by
    have key := h2 _ (aux_sym_4033.comp (d := 1) (e1 f hf).1 (σ := (α₀ ⊕ α) ⊕ Option (β ⊕ Fin j × aux_sym_3063 g r M))
      (e := fun x o => o.elim (x (Sum.inr none)) fun k => x (Sum.inr (some (Sum.inr (i, k)))))
      (fun o => by cases o <;> exact aux_sym_5746.aux_sym_353 _) (by omega) le_rfl)
    simp only [Sum.elim_inr, Option.elim_none, Option.elim_some, ← sub_eq_zero.1 aux_sym_619] at key
    exact key ((e1 f hf).2 _ (hp i).1 (hp i).2)) (by
    obtain ⟨⟨U, u1, aux_sym_8753⟩, aux_sym_10939⟩ := aux_sym_9404.off _ (hp i).1
    have nz : ∀ k, co M (p i) k ≠ 0 → b' (some (Sum.inr (i, k))) ≠ 0 := fun k h z =>
      div_ne_zero h (hp i).2 (h3 _ (aux_sym_7729.aux_sym_353 (Sum.inr (some (Sum.inr (i, k))))) z)
    exact ⟨⟨U, u1, Finset.prod_ne_zero_iff.2 fun x hx => nz _ (Finset.prod_ne_zero_iff.1 aux_sym_8753 x hx)⟩,
      fun o => (aux_sym_10939 o).imp fun x => nz _⟩)
  have s1 : aux_sym_212 c a₀ a' (fun i => b' (some (Sum.inl i))) p' = fun i => Sum.elim (Sum.elim a₀ a') b' (Sum.map id some i) := by
    ext (i | i | i)
    exacts [rfl, rfl, congrFun (aux_sym_838 i.1) i.2]
  have s2 : aux_sym_212 c a₀ a b p = fun i => Sum.elim (Sum.elim a₀ a) (fun o : Option _ => o.elim (aux_sym_7288.aux_sym_9820 M)
      (Sum.elim b fun x : Fin j × aux_sym_3063 g r M => F.aux_sym_138 (co M) c (p x.1) x.2)) (Sum.map id some i) := by
    ext (i | i) <;> rfl
  refine ⟨a', fun i => b' (some (Sum.inl i)), p', h1, fun i => ⟨p1 i, p2 i⟩, fun f hf => ?_, fun f hf => ?_⟩ <;> rw [s1, s2]
  exacts [h2 _ (hf.aux_sym_9758 (Sum.map id some)), h3 _ (of_subfield_complex_lem_6 hf (Sum.map id some))]
end aux_sym_2832.aux_sym_604
