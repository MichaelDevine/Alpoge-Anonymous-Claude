module
public import Proofs.NumberField.NumberFieldPolyMatrix19

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157

section Ball
variable {F : Type} [Field F]

private def auxDef_12082 (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) : Subring F where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    nlinarith [w.nonneg a, w.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (hw a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

private theorem aux_eq_lem_2909 (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) {L n : ℕ}
    (hL : w (L.factorial : F) = 1) (hn : n ≤ L) : w (n.factorial : F) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hn
  have h1 : w (n.factorial : F) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hw
  have h2 : w (c : F) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hw
  rw [hc, Nat.cast_mul, map_mul] at hL
  nlinarith [w.nonneg (n.factorial : F), w.nonneg (c : F)]

end Ball

section AuxNs934
variable {A : Type} [CommRing A]

private theorem det_mem_of_matrix_subring_lem {n : Type} [Fintype n] [DecidableEq n] (S : Subring A)
    (M : Matrix n n A) (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply']
  exact S.sum_mem fun σ _ => S.mul_mem (intCast_mem S _) (S.prod_mem fun i _ => h _ _)

private theorem matrix_mem_of_subring_lem {n : Type} [Fintype n] [DecidableEq n] (S : Subring A)
    (M : Matrix n n A) (h : ∀ i j, M i j ∈ S) (i j : n) : M.adjugate i j ∈ S := by
  rw [Matrix.adjugate_apply]
  refine det_mem_of_matrix_subring_lem S _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  · exact h _ _

private theorem subring_mem_of_derivation_lem_3 {k : Type} [CommRing k] [Algebra k A] (δ : Derivation k A A)
    (s : Set A) (hs : ∀ a ∈ s, δ a ∈ Subring.closure s) :
    ∀ a ∈ Subring.closure s, δ a ∈ Subring.closure s := by
  intro a ha
  induction ha using Subring.closure_induction with
  | mem x hx => exact hs x hx
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private def mvpolySubringDef {σ : Type} (S : Subring A) : Subring (MvPolynomial σ A) :=
  (MvPolynomial.map S.subtype).range

private theorem coeff_iff_of_mvpoly_subring_lem_2 {σ : Type} (S : Subring A) (p : MvPolynomial σ A) :
    p ∈ mvpolySubringDef S ↔ ∀ β, p.coeff β ∈ S := by
  classical
  unfold mvpolySubringDef
  rw [RingHom.mem_range, ← Set.mem_range, MvPolynomial.mem_range_map_iff_coeffs_subset]
  constructor
  · intro h β
    by_cases hβ : p.coeff β = 0
    · rw [hβ]; exact S.zero_mem
    · obtain ⟨c, hc⟩ := h (MvPolynomial.coeff_mem_coeffs β hβ)
      rw [← hc]; exact c.2
  · intro h c hc
    obtain ⟨β, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 (Finset.mem_coe.1 hc)
    exact ⟨⟨_, h β⟩, rfl⟩

private theorem mvpoly_mem_of_subring_lem {σ : Type} (S : Subring A) (β : σ →₀ ℕ) {c : A}
    (hc : c ∈ S) : MvPolynomial.monomial β c ∈ mvpolySubringDef (σ := σ) S :=
  (coeff_iff_of_mvpoly_subring_lem_2 S _).2 fun γ => by
    classical
    rw [MvPolynomial.coeff_monomial]
    split_ifs
    · exact hc
    · exact S.zero_mem

end AuxNs934

section Point
variable {F L : Type} [Field F] [Field L]

private theorem aux_eq_zero_lem_1280 (z : AuxStruct13 L F) : z.val 0 = 0 := by
  unfold AuxStruct13.val
  split_ifs with h
  · exact map_zero z.φ
  · exact absurd z.A.zero_mem h

private theorem aux_eq_lem_8983 (z : AuxStruct13 L F) (a : z.A) : z.val (a : L) = z.φ a := by
  unfold AuxStruct13.val
  split_ifs with h
  · rfl
  · exact absurd a.2 h

private theorem coeff_eq_of_mvpoly_lem_14 {σ : Type} (z : AuxStruct13 L F) (p : MvPolynomial σ L)
    (γ : σ →₀ ℕ) :
    (auxDef_13650 z p).coeff γ = z.val (p.coeff γ) := by
  classical
  rw [auxDef_13650, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, aux_eq_zero_lem_1280]

private theorem aux_lem_21698 (z : AuxStruct13 L F) {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  have := aux_eq_lem_8983 z (⟨a, ha⟩ - ⟨b, hb⟩)
  rw [map_sub, ← aux_eq_lem_8983 z ⟨a, ha⟩, ← aux_eq_lem_8983 z ⟨b, hb⟩] at this
  exact this

private theorem aux_eq_lem_9064 (z : AuxStruct13 L F) (n : ℕ) : z.val (n : L) = n := by
  have := aux_eq_lem_8983 z (n : z.A)
  rw [map_natCast] at this
  simpa using this

private theorem aux_eq_lem_14033 (z : AuxStruct13 L F) (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {a : L}
    (ha : a ∈ z.A) (h0 : z.val a ≠ 0) : a⁻¹ ∈ z.A ∧ z.val a⁻¹ = (z.val a)⁻¹ := by
  have hi := hinv a ha h0
  refine ⟨hi, ?_⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact h0 (aux_eq_zero_lem_1280 z)
  have hm : z.φ (⟨a⁻¹, hi⟩ * ⟨a, ha⟩) = 1 := by
    rw [← map_one z.φ]
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ ha0)
  rw [map_mul, ← aux_eq_lem_8983 z ⟨a⁻¹, hi⟩, ← aux_eq_lem_8983 z ⟨a, ha⟩] at hm
  exact eq_inv_of_mul_eq_one_left hm

private theorem det_eq_of_matrix_lem_17 {n : Type} [Fintype n] [DecidableEq n] (z : AuxStruct13 L F)
    (M : Matrix n n L) (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  let M₀ : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h_step_7816 : M = M₀.map z.A.subtype := by ext i j; rfl
  have hd : M.det = z.A.subtype M₀.det := by
    rw [h_step_7816, RingHom.map_det]; rfl
  refine ⟨hd ▸ (M₀.det).2, ?_⟩
  rw [hd]
  change z.val ((M₀.det : z.A) : L) = _
  rw [aux_eq_lem_8983, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  exact (aux_eq_lem_8983 z (M₀ i j)).symm

private def subringComapDef (z : AuxStruct13 L F) (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) :
    Subring L :=
  ((auxDef_12082 w hw).comap z.φ).map z.A.subtype

private theorem aux_mem_lem_533 (z : AuxStruct13 L F) {w : AbsoluteValue F ℝ} (hw : IsNonarchimedean w)
    {a : L} (ha : a ∈ z.A) (h : w (z.val a) ≤ 1) : a ∈ subringComapDef z w hw :=
  ⟨⟨a, ha⟩, by
    change w (z.φ ⟨a, ha⟩) ≤ 1
    rw [← aux_eq_lem_8983]; exact h, rfl⟩

private theorem aux_le_lem_2541 (z : AuxStruct13 L F) {w : AbsoluteValue F ℝ}
    (hw : IsNonarchimedean w) {a : L} (ha : a ∈ subringComapDef z w hw) : w (z.val a) ≤ 1 := by
  obtain ⟨b, hb, rfl⟩ := ha
  change w (z.val (b : L)) ≤ 1
  rw [aux_eq_lem_8983]
  exact hb

end Point

section Flow
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : AuxNs143 F K}

private def auxDef_11628 (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty)) : Set P.L :=
  {a | ∃ j b, ∃ k : ℕ, a = P.x (.inl j) (𝓑.D^[k] (𝓑.s b))} ∪ {a | ∃ j, a = P.x (.inl j) 𝓑.t}

private def matrixDetCardDef_3 (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty)) (L : ℕ) : Set P.L :=
  auxDef_11628 P ∪ {a | ∃ j, ∃ e ≤ Fintype.card 𝓑.AuxNs73, a = ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹} ∪
    {((Matrix.of fun j b => aux_sym_317 P (.inl j) b).det)⁻¹} ∪
      {a | ∃ n ≤ L, a = ((n.factorial : ℕ) : P.L)⁻¹}

private theorem aux_eq_lem_6422 (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty)) (i j : 𝓑.AuxNs73) (f : K) :
    P.pd (.inl i) (P.x (.inl j) f) = if i = j then P.x (.inl i) (𝓑.D f) else 0 := by
  rw [P.fld_2950]
  simp only [Sum.inl.injEq]

private theorem subring_mem_lem (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty)) (i : 𝓑.AuxNs73) :
    ∀ a ∈ Subring.closure (auxDef_11628 P), P.pd (.inl i) a ∈ Subring.closure (auxDef_11628 P) := by
  refine subring_mem_of_derivation_lem_3 _ _ fun a ha => ?_
  rcases ha with ⟨j, b, k, rfl⟩ | ⟨j, rfl⟩
  · rw [aux_eq_lem_6422]
    split_ifs
    · rw [← Function.iterate_succ_apply' 𝓑.D]
      exact Subring.subset_closure (Or.inl ⟨i, b, k + 1, rfl⟩)
    · exact zero_mem _
  · rw [aux_eq_lem_6422]
    split_ifs
    · rw [𝓑.fld_969, map_one]
      exact one_mem _
    · exact zero_mem _

private theorem matrix_det_mem_lem_5 (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty)) :
    (Matrix.of fun j b => aux_sym_317 P (.inl j) b).det ∈ Subring.closure (auxDef_11628 P) :=
  det_mem_of_matrix_subring_lem _ _ fun j b => Subring.subset_closure (Or.inl ⟨j, b, 0, rfl⟩)

private theorem subring_mem_lem_8 (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty)) (L : ℕ) (i : 𝓑.AuxNs73) :
    ∀ a ∈ Subring.closure (matrixDetCardDef_3 P L),
      P.pd (.inl i) a ∈ Subring.closure (matrixDetCardDef_3 P L) := by
  have hsub : Subring.closure (auxDef_11628 P) ≤ Subring.closure (matrixDetCardDef_3 P L) :=
    Subring.closure_mono fun a ha => Or.inl (Or.inl (Or.inl ha))
  refine subring_mem_of_derivation_lem_3 _ _ fun a ha => ?_
  rcases ha with ((ha | ⟨j, e, he, rfl⟩) | rfl) | ⟨n, -, rfl⟩
  · exact hsub (subring_mem_lem P i a (Subring.subset_closure ha))
  · have hu : ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹ ∈ Subring.closure (matrixDetCardDef_3 P L) :=
      Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨j, e, he, rfl⟩)))
    have hx : P.pd (.inl i) (P.x (.inl j) 𝓑.t) ∈ Subring.closure (matrixDetCardDef_3 P L) :=
      hsub (subring_mem_lem P i _ (Subring.subset_closure (Or.inr ⟨j, rfl⟩)))
    rw [Derivation.leibniz_inv, map_sub, Derivation.map_natCast, zero_sub, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem hu 2)) (neg_mem hx)
  · have hu : ((Matrix.of fun j b => aux_sym_317 P (.inl j) b).det)⁻¹ ∈ Subring.closure (matrixDetCardDef_3 P L) :=
      Subring.subset_closure (Or.inl (Or.inr rfl))
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem hu 2)) (hsub (subring_mem_lem P i _ (matrix_det_mem_lem_5 P)))
  · rw [Derivation.leibniz_inv, Derivation.map_natCast, smul_zero]
    exact zero_mem _

end Flow

section Main
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : AuxNs143 F K}

private theorem aux_mem_lem_1348 (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty)) (L : ℕ) (a : 𝓑.AuxNs73) {r : P.L}
    (hr : r ∈ Subring.closure (matrixDetCardDef_3 P L)) : aux_decl_104 P a r ∈ Subring.closure (matrixDetCardDef_3 P L) := by
  have hsub : Subring.closure (auxDef_11628 P) ≤ Subring.closure (matrixDetCardDef_3 P L) :=
    Subring.closure_mono fun a ha => Or.inl (Or.inl (Or.inl ha))
  unfold aux_decl_104
  have happ : ∀ (s : Finset 𝓑.AuxNs73) (f : 𝓑.AuxNs73 → Derivation F P.L P.L),
      (∑ j ∈ s, f j) r = ∑ j ∈ s, f j r := fun s f => by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Derivation.add_apply, ih]
  rw [happ]
  refine Subring.sum_mem _ fun j _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv']
  refine mul_mem (mul_mem (Subring.subset_closure (Or.inl (Or.inr rfl))) (hsub ?_))
    (subring_mem_lem_8 P L j r hr)
  have aux_sym_6589 : ∀ j b, (Matrix.of fun j b => aux_sym_317 P (.inl j) b) j b ∈ Subring.closure (auxDef_11628 P) :=
    fun j b => Subring.subset_closure (show P.x (.inl j) (𝓑.D^[0] (𝓑.s b)) ∈ auxDef_11628 P from
      Or.inl ⟨j, b, 0, rfl⟩)
  exact matrix_mem_of_subring_lem _ _ aux_sym_6589 _ _

private theorem mem_of_mvpoly_lem_100 (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty)) (L : ℕ)
    {p : MvPolynomial 𝓑.AuxNs73 P.L} (hp : p ∈ mvpolySubringDef (Subring.closure (matrixDetCardDef_3 P L))) :
    mvpolyCoeffSumDef_7 P p ∈ mvpolySubringDef (Subring.closure (matrixDetCardDef_3 P L)) := by
  unfold mvpolyCoeffSumDef_7
  refine Subring.sum_mem _ fun a _ => mul_mem ?_ (Subring.sum_mem _ fun β _ => ?_)
  · exact mvpoly_mem_of_subring_lem _ _ (one_mem _)
  · exact mvpoly_mem_of_subring_lem _ _ (aux_mem_lem_1348 P L a ((coeff_iff_of_mvpoly_subring_lem_2 _ _).1 hp β))

private theorem aux_mem_lem_144 (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty)) (L : ℕ) {f : P.L}
    (hf : f ∈ Subring.closure (matrixDetCardDef_3 P L)) {m : ℕ} (hm : m ≤ L) :
    auxDef_8631 P f m ∈ mvpolySubringDef (Subring.closure (matrixDetCardDef_3 P L)) := by
  unfold auxDef_8631
  rw [MvPolynomial.smul_eq_C_mul]
  refine mul_mem ?_ ?_
  · rw [MvPolynomial.C_apply]
    exact mvpoly_mem_of_subring_lem _ _ (Subring.subset_closure (Or.inr ⟨m, hm, rfl⟩))
  · induction m with
    | zero =>
      rw [Function.iterate_zero_apply, MvPolynomial.C_apply]
      exact mvpoly_mem_of_subring_lem _ _ hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact mem_of_mvpoly_lem_100 P L (ih (by omega))

private theorem subring_mem_lem_4 (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty)) (L : ℕ) (e : ℕ) :
    aux_decl_270 P e / aux_decl_270 P 0 ∈ Subring.closure (matrixDetCardDef_3 P L) := by
  have hx : ∀ j, P.x (.inl j) 𝓑.t ∈ Subring.closure (matrixDetCardDef_3 P L) := fun j =>
    Subring.subset_closure (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
  unfold aux_decl_270
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
  refine mul_mem (Subring.prod_mem _ fun j _ => sub_mem (natCast_mem _ _) (hx j))
    (Subring.prod_mem _ fun j _ => Subring.subset_closure ?_)
  exact Or.inl (Or.inl (Or.inr ⟨j, 0, Nat.zero_le _, rfl⟩))

private theorem subring_coeff_mem_lem (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty)) (L e : ℕ) {D : ℕ}
    (hD : 4 * D ≤ L) (β : 𝓑.AuxNs73 →₀ ℕ) :
    (mvpolyDef_171 P e D).coeff β ∈ Subring.closure (matrixDetCardDef_3 P L) := by
  refine (coeff_iff_of_mvpoly_subring_lem_2 _ _).1 ?_ β
  unfold mvpolyDef_171 matrixDetDef_10
  refine det_mem_of_matrix_subring_lem _ _ fun i j => ?_
  simp only [Matrix.of_apply]
  exact aux_mem_lem_144 P L (subring_mem_lem_4 P L e) (by have := i.isLt; have := j.isLt; omega)

end Main

private theorem mem_of_number_field_lem_3 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : AuxNs143 F K} {y : K} {H : ℝ} {O : aux_decl_252 F K} (hO : AuxNs5089 𝓑 y H O) (b : 𝓑.AuxNs73)
    (k : ℕ) : 𝓑.D^[k] (𝓑.s b) ∈ O.1 := by
  induction k with
  | zero =>
    have ht := (hO.2.2 𝓑.t (Or.inl rfl)).1
    have hd := (hO.2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
    rw [Function.iterate_zero_apply]
    exact mul_mem (pow_mem ht _) hd
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hO.1 _ ih

theorem aux_lem_7218 : numberFieldMatrixDetDef_27 := by
  intro F K _ _ _ _ 𝓑 y H q P z w L hPl hN hE hw hL aux_sym_2511 hvt hinv aux_sym_6395 e he D β hD
  have hmem : ∀ j f, f ∈ (q j).1 →
      P.x (.inl j) f ∈ z.A ∧ z.val (P.x (.inl j) f) = aux_sym_42 (q j) f :=
    fun j f hf => hE.mem (.inl j) f hf
  have htm : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
  have aux_sym_4595 : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b => mem_of_number_field_lem_3 (hPl j) b 0
  have hgen : matrixDetCardDef_3 P L ⊆ subringComapDef z w hw := by
    rintro a ((((⟨j, b, k, rfl⟩ | ⟨j, rfl⟩) | ⟨j, c, hc, rfl⟩) | rfl) | ⟨n, hn, rfl⟩)
    · obtain ⟨h1, h2⟩ := hmem j _ (mem_of_number_field_lem_3 (hPl j) b k)
      exact aux_mem_lem_533 z hw h1 (h2 ▸ aux_sym_2511 j b k)
    · obtain ⟨h1, h2⟩ := hmem j _ (htm j)
      exact aux_mem_lem_533 z hw h1 (h2 ▸ hvt j)
    · obtain ⟨h1, h2⟩ := hmem j _ (htm j)
      have hs : (c : P.L) - P.x (.inl j) 𝓑.t ∈ z.A := sub_mem (natCast_mem _ _) h1
      have aux_sym_6589 : z.val ((c : P.L) - P.x (.inl j) 𝓑.t) = (c : F) - aux_sym_42 (q j) 𝓑.t := by
        rw [aux_lem_21698 z (natCast_mem _ _) h1, aux_eq_lem_9064, h2]
      have h0 : z.val ((c : P.L) - P.x (.inl j) 𝓑.t) ≠ 0 := by
        rw [aux_sym_6589]
        exact sub_ne_zero.2 (hN.2.1 j c hc).symm
      obtain ⟨h3, h4⟩ := aux_eq_lem_14033 z hE.inv hs h0
      exact aux_mem_lem_533 z hw h3 (by rw [h4, aux_sym_6589]; exact hinv j c hc)
    · have h_step_1308 : ∀ j b, (Matrix.of fun j b => aux_sym_317 P (.inl j) b) j b ∈ z.A :=
        fun j b => (hmem j _ (aux_sym_4595 j b)).1
      obtain ⟨aux_sym_1538, aux_sym_5488⟩ := det_eq_of_matrix_lem_17 z _ h_step_1308
      have aux_sym_5060 : (Matrix.of fun j b => aux_sym_317 P (.inl j) b).map z.val =
          Matrix.of fun j b => aux_sym_42 (q j) (𝓑.s b) := by
        ext j b
        simp only [Matrix.map_apply, Matrix.of_apply, aux_sym_317]
        exact (hmem j _ (aux_sym_4595 j b)).2
      rw [aux_sym_5060] at aux_sym_5488
      have h0 : z.val (Matrix.of fun j b => aux_sym_317 P (.inl j) b).det ≠ 0 := by
        rw [aux_sym_5488]; exact hN.2.2
      obtain ⟨h3, h4⟩ := aux_eq_lem_14033 z hE.inv aux_sym_1538 h0
      exact aux_mem_lem_533 z hw h3 (by rw [h4, aux_sym_5488]; exact aux_sym_6395)
    · have h1 : ((n.factorial : ℕ) : P.L) ∈ z.A := natCast_mem _ _
      have h0 : z.val ((n.factorial : ℕ) : P.L) ≠ 0 := by
        rw [aux_eq_lem_9064]
        exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
      obtain ⟨h3, h4⟩ := aux_eq_lem_14033 z hE.inv h1 h0
      refine aux_mem_lem_533 z hw h3 ?_
      rw [h4, aux_eq_lem_9064, map_inv₀, aux_eq_lem_2909 w hw hL hn, inv_one]
  rw [coeff_eq_of_mvpoly_lem_14]
  exact aux_le_lem_2541 z hw
    ((Subring.closure_le.2 hgen) (subring_coeff_mem_lem P L e hD β))

end AuxNs3019.AuxNs6255
