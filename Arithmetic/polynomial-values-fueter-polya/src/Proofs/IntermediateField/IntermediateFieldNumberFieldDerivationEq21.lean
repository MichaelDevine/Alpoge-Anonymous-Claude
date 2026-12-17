module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly64

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892 Finset

section Values
variable {L L' F : Type} [Field L] [Field L'] [Field F]

private theorem aux_sym_6400 {z : AuxStruct13 L F} {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [AuxStruct13.val, h]

private theorem aux_sym_12 (z : AuxStruct13 L F) (y : z.A) : z.val (y : L) = z.φ y := aux_sym_6400 y.2

private theorem aux_lem_530 {z : AuxStruct13 L F} {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [aux_sym_6400 (z.A.add_mem ha hb), aux_sym_6400 ha, aux_sym_6400 hb, ← map_add]; rfl

private theorem aux_lem_585 {z : AuxStruct13 L F} {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [aux_sym_6400 (z.A.mul_mem ha hb), aux_sym_6400 ha, aux_sym_6400 hb, ← map_mul]; rfl

private theorem aux_eq_lem_77 {z : AuxStruct13 L F} {a : L} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [aux_sym_6400 (z.A.neg_mem ha), aux_sym_6400 ha, ← map_neg]; rfl

private theorem aux_sym_290 (z : AuxStruct13 L F) : z.val 0 = 0 := by
  rw [aux_sym_6400 z.A.zero_mem, ← map_zero z.φ]; rfl

private theorem aux_lem_319 (z : AuxStruct13 L F) : z.val 1 = 1 := by
  rw [aux_sym_6400 z.A.one_mem, ← map_one z.φ]; rfl

private theorem aux_sym_63 {z : AuxStruct13 L F} {a : L} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A)
    (h0 : z.val a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  have aux_sym_8036 : a ≠ 0 := by rintro rfl; exact h0 (aux_sym_290 z)
  have h := aux_lem_585 ha ha'
  rw [mul_inv_cancel₀ aux_sym_8036, aux_lem_319] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem det_eq_of_matrix_lem_29 {ι : Type} [Fintype ι] [DecidableEq ι] (z : AuxStruct13 L F) (N : Matrix ι ι L)
    (h : ∀ i j, N i j ∈ z.A) : z.val N.det = (Matrix.of fun i j => z.val (N i j)).det := by
  let N₀ : Matrix ι ι z.A := Matrix.of fun i j => ⟨N i j, h i j⟩
  have hN : N = z.A.subtype.mapMatrix N₀ := by ext i j; rfl
  have aux_sym_6589 : (Matrix.of fun i j => z.val (N i j)) = z.φ.mapMatrix N₀ := by
    ext i j; exact aux_sym_6400 (h i j)
  rw [aux_sym_6589, ← RingHom.map_det, hN, ← RingHom.map_det]
  exact aux_sym_12 z _

private theorem aux_lem_14696 {ι : Type} [Fintype ι] (z : AuxStruct13 L F) (f : ι → L) (h : ∀ i, f i ∈ z.A) :
    z.val (∏ i, f i) = ∏ i, z.val (f i) := by
  have hf : ∏ i, f i = z.A.subtype (∏ i, (⟨f i, h i⟩ : z.A)) := by rw [map_prod]; rfl
  rw [hf]
  refine (aux_sym_12 z _).trans ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => (aux_sym_6400 (h i)).symm

private def ringHomSubringDef_2 (z : AuxStruct13 L F) (z' : AuxStruct13 L' F) (ψ : L →+* L') : Subring L where
  carrier := {a | a ∈ z.A ∧ ψ a ∈ z'.A ∧ z'.val (ψ a) = z.val a}
  mul_mem' := fun {a b} ha hb => ⟨z.A.mul_mem ha.1 hb.1,
    by rw [map_mul]; exact z'.A.mul_mem ha.2.1 hb.2.1,
    by rw [map_mul, aux_lem_585 ha.2.1 hb.2.1, aux_lem_585 ha.1 hb.1, ha.2.2, hb.2.2]⟩
  one_mem' := ⟨z.A.one_mem, by rw [map_one]; exact z'.A.one_mem, by rw [map_one, aux_lem_319, aux_lem_319]⟩
  add_mem' := fun {a b} ha hb => ⟨z.A.add_mem ha.1 hb.1,
    by rw [map_add]; exact z'.A.add_mem ha.2.1 hb.2.1,
    by rw [map_add, aux_lem_530 ha.2.1 hb.2.1, aux_lem_530 ha.1 hb.1, ha.2.2, hb.2.2]⟩
  zero_mem' := ⟨z.A.zero_mem, by rw [map_zero]; exact z'.A.zero_mem,
    by rw [map_zero, aux_sym_290, aux_sym_290]⟩
  neg_mem' := fun {a} ha => ⟨z.A.neg_mem ha.1, by rw [map_neg]; exact z'.A.neg_mem ha.2.1,
    by rw [map_neg, aux_eq_lem_77 ha.2.1, aux_eq_lem_77 ha.1, ha.2.2]⟩

private theorem iff_of_ring_hom_lem_16 {z : AuxStruct13 L F} {z' : AuxStruct13 L' F} {ψ : L →+* L'} {a : L} :
    a ∈ ringHomSubringDef_2 z z' ψ ↔ a ∈ z.A ∧ ψ a ∈ z'.A ∧ z'.val (ψ a) = z.val a := Iff.rfl

private theorem mem_of_ring_hom_lem_29 {z : AuxStruct13 L F} {z' : AuxStruct13 L' F} {ψ : L →+* L'}
    (hz : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) (hz' : ∀ a ∈ z'.A, z'.val a ≠ 0 → a⁻¹ ∈ z'.A)
    {a : L} (ha : a ∈ ringHomSubringDef_2 z z' ψ) (h0 : z.val a ≠ 0) : a⁻¹ ∈ ringHomSubringDef_2 z z' ψ := by
  obtain ⟨h1, h2, h3⟩ := iff_of_ring_hom_lem_16.1 ha
  have h_step_51736 : z'.val (ψ a) ≠ 0 := h3 ▸ h0
  have aux_sym_7635 := hz a h1 h0
  have aux_sym_4725 := hz' _ h2 h_step_51736
  refine iff_of_ring_hom_lem_16.2 ⟨aux_sym_7635, by rw [map_inv₀]; exact aux_sym_4725, ?_⟩
  rw [map_inv₀, aux_sym_63 h2 aux_sym_4725 h_step_51736, aux_sym_63 h1 aux_sym_7635 h0, h3]

end Values

section Algebra

private theorem det_mem_of_matrix_subring_lem_4 {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (S : Subring R) (A : Matrix ι ι R) (h : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  let A₀ : Matrix ι ι S := Matrix.of fun i j => ⟨A i j, h i j⟩
  have hA : A = S.subtype.mapMatrix A₀ := by ext i j; rfl
  rw [hA, ← RingHom.map_det]
  exact (A₀.det).2

private theorem mem_of_matrix_det_lem_3 {R ι : Type} [Field R] [Fintype ι] [DecidableEq ι] (S : Subring R)
    (A : Matrix ι ι R) (h : ∀ i j, A i j ∈ S) (hd : A.det⁻¹ ∈ S) (i j : ι) : A⁻¹ i j ∈ S := by
  let A₀ : Matrix ι ι S := Matrix.of fun i j => ⟨A i j, h i j⟩
  have hA : A.adjugate = S.subtype.mapMatrix A₀.adjugate := by
    rw [RingHom.map_adjugate]; congr 1
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', hA]
  exact S.mul_mem hd (A₀.adjugate i j).2

private theorem eq_of_matrix_ring_hom_lem_40 {R R' ι : Type} [Field R] [Field R'] [Fintype ι] [DecidableEq ι]
    (f : R →+* R')
    (A : Matrix ι ι R) (i j : ι) : (f.mapMatrix A)⁻¹ i j = f (A⁻¹ i j) := by
  rw [Matrix.inv_def, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate]
  simp [Ring.inverse_eq_inv', map_inv₀]

private theorem sum_eq_of_derivation_lem_32 {k L ι : Type} [Field k] [Field L] [Algebra k L] (s : Finset ι)
    (c : ι → L) (d : ι → Derivation k L L) (g : L) :
    (∑ j ∈ s, c j • d j) g = ∑ j ∈ s, c j * d j g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply,
      Derivation.smul_apply, smul_eq_mul, ih]

private theorem subring_mem_of_derivation_lem_2 {k L : Type} [Field k] [Field L] [Algebra k L]
    (d : Derivation k L L) (s : Set L) (hs : ∀ g ∈ s, d g ∈ Subring.closure s) :
    ∀ g ∈ Subring.closure s, d g ∈ Subring.closure s := by
  intro g hg
  induction hg using Subring.closure_induction with
  | mem x hx => exact hs x hx
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [Derivation.map_one_eq_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private theorem aux_iff_lem_36 {S σ : Type} [CommRing S] (R : Subring S) (p : MvPolynomial σ S) :
    p ∈ (MvPolynomial.map R.subtype).range ↔ ∀ β, p.coeff β ∈ R := by
  constructor
  · rintro ⟨p₀, rfl⟩ β
    rw [MvPolynomial.coeff_map]
    exact (p₀.coeff β).2
  · intro h
    refine ⟨∑ β ∈ p.support, MvPolynomial.monomial β ⟨p.coeff β, h β⟩, ?_⟩
    rw [map_sum]
    simp only [MvPolynomial.map_monomial]
    exact MvPolynomial.support_sum_monomial_coeff p

private theorem aux_lem_4360 {R S A J : Type} [CommRing R] [CommRing S] [Fintype J] (f : R →+* S)
    (v : J → A → R) (H : MvPolynomial A R) :
    aux_sym_6637 (fun j a => f (v j a)) (MvPolynomial.map f H) = MvPolynomial.map f
      (MvPolynomial.eval₂ MvPolynomial.C
        (fun a => ∑ j, MvPolynomial.C (v j a) * MvPolynomial.X j) H) := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [aux_sym_6637]
  | add p r hp hr =>
    simp only [aux_sym_6637] at hp hr ⊢
    rw [map_add, map_add, MvPolynomial.eval₂_add, map_add, hp, hr]
  | mul_X p a hp =>
    simp only [aux_sym_6637] at hp ⊢
    rw [map_mul, map_mul, MvPolynomial.eval₂_mul, map_mul, hp, MvPolynomial.map_X,
      MvPolynomial.aeval_X,
      MvPolynomial.eval₂_X]
    simp [map_sum]

private theorem coeff_eq_of_mvpoly_lem_14 {L F A : Type} [Field L] [Field F] (z : AuxStruct13 L F)
    (H : MvPolynomial A L)
    (β : A →₀ ℕ) : (auxDef_13650 z H).coeff β = z.val (H.coeff β) := by
  classical
  rw [auxDef_13650, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, aux_sym_290]

end Algebra

section Transport
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : AuxNs143 F K} {ι ι' : Type}
  [DecidableEq ι] [DecidableEq ι'] {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)} {P' : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι')}
  (ψ : P.L →+* P'.L)

private theorem matrix_lem_130 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f) :
    (Matrix.of fun j b => aux_sym_317 P' (.inl j) b) =
      ψ.mapMatrix (Matrix.of fun j b => aux_sym_317 P (.inl j) b) := by
  ext j b
  simp [aux_sym_317, hx]

private theorem aux_eq_lem_6741 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (a : 𝓑.AuxNs73) (g : P.L) :
    aux_decl_104 P' a (ψ g) = ψ (aux_decl_104 P a g) := by
  rw [aux_decl_104, aux_decl_104, sum_eq_of_derivation_lem_32, sum_eq_of_derivation_lem_32, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, hpd, matrix_lem_130 ψ hx, eq_of_matrix_ring_hom_lem_40]

private theorem mvpoly_eq_lem_145 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (p : MvPolynomial 𝓑.AuxNs73 P.L) :
    MvPolynomial.map ψ (mvpolyCoeffSumDef_7 P p) = mvpolyCoeffSumDef_7 P' (MvPolynomial.map ψ p) := by
  simp only [mvpolyCoeffSumDef_7, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_monomial,
    MvPolynomial.support_map_of_injective _ ψ.injective, MvPolynomial.coeff_map, aux_eq_lem_6741 ψ hx hpd]

private theorem mvpoly_eq_lem_93 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (m : ℕ)
    (p : MvPolynomial 𝓑.AuxNs73 P.L) :
    MvPolynomial.map ψ ((mvpolyCoeffSumDef_7 P)^[m] p) = (mvpolyCoeffSumDef_7 P')^[m] (MvPolynomial.map ψ p) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, mvpoly_eq_lem_145 ψ hx hpd]

private theorem mvpoly_eq_lem_162 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (f : P.L) (m : ℕ) :
    MvPolynomial.map ψ (auxDef_8631 P f m) = auxDef_8631 P' (ψ f) m := by
  rw [auxDef_8631, auxDef_8631, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.map_C, mvpoly_eq_lem_93 ψ hx hpd, MvPolynomial.map_C, map_inv₀, map_natCast]

private theorem aux_eq_lem_6465 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f) (e : ℕ) :
    ψ (aux_decl_270 P e) = aux_decl_270 P' e := by
  simp [aux_decl_270, map_prod, hx]

private theorem mvpoly_eq_lem_4 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (e D : ℕ) :
    mvpolyDef_171 P' e D = MvPolynomial.map ψ (mvpolyDef_171 P e D) := by
  rw [mvpolyDef_171, mvpolyDef_171, matrixDetDef_10, matrixDetDef_10, RingHom.map_det, ← aux_eq_lem_6465 ψ hx, ← aux_eq_lem_6465 ψ hx,
    ← map_div₀]
  congr 1
  ext i j
  simp [mvpoly_eq_lem_162 ψ hx hpd]

end Transport

section AuxNs5259
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : AuxNs143 F K} {ι : Type}
  [DecidableEq ι] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)) (q : 𝓑.AuxNs73 → aux_decl_252 F K)

private theorem aux_mem_lem_1080 {O : aux_decl_252 F K} {f : K} (h : aux_sym_42 O f ≠ 0) : f ∈ O.1 := by
  by_contra hf
  exact h (by simp [aux_sym_42, hf])

private def auxDef_11628 : Set P.L :=
  {g | ∃ j f, f ∈ (q j).1 ∧ g = P.x (.inl j) f} ∪ Set.range (algebraMap F P.L)

private def subringDef_38 : Subring P.L := Subring.closure (auxDef_11628 P q)

private def matrixDetSubringDef : Subring P.L :=
  Subring.closure (auxDef_11628 P q ∪ {((Matrix.of fun j b => aux_sym_317 P (.inl j) b).det)⁻¹, (aux_decl_270 P 0)⁻¹})

variable {P q}

private theorem aux_mem_lem_1766 {j : 𝓑.AuxNs73} {f : K} (hf : f ∈ (q j).1) :
    P.x (.inl j) f ∈ subringDef_38 P q :=
  Subring.subset_closure (Or.inl ⟨j, f, hf, rfl⟩)

private theorem alg_hom_mem_lem_72 (c : F) : algebraMap F P.L c ∈ subringDef_38 P q :=
  Subring.subset_closure (Or.inr ⟨c, rfl⟩)

private theorem aux_le_lem_7051 : subringDef_38 P q ≤ matrixDetSubringDef P q :=
  Subring.closure_mono Set.subset_union_left

private theorem matrix_det_mem_lem_2 (hs : ∀ j b, 𝓑.s b ∈ (q j).1) :
    (Matrix.of fun j b => aux_sym_317 P (.inl j) b).det ∈ subringDef_38 P q :=
  det_mem_of_matrix_subring_lem_4 _ _ fun j b => aux_mem_lem_1766 (hs j b)

private theorem aux_mem_lem_233 (ht : ∀ j, 𝓑.t ∈ (q j).1) (e : ℕ) : aux_decl_270 P e ∈ subringDef_38 P q :=
  prod_mem fun j _ => sub_mem (natCast_mem _ e) (aux_mem_lem_1766 (ht j))

private theorem aux_mem_lem_2066 (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (j : 𝓑.AuxNs73) :
    ∀ g ∈ subringDef_38 P q, P.pd (.inl j) g ∈ subringDef_38 P q := by
  refine subring_mem_of_derivation_lem_2 _ _ ?_
  rintro g (⟨j', f, hf, rfl⟩ | ⟨c, rfl⟩)
  · rw [P.fld_2950]
    split_ifs with h
    · obtain rfl := Sum.inl_injective h
      exact aux_mem_lem_1766 (hD j f hf)
    · exact zero_mem _
  · rw [Derivation.map_algebraMap]
    exact zero_mem _

private theorem aux_mem_lem_1232 (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (j : 𝓑.AuxNs73) :
    ∀ g ∈ matrixDetSubringDef P q, P.pd (.inl j) g ∈ matrixDetSubringDef P q := by
  have key : ∀ u ∈ subringDef_38 P q, u⁻¹ ∈ matrixDetSubringDef P q → P.pd (.inl j) u⁻¹ ∈ matrixDetSubringDef P q := by
    intro u hu hu'
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem hu' 2)) (aux_le_lem_7051 (aux_mem_lem_2066 hD j u hu))
  refine subring_mem_of_derivation_lem_2 _ _ ?_
  rintro g (hg | hg)
  · exact aux_le_lem_7051 (aux_mem_lem_2066 hD j g (Subring.subset_closure hg))
  · rcases hg with rfl | rfl
    · exact key _ (matrix_det_mem_lem_2 hs) (Subring.subset_closure (Or.inr (Or.inl rfl)))
    · exact key _ (aux_mem_lem_233 ht 0) (Subring.subset_closure (Or.inr (Or.inr rfl)))

private theorem matrix_mem_lem_4 (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (a j : 𝓑.AuxNs73) :
    (Matrix.of fun j b => aux_sym_317 P (.inl j) b)⁻¹ a j ∈ matrixDetSubringDef P q :=
  mem_of_matrix_det_lem_3 _ _ (fun j b => aux_le_lem_7051 (aux_mem_lem_1766 (hs j b)))
    (Subring.subset_closure (Or.inr (Or.inl rfl))) a j

private theorem aux_mem_lem_1348 (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (a : 𝓑.AuxNs73) {g : P.L} (hg : g ∈ matrixDetSubringDef P q) :
    aux_decl_104 P a g ∈ matrixDetSubringDef P q := by
  rw [aux_decl_104, sum_eq_of_derivation_lem_32]
  exact sum_mem fun j _ => mul_mem (matrix_mem_lem_4 hs a j) (aux_mem_lem_1232 hs ht hD j g hg)

private theorem mem_of_mvpoly_lem_100 (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) {p : MvPolynomial 𝓑.AuxNs73 P.L}
    (hp : p ∈ (MvPolynomial.map (matrixDetSubringDef P q).subtype).range) :
    mvpolyCoeffSumDef_7 P p ∈ (MvPolynomial.map (matrixDetSubringDef P q).subtype).range := by
  have hc := (aux_iff_lem_36 _ _).1 hp
  refine sum_mem fun a _ => mul_mem ⟨MvPolynomial.X a, MvPolynomial.map_X _ _⟩
    (sum_mem fun β _ => ⟨MvPolynomial.monomial β ⟨_, aux_mem_lem_1348 hs ht hD a (hc β)⟩, ?_⟩)
  rw [MvPolynomial.map_monomial]
  rfl

private theorem aux_mem_lem_144 (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) {g : P.L} (hg : g ∈ matrixDetSubringDef P q) (m : ℕ) :
    auxDef_8631 P g m ∈ (MvPolynomial.map (matrixDetSubringDef P q).subtype).range := by
  have hC : ∀ c (hc : c ∈ matrixDetSubringDef P q),
      MvPolynomial.C c ∈ (MvPolynomial.map (σ := 𝓑.AuxNs73) (matrixDetSubringDef P q).subtype).range :=
    fun c hc => ⟨MvPolynomial.C ⟨c, hc⟩, MvPolynomial.map_C _ _⟩
  have hfac : ((m.factorial : P.L))⁻¹ ∈ matrixDetSubringDef P q := by
    have h : ((m.factorial : P.L))⁻¹ = algebraMap F P.L ((m.factorial : F))⁻¹ := by
      rw [map_inv₀, map_natCast]
    rw [h]
    exact aux_le_lem_7051 (alg_hom_mem_lem_72 _)
  rw [auxDef_8631, MvPolynomial.smul_eq_C_mul]
  have aux_sym_6565 : ∀ n, (mvpolyCoeffSumDef_7 P)^[n] (MvPolynomial.C g) ∈
      (MvPolynomial.map (matrixDetSubringDef P q).subtype).range := by
    intro n
    induction n with
    | zero => exact hC g hg
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact mem_of_mvpoly_lem_100 hs ht hD ih
  exact mul_mem (hC _ hfac) (aux_sym_6565 m)

private theorem mvpoly_mem_lem_19 (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (e D : ℕ) :
    mvpolyDef_171 P e D ∈ (MvPolynomial.map (matrixDetSubringDef P q).subtype).range := by
  have hg : aux_decl_270 P e / aux_decl_270 P 0 ∈ matrixDetSubringDef P q := by
    rw [div_eq_mul_inv]
    exact mul_mem (aux_le_lem_7051 (aux_mem_lem_233 ht e)) (Subring.subset_closure (Or.inr (Or.inr rfl)))
  exact det_mem_of_matrix_subring_lem_4 _ _ fun i j => aux_mem_lem_144 hs ht hD hg _

end AuxNs5259

section Agree
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : AuxNs143 F K} {ι ι' : Type}
  [DecidableEq ι] [DecidableEq ι'] {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)} {P' : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι')}
  {q : 𝓑.AuxNs73 → aux_decl_252 F K} {r : ι → aux_decl_252 F K} {r' : ι' → aux_decl_252 F K}
  {z : AuxStruct13 P.L F} {z' : AuxStruct13 P'.L F}
  (ψ : P.L →ₐ[F] P'.L)

private theorem aux_le_lem_3201 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hz : DerivationAlgHomStruct2 P z (Sum.elim q r)) (hz' : DerivationAlgHomStruct2 P' z' (Sum.elim q r')) :
    subringDef_38 P q ≤ ringHomSubringDef_2 z z' ψ.toRingHom := by
  refine Subring.closure_le.2 ?_
  rintro g (⟨j, f, hf, rfl⟩ | ⟨c, rfl⟩)
  · have h1 := hz.mem (.inl j) f hf
    have h2 := hz'.mem (.inl j) f hf
    refine iff_of_ring_hom_lem_16.2 ⟨h1.1, ?_, ?_⟩
    · simpa [hx] using h2.1
    · simpa [hx, h1.2] using h2.2
  · refine iff_of_ring_hom_lem_16.2 ⟨(hz.const c).1, ?_, ?_⟩
    · simpa using (hz'.const c).1
    · simpa [(hz.const c).2] using (hz'.const c).2

private theorem aux_le_lem_1521 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hz : DerivationAlgHomStruct2 P z (Sum.elim q r)) (hz' : DerivationAlgHomStruct2 P' z' (Sum.elim q r')) (hN : AuxNs2745 𝓑 q)
    (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1) :
    matrixDetSubringDef P q ≤ ringHomSubringDef_2 z z' ψ.toRingHom := by
  have hb := aux_le_lem_3201 ψ hx hz hz'
  refine Subring.closure_le.2 ?_
  rintro g (hg | hg)
  · exact hb (Subring.subset_closure hg)
  · rcases hg with rfl | rfl
    · refine mem_of_ring_hom_lem_29 hz.inv hz'.inv (hb (matrix_det_mem_lem_2 hs)) ?_
      rw [det_eq_of_matrix_lem_29 z (Matrix.of fun j b => aux_sym_317 P (.inl j) b)
        fun j b => (hz.mem (.inl j) _ (hs j b)).1]
      have he : (Matrix.of fun j b => z.val (Matrix.of (fun j b => aux_sym_317 P (.inl j) b) j b)) =
          Matrix.of fun j b => aux_sym_42 (q j) (𝓑.s b) := by
        ext j b
        exact (hz.mem (.inl j) _ (hs j b)).2
      rw [he]
      exact hN.2.2
    · refine mem_of_ring_hom_lem_29 hz.inv hz'.inv (hb (aux_mem_lem_233 ht 0)) ?_
      have hm : ∀ j, ((0 : ℕ) : P.L) - P.x (.inl j) 𝓑.t ∈ z.A := fun j =>
        z.A.sub_mem (by simp) (hz.mem (.inl j) _ (ht j)).1
      rw [aux_decl_270, aux_lem_14696 z _ hm, Finset.prod_ne_zero_iff]
      intro j _
      rw [Nat.cast_zero, zero_sub, aux_eq_lem_77 (hz.mem (.inl j) _ (ht j)).1,
        (hz.mem (.inl j) _ (ht j)).2, neg_ne_zero]
      simpa using hN.2.1 j 0 (Nat.zero_le _)

end Agree

private def auxDef_3704 (ι M : Type) : ι ⊕ Empty ↪ ι ⊕ M :=
  Function.Embedding.sumMap (Function.Embedding.refl ι) ⟨Empty.elim, fun a => a.elim⟩

public theorem aux_lem_12554 : numberFieldCoeffDef_2 := by
  intro F K _ _ _ _ 𝓑 q M _ _ x P z P' z' h_step_13141 hD hN hs hsx hz hz' e D β
  obtain ⟨ψ, h_step_40989, h_step_40011, -⟩ := h_step_13141 F K 𝓑.D (𝓑.AuxNs73 ⊕ Empty) (𝓑.AuxNs73 ⊕ M) P P'
    (auxDef_3704 𝓑.AuxNs73 M)
  have hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f := fun j f => h_step_40989 (.inl j) f
  have hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g) := fun j g => h_step_40011 (.inl j) g
  have ht : ∀ j, 𝓑.t ∈ (q j).1 := fun j =>
    aux_mem_lem_1080 (by simpa using hN.2.1 j 0 (Nat.zero_le _))
  have hle := aux_le_lem_1521 ψ hx hz hz' hN hs ht
  obtain ⟨H₀, h_step_265⟩ := mvpoly_mem_lem_19 hs ht hD e D (P := P)
  let h_step_36782 : matrixDetSubringDef P q →+* z'.A :=
    (ψ.toRingHom.comp (matrixDetSubringDef P q).subtype).codRestrict z'.A
      fun g => (iff_of_ring_hom_lem_16.1 (hle g.2)).2.1
  let w : M → 𝓑.AuxNs73 → z'.A := fun i a => ⟨aux_sym_317 P' (.inr i) a, (hz'.mem (.inr i) _ (hsx i a)).1⟩
  have hP' : mvpolyDef_171 P' e D = MvPolynomial.map z'.A.subtype (MvPolynomial.map h_step_36782 H₀) := by
    rw [mvpoly_eq_lem_4 ψ.toRingHom hx hpd, ← h_step_265, MvPolynomial.map_map, MvPolynomial.map_map]
    rfl
  have hL : aux_sym_6637 (fun i => aux_sym_317 P' (.inr i)) (mvpolyDef_171 P' e D) = MvPolynomial.map z'.A.subtype
      (MvPolynomial.eval₂ MvPolynomial.C (fun a => ∑ i, MvPolynomial.C (w i a) * MvPolynomial.X i)
        (MvPolynomial.map h_step_36782 H₀)) := by
    rw [hP']
    exact aux_lem_4360 z'.A.subtype w _
  have hR : aux_sym_6637 (fun i a => aux_sym_42 (x i) (𝓑.s a)) (auxDef_13650 z (mvpolyDef_171 P e D)) =
      MvPolynomial.map z'.φ
      (MvPolynomial.eval₂ MvPolynomial.C (fun a => ∑ i, MvPolynomial.C (w i a) * MvPolynomial.X i)
        (MvPolynomial.map h_step_36782 H₀)) := by
    rw [← aux_lem_4360 z'.φ w, MvPolynomial.map_map]
    congr 1
    · funext i a
      rw [← aux_sym_12]
      exact ((hz'.mem (.inr i) _ (hsx i a)).2).symm
    · ext γ
      rw [coeff_eq_of_mvpoly_lem_14, ← h_step_265, MvPolynomial.coeff_map, MvPolynomial.coeff_map,
        RingHom.comp_apply, ← aux_sym_12]
      exact ((iff_of_ring_hom_lem_16.1 (hle (H₀.coeff γ).2)).2.2).symm
  rw [hL, hR, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  exact ⟨(SetLike.coe_mem _), aux_sym_12 _ _⟩

end AuxNs3019.AuxNs6255
