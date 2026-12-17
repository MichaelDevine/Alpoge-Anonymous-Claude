module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation58

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892

section Merge

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma aux_lem_21971 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : aux_sym_96 F t y g H f) (hg : g ≤ g') (hH : H ≤ H') :
    aux_sym_96 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_14542, h_step_17840, h_step_4549, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_14542.trans hg,
    fun i j => (h_step_17840 i j).trans hH, fun j => (h_step_4549 j).trans hH, he⟩

private lemma aux_lem_27837 (h_step_14542 : AuxNs3435) {τ τ' L : Type} [CommRing L] {w : τ' → L} (e : τ → τ')
    {g g' : ℕ} {x : L} (h : AuxNs6360 g (w ∘ e) x) (hg : g ≤ g') : AuxNs6360 g' w x := by
  obtain ⟨a, b, ha, hb, aux_sym_989, he⟩ := h
  have hr := fun (P : MvPolynomial τ ℤ) (hP : aux_sym_388 g P) =>
    (h_step_14542 τ' τ' g g' (MvPolynomial.rename e P) 0).1 hg ((h_step_14542 τ τ' g g' P 0).2.2.2.2.2.2.2.2.2.1 hP e)
  refine ⟨MvPolynomial.rename e a, MvPolynomial.rename e b, hr a ha, hr b hb, ?_, ?_⟩
  · rwa [MvPolynomial.aeval_rename]
  · rwa [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]

private lemma aux_le_lem_3525 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma aux_le_lem_986 (P : F[X][X]) : 0 ≤ aux_decl_136 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => aux_le_lem_3525 _

end Merge

section Values

variable {L F : Type} [Field L] [Field F] (z : AuxStruct13 L F)

private lemma aux_sym_6400 {x : L} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := by
  simp [AuxStruct13.val, h]

private lemma aux_mem_lem_112 {x : L} (h : z.val x ≠ 0) : x ∈ z.A := by
  by_contra hx
  exact h (by simp [AuxStruct13.val, hx])

private lemma aux_eq_lem_4885 {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [aux_sym_6400 z hx, aux_sym_6400 z hy, aux_sym_6400 z (z.A.mul_mem hx hy), ← map_mul]
  rfl

private lemma aux_eq_lem_14236 {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [aux_sym_6400 z hx, aux_sym_6400 z hy, aux_sym_6400 z (z.A.sub_mem hx hy), ← map_sub]
  rfl

private lemma aux_ne_zero_lem_951 {x y : L} (hx : z.val x ≠ 0) (hy : z.val y ≠ 0) : z.val (x * y) ≠ 0 := by
  rw [aux_eq_lem_4885 z (aux_mem_lem_112 z hx) (aux_mem_lem_112 z hy)]
  exact mul_ne_zero hx hy

private lemma aux_ne_zero_lem_105 {x : L} (hx : z.val x ≠ 0) (n : ℕ) : z.val (x ^ n) ≠ 0 := by
  induction n with
  | zero =>
    rw [pow_zero, aux_sym_6400 z z.A.one_mem]
    exact fun h => one_ne_zero ((map_one z.φ).symm.trans h)
  | succ n ih => rw [pow_succ]; exact aux_ne_zero_lem_951 z ih hx

private lemma aux_ne_zero_lem_404 (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {x : L} (hx : z.val x ≠ 0) :
    z.val x⁻¹ ≠ 0 := by
  have hm := aux_mem_lem_112 z hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx ((aux_sym_6400 z z.A.zero_mem).trans (map_zero z.φ))
  have h := aux_eq_lem_4885 z hm (hinv x hm hx)
  rw [mul_inv_cancel₀ hx0, aux_sym_6400 z z.A.one_mem] at h
  intro h0
  rw [h0, mul_zero] at h
  exact one_ne_zero ((map_one z.φ).symm.trans h)

private lemma aux_ne_zero_lem_374 (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {x y : L} (hx : z.val x ≠ 0)
    (hy : z.val y ≠ 0) : z.val (x / y) ≠ 0 := by
  rw [div_eq_mul_inv]
  exact aux_ne_zero_lem_951 z hx (aux_ne_zero_lem_404 z hinv hy)

private lemma det_eq_of_matrix_lem_29 {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι L) (h : ∀ b c, A b c ∈ z.A) :
    z.val A.det = (Matrix.of fun b c => z.val (A b c)).det := by
  let N : Matrix ι ι z.A := fun b c => ⟨_, h b c⟩
  have hN : z.A.subtype.mapMatrix N = A := by ext b c; rfl
  have hmem : A.det ∈ z.A := by rw [← hN, ← RingHom.map_det]; exact (N.det).2
  rw [aux_sym_6400 z hmem]
  have : (⟨A.det, hmem⟩ : z.A) = N.det := by
    apply Subtype.ext
    change A.det = z.A.subtype N.det
    rw [RingHom.map_det, hN]
  rw [this, RingHom.map_det]
  congr 1
  ext b c
  simp only [Matrix.of_apply, aux_sym_6400 z (h b c)]
  rfl

end Values

section AuxNs5668

variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : AuxNs143 F K} {M : Type} [DecidableEq M]
  (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (j : 𝓑.AuxNs73 ↪ M)

private def matrixDef_67 : Matrix 𝓑.AuxNs73 𝓑.AuxNs73 P.L := Matrix.of fun b c => aux_sym_317 P (.inr (j c)) b

private def aux_sym_1845 (a : 𝓑.AuxNs73) (i : M) : P.L := ∑ b, (matrixDef_67 P j).adjugate a b * aux_sym_317 P (.inr i) b

private def matrixSumDef_2 (a : 𝓑.AuxNs73) (i : M) : P.L :=
  ∑ b, (matrixDef_67 P j).adjugate a b * P.x (.inr i) (𝓑.D (𝓑.s b))

private def aux_sym_391 (δ : Derivation F P.L P.L) : Subring P.L where
  carrier := {a | δ a = 0}
  mul_mem' {a b} ha hb := by simp_all [Derivation.leibniz]
  one_mem' := δ.map_one_eq_zero
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := δ.map_zero
  neg_mem' {a} ha := by simp_all

private lemma det_eq_lem_56 (a : 𝓑.AuxNs73) (i : M) :
    aux_sym_5765 P j a i = (matrixDef_67 P j).det⁻¹ * aux_sym_1845 P j a i := by
  simp only [aux_sym_5765, matrixDef_7, aux_sym_1845, matrixDef_67, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma matrix_det_eq_zero_lem_10 {i : M} (hi : i ∉ Set.range j) (a b : 𝓑.AuxNs73) :
    P.pd (.inr i) ((matrixDef_67 P j).adjugate a b) = 0 ∧ P.pd (.inr i) (matrixDef_67 P j).det = 0 := by
  let S := aux_sym_391 P (P.pd (.inr i))
  have hmem : ∀ b c, matrixDef_67 P j b c ∈ S := fun b c => by
    change P.pd (.inr i) (P.x (.inr (j c)) (𝓑.s b)) = 0
    rw [P.fld_2950]
    have : (Sum.inr i : 𝓑.AuxNs73 ⊕ M) ≠ .inr (j c) := fun h => hi ⟨c, (Sum.inr_injective h).symm⟩
    simp [this]
  let N : Matrix 𝓑.AuxNs73 𝓑.AuxNs73 S := fun b c => ⟨_, hmem b c⟩
  have hN : S.subtype.mapMatrix N = matrixDef_67 P j := by ext b c; rfl
  constructor
  · have h := congrFun (congrFun (RingHom.map_adjugate S.subtype N) a) b
    rw [hN] at h
    rw [← h]
    exact (N.adjugate a b).2
  · rw [← hN, ← RingHom.map_det]
    exact (N.det).2

private lemma aux_eq_lem_505 {i : M} (hi : i ∉ Set.range j) (a : 𝓑.AuxNs73) :
    P.pd (.inr i) (aux_sym_1845 P j a i) = matrixSumDef_2 P j a i := by
  simp [aux_sym_1845, matrixSumDef_2, map_sum, Derivation.leibniz, (matrix_det_eq_zero_lem_10 P j hi a _).1, aux_sym_317, P.fld_2950]

private lemma aux_eq_zero_lem_134 {i o : M} (hi : i ∉ Set.range j) (h_step_8510 : i ≠ o) (a : 𝓑.AuxNs73) :
    P.pd (.inr i) (aux_sym_1845 P j a o) = 0 := by
  have : (Sum.inr i : 𝓑.AuxNs73 ⊕ M) ≠ .inr o := fun h => h_step_8510 (Sum.inr_injective h)
  simp [aux_sym_1845, map_sum, Derivation.leibniz, (matrix_det_eq_zero_lem_10 P j hi a _).1, aux_sym_317, P.fld_2950, this]

private lemma aux_lem_14704 {o : M} {a₀ a : 𝓑.AuxNs73} {i : M} (hd : (matrixDef_67 P j).det ≠ 0)
    (h₁ : aux_sym_1845 P j a o ≠ 0) (h₂ : aux_sym_1845 P j a₀ i ≠ 0) (h₃ : aux_sym_1845 P j a₀ o ≠ 0) :
    aux_sym_177 P j o a₀ a i = aux_sym_1845 P j a i * aux_sym_1845 P j a₀ o / (aux_sym_1845 P j a o * aux_sym_1845 P j a₀ i) := by
  simp only [aux_sym_177, det_eq_lem_56]
  field_simp

private lemma aux_eq_lem_14296 {o i : M} {a₀ a₁ : 𝓑.AuxNs73} (hi : i ∉ Set.range j) (h_step_8510 : i ≠ o)
    (hd : (matrixDef_67 P j).det ≠ 0) (h₁ : aux_sym_1845 P j a₁ o ≠ 0) (h₂ : aux_sym_1845 P j a₀ i ≠ 0)
    (h₃ : aux_sym_1845 P j a₀ o ≠ 0) :
    AuxNs336 P j o a₀ a₁ i = (matrixDef_67 P j).det * aux_sym_1845 P j a₀ o *
      (matrixSumDef_2 P j a₁ i * aux_sym_1845 P j a₀ i - aux_sym_1845 P j a₁ i * matrixSumDef_2 P j a₀ i) /
        (aux_sym_1845 P j a₁ o * aux_sym_1845 P j a₀ i ^ 3) := by
  rw [AuxNs336, aux_lem_14704 P j hd h₁ h₂ h₃, Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz,
    aux_eq_lem_505 P j hi, aux_eq_lem_505 P j hi, aux_eq_zero_lem_134 P j hi h_step_8510, aux_eq_zero_lem_134 P j hi h_step_8510, det_eq_lem_56]
  simp only [smul_eq_mul]
  field_simp
  ring

private lemma eq_of_det_lem_52 {o i i' : M} {a₀ a₁ : 𝓑.AuxNs73} (hd : (matrixDef_67 P j).det ≠ 0)
    (h₁ : aux_sym_1845 P j a₁ o ≠ 0) (h₂ : aux_sym_1845 P j a₀ i ≠ 0) (h₂' : aux_sym_1845 P j a₀ i' ≠ 0)
    (h₃ : aux_sym_1845 P j a₀ o ≠ 0) :
    aux_sym_177 P j o a₀ a₁ i - aux_sym_177 P j o a₀ a₁ i' = aux_sym_1845 P j a₀ o *
      (aux_sym_1845 P j a₁ i * aux_sym_1845 P j a₀ i' - aux_sym_1845 P j a₁ i' * aux_sym_1845 P j a₀ i) /
        (aux_sym_1845 P j a₁ o * aux_sym_1845 P j a₀ i * aux_sym_1845 P j a₀ i') := by
  rw [aux_lem_14704 P j hd h₁ h₂ h₃, aux_lem_14704 P j hd h₁ h₂' h₃]
  field_simp

end AuxNs5668

section AuxNs6858

variable (h_step_14542 : AuxNs3435) {σ : Type}
include h_step_14542

private lemma aux_lem_804 {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : aux_sym_388 g p) : aux_sym_388 g' p :=
  (h_step_14542 σ σ g g' p 0).1 h hp

private lemma aux_lem_27315 (g : ℕ) : aux_sym_388 g (0 : MvPolynomial σ ℤ) := (h_step_14542 σ σ g g 0 0).2.1

private lemma mvpoly_lem_291 (i : σ) : aux_sym_388 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := (h_step_14542 σ σ 0 0 0 0).2.2.1 i

private lemma aux_lem_5066 : aux_sym_388 1 (1 : MvPolynomial σ ℤ) := by
  simpa using (h_step_14542 σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)

private lemma aux_lem_3376 {g : ℕ} {p q : MvPolynomial σ ℤ} (hp : aux_sym_388 g p) (hq : aux_sym_388 g q) :
    aux_sym_388 (g + 1) (p - q) := by
  rw [sub_eq_add_neg]
  exact (h_step_14542 σ σ g g p (-q)).2.2.2.2.2.1 hp ((h_step_14542 σ σ g g q 0).2.2.2.2.1 hq)

private lemma aux_lem_9406 {g g' : ℕ} {p q : MvPolynomial σ ℤ} (hp : aux_sym_388 g p) (hq : aux_sym_388 g' q) :
    aux_sym_388 (g + g') (p * q) := (h_step_14542 σ σ g g' p q).2.2.2.2.2.2.1 hp hq

private lemma sum_lem_235 {ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (h : ∀ i ∈ s, aux_sym_388 g (f i)) :
    aux_sym_388 (g + s.card) (∑ i ∈ s, f i) := ((h_step_14542 σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

private lemma det_lem_32 {ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ} (A : Matrix ι ι (MvPolynomial σ ℤ))
    (h : ∀ b c, aux_sym_388 g (A b c)) : aux_sym_388 (Fintype.card ι * (g + Fintype.card ι)) A.det :=
  (h_step_14542 σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 A h

end AuxNs6858

section h_step_13393

variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : AuxNs143 F K} {M : Type} [DecidableEq M]
  (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (j : 𝓑.AuxNs73 ↪ M)

private def aux_sym_104 (p : M × (𝓑.AuxNs73 ⊕ 𝓑.AuxNs73)) : P.L :=
  P.x (.inr p.1) (Sum.elim 𝓑.s (fun b => 𝓑.D (𝓑.s b)) p.2)

private def mvpolyMatrixDef_20 : Matrix 𝓑.AuxNs73 𝓑.AuxNs73 (MvPolynomial (M × (𝓑.AuxNs73 ⊕ 𝓑.AuxNs73)) ℤ) :=
  Matrix.of fun b c => MvPolynomial.X (j c, .inl b)

private def mvpolyMatrixSumDef_9 (a : 𝓑.AuxNs73) (i : M) : MvPolynomial (M × (𝓑.AuxNs73 ⊕ 𝓑.AuxNs73)) ℤ :=
  ∑ b, (mvpolyMatrixDef_20 j).adjugate a b * MvPolynomial.X (i, .inl b)

private def mvpolyMatrixSumDef_2 (a : 𝓑.AuxNs73) (i : M) : MvPolynomial (M × (𝓑.AuxNs73 ⊕ 𝓑.AuxNs73)) ℤ :=
  ∑ b, (mvpolyMatrixDef_20 j).adjugate a b * MvPolynomial.X (i, .inr b)

private lemma mvpoly_aeval_eq_lem_62 : (MvPolynomial.aeval (aux_sym_104 P)).mapMatrix (mvpolyMatrixDef_20 j) = matrixDef_67 P j := by
  ext b c
  simp [mvpolyMatrixDef_20, matrixDef_67, aux_sym_104, aux_sym_317]

private lemma det_aeval_eq_lem_2 : MvPolynomial.aeval (aux_sym_104 P) (mvpolyMatrixDef_20 j).det = (matrixDef_67 P j).det := by
  rw [AlgHom.map_det, mvpoly_aeval_eq_lem_62]

private lemma mvpoly_matrix_eq_lem_14 (a b : 𝓑.AuxNs73) :
    MvPolynomial.aeval (aux_sym_104 P) ((mvpolyMatrixDef_20 j).adjugate a b) = (matrixDef_67 P j).adjugate a b := by
  rw [← mvpoly_aeval_eq_lem_62 P j, ← AlgHom.map_adjugate]
  rfl

private lemma mvpoly_aeval_eq_lem_67 (a : 𝓑.AuxNs73) (i : M) :
    MvPolynomial.aeval (aux_sym_104 P) (mvpolyMatrixSumDef_9 j a i) = aux_sym_1845 P j a i := by
  simp [mvpolyMatrixSumDef_9, aux_sym_1845, mvpoly_matrix_eq_lem_14, aux_sym_104, aux_sym_317]

private lemma mvpoly_aeval_eq_lem_120 (a : 𝓑.AuxNs73) (i : M) :
    MvPolynomial.aeval (aux_sym_104 P) (mvpolyMatrixSumDef_2 j a i) = matrixSumDef_2 P j a i := by
  simp [mvpolyMatrixSumDef_2, matrixSumDef_2, mvpoly_matrix_eq_lem_14, aux_sym_104]

omit [DecidableEq M] in
private lemma matrix_lem_93 (h_step_14542 : AuxNs3435) (a b : 𝓑.AuxNs73) :
    aux_sym_388 (Fintype.card 𝓑.AuxNs73 * (1 + Fintype.card 𝓑.AuxNs73)) ((mvpolyMatrixDef_20 (M := M) j).adjugate a b) := by
  rw [Matrix.adjugate_apply]
  apply det_lem_32 h_step_14542
  intro r s
  by_cases hr : r = b
  · subst hr
    rw [Matrix.updateRow_self]
    by_cases hs : s = a
    · subst hs; simpa using aux_lem_5066 h_step_14542
    · simpa [Pi.single_apply, hs] using aux_lem_27315 h_step_14542 1
  · rw [Matrix.updateRow_ne hr]
    exact mvpoly_lem_291 h_step_14542 _

omit [DecidableEq M] in
private lemma aux_lem_14010 (h_step_14542 : AuxNs3435) (a : 𝓑.AuxNs73) (i : M) :
    aux_sym_388 (Fintype.card 𝓑.AuxNs73 * (1 + Fintype.card 𝓑.AuxNs73) + 1 + Fintype.card 𝓑.AuxNs73) (mvpolyMatrixSumDef_9 j a i) ∧
    aux_sym_388 (Fintype.card 𝓑.AuxNs73 * (1 + Fintype.card 𝓑.AuxNs73) + 1 + Fintype.card 𝓑.AuxNs73)
      (mvpolyMatrixSumDef_2 j a i) := by
  constructor
  · simpa [mvpolyMatrixSumDef_9] using sum_lem_235 h_step_14542 Finset.univ _ fun b _ => aux_lem_9406 h_step_14542 (matrix_lem_93 j h_step_14542 a b) (mvpoly_lem_291 h_step_14542 _)
  · simpa [mvpolyMatrixSumDef_2] using sum_lem_235 h_step_14542 Finset.univ _ fun b _ => aux_lem_9406 h_step_14542 (matrix_lem_93 j h_step_14542 a b) (mvpoly_lem_291 h_step_14542 _)

end h_step_13393

section AuxNs5072

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma aux_lem_8620 {t y : K} {g m : ℕ} {H : ℝ} (hH : 0 ≤ H) (hm : m ≤ g) : aux_sym_96 F t y g H (t ^ m) := by
  have aux_sym_3145 : ∀ x : F, (x = 0 ∨ x = 1) → ht x ≤ H := by
    rintro x (rfl | rfl) <;> simp [aux_sym_4157.ht, hH]
  refine ⟨Polynomial.C (Polynomial.X ^ m), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_,
    fun j => ?_, by rw [map_one, one_mul, Polynomial.eval₂_C]; simp⟩
  · rw [Polynomial.coeff_C]
    split_ifs <;> simp [hm]
  · apply aux_sym_3145
    rw [Polynomial.coeff_C]
    split_ifs
    · rw [Polynomial.coeff_X_pow]; split_ifs <;> simp
    · simp
  · apply aux_sym_3145
    rw [Polynomial.coeff_one]
    split_ifs <;> simp

private lemma of_poly_lem_126 (h_step_27164 : auxDef_9374) {G : ℕ → ℕ} (hG : aux_sym_8606 G) (h_step_18731 : auxDef_8623 G) {𝓑 : AuxNs143 F K}
    {P₀ : F[X][X]} {y : K} {g : ℕ} {H₀ H : ℝ} (hS : AuxNs302 𝓑 P₀ y g H₀) (hH : H₀ ≤ H) (b : 𝓑.AuxNs73) :
    aux_sym_96 F 𝓑.t y (G^[10] g) (G^[10] g * (1 + H)) (𝓑.s b) ∧
      aux_sym_96 F 𝓑.t y (G^[10] g) (G^[10] g * (1 + H)) (𝓑.D (𝓑.s b)) := by
  obtain ⟨hlt, -, -, hmono, h_step_21562, -⟩ := h_step_27164 G hG
  have h_step_265 : 0 ≤ H₀ := (aux_le_lem_986 P₀).trans hS.height_le
  have hm : (b.2 : ℕ) ≤ g := by have := b.2.2; have := hS.aux_sym_1636 b.1; omega
  have hs : aux_sym_96 F 𝓑.t y (G g) (G g * (1 + H₀)) (𝓑.s b) :=
    ((h_step_18731 F K P₀ 𝓑.t y 𝓑.D g H₀ hS.model 𝓑.fld_969 hS.degree hS.height_le).2 _ _ (aux_lem_8620 h_step_265 hm)
      (hS.basis b.1).2).1 _ (Or.inr (Or.inl rfl))
  have h_step_2695 : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by have := hlt g; omega)
  have aux_sym_8921 : auxDef_682 P₀ (G g) := ⟨hS.degree.1.trans (hlt g).le, fun i => (hS.degree.2 i).trans (hlt g).le⟩
  have h_step_43670 : aux_decl_136 P₀ ≤ G g * (1 + H₀) := hS.height_le.trans (by nlinarith)
  have hD : aux_sym_96 F 𝓑.t y (G (G g)) (G (G g) * (1 + G g * (1 + H₀))) (𝓑.D (𝓑.s b)) :=
    ((h_step_18731 F K P₀ 𝓑.t y 𝓑.D (G g) _ hS.model 𝓑.fld_969 aux_sym_8921 h_step_43670).2 _ _ hs hs).1 _ (Or.inr (Or.inr (Or.inr rfl)))
  have h1 : G g ≤ G^[10] g := by simpa using hmono 1 10 g g (by norm_num) le_rfl
  have h2 : G (G g) ≤ G^[2] g := le_rfl
  have h3 : G (G g) * (1 + G g) ≤ G^[3] g :=
    (h_step_21562 2 g _ _ h2 (by have := hlt (G g); change 1 + G g ≤ G (G g); omega)).2.1
  have h4 : G^[3] g ≤ G^[10] g := hmono 3 10 g g (by norm_num) le_rfl
  constructor
  · exact aux_lem_21971 hs h1 (mul_le_mul (by exact_mod_cast h1) (by linarith) (by linarith) (by positivity))
  · refine aux_lem_21971 hD (h2.trans ((hmono 2 10 g g (by norm_num) le_rfl))) ?_
    have h5 : ((G (G g) * (1 + G g) : ℕ) : ℝ) ≤ G^[10] g := by exact_mod_cast h3.trans h4
    push_cast at h5
    have hA : (0 : ℝ) ≤ G (G g) := by positivity
    have aux_sym_10106 : (G (G g) : ℝ) * (1 + G g * (1 + H₀)) ≤ G (G g) * (1 + G g) * (1 + H) := by
      nlinarith [mul_nonneg hA (mul_nonneg (Nat.cast_nonneg (G g)) (sub_nonneg.2 hH)),
        mul_nonneg hA (h_step_265.trans hH)]
    exact aux_sym_10106.trans (mul_le_mul_of_nonneg_right h5 (by linarith))

private theorem matrix_det_ne_zero_of_poly_lem (h_step_27164 : auxDef_9374) (h_step_21301 : derivationMatrixDetDef_22) (h_step_8321 : auxDef_5929)
    (h_step_14542 : AuxNs3435) {G : ℕ → ℕ} (hG : aux_sym_8606 G) (h_step_18731 : auxDef_8623 G) (𝓑 : AuxNs143 F K) (P₀ : F[X][X]) (y : K)
    (g : ℕ) (H₀ H : ℝ) (q : 𝓑.AuxNs73 → aux_decl_252 F K) (M : Type) [Fintype M] [DecidableEq M]
    (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (j : 𝓑.AuxNs73 ↪ M) (o : M) (a₀ a₁ : 𝓑.AuxNs73) (hS : AuxNs302 𝓑 P₀ y g H₀)
    (hind : LinearIndependent F 𝓑.s) (hM : Fintype.card M ≤ g) (ho : o ∉ Set.range j) (ha : a₀ ≠ a₁) :
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L), n + 𝒰.card ≤ G^[10] g ∧
      (∀ f, aux_sym_96 F 𝓑.t y (G^[10] g) (G^[10] g * (1 + H₀)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ AuxNs6360 (G^[10] g) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      ∀ (x : M → aux_decl_252 F K) (z : AuxStruct13 P.L F), (∀ i, AuxNs5089 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        DerivationAlgHomStruct2 P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
          (Matrix.of fun b c => aux_sym_42 (x (j c)) (𝓑.s b)).det ≠ 0 ∧ (∀ a, z.val (aux_sym_5765 P j a o) ≠ 0) ∧
          ∀ i ∉ insert o (Set.range j), z.val (aux_sym_5765 P j a₀ i) ≠ 0 ∧ z.val (AuxNs336 P j o a₀ a₁ i) ≠ 0 ∧
            ∀ i' ∉ insert o (Set.range j), i ≠ i' → z.val (aux_sym_177 P j o a₀ a₁ i) ≠ z.val (aux_sym_177 P j o a₀ a₁ i') := by
  classical
  obtain ⟨-, -, -, hmono, -, -⟩ := h_step_27164 G hG
  have hK := hS.aux_sym_5632
  let e := Fintype.equivFin (𝓑.AuxNs73 ⊕ 𝓑.AuxNs73)
  let Φ : Fin (Fintype.card (𝓑.AuxNs73 ⊕ 𝓑.AuxNs73)) → K := fun f => Sum.elim 𝓑.s (fun b => 𝓑.D (𝓑.s b)) (e.symm f)
  have h_step_5008 : (matrixDef_67 P j).det ≠ 0 := by
    have h := h_step_21301 F K 𝓑.D (𝓑.AuxNs73 ⊕ M) 𝓑.AuxNs73 P (j.trans ⟨Sum.inr, Sum.inr_injective⟩) 𝓑.s hind
    rwa [← Matrix.det_transpose] at h
  have h_step_30978 : ∀ a, ∀ i ∉ Set.range j, aux_sym_1845 P j a i ≠ 0 := fun a i hi h => by
    have := (h_step_8321 F K hK 𝓑 M P j).1 a i hi
    rw [det_eq_lem_56, h, mul_zero] at this
    exact this rfl
  have hout : ∀ {i}, i ∉ insert o (Set.range j) → i ∉ Set.range j ∧ i ≠ o := fun hi =>
    ⟨fun h => hi (Set.mem_insert_of_mem _ h), fun h => hi (h ▸ Set.mem_insert _ _)⟩
  have h_step_44231 : ∀ i ∉ insert o (Set.range j), AuxNs336 P j o a₀ a₁ i = (matrixDef_67 P j).det * aux_sym_1845 P j a₀ o *
      (matrixSumDef_2 P j a₁ i * aux_sym_1845 P j a₀ i - aux_sym_1845 P j a₁ i * matrixSumDef_2 P j a₀ i) /
        (aux_sym_1845 P j a₁ o * aux_sym_1845 P j a₀ i ^ 3) := fun i hi =>
    aux_eq_lem_14296 P j (hout hi).1 (hout hi).2 h_step_5008 (h_step_30978 a₁ o ho) (h_step_30978 a₀ i (hout hi).1) (h_step_30978 a₀ o ho)
  have h_step_17208 : ∀ i ∉ insert o (Set.range j),
      matrixSumDef_2 P j a₁ i * aux_sym_1845 P j a₀ i - aux_sym_1845 P j a₁ i * matrixSumDef_2 P j a₀ i ≠ 0 := fun i hi h => by
    have := ((h_step_8321 F K hK 𝓑 M P j).2 o ho a₀ a₁ ha i hi).1
    rw [h_step_44231 i hi, h, mul_zero, zero_div] at this
    exact this rfl
  have h_step_28292 : ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j),
      aux_sym_177 P j o a₀ a₁ i - aux_sym_177 P j o a₀ a₁ i' = aux_sym_1845 P j a₀ o *
        (aux_sym_1845 P j a₁ i * aux_sym_1845 P j a₀ i' - aux_sym_1845 P j a₁ i' * aux_sym_1845 P j a₀ i) /
          (aux_sym_1845 P j a₁ o * aux_sym_1845 P j a₀ i * aux_sym_1845 P j a₀ i') := fun i hi i' hi' =>
    eq_of_det_lem_52 P j h_step_5008 (h_step_30978 a₁ o ho) (h_step_30978 a₀ i (hout hi).1) (h_step_30978 a₀ i' (hout hi').1) (h_step_30978 a₀ o ho)
  have h_step_12408 : ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j), i ≠ i' →
      aux_sym_1845 P j a₁ i * aux_sym_1845 P j a₀ i' - aux_sym_1845 P j a₁ i' * aux_sym_1845 P j a₀ i ≠ 0 := fun i hi i' hi' hii h => by
    have hsub := h_step_28292 i hi i' hi'
    rw [h, mul_zero, zero_div, sub_eq_zero] at hsub
    have h1 := ((h_step_8321 F K hK 𝓑 M P j).2 o ho a₀ a₁ ha i' hi').2 i hi hii
    have h2 := ((h_step_8321 F K hK 𝓑 M P j).2 o ho a₀ a₁ ha i hi).1
    rw [AuxNs336, hsub, h1, zero_div] at h2
    exact h2 rfl
  let aux_sym_10925 : M → MvPolynomial (M × (𝓑.AuxNs73 ⊕ 𝓑.AuxNs73)) ℤ := fun i =>
    mvpolyMatrixSumDef_2 j a₁ i * mvpolyMatrixSumDef_9 j a₀ i - mvpolyMatrixSumDef_9 j a₁ i * mvpolyMatrixSumDef_2 j a₀ i
  let aux_sym_10158 : M × M → MvPolynomial (M × (𝓑.AuxNs73 ⊕ 𝓑.AuxNs73)) ℤ := fun p =>
    mvpolyMatrixSumDef_9 j a₁ p.1 * mvpolyMatrixSumDef_9 j a₀ p.2 - mvpolyMatrixSumDef_9 j a₁ p.2 * mvpolyMatrixSumDef_9 j a₀ p.1
  let poly : Unit ⊕ (𝓑.AuxNs73 × M) ⊕ M ⊕ (M × M) → MvPolynomial (M × (𝓑.AuxNs73 ⊕ 𝓑.AuxNs73)) ℤ :=
    Sum.elim (fun _ => (mvpolyMatrixDef_20 j).det) (Sum.elim (fun p => mvpolyMatrixSumDef_9 j p.1 p.2) (Sum.elim aux_sym_10925 aux_sym_10158))
  let valid : Unit ⊕ (𝓑.AuxNs73 × M) ⊕ M ⊕ (M × M) → Prop :=
    Sum.elim (fun _ => True) (Sum.elim (fun p => p.2 ∉ Set.range j) (Sum.elim (fun i => i ∉ insert o (Set.range j))
      fun p => p.1 ∉ insert o (Set.range j) ∧ p.2 ∉ insert o (Set.range j) ∧ p.1 ≠ p.2))
  let 𝒰 : Finset P.L := (Finset.univ.filter valid).image fun τ => MvPolynomial.aeval (aux_sym_104 P) (poly τ)
  have h_step_43743 : ∀ τ, valid τ → MvPolynomial.aeval (aux_sym_104 P) (poly τ) ∈ 𝒰 := fun τ h =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hQ : ∀ i, MvPolynomial.aeval (aux_sym_104 P) (aux_sym_10925 i) =
      matrixSumDef_2 P j a₁ i * aux_sym_1845 P j a₀ i - aux_sym_1845 P j a₁ i * matrixSumDef_2 P j a₀ i := fun i => by
    simp [aux_sym_10925, mvpoly_aeval_eq_lem_67, mvpoly_aeval_eq_lem_120]
  have hR : ∀ p : M × M, MvPolynomial.aeval (aux_sym_104 P) (aux_sym_10158 p) =
      aux_sym_1845 P j a₁ p.1 * aux_sym_1845 P j a₀ p.2 - aux_sym_1845 P j a₁ p.2 * aux_sym_1845 P j a₀ p.1 := fun p => by
    simp [aux_sym_10158, mvpoly_aeval_eq_lem_67]
  have aux_sym_8036 : ∀ τ, valid τ → MvPolynomial.aeval (aux_sym_104 P) (poly τ) ≠ 0 := by
    rintro (_ | ⟨a, i⟩ | i | ⟨i, i'⟩) h
    · simpa [poly, det_aeval_eq_lem_2] using h_step_5008
    · simpa [poly, mvpoly_aeval_eq_lem_67] using h_step_30978 a i h
    · simpa [poly, hQ] using h_step_17208 i h
    · simpa [poly, hR] using h_step_12408 i h.1 i' h.2.1 h.2.2
  have hc : Fintype.card 𝓑.AuxNs73 ≤ g := hS.card_le
  have aux_sym_514 : 2 ≤ Fintype.card 𝓑.AuxNs73 := Fintype.one_lt_card_iff.2 ⟨a₀, a₁, ha⟩
  have aux_sym_7114 : (g + 2) ^ 3 ≤ G^[10] g := by
    have h1 : (g + 2) ^ 3 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : G g ≤ G^[10] g := by simpa using hmono 1 10 g g (by norm_num) le_rfl
    exact h1.trans ((hG.2 g).trans h2)
  have hcg : Fintype.card 𝓑.AuxNs73 * (1 + Fintype.card 𝓑.AuxNs73) ≤ g * (1 + g) := Nat.mul_le_mul hc (by omega)
  have aux_sym_1236 : 2 * (g * (1 + g)) + 2 * g + 3 ≤ (g + 2) ^ 3 := by nlinarith [Nat.zero_le (g * g * g)]
  have hsize : Fintype.card 𝓑.AuxNs73 * (1 + Fintype.card 𝓑.AuxNs73) + 1 + Fintype.card 𝓑.AuxNs73 +
      (Fintype.card 𝓑.AuxNs73 * (1 + Fintype.card 𝓑.AuxNs73) + 1 + Fintype.card 𝓑.AuxNs73) + 1 ≤ G^[10] g := by omega
  have aux_sym_8159 : ∀ τ, aux_sym_388 (Fintype.card 𝓑.AuxNs73 * (1 + Fintype.card 𝓑.AuxNs73) + 1 + Fintype.card 𝓑.AuxNs73 +
      (Fintype.card 𝓑.AuxNs73 * (1 + Fintype.card 𝓑.AuxNs73) + 1 + Fintype.card 𝓑.AuxNs73) + 1) (poly τ) := by
    rintro (_ | ⟨a, i⟩ | i | ⟨i, i'⟩)
    · exact aux_lem_804 h_step_14542 (by omega) (det_lem_32 h_step_14542 (mvpolyMatrixDef_20 (M := M) j) fun b c => mvpoly_lem_291 h_step_14542 _)
    · exact aux_lem_804 h_step_14542 (by omega) (aux_lem_14010 j h_step_14542 a i).1
    · exact aux_lem_3376 h_step_14542 (aux_lem_9406 h_step_14542 (aux_lem_14010 j h_step_14542 a₁ i).2 (aux_lem_14010 j h_step_14542 a₀ i).1)
        (aux_lem_9406 h_step_14542 (aux_lem_14010 j h_step_14542 a₁ i).1 (aux_lem_14010 j h_step_14542 a₀ i).2)
    · exact aux_lem_3376 h_step_14542 (aux_lem_9406 h_step_14542 (aux_lem_14010 j h_step_14542 a₁ i).1 (aux_lem_14010 j h_step_14542 a₀ i').1)
        (aux_lem_9406 h_step_14542 (aux_lem_14010 j h_step_14542 a₁ i').1 (aux_lem_14010 j h_step_14542 a₀ i).1)
  have aux_sym_9871 : (fun p : M × Fin (Fintype.card (𝓑.AuxNs73 ⊕ 𝓑.AuxNs73)) => P.x (.inr p.1) (Φ p.2)) ∘
      (fun p : M × (𝓑.AuxNs73 ⊕ 𝓑.AuxNs73) => (p.1, e p.2)) = aux_sym_104 P := by
    funext p
    simp [Φ, aux_sym_104]
  refine ⟨Fintype.card (𝓑.AuxNs73 ⊕ 𝓑.AuxNs73), Φ, 𝒰, ?_, ?_, ?_, ?_⟩
  · have h1 : 𝒰.card ≤ Fintype.card (Unit ⊕ (𝓑.AuxNs73 × M) ⊕ M ⊕ (M × M)) :=
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit] at h1 ⊢
    have h2 : Fintype.card 𝓑.AuxNs73 * Fintype.card M ≤ g * g := Nat.mul_le_mul hc hM
    have h3 : Fintype.card M * Fintype.card M ≤ g * g := Nat.mul_le_mul hM hM
    have h4 : 2 * (g * g) + 3 * g + 1 ≤ (g + 2) ^ 3 := by nlinarith [Nat.zero_le (g * g * g)]
    omega
  · intro f
    change aux_sym_96 F 𝓑.t y _ _ (Sum.elim 𝓑.s (fun b => 𝓑.D (𝓑.s b)) (e.symm f))
    generalize e.symm f = s
    rcases s with b | b
    exacts [(of_poly_lem_126 h_step_27164 hG h_step_18731 hS le_rfl b).1, (of_poly_lem_126 h_step_27164 hG h_step_18731 hS le_rfl b).2]
  · intro u hu
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hu
    have aux_sym_6589 := (Finset.mem_filter.1 hτ).2
    refine ⟨aux_sym_8036 τ aux_sym_6589, aux_lem_27837 h_step_14542 (fun p : M × (𝓑.AuxNs73 ⊕ 𝓑.AuxNs73) => (p.1, e p.2)) ?_ hsize⟩
    rw [aux_sym_9871]
    exact ⟨poly τ, 1, aux_sym_8159 τ, aux_lem_804 h_step_14542 (by omega) (aux_lem_5066 h_step_14542), by simp, by simp⟩
  · intro x z hx hz hU
    have aux_sym_6589 : ∀ τ, valid τ → z.val (MvPolynomial.aeval (aux_sym_104 P) (poly τ)) ≠ 0 := fun τ h => hU _ (h_step_43743 τ h)
    have aux_sym_9009 : z.val (matrixDef_67 P j).det ≠ 0 := by
      have := aux_sym_6589 (Sum.inl ()) trivial
      simpa [poly, det_aeval_eq_lem_2] using this
    have h_step_25963 : ∀ a, ∀ i ∉ Set.range j, z.val (aux_sym_1845 P j a i) ≠ 0 := fun a i hi => by
      have := aux_sym_6589 (Sum.inr (Sum.inl (a, i))) hi
      simpa [poly, mvpoly_aeval_eq_lem_67] using this
    have h_step_4605 : ∀ i ∉ insert o (Set.range j), z.val (matrixSumDef_2 P j a₁ i * aux_sym_1845 P j a₀ i -
        aux_sym_1845 P j a₁ i * matrixSumDef_2 P j a₀ i) ≠ 0 := fun i hi => by
      have := aux_sym_6589 (Sum.inr (Sum.inr (Sum.inl i))) hi
      simpa [poly, hQ] using this
    have aux_sym_10081 : ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j), i ≠ i' →
        z.val (aux_sym_1845 P j a₁ i * aux_sym_1845 P j a₀ i' - aux_sym_1845 P j a₁ i' * aux_sym_1845 P j a₀ i) ≠ 0 :=
      fun i hi i' hi' hii => by
        have := aux_sym_6589 (Sum.inr (Sum.inr (Sum.inr (i, i')))) ⟨hi, hi', hii⟩
        simpa [poly, hR] using this
    refine ⟨?_, fun a => ?_, fun i hi => ⟨?_, ?_, fun i' hi' hii => ?_⟩⟩
    · have h_step_1308 : ∀ b c, matrixDef_67 P j b c ∈ z.A ∧ z.val (matrixDef_67 P j b c) = aux_sym_42 (x (j c)) (𝓑.s b) :=
        fun b c => by
          have hs : 𝓑.s b ∈ (x (j c)).1 := by simpa [Φ] using (hx (j c)).2 (e (Sum.inl b))
          simpa [matrixDef_67, aux_sym_317] using hz.mem (.inr (j c)) (𝓑.s b) hs
      have hm : (Matrix.of fun b c => z.val (matrixDef_67 P j b c)) = Matrix.of fun b c => aux_sym_42 (x (j c)) (𝓑.s b) := by
        ext b c
        simp [(h_step_1308 b c).2]
      intro h0
      apply aux_sym_9009
      rw [det_eq_of_matrix_lem_29 z (matrixDef_67 P j) fun b c => (h_step_1308 b c).1, hm]
      exact h0
    · rw [det_eq_lem_56]
      exact aux_ne_zero_lem_951 z (aux_ne_zero_lem_404 z hz.inv aux_sym_9009) (h_step_25963 a o ho)
    · rw [det_eq_lem_56]
      exact aux_ne_zero_lem_951 z (aux_ne_zero_lem_404 z hz.inv aux_sym_9009) (h_step_25963 a₀ i (hout hi).1)
    · rw [h_step_44231 i hi]
      exact aux_ne_zero_lem_374 z hz.inv (aux_ne_zero_lem_951 z (aux_ne_zero_lem_951 z aux_sym_9009 (h_step_25963 a₀ o ho)) (h_step_4605 i hi))
        (aux_ne_zero_lem_951 z (h_step_25963 a₁ o ho) (aux_ne_zero_lem_105 z (h_step_25963 a₀ i (hout hi).1) 3))
    · intro heq
      have hr : ∀ l ∉ insert o (Set.range j), z.val (aux_sym_177 P j o a₀ a₁ l) ≠ 0 := fun l hl => by
        rw [aux_lem_14704 P j h_step_5008 (h_step_30978 a₁ o ho) (h_step_30978 a₀ l (hout hl).1) (h_step_30978 a₀ o ho)]
        exact aux_ne_zero_lem_374 z hz.inv (aux_ne_zero_lem_951 z (h_step_25963 a₁ l (hout hl).1) (h_step_25963 a₀ o ho))
          (aux_ne_zero_lem_951 z (h_step_25963 a₁ o ho) (h_step_25963 a₀ l (hout hl).1))
      have hd : z.val (aux_sym_177 P j o a₀ a₁ i - aux_sym_177 P j o a₀ a₁ i') ≠ 0 := by
        rw [h_step_28292 i hi i' hi']
        exact aux_ne_zero_lem_374 z hz.inv (aux_ne_zero_lem_951 z (h_step_25963 a₀ o ho) (aux_sym_10081 i hi i' hi' hii))
          (aux_ne_zero_lem_951 z (aux_ne_zero_lem_951 z (h_step_25963 a₁ o ho) (h_step_25963 a₀ i (hout hi).1)) (h_step_25963 a₀ i' (hout hi').1))
      rw [aux_eq_lem_14236 z (aux_mem_lem_112 z (hr i hi)) (aux_mem_lem_112 z (hr i' hi')), heq, sub_self] at hd
      exact hd rfl

private lemma lin_indep_lem_8 (h_step_22745 : AuxNs1781) {𝓑 : AuxNs143 F K} {y : K} {H : ℝ}
    {q : 𝓑.AuxNs73 → aux_decl_252 F K} (hq : AuxNs2745 𝓑 q) (hp : ∀ b, AuxNs5089 𝓑 y H (q b)) :
    LinearIndependent F 𝓑.s := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have aux_sym_6589 : Matrix.mulVec (Matrix.of fun r b => aux_sym_42 (q r) (𝓑.s b)) c = 0 := by
    funext r
    obtain ⟨φ, hφ, hconst, -⟩ := (h_step_22745 F K).1 (q r)
    have ht : 𝓑.t ∈ (q r).1 := ((hp r).2.2 𝓑.t (Or.inl rfl)).1
    have hs : ∀ a, 𝓑.s a ∈ (q r).1 := fun a =>
      mul_mem (pow_mem ht _) ((hp r).2.2 _ (Or.inr (Or.inr (Or.inr ⟨a.1, rfl⟩)))).1
    have aux_sym_7610 : ∀ a, algebraMap F K (c a) ∈ (q r).1 := fun a => (q r).2.1 (c a)
    let v : (q r).1 := ∑ a, ⟨algebraMap F K (c a), aux_sym_7610 a⟩ * ⟨𝓑.s a, hs a⟩
    have hvc : (v : K) = ∑ a, c a • 𝓑.s a := by simp [v, Algebra.smul_def]
    have aux_sym_10642 : v = 0 := Subtype.ext (by rw [hvc, hc]; rfl)
    have h := congrArg φ aux_sym_10642
    rw [map_zero, map_sum] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, hφ, hφ]
    simp only [hconst]
    ring
  intro b
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hq.2.2 aux_sym_6589) b

end AuxNs5072

theorem aux_lem_28366 : auxDef_10130 := by
  intro h_step_27164 h_step_14542 h_step_22745 h_step_21301 h_step_8321 G G' hL h_step_18731 F K _ _ _ _ 𝓑 P₀ y g H₀ H q M _ _ P j o a₀ a₁ hS _ hq hn hM ho ha
  classical
  have hG : aux_sym_8606 G := hL.1
  obtain ⟨-, -, -, hmono, -, -⟩ := h_step_27164 G hG
  have hle : G^[10] g ≤ G' g := (hmono 10 99 g g (by norm_num) le_rfl).trans (hL.2 g)
  have h_step_265 : 0 ≤ H₀ := (aux_le_lem_986 P₀).trans hS.height_le
  obtain ⟨n, Φ, 𝒰, hc, hR, hU, hA⟩ := matrix_det_ne_zero_of_poly_lem h_step_27164 h_step_21301 h_step_8321 h_step_14542 hG h_step_18731 𝓑 P₀ y g H₀ H q M P j o a₀ a₁
    hS (lin_indep_lem_8 h_step_22745 hn hq) hM ho ha
  refine ⟨n, Φ, 𝒰, ∅, hc.trans hle, fun f => aux_lem_21971 (hR f) hle ?_, fun u hu => by
    obtain ⟨a, b, ha, hb, aux_sym_989, he⟩ := (hU u hu).2
    exact ⟨(hU u hu).1, a, b, aux_lem_804 h_step_14542 hle ha, aux_lem_804 h_step_14542 hle hb, aux_sym_989, he⟩, by simp, fun x z hx hz hu =>
      hA x z (fun i => (hx i).2) hz hu⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by linarith)

end AuxNs3019.AuxNs6255
