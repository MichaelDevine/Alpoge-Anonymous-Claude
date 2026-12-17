import Proofs.NumberField.NumberFieldPlaceMatrix56

section

open scoped ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module

variable {A : aux_sym_279} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : AuxNs4244 A F}
namespace AuxNs1473

theorem le_of_matrix_lem_98 (h : AuxNs1473 (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι]
    [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (X Y : (B.pl ℓ).T.toAuxStruct26.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y := by
  set P := h.pow ℓ
  have hd : ((Fintype.card (Fin (finrank ℚ F)) : ℕ) : ℝ≥0∞) ≠ 0 := by
    simpa using (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have key := P.rel (B.op ℓ t X) (B.op ℓ t Y)
  rw [h.e_op, h.e_op] at key
  have base := P.rel X Y
  have hle := (A.pl ℓ).T.aux_le_lem_1306 (aux_decl_46 ω t) (P.e ι X) (P.e ι Y)
  rw [← key, ← base] at hle
  exact (ENNReal.mul_le_mul_iff_right hd (ENNReal.natCast_ne_top _)).1 hle

theorem eq_of_matrix_lem_268 (h : AuxNs1473 (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (s : ℝ) {X : (B.pl ℓ).T.toAuxStruct26.Sub ι} (hX : X ∈ (B.pl ℓ).T.C ι) :
    B.op ℓ t ((B.pl ℓ).T.aux_sym_9569 s X) = (B.pl ℓ).T.aux_sym_9569 s (B.op ℓ t X) := by
  set P := h.pow ℓ
  apply (P.e κ).injective
  rw [h.e_op, P.aux_sym_9569, P.aux_sym_9569, h.e_op, ← AuxNs2181.aux_sym_10593 (t := aux_decl_46 ω t) (hX := (P.mem X).1 hX)]

end AuxNs1473

end aux_sym_5167.aux_sym_10058

end

end

section

open scoped ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module

variable {A : aux_sym_279} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : AuxNs4244 A F}
namespace AuxNs4244

private theorem le_of_matrix_lem_63 (B : AuxNs4244 A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) {S S' : (B.pl ℓ).T.toAuxStruct26.Sub ι} (h : S ≤ S') : B.op ℓ t S ≤
        B.op ℓ t S' := by
  have := B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private theorem matrix_eq_lem_186 (B : AuxNs4244 A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : (B.pl ℓ).T.toAuxStruct26.Sub ι) : B.op ℓ (0 : Matrix κ ι (𝓞 F)) S = ⊥ := by
  have h := B.matrix_fld_17 ℓ (0 : Matrix κ ι ℤ) S
  rw [AuxStruct26.Sub.matrix_eq_lem_244] at h
  simpa [aux_sym_9362] using h

private theorem sum_le_of_matrix_finset_lem_3 (B : AuxNs4244 A F) (ℓ : Nat.Primes) {ι κ α : Type} [Fintype ι]
    [Fintype κ]
    (s : Finset α) (f : α → Matrix κ ι (𝓞 F)) (S : (B.pl ℓ).T.toAuxStruct26.Sub ι) :
    B.op ℓ (∑ x ∈ s, f x) S ≤ s.sup fun x => B.op ℓ (f x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matrix_eq_lem_186]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (B.op_add ℓ _ _ S).trans (sup_le_sup_left ih _)

omit [NumberField F] in
private theorem matrix_eq_lem_154 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (k : κ) (i : ι) (a : 𝓞 F) :
    Matrix.single k i a = aux_sym_9362 (𝓞 F) (matrixDef_26 ℤ fun _ : Unit => k).transpose *
      ((Matrix.of fun _ _ : Unit => a) * aux_sym_9362 (𝓞 F) (matrixDef_26 ℤ fun _ : Unit => i)) := by
  ext k' i'
  by_cases hk : k' = k <;> by_cases hi : i' = i <;>
    simp [Matrix.mul_apply, matrixDef_26, aux_sym_9362, hk, hi, @eq_comm _ k k', @eq_comm _ i i']

theorem le_of_matrix_lem_71 (B : AuxNs4244 A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F))
    (n : B.X ℓ) (hn : B.aux_decl_355 ℓ n) : B.op ℓ t (n.pt.1.pow ι) ≤ n.pt.1.pow κ := by
  classical
  rw [Matrix.matrix_eq_sum_single t]
  refine (sum_le_of_matrix_finset_lem_3 B ℓ _ _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (sum_le_of_matrix_finset_lem_3 B ℓ _ _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [matrix_eq_lem_154, B.op_mul, B.op_mul, B.matrix_fld_17, B.matrix_fld_17]
  have aux_sym_10077 : (n.pt.1.pow ι).map (matrixDef_26 ℤ fun _ : Unit => i) ≤ n.pt.1 := by
    simpa [AuxStruct26.Sub.aux_eq_lem_16223] using AuxStruct26.Sub.le_of_matrix_lem_94 (matrixDef_26 ℤ fun _ : Unit => i) n.pt.1
  have aux_sym_9897 := (le_of_matrix_lem_63 B ℓ _ aux_sym_10077).trans (hn (t k i))
  refine (AuxStruct26.Sub.aux_lem_91 _ aux_sym_9897).trans ?_
  simpa [AuxStruct26.Sub.aux_eq_lem_16223] using AuxStruct26.Sub.le_of_matrix_lem_94 (matrixDef_26 ℤ fun _ : Unit => k).transpose
      (n.pt.1.pow Unit)

end AuxNs4244

end aux_sym_5167.aux_sym_10058

end

end

section

open scoped ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module

variable {A : aux_sym_279} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : AuxNs4244 A F}
namespace AuxNs1473

theorem aux_lem_22702 (h : AuxNs1473 (ω := ω) B) (ℓ : Nat.Primes) (y : B.M.F) (hy : B.AuxNs1526 y) :
    B.aux_decl_355 ℓ ((B.pl ℓ).aux_sym_344 y) := by
  intro a
  set v := B.pl ℓ
  set t : Matrix Unit Unit (𝓞 F) := Matrix.of fun _ _ => a
  set P := h.pow ℓ
  have h_step_12054 := v.fld_791 y.aux_sym_2728 (aux_sym_6440.aux_lem_3373 hy.1 _)
  change B.op ℓ t (v.fld_2693 y.aux_sym_2728).pt.1 ≤ (v.fld_2693 y.aux_sym_2728).pt.1
  set N := (v.fld_2693 y.aux_sym_2728).pt.1
  have hS : ∀ S, B.op ℓ t (v.aux_sym_2528 S) ≤ v.aux_sym_2528 S := fun S => by
    rw [← B.fld_2772 ℓ S]
    refine (B.matrix_fld_13 ℓ t S).trans (B.aux_sym_2528 ℓ |>.monotone ?_)
    have ht : aux_sym_137 t = (algebraMap (𝓞 F) F a) • (1 : Matrix Unit Unit F) := by
      ext i j; simp [t, aux_sym_137]
    rw [ht]
    exact (AuxStruct26.Sub.aux_le_lem_6595 _ _ S).trans_eq (AuxStruct26.Sub.aux_lem_78 S)
  have hC : ∀ S, B.op ℓ t (v.aux_sym_2528 S) ∈ v.T.C Unit := fun S => by
    rw [P.mem, h.e_op]
    exact (A.pl ℓ).T.matrix_fld_28 _ _ ((P.mem _).1 (v.pure S).1)
  have hX : ∀ β : ℝ, B.op ℓ t (v.T.aux_sym_9569 (-β) (v.aux_sym_2528 (y.aux_sym_2728.step β))) ≤ N := fun β => by
    rw [h.eq_of_matrix_lem_268 ℓ t (-β) (v.pure _).1]
    exact ((v.T.aux_sym_4375 (-β) (hC _) (v.pure _).1).2 (hS _)).trans (h_step_12054.1 ⟨β, rfl⟩)
  rw [← (P.e Unit).le_iff_le, h.e_op]
  have h1 := ((P.e Unit).isLUB_image' (s := Set.range _)).2 h_step_12054
  have h2 := (AuxStruct26.Sub.of_matrix_lem (aux_decl_46 ω t)).isLUB_l_image h1
  refine h2.2 ?_
  rintro _ ⟨_, ⟨_, ⟨β, rfl⟩, rfl⟩, rfl⟩
  rw [← h.e_op, (P.e Unit).le_iff_le]
  exact hX β

end AuxNs1473

end aux_sym_5167.aux_sym_10058

end

end
