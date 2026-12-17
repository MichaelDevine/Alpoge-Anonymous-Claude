import Proofs.NumberField.NumberFieldMatrixFinrank3

open scoped ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 NumberField

private abbrev aux_decl_414 {R : Type} (c : R) : Matrix Unit Unit R := Matrix.of fun _ _ => c

private theorem aux_lem_31078 {R : Type} [CommRing R] (a b : R) : aux_decl_414 (a * b) = aux_decl_414 a * aux_decl_414 b := by
  ext i j
  simp [Matrix.mul_apply]

private theorem aux_lem_26658 {R : Type} [CommRing R] (a b : R) : aux_decl_414 (a + b) = aux_decl_414 a + aux_decl_414 b := by
  ext i j
  simp

private theorem le_of_matrix_lem_63 (A : AuxStruct6) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.AuxStruct4)
    {S S' : (A.aux_sym_68 ℓ).T.toAuxStruct26.Sub ι} (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem aux_le_lem_3428 (A : AuxStruct6) (ℓ : Nat.Primes) (c : A.AuxStruct4) (U : A.M.Sub Unit) :
    A.B.op ℓ (aux_decl_414 c) (A.B.aux_sym_2528 ℓ U) ≤ A.B.aux_sym_2528 ℓ U := by
  refine (A.B.matrix_fld_13 ℓ _ U).trans ((A.B.aux_sym_2528 ℓ).mono ?_)
  have e : aux_sym_137 (aux_decl_414 c) = ((c : A.F)) • (1 : Matrix Unit Unit A.F) := by
    ext i j
    simp
  rw [e]
  exact (AuxStruct26.Sub.aux_le_lem_6595 _ _ U).trans (AuxStruct26.Sub.aux_lem_78 U).le

private theorem aux_lem_20381 (A : AuxStruct6) (ℓ : Nat.Primes) : A.B.aux_sym_2528 ℓ (⊤ : A.M.Sub Unit) = (A.aux_sym_68 ℓ).T.o := by
  rw [A.B.fld_2772]
  exact (A.aux_sym_68 ℓ).aux_eq_lem_9487

private theorem aux_le_lem_3776 (A : AuxStruct6) (ℓ : Nat.Primes) (U : A.M.Sub Unit) : A.B.aux_sym_2528 ℓ U ≤ (A.aux_sym_68 ℓ).T.o := by
  rw [← aux_lem_20381 A ℓ]
  exact (A.B.aux_sym_2528 ℓ).mono le_top

private theorem aux_le_lem_8028 (A : AuxStruct6) (ℓ : Nat.Primes) (c : A.AuxStruct4) :
    A.B.op ℓ (aux_decl_414 c) (A.aux_sym_68 ℓ).T.o ≤ (A.aux_sym_68 ℓ).T.o := by
  rw [← aux_lem_20381 A ℓ]
  exact aux_le_lem_3428 A ℓ c ⊤

private theorem aux_eq_lem_6807 (A : AuxStruct6) (ℓ : Nat.Primes) (m : ℕ) (hm : ¬ (ℓ : ℕ) ∣ m) (U : A.M.Sub Unit) :
    A.B.op ℓ (aux_decl_414 (m : A.AuxStruct4)) (A.B.aux_sym_2528 ℓ U) = A.B.aux_sym_2528 ℓ U := by
  have e : aux_decl_414 (m : A.AuxStruct4) = aux_sym_9362 A.AuxStruct4 ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.natCast_apply]
  have hC : A.B.aux_sym_2528 ℓ U ∈ (A.aux_sym_68 ℓ).T.C Unit := (A.B.fld_288 ℓ U).1.1
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by rw [Int.natCast_eq_zero.1 h]; exact dvd_zero _)
  have aux_sym_6589 : padicValInt ℓ (m : ℤ) = 0 := by
    refine padicValInt.eq_zero_of_not_dvd ?_
    exact_mod_cast hm
  rw [e, A.B.matrix_fld_17, A.B.aux_sym_3447 ℓ _ hC _ hm0, aux_sym_6589, Nat.cast_zero]
  exact aux_sym_223.aux_eq_lem_845 hC

private theorem aux_le_lem_5362 (A : AuxStruct6) (ℓ : Nat.Primes) (c : A.AuxStruct4) {S : (A.aux_sym_68 ℓ).T.toAuxStruct26.Sub Unit}
    (h : S ≤ (A.aux_sym_68 ℓ).T.o) : A.B.op ℓ (aux_decl_414 c) S ≤ A.B.op ℓ (aux_decl_414 c) (A.aux_sym_68 ℓ).T.o :=
  le_of_matrix_lem_63 A ℓ _ h

private theorem aux_le_lem_8957 (A : AuxStruct6) (ℓ : Nat.Primes) (α β : A.AuxStruct4) (hαβ : auxDef_10032 ℓ α β)
    (Y Z : (A.aux_sym_68 ℓ).T.toAuxStruct26.Sub Unit) (hY : A.B.op ℓ (aux_decl_414 α) (A.aux_sym_68 ℓ).T.o ≤ Y)
    (aux_sym_5944 : A.B.op ℓ (aux_decl_414 β) (A.aux_sym_68 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    A.B.aux_sym_2528 ℓ U ≤ (A.B.aux_sym_2528 ℓ U ⊓ Y) ⊔ (A.B.aux_sym_2528 ℓ U ⊓ Z) := by
  obtain ⟨x, y, m, hm, hxy⟩ := hαβ
  have part : ∀ (c d : A.AuxStruct4) (W : (A.aux_sym_68 ℓ).T.toAuxStruct26.Sub Unit), A.B.op ℓ (aux_decl_414 c) (A.aux_sym_68 ℓ).T.o ≤ W →
      A.B.op ℓ (aux_decl_414 (d * c)) (A.B.aux_sym_2528 ℓ U) ≤ A.B.aux_sym_2528 ℓ U ⊓ W := by
    intro c d W hW
    refine le_inf (aux_le_lem_3428 A ℓ _ U) ?_
    rw [mul_comm, aux_lem_31078, A.B.op_mul]
    exact (aux_le_lem_5362 A ℓ c ((aux_le_lem_3428 A ℓ d U).trans (aux_le_lem_3776 A ℓ U))).trans hW
  calc A.B.aux_sym_2528 ℓ U = A.B.op ℓ (aux_decl_414 (m : A.AuxStruct4)) (A.B.aux_sym_2528 ℓ U) := (aux_eq_lem_6807 A ℓ m hm U).symm
    _ = A.B.op ℓ (aux_decl_414 (x * α) + aux_decl_414 (y * β)) (A.B.aux_sym_2528 ℓ U) := by rw [← aux_lem_26658, hxy]
    _ ≤ _ := (A.B.op_add ℓ _ _ _).trans (sup_le_sup (part α x Y hY) (part β y Z aux_sym_5944))

private theorem aux_lem_21950 (A : AuxStruct6) (ℓ : Nat.Primes) (α β : A.AuxStruct4) (hαβ : auxDef_10032 ℓ α β)
    (Y Z : (A.aux_sym_68 ℓ).T.toAuxStruct26.Sub Unit) (hY : A.B.op ℓ (aux_decl_414 α) (A.aux_sym_68 ℓ).T.o ≤ Y)
    (aux_sym_5944 : A.B.op ℓ (aux_decl_414 β) (A.aux_sym_68 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ U) Y + (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ U) Z =
      (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ U) (Y ⊓ Z) := by
  have aux_sym_4634 := (A.aux_sym_68 ℓ).T.aux_eq_lem_11512 (A := A.B.aux_sym_2528 ℓ U) (B := A.B.aux_sym_2528 ℓ U) (a := A.B.aux_sym_2528 ℓ U ⊓ Y)
    (b := A.B.aux_sym_2528 ℓ U ⊓ Z) inf_le_left inf_le_left
  rw [(A.aux_sym_68 ℓ).T.fld_2898, (A.aux_sym_68 ℓ).T.fld_2898, sup_idem, inf_idem,
    (A.aux_sym_68 ℓ).T.aux_sym_7315 (aux_le_lem_8957 A ℓ α β hαβ Y Z hY aux_sym_5944 U), zero_add] at aux_sym_4634
  rw [aux_sym_4634, ← (A.aux_sym_68 ℓ).T.fld_2898 (A.B.aux_sym_2528 ℓ U) (Y ⊓ Z)]
  congr 1
  rw [inf_inf_inf_comm, inf_idem]

private theorem aux_lem_8452 {R : Type} [CommRing R] (ℓ : Nat.Primes) {a b c : R} (hb : auxDef_10032 ℓ a b)
    (hc : auxDef_10032 ℓ a c) : auxDef_10032 ℓ a (b * c) := by
  obtain ⟨x, y, m, hm, h⟩ := hb
  obtain ⟨x', y', m', hm', h'⟩ := hc
  refine ⟨x * x' * a + x * y' * c + y * b * x', y * y', m * m', fun hd => ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul ℓ.2).1 hd with hd | hd
    exacts [hm hd, hm' hd]
  · push_cast
    rw [← h, ← h']
    ring

private theorem aux_lem_27280 {R : Type} [CommRing R] (ℓ : Nat.Primes) (a : R) : auxDef_10032 ℓ a 1 :=
  ⟨0, 1, 1, ℓ.2.one_lt.ne' ∘ Nat.eq_one_of_dvd_one, by simp⟩

theorem aux_lem_1336 : matrixSumDef_8 := by
  intro A ℓ k a Y X U aux_sym_8282 hY
  classical
  have main : ∀ s : Finset (Fin k), ∑ v ∈ s, (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ U) (Y v) =
      (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ U) (s.inf Y) ∧ A.B.op ℓ (aux_decl_414 (∏ v ∈ s, a v)) (A.aux_sym_68 ℓ).T.o ≤ s.inf Y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp [(A.aux_sym_68 ℓ).T.aux_sym_7315 le_top], le_top⟩
    | insert v s aux_sym_6589 ih =>
      have hcop : auxDef_10032 ℓ (a v) (∏ w ∈ s, a w) :=
        Finset.prod_induction _ _ (fun _ _ => aux_lem_8452 ℓ) (aux_lem_27280 ℓ _)
          fun w hw => aux_sym_8282 (fun e => aux_sym_6589 (e ▸ hw))
      rw [Finset.sum_insert aux_sym_6589, Finset.inf_insert, Finset.prod_insert aux_sym_6589, ih.1]
      refine ⟨aux_lem_21950 A ℓ _ _ hcop _ _ (hY v).1 ih.2 U, le_inf ?_ ?_⟩
      · rw [aux_lem_31078, A.B.op_mul]
        exact (le_of_matrix_lem_63 A ℓ _ (aux_le_lem_8028 A ℓ _)).trans (hY v).1
      · rw [mul_comm, aux_lem_31078, A.B.op_mul]
        exact (le_of_matrix_lem_63 A ℓ _ (aux_le_lem_8028 A ℓ _)).trans ih.2
  rw [(main Finset.univ).1]
  exact (A.aux_sym_68 ℓ).T.aux_le_lem_9646 _ (Finset.le_inf fun v _ => (hY v).2)

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
