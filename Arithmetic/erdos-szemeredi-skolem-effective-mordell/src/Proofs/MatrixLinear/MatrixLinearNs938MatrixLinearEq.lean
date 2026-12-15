module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticNs3730
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMvpolyPolyAbs
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrix76

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs938
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

variable {R : Type} [CommRing R] (M : CoreArithmeticNs3730.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_linear_eq_zero_lem_1078 (A : M.toCoreArithmeticNs170.Sub ι) : M.rel A A = 0 := M.convex_measure_eq_zero_lem_766 le_rfl

theorem matrix_linear_eq_lem_12718 (A B : M.toCoreArithmeticNs170.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa only [Sub.matrix_eq_lem, matrix_eq_lem_2506] using M.rel_map 1 A B

theorem matrix_linear_le_lem_34 {A B B' : M.toCoreArithmeticNs170.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.prop_fld_2318, h, M.prop_fld_2318]

theorem convex_measure_le_lem_2076 {A A' : M.toCoreArithmeticNs170.Sub ι} (h : A ≤ A') (B : M.toCoreArithmeticNs170.Sub ι) : M.rel A B ≤ M.rel A' B :=
  calc M.rel A B = M.rel A (A' ⊓ B) := matrix_linear_le_lem_34 M (by rw [← inf_assoc, inf_eq_left.2 h])
    _ = M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := (matrix_linear_eq_lem_12718 M _ _).symm
    _ ≤ M.rel A' (A ⊔ A' ⊓ B) + M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := le_add_self
    _ = M.rel A' (A' ⊓ B) := (M.rel_add le_sup_right (sup_le h inf_le_left)).symm
    _ = M.rel A' B := M.prop_fld_2318 _ _

theorem convex_measure_le_lem_3936 (A : M.toCoreArithmeticNs170.Sub ι) {B B' : M.toCoreArithmeticNs170.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  rw [← M.prop_fld_2318 A B, ← M.prop_fld_2318 A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem core_arithmetic_le_lem_42 {A A' B B' : M.toCoreArithmeticNs170.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (convex_measure_le_lem_2076 M hA B).trans (convex_measure_le_lem_3936 M A' hB)

theorem convex_measure_le_lem_2974 (A B C : M.toCoreArithmeticNs170.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C :=
  calc M.rel A C ≤ M.rel A (A ⊓ B ⊓ C) := convex_measure_le_lem_3936 M A inf_le_right
    _ = M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ B ⊓ C) := M.rel_add inf_le_left inf_le_left
    _ = M.rel A B + M.rel (A ⊓ B) C := by rw [M.prop_fld_2318, M.prop_fld_2318]
    _ ≤ M.rel A B + M.rel B C := add_le_add le_rfl (convex_measure_le_lem_2076 M inf_le_right C)

theorem convex_measure_le_lem_3536 (A B C : M.toCoreArithmeticNs170.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B :=
  (matrix_linear_le_lem_34 M (B' := B) (by rw [← inf_inf_distrib_right, inf_right_comm])).trans_le (convex_measure_le_lem_2076 M inf_le_left B)

theorem convex_measure_le_lem_2880 (A B C : M.toCoreArithmeticNs170.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B :=
  (convex_measure_le_lem_2076 M (sup_le_sup_left le_sup_right A) _).trans
    ((matrix_linear_eq_lem_12718 M A (B ⊔ C)).trans_le (convex_measure_le_lem_3936 M A le_sup_left))

theorem core_arithmetic_le_lem_1324 (A A' B B' : M.toCoreArithmeticNs170.Sub ι) : M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (convex_measure_le_lem_2974 M _ (A' ⊔ B) _).trans (add_le_add (convex_measure_le_lem_2880 M _ _ _) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact convex_measure_le_lem_2880 M _ _ _

theorem core_arithmetic_le_lem_6790 (A A' B B' : M.toCoreArithmeticNs170.Sub ι) : M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (convex_measure_le_lem_2974 M _ (A' ⊓ B) _).trans (add_le_add (convex_measure_le_lem_3536 M _ _ _) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact convex_measure_le_lem_3536 M _ _ _

theorem matrix_linear_eq_of_matrix_lem_10 (t : Matrix κ ι R) (A : M.toCoreArithmeticNs170.Sub ι) (B : M.toCoreArithmeticNs170.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.tensorLiouvilleDef_10 t) := by rw [← M.rel_map, matrix_linear_eq_lem_12718]

theorem convex_measure_le_of_mono_lem (t : Matrix κ ι R) (A B : M.toCoreArithmeticNs170.Sub ι) : M.rel (A.map t) (B.map t) ≤ M.rel A B :=
  (matrix_linear_eq_of_matrix_lem_10 M t A _).trans_le (convex_measure_le_lem_3936 M A (matrix_le_lem_10 t B))

theorem matrix_linear_le_of_matrix_lem_42 (t : Matrix κ ι R) (A B : M.toCoreArithmeticNs170.Sub κ) : M.rel (A.tensorLiouvilleDef_10 t) (B.tensorLiouvilleDef_10 t) ≤ M.rel A B :=
  (matrix_linear_eq_of_matrix_lem_10 M t _ B).ge.trans (convex_measure_le_lem_2076 M (matrix_le_lem_4 t A) B)

theorem matrix_linear_eq_lem_7940 (e : κ ≃ ι) (A B : M.toCoreArithmeticNs170.Sub κ) :
    M.rel (A.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e)) (B.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e)) = M.rel A B := by
  have top : (⊤ : M.toCoreArithmeticNs170.Sub ι).map (IsCoreArithmeticExistsPred526 R e) = ⊤ :=
    top_unique fun y _ => matrix_linear_iff_lem_948.2 ⟨y ∘ e.symm, trivial, funext fun k => by simp⟩
  rw [← matrix_linear_eq_of_matrix_lem_10, matrix_linear_eq_lem_28, top, top_inf_eq]

theorem matrix_eq_lem_1616 {J : Type} [Fintype J] {N : CoreArithmeticNs170.{u} R} (C : J → N.Sub ι) (j : J) :
    (Sub.coreArithmeticDef_34 C).map (IsCoreArithmeticExistsPred526 R fun i => (i, j)) = C j := by
  classical
  refine Sub.ext fun y => matrix_linear_iff_lem_948.trans ⟨fun ⟨x, hx, e⟩ => e ▸ matrix_linear_iff_lem_6.1 hx j, fun hy => ?_⟩
  refine ⟨fun p => if p.2 = j then y p.1 else 0, matrix_linear_iff_lem_6.2 fun j' => ?_, funext fun i => by simp⟩
  by_cases h : j' = j
  · simpa [h] using hy
  · simp only [h, ite_false]
    exact (C j').1.zero_mem

theorem matrix_linear_iff_lem_820 {J : Type} [Fintype J] [DecidableEq J] {N : CoreArithmeticNs170.{u} R} {A B : J → N.Sub ι} {s : Finset J}
    {x} : x ∈ (Sub.coreArithmeticDef_34 fun j => if j ∈ s then A j ⊓ B j else A j).1 ↔
      x ∈ (Sub.coreArithmeticDef_34 A).1 ∧ ∀ j ∈ s, (fun i => x (i, j)) ∈ (B j).1 := by
  rw [matrix_linear_iff_lem_6, matrix_linear_iff_lem_6, ← forall_and]
  refine forall_congr' fun j => ?_
  by_cases h : j ∈ s <;> simp [h]

theorem sum_mem_lem_630 {J : Type} [Fintype J] [DecidableEq J] (A B : J → M.toCoreArithmeticNs170.Sub ι) (s : Finset J) :
    M.rel (Sub.coreArithmeticDef_34 A) (Sub.coreArithmeticDef_34 fun j => if j ∈ s then A j ⊓ B j else A j) = ∑ j ∈ s, M.rel (A j) (B j) := by
  induction s using Finset.induction_on with
  | empty => simpa using matrix_linear_eq_zero_lem_1078 M _
  | insert j s hj ih =>
    have cut : (Sub.coreArithmeticDef_34 fun k => if k ∈ insert j s then A k ⊓ B k else A k) =
        (Sub.coreArithmeticDef_34 fun k => if k ∈ s then A k ⊓ B k else A k) ⊓ (B j).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R fun i => (i, j)) :=
      Sub.ext fun x => by
        rw [matrix_linear_iff_lem_16, matrix_linear_iff_lem_820, matrix_linear_iff_lem_820, Finset.forall_mem_insert, matrix_linear_iff_lem_450]
        exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
    have le : (Sub.coreArithmeticDef_34 fun k => if k ∈ s then A k ⊓ B k else A k) ≤ Sub.coreArithmeticDef_34 A :=
      fun x hx => (matrix_linear_iff_lem_820.1 hx).1
    rw [cut, M.rel_add inf_le_left le, ih, M.prop_fld_2318, ← matrix_linear_eq_of_matrix_lem_10, matrix_eq_lem_1616, Finset.sum_insert hj, add_comm]
    simp [hj]

theorem sum_eq_lem_2270 {J : Type} [Fintype J] (A B : J → M.toCoreArithmeticNs170.Sub ι) :
    M.rel (Sub.coreArithmeticDef_34 A) (Sub.coreArithmeticDef_34 B) = ∑ j, M.rel (A j) (B j) := by
  classical
  rw [← sum_mem_lem_630, ← M.prop_fld_2318, ← submodule_eq_lem_58]
  simp

theorem card_eq_lem_262 (A B : M.toCoreArithmeticNs170.Sub κ) : M.rel (A.polynomial_rings_eq_lem_4394 ι) (B.polynomial_rings_eq_lem_4394 ι) = Fintype.card ι * M.rel A B := by
  refine (matrix_linear_eq_lem_7940 M (Equiv.prodComm κ ι) _ _).trans ?_
  rw [sum_eq_lem_2270, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem card_eq_lem_356 (ι : Type) [Fintype ι] (U V : M.toCoreArithmeticNs170.Sub Unit) :
    M.rel (U.pow ι) (V.pow ι) = Fintype.card ι * M.rel U V := by
  have pow : ∀ X : M.toCoreArithmeticNs170.Sub Unit, X.pow ι = (Sub.coreArithmeticDef_34 fun _ : ι => X).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R (Equiv.uniqueProd ι Unit)) :=
    fun X => Sub.ext fun x => by rw [submodule_iff_lem_6, matrix_linear_iff_lem_450, matrix_linear_iff_lem_6]; rfl
  rw [pow, pow, matrix_linear_eq_lem_7940, sum_eq_lem_2270, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem matrix_linear_eq_lem_8976 (A : M.toCoreArithmeticNs170.Sub ι) (B : M.toCoreArithmeticNs170.Sub κ) : M.rel (A.convex_measure_eq_lem_4092 B) ⊥ = M.rel A ⊥ + M.rel B ⊥ := by
  have left : (A.convex_measure_eq_lem_4092 B).map (IsCoreArithmeticExistsPred526 R Sum.inl) = A := Sub.ext fun y => matrix_linear_iff_lem_948.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ hx.1, fun hy => ⟨Sum.elim y 0, ⟨hy, B.1.zero_mem⟩, rfl⟩⟩
  have right : ((⊥ : M.toCoreArithmeticNs170.Sub ι).convex_measure_eq_lem_4092 B).map (IsCoreArithmeticExistsPred526 R Sum.inr) = B := Sub.ext fun y => matrix_linear_iff_lem_948.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ⟨Sum.elim 0 y, ⟨(⊥ : M.toCoreArithmeticNs170.Sub ι).1.zero_mem, hy⟩, rfl⟩⟩
  have h₁ : M.rel (A.convex_measure_eq_lem_4092 B) ((⊥ : M.toCoreArithmeticNs170.Sub ι).convex_measure_eq_lem_4092 B) = M.rel A ⊥ := by
    conv_rhs => rw [← left, matrix_linear_eq_of_matrix_lem_10]
    refine matrix_linear_le_lem_34 M ?_
    simp only [matrix_linear_eq_lem_10700]
    ac_rfl
  have h₂ : M.rel ((⊥ : M.toCoreArithmeticNs170.Sub ι).convex_measure_eq_lem_4092 B) ⊥ = M.rel B ⊥ := by
    conv_rhs => rw [← right, matrix_linear_eq_of_matrix_lem_10]
    refine matrix_linear_le_lem_34 M ?_
    rw [← abs_eq_zero_lem_34, matrix_linear_eq_lem_5138]
    simp only [matrix_linear_eq_lem_10700, inf_idem, matrix_eq_lem_32, inf_assoc]
  rw [M.rel_add bot_le (matrix_linear_le_lem_498 bot_le le_rfl), h₁, h₂]

theorem matrix_linear_eq_lem_4562 {g : (ι → M.W) →ₗ[R] (κ → M.W)} {Γ : M.toCoreArithmeticNs170.Sub (ι ⊕ κ)}
    (hΓ : ∀ x, x ∈ Γ.1 ↔ (fun k => x (.inr k)) = g fun i => x (.inl i)) {A B' : M.toCoreArithmeticNs170.Sub ι}
    {A' B : M.toCoreArithmeticNs170.Sub κ} (hA : A'.1 = A.1.map g) (hB : B'.1 = B.1.comap g) : M.rel A' B = M.rel A B' := by
  let G := Γ ⊓ A.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inl)
  have hG : ∀ x, x ∈ G.1 ↔ (x ∘ .inr = g (x ∘ .inl)) ∧ x ∘ .inl ∈ A.1 := fun x => and_congr (hΓ x) matrix_linear_iff_lem_450
  have left : G.map (IsCoreArithmeticExistsPred526 R Sum.inl) = A := Sub.ext fun y => matrix_linear_iff_lem_948.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ ((hG x).1 hx).2, fun hy => ⟨Sum.elim y (g y), (hG _).2 ⟨rfl, hy⟩, rfl⟩⟩
  have right : G.map (IsCoreArithmeticExistsPred526 R Sum.inr) = A' := Sub.ext fun y => by
    rw [matrix_linear_iff_lem_948, hA]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨_, ((hG x).1 hx).2, ((hG x).1 hx).1.symm.trans e⟩,
      fun ⟨z, hz, e⟩ => ⟨Sum.elim z y, (hG _).2 ⟨e.symm, hz⟩, rfl⟩⟩
  rw [← left, ← right, matrix_linear_eq_of_matrix_lem_10, matrix_linear_eq_of_matrix_lem_10]
  refine matrix_linear_le_lem_34 M (Sub.ext fun x => and_congr_right fun hx => ?_)
  refine matrix_linear_iff_lem_450.trans (Iff.trans ?_ matrix_linear_iff_lem_450.symm)
  rw [hB, ((hG x).1 hx).1, Submodule.mem_comap]

theorem matrix_linear_eq_of_matrix_lem_1278 (t : Matrix κ ι M.toCoreArithmeticNs170.matrixLinearDef_1282) (A : M.toCoreArithmeticNs170.Sub ι) (B : M.toCoreArithmeticNs170.Sub κ) :
    M.rel (A.matrixMatrixDef_174 t) B = M.rel A (B.matrixDef_742 t) := by
  obtain ⟨Γ, hΓ, mem⟩ := matrix_linear_iff_of_matrix_lem_16 t
  exact matrix_linear_eq_lem_4562 M (Γ := ⟨Γ, hΓ⟩) mem rfl rfl

theorem matrix_linear_eq_lem_8058 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (A B : M.toCoreArithmeticNs170.Sub ι) :
    M.rel (A.matrixLinearDef_58 f) B = M.rel A (B.IsMatrixLinearIffPred130 f) := by
  classical
  obtain ⟨Γ, hΓ, mem⟩ := matrix_linear_iff_of_matrix_lem_16 (Matrix.diagonal fun _ : ι => f)
  have diag : matrixSumMatrixDef_36 (Matrix.diagonal fun _ : ι => f) = LinearMap.compLeft f.1 ι :=
    LinearMap.ext fun x => funext fun k => by
      rw [matrix_sum_iff_lem_4, Finset.sum_eq_single k (fun i _ h => by simp [Matrix.diagonal_apply_ne' _ h]) (by simp)]
      simp
  rw [diag] at mem
  exact matrix_linear_eq_lem_4562 M (Γ := ⟨Γ, hΓ⟩) mem rfl rfl

end PlacedTensorLiouville.MatrixLinearNs938
