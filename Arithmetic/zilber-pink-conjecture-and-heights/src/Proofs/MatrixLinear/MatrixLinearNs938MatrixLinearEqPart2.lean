module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticNs3730Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMvpolyPolyAbsPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76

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
  have h := M.rel_map (1 : Matrix ι ι R) A B
  rwa [Sub.matrix_eq_lem, Sub.matrix_eq_lem_2506] at h

theorem matrix_linear_le_lem_34 {A B B' : M.toCoreArithmeticNs170.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.prop_fld_2318 A B, h, M.prop_fld_2318]

theorem convex_measure_le_lem_2076 {A A' : M.toCoreArithmeticNs170.Sub ι} (h : A ≤ A') (B : M.toCoreArithmeticNs170.Sub ι) :
    M.rel A B ≤ M.rel A' B := by
  rw [← matrix_linear_eq_lem_12718 M A B, ← matrix_linear_eq_lem_12718 M A' B, M.rel_add le_sup_right (sup_le_sup_right h B)]
  exact le_add_self

theorem convex_measure_le_lem_3936 (A : M.toCoreArithmeticNs170.Sub ι) {B B' : M.toCoreArithmeticNs170.Sub ι} (h : B ≤ B') :
    M.rel A B' ≤ M.rel A B := by
  rw [← M.prop_fld_2318 A B, ← M.prop_fld_2318 A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem core_arithmetic_le_lem_42 {A A' B B' : M.toCoreArithmeticNs170.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) :
    M.rel A B ≤ M.rel A' B' :=
  (convex_measure_le_lem_2076 M hA B).trans (convex_measure_le_lem_3936 M A' hB)

theorem convex_measure_le_lem_2974 (A B C : M.toCoreArithmeticNs170.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C := by
  calc M.rel A C ≤ M.rel A (A ⊓ B ⊓ C) := convex_measure_le_lem_3936 M A inf_le_right
    _ = M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ B ⊓ C) := M.rel_add inf_le_left inf_le_left
    _ = M.rel A B + M.rel (A ⊓ B) C := by rw [M.prop_fld_2318, M.prop_fld_2318]
    _ ≤ M.rel A B + M.rel B C := add_le_add le_rfl (convex_measure_le_lem_2076 M inf_le_right C)

theorem convex_measure_le_lem_3536 (A B C : M.toCoreArithmeticNs170.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := by
  rw [matrix_linear_le_lem_34 M (by rw [← inf_inf_distrib_right, inf_right_comm] : A ⊓ C ⊓ (B ⊓ C) = A ⊓ C ⊓ B)]
  exact convex_measure_le_lem_2076 M inf_le_left B

theorem convex_measure_le_lem_2880 (A B C : M.toCoreArithmeticNs170.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B := by
  calc _ ≤ M.rel (A ⊔ (B ⊔ C)) (B ⊔ C) := convex_measure_le_lem_2076 M (sup_le_sup_left le_sup_right A) _
    _ = M.rel A (B ⊔ C) := matrix_linear_eq_lem_12718 M _ _
    _ ≤ M.rel A B := convex_measure_le_lem_3936 M A le_sup_left

theorem core_arithmetic_le_lem_1324 (A A' B B' : M.toCoreArithmeticNs170.Sub ι) :
    M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (convex_measure_le_lem_2974 M _ (A' ⊔ B) _).trans (add_le_add (convex_measure_le_lem_2880 M A A' B) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact convex_measure_le_lem_2880 M B B' A'

theorem core_arithmetic_le_lem_6790 (A A' B B' : M.toCoreArithmeticNs170.Sub ι) :
    M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (convex_measure_le_lem_2974 M _ (A' ⊓ B) _).trans (add_le_add (convex_measure_le_lem_3536 M A A' B) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact convex_measure_le_lem_3536 M B B' A'

theorem matrix_linear_eq_of_matrix_lem_10 (t : Matrix κ ι R) (A : M.toCoreArithmeticNs170.Sub ι) (B : M.toCoreArithmeticNs170.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.tensorLiouvilleDef_10 t) :=
  (matrix_linear_eq_lem_12718 M _ _).symm.trans (M.rel_map t A B)

theorem convex_measure_le_of_mono_lem (t : Matrix κ ι R) (A B : M.toCoreArithmeticNs170.Sub ι) :
    M.rel (A.map t) (B.map t) ≤ M.rel A B := by
  rw [matrix_linear_eq_of_matrix_lem_10]
  exact convex_measure_le_lem_3936 M A (Sub.matrix_le_lem_10 t B)

theorem matrix_linear_le_of_matrix_lem_42 (t : Matrix κ ι R) (A B : M.toCoreArithmeticNs170.Sub κ) :
    M.rel (A.tensorLiouvilleDef_10 t) (B.tensorLiouvilleDef_10 t) ≤ M.rel A B := by
  rw [← matrix_linear_eq_of_matrix_lem_10]
  exact convex_measure_le_lem_2076 M (Sub.matrix_le_lem_4 t A) B

theorem matrix_linear_eq_lem_7940 (e : κ ≃ ι) (A B : M.toCoreArithmeticNs170.Sub κ) :
    M.rel (A.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e)) (B.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e)) = M.rel A B := by
  have key : ∀ C : M.toCoreArithmeticNs170.Sub κ, (C.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e)).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e.symm) = C := fun C => by
    ext x
    rw [Sub.matrix_linear_iff_lem_450, Sub.matrix_linear_iff_lem_450, Function.comp_assoc, e.symm_comp_self,
      Function.comp_id]
  refine le_antisymm (matrix_linear_le_of_matrix_lem_42 M _ A B) ?_
  have h := matrix_linear_le_of_matrix_lem_42 M (IsCoreArithmeticExistsPred526 R e.symm) (A.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e)) (B.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e))
  rwa [key, key] at h

theorem matrix_eq_lem_1616 {J : Type} [Fintype J] {N : CoreArithmeticNs170.{u} R} (C : J → N.Sub ι) (j : J) :
    (Sub.coreArithmeticDef_34 C).map (IsCoreArithmeticExistsPred526 R fun i => (i, j)) = C j := by
  classical
  ext y
  rw [Sub.matrix_linear_iff_lem_948]
  refine ⟨fun ⟨x, hx, e⟩ => e ▸ Sub.matrix_linear_iff_lem_6.1 hx j, fun hy => ⟨fun p => if p.2 = j then y p.1 else 0,
    Sub.matrix_linear_iff_lem_6.2 fun j' => ?_, by ext; simp⟩⟩
  by_cases h : j' = j
  · subst h
    simpa using hy
  · simp only [h, ↓reduceIte]
    exact (C j').1.zero_mem

theorem matrix_linear_iff_lem_820 {J : Type} [Fintype J] [DecidableEq J] {N : CoreArithmeticNs170.{u} R}
    {A B : J → N.Sub ι} {s : Finset J} {x} :
    x ∈ (Sub.coreArithmeticDef_34 fun j => if j ∈ s then A j ⊓ B j else A j).1 ↔
      x ∈ (Sub.coreArithmeticDef_34 A).1 ∧ ∀ j ∈ s, (fun i => x (i, j)) ∈ (B j).1 := by
  simp only [Sub.matrix_linear_iff_lem_6, ← forall_and]
  refine forall_congr' fun j => ?_
  split_ifs with hs <;> simp [hs]

theorem sum_mem_lem_630 {J : Type} [Fintype J] [DecidableEq J] (A B : J → M.toCoreArithmeticNs170.Sub ι)
    (s : Finset J) :
    M.rel (Sub.coreArithmeticDef_34 A) (Sub.coreArithmeticDef_34 fun j => if j ∈ s then A j ⊓ B j else A j) =
      ∑ j ∈ s, M.rel (A j) (B j) := by
  induction s using Finset.induction_on with
  | empty => simp [matrix_linear_eq_zero_lem_1078]
  | @insert a s ha ih =>
    set P : M.toCoreArithmeticNs170.Sub (ι × J) := Sub.coreArithmeticDef_34 fun j => if j ∈ s then A j ⊓ B j else A j with hP
    have h_eq_hyp_4572 : (Sub.coreArithmeticDef_34 fun j => if j ∈ insert a s then A j ⊓ B j else A j) =
        P ⊓ (B a).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R fun i => (i, a)) := by
      ext x
      rw [hP]
      simp only [Sub.matrix_linear_iff_lem_16, matrix_linear_iff_lem_820, Sub.matrix_linear_iff_lem_450, Finset.forall_mem_insert,
        Function.comp_def]
      tauto
    have h_step_hyp_15192 : P ≤ Sub.coreArithmeticDef_34 A := Sub.matrix_linear_le_lem_38 fun j => by split_ifs <;> simp
    have mvpoly_poly_coeff_eq_lem_106 : P.map (IsCoreArithmeticExistsPred526 R fun i => (i, a)) = A a := by
      rw [hP, matrix_eq_lem_1616]
      simp [ha]
    rw [Finset.sum_insert ha, h_eq_hyp_4572, M.rel_add inf_le_left h_step_hyp_15192, ih, M.prop_fld_2318, ← matrix_linear_eq_of_matrix_lem_10, mvpoly_poly_coeff_eq_lem_106,
      add_comm]

theorem sum_eq_lem_2270 {J : Type} [Fintype J] (A B : J → M.toCoreArithmeticNs170.Sub ι) :
    M.rel (Sub.coreArithmeticDef_34 A) (Sub.coreArithmeticDef_34 B) = ∑ j, M.rel (A j) (B j) := by
  classical
  simpa [Sub.submodule_eq_lem_58, M.prop_fld_2318] using sum_mem_lem_630 M A B Finset.univ

theorem card_eq_lem_262 (A B : M.toCoreArithmeticNs170.Sub κ) :
    M.rel (A.polynomial_rings_eq_lem_4394 ι) (B.polynomial_rings_eq_lem_4394 ι) = Fintype.card ι * M.rel A B := by
  refine (matrix_linear_eq_lem_7940 M (Equiv.prodComm κ ι) _ _).trans ((sum_eq_lem_2270 M _ _).trans ?_)
  simp

theorem card_eq_lem_356 (ι : Type) [Fintype ι] (U V : M.toCoreArithmeticNs170.Sub Unit) :
    M.rel (U.pow ι) (V.pow ι) = Fintype.card ι * M.rel U V := by
  have hp : ∀ X : M.toCoreArithmeticNs170.Sub Unit,
      X.pow ι = (Sub.coreArithmeticDef_34 fun _ : ι => X).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R (Equiv.punitProd ι)) := fun X => by
    ext x
    simp [Sub.matrix_linear_iff_lem_6, Sub.submodule_iff_lem_6]
  rw [hp, hp, matrix_linear_eq_lem_7940, sum_eq_lem_2270]
  simp

private theorem matrix_linear_eq_lem_4140 {N : CoreArithmeticNs170.{u} R} (A : N.Sub ι) (B : N.Sub κ) :
    (A.convex_measure_eq_lem_4092 B).map (IsCoreArithmeticExistsPred526 R (Sum.inl : ι → ι ⊕ κ)) = A := by
  ext y
  rw [Sub.matrix_linear_iff_lem_948]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ (Sub.matrix_linear_iff_lem_678.1 hx).1,
    fun hy => ⟨Sum.elim y 0, Sub.matrix_linear_iff_lem_678.2 ⟨hy, B.1.zero_mem⟩, rfl⟩⟩

private theorem matrix_linear_eq_lem_518 {N : CoreArithmeticNs170.{u} R} (A : N.Sub ι) (B : N.Sub κ) :
    (A.convex_measure_eq_lem_4092 B).map (IsCoreArithmeticExistsPred526 R (Sum.inr : κ → ι ⊕ κ)) = B := by
  ext y
  rw [Sub.matrix_linear_iff_lem_948]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ (Sub.matrix_linear_iff_lem_678.1 hx).2,
    fun hy => ⟨Sum.elim 0 y, Sub.matrix_linear_iff_lem_678.2 ⟨A.1.zero_mem, hy⟩, rfl⟩⟩

private theorem matrix_linear_eq_lem_3132 {N : CoreArithmeticNs170.{u} R} :
    (⊥ : N.Sub ι).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R (Sum.inl : ι → ι ⊕ κ)) = (⊥ : N.Sub ι).convex_measure_eq_lem_4092 (⊤ : N.Sub κ) := by
  rw [Sub.matrix_linear_eq_lem_10700, Sub.matrix_mem_lem, inf_top_eq]

private theorem matrix_linear_eq_lem_9802 {N : CoreArithmeticNs170.{u} R} :
    (⊥ : N.Sub κ).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R (Sum.inr : κ → ι ⊕ κ)) = (⊤ : N.Sub ι).convex_measure_eq_lem_4092 (⊥ : N.Sub κ) := by
  rw [Sub.matrix_linear_eq_lem_10700, Sub.matrix_mem_lem, top_inf_eq]

theorem matrix_linear_eq_lem_8976 (A : M.toCoreArithmeticNs170.Sub ι) (B : M.toCoreArithmeticNs170.Sub κ) :
    M.rel (A.convex_measure_eq_lem_4092 B) ⊥ = M.rel A ⊥ + M.rel B ⊥ := by
  have h1 : M.rel (A.convex_measure_eq_lem_4092 B) ((⊥ : M.toCoreArithmeticNs170.Sub ι).convex_measure_eq_lem_4092 B) = M.rel A ⊥ := by
    rw [matrix_linear_le_lem_34 M (B' := (⊥ : M.toCoreArithmeticNs170.Sub ι).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inl))
      (by rw [matrix_linear_eq_lem_3132, Sub.matrix_linear_eq_lem_5138, Sub.matrix_linear_eq_lem_5138]; simp), ← matrix_linear_eq_of_matrix_lem_10, matrix_linear_eq_lem_4140]
  have h2 : M.rel ((⊥ : M.toCoreArithmeticNs170.Sub ι).convex_measure_eq_lem_4092 B) ⊥ = M.rel B ⊥ := by
    rw [matrix_linear_le_lem_34 M (B' := (⊥ : M.toCoreArithmeticNs170.Sub κ).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inr))
      (by rw [matrix_linear_eq_lem_9802, Sub.matrix_linear_eq_lem_5138]; simp), ← matrix_linear_eq_of_matrix_lem_10, matrix_linear_eq_lem_518]
  rw [M.rel_add bot_le (Sub.matrix_linear_le_lem_498 bot_le le_rfl), h1, h2]

theorem matrix_linear_eq_lem_4562 {g : (ι → M.W) →ₗ[R] (κ → M.W)} {Γ : M.toCoreArithmeticNs170.Sub (ι ⊕ κ)}
    (hΓ : ∀ x, x ∈ Γ.1 ↔ (fun k => x (.inr k)) = g fun i => x (.inl i))
    {A B' : M.toCoreArithmeticNs170.Sub ι} {A' B : M.toCoreArithmeticNs170.Sub κ} (hA : A'.1 = A.1.map g)
    (hB : B'.1 = B.1.comap g) : M.rel A' B = M.rel A B' := by
  obtain ⟨G, hG⟩ : ∃ G : M.toCoreArithmeticNs170.Sub (ι ⊕ κ),
      G = Γ ⊓ A.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R (Sum.inl : ι → ι ⊕ κ)) := ⟨_, rfl⟩
  have h1 : A' = G.map (IsCoreArithmeticExistsPred526 R (Sum.inr : κ → ι ⊕ κ)) := by
    ext y
    rw [hA, Submodule.mem_map, Sub.matrix_linear_iff_lem_948, hG]
    exact ⟨fun ⟨x, hx, e⟩ =>
        ⟨Sum.elim x (g x), Sub.matrix_linear_iff_lem_16.2 ⟨(hΓ _).2 rfl, Sub.matrix_linear_iff_lem_450.2 hx⟩, e⟩,
      fun ⟨z, hz, e⟩ => ⟨_, Sub.matrix_linear_iff_lem_450.1 (Sub.matrix_linear_iff_lem_16.1 hz).2,
        ((hΓ z).1 (Sub.matrix_linear_iff_lem_16.1 hz).1).symm.trans e⟩⟩
  have h2 : A = G.map (IsCoreArithmeticExistsPred526 R (Sum.inl : ι → ι ⊕ κ)) := by
    ext y
    rw [Sub.matrix_linear_iff_lem_948, hG]
    exact ⟨fun hy => ⟨Sum.elim y (g y), Sub.matrix_linear_iff_lem_16.2 ⟨(hΓ _).2 rfl, Sub.matrix_linear_iff_lem_450.2 hy⟩, rfl⟩,
      fun ⟨z, hz, e⟩ => e ▸ Sub.matrix_linear_iff_lem_450.1 (Sub.matrix_linear_iff_lem_16.1 hz).2⟩
  have h3 : G ⊓ B'.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R (Sum.inl : ι → ι ⊕ κ)) =
      G ⊓ B.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R (Sum.inr : κ → ι ⊕ κ)) := by
    ext z
    rw [hG]
    simp only [Sub.matrix_linear_iff_lem_16, Sub.matrix_linear_iff_lem_450, hB, Submodule.mem_comap]
    exact and_congr_right fun h => by rw [show z ∘ Sum.inr = g (z ∘ Sum.inl) from (hΓ z).1 h.1]
  calc M.rel A' B = M.rel (G.map (IsCoreArithmeticExistsPred526 R (Sum.inr : κ → ι ⊕ κ))) B := by rw [h1]
    _ = M.rel G (B.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R (Sum.inr : κ → ι ⊕ κ))) := matrix_linear_eq_of_matrix_lem_10 M   _ _ _
    _ = M.rel G (B'.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R (Sum.inl : ι → ι ⊕ κ))) := matrix_linear_le_lem_34 M h3.symm
    _ = M.rel (G.map (IsCoreArithmeticExistsPred526 R (Sum.inl : ι → ι ⊕ κ))) B' := (matrix_linear_eq_of_matrix_lem_10 M     _ _ _).symm
    _ = M.rel A B' := by rw [← h2]

theorem matrix_linear_eq_of_matrix_lem_1278 (t : Matrix κ ι M.toCoreArithmeticNs170.matrixLinearDef_1282) (A : M.toCoreArithmeticNs170.Sub ι) (B : M.toCoreArithmeticNs170.Sub κ) :
    M.rel (A.matrixMatrixDef_174 t) B = M.rel A (B.matrixDef_742 t) := by
  obtain ⟨Γ, h_step_hyp_48216, hΓ⟩ := matrix_linear_iff_of_matrix_lem_16 (M := M.toCoreArithmeticNs170) t
  exact matrix_linear_eq_lem_4562 M (Γ := ⟨Γ, h_step_hyp_48216⟩) hΓ rfl rfl

private theorem matrix_eq_lem_1160 [DecidableEq ι] (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) :
    matrixSumMatrixDef_36 (Matrix.diagonal fun _ : ι => f) = LinearMap.compLeft f.1 ι := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [matrix_sum_iff_lem_4, Matrix.diagonal_apply, apply_ite, ite_apply]

theorem matrix_linear_eq_lem_8058 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (A B : M.toCoreArithmeticNs170.Sub ι) :
    M.rel (A.matrixLinearDef_58 f) B = M.rel A (B.IsMatrixLinearIffPred130 f) := by
  classical
  obtain ⟨Γ, h_step_hyp_48216, hΓ⟩ := matrix_linear_iff_of_matrix_lem_16 (M := M.toCoreArithmeticNs170) (Matrix.diagonal fun _ : ι => f)
  refine matrix_linear_eq_lem_4562 M (Γ := ⟨Γ, h_step_hyp_48216⟩) (g := LinearMap.compLeft f.1 ι) (fun x => ?_) rfl rfl
  rw [← matrix_eq_lem_1160 M f]
  exact hΓ x

end PlacedTensorLiouville.MatrixLinearNs938
