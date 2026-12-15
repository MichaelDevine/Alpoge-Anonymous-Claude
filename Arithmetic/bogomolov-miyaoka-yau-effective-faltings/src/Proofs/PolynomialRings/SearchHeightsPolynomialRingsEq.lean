import Proofs.PolynomialRings.SearchHeightsComputabilityBound

noncomputable section

namespace Arithmetic2.SearchHeights

open MvPolynomial V.SchemeSetting Encodable PolynomialRingsComputabilityNs

namespace PolynomialRingsNs2246

variable {α β : Type} [Primcodable α] [Primcodable β] (D : ComputableStruct8)
include D

theorem polynomial_rings_eq_lem_4942 {φ ψ : α → (ℕ → ℂ) → ℂ} {op : ℂ → ℂ → ℂ} {Q : (ℕ → ℂ) → Prop}
    (hQ : LinearRecurrenceNs10 fun (_ : α) z => Q z) (h_step_hyp_41048 : ∀ z : ℕ → ℂ, Q z ↔ z 0 = op (z 3) (z 1))
    (hφ : LinearRecurrenceNs8 φ) (hψ : LinearRecurrenceNs8 ψ) : LinearRecurrenceNs8 fun a x => op (φ a x) (ψ a x) := by
  refine linear_recurrence_prop_of_computable_lem_8 D (linear_recurrence_eq_lem_540 D hφ hψ) (l := fun _ => [true, false]) (Computable.const _) hQ fun a x => ?_
  simp only [h_step_hyp_41048, linear_recurrence_eq_lem_822, linear_recurrence_eq_lem_694, zmod_exists_lem_20]
  exact (convex_measure_exists_of_zmod_lem_4 (G := fun u v => x 0 = op u v)).symm

theorem polynomial_rings_eq_lem_5386 {φ : α → (ℕ → ℂ) → ℂ} {op : α → ℂ → ℂ} {Q : α → (ℕ → ℂ) → Prop} (hQ : LinearRecurrenceNs10 Q)
    (h_step_hyp_41048 : ∀ a z, Q a z ↔ z 0 = op a (z 1)) (hφ : LinearRecurrenceNs8 φ) : LinearRecurrenceNs8 fun a x => op a (φ a x) := by
  refine linear_recurrence_prop_of_computable_lem_8 D (linear_recurrence_eq_lem_742 D hφ) (l := fun _ => [()]) (Computable.const _) hQ fun a x => ?_
  simp only [h_step_hyp_41048, linear_recurrence_eq_lem_822, zmod_exists_lem_20]
  exact (polynomial_rings_ne_zero_lem_522 (G := fun u => x 0 = op a u)).symm

theorem polynomial_rings_eq_lem_6388 (val_fld_4704 : IsMvpolyPolyDerivIffPred) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : LinearRecurrenceNs8 φ) (hψ : LinearRecurrenceNs8 ψ) :
    LinearRecurrenceNs8 fun a x => φ a x + ψ a x :=
  polynomial_rings_eq_lem_4942 D (op := (· + ·)) (linear_recurrence_eq_zero_of_mvpoly_poly_lem_2 D val_fld_4704 (X 0 - (X 3 + X 1))) (fun z => by simp [sub_eq_zero]) hφ hψ

theorem polynomial_rings_eq_lem_7382 (val_fld_4704 : IsMvpolyPolyDerivIffPred) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : LinearRecurrenceNs8 φ) (hψ : LinearRecurrenceNs8 ψ) :
    LinearRecurrenceNs8 fun a x => φ a x - ψ a x :=
  polynomial_rings_eq_lem_4942 D (op := (· - ·)) (linear_recurrence_eq_zero_of_mvpoly_poly_lem_2 D val_fld_4704 (X 0 - (X 3 - X 1))) (fun z => by simp [sub_eq_zero]) hφ hψ

theorem polynomial_rings_eq_lem_334 (val_fld_4704 : IsMvpolyPolyDerivIffPred) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : LinearRecurrenceNs8 φ) (hψ : LinearRecurrenceNs8 ψ) :
    LinearRecurrenceNs8 fun a x => φ a x * ψ a x :=
  polynomial_rings_eq_lem_4942 D (op := (· * ·)) (linear_recurrence_eq_zero_of_mvpoly_poly_lem_2 D val_fld_4704 (X 0 - X 3 * X 1)) (fun z => by simp [sub_eq_zero]) hφ hψ

theorem polynomial_rings_eq_lem_4244 (val_fld_4704 : IsMvpolyPolyDerivIffPred) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : LinearRecurrenceNs8 φ) (hψ : LinearRecurrenceNs8 ψ) :
    LinearRecurrenceNs8 fun a x => φ a x / ψ a x := by
  have hQ : LinearRecurrenceNs10 fun (_ : α) (z : ℕ → ℂ) => (z 1 = 0 ∧ z 0 = 0) ∨ (¬ z 1 = 0 ∧ z 0 * z 1 = z 3) :=
    polynomial_rings_prop_lem_1352 (D.or (D.and (linear_recurrence_eq_zero_of_mvpoly_poly_lem_2 D val_fld_4704 (X 1)) (linear_recurrence_eq_zero_of_mvpoly_poly_lem_2 D val_fld_4704 (X 0)))
      (D.and (linear_recurrence_eq_zero_of_mvpoly_poly_lem_4 D val_fld_4704 (X 1)) (linear_recurrence_eq_zero_of_mvpoly_poly_lem_2 D val_fld_4704 (X 0 * X 1 - X 3)))) fun _ z => by
        simp [sub_eq_zero]
  refine polynomial_rings_eq_lem_4942 D (op := (· / ·)) hQ (fun z => ?_) hφ hψ
  by_cases h : z 1 = 0
  · simp [h]
  · simp [h, eq_div_iff h]

theorem polynomial_rings_eq_of_computable_lem_14 (CoreArithmeticNs2082 : MvpolyPolyStruct146) {f : α → ℕ} (hf : Computable f) : LinearRecurrenceNs8 fun a x => x (f a) :=
  polynomial_rings_prop_lem_1352 (D.zero (CoreArithmeticNs2082.sub (CoreArithmeticNs2082.var (f := fun _ : α => 0) (Computable.const 0))
    (CoreArithmeticNs2082.var (f := fun a => f a + 1) (by fun_prop)))).1 fun a x => by simp [sub_eq_zero]

theorem polynomial_rings_eq_of_computable_lem_8 (CoreArithmeticNs2082 : MvpolyPolyStruct146) {f : α → ℤ} (hf : Computable f) : LinearRecurrenceNs8 fun a (_ : ℕ → ℂ) => (f a : ℂ) :=
  polynomial_rings_prop_lem_1352 (D.zero (CoreArithmeticNs2082.sub (CoreArithmeticNs2082.var (f := fun _ : α => 0) (Computable.const 0)) (CoreArithmeticNs2082.int hf))).1
    fun a x => by simp [sub_eq_zero]

theorem polynomial_rings_eq_of_computable_lem_18 (CoreArithmeticNs2082 : MvpolyPolyStruct146) {φ : α → (ℕ → ℂ) → ℂ} {n : α → ℕ} (hφ : LinearRecurrenceNs8 φ) (hn : Computable n) :
    LinearRecurrenceNs8 fun a x => φ a x ^ n a := by
  have hP : LinearRecurrenceNatNs6 fun a => (X 0 - ∏ _i ∈ Finset.range (n a), X 1 : MvPolynomial ℕ ℤ) :=
    CoreArithmeticNs2082.sub (CoreArithmeticNs2082.var (f := fun _ : α => 0) (Computable.const 0))
      (CoreArithmeticNs2082.prod (p := fun _ : α × ℕ => (X 1 : MvPolynomial ℕ ℤ)) hn
        (CoreArithmeticNs2082.var (f := fun _ : α × ℕ => 1) (Computable.const 1)))
  exact polynomial_rings_eq_lem_5386 D (op := fun a u => u ^ n a) (D.zero hP).1 (fun a z => by simp [sub_eq_zero]) hφ

theorem polynomial_rings_eq_of_computable_lem_6 (CoreArithmeticNs2082 : MvpolyPolyStruct146) {c : α → SearchProcedure} {φ : α × ℕ → (ℕ → ℂ) → ℂ} (hc : Computable c) (hφ : LinearRecurrenceNs8 φ) :
    LinearRecurrenceNs8 fun a x => (c a).val fun i => φ (a, i) x := by
  have h0 : LinearRecurrenceNatNs6 fun a => (c a).val (X : ℕ → MvPolynomial ℕ ℤ) := ⟨c, hc, fun _ => rfl⟩
  have h1 : LinearRecurrenceNatNs6 fun q : α × ℕ => (X (2 * q.2 + 1) : MvPolynomial ℕ ℤ) := CoreArithmeticNs2082.var (by fun_prop)
  have hP := CoreArithmeticNs2082.sub (CoreArithmeticNs2082.var (f := fun _ : α => 0) (Computable.const 0)) (CoreArithmeticNs2082.subst h0 h1)
  refine linear_recurrence_prop_of_computable_lem_8 D hφ (l := fun a => List.range (bound (c a))) (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_14 (computable_eq_lem_1238 hc))
    (D.zero hP).1 fun a x => ?_
  simp only [map_sub, aeval_X, polynomial_rings_prop_lem_170, linear_recurrence_eq_lem_822, core_arithmetic_eq_zero_lem_388, linear_recurrence_eq_lem_902, List.mem_range, sub_eq_zero]
  constructor
  · intro h
    exact ⟨fun i => φ (a, i) fun i => x (i + 1), fun i _ => rfl, h⟩
  · rintro ⟨y, hy, h⟩
    rw [h]
    exact combinatorics_graph_eq_lem_1748 _ fun m hm i hi => hy i (polynomial_rings_le_lem_562 _ m hm i hi)

theorem polynomial_rings_eq_of_computable_lem_20 {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} (hφ : LinearRecurrenceNs8 φ) (hl : Computable l) :
    LinearRecurrenceNs8 fun a x => ((l a).map fun b => φ (a, b) x).sum := by
  refine linear_recurrence_prop_of_computable_lem_8 D hφ hl (linear_recurrence_eq_zero_of_computable_lem D (P := fun a => polynomialRingsDef_1126 ((l a).map encode)) (computable_eq_lem_1228 hl))
    fun a x => ?_
  simp only [polynomial_rings_eq_lem_400, List.map_map, Function.comp_def, linear_recurrence_eq_lem_822, core_arithmetic_eq_zero_lem_388, sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun k => (decode (α := β) k).elim 0 fun b => φ (a, b) fun i => x (i + 1), fun b _ => by simp [encodek], ?_⟩
    rw [h]
    congr 1
    exact List.map_congr_left fun b _ => by simp [encodek]
  · rintro ⟨y, hy, h⟩
    rw [h]
    congr 1
    exact List.map_congr_left hy

theorem polynomial_rings_eq_of_computable_lem_26 {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} (hφ : LinearRecurrenceNs8 φ) (hl : Computable l) :
    LinearRecurrenceNs8 fun a x => ((l a).map fun b => φ (a, b) x).prod := by
  refine linear_recurrence_prop_of_computable_lem_8 D hφ hl (linear_recurrence_eq_zero_of_computable_lem D (P := fun a => artinGaloisDef_976 ((l a).map encode)) (computable_eq_lem_1006 hl))
    fun a x => ?_
  simp only [polynomial_rings_eq_lem_5332, List.map_map, Function.comp_def, linear_recurrence_eq_lem_822, core_arithmetic_eq_zero_lem_388, sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun k => (decode (α := β) k).elim 0 fun b => φ (a, b) fun i => x (i + 1), fun b _ => by simp [encodek], ?_⟩
    rw [h]
    congr 1
    exact List.map_congr_left fun b _ => by simp [encodek]
  · rintro ⟨y, hy, h⟩
    rw [h]
    congr 1
    exact List.map_congr_left hy

theorem matrix_det_eq_of_computable_lem (CoreArithmeticNs2082 : MvpolyPolyStruct146) {n : α → ℕ} {φ : α × ℕ × ℕ → (ℕ → ℂ) → ℂ} (hn : Computable n) (hφ : LinearRecurrenceNs8 φ) :
    LinearRecurrenceNs8 fun a x => (Matrix.of fun i j : Fin (n a) => φ (a, i, j) x).det := by
  have hP : LinearRecurrenceNatNs6 fun a => (X 0 - (Matrix.of fun i j : Fin (n a) =>
      (X (2 * encode ((i : ℕ), (j : ℕ)) + 1) : MvPolynomial ℕ ℤ)).det) :=
    CoreArithmeticNs2082.sub (CoreArithmeticNs2082.var (f := fun _ : α => 0) (Computable.const 0))
      (CoreArithmeticNs2082.det hn (CoreArithmeticNs2082.var (f := fun q : α × ℕ × ℕ => 2 * encode (q.2.1, q.2.2) + 1) (by fun_prop)))
  refine linear_recurrence_prop_of_computable_lem_8 D hφ (l := fun a => absDef_100 (n a)) (computable_eq_lem_466 hn) (D.zero hP).1 fun a x => ?_
  simp only [map_sub, aeval_X, eval_det, linear_recurrence_eq_lem_822, core_arithmetic_eq_zero_lem_388, sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun k => (decode (α := ℕ × ℕ) k).elim 0 fun q => φ (a, q) fun i => x (i + 1),
      fun q _ => by dsimp only; rw [encodek]; rfl, ?_⟩
    rw [h]
    congr 1
    ext i j
    simp only [Matrix.of_apply, encodek]
    rfl
  · rintro ⟨y, hy, h⟩
    rw [h]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    exact hy _ (witt_subspace_iff_lem_66 i.2 j.2)

theorem sum_prod_eq_lem_48 {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β} {φ : α × β → (ℕ → ℂ) → ℂ}
    (he : IsComputableExistsPred12 e) (hφ : LinearRecurrenceNs8 φ) :
    (LinearRecurrenceNs8 fun a x => ∑ i, φ (a, e a i) x) ∧ LinearRecurrenceNs8 fun a x => ∏ i, φ (a, e a i) x := by
  obtain ⟨L, hL, h_step_hyp_41426⟩ := he
  refine ⟨core_arithmetic_eq_lem_2612 (polynomial_rings_eq_of_computable_lem_20 D hφ hL) fun a x => ?_, core_arithmetic_eq_lem_2612 (polynomial_rings_eq_of_computable_lem_26 D hφ hL) fun a x => ?_⟩
  · rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_coe, ← Multiset.map_coe, h_step_hyp_41426, Multiset.map_map]
    rfl
  · rw [Finset.prod_eq_multiset_prod, ← Multiset.prod_coe, ← Multiset.map_coe, h_step_hyp_41426, Multiset.map_map]
    rfl

theorem polynomial_rings_eq_lem_5750 {φ : α → (ℕ → ℂ) → ℂ} {ψ : α × ℕ → (ℕ → ℂ) → ℂ} (hφ : LinearRecurrenceNs8 φ) (hψ : LinearRecurrenceNs8 ψ) :
    LinearRecurrenceNs8 fun (p : α × ℕ) x => computable_eq_lem_6 (φ p.1 x) (fun i => ψ (p.1, i) x) p.2 := by
  refine core_arithmetic_eq_lem_2612 (linear_recurrence_eq_of_computable_lem_30 D (b := fun p : α × ℕ => p.2 = 0) (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_590 Computable.snd (Computable.const 0))
    (linear_recurrence_eq_of_computable_lem_32 D (f := (Prod.fst : α × ℕ → α)) (v := Prod.snd) hφ Computable.fst Computable.snd)
    (linear_recurrence_eq_of_computable_lem_32 D (f := fun p : α × ℕ => (p.1, p.2 - 1)) (v := Prod.snd) hψ (by fun_prop) Computable.snd))
    fun p x => ?_
  obtain ⟨a, _ | k⟩ := p <;> rfl

theorem polynomial_rings_eq_of_computable_lem_22 (CoreArithmeticNs2082 : MvpolyPolyStruct146) {T : α → List ℕ} {ψ : α × ℕ → (ℕ → ℂ) → ℂ} (hT : Computable T) (hψ : LinearRecurrenceNs8 ψ) :
    LinearRecurrenceNs8 fun (p : α × ℕ) x => IsCoreArithmeticExistsPred22 (T p.1) (fun i => ψ (p.1, i) x) p.2 := by
  have hg : Computable fun p : α × ℕ => (p.1, (T p.1).getD p.2 0) :=
    Computable.fst.pair (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_20 (hT.comp Computable.fst) Computable.snd (Computable.const 0))
  refine core_arithmetic_eq_lem_2612 (linear_recurrence_eq_of_computable_lem_30 D (b := fun p : α × ℕ => p.2 < (T p.1).length)
    (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_lt_lem_8 Computable.snd (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_26 (hT.comp Computable.fst)))
    (linear_recurrence_eq_of_computable_lem_32 D (f := fun p : α × ℕ => (p.1, (T p.1).getD p.2 0)) (v := Prod.snd) hψ hg Computable.snd)
    (polynomial_rings_eq_of_computable_lem_8 D CoreArithmeticNs2082 (f := fun _ : α × ℕ => (0 : ℤ)) (Computable.const 0))) fun p x => ?_
  simp only [SearchHeights.IsCoreArithmeticExistsPred22, polynomial_rings_lt_lem_264]
  split_ifs <;> simp

end PolynomialRingsNs2246

end Arithmetic2.SearchHeights
