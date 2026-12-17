module
public import Proofs.Measure.MeasureGaloisNumberField163
public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.Matrix.MatrixDetZmodEqZero6
public import Proofs.Measure.MeasureZmodNnrealEq
public import Proofs.Measure.MeasurableMeasurePrime6
public import Proofs.Measure.MeasurableMeasureIntegral104

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs3323.MeasureGaloisNs170

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

theorem aux_eq_lem_13261 {R : Type} [CommRing R] {r : ℕ} (a b : R) (v : Fin (r + 1) → R) :
    AuxNs829.aux_sym_8814 a (fun i => AuxNs829.aux_sym_8814 b v i) = AuxNs829.aux_sym_8814 (a + b) v := by
  show (AuxNs829.matrixDef_314 r a).mulVec ((AuxNs829.matrixDef_314 r b).mulVec v) = (AuxNs829.matrixDef_314 r (a + b)).mulVec v
  rw [Matrix.mulVec_mulVec, AuxNs829.aux_eq_lem_11843]

theorem aux_lem_17232 {R : Type} [CommRing R] {r : ℕ} (v : Fin (r + 1) → R) : AuxNs829.aux_sym_8814 0 v = v := by
  rw [AuxNs829.aux_sym_8814, AuxNs829.aux_eq_lem_9915, Matrix.one_mulVec]

theorem matrix_sum_lt_lem {R : Type} [CommRing R] {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hM : ∀ i j, i < j → M i j = 0) (F c : Fin (r + 1) → R) (i : Fin (r + 1)) :
    M.mulVec (F + c) i = M i i * F i + ((∑ j, if j < i then M i j * F j else 0) + ∑ j, M i j * c j) := by
  have key : ∀ j, M i j * F j = (if j < i then M i j * F j else 0) + if i = j then M i j * F j else 0 := by
    intro j
    rcases lt_trichotomy j i with h | rfl | h
    · simp [h, h.ne']
    · simp
    · simp [hM i j h, not_lt.mpr h.le, h.ne]
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  ring

def auxDef_4544 (r : ℕ) (ν Λ : Type) : (Fin (r + 1) × ν) × Λ ≃ (ν × Λ) × Fin (r + 1) where
  toFun x := ((x.1.2, x.2), x.1.1)
  invFun b := ((b.2, b.1.1), b.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def auxDef_4228 (r : ℕ) (ν Λ : Type) : (ν × Fin (r + 1)) × Λ ≃ (ν × Λ) × Fin (r + 1) where
  toFun y := ((y.1.1, y.2), y.1.2)
  invFun b := ((b.1.1, b.2), b.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem matrix_of_det_lem {R : Type} [CommRing R] [Fintype R] {r : ℕ} {σ σ' B : Type} [Fintype σ] [Fintype σ']
    [DecidableEq σ] [DecidableEq σ'] (e : σ ≃ B × Fin (r + 1)) (e' : σ' ≃ B × Fin (r + 1))
    (N : B → Matrix (Fin (r + 1)) (Fin (r + 1)) R) (hN : ∀ b, IsUnit (N b).det) {G : aux_sym_1797 → σ → R}
    (hG : AuxNs2909 G) :
    AuxNs2909 fun ω (y : σ') => (N (e' y).1).mulVec (fun i => G ω (e.symm ((e' y).1, i))) (e' y).2 := by
  let f : (σ → R) →+ (σ' → R) :=
    { toFun := fun g y => (N (e' y).1).mulVec (fun i => g (e.symm ((e' y).1, i))) (e' y).2
      map_zero' := by
        funext y
        change (N (e' y).1).mulVec (0 : Fin (r + 1) → R) (e' y).2 = 0
        rw [Matrix.mulVec_zero]
        rfl
      map_add' := fun g g' => by
        funext y
        change (N (e' y).1).mulVec ((fun i => g (e.symm ((e' y).1, i))) + fun i => g' (e.symm ((e' y).1, i)))
          (e' y).2 = _
        rw [Matrix.mulVec_add]
        rfl }
  have hf : Function.Surjective f := fun g => by
    refine ⟨fun x => ((N (e x).1)⁻¹.mulVec fun i => g (e'.symm ((e x).1, i))) (e x).2, ?_⟩
    funext y
    change (N (e' y).1).mulVec (fun i => ((N (e (e.symm ((e' y).1, i))).1)⁻¹.mulVec
      fun k => g (e'.symm ((e (e.symm ((e' y).1, i))).1, k))) (e (e.symm ((e' y).1, i))).2) (e' y).2 = g y
    simp only [Equiv.apply_symm_apply]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hN _), Matrix.one_mulVec]
    simp
  exact hG.comp (aux_lem_30302 f hf)

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

theorem matrix_zmod_eq_zero_lem_4 (S : aux_sym_10109 D) {n r : ℕ} {a : AuxNs829.aux_decl_584 r} (ha : AuxNs829.auxDef_3059 n a) (hf : AuxNs829.AuxNs3837 p a)
    (t : ZMod (p ^ n)) (ht : IsUnit t) {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) :
    ∃ M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), (∀ i j, i < j → M i j = 0) ∧
      (∀ i, IsUnit (M i i)) ∧
      aux_sym_9833.Cone.aux_decl_413 S n a (fun ω => AuxNs829.aux_sym_8814 t (Z ω)) =
        aux_sym_9833.Cone.aux_decl_413 S n (a ∘ Fin.rev) fun ω => M.mulVec (Z ω) := by
  obtain ⟨T, aux_sym_4786, aux_sym_9572, hT⟩ := matrix_zmod_eq_zero_lem_5 S ha hf (s := ((t.val : ℕ) : ℤ)) (s' := 0) (by simpa using ht) aux_sym_5944
  refine ⟨T, aux_sym_4786, aux_sym_9572, ?_⟩
  simp only [AuxNs829.zmodDef_34, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_zero, aux_lem_17232] at hT
  exact hT

theorem finset_eq_of_zmod_nnreal_lem_4 (S : aux_sym_10109 D) {n r : ℕ} {σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] [DecidableEq B]
    (e : σ ≃ B × Fin (r + 1)) {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ x, aux_sym_9833.AuxNs5949 n (a x))
    {E : aux_sym_1797 → σ → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    aux_sym_9833.Cone.aux_decl_413 S n a E = aux_sym_4518 Finset.univ fun b =>
      aux_sym_9833.Cone.aux_decl_413 S n (fun i => a (e.symm (b, i))) fun ω i => E ω (e.symm (b, i)) := by
  obtain ⟨ℒ, hfl, hmem, -, -⟩ := S.eq_zero_of_zmod_lem_25 (n := n) (E := fun x ω => E ω x) hE
  unfold aux_sym_9833.Cone.aux_decl_413
  rw [← Finset.map_univ_equiv e.symm, aux_sym_4366.eq_of_finset_lem_98 hfl, ← Finset.univ_product_univ,
    aux_sym_9833.Cone.AuxNs2022.eq_of_finset_lem_400 hfl]
  all_goals first
    | rfl
    | (intro q; exact hmem _ _ (aux_sym_9833.Cone.aux_sym_6999 _ (ha _)))
    | (intro q _; exact hmem _ _ (aux_sym_9833.Cone.aux_sym_6999 _ (ha _)))

end aux_sym_10207.AuxNs214.AuxNs3323.MeasureGaloisNs170

namespace aux_sym_10207.AuxNs214.AuxNs3323

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 MeasureGaloisNs170

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem alg_hom_zmod_lt_of_nnreal_lem (w : AuxNs1686 L) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} {ν Θ : Type} [Fintype ν]
    [DecidableEq ν] [Fintype Θ] (A : ν → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ κ, AuxNs829.auxDef_3059 n (A κ))
    (h_step_43154 : ∀ κ, AuxNs829.AuxNs3837 (P : ℕ) (A κ)) (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (τ : L ≃ₐ[ℚ] L)
    (hs : ∀ τ', τ' ≠ τ → IsUnit (s τ - s τ'))
    (F : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (T : aux_sym_1797 → Θ)
    (ψ : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → Θ → ZMod ((P : ℕ) ^ n))
    (h_step_33908 : AuxNs2909 (aux_sym_352 (fun o i => F i o) T)) :
    ∃ (u : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
      (φ : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → Θ → ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →
        ZMod ((P : ℕ) ^ n)),
      (∀ i t (Y Y' : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)),
        (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → φ i t Y = φ i t Y') ∧
      algHomZmodNnrealDef w P n A (fun _ => s τ)
          (fun y o => AuxNs829.aux_sym_8814 (-s y.2) (fun i => F ((i, y.1.1), y.2) o + ψ ((i, y.1.1), y.2) (T o)) y.1.2) =
        w.aux_sym_345.aux_decl_413 P n (fun x => A x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1))
          (fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F x o + φ x (T o) fun j => F j o) := by
  classical
  haveI := (w.aux_sym_345.core P).dense
  obtain ⟨G, h_step_15761⟩ : ∃ G : aux_sym_1797 → (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n),
      G = fun o j => F j o + ψ j (T o) := ⟨_, rfl⟩
  have hG : AuxNs2909 G := by
    obtain ⟨hF, -, h_step_23585⟩ := aux_sym_3104.mp h_step_33908
    have h := (Indep.aux_sym_4519 hF h_step_23585 fun t => Equiv.addRight fun j => ψ j t).1
    have e : (fun ω => (Equiv.addRight fun j => ψ j (T ω)) fun i => F i ω) = G := by
      funext ω j
      simp [h_step_15761]
    exact (congrArg AuxNs2909 e).mp h
  have h_step_26231 : ∀ b : ν × (L ≃ₐ[ℚ] L), ∃ M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod ((P : ℕ) ^ n)),
      (∀ i j, i < j → M i j = 0) ∧ (∀ i, IsUnit (M i i)) ∧
      aux_sym_9833.Cone.aux_decl_413 (w.aux_sym_345.sys P h7) n (A b.1) (fun ω => AuxNs829.aux_sym_8814 (s τ - s b.2) fun i => G ω ((i, b.1), b.2)) =
        aux_sym_9833.Cone.aux_decl_413 (w.aux_sym_345.sys P h7) n (fun i => A b.1 (if b.2 = τ then i else Fin.rev i))
          fun ω => M.mulVec fun i => G ω ((i, b.1), b.2) := by
    intro b
    have aux_sym_5944 : AuxNs2909 fun ω (i : Fin (r + 1)) => G ω ((i, b.1), b.2) := by
      let f : ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →+ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
        { toFun := fun g i => g ((i, b.1), b.2), map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hf : Function.Surjective f := fun g => ⟨fun j => g j.1.1, rfl⟩
      exact hG.comp (aux_lem_30302 f hf)
    by_cases hb : b.2 = τ
    · refine ⟨1, fun i j hij => Matrix.one_apply_ne hij.ne, fun i => by simp, ?_⟩
      simp only [hb, sub_self, ↓reduceIte, aux_lem_17232, Matrix.one_mulVec]
    · obtain ⟨M, h0, h1, hM⟩ := matrix_zmod_eq_zero_lem_4 (w.aux_sym_345.sys P h7) (hA b.1) (h_step_43154 b.1) (s τ - s b.2) (hs b.2 hb) aux_sym_5944
      refine ⟨M, h0, h1, ?_⟩
      simpa only [hb, ↓reduceIte, Function.comp_def] using hM
  choose M aux_sym_7333 hM1 h_step_43725 using h_step_26231
  have h_step_32960 : ∀ b, IsUnit (M b).det := fun b => by
    rw [Matrix.det_of_isLowerTriangular _ fun ⦃i j⦄ hij => aux_sym_7333 b i j hij]
    exact IsUnit.prod_univ_iff.mpr (hM1 b)
  have aux_sym_10077 : ∀ ω (x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L)),
      (M (auxDef_4544 r ν _ x).1).mulVec (fun i => G ω ((auxDef_4544 r ν _).symm ((auxDef_4544 r ν _ x).1, i)))
          (auxDef_4544 r ν _ x).2 =
        ((hM1 (x.1.2, x.2) x.1.1).unit : ZMod ((P : ℕ) ^ n)) * F x ω +
          ((∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * F ((j, x.1.2), x.2) ω else 0) +
            ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) (T ω)) := by
    rintro ω ⟨⟨i, κ⟩, τ'⟩
    have h_step_4260 : (fun i' => G ω ((i', κ), τ')) = (fun i' => F ((i', κ), τ') ω) + fun i' => ψ ((i', κ), τ') (T ω) := by
      funext i'
      simp [h_step_15761]
    show (M (κ, τ')).mulVec (fun i' => G ω ((i', κ), τ')) i =
      ((hM1 (κ, τ') i).unit : ZMod ((P : ℕ) ^ n)) * F ((i, κ), τ') ω +
        ((∑ j, if j < i then M (κ, τ') i j * F ((j, κ), τ') ω else 0) + ∑ j, M (κ, τ') i j * ψ ((j, κ), τ') (T ω))
    rw [h_step_4260, matrix_sum_lt_lem _ (aux_sym_7333 _), IsUnit.unit_spec]
  have hV : AuxNs2909 fun o (y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      AuxNs829.aux_sym_8814 (s τ - s y.2) (fun i => G o ((i, y.1.1), y.2)) y.1.2 :=
    matrix_of_det_lem (auxDef_4544 r ν _) (auxDef_4228 r ν _) (fun b => AuxNs829.matrixDef_314 r (s τ - s b.2))
      (fun b => Matrix.isUnit_det_of_right_inverse (B := AuxNs829.matrixDef_314 r (-(s τ - s b.2)))
        (by rw [AuxNs829.aux_eq_lem_11843, add_neg_cancel, AuxNs829.aux_eq_lem_9915])) hG
  have hW : AuxNs2909 fun o (x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L)) =>
      ((hM1 (x.1.2, x.2) x.1.1).unit : ZMod ((P : ℕ) ^ n)) * F x o +
        ((∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * F ((j, x.1.2), x.2) o else 0) +
          ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) (T o)) :=
    (congrArg AuxNs2909 (funext fun o => funext fun x => aux_sym_10077 o x)).mp
      (matrix_of_det_lem (auxDef_4544 r ν _) (auxDef_4544 r ν _) M h_step_32960 hG)
  have key : aux_sym_9833.Cone.aux_decl_413 (w.aux_sym_345.sys P h7) n (fun y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A y.1.1 y.1.2)
        (fun o y => AuxNs829.aux_sym_8814 (s τ - s y.2) (fun i => G o ((i, y.1.1), y.2)) y.1.2) =
      aux_sym_9833.Cone.aux_decl_413 (w.aux_sym_345.sys P h7) n
        (fun x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) => A x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1))
        (fun o x => ((hM1 (x.1.2, x.2) x.1.1).unit : ZMod ((P : ℕ) ^ n)) * F x o +
          ((∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * F ((j, x.1.2), x.2) o else 0) +
            ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) (T o))) := by
    rw [finset_eq_of_zmod_nnreal_lem_4 (a := fun y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A y.1.1 y.1.2) _ (auxDef_4228 r ν _)
        (fun y => hA y.1.1 y.1.2) hV,
      finset_eq_of_zmod_nnreal_lem_4 (a := fun x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) =>
        A x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1)) _ (auxDef_4544 r ν _) (fun x => hA _ _) hW]
    congr 1
    funext ⟨κ, τ'⟩
    refine (h_step_43725 (κ, τ')).trans
      (congrArg (aux_sym_9833.Cone.aux_decl_413 (w.aux_sym_345.sys P h7) n _) (funext fun ω => funext fun i => ?_))
    exact aux_sym_10077 ω ((i, κ), τ')
  refine ⟨fun x => (hM1 (x.1.2, x.2) x.1.1).unit, fun x t Y =>
    (∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * Y ((j, x.1.2), x.2) else 0) +
      ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) t, ?_, ?_⟩
  · intro x t Y Y' hY
    refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
    split_ifs with hj
    · rw [hY ((j, x.1.2), x.2) hj]
    · rfl
  · have e1 : algHomZmodNnrealDef w P n A (fun _ => s τ)
        (fun y o => AuxNs829.aux_sym_8814 (-s y.2) (fun i => F ((i, y.1.1), y.2) o + ψ ((i, y.1.1), y.2) (T o)) y.1.2) =
        (w.aux_sym_345.core P).aux_decl_62 (aux_sym_9833.Cone.aux_decl_413 (w.aux_sym_345.sys P h7) n
          (fun y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A y.1.1 y.1.2)
          fun o y => AuxNs829.aux_sym_8814 (s τ - s y.2) (fun i => G o ((i, y.1.1), y.2)) y.1.2) := by
      unfold algHomZmodNnrealDef
      rw [aux_sym_9833.AuxNs1686.eq_of_zmod_nnreal_lem_21 w.aux_sym_345 P h7]
      congr 2
      funext o y
      rw [h_step_15761, sub_eq_add_neg, ← aux_eq_lem_13261]
    rw [e1, aux_sym_9833.AuxNs1686.eq_of_zmod_nnreal_lem_21 w.aux_sym_345 P h7]
    exact congrArg _ key

end aux_sym_10207.AuxNs214.AuxNs3323
