import Proofs.IntermediateField.IntermediateFieldMatrixTrace3
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleEq10
import Proofs.IntermediateField.IntermediateFieldPolyMatrixEq8
import Proofs.Matrix.MatrixSubmoduleLinearMapEq34

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.LT.A
open Matrix aux_sym_6671.L aux_sym_6671.Lie Complex
open NormedSpace (exp)
variable {n m r : ℕ} {L : MatrixSumStruct n} {L' : MatrixSumStruct m} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : aux_sym_3583 n ℝ}
  {J' : aux_sym_3583 m ℝ} {U : aux_sym_5898 n}

theorem aux_lem_1289 {y : aux_sym_3583 n ℝ} : aux_sym_135 y ∈ aux_sym_13 U ↔ y ∈ aux_sym_4713 U :=
  ⟨fun a => aux_lem_33201.2 fun φ => aux_lem_3956.1 a (φ ∘ₗ reLm.restrictScalars ℚ),
    fun a => aux_lem_3956.2 fun φ => aux_lem_33201.1 a (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)⟩
theorem aux_mem_lem_754 (σ : aux_sym_5908) : ∀ v ∈ aux_sym_13 U, S σ v ∈ aux_sym_13 U := fun _ u => Submodule.mem_comap.1 ((Submodule.span_le (p := (aux_sym_13 U).comap (S σ))).2
  (by rintro _ ⟨x, a, rfl⟩; exact Submodule.mem_comap.2 (Submodule.subset_span ⟨x, a, (aux_sym_1555 σ x).symm⟩)) u)
open scoped Matrix.Norms.Operator in
theorem exp_eq_of_matrix_lem_4 {φ : Matrix (Fin n) (Fin m) ℝ} {M : aux_sym_5046 m ℝ} {N : aux_sym_5046 n ℝ} (h : φ * M = N * φ) : φ * exp M = exp N * φ := by
  have p : ∀ s : ℕ, φ * M ^ s = N ^ s * φ := fun s => by
    induction s with
    | zero => simp
    | succ s a => rw [pow_succ, ← Matrix.mul_assoc, a, Matrix.mul_assoc, h, pow_succ, Matrix.mul_assoc]
  have a := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M).map (Matrix.addMonoidHomMulLeft φ)
    (continuous_const.matrix_mul continuous_id)
  refine a.unique ?_
  convert (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) N).map (Matrix.addMonoidHomMulRight φ)
    (continuous_id.matrix_mul continuous_const) using 1
  exacts [funext fun s => by simp [p], rfl]

theorem aux_eq_lem_14501 {Φ : Matrix (Fin n) (Fin m) ℝ} (h : J ∈ aux_sym_8060 L) (h' : J' ∈ aux_sym_8060 L') (inj : Function.Injective Φ.mulVec)
    (hr : ∀ x, Φ * ad L' ℝ x = ad L ℝ (Φ *ᵥ x) * Φ) (z : ad L ℝ (J - Φ *ᵥ J') * Φ = 0) {q : ℝ} (q0 : 0 < q)
    (k : Φᵀ * aux_sym_9261 L ℝ * Φ = q • aux_sym_9261 L' ℝ) {V : Submodule ℝ (aux_sym_3583 n ℝ)} (aux_sym_5652 : ∀ x, x ∈ V ↔ ∃ y, Φ *ᵥ y = x) :
    (fun y => J + Φ *ᵥ (y - J')) '' aux_sym_94 L' J' = {x ∈ aux_sym_94 L J | x - J ∈ V} := by
  have hb : ∀ x y, Φ *ᵥ ad L' ℝ x *ᵥ y = ad L ℝ (Φ *ᵥ x) *ᵥ Φ *ᵥ y := fun x y => by rw [mulVec_mulVec, hr, mulVec_mulVec]
  have z' : ∀ x, ad L ℝ (Φ *ᵥ x) *ᵥ (J - Φ *ᵥ J') = 0 := fun x => by rw [aux_eq_lem_10312, mulVec_mulVec, z, zero_mulVec, neg_zero]
  have e : Φ * ad L' ℝ J' = ad L ℝ J * Φ := by rwa [aux_sym_6328, Matrix.sub_mul, sub_eq_zero, ← hr, eq_comm] at z
  have aux_sym_4369 : Φ * aux_sym_2332 L' J' = aux_sym_2332 L J * Φ := by
    rw [aux_sym_2332, aux_sym_2332, sq, sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, e, Matrix.mul_assoc,
      e, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  refine Set.Subset.antisymm ?_ fun x ⟨a, b⟩ => ?_
  · rintro _ ⟨y, a, rfl⟩
    obtain ⟨b, c, rfl⟩ := (aux_lem_2630 h').1.le a
    obtain ⟨Y, -, d, -⟩ := exp_eq_zero_lem_11 h' c
    refine ⟨?_, (aux_sym_5652 _).2 ⟨_, (add_sub_cancel_left _ _).symm⟩⟩
    have := exp_eq_lem_94 ((z' Y).trans (zero_smul ℝ _).symm)
    rw [Real.exp_zero, one_smul, mulVec_sub, mulVec_mulVec, ← exp_eq_of_matrix_lem_4 (hr Y), ← mulVec_mulVec, ← d] at this
    convert exp_mem_lem_9 (Φ *ᵥ Y) (mem_connectedComponentIn h : J ∈ aux_sym_94 L J) using 1
    beta_reduce
    rw [mulVec_sub, eq_add_of_sub_eq this]; abel
  · obtain ⟨c, d, rfl⟩ := (aux_lem_2630 h).1.le a
    obtain ⟨c, rfl⟩ := (aux_sym_5652 c).1 ((iff_of_submodule_lem_19 (D := ⟨n, L, J, h⟩) h d (fun u s v t => by
      obtain ⟨u, rfl⟩ := (aux_sym_5652 u).1 s
      obtain ⟨v, rfl⟩ := (aux_sym_5652 v).1 t
      exact (aux_sym_5652 _).2 ⟨_, hb u v⟩) fun u s => by
      obtain ⟨u, rfl⟩ := (aux_sym_5652 u).1 s
      exact (aux_sym_5652 _).2 ⟨ad L' ℝ J' *ᵥ u, by rw [mulVec_mulVec, e, mulVec_mulVec]⟩).1 b)
    obtain ⟨w, hw⟩ := (aux_sym_5652 _).1 b
    have m : c ∈ aux_sym_3452 L' J' := ⟨inj (by rw [mulVec_mulVec, aux_sym_4369, ← mulVec_mulVec, d.1, mulVec_neg]), by
      have := (d.2.conjTranspose_mul_mul_same inj).smul (inv_pos.2 q0)
      rwa [conjTranspose_eq_transpose_of_trivial, aux_sym_6671.L.aux_sym_9137, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.sub_mul, ← hr, Matrix.one_mul,
        show Φ - Φ * ad L' ℝ c = Φ * (1 - ad L' ℝ c) by rw [Matrix.mul_sub, Matrix.mul_one], ← Matrix.mul_assoc _ Φ, Matrix.neg_mul,
        Matrix.mul_assoc _ _ Φ, ← aux_sym_4369, ← Matrix.mul_assoc, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, k, smul_mul_assoc,
        ← smul_neg, smul_mul_assoc, inv_smul_smul₀ q0.ne'] at this⟩
    refine ⟨J' + w, (aux_lem_2630 h').1.ge ⟨c, m, ((aux_iff_lem_883 m).2 (inj ?_)).symm⟩, by simp [hw]⟩
    have s := (aux_iff_lem_883 (z := J) d).1 rfl
    have t := z' c
    simp only [sub_mulVec, add_mulVec, one_mulVec, mulVec_add, mulVec_sub, hb, hw] at s t ⊢
    linear_combination (norm := module) s + (2 : ℝ) • t

theorem complex_eq_lem_94 (σ : aux_sym_5908) (x y : aux_sym_3583 n ℂ) : S σ x ⬝ᵥ aux_sym_9261 L ℂ *ᵥ S σ y = σ (x ⬝ᵥ aux_sym_9261 L ℂ *ᵥ y) :=
  show (σ ∘ x) ⬝ᵥ aux_sym_9261 L ℂ *ᵥ (σ ∘ y) = _ by simp [aux_sym_9261, mulVec, dotProduct]
theorem complex_eq_lem_756 (x y : aux_sym_3583 n ℝ) : ((x ⬝ᵥ aux_sym_9261 L ℝ *ᵥ y : ℝ) : ℂ) = aux_sym_135 x ⬝ᵥ aux_sym_9261 L ℂ *ᵥ aux_sym_135 y := by simp [aux_sym_135, aux_sym_9261, mulVec, dotProduct]
theorem aux_sym_177 (P : AuxNs2409 L' J' E A ⊤) {φ : Matrix (Fin n) (Fin m) ℤ} (inj : Function.Injective (aux_sym_10798 φ).mulVec)
    (hm : ∀ x y, aux_sym_10798 φ *ᵥ B L' x y = B L (aux_sym_10798 φ *ᵥ x) (aux_sym_10798 φ *ᵥ y)) : ∃ q : ℚ, 0 < q ∧ (aux_sym_833 φ)ᵀ * aux_sym_9261 L ℝ * aux_sym_833 φ = q • aux_sym_9261 L' ℝ := by
  have t := aux_sym_9805 P
  let o : Fin r := ⟨0, P.aux_sym_1814.2⟩
  have hf : B L' (B L' (P.e o) (P.f o)) (P.f o) = -(2 : ℂ) • P.f o := by rw [t.aux_sym_106, t.two]; simp
  obtain ⟨N', a⟩ := complex_eq_lem_472 rfl (t.aux_decl_116 o) hf (t.e0 o)
  obtain ⟨N, b⟩ := complex_eq_lem_472 (hm (P.e o) (P.f o)).symm (by rw [← hm, t.aux_decl_116, mulVec_smul]) (by rw [← hm, hf, mulVec_smul])
    fun z => t.e0 o (inj (z.trans (mulVec_zero _).symm))
  obtain ⟨q, q0, hq⟩ : ∃ q : ℚ, 0 < q ∧ (q : ℂ) * (N' + 4 : ℕ) = (N + 4 : ℕ) := ⟨(N + 4 : ℕ) / (N' + 4 : ℕ), by positivity, by
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))]⟩
  obtain ⟨β, hβ⟩ : ∃ β : aux_sym_3583 m ℂ →ₗ[ℂ] aux_sym_3583 m ℂ →ₗ[ℂ] ℂ, ∀ x y,
      β x y = (aux_sym_10798 φ *ᵥ x) ⬝ᵥ aux_sym_9261 L ℂ *ᵥ aux_sym_10798 φ *ᵥ y - q * x ⬝ᵥ aux_sym_9261 L' ℂ *ᵥ y :=
    ⟨toBilin' ((aux_sym_10798 φ)ᵀ * aux_sym_9261 L ℂ * aux_sym_10798 φ - (q : ℂ) • aux_sym_9261 L' ℂ), fun x y => by
      rw [toBilin'_apply', sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec x, vecMul_transpose, smul_eq_mul]⟩
  have := aux_lem_538 (β := β) (fun x u v => by rw [hβ, hβ, hm, hm, complex_eq_lem_416, complex_eq_lem_416, complex_eq_lem_416, complex_eq_lem_416, aux_eq_lem_8861, aux_eq_lem_8861]; ring) P
    (fun x y => by rw [hβ, hβ, aux_eq_lem_3627, aux_eq_lem_3627 x]) (fun σ x z => LinearMap.ext fun y => by
      rw [← aux_eq_lem_4214 σ y, hβ, ← eq_of_complex_lem_467, ← eq_of_complex_lem_467, complex_eq_lem_94, complex_eq_lem_94, ← map_ratCast σ q, ← map_mul, ← map_sub, ← hβ, z]; simp) (o := o)
    (by rw [hβ, a, b, hq, sub_self])
  refine ⟨q, q0, aux_sym_6671.L.aux_lem_10768 fun u v => ofReal_injective ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, smul_mulVec, dotProduct_smul, Rat.smul_def, ofReal_mul,
    complex_eq_lem_756, complex_eq_lem_756, aux_eq_lem_3172, aux_eq_lem_3172, ofReal_ratCast, ← sub_eq_zero, ← hβ, this, LinearMap.zero_apply]

theorem matrix_linear_map_iff_lem_2 (s : Lie.Sub L (aux_sym_13 U)) : ∃ (m : ℕ) (L' : MatrixSumStruct m) (φ : Matrix (Fin n) (Fin m) ℤ) (ψ : aux_sym_3583 n ℂ →ₗ[ℂ] aux_sym_3583 m ℂ),
    (∀ x y, aux_sym_10798 φ *ᵥ B L' x y = B L (aux_sym_10798 φ *ᵥ x) (aux_sym_10798 φ *ᵥ y)) ∧ (∀ x, aux_sym_7755 x ∈ U ↔ ∃ y, x = φ *ᵥ y) ∧ (∀ x, aux_sym_10798 φ *ᵥ x ∈ aux_sym_13 U) ∧
      (∀ x, ψ (aux_sym_10798 φ *ᵥ x) = x) ∧ (∀ v ∈ aux_sym_13 U, aux_sym_10798 φ *ᵥ ψ v = v) ∧ (∀ σ v, S σ (ψ v) = ψ (S σ v)) ∧ ∀ v, AuxStruct101 E v → AuxStruct101 E (ψ v) := by
  let ι : aux_sym_3583 n ℤ →ₗ[ℤ] aux_sym_3583 n ℂ := ((Int.castAddHom ℂ).compLeft (Fin n)).toIntLinearMap
  have aux_sym_3395 : ∀ x : aux_sym_3583 n ℤ, aux_sym_364 x ∈ aux_sym_13 U ↔ aux_sym_7755 x ∈ U := fun x => by
    rw [← aux_iff_lem_1369, ← aux_lem_1289, show aux_sym_135 (aux_sym_8218 (aux_sym_7755 x)) = aux_sym_364 x from funext fun i => by simp [aux_sym_135, aux_sym_8218, aux_sym_7755, aux_sym_364]]
  obtain ⟨m, L', Θ, a, b, c⟩ := aux_sym_5846 (L' := L) (Λ := (((aux_sym_13 U).restrictScalars ℤ).comap ι).map ι)
    ((IsNoetherian.noetherian _).map _) (by
      rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
      exact ⟨_, show aux_sym_364 (ad L ℤ x *ᵥ y) ∈ aux_sym_13 U by rw [aux_eq_lem_1060]; exact s _ u _ v, aux_eq_lem_1060 x y⟩)
  have d := fun j => (b _).2 ⟨_, congrArg (Θ *ᵥ ·) (aux_eq_lem_14325 j)⟩
  obtain ⟨φ, hφ⟩ := aux_decl_68 (Θ := 1) Θ.mulVecLin fun j => (d j).imp fun x u => (one_mulVec _).trans u.2
  obtain rfl : aux_sym_10798 φ = Θ := ext_iff_mulVec.2 fun v => (one_mulVec _).symm.trans (hφ v)
  have aux_sym_2279 : Function.Injective (aux_sym_364 (n := n)) := fun _ _ e => funext fun i => Int.cast_injective (congrFun e i)
  have la : ∀ x, aux_sym_7755 x ∈ U ↔ ∃ y, x = φ *ᵥ y := fun x => ⟨fun u => ((b _).1 ⟨x, (aux_sym_3395 x).2 u, rfl⟩).imp fun y e =>
    aux_sym_2279 (e.symm.trans (aux_sym_1428 φ y).symm), fun ⟨y, e⟩ => by
      obtain ⟨z, u, v⟩ := (b _).2 ⟨y, rfl⟩
      exact (aux_sym_3395 x).1 (by rw [e, aux_sym_1428, ← v]; exact u)⟩
  obtain ⟨ψ, hψ⟩ := (φ.map (Int.cast : ℤ → ℚ)).mulVecLin.exists_leftInverse_of_injective (eq_bot_iff.2 fun x (u : _ *ᵥ x = 0) => by
    obtain ⟨e, y, e0, aux_sym_2778, y2⟩ := den x
    obtain rfl : y = 0 := a (show aux_sym_10798 φ *ᵥ aux_sym_364 y = aux_sym_10798 φ *ᵥ aux_sym_364 0 by
      rw [y2, mulVec_smul, ← aux_eq_lem_12289, u, ← aux_sym_1428, mulVec_zero]; exact funext fun i => by simp [aux_decl_38, aux_sym_364])
    exact funext fun i => by simpa [aux_sym_7755, e0] using congrFun aux_sym_2778 i)
  have k : ∀ x, (LinearMap.toMatrix' ψ).map (Rat.castHom ℂ) *ᵥ aux_sym_10798 φ *ᵥ x = x := fun x => by
    rw [mulVec_mulVec, show aux_sym_10798 φ = (φ.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℂ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm,
      ← Matrix.map_mul, ← LinearMap.toMatrix'_toLin' (φ.map _), ← LinearMap.toMatrix'_comp, toLin'_apply', hψ]
    simp
  refine ⟨m, L', φ, mulVecLin _, c, la, fun x => ?_, k, fun v u => ?_, fun σ v => (eq_of_matrix_complex_lem_243 σ v _).trans
    (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_ratCast σ _)), fun v u i => show ∑ j, ((_ : ℚ) : ℂ) * v j ∈ E from
      sum_mem fun j _ => mul_mem (SubfieldClass.ratCast_mem E _) (u j)⟩
  · exact aux_sym_6158 (fun j => (d j).elim fun _ u => Set.mem_of_eq_of_mem u.2.symm u.1) x
  · obtain ⟨x, rfl⟩ := (Submodule.span_le (p := LinearMap.range (aux_sym_10798 φ).mulVecLin)).2 (Set.image_subset_iff.2 fun x u => by
      obtain ⟨e, y, e0, aux_sym_2778, y2⟩ := den x
      obtain ⟨z, rfl⟩ := (la y).1 (aux_sym_2778 ▸ U.smul_mem _ u)
      exact (Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 e0)).1 ⟨aux_sym_364 z, (aux_sym_1428 φ z).symm.trans y2⟩) u
    exact congrArg _ (k x)

theorem matrix_iff_lem (h : J ∈ aux_sym_8060 L) (P : AuxNs2409 L J E A U) : ∃ (m : ℕ) (L' : MatrixSumStruct m) (φ : Matrix (Fin n) (Fin m) ℤ), ∃ J' ∈ aux_sym_8060 L',
    (AuxNs79 L L' φ ∧ ad L ℝ (J - aux_sym_833 φ *ᵥ J') * aux_sym_833 φ = 0 ∧ (∀ x, aux_sym_7755 x ∈ U ↔ ∃ y, x = φ *ᵥ y) ∧
      (fun y => J + aux_sym_833 φ *ᵥ (y - J')) '' aux_sym_94 L' J' = {x ∈ aux_sym_94 L J | x - J ∈ aux_sym_4713 U} ∧
      (∃ q : ℚ, 0 < q ∧ (aux_sym_833 φ)ᵀ * aux_sym_9261 L ℝ * aux_sym_833 φ = q • aux_sym_9261 L' ℝ) ∧ ∃ P' : AuxNs2409 L' J' E A ⊤, P'.μ = P.μ ∧ (P.aux_sym_142 → P'.aux_sym_142)) ∧
    Function.Injective (aux_sym_10798 φ).mulVec ∧ (∀ x y, aux_sym_10798 φ *ᵥ B L' x y = B L (aux_sym_10798 φ *ᵥ x) (aux_sym_10798 φ *ᵥ y)) ∧
      (∀ y, aux_sym_10798 φ *ᵥ B L' (aux_sym_135 J') y = B L (aux_sym_135 J) (aux_sym_10798 φ *ᵥ y)) ∧ ∀ v, v ∈ aux_sym_13 U ↔ ∃ x, aux_sym_10798 φ *ᵥ x = v := by
  have t := aux_sym_9805 P
  have s : Lie.Sub L (aux_sym_13 U) := P.gen.1.1
  have aux_sym_5495 := fun σ i => aux_mem_lem_754 σ _ (aux_le_lem_3582 P (aux_mem_lem_1976 i))
  have aux_sym_2417 := fun i => aux_le_lem_3582 P (aux_mem_lem_1644 i)
  have aux_sym_9867 : ∀ w ∈ aux_sym_13 U, B L (aux_sym_135 J) w ∈ aux_sym_13 U := fun w a => (gen P (aux_sym_1508 s s (aux_sym_135 J)) (fun σ i => ⟨aux_sym_5495 σ i,
    Submodule.mem_comap.2 (by rw [aux_sym_4448]; exact Submodule.smul_mem _ _ (aux_sym_5495 σ i))⟩) a).2
  have aux_sym_5619 : ∀ w ∈ aux_sym_13 U, (∀ x ∈ aux_sym_13 U, B L w x = 0) → w = 0 := fun w a b => aux_sym_115 h (aux_mem_lem_754 aux_sym_4629) aux_sym_9867 w a fun x c => by
    have k : ∀ x ∈ aux_sym_13 U, ∀ y, toBilin' (aux_sym_9261 L ℂ) w (B L x y) = 0 := fun x c y => by
      rw [toBilin'_apply', complex_eq_lem_416, ← neg_eq_zero, ← aux_eq_lem_8861, ← complex_eq_lem_416, aux_sym_144, b x c, neg_zero, zero_dotProduct]
    refine (toBilin'_apply' _ _ _).symm.trans (gen P (W := aux_sym_13 U ⊓ LinearMap.ker (toBilin' (aux_sym_9261 L ℂ) w))
      (fun u d v e => ⟨s u d.1 v e.1, k u d.1 v⟩) (fun σ i => ⟨aux_sym_5495 σ i, ?_⟩) c).2
    have := k _ (aux_mem_lem_754 σ _ (aux_le_lem_3582 P (aux_mem_lem_252 (aux_mem_lem_1976 i) (aux_mem_lem_1644 i)))) (S σ (P.e i))
    rw [← aux_eq_lem_8101, t.aux_decl_116, eq_of_complex_lem_864, map_smul, map_ofNat] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  obtain ⟨u, u1, aux_sym_8753⟩ := aux_decl_456 h (aux_mem_lem_754 aux_sym_4629) aux_sym_9867 s aux_sym_9867
  simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at aux_sym_8753
  obtain ⟨m, L', φ, ψ, hm, la, mU, aux_sym_11010, aux_sym_7854, aux_sym_6728, h_step_45538⟩ := matrix_linear_map_iff_lem_2 (E := E) s
  have inj : Function.Injective (aux_sym_10798 φ).mulVec := Function.LeftInverse.injective aux_sym_11010
  obtain ⟨J', aux_sym_5952⟩ := aux_lem_29 ((aux_sym_6728 aux_sym_4629 u).trans (congrArg ψ (sub_eq_zero.1 (aux_sym_5619 _ (sub_mem (aux_mem_lem_754 aux_sym_4629 u u1) u1) fun x a => by
    rw [map_sub, LinearMap.sub_apply, ← aux_sym_8753 x a, ← aux_eq_lem_9623 x, ← aux_eq_lem_8101, ← aux_sym_8753 _ (aux_mem_lem_754 aux_sym_4629 x a), aux_eq_lem_8101, aux_eq_lem_7416, sub_self]))))
  have hj : ∀ y, aux_sym_10798 φ *ᵥ B L' (aux_sym_135 J') y = B L (aux_sym_135 J) (aux_sym_10798 φ *ᵥ y) := fun y => by rw [hm, aux_sym_5952, aux_sym_7854 u u1, aux_sym_8753 _ (mU y)]
  have h' : J' ∈ aux_sym_8060 L' := aux_sym_10658 {()} (Θ := fun _ => aux_sym_10798 φ) h (fun _ _ _ => star_intCast _) (fun _ => hm) (fun _ => hj)
    (fun x a => inj ((a _ (Finset.mem_singleton_self _)).trans (mulVec_zero _).symm)) fun x a => inj ((aux_sym_5619 _ (mU x) fun v b => by
      rw [← aux_sym_7854 v b, ← hm, a, mulVec_zero]).trans (mulVec_zero _).symm)
  have be : ∀ σ i, aux_sym_10798 φ *ᵥ S σ (ψ (P.e i)) = S σ (P.e i) := fun σ i => by rw [aux_sym_6728, aux_sym_7854 _ (aux_sym_5495 σ i)]
  have aux_sym_8407 : ∀ i, aux_sym_10798 φ *ᵥ ψ (P.e i) = P.e i := be (.refl ℂ)
  have aux_sym_6691 := fun i => aux_sym_7854 _ (aux_sym_2417 i)
  have i0 : ∀ x, aux_sym_10798 φ *ᵥ x = 0 → x = 0 := fun x a => inj (a.trans (mulVec_zero _).symm)
  have aux_sym_10448 : ∀ W : Submodule ℂ (aux_sym_3583 m ℂ), Lie.Sub L' W → Lie.Sub L (W.map (aux_sym_10798 φ).mulVecLin) := by
    rintro W w _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
    exact ⟨_, w x a y b, hm x y⟩
  have aux_sym_6869 : ∀ (W : Submodule ℂ (aux_sym_3583 m ℂ)) x, aux_sym_10798 φ *ᵥ x ∈ W.map (aux_sym_10798 φ).mulVecLin → x ∈ W := fun W x ⟨y, a, b⟩ => inj b ▸ a
  have aux_sym_5862 : ∀ x, x ∈ aux_sym_13 (⊤ : aux_sym_5898 m) := fun x => aux_lem_3956.2 fun _ => trivial
  let P' : AuxNs2409 L' J' E A ⊤ := ⟨ψ ∘ P.e, ψ ∘ P.f, P.c, P.μ, P.aux_sym_1814, fun i => ⟨fun z => t.e0 i ((aux_sym_8407 i).symm.trans
      ((congrArg _ z).trans (mulVec_zero _))), fun k => ⟨h_step_45538 _ (t.aux_sym_5495 i) k, h_step_45538 _ (t.aux_sym_2417 i) k⟩,
      (aux_sym_6728 aux_sym_4629 _).trans ((congrArg ψ (t.aux_sym_3644 i)).trans (map_smul _ _ _))⟩, fun i j => ⟨(inj (show _ *ᵥ B L' (B L' (ψ _) (ψ _)) (ψ _) = _ *ᵥ _ • ψ _ by
        rw [hm, hm, mulVec_smul, aux_sym_8407, aux_sym_8407, aux_sym_6691, t.he])).trans (Int.cast_smul_eq_zsmul ℂ _ _),
      fun d => i0 (B L' (ψ _) (ψ _)) (by rw [hm, aux_sym_8407, aux_sym_6691, t.aux_sym_2110 i j d])⟩,
    fun σ i => inj (show _ *ᵥ B L' _ (S σ (ψ _)) = _ *ᵥ _ • S σ (ψ _) by rw [hj, mulVec_smul, be, aux_sym_4448]),
    fun σ i j => i0 (B L' (S σ (B L' (ψ _) (ψ _))) (B L' (ψ _) (ψ _))) (by
      rw [hm, ← eq_of_complex_lem_467, hm, hm, aux_sym_8407, aux_sym_8407, aux_sym_6691, aux_sym_6691]; exact P.tor σ i j), ⟨⟨fun _ _ _ _ => aux_sym_5862 _, fun _ _ => aux_sym_5862 _⟩,
    fun W w x _ => aux_sym_6869 W x (gen P (aux_sym_10448 W w.1) (fun σ i => ⟨_, w.2 σ i, be σ i⟩) (mU x))⟩,
    fun W aux_sym_3055 aux_sym_2416 σ i j => aux_sym_6869 W (B L' (S σ (ψ _)) (ψ _)) (by
      rw [hm, be, aux_sym_8407]; exact P.aux_sym_407 _ (aux_sym_10448 W aux_sym_3055) (fun i => ⟨⟨_, (aux_sym_2416 i).1, aux_sym_8407 i⟩, _, (aux_sym_2416 i).2, aux_sym_6691 i⟩) σ i j)⟩
  obtain ⟨q, q0, hq⟩ := aux_sym_177 P' inj hm
  have aux_sym_2279 : ∀ k, Function.Injective (aux_sym_364 (n := k)) := fun _ _ _ e => funext fun i => Int.cast_injective (congrFun e i)
  have z : ad L ℝ (J - aux_sym_833 φ *ᵥ J') * aux_sym_833 φ = 0 := ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, aux_sym_6328, sub_mulVec, zero_mulVec, sub_eq_zero]
    exact aux_injective_lem_170 (by simp only [aux_eq_lem_7569, aux_eq_lem_3172, ← hm, hj])
  refine ⟨m, L', φ, J', h', ?_, inj, hm, hj, fun v => ⟨fun a => ⟨_, aux_sym_7854 v a⟩, fun ⟨x, a⟩ => by rw [← a]; exact mU x⟩⟩
  exact ⟨⟨(LinearMap.finrank_range_of_inj (f := φ.mulVecLin) fun x y e => aux_sym_2279 _ (inj ((aux_sym_1428 φ x).symm.trans
    ((congrArg aux_sym_364 e).trans (aux_sym_1428 φ y))))).trans (Module.finrank_fin_fun ℤ), fun x => ext_iff_mulVec.2 fun y => aux_sym_2279 _ (by
      simp only [← mulVec_mulVec, aux_eq_lem_1060, aux_sym_1428 φ, hm])⟩, z, la, aux_eq_lem_14501 h h' (fun x y e => aux_injective_lem_170 (inj ((aux_eq_lem_3172 φ x).symm.trans
    ((congrArg aux_sym_135 e).trans (aux_eq_lem_3172 φ y))))) (fun x => ext_iff_mulVec.2 fun y => aux_injective_lem_170 (by simp only [← mulVec_mulVec, aux_eq_lem_7569, aux_eq_lem_3172, hm]))
    z (Rat.cast_pos.2 q0) (hq.trans (Rat.cast_smul_eq_qsmul ℝ _ _).symm) fun x => ⟨fun a => (aux_lem_29 ((aux_sym_6728 aux_sym_4629 _).trans
      (congrArg ψ (aux_eq_lem_7416 x)))).imp fun y e => aux_injective_lem_170 (by rw [aux_eq_lem_3172, e, aux_sym_7854 _ (aux_lem_1289.2 a)]), fun ⟨y, e⟩ => aux_lem_1289.1 (by rw [← e, aux_eq_lem_3172]; exact mU _)⟩,
    ⟨q, q0, hq⟩, P', rfl, fun F σ => (F σ).imp_right fun a i j => ⟨i0 (B L' (S σ (ψ _)) (ψ _)) (by rw [hm, be, aux_sym_8407]; exact (a i j).1),
      i0 (B L' (S σ (ψ _)) (ψ _)) (by rw [hm, be, aux_sym_6691]; exact (a i j).2)⟩⟩
theorem aux_lem_28615 : matrixDef_56 := fun _ _ _ h _ _ _ _ P _ =>
  let ⟨m, L', φ, J', a, b, _⟩ := matrix_iff_lem h P
  ⟨m, L', φ, J', a, b⟩

end aux_sym_6671.LT.A
