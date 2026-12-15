import Proofs.ArtinGalois.CoreArithmeticNs2522IdealNormIdeal
import Proofs.WittSubspace.CoreArithmeticNs2522AbsExists240
import Proofs.PolynomialRings.CoreArithmeticNs2522DiffEq102
import Proofs.WittSubspace.AbelianHeightsNs252NormInfPlace

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K PolynomialRingsNs410 Height Module

variable {g k N c c' : ℕ} {L κ : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Fintype κ] {δ ω : κ → L} {i : L →+* ℂ}
  {X : PolynomialRingsNs1366 g k ⊤} (D : X.ArtinGaloisNs2066 N i) {a a' : V (Fin g)} {p y : MatrixLinearNs1568 (Fin g) N → L}

private theorem card_prod_mem_of_matrix_lem {α : Type} {Ω : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (PolynomialRingsStruct384 (Fin g))} {q : ℕ}
    {F : α → V (Fin g) → ℂ} (h : ∀ s, MatrixLinearNs1424 Ω Λ q (F s)) (t : Finset α) :
    MatrixLinearNs1424 Ω Λ (t.card * q) fun a => ∏ s ∈ t, F s a := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨⟨fun _ => 1, differentiable_const _, fun a => by simp [ex]⟩, fun l _ => funext fun a => by simp [mvpoly_poly_eq_lem_4, ex]⟩
  | insert s t hs ih =>
    simp only [Finset.prod_insert hs, Finset.card_insert_of_notMem hs, add_mul, one_mul, add_comm (_ * q)]
    exact (h s).mul ih

open Classical in
private noncomputable def extend_2 {β : Type} (J : {s : L ≃ₐ[ℚ] L // s ≠ 1} → β) (b : β) (s : L ≃ₐ[ℚ] L) : β :=
  if h : s = 1 then b else J ⟨s, h⟩

omit [IsGalois ℚ L] in
open Classical in
private theorem prod_eq_lem_426 {β : Type} (F : (L ≃ₐ[ℚ] L) → β → ℂ) (J : {s : L ≃ₐ[ℚ] L // s ≠ 1} → β) (b : β) :
    ∏ s, F s (extend_2 J b s) = F 1 b * ∏ s, F s.1 (J s) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ 1, extend_2, dite_eq_left rfl]
  exact congrArg _ (Finset.prod_congr rfl fun s _ => by rw [extend_2, dite_eq_right s.2])

namespace PolynomialRingsNs1366.ArtinGaloisNs2066

theorem finrank_prod_eq_lem_10 (u : L ≃ₐ[ℚ] L) (J : (L ≃ₐ[ℚ] L) → MatrixLinearNs1568 (Fin g) N) :
    MatrixLinearNs1424 X.Ω X.lattice (finrank ℚ L * N ^ 2) fun a => ∏ s, D.form (u * s) (J s) a := by
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  exact card_prod_mem_of_matrix_lem (fun s => D.matrix_linear_eq_lem_3130 (u * s) (J s)) _

omit [Fintype κ] in
theorem finrank_eq_lem_286 (δ : κ → L) (v) : MatrixLinearNs1424 X.Ω X.lattice (finrank ℚ L * N ^ 2) (D.trace δ v) := by
  have := (submoduleMatrixDef_4 X.Ω X.lattice (finrank ℚ L * N ^ 2)).sum_mem (t := Finset.univ) fun u _ =>
    (submoduleMatrixDef_4 _ _ _).smul_mem (i (u (δ v.1))) (D.finrank_prod_eq_lem_10 u v.2)
  convert this using 1
  refine Iff.of_eq (congrArg _ (funext fun a => ?_))
  simp [trace]

omit [Fintype κ] in
theorem artin_galois_prop_lem_2316 (δ : κ → L) (hp : ∀ s : L ≃ₐ[ℚ] L, PolynomialRingsRepresentsNs i (s ∘ p) fun b => D.form s b a) :
    PolynomialRingsRepresentsNs (algebraMap ℚ ℂ) (matrixProdDef δ p) (D.trace δ · a) := by
  choose e e₀ he using hp
  refine ⟨∏ s, e s, Finset.prod_ne_zero_iff.2 fun s _ => e₀ s, funext fun v => ?_⟩
  have h : algebraMap ℚ ℂ (matrixProdDef δ p v) = i (algebraMap ℚ L (matrixProdDef δ p v)) := by simp
  rw [Pi.smul_apply, Function.comp_apply, h, matrixProdDef, trace_eq_sum_automorphisms, map_sum, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [fun s b => congrFun (he s) b, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Finset.prod_mul_distrib,
    map_mul, map_prod, AlgEquiv.mul_apply]
  rw [← Equiv.prod_comp (Equiv.mulLeft u) e]
  exact mul_left_comm _ _ _

private noncomputable def matrixDef_594 (a : V (Fin g)) (u : L ≃ₐ[ℚ] L) :
    Matrix ((L ≃ₐ[ℚ] L) → MatrixLinearNs1568 (Fin g) N) (Option (Fin g)) ℂ :=
  matrixDerivDef_6 (fun J x => ∏ s, D.form (u * s) (J s) x) a

omit [Fintype κ] in
private theorem artin_galois_prop_of_matrix_sum_lem_2 (δ : κ → L) (a : V (Fin g)) : matrixDerivDef_6 (D.trace δ) a =
    Matrix.of fun v j => ∑ u : L ≃ₐ[ℚ] L, i (u (δ v.1)) * D.matrixDef_594 a u v.2 j := by
  ext v j
  exact sum_eq_lem_766 (φ := fun u (v : κ × ((L ≃ₐ[ℚ] L) → MatrixLinearNs1568 (Fin g) N)) x => ∏ s, D.form (u * s) (v.2 s) x)
    (fun u v => (D.finrank_prod_eq_lem_10 u v.2).1) (fun u v => i (u (δ v.1))) a v j

omit [IsGalois ℚ L] in
open Classical in
private theorem prod_ne_zero_lem_62 (N₀ : N ≠ 0) (a : V (Fin g)) : ∃ e : ℂ, e ≠ 0 ∧ ∀ J I,
    IsSubmoduleMatrixDetExistsPred2 (D.matrixDef_594 a 1) (fun t => extend_2 J (I t)) =
      (∏ s, D.form s.1 (J s) a) ^ (g + 1) * (e * tangent_2 N X.Ω ((N : ℝ) • a) I) := by
  obtain ⟨e, e₀, he⟩ := polynomial_rings_ne_zero_lem_388 X.absDef_314 N₀ a
  refine ⟨e, e₀, fun J I => ?_⟩
  have h := congrFun (polynomial_rings_eq_lem_1698 (fun b => (D.matrix_linear_eq_lem_3130 1 b).1)
    (card_prod_mem_of_matrix_lem (fun s => D.matrix_linear_eq_lem_3130 s.1 (J s)) Finset.univ).1 a) I
  rw [show D.form 1 = fun b x => core_arithmetic_nonempty_lem N X.Ω ((N : ℝ) • x) b from funext₂ D.core_arithmetic_eq_zero_lem_866, he] at h
  refine Eq.trans (congrArg Matrix.det ?_) h
  ext t j
  simp only [matrixDef_594, matrixDerivDef_6, Matrix.submatrix_apply, Matrix.of_apply, one_mul, ← D.core_arithmetic_eq_zero_lem_866,
    fun x => prod_eq_lem_426 fun s b => D.form s b x]

theorem artin_galois_ne_zero_lem_294 (h : WittSubspaceNs712 c δ ω) (N₀ : N ≠ 0) (hN : Even N) (ne : ∀ s, ∃ b, D.form s b a ≠ 0) :
    IsSubmoduleMatrixDetExistsPred2 (matrixDerivDef_6 (D.trace δ) a) ≠ 0 := by
  classical
  choose J matrix_eq_zero_lem_168 using ne
  obtain ⟨e, e₀, he⟩ := D.prod_ne_zero_lem_62 N₀ a
  obtain ⟨I, hI⟩ := Function.ne_iff.1 (polynomial_rings_eq_lem_924 N₀ hN X.Ω X.absDef_314 ((N : ℝ) • a))
  rw [artin_galois_prop_of_matrix_sum_lem_2]
  refine h.sum_ne_zero_of_matrix_lem_4 i (Function.ne_iff.2 ⟨fun t => extend_2 (fun s => J s.1) (I t), ?_⟩)
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun s _ => matrix_eq_zero_lem_168 s)) (mul_ne_zero e₀ hI)

omit [IsGalois ℚ L] in
private theorem sum_prod_eq_lem_70 (h : WittSubspaceNs712 c δ ω) (J a) :
    ∑ j, i (ω j) * D.trace δ (j, J) a = ∏ s, D.form s (J s) a := by
  classical
  have key (u : L ≃ₐ[ℚ] L) : ∑ j, i (ω j) * i (u (δ j)) = if u = 1 then 1 else 0 := by
    refine (h.sum_eq i (i.comp u)).trans (if_congr ⟨fun e => AlgEquiv.ext fun x => ?_, fun e => ?_⟩ rfl rfl)
    · exact i.injective (DFunLike.congr_fun e x).symm
    · rw [e]
      rfl
  simp only [trace, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, key]

omit [IsGalois ℚ L] in
theorem artin_galois_eq_lem_4056 (h : WittSubspaceNs712 c δ ω) (ne : ∀ s, ∃ b, D.form s b a ≠ 0) {z : ℂ}
    (e : (D.trace δ · a) = z • (D.trace δ · a')) :
    ∃ z' : ℂ, core_arithmetic_nonempty_lem N X.Ω ((N : ℝ) • a) = z' • core_arithmetic_nonempty_lem N X.Ω ((N : ℝ) • a') := by
  classical
  choose J matrix_eq_zero_lem_168 using ne
  have E₀ : ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, D.form s.1 (J s) a ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => matrix_eq_zero_lem_168 s
  refine ⟨z * (∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, D.form s.1 (J s) a') / ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, D.form s.1 (J s) a,
    funext fun b => ?_⟩
  have h₁ := D.sum_prod_eq_lem_70 h (extend_2 (fun s => J s.1) b) a
  simp only [fun v => congrFun e v, Pi.smul_apply, smul_eq_mul, mul_left_comm _ z, ← Finset.mul_sum,
    D.sum_prod_eq_lem_70 h, prod_eq_lem_426 fun s b => D.form s b a, prod_eq_lem_426 fun s b => D.form s b a', D.core_arithmetic_eq_zero_lem_866] at h₁
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff E₀, ← h₁]
  ring

theorem log_height_finrank_card_le_lem_6 (h : WittSubspaceNs712 c δ ω) (N₀ : N ≠ 0) (hN : Even N) (wittSubspaceDef_534 : LogHeightFinrankMatrixStruct g N c')
    (hy : PolynomialRingsRepresentsNs i y (matrixMatrixDef_44 N X.Ω)) (hp : ∀ s : L ≃ₐ[ℚ] L, PolynomialRingsRepresentsNs i (s ∘ p) fun b => D.form s b a) {π}
    (hπ : PolynomialRingsRepresentsNs (algebraMap ℚ ℂ) π (IsSubmoduleMatrixDetExistsPred2 (matrixDerivDef_6 (D.trace δ) a))) :
    logHeight y / finrank ℚ L - (c' + (g + 1) * ((Fintype.card κ + finrank ℚ L) * c) : ℕ) +
      (g + 1) * logHeight (matrixProdDef δ p) ≤ logHeight π := by
  classical
  rw [artin_galois_prop_of_matrix_sum_lem_2] at hπ
  obtain ⟨Y, ⟨u, u₀, hu⟩, hY⟩ := h.log_height_finrank_le_of_galois_matrix_lem i (D.matrixDef_594 a) hπ
  obtain ⟨e, e₀, he⟩ := D.prod_ne_zero_lem_62 N₀ a
  have hx : PolynomialRingsRepresentsNs i p (core_arithmetic_nonempty_lem N X.Ω ((N : ℝ) • a)) := by simpa only [D.core_arithmetic_eq_zero_lem_866] using! hp 1
  choose f f₀ hf using hp
  have t₀ := polynomial_rings_eq_lem_924 N₀ hN X.Ω X.absDef_314 ((N : ℝ) • a)
  have p₀ : p ≠ 0 := by
    rintro rfl
    obtain ⟨r, -, hr⟩ := hx
    refine t₀ (funext fun I => Matrix.det_eq_zero_of_column_eq_zero none fun t => ?_)
    simpa [core_arithmetic_nonempty_lem] using congrFun hr (I t)
  obtain ⟨b, hb⟩ := Function.ne_iff.1 p₀
  let E (J : {s : L ≃ₐ[ℚ] L // s ≠ 1} → MatrixLinearNs1568 (Fin g) N) : L :=
    ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, s.1 (p (J s))
  have E₀ : E (fun _ => b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by simpa using hb
  have F₀ : ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, f s.1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => f₀ s
  have h₁ (J I) : u * i (Y fun t => extend_2 J (I t)) =
      ((∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, f s.1) * i (E J)) ^ (g + 1) * (e * tangent_2 N X.Ω ((N : ℝ) • a) I) := by
    refine (congrFun hu _).symm.trans ((he J I).trans ?_)
    simp only [fun s b => congrFun (hf s) b, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Finset.prod_mul_distrib,
      E, map_prod]
  let w (I : Option (Fin g) → MatrixLinearNs1568 (Fin g) N) : L := (Y fun t => extend_2 (fun _ => b) (I t)) / E (fun _ => b) ^ (g + 1)
  have h₂ (I) : tangent_2 N X.Ω ((N : ℝ) • a) I =
      u / ((∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, f s.1) ^ (g + 1) * e) * i (w I) := by
    have := (map_ne_zero i).2 E₀
    rw [map_div₀, map_pow, div_mul_div_comm, h₁, mul_pow]
    field_simp
  have w₀ : w ≠ 0 := fun z => t₀ (funext fun I => by simp [h₂, z])
  have h₃ (J I) : (Y fun t => extend_2 J (I t)) = (E ^ (g + 1)) J * w I := by
    refine i.injective (mul_left_cancel₀ u₀ ?_)
    rw [h₁, h₂, map_mul, Pi.pow_apply, map_pow, mul_pow]
    field_simp
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have h₄ : logHeight E + logHeight p = finrank ℚ L * logHeight p := by
    have k (s : L ≃ₐ[ℚ] L) : logHeight (fun b => s (p b)) = logHeight p :=
      (div_left_inj' d₀.ne').1 (LinearRecurrenceNs142.AbelianHeightsNs252.log_height_finrank_eq_lem_24 (s : L →+* L) p)
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
      Fintype.sum_eq_add_sum_subtype_ne _ 1, add_comm,
      logHeight_fun_prod_eq (x := fun (s : {s : L ≃ₐ[ℚ] L // s ≠ 1}) b => s.1 (p b))
        fun s => Function.ne_iff.2 ⟨b, by simpa using hb⟩]
    simp only [k]
  have h₅ := logHeight_comp_le (fun (q : (_ → MatrixLinearNs1568 (Fin g) N) × (_ → MatrixLinearNs1568 (Fin g) N)) t => extend_2 q.1 (q.2 t)) Y
  simp only [Function.comp_def, h₃] at h₅
  rw [logHeight_fun_mul_eq (Function.ne_iff.2 ⟨fun _ => b, pow_ne_zero _ E₀⟩) w₀, logHeight_pow] at h₅
  have h₆ := wittSubspaceDef_534 L i X.Ω _ y p w X.absDef_314 hy hx ⟨_, div_ne_zero u₀ (mul_ne_zero (pow_ne_zero _ F₀) e₀), funext h₂⟩
  have h₇ := mul_le_mul_of_nonneg_left (h.log_height_finrank_le_of_galois_lem p) (show (0 : ℝ) ≤ finrank ℚ L * (g + 1) by positivity)
  rw [sub_add_eq_add_sub, sub_le_iff_le_add, ← le_sub_iff_add_le, div_le_iff₀ d₀]
  rw [Fintype.card_option, Fintype.card_fin] at hY
  push_cast at h₅ h₇ hY ⊢
  linear_combination h₅ + h₆ + h₇ + hY - (g + 1) * h₄

end PolynomialRingsNs1366.ArtinGaloisNs2066

end CoreArithmeticNs2522
