import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearNs396Part2
import Proofs.ArtinGalois.CoreArithmeticNs2522WittSubspaceEqPart2
import Proofs.PolynomialRings.CoreArithmeticNs2522DiffEq102Part2
import Proofs.WittSubspace.CoreArithmeticNs2522AbsExists240Part2
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522LogHeightFinrank

section

open ExplicitBounds.WittSubspaceNs914 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Height Module

variable {g k N c c' : ℕ} {L κ : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Fintype κ]
    {δ ω : κ → L} {i : L →+* ℂ}
  {X : PolynomialRingsNs1366 g k ⊤} (D : X.ArtinGaloisNs2066 N i) {a a' : MatrixStruct42 (Fin g)}
    {p y : CoreArithmeticStruct10 (Fin g) N → L}

private theorem card_prod_mem_of_matrix_lem {α : Type} {Ω : Matrix (Fin g) (Fin g) ℂ}
    {Λ : AddSubgroup (WittSubspaceStruct296 (Fin g))} {q : ℕ}
    {F : α → MatrixStruct42 (Fin g) → ℂ} (h : ∀ s, MatrixLinearNs1424 Ω Λ q (F s)) (t : Finset α) :
    MatrixLinearNs1424 Ω Λ (t.card * q) fun a => ∏ s ∈ t, F s a := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨⟨fun _ => 1, differentiable_const _, fun a => by
      simp [wittSubspaceDef_304]⟩, fun l _ => funext fun a => by simp [complex_analytic_prop_lem_48, wittSubspaceDef_304]⟩
  | insert s t hs ih =>
    simp only [Finset.prod_insert hs, Finset.card_insert_of_notMem hs, add_mul, one_mul,
      add_comm (_ * q)]
    exact (h s).mul ih

open Classical in
private noncomputable def extend_2 {β : Type} (J : {s : L ≃ₐ[ℚ] L // s ≠ 1} →
    β) (b : β) (s : L ≃ₐ[ℚ] L) : β :=
  if h : s = 1 then b else J ⟨s, h⟩

omit [IsGalois ℚ L] in
open Classical in
private theorem prod_eq_lem_426 {β : Type} (F : (L ≃ₐ[ℚ] L) → β → ℂ) (J : {s : L ≃ₐ[ℚ] L // s ≠ 1} →
    β) (b : β) :
    ∏ s, F s (extend_2 J b s) = F 1 b * ∏ s, F s.1 (J s) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ 1, extend_2, dite_eq_left rfl]
  exact congrArg _ (Finset.prod_congr rfl fun s _ => by rw [extend_2, dite_eq_right s.2])

namespace PolynomialRingsNs1366.ArtinGaloisNs2066

theorem finrank_prod_eq_lem_10 (u : L ≃ₐ[ℚ] L) (J : (L ≃ₐ[ℚ] L) → CoreArithmeticStruct10 (Fin g) N) :
    MatrixLinearNs1424 X.Ω X.lattice (finrank ℚ L * N ^ 2) fun a => ∏ s, D.form (u * s) (J s) a := by
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  exact card_prod_mem_of_matrix_lem (fun s => D.matrix_linear_eq_lem_3130 (u * s) (J s)) _

omit [Fintype κ] in
theorem finrank_eq_lem_286 (δ : κ → L) (v) :
    MatrixLinearNs1424 X.Ω X.lattice (finrank ℚ L * N ^ 2) (D.trace δ v) := by
  have := (submoduleMatrixDef_4 X.Ω X.lattice (finrank ℚ L * N ^ 2)).sum_mem (t := Finset.univ) fun u _ =>
    (submoduleMatrixDef_4 _ _ _).smul_mem (i (u (δ v.1))) (D.finrank_prod_eq_lem_10 u v.2)
  convert this using 1
  refine Iff.of_eq (congrArg _ (funext fun a => ?_))
  simp [trace]

omit [Fintype κ] in
theorem artin_galois_prop_lem_2316 (δ : κ → L) (hp : ∀ s : L ≃ₐ[ℚ] L, PolynomialRingsRepresentsNs i (s ∘ p) fun b =>
    D.form s b a) :
    PolynomialRingsRepresentsNs (algebraMap ℚ ℂ) (matrixProdDef δ p) (D.trace δ · a) := by
  choose e e₀ he using hp
  refine ⟨∏ s, e s, Finset.prod_ne_zero_iff.2 fun s _ => e₀ s, funext fun v => ?_⟩
  have h : algebraMap ℚ ℂ (matrixProdDef δ p v) = i (algebraMap ℚ L (matrixProdDef δ p v)) := by simp
  rw [Pi.smul_apply, Function.comp_apply, h, matrixProdDef, trace_eq_sum_automorphisms, map_sum,
    smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [fun s b => congrFun (he s) b, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    Finset.prod_mul_distrib,
    map_mul, map_prod, AlgEquiv.mul_apply]
  rw [← Equiv.prod_comp (Equiv.mulLeft u) e]
  exact mul_left_comm _ _ _

private noncomputable def matrixDef_594 (a : MatrixStruct42 (Fin g)) (u : L ≃ₐ[ℚ] L) :
    Matrix ((L ≃ₐ[ℚ] L) → CoreArithmeticStruct10 (Fin g) N) (Option (Fin g)) ℂ :=
  matrixDerivDef_6 (fun J x => ∏ s, D.form (u * s) (J s) x) a

omit [Fintype κ] in
private theorem artin_galois_prop_of_matrix_sum_lem_2 (δ : κ → L) (a : MatrixStruct42 (Fin g)) : matrixDerivDef_6 (D.trace δ) a =
    Matrix.of fun v j => ∑ u : L ≃ₐ[ℚ] L, i (u (δ v.1)) * D.matrixDef_594 a u v.2 j := by
  ext v j
  exact sum_eq_lem_766 (φ := fun u (v : κ × ((L ≃ₐ[ℚ] L) → CoreArithmeticStruct10 (Fin g) N)) x => ∏ s,
    D.form (u * s) (v.2 s) x)
    (fun u v => (D.finrank_prod_eq_lem_10 u v.2).1) (fun u v => i (u (δ v.1))) a v j

omit [IsGalois ℚ L] in
open Classical in
private theorem prod_ne_zero_lem_62 (N₀ : N ≠ 0) (a : MatrixStruct42 (Fin g)) :
    ∃ e : ℂ, e ≠ 0 ∧ ∀ J I,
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

theorem artin_galois_ne_zero_lem_294 (h : WittSubspaceNs712 c δ ω) (N₀ : N ≠ 0) (hN : Even N) (ne : ∀ s, ∃ b,
    D.form s b a ≠ 0) :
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
    refine (h.sum_eq i (i.comp u)).trans (if_congr ⟨fun e => AlgEquiv.ext fun x => ?_, fun e =>
      ?_⟩ rfl rfl)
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
  have E₀ : ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, D.form s.1 (J s) a ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun s _ => matrix_eq_zero_lem_168 s
  refine ⟨z * (∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1},
    D.form s.1 (J s) a') / ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, D.form s.1 (J s) a,
    funext fun b => ?_⟩
  have h₁ := D.sum_prod_eq_lem_70 h (extend_2 (fun s => J s.1) b) a
  simp only [fun v => congrFun e v, Pi.smul_apply, smul_eq_mul, mul_left_comm _ z, ← Finset.mul_sum,
    D.sum_prod_eq_lem_70 h, prod_eq_lem_426 fun s b => D.form s b a, prod_eq_lem_426 fun s b => D.form s b a',
      D.core_arithmetic_eq_zero_lem_866] at h₁
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff E₀, ← h₁]
  ring

theorem log_height_finrank_card_le_lem_6 (h : WittSubspaceNs712 c δ ω) (N₀ : N ≠ 0) (hN : Even N) (wittSubspaceDef_534 : LogHeightFinrankMatrixStruct g N c')
    (hy : PolynomialRingsRepresentsNs i y (matrixMatrixDef_44 N X.Ω)) (hp : ∀ s : L ≃ₐ[ℚ] L, PolynomialRingsRepresentsNs i (s ∘ p) fun b =>
      D.form s b a) {π}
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
  let E (J : {s : L ≃ₐ[ℚ] L // s ≠ 1} → CoreArithmeticStruct10 (Fin g) N) : L :=
    ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, s.1 (p (J s))
  have E₀ : E (fun _ => b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by simpa using hb
  have F₀ : ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, f s.1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => f₀ s
  have h₁ (J I) : u * i (Y fun t => extend_2 J (I t)) =
      ((∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, f s.1) * i (E J)) ^ (g + 1) *
        (e * tangent_2 N X.Ω ((N : ℝ) • a) I) := by
    refine (congrFun hu _).symm.trans ((he J I).trans ?_)
    simp only [fun s b => congrFun (hf s) b, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      Finset.prod_mul_distrib,
      E, map_prod]
  let w (I : Option (Fin g) → CoreArithmeticStruct10 (Fin g) N) : L :=
    (Y fun t => extend_2 (fun _ => b) (I t)) / E (fun _ => b) ^ (g + 1)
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
      (div_left_inj' d₀.ne').1 (log_height_finrank_eq_lem_44 (s : L →+* L) p)
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, ← nsmul_eq_mul,
      ← Finset.card_univ, ← Finset.sum_const,
      Fintype.sum_eq_add_sum_subtype_ne _ 1, add_comm,
      logHeight_fun_prod_eq (x := fun (s : {s : L ≃ₐ[ℚ] L // s ≠ 1}) b => s.1 (p b))
        fun s => Function.ne_iff.2 ⟨b, by simpa using hb⟩]
    simp only [k]
  have h₅ := logHeight_comp_le (fun (q : (_ → CoreArithmeticStruct10 (Fin g) N) × (_ →
    CoreArithmeticStruct10 (Fin g) N)) t => extend_2 q.1 (q.2 t)) Y
  simp only [Function.comp_def, h₃] at h₅
  rw [logHeight_fun_mul_eq (Function.ne_iff.2 ⟨fun _ => b, pow_ne_zero _ E₀⟩) w₀,
    logHeight_pow] at h₅
  have h₆ := wittSubspaceDef_534 L i X.Ω _ y p w X.absDef_314 hy hx ⟨_,
    div_ne_zero u₀ (mul_ne_zero (pow_ne_zero _ F₀) e₀), funext h₂⟩
  have h₇ := mul_le_mul_of_nonneg_left (h.log_height_finrank_le_of_galois_lem p) (show (0 : ℝ) ≤ finrank ℚ L *
    (g + 1) by positivity)
  rw [sub_add_eq_add_sub, sub_le_iff_le_add, ← le_sub_iff_add_le, div_le_iff₀ d₀]
  rw [Fintype.card_option, Fintype.card_fin] at hY
  push_cast at h₅ h₇ hY ⊢
  linear_combination h₅ + h₆ + h₇ + hY - (g + 1) * h₄

end PolynomialRingsNs1366.ArtinGaloisNs2066

end CoreArithmeticNs2522

end

section

open ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Height Module

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {g k N c r d n : ℕ}

theorem PolynomialRingsNs1366.ArtinGaloisNs3030.ncard_abs_le_of_finrank_lem (matrix_linear_dvd_of_ideal_prime_lem : WittSubspaceNs424.PolynomialRingsNs780 e C) (wittSubspaceDef_534 : LogHeightFinrankMatrixStruct g N c)
    (N₀ : N ≠ 0) (hN : 8 ∣ N)
    {X : PolynomialRingsNs1366 g k ⊤} (sep : X.ArtinGaloisNs3030 r) (r₀ : r ≠ 0) (hd : d = coreArithmeticDef_2762 g k N)
    (hn : n = artinGaloisDef_554 g k N d) (hr : (artinGaloisDef_1532 e N d n).factorial ∣ r) :
      X.finrank_abs_zmod_ne_zero_lem.encard ≤ ((2 * 3 ^ artinGaloisDef_1114 g d n c
      (∑ m ∈ Finset.range (coreArithmeticDef_2918 e n (coreArithmeticDef_2118 n * d + 1)),
        C m 1) + 1) ^ n * (k * N * k) ^ (2 * g) : ℕ) := by
  classical
  have even : Even N := even_iff_two_dvd.2 ((by norm_num : 2 ∣ 8).trans hN)
  obtain ⟨L, _, _, _, i, deg, ⟨D⟩⟩ := X.GaloisFinrankStruct N₀ even
  rw [← hd] at deg
  have d₀ : 0 < finrank ℚ L := finrank_pos
  obtain ⟨δ, ω, frame⟩ := finrank_prop_lem_4 L
  have hF : coreArithmeticDef_418 (finrank ℚ L) ≤ coreArithmeticDef_418 d := by
    unfold coreArithmeticDef_418
    gcongr
  choose a ha using fun m : X.finrank_abs_zmod_ne_zero_lem => QuotientAddGroup.mk_surjective m.1
  choose p hp using D.value
  have point (b) (hb) : PolynomialRingsRepresentsNs i (p b hb) (core_arithmetic_nonempty_lem N X.Ω ((N : ℝ) • wittSubspaceDef_998 b)) :=
    (hp b hb 1).imp fun _ h => ⟨h.1, (funext (D.core_arithmetic_eq_zero_lem_866 · (wittSubspaceDef_998 b))).symm.trans h.2⟩
  have ne (b : WittSubspaceStruct296 (Fin g)) (hb : (b : WittSubspaceStruct296 (Fin g) ⧸ X.lattice) ∈ X.finrank_abs_zmod_ne_zero_lem) (s) :
    ∃ l, D.form s l (wittSubspaceDef_998 b) ≠ 0 := by
    obtain ⟨κ, -, h⟩ := point b hb
    obtain ⟨κ', inf_place_fld_8, h'⟩ := hp b hb s
    obtain ⟨l, hl⟩ := Function.ne_iff.1 (abs_ne_zero_lem_314 X.absDef_314 even N₀ ((N : ℝ) • wittSubspaceDef_998 b))
    exact ⟨l, (congrFun h' l).trans_ne (mul_ne_zero inf_place_fld_8 fun z => hl (by
      simpa [h] using .inr (by simpa using z)))⟩
  have zero : ((0 : WittSubspaceStruct296 (Fin g)) : WittSubspaceStruct296 (Fin g) ⧸ X.lattice) ∈ X.finrank_abs_zmod_ne_zero_lem :=
    fun σ => map_zero _
  have hy : PolynomialRingsRepresentsNs i (p 0 zero) (matrixMatrixDef_44 N X.Ω) := by
    convert point 0 zero using 1
    funext b
    rw [witt_subspace_eq_lem_3402 X.absDef_314, show wittSubspaceDef_998 (0 : WittSubspaceStruct296 (Fin g)) = 0 by
      ext <;> simp [wittSubspaceDef_998]]
    simp [complex_analytic_prop_lem_48, matrixMatrixDef_44, wittSubspaceDef_82, matrix_linear_ne_zero_lem_794]
  choose J matrix_eq_zero_lem_168 using ne 0 zero
  have hE := D.finrank_prod_eq_lem_10 1 J
  simp only [one_mul] at hE
  have E₀ : (fun x => ∏ s, D.form s (J s) x) ≠ 0 :=
    fun z => Finset.prod_ne_zero_iff.2 (fun s _ => matrix_eq_zero_lem_168 s) (congrFun z _)
  have hS (x) (hx : ∏ s, D.form s (J s) x ≠ 0) : x ∈ {x | ∀ s, ∃ b, D.form s b x ≠ 0} := fun s =>
    ⟨_, Finset.prod_ne_zero_iff.1 hx s (Finset.mem_univ s)⟩
  have theta := D.finrank_eq_lem_286 δ
  have mem (m : X.finrank_abs_zmod_ne_zero_lem) : (a m : WittSubspaceStruct296 (Fin g) ⧸ X.lattice) ∈ X.finrank_abs_zmod_ne_zero_lem := ha m ▸ m.2
  have card : Fintype.card ((Fin (finrank ℚ L) ⊕ Fin (finrank ℚ L)) × ((L ≃ₐ[ℚ] L) →
    CoreArithmeticStruct10 (Fin g) N)) ≤ n := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, log_height_exp_card_exists_lem,
      Fintype.card_eq_nat_card,
      IsGalois.card_aut_eq_finrank, hn, artinGaloisDef_554, add_assoc]
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by positivity) deg)).trans le_self_add
  set h := logHeight (p 0 zero) / finrank ℚ L with hh
  have h₀ : 0 ≤ h := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have low (b) (hb) :
    logHeight (matrixProdDef δ (p b hb)) ≤ d * h + ((4 ^ g + 1) * d + d * coreArithmeticDef_418 d : ℕ) := by
    have h₁ := frame.log_height_finrank_le_of_galois_lem (p b hb)
    have h₂ := log_height_finrank_le_lem_12 X.absDef_314 N₀ hN (by
      obtain ⟨m, m₀, hm⟩ := complex_analytic_ne_zero_lem_14 b
      obtain ⟨l, hl⟩ := complex_analytic_iff_lem_10.1 hm
      exact_mod_cast core_arithmetic_prop_lem_2516 (a := wittSubspaceDef_998 b) ⟨m, l, m₀, .trans (by
        ext <;> simp [wittSubspaceDef_998]) hl⟩ N) (point b hb) hy
    have h₃ : logHeight (p 0 zero) ≤ d * h := by
      rw [← div_mul_cancel₀ (logHeight (p 0 zero)) (Nat.cast_ne_zero.2 d₀.ne'), mul_comm]
      gcongr
    have h₄ := Nat.cast_le (α := ℝ).2 (add_le_add (Nat.mul_le_mul_left (4 ^ g + 1) deg)
      (Nat.mul_le_mul deg hF))
    rw [Nat.cast_add] at h₄
    linarith
  have key := witt_subspace_prop_of_mvpoly_poly_lem_158 matrix_linear_dvd_of_ideal_prime_lem (n := n) (r := coreArithmeticDef_2118 n * d + 1) (p := fun (x : {x | ∀ s, ∃ b,
    D.form s b x ≠ 0}) l =>
      D.trace δ l x) (fun x => matrixDerivDef_6 (D.trace δ) x) (PolynomialRingsNs1366.abelian_heights_eq_lem_124 theta hE E₀ hS)
    (fun j Q hQ z x => deriv_sum_eq_zero_of_mvpoly_poly_lem_22 (fun l => (theta l).1) hQ
      (PolynomialRingsNs1366.mvpoly_poly_eq_zero_lem_22 theta hE E₀ hQ fun x hx => z ⟨x, hS x hx⟩) x)
    (fun x => D.artin_galois_ne_zero_lem_294 frame N₀ even x.2)
    (fun f => (PolynomialRingsNs1366.mvpoly_poly_ne_zero_lem_38 theta (by positivity) f).imp fun _ q =>
      ⟨q.1, q.2.1, fun x => q.2.2 x⟩) card
    (by
      rw [hn, artinGaloisDef_554]
      refine le_trans ?_ (le_add_self.trans le_self_add)
      unfold wittSubspaceDef_174
      gcongr) (hn ▸ le_add_self)
    (t := fun b : {b : WittSubspaceStruct296 (Fin g) // (b : WittSubspaceStruct296 (Fin g) ⧸ X.lattice) ∈ X.finrank_abs_zmod_ne_zero_lem} =>
      ⟨wittSubspaceDef_998 b, ne b b.2⟩)
    (fun b => D.artin_galois_prop_lem_2316 δ (hp b b.2))
    (fun j hj Q hQ z x => sep.artin_galois_eq_zero_of_mvpoly_poly_lem_94 r₀ theta hQ (by positivity)
      (Nat.mul_le_mul hj (Nat.mul_le_mul_right _ deg)) hr (fun b hb => z ⟨b, hb⟩) x)
    (η := h - (c + (g + 1) * (3 * d * coreArithmeticDef_418 d) : ℕ)) (by
      positivity) (fun b => low b b.2) fun b π hπ => by
      refine le_trans ?_ (D.log_height_finrank_card_le_lem_6 frame N₀ even wittSubspaceDef_534 hy (hp b b.2) hπ)
      gcongr
      rw [Fintype.card_sum, Fintype.card_fin]
      omega
  refine (card_ncard_le_of_log_height_lem (X.ncard_abs_eq_zero_lem_2 (mul_ne_zero X.ne_zero N₀))
    (x := fun m => matrixProdDef δ (p _ (mem m))) (fun m z => ?_) (fun m => (low _ (mem m)).trans ?_)
    fun m m' z hz =>
      ?_).trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (Nat.succ_pos _) card)))
  · obtain ⟨κ, -, hκ⟩ := D.artin_galois_prop_lem_2316 δ (hp _ (mem m))
    obtain ⟨I, hI⟩ := Function.ne_iff.1 (D.artin_galois_ne_zero_lem_294 frame N₀ even (ne _ (mem m)))
    exact hI (Matrix.det_eq_zero_of_column_eq_zero none fun t => (congrFun hκ (I t)).trans
      (show _ = (0 : ℂ) by simp [z]))
  · rw [artinGaloisDef_1114, Nat.cast_add (d * _), Nat.cast_mul d]
    gcongr
    push_cast at key ⊢
    linarith
  · obtain ⟨κ, -, hκ⟩ := D.artin_galois_prop_lem_2316 δ (hp _ (mem m))
    obtain ⟨κ', inf_place_fld_8, hκ'⟩ := D.artin_galois_prop_lem_2316 δ (hp _ (mem m'))
    obtain ⟨z', hz'⟩ := D.artin_galois_eq_lem_4056 frame (ne _ (mem m)) (z := κ * z / κ') (a' :=
      wittSubspaceDef_998 (a m')) (by
      rw [hκ, hκ', hz]
      funext v
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, eq_ratCast]
      field_simp)
    obtain ⟨l, hl⟩ := polynomial_rings_exists_lem_286 X.absDef_314 N₀ even hz'
    rw [← ha, ← ha, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_nsmul,
      QuotientAddGroup.eq_zero_iff, mul_smul]
    refine X.exponent _ (complex_analytic_iff_lem_10.2 ⟨l, ?_⟩)
    rw [← sub_eq_iff_eq_add'.2 hl]
    ext <;> simp [wittSubspaceDef_998, mul_sub]

theorem witt_subspace_exists_lem_6 (f : ℕ × ℕ → ℕ) :
    ∃ m : ℕ → ℕ, (Computable f → Computable m) ∧ ∀ t g k, g + k ≤ t → f (g, k) ≤ m t :=
  ⟨fun t => ((List.range (t + 1)).map fun g => ((List.range (t + 1)).map fun k =>
    f (g, k)).sum).sum,
    fun hf => LinearRecurrenceNatNs4.computable_eq_lem_356 (LinearRecurrenceNatNs4.computable_eq_lem_338 (by
      fun_prop) (LinearRecurrenceNatNs4.computable_eq_lem_356 (LinearRecurrenceNatNs4.computable_eq_lem_338 (by
        fun_prop)
      (hf.comp ((Computable.snd.comp .fst).pair .snd))))), fun t g k h =>
    (sum_le_lem_488 (fun k => f (g, k)) (by omega)).trans (sum_le_lem_488
      (fun g => ((List.range (t + 1)).map fun k => f (g, k)).sum) (by omega))⟩

end CoreArithmeticNs2522

end
