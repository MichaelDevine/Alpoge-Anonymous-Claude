import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixMatrix264
import Proofs.MatrixLinear.CoreArithmeticNs2522FinrankLe108
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart8
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522SumIff92

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Module Height NumberField

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {g M H : ℕ}
  {P : Matrix (Fin g) κ ℂ}

omit [DecidableEq κ] in
theorem MatrixLinearNs2484.card_eq_lem_10 (h : MatrixLinearNs2484 P j) : Fintype.card κ = Fintype.card (Fin g ⊕ Fin g) := by
  let f : (κ → ℝ) →ₗ[ℝ] Fin g → ℂ := P.mulVecLin.restrictScalars ℝ ∘ₗ Complex.ofRealAm.toLinearMap.compLeft κ
  simpa [finrank_pi_fintype, mul_two] using (LinearEquiv.ofBijective f h.2).finrank_eq

theorem MatrixLinearNs2484.matrix_linear_iff_of_matrix_lem_30 (h : MatrixLinearNs2484 P j) {U : Matrix κ κ ℤ} {A : Matrix (Fin g) (Fin g) ℂ}
    (k : P * U.map ((↑) : ℤ → ℂ) = A * P) : U ∈ matrixMatrixDef_220 j := by
  have m (X Y : Matrix κ κ ℝ) : (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have e : P * (j * U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) =
      P * (U.map ((↑) : ℤ → ℝ) * j).map ((↑) : ℝ → ℂ) := by
    rw [m, m, show (U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = U.map (↑) from rfl, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h.1, k, Matrix.smul_mul, k, Matrix.mul_assoc, h.1, Matrix.mul_smul]
  refine Subring.mem_centralizer_iff.2 ?_
  rintro _ rfl
  ext a b
  exact congrFun (h.2.1 (a₁ := fun a => _) (a₂ := fun a => _) (funext fun i => congrFun (congrFun e i) b)) a

omit [DecidableEq κ] in
theorem MatrixLinearNs2484.power_2 {Ω : Matrix (Fin g) (Fin g) ℂ} {j} (h : MatrixLinearNs2484 (matrixMatrixDef_136 Ω) j) :
    MatrixLinearNs2484 (matrixMatrixDef_264 Ω) (blockDiagonal fun _ : Fin 4 => j) := by
  refine ⟨?_, ?_⟩
  · rw [blockDiagonal_map _ _ Complex.ofReal_zero]
    change ((blockDiagonal fun _ : Fin 4 => matrixMatrixDef_136 Ω) * blockDiagonal fun _ : Fin 4 =>
      j.map ((↑) : ℝ → ℂ)).submatrix finProdFinEquiv.symm id =
        (Complex.I • blockDiagonal fun _ : Fin 4 => matrixMatrixDef_136 Ω).submatrix finProdFinEquiv.symm id
    rw [← blockDiagonal_mul, h.1, ← blockDiagonal_smul]
    rfl
  have e (x : (Fin g ⊕ Fin g) × Fin 4 → ℝ) (i k) : (matrixMatrixDef_264 Ω *ᵥ fun i => (x i : ℂ)) (finProdFinEquiv (i, k)) =
      (matrixMatrixDef_136 Ω *ᵥ fun a => (x (a, k) : ℂ)) i := by
    simp [matrixMatrixDef_264, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, -Fintype.sum_sum_type]
  refine ⟨fun x y q => funext fun ⟨a, k⟩ => congrFun (h.2.1 (a₁ := fun a => x (a, k)) (a₂ := fun a => y (a, k))
    (funext fun i => (e x i k).symm.trans ((congrFun q _).trans (e y i k)))) a, fun z => ?_⟩
  choose x hx using fun k => h.2.2 fun i => z (finProdFinEquiv (i, k))
  refine ⟨fun a => x a.2 a.1, funext fun i => ?_⟩
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  exact (e _ i k).trans (congrFun (hx k) i)

theorem MatrixLinearNs54.matrix_linear_exists_of_matrix_det_lem_14 (h : MatrixLinearNs2484 P j) (p : MatrixLinearNs54 j E) :
    ∃ (W N : Matrix (Fin g) (Fin g) ℂ) (C : Matrix (Fin g ⊕ Fin g) κ ℤ) (D : Matrix κ (Fin g ⊕ Fin g) ℤ),
      IsForm P W ∧ N.det ≠ 0 ∧ N * (matrixMatrixDef_136 W * C.map ((↑) : ℤ → ℂ)) = P ∧ Cᵀ * -J (Fin g) ℤ * C = E ∧
        C * D = 1 := by
  obtain ⟨W, N, C, s, d, e, f⟩ := matrix_det_exists_lem_32 h p.alternating p.positive
  have inv : C * (E⁻¹ * (Cᵀ * -J (Fin g) ℤ)) = 1 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq h.card_eq_lem_10)).1 (by
    rw [Matrix.mul_assoc, f, nonsing_inv_mul _ p.matrix_eq_fld])
  have cast (m : κ → ℤ) : (P *ᵥ fun i => (m i : ℂ)) = N *ᵥ matrixMatrixDef_136 W *ᵥ fun i => ((C *ᵥ m) i : ℂ) := by
    rw [← e, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  refine ⟨W, N, C, _, ⟨s, N, d, fun z => ⟨?_, ?_⟩⟩, d, e, f, inv⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_ *ᵥ a, by rw [cast, mulVec_mulVec a, inv, one_mulVec]; rfl⟩
  · rintro ⟨m, q⟩
    exact ⟨C *ᵥ m, (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) (q.trans (cast m))).symm⟩

def IsFinrankExistsPred2 (g M H : ℕ) : ℕ := ((IsWittSubspaceLePred60 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum ^
  (M ^ g * M ^ g * (M ^ g * M ^ g))

theorem sum_prod_exists_lem_2 (M₀ : M ≠ 0) (h_dvd_hyp_98 : 8 ∣ M) {n : ℕ} (hn : IsFinrankExistsPred2 g M H ≤ n) (L : Fin (n + 1) → Type)
    [∀ i, Field (L i)] [∀ i, NumberField (L i)] (z : ∀ i, WittSubspaceNs800 g M (L i)) (hd : ∀ i, finrank ℚ (L i) ≤ H)
    (hy : ∀ i, mulHeight (z i).y ≤ H) : ∃ a b, a ≠ b ∧ ∃ c : ℂ, matrixMatrixDef_44 M (z b).Ω = c • matrixMatrixDef_44 M (z a).Ω := by
  classical
  obtain ⟨Z, c, m⟩ := sum_iff_lem_92 (IsWittSubspaceLePred60 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  obtain ⟨a, -, b, -, ne, q⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ)
    (t := Fintype.piFinset fun _ => Z)
    (f := fun i (b : MatrixLinearNs1568 (Fin g) M × MatrixLinearNs1568 (Fin g) M) => matrixMatrixDef_44 M (z i).Ω b.1 / matrixMatrixDef_44 M (z i).Ω b.2)
    (by simpa [Nat.lt_succ_iff] using (Nat.pow_le_pow_left c _).trans hn) fun i _ => by
      refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun b => ?_)
      obtain ⟨κ, inf_place_fld_8, e⟩ := (z i).core_arithmetic_prop_of_matrix_lem_110
      obtain ⟨l, a, o, r⟩ := witt_subspace_exists_of_finrank_lem_2 (z i).i (hd i) ((matrix_le_lem_192 (z i).y b.1 b.2).trans (hy i))
      refine m _ l a o ?_
      simpa only [e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ inf_place_fld_8, Function.comp_apply] using r
  obtain ⟨r, hr⟩ := Function.ne_iff.1 (abs_ne_zero_lem_314 (z b).absDef_314 (even_iff_two_dvd.2 (.trans (by decide) h_dvd_hyp_98)) M₀ 0)
  replace hr : matrixMatrixDef_44 M (z b).Ω r ≠ 0 := fun q => hr (by
    rw [witt_subspace_ne_zero_lem_248 (z b).absDef_314, mvpoly_poly_eq_lem_4, zero_add, show CoreArithmeticNs1748 _ _ = 0 from q, mul_zero, Pi.zero_apply])
  refine ⟨a, b, ne, matrixMatrixDef_44 M (z b).Ω r / matrixMatrixDef_44 M (z a).Ω r, funext fun s => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show _ / _ = _ / _ from congrFun q (s, r), div_mul_cancel₀ _ hr]

theorem MatrixLinearNs2484.core_arithmetic_prop_of_finrank_lem (h : MatrixLinearNs2484 P j) (M₀ : M ≠ 0) (h_dvd_hyp_98 : 8 ∣ M) (level : polynomialRingsDef_776 g ∣ M) {n : ℕ}
    (hn : IsFinrankExistsPred2 g M H ≤ n) (k : ∀ W, IsForm P W → ∃ (L : SchemesCurvesGaloisNs4.AlgClosureLoc10) (_ : NumberField L) (z : WittSubspaceNs800 g M L),
      z.Ω = W ∧ finrank ℚ L ≤ H ∧ mulHeight z.y ≤ H) : MatrixLinearNs2098 j n := fun F p => by
  choose W N C D form det convex_measure_exists_lem_240 matrix_linear_eq_of_mvpoly_poly_lem_274 inv using fun i => (p i).matrix_linear_exists_of_matrix_det_lem_14 h
  choose L _ z e hd hy using fun i => k _ (form i)
  obtain ⟨a, b, ne, c, q⟩ := sum_prod_exists_lem_2 M₀ h_dvd_hyp_98 hn (fun i => L i) z hd hy
  obtain ⟨T, U, t, u⟩ := matrix_exists_lem_278 (z b) M₀ level (z a).absDef_314 q
  rw [e, e] at t
  have m {α β γ : Type} [Fintype β] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
      (X * Y).map ((↑) : ℤ → ℂ) = X.map ((↑) : ℤ → ℂ) * Y.map ((↑) : ℤ → ℂ) :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  obtain ⟨X, cancel⟩ : ∃ X : Matrix κ κ ℤ, C a * X = U * C b :=
    ⟨D a * (U * C b), by rw [← Matrix.mul_assoc, inv, Matrix.one_mul]⟩
  refine ⟨a, b, ne, X, h.matrix_linear_iff_of_matrix_lem_30 (A := N a * T * (N b)⁻¹) ?_, ?_⟩
  · conv_lhs => rw [← convex_measure_exists_lem_240 a, Matrix.mul_assoc, Matrix.mul_assoc, ← m, cancel, m, ← Matrix.mul_assoc _ (U.map _), ← t]
    conv_rhs => rw [← convex_measure_exists_lem_240 b, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (det b).isUnit]
    simp only [Matrix.mul_assoc]
  · rw [← matrix_linear_eq_of_mvpoly_poly_lem_274 a, ← matrix_linear_eq_of_mvpoly_poly_lem_274 b, Matrix.mul_assoc, Matrix.mul_assoc, cancel, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← transpose_mul, cancel, transpose_mul]
    conv_rhs => rw [← u]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]

theorem core_arithmetic_prop_of_computable_lem_22 {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (p : IsDiscrFinrankMatrixExistsPred4) (hM : Computable M) (hC : Computable₂ C)
    (h : IsWittSubspaceNeZeroPred26 M C) (level : ∀ g, polynomialRingsDef_776 g ∣ M g) : IsMatrixComputableExistsPred8 := by
  obtain ⟨D, hD, p⟩ := p
  obtain ⟨E, hE, e⟩ : ∃ E : ℕ × ℕ → ℕ, Computable E ∧ ∀ n g, E (n, g) = D (n + M g) :=
    ⟨_, (by fun_prop : Computable fun x : ℕ × ℕ => D (x.1 + M x.2)), fun _ _ => rfl⟩
  obtain ⟨B, hB, b⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ x, ∀ i ≤ E x, C x.2 i ≤ B x :=
    ⟨fun x => ((List.range (E x + 1)).map (C x.2)).sum, ArtinGaloisNs790.LinearRecurrenceNatNs8.computable_eq_lem_1308 (ArtinGaloisNs790.LinearRecurrenceNatNs8.map (by fun_prop)
      (hC.comp (Computable.snd.comp .fst) .snd)), fun x _ => sum_le_lem_488 _⟩
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((IsWittSubspaceLePred60 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, ArtinGaloisNs790.LinearRecurrenceNatNs8.computable_eq_lem_1308 (ArtinGaloisNs790.LinearRecurrenceNatNs8.map computable_eq_lem_1242 (ArtinGaloisNs790.LinearRecurrenceNatNs8.computable_eq_lem_26 .snd)), fun _ => rfl⟩
  obtain ⟨R, hR, r⟩ : ∃ R : ℕ × ℕ → ℕ, Computable R ∧
      ∀ x, R x = IsFinrankExistsPred2 x.2 (M x.2) (3 ^ ((B x + 1) * (1 + E x))) :=
    ⟨_, (by fun_prop : Computable fun x : ℕ × ℕ => W (3 ^ ((B x + 1) * (1 + E x))) ^
      (M x.2 ^ x.2 * M x.2 ^ x.2 * (M x.2 ^ x.2 * M x.2 ^ x.2))), fun _ => by rw [w, IsFinrankExistsPred2]⟩
  refine ⟨fun n => ((List.range (8 * n * 4 + 1)).map fun g => R (n, g)).sum, by fun_prop,
    fun n K _ A σ U t u hK hA good x => ?_⟩
  obtain ⟨M₀, h_dvd_hyp_98, θ⟩ := h (8 * SchemesCurvesGaloisNs4.dim A * 4)
  obtain ⟨Ω, f, k⟩ := p n _ M₀ h_dvd_hyp_98 K A σ U t u hK hA good x
  refine ⟨Ω, f, fun j q => q.power_2.core_arithmetic_prop_of_finrank_lem M₀ h_dvd_hyp_98 (level _) ((r (n, _)).ge.trans
    (sum_le_lem_488 (fun g => R (n, g)) (by gcongr))) fun V s => ?_⟩
  obtain ⟨L, _, z, rfl, deg, matrix_linear_eq_lem_10600⟩ := k V s
  rw [← e] at deg matrix_linear_eq_lem_10600
  have : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  refine ⟨L, ‹_›, z, rfl, (deg.trans (by nlinarith)).trans (Nat.lt_pow_self (by decide)).le,
    log_height_finrank_ne_zero_lem_10 ((θ L z).trans ?_)⟩
  push_cast
  gcongr
  exact_mod_cast (b _ _ deg).trans (Nat.le_succ _)

end CoreArithmeticNs2522
