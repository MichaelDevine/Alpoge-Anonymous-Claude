import Proofs.CoreArithmetic.CoreArithmeticNs2522DiscrFinrankMatrix
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522CombinatoricsGraphEq
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart8
import Proofs.WittSubspace.CoreArithmeticNs2522WittSubspace174

namespace CoreArithmeticNs2522

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {g M k : ℕ}

theorem abelian_heights_exists_lem_192 {X T : Type} [Nonempty X] (S : Finset T) {R : X → X → Prop} {code : X → T → Prop}
    (h : ∀ x y t, code x t → code y t → R x y) :
    ∃ S' : Finset X, S'.card ≤ S.card ∧ ∀ x, ∀ t ∈ S, code x t → ∃ y ∈ S', R x y := by
  classical
  exact ⟨S.image fun t => Classical.epsilon (code · t), Finset.card_image_le, fun x t ht hx =>
    ⟨_, Finset.mem_image_of_mem _ ht, h x _ t hx (Classical.epsilon_spec (p := (code · t)) ⟨x, hx⟩)⟩⟩

open CoreArithmeticNs1168.K Module Height in
theorem finrank_matrix_card_exists_lem (M₀ : M ≠ 0) (h_dvd_hyp_98 : 8 ∣ M) (level : polynomialRingsDef_776 g ∣ M) (H : ℕ) :
    ∃ S : Finset (Matrix (Fin g) (Fin g) ℂ), S.card ≤ IsFinrankExistsPred2 g M H ∧ ∀ (L : Type) [Field L] [NumberField L]
      (z : WittSubspaceNs800 g M L), finrank ℚ L ≤ H → mulHeight z.y ≤ H → ∃ Ω ∈ S, ∃ (T : Matrix (Fin g) (Fin g) ℂ)
        (U : Matrix _ _ ℤ), T * matrixMatrixDef_136 z.Ω = matrixMatrixDef_136 Ω * U.map ((↑) : ℤ → ℂ) ∧
          Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ := by
  classical
  obtain ⟨Z, c, m⟩ := sum_iff_lem_92 (IsWittSubspaceLePred60 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  obtain ⟨S, hS, rep⟩ := abelian_heights_exists_lem_192 (Fintype.piFinset fun _ : MatrixLinearNs1568 (Fin g) M × MatrixLinearNs1568 (Fin g) M => Z)
    (R := fun Ω Ω' : Matrix (Fin g) (Fin g) ℂ => MatrixLinearNs1282 Ω' ∧ ∃ c : ℂ, matrixMatrixDef_44 M Ω = c • matrixMatrixDef_44 M Ω')
    (code := fun Ω t => MatrixLinearNs1282 Ω ∧ t = fun b => matrixMatrixDef_44 M Ω b.1 / matrixMatrixDef_44 M Ω b.2) fun Ω Ω' t ⟨s, e⟩ ⟨s', e'⟩ => by
      obtain ⟨b, hb⟩ := Function.ne_iff.1 (abs_ne_zero_lem_314 s (even_iff_two_dvd.2 (.trans (by decide) h_dvd_hyp_98)) M₀ 0)
      replace hb : matrixMatrixDef_44 M Ω b ≠ 0 := fun q => hb (by
        rw [witt_subspace_ne_zero_lem_248 s, mvpoly_poly_eq_lem_4, zero_add, show CoreArithmeticNs1748 _ _ = 0 from q, mul_zero, Pi.zero_apply])
      refine ⟨s', matrixMatrixDef_44 M Ω b / matrixMatrixDef_44 M Ω' b, funext fun a => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show _ / _ = _ / _ from congrFun (e'.symm.trans e) (a, b),
        div_mul_cancel₀ _ hb]
  refine ⟨S, hS.trans (by simpa [IsFinrankExistsPred2] using Nat.pow_le_pow_left c _), fun L _ _ z hd hy => ?_⟩
  obtain ⟨Ω, mem, s, c, q⟩ := rep z.Ω _ (Fintype.mem_piFinset.2 fun b => by
    obtain ⟨κ, inf_place_fld_8, e⟩ := z.core_arithmetic_prop_of_matrix_lem_110
    obtain ⟨l, a, o, r⟩ := witt_subspace_exists_of_finrank_lem_2 z.i hd ((matrix_le_lem_192 z.y b.1 b.2).trans hy)
    refine m _ l a o ?_
    simpa only [e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ inf_place_fld_8, Function.comp_apply] using r)
    ⟨z.absDef_314, rfl⟩
  exact ⟨Ω, mem, matrix_exists_lem_278 z M₀ level s q⟩

omit [DecidableEq κ] in
theorem MatrixLinearNs2484.combinatorics_graph_prop_of_matrix_lem {P P' : Matrix (Fin g) κ ℂ} {j j' : Matrix κ κ ℝ} (h : MatrixLinearNs2484 P j) (h' : MatrixLinearNs2484 P' j')
    {U : Matrix κ κ ℤ} {A : Matrix (Fin g) (Fin g) ℂ} (k : P' * U.map ((↑) : ℤ → ℂ) = A * P) : CombinatoricsGraphNs14 j j' U := by
  have m (X Y : Matrix κ κ ℝ) : (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have e : P' * (U.map ((↑) : ℤ → ℝ) * j).map ((↑) : ℝ → ℂ) =
      P' * (j' * U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) := by
    rw [m, m, show (U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = U.map (↑) from rfl, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h'.1, k, Matrix.smul_mul, k, Matrix.mul_assoc, h.1, Matrix.mul_smul]
  ext a b
  exact congrFun (h'.2.1 (a₁ := fun a => _) (a₂ := fun a => _) (funext fun i => congrFun (congrFun e i) b)) a

theorem det_ne_zero_of_matrix_lem_2 {C D : Matrix κ κ ℤ} (k₀ : k ≠ 0) (h : D * C = k • 1) : C * D = k • 1 := by
  have d : C.det ≠ 0 := fun e => by
    have := congrArg det h
    rw [det_mul, e, mul_zero, ← natCast_zsmul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 k₀) this.symm
  have e : C * D * C * C.adjugate = k • 1 * C * C.adjugate := by
    rw [Matrix.mul_assoc C, h, Matrix.mul_smul, Matrix.smul_mul k 1, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc _ C, mul_adjugate, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_one] at e
  exact smul_right_injective _ d e

def IsMatrixZmodMatrixExistsPred4 (k : ℕ) (C : Matrix κ κ ℤ) : Set (κ → ZMod k) := Set.range fun (m : κ → ℤ) i => (C *ᵥ m) i

theorem combinatorics_graph_exists_of_matrix_lem_2 {C C' D : Matrix κ κ ℤ} (h : C' * D = k • 1)
    (e : IsMatrixZmodMatrixExistsPred4 k C = IsMatrixZmodMatrixExistsPred4 k C') : ∃ a, C = C' * a := by
  have (l : κ) : ∃ m, C *ᵥ Pi.single l 1 = C' *ᵥ m := by
    obtain ⟨m, hm⟩ := e.le ⟨Pi.single l 1, rfl⟩
    choose q hq using fun j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun hm j)
    refine ⟨m + D *ᵥ q, funext fun j => ?_⟩
    rw [mulVec_add, mulVec_mulVec, h, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, ← hq,
      add_sub_cancel]
  choose m hm using this
  refine ⟨of fun i l => m l i, ext fun i l => ?_⟩
  simpa [mul_apply, mulVec, dotProduct, Pi.single_apply] using congrFun (hm l) i

def CombinatoricsGraphNs910 (k : ℕ) (x : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℝ × Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ)
    (t : Matrix (Fin g) (Fin g) ℂ × Set (ConvexMeasureNs60 g → ZMod k)) : Prop :=
  ∃ (N : Matrix (Fin g) (Fin g) ℂ) (C D : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ), IsUnit N.det ∧
    MatrixLinearNs2484 (N * (matrixMatrixDef_136 t.1 * C.map ((↑) : ℤ → ℂ))) x.1 ∧ Cᵀ * -J (Fin g) ℤ * C = x.2 ∧ D * C = k • 1 ∧
      IsMatrixZmodMatrixExistsPred4 k C = t.2

theorem CombinatoricsGraphNs910.convex_measure_mem_lem_14 (k₀ : k ≠ 0) {x y : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℝ × Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ} {t}
    (hx : CombinatoricsGraphNs910 k x t) (hy : CombinatoricsGraphNs910 k y t) : ∃ a, IsUnit a ∧ CombinatoricsGraphNs14 x.1 y.1 a ∧ aᵀ * y.2 * a = x.2 := by
  obtain ⟨N, C, D, u, p, f, d, r⟩ := hx
  obtain ⟨N', C', D', -, p', f', d', r'⟩ := hy
  obtain ⟨a, ha⟩ := combinatorics_graph_exists_of_matrix_lem_2 (det_ne_zero_of_matrix_lem_2 k₀ d') (r.trans r'.symm)
  obtain ⟨b, hb⟩ := combinatorics_graph_exists_of_matrix_lem_2 (det_ne_zero_of_matrix_lem_2 k₀ d) (r'.trans r.symm)
  have matrixLinearDef_184 : a * b = 1 := by
    have : D' * C' = D' * C' * (a * b) := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc C', ← ha, ← hb]
    rw [d', Matrix.smul_mul, Matrix.one_mul, ← natCast_zsmul, ← natCast_zsmul] at this
    exact (smul_right_injective _ (Nat.cast_ne_zero.2 k₀) this).symm
  refine ⟨a, .of_mul_eq_one b matrixLinearDef_184, p.combinatorics_graph_prop_of_matrix_lem p' (A := N' * N⁻¹) ?_, ?_⟩
  · rw [Matrix.mul_assoc N' N⁻¹, nonsing_inv_mul_cancel_left _ _ u, ha, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 2
    exact (Matrix.map_mul (f := Int.castRingHom ℂ)).symm
  · rw [← f, ← f', ha, transpose_mul]
    simp only [Matrix.mul_assoc]

theorem combinatorics_graph_prop_of_matrix_det_lem_6 {Ω Ω' N T : Matrix (Fin g) (Fin g) ℂ} {C D U E : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ} {j}
    (d : N.det ≠ 0) (p : MatrixLinearNs2484 (N * (matrixMatrixDef_136 Ω * C.map ((↑) : ℤ → ℂ))) j) (f : Cᵀ * -J (Fin g) ℤ * C = E)
    (i : D * C = k • 1) (t : T * matrixMatrixDef_136 Ω = matrixMatrixDef_136 Ω' * U.map ((↑) : ℤ → ℂ))
    (u : Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ) : CombinatoricsGraphNs910 k (j, E) (Ω', IsMatrixZmodMatrixExistsPred4 k (U * C)) := by
  have m (X Y : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) :
      (X * Y).map ((↑) : ℤ → ℂ) = X.map ((↑) : ℤ → ℂ) * Y.map ((↑) : ℤ → ℂ) :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  obtain ⟨V, hV⟩ : ∃ V, V * U = 1 := ⟨-J (Fin g) ℤ * (Uᵀ * J (Fin g) ℤ), by
    rw [Matrix.mul_assoc, u, Matrix.neg_mul, J_squared, neg_neg]⟩
  have hT : IsUnit T.det := by
    refine isUnit_det_of_right_inverse (B := matrixMatrixDef_136 Ω * V.map ((↑) : ℤ → ℂ) *
      (fromRows 0 1 : Matrix (ConvexMeasureNs60 g) (Fin g) ℂ)) ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, t, Matrix.mul_assoc (matrixMatrixDef_136 Ω'), ← m, mul_eq_one_comm.1 hV]
    simp [fromCols_mul_fromRows]
  refine ⟨N * T⁻¹, U * C, D * V, ?_, ?_, ?_, ?_, rfl⟩
  · rw [det_mul]
    exact d.isUnit.mul (isUnit_nonsing_inv_det T hT)
  · rwa [m, ← Matrix.mul_assoc _ (U.map _), ← t, Matrix.mul_assoc N, Matrix.mul_assoc T,
      nonsing_inv_mul_cancel_left _ _ hT]
  · rw [← f, transpose_mul]
    conv_rhs => rw [← u]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hV, Matrix.one_mul, i]

open NumberField Module ArtinGaloisNs2628 ArtinGaloisNs790 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 CoreArithmeticNs3620 in
theorem CombinatoricsGraphNs90.coeff_eq_zero_of_mvpoly_poly_lem_50 {K : SchemesCurvesGaloisNs4.AlgClosureLoc10} [NumberField K] {A : SchemesCurvesGaloisNs4.SchemesCurvesNs602 K} {σ : K →+* ℂ} {U}
    {t : Fin (SchemesCurvesGaloisNs4.dim A) → _} {u : _ →+ SchemesCurvesGaloisNs4.ArtinGaloisNs1088 A σ} {b n : ℕ} {Ω} (h : CombinatoricsGraphNs90 u.ker Ω k) (k₀ : k ≠ 0)
    (M₀ : M ≠ 0) (h_dvd_hyp_98 : 8 ∣ M) (hb : finrank ℚ K ≤ b) (hA : SchemesCurvesGaloisNs4.dim A ≤ b)
    (good : ∀ (w : SchemesCurvesGaloisNs4.ArtinGaloisNs2550 K) (E : SchemesCurvesGaloisNs4.CoreArithmeticNs40 w), n < E.p → SchemesCurvesGaloisNs4.ArtinGaloisNs3078 A w)
    (x : SchemesCurvesGaloisNs4.SchemesCurvesStruct78 (U := U) t u) : ∃ (L : SchemesCurvesGaloisNs4.AlgClosureLoc10) (_ : NumberField L) (z : WittSubspaceNs800 _ M L),
      z.Ω = Ω ∧ finrank ℚ L ≤ computableDef_24 (b + M + k) := by
  obtain ⟨h_step_hyp_61992, N, hN, ker, exp⟩ := h
  obtain ⟨P, out, -⟩ := coprime_exists_of_sum_lem K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := schemes_curves_prop_of_matrix_lem_2 (A := IsNormLePred22 A) (g := SchemesCurvesGaloisNs4.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_step_hyp_61992 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := core_arithmetic_prop_of_finrank_matrix_lem (n := b + M + k) (hb.trans (by omega))
    (by omega) M₀ (by omega) h_dvd_hyp_98 (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.subsetEqualIndicator k₀ r)
    (by omega) k₀ le_add_self fun _ => B.mvpoly_poly_le_of_submodule_lem k₀ r
  exact ⟨L, ‹_›, z, eq, le_add_right deg⟩

theorem computable_eq_lem_294 {α : Type} [Primcodable α] {b m f h g : α → ℕ} (hb : Computable b) (hm : Computable m)
    (hf : Computable f) (hh : Computable h) (hg : Computable g) : ∃ Y : α → ℕ, Computable Y ∧
      ∀ x, computableDef_24 (b x + m x + f x) + h x + (g x + g x + 1 + m x) = Y x :=
  have := computable_eq_lem_78
  ⟨fun x => computableDef_24 (b x + m x + f x) + h x + (g x + g x + 1 + m x), by fun_prop, fun _ => rfl⟩

theorem computable_eq_lem_262 : Computable polynomialRingsDef_776 := by
  have h : Computable fun g => computableDef_38 g 2 := computable_eq_lem_1060.comp .id (.const 2)
  unfold polynomialRingsDef_776
  exact LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (.const 2) (LinearRecurrenceNs142.LinearRecurrenceNatNs8.factorial_2 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (by fun_prop) h))

theorem computable_eq_lem_172 {α : Type} [Primcodable α] {m f h g : α → ℕ} (hm : Computable m) (hf : Computable f)
    (hh : Computable h) (hg : Computable g) : ∃ R : α → ℕ, Computable R ∧
      ∀ x, R x = IsFinrankExistsPred2 (g x) (m x) (3 ^ h x) * 2 ^ f x ^ (g x + g x) := by
  refine ⟨_, ?_, fun _ => rfl⟩
  obtain ⟨W, hW, e⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H,
      ((IsWittSubspaceLePred60 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum = W H :=
    ⟨_, ArtinGaloisNs790.LinearRecurrenceNatNs8.computable_eq_lem_1308 (ArtinGaloisNs790.LinearRecurrenceNatNs8.map computable_eq_lem_1242 (ArtinGaloisNs790.LinearRecurrenceNatNs8.computable_eq_lem_26 .snd)), fun _ => rfl⟩
  simp only [IsFinrankExistsPred2, e]
  fun_prop

theorem combinatorics_graph_eq_of_computable_lem_14 {β : ℕ → ℕ} (hβ : Computable β) (l : IsComputableExistsPred202 β) : IsMatrixComputableCardExistsPred6 β := by
  classical
  obtain ⟨H, hH, low⟩ := l
  obtain ⟨Q, hQ, q⟩ := log_height_finrank_matrix_ne_zero_lem
  obtain ⟨M, hM, M₀, h_dvd_hyp_98, level⟩ : ∃ M : ℕ → ℕ, Computable M ∧ (∀ g, M g ≠ 0) ∧ (∀ g, 8 ∣ M g) ∧
      ∀ g, polynomialRingsDef_776 g ∣ M g :=
    ⟨fun g => 8 * polynomialRingsDef_776 g, LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (.const 8) computable_eq_lem_262,
      fun g => by unfold polynomialRingsDef_776; positivity, fun _ => dvd_mul_right _ _, fun _ => dvd_mul_left _ _⟩
  obtain ⟨G, hG, bound⟩ : ∃ G : ℕ × ℕ → ℕ, Computable G ∧ ∀ n k, H n k = G (n, k) := ⟨_, hH, fun _ _ => rfl⟩
  simp only [bound] at low
  obtain ⟨Y, hY, y⟩ := computable_eq_lem_294 (α := (ℕ × ℕ) × ℕ) (b := fun x => β x.1.1) (m := fun x => M x.2)
    (f := fun x => x.1.2.factorial) (h := fun x => G x.1) (g := fun x => x.2) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) .snd
  obtain ⟨R, hR, r⟩ := computable_eq_lem_172 (α := (ℕ × ℕ) × ℕ) (m := fun x => M x.2) (f := fun x => x.1.2.factorial)
    (h := fun x => Q (Y x) + Y x) (g := fun x => x.2) (by fun_prop) (by fun_prop) (by fun_prop) .snd
  obtain ⟨B, hB, sum⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ x, ∀ g ≤ β x.1, R (x, g) ≤ B x :=
    ⟨fun x => ((List.range (β x.1 + 1)).map fun g => R (x, g)).sum, by fun_prop,
      fun x g => sum_le_lem_488 fun g => R (x, g)⟩
  refine ⟨fun n k => B (n, k), hB, fun n k => ?_⟩
  replace y := fun g => y ((n, k), g)
  dsimp only at y
  have k₀ := k.factorial_ne_zero
  have := NeZero.mk k₀
  choose S c m using fun g =>
    finrank_matrix_card_exists_lem (M₀ g) (h_dvd_hyp_98 g) (level g) (3 ^ (Q (Y ((n, k), g)) + Y ((n, k), g)))
  choose S' c' m' using fun g => abelian_heights_exists_lem_192 (S g ×ˢ Finset.univ)
    fun x y t => CombinatoricsGraphNs910.convex_measure_mem_lem_14 (g := g) (x := x) (y := y) (t := t) k₀
  refine ⟨fun g => if g ≤ β n then S' g else ∅, fun g => ?_, fun K _ A σ g F hb hg hK good E hE => ?_⟩
  · beta_reduce
    split_ifs with hg
    · refine (c' g).trans (le_trans ?_ (sum (n, k) g hg))
      rw [Finset.card_product, r]
      exact Nat.mul_le_mul (c g) (by simp)
    · exact Nat.zero_le _
  obtain rfl := F.dim_eq
  obtain ⟨Ω, N, X, s, d, convex_measure_exists_lem_240, f⟩ := matrix_det_exists_lem_32 F.val_fld_1082 hE.alternating hE.positive
  obtain ⟨E', h_exp_le_hyp_114⟩ := hE.exponent
  have i : E' * (Xᵀ * -J _ ℤ) * X = k.factorial • 1 := by rw [Matrix.mul_assoc, f, h_exp_le_hyp_114]
  have cast (m : ConvexMeasureNs60 _ → ℤ) :
      (F.period *ᵥ fun i => (m i : ℂ)) = N *ᵥ matrixMatrixDef_136 Ω *ᵥ fun i => ((X *ᵥ m) i : ℂ) := by
    rw [← convex_measure_exists_lem_240, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  have cover : CombinatoricsGraphNs90 F.exp.ker Ω k.factorial := by
    refine ⟨s, N, d, fun v q => ((F.kernel _).1 q).elim fun m q => ⟨X *ᵥ m, Eq.symm
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) (q.trans (cast m)))⟩, ?_⟩
    rintro _ ⟨v, rfl⟩
    refine (F.kernel _).2 ⟨(E' * (Xᵀ * -J _ ℤ)) *ᵥ v, ?_⟩
    rw [cast, mulVec_mulVec v, det_ne_zero_of_matrix_lem_2 k₀ i, smul_mulVec, one_mulVec, ← mulVec_smul]
    exact congrArg _ (map_nsmul ((matrixMatrixDef_136 Ω).mulVecLin.toAddMonoidHom.comp
      ((Int.castAddHom ℂ).compLeft _)) _ v).symm
  have small := low n k K A _ _ _ _ hb hg hK good F.val_fld_6328 Ω cover
  obtain ⟨L, _, z, rfl, deg⟩ := cover.coeff_eq_zero_of_mvpoly_poly_lem_50 k₀ (M₀ (SchemesCurvesGaloisNs4.dim A)) (h_dvd_hyp_98 _) hb hg good F.val_fld_6328
  replace deg := y _ ▸ le_add_right (le_add_right deg)
  obtain ⟨Ω, mem, T, U, t, u⟩ := m _ L z ((le_add_left deg).trans (Nat.lt_pow_self (by decide)).le)
    (log_height_finrank_ne_zero_lem_10 ((q _ _ 1 _ _ L z _ (y _ ▸ le_add_left le_rfl) one_ne_zero (M₀ _) deg z.absDef_314
      (small.mono (y _ ▸ le_add_right le_add_self)) (combinatorics_graph_eq_of_matrix_lem_60 _)).trans (Nat.cast_le.2 le_self_add)))
  simp only [hg, ite_true]
  exact m' _ (F.complex, E) _ (Finset.mem_product.2 ⟨mem, Finset.mem_univ _⟩)
    (combinatorics_graph_prop_of_matrix_det_lem_6 d (convex_measure_exists_lem_240 ▸ F.val_fld_1082) f i t u)

end CoreArithmeticNs2522
