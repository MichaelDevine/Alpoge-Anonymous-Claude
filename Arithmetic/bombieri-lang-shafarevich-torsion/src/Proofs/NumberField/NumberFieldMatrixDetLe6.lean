import Proofs.NumberField.NumberFieldMatrixDet11
import Proofs.NumberField.NumberFieldMatrixFinrank6
import Proofs.NumberField.NumberFieldMatrixLinearMapEq2
import Proofs.NumberField.NumberFieldMvpolyMatrix40

namespace AuxNs4304

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {g M k : ℕ}

theorem aux_le_lem_10553 {X T : Type} [Nonempty X] (S : Finset T) {R : X → X → Prop} {code : X → T → Prop}
    (h : ∀ x y t, code x t → code y t → R x y) :
    ∃ S' : Finset X, S'.card ≤ S.card ∧ ∀ x, ∀ t ∈ S, code x t → ∃ y ∈ S', R x y := by
  classical
  exact ⟨S.image fun t => Classical.epsilon (code · t), Finset.card_image_le, fun x t ht hx =>
    ⟨_, Finset.mem_image_of_mem _ ht, h x _ t hx (Classical.epsilon_spec (p := (code · t)) ⟨x, hx⟩)⟩⟩

open AuxNs2092.K Module Height in
theorem number_field_matrix_le_lem (M₀ : M ≠ 0) (h_step_21241 : 8 ∣ M) (level : auxDef_8533 g ∣ M) (H : ℕ) :
    ∃ S : Finset (Matrix (Fin g) (Fin g) ℂ), S.card ≤ listSumDef_2 g M H ∧ ∀ (L : Type) [Field L] [NumberField L]
      (z : AuxNs4635 g M L), finrank ℚ L ≤ H → mulHeight z.y ≤ H → ∃ Ω ∈ S, ∃ (T : Matrix (Fin g) (Fin g) ℂ)
        (U : Matrix _ _ ℤ), T * matrixComplexDef_84 z.Ω = matrixComplexDef_84 Ω * U.map ((↑) : ℤ → ℂ) ∧
          Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ := by
  classical
  obtain ⟨Z, c, m⟩ := finset_sum_lem_13 (listDef_27 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  obtain ⟨S, hS, rep⟩ := aux_le_lem_10553 (Fintype.piFinset fun _ : aux_sym_6119 (Fin g) M × aux_sym_6119 (Fin g) M => Z)
    (R := fun Ω Ω' : Matrix (Fin g) (Fin g) ℂ => aux_sym_4990 Ω' ∧ ∃ c : ℂ, aux_sym_1156 M Ω = c • aux_sym_1156 M Ω')
    (code := fun Ω t => aux_sym_4990 Ω ∧ t = fun b => aux_sym_1156 M Ω b.1 / aux_sym_1156 M Ω b.2) fun Ω Ω' t ⟨s, e⟩ ⟨s', e'⟩ => by
      obtain ⟨b, hb⟩ := Function.ne_iff.1 (aux_ne_zero_lem_1156 s (even_iff_two_dvd.2 (.trans (by decide) h_step_21241)) M₀ 0)
      replace hb : aux_sym_1156 M Ω b ≠ 0 := fun q => hb (by
        rw [aux_eq_lem_13289 s, aux_sym_79, zero_add, show aux_sym_4578 _ _ = 0 from q, mul_zero, Pi.zero_apply])
      refine ⟨s', aux_sym_1156 M Ω b / aux_sym_1156 M Ω' b, funext fun a => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show _ / _ = _ / _ from congrFun (e'.symm.trans e) (a, b),
        div_mul_cancel₀ _ hb]
  refine ⟨S, hS.trans (by simpa [listSumDef_2] using Nat.pow_le_pow_left c _), fun L _ _ z hd hy => ?_⟩
  obtain ⟨Ω, mem, s, c, q⟩ := rep z.Ω _ (Fintype.mem_piFinset.2 fun b => by
    obtain ⟨κ, aux_sym_6518, e⟩ := z.aux_sym_8965
    obtain ⟨l, a, o, r⟩ := ne_zero_of_finrank_ring_hom_lem z.i hd ((aux_le_lem_8101 z.y b.1 b.2).trans hy)
    refine m _ l a o ?_
    simpa only [e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ aux_sym_6518, Function.comp_apply] using r)
    ⟨z.aux_sym_5808, rfl⟩
  exact ⟨Ω, mem, matrix_complex_eq_of_number_field_lem z M₀ level s q⟩

omit [DecidableEq κ] in
theorem AuxNs5872.of_matrix_complex_lem {P P' : Matrix (Fin g) κ ℂ} {j j' : Matrix κ κ ℝ} (h : AuxNs5872 P j) (h' : AuxNs5872 P' j')
    {U : Matrix κ κ ℤ} {A : Matrix (Fin g) (Fin g) ℂ} (k : P' * U.map ((↑) : ℤ → ℂ) = A * P) : AuxNs246 j j' U := by
  have m (X Y : Matrix κ κ ℝ) : (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have e : P' * (U.map ((↑) : ℤ → ℝ) * j).map ((↑) : ℝ → ℂ) =
      P' * (j' * U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) := by
    rw [m, m, show (U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = U.map (↑) from rfl, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h'.1, k, Matrix.smul_mul, k, Matrix.mul_assoc, h.1, Matrix.mul_smul]
  ext a b
  exact congrFun (h'.2.1 (a₁ := fun a => _) (a₂ := fun a => _) (funext fun i => congrFun (congrFun e i) b)) a

theorem eq_of_matrix_lem_108 {C D : Matrix κ κ ℤ} (k₀ : k ≠ 0) (h : D * C = k • 1) : C * D = k • 1 := by
  have d : C.det ≠ 0 := fun e => by
    have := congrArg det h
    rw [det_mul, e, mul_zero, ← natCast_zsmul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 k₀) this.symm
  have e : C * D * C * C.adjugate = k • 1 * C * C.adjugate := by
    rw [Matrix.mul_assoc C, h, Matrix.mul_smul, Matrix.smul_mul k 1, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc _ C, mul_adjugate, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_one] at e
  exact smul_right_injective _ d e

def matrixZmodDef_9 (k : ℕ) (C : Matrix κ κ ℤ) : Set (κ → ZMod k) := Set.range fun (m : κ → ℤ) i => (C *ᵥ m) i

theorem eq_of_matrix_lem_200 {C C' D : Matrix κ κ ℤ} (h : C' * D = k • 1)
    (e : matrixZmodDef_9 k C = matrixZmodDef_9 k C') : ∃ a, C = C' * a := by
  have (l : κ) : ∃ m, C *ᵥ Pi.single l 1 = C' *ᵥ m := by
    obtain ⟨m, hm⟩ := e.le ⟨Pi.single l 1, rfl⟩
    choose q hq using fun j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun hm j)
    refine ⟨m + D *ᵥ q, funext fun j => ?_⟩
    rw [mulVec_add, mulVec_mulVec, h, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, ← hq,
      add_sub_cancel]
  choose m hm using this
  refine ⟨of fun i l => m l i, ext fun i l => ?_⟩
  simpa [mul_apply, mulVec, dotProduct, Pi.single_apply] using congrFun (hm l) i

def AuxNs5857 (k : ℕ) (x : Matrix (AuxNs257 g) (AuxNs257 g) ℝ × Matrix (AuxNs257 g) (AuxNs257 g) ℤ)
    (t : Matrix (Fin g) (Fin g) ℂ × Set (AuxNs257 g → ZMod k)) : Prop :=
  ∃ (N : Matrix (Fin g) (Fin g) ℂ) (C D : Matrix (AuxNs257 g) (AuxNs257 g) ℤ), IsUnit N.det ∧
    AuxNs5872 (N * (matrixComplexDef_84 t.1 * C.map ((↑) : ℤ → ℂ))) x.1 ∧ Cᵀ * -J (Fin g) ℤ * C = x.2 ∧ D * C = k • 1 ∧
      matrixZmodDef_9 k C = t.2

theorem AuxNs5857.aux_lem_392 (k₀ : k ≠ 0) {x y : Matrix (AuxNs257 g) (AuxNs257 g) ℝ × Matrix (AuxNs257 g) (AuxNs257 g) ℤ} {t}
    (hx : AuxNs5857 k x t) (hy : AuxNs5857 k y t) : ∃ a, IsUnit a ∧ AuxNs246 x.1 y.1 a ∧ aᵀ * y.2 * a = x.2 := by
  obtain ⟨N, C, D, u, p, f, d, r⟩ := hx
  obtain ⟨N', C', D', -, p', f', d', r'⟩ := hy
  obtain ⟨a, ha⟩ := eq_of_matrix_lem_200 (eq_of_matrix_lem_108 k₀ d') (r.trans r'.symm)
  obtain ⟨b, hb⟩ := eq_of_matrix_lem_200 (eq_of_matrix_lem_108 k₀ d) (r'.trans r.symm)
  have aux_sym_1303 : a * b = 1 := by
    have : D' * C' = D' * C' * (a * b) := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc C', ← ha, ← hb]
    rw [d', Matrix.smul_mul, Matrix.one_mul, ← natCast_zsmul, ← natCast_zsmul] at this
    exact (smul_right_injective _ (Nat.cast_ne_zero.2 k₀) this).symm
  refine ⟨a, .of_mul_eq_one b aux_sym_1303, p.of_matrix_complex_lem p' (A := N' * N⁻¹) ?_, ?_⟩
  · rw [Matrix.mul_assoc N' N⁻¹, nonsing_inv_mul_cancel_left _ _ u, ha, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 2
    exact (Matrix.map_mul (f := Int.castRingHom ℂ)).symm
  · rw [← f, ← f', ha, transpose_mul]
    simp only [Matrix.mul_assoc]

theorem of_matrix_det_lem_46 {Ω Ω' N T : Matrix (Fin g) (Fin g) ℂ} {C D U E : Matrix (AuxNs257 g) (AuxNs257 g) ℤ} {j}
    (d : N.det ≠ 0) (p : AuxNs5872 (N * (matrixComplexDef_84 Ω * C.map ((↑) : ℤ → ℂ))) j) (f : Cᵀ * -J (Fin g) ℤ * C = E)
    (i : D * C = k • 1) (t : T * matrixComplexDef_84 Ω = matrixComplexDef_84 Ω' * U.map ((↑) : ℤ → ℂ))
    (u : Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ) : AuxNs5857 k (j, E) (Ω', matrixZmodDef_9 k (U * C)) := by
  have m (X Y : Matrix (AuxNs257 g) (AuxNs257 g) ℤ) :
      (X * Y).map ((↑) : ℤ → ℂ) = X.map ((↑) : ℤ → ℂ) * Y.map ((↑) : ℤ → ℂ) :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  obtain ⟨V, hV⟩ : ∃ V, V * U = 1 := ⟨-J (Fin g) ℤ * (Uᵀ * J (Fin g) ℤ), by
    rw [Matrix.mul_assoc, u, Matrix.neg_mul, J_squared, neg_neg]⟩
  have hT : IsUnit T.det := by
    refine isUnit_det_of_right_inverse (B := matrixComplexDef_84 Ω * V.map ((↑) : ℤ → ℂ) *
      (fromRows 0 1 : Matrix (AuxNs257 g) (Fin g) ℂ)) ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, t, Matrix.mul_assoc (matrixComplexDef_84 Ω'), ← m, mul_eq_one_comm.1 hV]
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

open NumberField Module AuxNs5712 AuxNs1944 aux_sym_4240 aux_sym_4240.aux_sym_7528 aux_sym_9917 in
theorem AuxNs769.aux_lem_23551 {K : SchemeGaloisNs.AuxStruct297} [NumberField K] {A : SchemeGaloisNs.AuxNs4256 K} {σ : K →+* ℂ} {U}
    {t : Fin (SchemeGaloisNs.dim A) → _} {u : _ →+ SchemeGaloisNs.aux_sym_3628 A σ} {b n : ℕ} {Ω} (h : AuxNs769 u.ker Ω k) (k₀ : k ≠ 0)
    (M₀ : M ≠ 0) (h_step_21241 : 8 ∣ M) (hb : finrank ℚ K ≤ b) (hA : SchemeGaloisNs.dim A ≤ b)
    (good : ∀ (w : SchemeGaloisNs.AuxNs5604 K) (E : SchemeGaloisNs.AuxNs79 w), n < E.p → SchemeGaloisNs.AuxNs6688 A w)
    (x : SchemeGaloisNs.RingHomComplexDerivStruct (U := U) t u) : ∃ (L : SchemeGaloisNs.AuxStruct297) (_ : NumberField L) (z : AuxNs4635 _ M L),
      z.Ω = Ω ∧ finrank ℚ L ≤ auxDef_6245 (b + M + k) := by
  obtain ⟨h_step_54887, N, hN, ker, exp⟩ := h
  obtain ⟨P, out, -⟩ := aux_lem_15662 K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := aux_lem_8347 (A := aux_sym_3836 A) (g := SchemeGaloisNs.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_step_54887 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := number_field_finrank_le_of_matrix_lem_2 (n := b + M + k) (hb.trans (by omega))
    (by omega) M₀ (by omega) h_step_21241 (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.aux_decl_215 k₀ r)
    (by omega) k₀ le_add_self fun _ => B.aux_sym_4565 k₀ r
  exact ⟨L, ‹_›, z, eq, le_add_right deg⟩

theorem computable_eq_lem_6 {α : Type} [Primcodable α] {b m f h g : α → ℕ} (hb : Computable b) (hm : Computable m)
    (hf : Computable f) (hh : Computable h) (hg : Computable g) : ∃ Y : α → ℕ, Computable Y ∧
      ∀ x, auxDef_6245 (b x + m x + f x) + h x + (g x + g x + 1 + m x) = Y x :=
  have := computable_lem_25
  ⟨fun x => auxDef_6245 (b x + m x + f x) + h x + (g x + g x + 1 + m x), by fun_prop, fun _ => rfl⟩

theorem computable_lem_154 : Computable auxDef_8533 := by
  have h : Computable fun g => auxDef_10764 g 2 := computable_lem_690.comp .id (.const 2)
  unfold auxDef_8533
  exact aux_sym_9224.aux_sym_7783.mul (.const 2) (aux_sym_9224.aux_sym_7783.aux_decl_18 (aux_sym_9224.aux_sym_7783.mul (by fun_prop) h))

theorem computable_eq_lem_3 {α : Type} [Primcodable α] {m f h g : α → ℕ} (hm : Computable m) (hf : Computable f)
    (hh : Computable h) (hg : Computable g) : ∃ R : α → ℕ, Computable R ∧
      ∀ x, R x = listSumDef_2 (g x) (m x) (3 ^ h x) * 2 ^ f x ^ (g x + g x) := by
  refine ⟨_, ?_, fun _ => rfl⟩
  obtain ⟨W, hW, e⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H,
      ((listDef_27 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum = W H :=
    ⟨_, AuxNs1944.aux_sym_7783.computable_sum_of_list_lem_4 (AuxNs1944.aux_sym_7783.map computable_lem_819 (AuxNs1944.aux_sym_7783.aux_decl_250 .snd)), fun _ => rfl⟩
  simp only [listSumDef_2, e]
  fun_prop

theorem of_computable_lem_47 {β : ℕ → ℕ} (hβ : Computable β) (l : computableDef_171 β) : matrixComputableFinsetDef β := by
  classical
  obtain ⟨H, hH, low⟩ := l
  obtain ⟨Q, hQ, q⟩ := aux_sym_1165
  obtain ⟨M, hM, M₀, h_step_21241, level⟩ : ∃ M : ℕ → ℕ, Computable M ∧ (∀ g, M g ≠ 0) ∧ (∀ g, 8 ∣ M g) ∧
      ∀ g, auxDef_8533 g ∣ M g :=
    ⟨fun g => 8 * auxDef_8533 g, aux_sym_9224.aux_sym_7783.mul (.const 8) computable_lem_154,
      fun g => by unfold auxDef_8533; positivity, fun _ => dvd_mul_right _ _, fun _ => dvd_mul_left _ _⟩
  obtain ⟨G, hG, bound⟩ : ∃ G : ℕ × ℕ → ℕ, Computable G ∧ ∀ n k, H n k = G (n, k) := ⟨_, hH, fun _ _ => rfl⟩
  simp only [bound] at low
  obtain ⟨Y, hY, y⟩ := computable_eq_lem_6 (α := (ℕ × ℕ) × ℕ) (b := fun x => β x.1.1) (m := fun x => M x.2)
    (f := fun x => x.1.2.factorial) (h := fun x => G x.1) (g := fun x => x.2) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) .snd
  obtain ⟨R, hR, r⟩ := computable_eq_lem_3 (α := (ℕ × ℕ) × ℕ) (m := fun x => M x.2) (f := fun x => x.1.2.factorial)
    (h := fun x => Q (Y x) + Y x) (g := fun x => x.2) (by fun_prop) (by fun_prop) (by fun_prop) .snd
  obtain ⟨B, hB, sum⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ x, ∀ g ≤ β x.1, R (x, g) ≤ B x :=
    ⟨fun x => ((List.range (β x.1 + 1)).map fun g => R (x, g)).sum, by fun_prop,
      fun x g => list_sum_le_lem_4 fun g => R (x, g)⟩
  refine ⟨fun n k => B (n, k), hB, fun n k => ?_⟩
  replace y := fun g => y ((n, k), g)
  dsimp only at y
  have k₀ := k.factorial_ne_zero
  have := NeZero.mk k₀
  choose S c m using fun g =>
    number_field_matrix_le_lem (M₀ g) (h_step_21241 g) (level g) (3 ^ (Q (Y ((n, k), g)) + Y ((n, k), g)))
  choose S' c' m' using fun g => aux_le_lem_10553 (S g ×ˢ Finset.univ)
    fun x y t => AuxNs5857.aux_lem_392 (g := g) (x := x) (y := y) (t := t) k₀
  refine ⟨fun g => if g ≤ β n then S' g else ∅, fun g => ?_, fun K _ A σ g F hb hg hK good E hE => ?_⟩
  · beta_reduce
    split_ifs with hg
    · refine (c' g).trans (le_trans ?_ (sum (n, k) g hg))
      rw [Finset.card_product, r]
      exact Nat.mul_le_mul (c g) (by simp)
    · exact Nat.zero_le _
  obtain rfl := F.dim_eq
  obtain ⟨Ω, N, X, s, d, aux_sym_5201, f⟩ := matrix_det_ne_zero_lem_33 F.fld_501 hE.alternating hE.positive
  obtain ⟨E', h_step_42058⟩ := hE.exponent
  have i : E' * (Xᵀ * -J _ ℤ) * X = k.factorial • 1 := by rw [Matrix.mul_assoc, f, h_step_42058]
  have cast (m : AuxNs257 _ → ℤ) :
      (F.period *ᵥ fun i => (m i : ℂ)) = N *ᵥ matrixComplexDef_84 Ω *ᵥ fun i => ((X *ᵥ m) i : ℂ) := by
    rw [← aux_sym_5201, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  have cover : AuxNs769 F.exp.ker Ω k.factorial := by
    refine ⟨s, N, d, fun v q => ((F.kernel _).1 q).elim fun m q => ⟨X *ᵥ m, Eq.symm
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) (q.trans (cast m)))⟩, ?_⟩
    rintro _ ⟨v, rfl⟩
    refine (F.kernel _).2 ⟨(E' * (Xᵀ * -J _ ℤ)) *ᵥ v, ?_⟩
    rw [cast, mulVec_mulVec v, eq_of_matrix_lem_108 k₀ i, smul_mulVec, one_mulVec, ← mulVec_smul]
    exact congrArg _ (map_nsmul ((matrixComplexDef_84 Ω).mulVecLin.toAddMonoidHom.comp
      ((Int.castAddHom ℂ).compLeft _)) _ v).symm
  have small := low n k K A _ _ _ _ hb hg hK good F.exp_fld_19 Ω cover
  obtain ⟨L, _, z, rfl, deg⟩ := cover.aux_lem_23551 k₀ (M₀ (SchemeGaloisNs.dim A)) (h_step_21241 _) hb hg good F.exp_fld_19
  replace deg := y _ ▸ le_add_right (le_add_right deg)
  obtain ⟨Ω, mem, T, U, t, u⟩ := m _ L z ((le_add_left deg).trans (Nat.lt_pow_self (by decide)).le)
    (aux_le_lem_8027 ((q _ _ 1 _ _ L z _ (y _ ▸ le_add_left le_rfl) one_ne_zero (M₀ _) deg z.aux_sym_5808
      (small.mono (y _ ▸ le_add_right le_add_self)) (of_matrix_complex_lem_60 _)).trans (Nat.cast_le.2 le_self_add)))
  simp only [hg, ite_true]
  exact m' _ (F.complex, E) _ (Finset.mem_product.2 ⟨mem, Finset.mem_univ _⟩)
    (of_matrix_det_lem_46 d (aux_sym_5201 ▸ F.fld_501) f i t u)

end AuxNs4304
