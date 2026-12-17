import Proofs.NumberField.NumberFieldMatrixFinrank42
import Proofs.Matrix.MatrixFinrankAlgHomEq

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module

private def matrixDef_107 {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (ι : Type)
    [DecidableEq ι] :
    Matrix ι (ι × n) 𝔽 :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

private theorem matrix_alg_hom_eq_lem_4 {𝔽 n ι κ : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n]
    [DecidableEq n]
    (b : Basis n ℚ 𝔽) (t : Matrix κ ι ℚ) :
    aux_decl_46 b (t.map (algebraMap ℚ 𝔽)) = Matrix.blockDiagonal fun _ : n => t :=
  AuxNs6263.matrix_alg_hom_eq_lem b t

private theorem matrix_eq_lem_296 {M : aux_sym_3844.{0} ℚ} {ι κ J : Type} [Fintype ι] [Fintype κ]
    [Fintype J] [DecidableEq J]
    (t : Matrix κ ι ℚ) (B : M.Sub κ) :
    (AuxStruct26.Sub.aux_decl_151 fun _ : J => B).aux_sym_254 (Matrix.blockDiagonal fun _ : J => t) = AuxStruct26.Sub.aux_decl_151 fun _ : J =>
        B.aux_sym_254 t :=
  AuxStruct26.Sub.ext fun x => by simp only [AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_sym_46, AuxNs6263.matrix_lem_104]

namespace AuxNs3692
variable {A : aux_sym_279} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : AuxNs3692 A.toAuxStruct53 𝔽 ω)

private theorem card_lem_2 : (0 : ℝ) < Fintype.card (Fin (finrank ℚ 𝔽)) := by
  rw [Fintype.card_fin]; exact_mod_cast Module.finrank_pos

private theorem aux_iff_lem_1596 {ι : Type} [Fintype ι] {S T : E.B.M.Sub ι} : E.st.e ι S ≤ E.st.e ι T ↔
    S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (E.st.e ι) h⟩
  have h1 : E.st.e ι (S ⊓ T) = E.st.e ι S := by rw [map_inf, inf_eq_left.2 h]
  have h2 : aux_sym_3844.aux_sym_6360 (S ⊓ T) = aux_sym_3844.aux_sym_6360 S := by
    have h3 := congrArg aux_sym_3844.aux_sym_6360 h1
    rw [E.st.aux_sym_6360, E.st.aux_sym_6360] at h3
    exact mul_left_cancel₀ card_lem_2.ne' h3
  exact inf_eq_left.1 (inf_le_left.eq_of_not_lt fun hlt => (aux_sym_3844.aux_sym_4351 hlt).ne h2)

private theorem aux_sym_8880 {ι : Type} [Fintype ι] : Function.Injective (E.st.e ι) := fun _ _ h =>
  le_antisymm (E.aux_iff_lem_1596.1 h.le) (E.aux_iff_lem_1596.1 h.ge)

private theorem aux_eq_lem_82 {ι : Type} [Fintype ι] : E.ext ι ⊥ = ⊥ :=
  E.aux_sym_8880 (by rw [map_bot (E.st.e ι), E.aux_sym_2495]; exact AuxStruct26.Sub.aux_eq_lem_14133)

private theorem aux_lem_120 {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊓ V) =
    E.ext ι U ⊓ E.ext ι V :=
  E.aux_sym_8880 (by rw [map_inf (E.st.e ι), E.aux_sym_2495, E.aux_sym_2495, E.aux_sym_2495]; exact AuxStruct26.Sub.aux_eq_lem_2226
                      (fun _ => U) fun _ => V)

private theorem aux_lem_205 {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊔ V) =
    E.ext ι U ⊔ E.ext ι V :=
  E.aux_sym_8880 (by rw [map_sup (E.st.e ι), E.aux_sym_2495, E.aux_sym_2495, E.aux_sym_2495]; exact AuxStruct26.Sub.aux_eq_lem_14642
                      (fun _ => U) fun _ => V)

private theorem aux_eq_lem_62 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub ι) :
    E.ext κ (U.map t) = (E.ext ι U).map (t.map (algebraMap ℚ 𝔽)) :=
  E.aux_sym_8880 (by rw [E.st.map, E.aux_sym_2495, E.aux_sym_2495, matrix_alg_hom_eq_lem_4, AuxNs6263.aux_eq_lem_1473])

private theorem alg_hom_eq_of_matrix_lem_5 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub κ) :
    E.ext ι (U.aux_sym_254 t) = (E.ext κ U).aux_sym_254 (t.map (algebraMap ℚ 𝔽)) :=
  E.aux_sym_8880 (by rw [E.st.comap, E.aux_sym_2495, E.aux_sym_2495, matrix_alg_hom_eq_lem_4, matrix_eq_lem_296])

private theorem aux_lem_19961 {ι : Type} [Fintype ι] (U : A.M.Sub ι) : aux_sym_3844.aux_sym_6360 (E.ext ι U) =
    aux_sym_3844.aux_sym_6360 U := by
  have h := E.st.aux_sym_6360 (E.ext ι U)
  rw [E.aux_sym_2495, aux_sym_3844.sum_eq_lem_443, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ card_lem_2.ne' h).symm

private theorem aux_eq_lem_12894 {ι : Type} [Fintype ι] (U V : A.M.Sub ι) :
    AuxStruct315.aux_decl_247 (E.ext ι U) (E.ext ι V) = AuxStruct315.aux_decl_247 U V := by
  rw [AuxStruct315.aux_decl_247, AuxStruct315.aux_decl_247, ← E.aux_lem_205, ← E.aux_lem_120, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150,
      aux_sym_3844.aux_eq_lem_4150,
    aux_sym_3844.aux_eq_lem_4150, E.aux_lem_19961, E.aux_lem_19961]

private theorem matrix_le_lem_46 {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝔽) (S : E.B.M.Sub ι) :
    S.map (c • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [aux_eq_lem_12521, aux_sym_324]
  exact S.1.smul_mem c hx

private theorem sum_eq_lem_923 {n : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
    (j k : n) :
    ∑ m, b.repr 1 m * b.repr (b j * b m) k = if j = k then 1 else 0 := by
  have h : ∑ m, b.repr 1 m • (b j * b m) = b j := by
    simp_rw [← mul_smul_comm, ← Finset.mul_sum, b.sum_repr, mul_one]
  have h2 := congrArg (fun y => b.repr y k) h
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul,
    b.repr_self, Finsupp.single_apply] at h2
  exact h2

private theorem aux_eq_lem_9285 {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) :
    (E.ext _ (E.st.e ι S)).map (matrixDef_107 E.b ι) = S := by
  refine E.aux_sym_8880 ?_
  rw [E.st.map, E.aux_sym_2495]
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, aux_sym_6589, rfl⟩
    have key : aux_sym_4249.aux_sym_47 A.M.W (aux_decl_46 E.b (matrixDef_107 E.b ι)) v =
        ∑ m, aux_sym_4249.aux_sym_47 A.M.W (aux_decl_46 E.b (E.b m • (1 : Matrix ι ι 𝔽))) fun p => v (p, m) := by
      funext ⟨i, k⟩
      simp only [aux_sym_9294, Finset.sum_apply, aux_decl_46, matrixDef_107, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, map_zero,
          Finsupp.coe_zero, Pi.zero_apply,
        zero_smul, apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel,
            Finset.sum_const_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    rw [key]
    refine (E.st.e ι S).1.sum_mem fun m _ => ?_
    have hle : (E.st.e ι S).map (aux_decl_46 E.b (E.b m • (1 : Matrix ι ι 𝔽))) ≤ E.st.e ι S := by
      rw [← E.st.map]; exact OrderHomClass.mono _ (E.matrix_le_lem_46 _ S)
    exact hle ⟨_, AuxStruct26.Sub.aux_sym_46.1 aux_sym_6589 m, rfl⟩
  · refine ⟨fun q => E.b.repr 1 q.2 • x q.1, AuxStruct26.Sub.aux_sym_46.2 fun m =>
        (E.st.e ι S).1.smul_mem (E.b.repr 1 m) hx, ?_⟩
    funext ⟨i, k⟩
    simp only [aux_sym_9294, aux_decl_46, matrixDef_107, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul,
        Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_smul,
      apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, smul_smul, ← Finset.sum_smul]
    simp only [mul_comm _ (E.b.repr 1 _), sum_eq_lem_923, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

private theorem aux_sym_10175 {ι : Type} [Fintype ι] {S : E.B.M.Sub ι} (h : AuxStruct26.AuxNs457 E.B.aux_decl_72 ι S) :
    AuxStruct26.AuxNs457 A.aux_decl_72 (ι × Fin (finrank ℚ 𝔽)) (E.st.e ι S) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [E.step, E.aux_sym_2495]
    exact AuxStruct26.AuxNs457.aux_decl_151 fun _ => AuxStruct26.AuxNs457.gen ⟨x, a, hx, rfl⟩
  | bot => rw [map_bot]; exact AuxStruct26.AuxNs457.bot _
  | inf _ _ a b => rw [map_inf]; exact a.inf b
  | sup _ _ a b => rw [map_sup]; exact a.sup b
  | map t _ a => rw [E.st.map]; exact a.map _
  | comap t _ a => rw [E.st.comap]; exact a.comap _

private theorem aux_sym_11001 {ι : Type} [Fintype ι] {U : A.M.Sub ι} (h : AuxStruct26.AuxNs457 A.aux_decl_72 ι U) :
    AuxStruct26.AuxNs457 E.B.aux_decl_72 ι (E.ext ι U) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← E.step]
    exact AuxStruct26.AuxNs457.gen ⟨x, a, hx, rfl⟩
  | bot => rw [E.aux_eq_lem_82]; exact AuxStruct26.AuxNs457.bot _
  | inf _ _ a b => rw [E.aux_lem_120]; exact a.inf b
  | sup _ _ a b => rw [E.aux_lem_205]; exact a.sup b
  | map t _ a => rw [E.aux_eq_lem_62]; exact a.map _
  | comap t _ a => rw [E.alg_hom_eq_of_matrix_lem_5]; exact a.comap _

private theorem aux_lt_lem_486 {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ S', AuxStruct26.AuxNs457 E.B.aux_decl_72 ι S' ∧ AuxStruct315.aux_decl_247 S S' < ε := by
  classical
  obtain ⟨Y, hY, hd⟩ := A.dense _ (E.st.e ι S) ε hε
  refine ⟨(E.ext _ Y).map (matrixDef_107 E.b ι), (E.aux_sym_11001 hY).map _, ?_⟩
  calc AuxStruct315.aux_decl_247 S ((E.ext _ Y).map (matrixDef_107 E.b ι))
      = AuxStruct315.aux_decl_247 ((E.ext _ (E.st.e ι S)).map (matrixDef_107 E.b ι))
          ((E.ext _ Y).map (matrixDef_107 E.b ι)) := by
        rw [E.aux_eq_lem_9285]
    _ ≤ AuxStruct315.aux_decl_247 (E.ext _ (E.st.e ι S)) (E.ext _ Y) := aux_sym_3844.le_of_matrix_lem_186 _ _ _
    _ = AuxStruct315.aux_decl_247 (E.st.e ι S) Y := E.aux_eq_lem_12894 _ _
    _ < ε := hd

end AuxNs3692

theorem aux_lem_26725 : auxDef_7433 := fun _ _ _ _ _ E =>
  ⟨fun _ _ _ h => E.aux_sym_10175 h, fun _ _ _ h => E.aux_sym_11001 h, fun _ _ S ε hε =>
      E.aux_lt_lem_486 S ε hε⟩

end aux_sym_5167.aux_sym_10058

end

namespace aux_sym_5167.aux_sym_10058
open NumberField Module NumberField.mixedEmbedding aux_sym_349
open scoped nonZeroDivisors

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private lemma ennreal_eq_lem_4 (I : (FractionalIdeal (𝓞 𝔽)⁰ 𝔽)ˣ) :
    minkowskiBound 𝔽 I = ENNReal.ofReal (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 𝔽)⁰ 𝔽)) *
      minkowskiBound 𝔽 1 := by
  rw [minkowskiBound, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis]
  simp only [Units.val_one, map_one, Rat.cast_one, ENNReal.ofReal_one, one_mul, mul_assoc]

private noncomputable def numberFieldDef_84 (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : ℝ :=
  (minkowskiBound 𝔽 1).toReal + 1

private lemma aux_le_lem_879 : 1 ≤ numberFieldDef_84 𝔽 := by
  unfold numberFieldDef_84
  linarith [ENNReal.toReal_nonneg (a := minkowskiBound 𝔽 1)]

private lemma norm_le_lem_86 {x : 𝓞 𝔽} (hx : x ≠ 0) :
    (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h : Algebra.norm ℤ x ≠ 0 := (Algebra.norm_ne_zero_iff).2 hx
  have : (1 : ℤ) ≤ |Algebra.norm ℤ x| := Int.one_le_abs h
  exact_mod_cast this

private lemma finrank_norm_ne_zero_lem_3 {x : 𝓞 𝔽} (hx : x ≠ 0) :
    ∃ y : 𝓞 𝔽, y ≠ 0 ∧ x ∣ y ∧
      house (y : 𝔽) ≤ (numberFieldDef_84 𝔽 * |((Algebra.norm ℤ x : ℤ) : ℝ)|) ^ ((finrank ℚ 𝔽 :
          ℝ)⁻¹) := by
  classical
  set N : ℝ := |((Algebra.norm ℤ x : ℤ) : ℝ)| with h_step_50861
  have hN : 1 ≤ N := norm_le_lem_86 hx
  set M := numberFieldDef_84 𝔽
  have hM : 1 ≤ M := aux_le_lem_879
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  set t : ℝ := (M * N) ^ ((finrank ℚ 𝔽 : ℝ)⁻¹) with h_step_40009
  have aux_sym_9449 : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have htd : t ^ finrank ℚ 𝔽 = M * N := by
    rw [h_step_40009, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd.ne',
        Real.rpow_one]
  have hx' : ((x : 𝔽)) ≠ 0 := by exact_mod_cast hx
  let I : (FractionalIdeal (𝓞 𝔽)⁰ 𝔽)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton _ (x : 𝔽))
        (by rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hx')
  have habs : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 𝔽)⁰ 𝔽) : ℚ) : ℝ) = N := by
    rw [Units.val_mk0, FractionalIdeal.absNorm_span_singleton, ← Algebra.coe_norm_int, h_step_50861]
    push_cast
    rfl
  have hvol : minkowskiBound 𝔽 I < MeasureTheory.volume (convexBodyLT 𝔽 fun _ => t.toNNReal) := by
    rw [ennreal_eq_lem_4, convexBodyLT_volume, habs, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.toNNReal_pow aux_sym_9449, htd]
    have hB : minkowskiBound 𝔽 1 ≠ ⊤ := (minkowskiBound_lt_top 𝔽 1).ne
    calc ENNReal.ofReal N * minkowskiBound 𝔽 1 =
          ENNReal.ofReal (N * (minkowskiBound 𝔽 1).toReal) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hB]
      _ < ENNReal.ofReal (M * N) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          have : M = (minkowskiBound 𝔽 1).toReal + 1 := rfl
          rw [this]
          nlinarith
      _ = 1 * ((M * N).toNNReal : ENNReal) := by rw [one_mul]; rfl
      _ ≤ (convexBodyLTFactor 𝔽 : ENNReal) * ((M * N).toNNReal : ENNReal) := by
          gcongr
          exact_mod_cast one_le_convexBodyLTFactor 𝔽
  obtain ⟨y, hyI, hy0, hyw⟩ := exists_ne_zero_mem_ideal_lt 𝔽 I hvol
  rw [Units.val_mk0, FractionalIdeal.mem_spanSingleton] at hyI
  obtain ⟨z, rfl⟩ := hyI
  have hzx : ((z * x : 𝓞 𝔽) : 𝔽) = z • (x : 𝔽) := by
    rw [Algebra.smul_def]; rfl
  refine ⟨z * x, ?_, dvd_mul_left x z, ?_⟩
  · intro h
    apply hy0
    rw [← hzx, h]
    rfl
  · rw [hzx, house, canonicalEmbedding.norm_le_iff]
    intro φ
    have := hyw (InfinitePlace.mk φ)
    rw [InfinitePlace.apply, Real.coe_toNNReal _ aux_sym_9449] at this
    exact this.le

private lemma aux_eq_lem_1471 (χ : 𝓞 𝔽 → ℝ) (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    {a : 𝓞 𝔽} (ha : a ≠ 0) : ∀ k : ℕ, χ (a ^ k) = k * χ a
  | 0 => by
      have h := hmul 1 1 one_ne_zero one_ne_zero
      rw [one_mul] at h
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      linarith
  | k + 1 => by
      rw [pow_succ, hmul _ _ (pow_ne_zero k ha) ha, aux_eq_lem_1471 χ hmul ha k]
      push_cast
      ring

private lemma log_eq_lem_16 {q : ℤ} (hq : (1 : ℝ) ≤ |(q : ℝ)|) : aux_sym_17 q = Real.log |(q : ℝ)| := by
  rw [aux_sym_17, max_eq_right hq]

private lemma aux_le_lem_2201 (χ : 𝓞 𝔽 → ℝ) (c C : ℝ) (hc : 0 ≤ c)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    (aux_sym_7917 : ∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * aux_sym_2211 a + C) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    χ a ≤ c * aux_sym_4393 a := by
  set d : ℝ := (finrank ℚ 𝔽 : ℝ)
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  set N : ℝ := |((Algebra.norm ℤ a : ℤ) : ℝ)|
  have hN : 1 ≤ N := norm_le_lem_86 ha
  set M := numberFieldDef_84 𝔽
  have hM : 1 ≤ M := aux_le_lem_879
  have aux_sym_5417 : aux_sym_4393 a = Real.log N / d := by
    rw [aux_sym_4393, log_eq_lem_16 hN]
  set K : ℝ := c * Real.log M / d + C
  have key : ∀ k : ℕ, (k : ℝ) * (χ a - c * (Real.log N / d)) ≤ K := by
    intro k
    obtain ⟨y, hy0, ⟨z, hz⟩, hy⟩ := finrank_norm_ne_zero_lem_3 (pow_ne_zero k ha)
    have h_step_18726 : z ≠ 0 := by rintro rfl; exact hy0 (by rw [hz, mul_zero])
    have h1 : (k : ℝ) * χ a ≤ χ y := by
      rw [hz, hmul _ _ (pow_ne_zero k ha) h_step_18726, aux_eq_lem_1471 χ hmul ha k]
      linarith [(aux_sym_7917 z h_step_18726).1]
    have h_step_35146 : |((Algebra.norm ℤ (a ^ k) : ℤ) : ℝ)| = N ^ k := by
      rw [map_pow]; push_cast; rw [abs_pow]
    rw [h_step_35146] at hy
    have hMN : 0 < M * N ^ k := by positivity
    have aux_sym_3753 : 1 ≤ (M * N ^ k) ^ d⁻¹ :=
      Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hN)) (inv_nonneg.2 hd.le)
    have h2 : aux_sym_2211 y ≤ (Real.log M + k * Real.log N) / d := by
      rw [aux_sym_2211]
      calc Real.log (max 1 (house (y : 𝔽))) ≤ Real.log ((M * N ^ k) ^ d⁻¹) :=
            Real.log_le_log (by positivity) (max_le aux_sym_3753 hy)
        _ = (Real.log M + k * Real.log N) / d := by
            rw [Real.log_rpow hMN, Real.log_mul (by positivity) (by positivity), Real.log_pow]
            field_simp
    have h3 := (aux_sym_7917 y hy0).2
    have h4 : c * aux_sym_2211 y ≤ c * ((Real.log M + k * Real.log N) / d) := mul_le_mul_of_nonneg_left h2 hc
    have : c * ((Real.log M + k * Real.log N) / d) =
        c * Real.log M / d + k * (c * (Real.log N / d)) := by
      field_simp
    nlinarith
  rw [aux_sym_5417]
  by_contra hlt
  push Not at hlt
  set ε := χ a - c * (Real.log N / d)
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (K / ε)
  have := key k
  rw [div_lt_iff₀ hε] at hk
  linarith

theorem aux_lem_6827 : numberFieldDef_226 := by
  intro 𝔽 _ _ χ c C hc hmul aux_sym_7917 hint a ha
  set n : ℤ := Algebra.norm ℤ a with hn
  have aux_sym_1930 : n ≠ 0 := (Algebra.norm_ne_zero_iff).2 ha
  have hN : (1 : ℝ) ≤ |(n : ℝ)| := norm_le_lem_86 ha
  set d : ℕ := finrank ℚ 𝔽 with hd
  have h_step_21006 : 0 < d := Module.finrank_pos
  obtain ⟨b, hb⟩ : a ∣ (n : 𝓞 𝔽) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 𝔽) a
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have aux_sym_989 : b ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hb
    exact aux_sym_1930 hb
  have hnb : Algebra.norm ℤ b = n ^ (d - 1) := by
    have h := congrArg (Algebra.norm ℤ) hb
    rw [map_mul, ← hn, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
        RingOfIntegers.rank] at h
    have hd' : d = (d - 1) + 1 := (Nat.succ_pred_eq_of_pos h_step_21006).symm
    rw [← hd, hd', pow_succ'] at h
    exact (mul_left_cancel₀ aux_sym_1930 h).symm
  have hsum : χ a + χ b = c * Real.log |(n : ℝ)| := by
    rw [← hmul a b ha aux_sym_989, ← hb, hint n aux_sym_1930, log_eq_lem_16 hN]
  have h_step_23245 := aux_le_lem_2201 χ c C hc hmul aux_sym_7917 aux_sym_989
  have h_step_26809 := aux_le_lem_2201 χ c C hc hmul aux_sym_7917 ha
  have hlb : aux_sym_4393 b = (((d - 1 : ℕ) : ℝ) * Real.log |(n : ℝ)|) / d := by
    rw [aux_sym_4393, hnb, log_eq_lem_16 (by push_cast; rw [abs_pow]; exact one_le_pow₀ hN)]
    push_cast
    rw [abs_pow, Real.log_pow]
  have hla : aux_sym_4393 a = Real.log |(n : ℝ)| / d := by
    rw [aux_sym_4393, ← hn, log_eq_lem_16 hN]
  rw [hlb] at h_step_23245
  rw [hla] at h_step_26809 ⊢
  have hdR : (0 : ℝ) < d := by exact_mod_cast h_step_21006
  have hcast : (((d - 1 : ℕ) : ℝ)) = d - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at h_step_23245
  have e1 : c * ((((d : ℝ) - 1) * Real.log |(n : ℝ)|) / d) =
      c * Real.log |(n : ℝ)| - c * (Real.log |(n : ℝ)| / d) := by
    field_simp
  apply le_antisymm h_step_26809
  linarith

end aux_sym_5167.aux_sym_10058
