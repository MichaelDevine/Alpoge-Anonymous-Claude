import Statements.VojtaConjecture
import Proofs.WittSubspace.TowerBoundsPolynomialRingsMvpoly

noncomputable section

set_option smartUnfolding false in
theorem SchemesCurvesNs864.core_arithmetic_eq_lem_7644 : @VojtaConjecture.AbcStatement.tower = @AbcStatement.tower := rfl

theorem SchemesCurvesNs864.schemes_curves_eq_lem_3682 : @VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.fiveExponentials = @Arithmetic2.V.SharpForm.fiveExponentials := by
  funext b
  unfold VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.fiveExponentials Arithmetic2.V.SharpForm.fiveExponentials
  rw [SchemesCurvesNs864.core_arithmetic_eq_lem_7644]

theorem SchemesCurvesNs864.prime_eq_lem_186 : @VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.threeFold = @Arithmetic2.V.SharpForm.threeFold := by
  funext b j
  unfold VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.threeFold Arithmetic2.V.SharpForm.threeFold
  rw [SchemesCurvesNs864.core_arithmetic_eq_lem_7644]

set_option smartUnfolding false in
theorem SchemesCurvesNs864.definitions_rfl_bridge :
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.Arithmetic2.V.EffectiveForm.Bounded2 ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.Arithmetic2.V.EffectiveForm.Exceptional ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.Arithmetic2.V.EffectiveForm.AlgOfSize ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.generatedField = @_root_.Arithmetic2.V.EffectiveForm.gen ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsRegularAt.{0} = @_root_.Arithmetic2.V.SchemeSetting.PolynomialRingsNs314.{0} ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place = @_root_.Arithmetic2.CompleteVarieties.Place ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.norm = @_root_.Arithmetic2.CompleteVarieties.Place.norm ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.logNorm = @_root_.Arithmetic2.CompleteVarieties.Place.logNorm ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.bound = @_root_.Arithmetic2.CompleteVarieties.Place.bound ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.LiesOver = @_root_.Arithmetic2.CompleteVarieties.Place.LiesOver2 ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.IsPartOfParameters = @_root_.Arithmetic2.CompleteVarieties.IsPartOfParameters ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.HasNormalCrossings = @_root_.Arithmetic2.CompleteVarieties.HasNormalCrossings ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.factorial = @_root_.Arithmetic2.CompleteVarieties.factorial_2 ∧
    @_root_.VojtaConjecture.Arithmetic.TowerBounds.weilTerm = @_root_.Arithmetic2.TowerBounds.weilTerm ∧
    @_root_.VojtaConjecture.Arithmetic.TowerBounds.logRoot = @_root_.Arithmetic2.TowerBounds.logRoot :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace SchemesCurvesNs864.SchemesCurvesNs796

variable {k : Type} [Field k]

@[reducible] def var (V : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k) : _root_.Arithmetic2.CompleteVarieties.SchemesCurvesPointsNs k :=
  @_root_.Arithmetic2.CompleteVarieties.SchemesCurvesPointsNs.mk k _ V.X V.toBase V.isIntegral V.isProper V.dim V.smooth V.algebra V.algebraMap_eq

variable {V : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k}

def pt {F : Type} [Field F] [Algebra k F] (P : V.Point F) : (var V).CoreArithmeticNs62 F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def submoduleDef_184 {F : Type} [Field F] [Algebra k F] (P : (var V).CoreArithmeticNs62 F) : V.Point F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def val_iff_lem_160 (D : V.Divisor) : (var V).SchemesCurvesNs8 := ⟨D.eqn, D.locally⟩

def logHeightFinrankDef_2 (l : V.LocalHeight) : (var V).SchemesCurvesNs790 := fun F _ _ _ P w => l F (submoduleDef_184 P) w

def core_arithmetic_eq_lem_4136 [NumberField k] {q s : ℕ} (𝒜 : V.Atlas q s) : (var V).MatrixLinearNs52 q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.coordinates, 𝒜.ne_zero, 𝒜.generates, 𝒜.independent⟩

def lta [NumberField k] {q s : ℕ} (𝒜 : (var V).MatrixLinearNs52 q s) : V.Atlas q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.mvpolyPolyDef_1202, 𝒜.ne_zero, 𝒜.schemes_curves_ne_zero_lem_170, 𝒜.independent⟩

def matrix_linear_eq_lem_14106 [NumberField k] {K D A : V.Divisor} {g : ℕ} (Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g) :
    _root_.Arithmetic2.TowerBounds.Data2 (val_iff_lem_160 K) (val_iff_lem_160 D) (val_iff_lem_160 A) g :=
  ⟨Δ.q, Δ.s, core_arithmetic_eq_lem_4136 Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

def artin_galois_le_lem_3348 [NumberField k] {K D A : V.Divisor} {g : ℕ} (Δ : _root_.Arithmetic2.TowerBounds.Data2 (val_iff_lem_160 K) (val_iff_lem_160 D) (val_iff_lem_160 A) g) :
    _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g :=
  ⟨Δ.q, Δ.s, lta Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

theorem abelian_heights_prop_of_ideal_prime_lem_4 {D : V.Divisor} {l : V.LocalHeight} (h : D.IsWeilFunction l) : (val_iff_lem_160 D).IsLogAbsExistsPred14 (logHeightFinrankDef_2 l) := by
  intro x
  obtain ⟨U, f, s, t, h1, h2, h3, h4⟩ := h x
  refine ⟨U, f, s, t, h1, h2, h3, fun N => ?_⟩
  obtain ⟨N', h5⟩ := h4 N
  exact ⟨N', fun F _ _ _ P w => h5 F (submoduleDef_184 P) w⟩

theorem schemes_curves_prop_lem_1106 [NumberField k] {K D A : V.Divisor} {g : ℕ} {Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.LocalHeight} {N : ℕ+}
    (h : Δ.IsModulus e ε lK lD lA N) : (matrix_linear_eq_lem_14106 Δ).IsAbelianHeightsNeZeroPred52 e ε (logHeightFinrankDef_2 lK) (logHeightFinrankDef_2 lD) (logHeightFinrankDef_2 lA) N :=
  ⟨fun F _ _ _ P w i => h.1 F (submoduleDef_184 P) w i, fun F _ _ _ P w i => h.2.1 F (submoduleDef_184 P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (submoduleDef_184 P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (submoduleDef_184 P) hP⟩

theorem modOf [NumberField k] {K D A : V.Divisor} {g : ℕ} {Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.LocalHeight} {N : ℕ+}
    (h : (matrix_linear_eq_lem_14106 Δ).IsAbelianHeightsNeZeroPred52 e ε (logHeightFinrankDef_2 lK) (logHeightFinrankDef_2 lD) (logHeightFinrankDef_2 lA) N) : Δ.IsModulus e ε lK lD lA N :=
  ⟨fun F _ _ _ P w i => h.1 F (pt P) w i, fun F _ _ _ P w i => h.2.1 F (pt P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (pt P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (pt P) hP⟩

theorem core_arithmetic_iff_lem_764 {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (H : _root_.Arithmetic2.TowerBounds.ClosedStruct4 G T) :
    _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaExplicitWith G T := by
  intro k _ _ V K D A hK hD hA
  obtain ⟨⟨g₀, ⟨h_step_hyp_61374⟩⟩, h⟩ := H k (var V) (val_iff_lem_160 K) (val_iff_lem_160 D) (val_iff_lem_160 A) hK hD hA
  refine ⟨⟨g₀, ⟨artin_galois_le_lem_3348 h_step_hyp_61374⟩⟩, fun g Δ => ⟨(h g (matrix_linear_eq_lem_14106 Δ)).1, fun ε hε lK lD lA => ?_⟩⟩
  obtain ⟨h1, h2⟩ := (h g (matrix_linear_eq_lem_14106 Δ)).2 ε hε (logHeightFinrankDef_2 lK) (logHeightFinrankDef_2 lD) (logHeightFinrankDef_2 lA)
  refine ⟨fun a b c => ?_, fun N hN S F _ _ _ P B hP => h2 N (schemes_curves_prop_lem_1106 hN) S F (pt P) B hP⟩
  obtain ⟨N, hN⟩ := h1 (abelian_heights_prop_of_ideal_prime_lem_4 a) (abelian_heights_prop_of_ideal_prime_lem_4 b) (abelian_heights_prop_of_ideal_prime_lem_4 c)
  exact ⟨N, modOf hN⟩

theorem both (H : _root_.Arithmetic2.TowerBounds.PolynomialRingsStruct450) : _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaBothDegrees := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨h1, Z, B, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, h2⟩ := H k (var V) (val_iff_lem_160 K) (val_iff_lem_160 D) (val_iff_lem_160 A) hK hD hA ε hε
  refine ⟨fun r => ?_, Z, B, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, fun S lK lD lA a b c => ?_⟩
  · obtain ⟨Y, core_arithmetic_le_lem_1694, y2, h3⟩ := h1 r
    refine ⟨Y, core_arithmetic_le_lem_1694, y2, fun S lK lD lA a b c => ?_⟩
    obtain ⟨C, h4⟩ := h3 S (logHeightFinrankDef_2 lK) (logHeightFinrankDef_2 lD) (logHeightFinrankDef_2 lA) (abelian_heights_prop_of_ideal_prime_lem_4 a) (abelian_heights_prop_of_ideal_prime_lem_4 b) (abelian_heights_prop_of_ideal_prime_lem_4 c)
    exact ⟨C, fun F _ _ _ hr P hP => h4 F hr (pt P) hP⟩
  · obtain ⟨C, h4⟩ := h2 S (logHeightFinrankDef_2 lK) (logHeightFinrankDef_2 lD) (logHeightFinrankDef_2 lA) (abelian_heights_prop_of_ideal_prime_lem_4 a) (abelian_heights_prop_of_ideal_prime_lem_4 b) (abelian_heights_prop_of_ideal_prime_lem_4 c)
    exact ⟨C, fun F _ _ _ P hP => h4 F (pt P) hP⟩

end SchemesCurvesNs864.SchemesCurvesNs796

namespace SchemesCurvesNs864.SchemesCurvesNs46

variable {k : Type} [Field k]

@[reducible] def var (V : _root_.Arithmetic2.CompleteVarieties.SchemesCurvesPointsNs k) : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k :=
  @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety.mk k _ V.X V.toBase V.isIntegral V.isProper V.dim V.smooth V.algebra V.algebraMap_eq

variable {V : _root_.Arithmetic2.CompleteVarieties.SchemesCurvesPointsNs k}

def pt {F : Type} [Field F] [Algebra k F] (P : V.CoreArithmeticNs62 F) : (var V).Point F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def submoduleDef_184 {F : Type} [Field F] [Algebra k F] (P : (var V).Point F) : V.CoreArithmeticNs62 F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def val_iff_lem_160 (D : V.SchemesCurvesNs8) : (var V).Divisor := ⟨D.eqn, D.locally⟩

def logHeightFinrankDef_2 (l : V.SchemesCurvesNs790) : (var V).LocalHeight := fun F _ _ _ P w => l F (submoduleDef_184 P) w

def core_arithmetic_eq_lem_4136 [NumberField k] {q s : ℕ} (𝒜 : V.MatrixLinearNs52 q s) : (var V).Atlas q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.mvpolyPolyDef_1202, 𝒜.ne_zero, 𝒜.schemes_curves_ne_zero_lem_170, 𝒜.independent⟩

def lta [NumberField k] {q s : ℕ} (𝒜 : (var V).Atlas q s) : V.MatrixLinearNs52 q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.coordinates, 𝒜.ne_zero, 𝒜.generates, 𝒜.independent⟩

def matrix_linear_eq_lem_14106 [NumberField k] {K D A : V.SchemesCurvesNs8} {g : ℕ} (Δ : _root_.Arithmetic2.TowerBounds.Data2 K D A g) :
    _root_.VojtaConjecture.Arithmetic.TowerBounds.Data (val_iff_lem_160 K) (val_iff_lem_160 D) (val_iff_lem_160 A) g :=
  ⟨Δ.q, Δ.s, core_arithmetic_eq_lem_4136 Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

def artin_galois_le_lem_3348 [NumberField k] {K D A : V.SchemesCurvesNs8} {g : ℕ} (Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data (val_iff_lem_160 K) (val_iff_lem_160 D) (val_iff_lem_160 A) g) :
    _root_.Arithmetic2.TowerBounds.Data2 K D A g :=
  ⟨Δ.q, Δ.s, lta Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

theorem abelian_heights_prop_of_ideal_prime_lem_4 {D : V.SchemesCurvesNs8} {l : V.SchemesCurvesNs790} (h : D.IsLogAbsExistsPred14 l) : (val_iff_lem_160 D).IsWeilFunction (logHeightFinrankDef_2 l) := by
  intro x
  obtain ⟨U, f, s, t, h1, h2, h3, h4⟩ := h x
  refine ⟨U, f, s, t, h1, h2, h3, fun N => ?_⟩
  obtain ⟨N', h5⟩ := h4 N
  exact ⟨N', fun F _ _ _ P w => h5 F (submoduleDef_184 P) w⟩

theorem schemes_curves_prop_lem_1106 [NumberField k] {K D A : V.SchemesCurvesNs8} {g : ℕ} {Δ : _root_.Arithmetic2.TowerBounds.Data2 K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.SchemesCurvesNs790} {N : ℕ+}
    (h : Δ.IsAbelianHeightsNeZeroPred52 e ε lK lD lA N) : (matrix_linear_eq_lem_14106 Δ).IsModulus e ε (logHeightFinrankDef_2 lK) (logHeightFinrankDef_2 lD) (logHeightFinrankDef_2 lA) N :=
  ⟨fun F _ _ _ P w i => h.1 F (submoduleDef_184 P) w i, fun F _ _ _ P w i => h.2.1 F (submoduleDef_184 P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (submoduleDef_184 P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (submoduleDef_184 P) hP⟩

theorem modOf [NumberField k] {K D A : V.SchemesCurvesNs8} {g : ℕ} {Δ : _root_.Arithmetic2.TowerBounds.Data2 K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.SchemesCurvesNs790} {N : ℕ+}
    (h : (matrix_linear_eq_lem_14106 Δ).IsModulus e ε (logHeightFinrankDef_2 lK) (logHeightFinrankDef_2 lD) (logHeightFinrankDef_2 lA) N) : Δ.IsAbelianHeightsNeZeroPred52 e ε lK lD lA N :=
  ⟨fun F _ _ _ P w i => h.1 F (pt P) w i, fun F _ _ _ P w i => h.2.1 F (pt P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (pt P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (pt P) hP⟩

theorem core_arithmetic_iff_lem_764 {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (H : _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaExplicitWith G T) :
    _root_.Arithmetic2.TowerBounds.ClosedStruct4 G T := by
  intro k _ _ V K D A hK hD hA
  obtain ⟨⟨g₀, ⟨h_step_hyp_61374⟩⟩, h⟩ := H k (var V) (val_iff_lem_160 K) (val_iff_lem_160 D) (val_iff_lem_160 A) hK hD hA
  refine ⟨⟨g₀, ⟨artin_galois_le_lem_3348 h_step_hyp_61374⟩⟩, fun g Δ => ⟨(h g (matrix_linear_eq_lem_14106 Δ)).1, fun ε hε lK lD lA => ?_⟩⟩
  obtain ⟨h1, h2⟩ := (h g (matrix_linear_eq_lem_14106 Δ)).2 ε hε (logHeightFinrankDef_2 lK) (logHeightFinrankDef_2 lD) (logHeightFinrankDef_2 lA)
  refine ⟨fun a b c => ?_, fun N hN S F _ _ _ P B hP => h2 N (schemes_curves_prop_lem_1106 hN) S F (pt P) B hP⟩
  obtain ⟨N, hN⟩ := h1 (abelian_heights_prop_of_ideal_prime_lem_4 a) (abelian_heights_prop_of_ideal_prime_lem_4 b) (abelian_heights_prop_of_ideal_prime_lem_4 c)
  exact ⟨N, modOf hN⟩

theorem both (H : _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaBothDegrees) : _root_.Arithmetic2.TowerBounds.PolynomialRingsStruct450 := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨h1, Z, B, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, h2⟩ := H k (var V) (val_iff_lem_160 K) (val_iff_lem_160 D) (val_iff_lem_160 A) hK hD hA ε hε
  refine ⟨fun r => ?_, Z, B, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, fun S lK lD lA a b c => ?_⟩
  · obtain ⟨Y, core_arithmetic_le_lem_1694, y2, h3⟩ := h1 r
    refine ⟨Y, core_arithmetic_le_lem_1694, y2, fun S lK lD lA a b c => ?_⟩
    obtain ⟨C, h4⟩ := h3 S (logHeightFinrankDef_2 lK) (logHeightFinrankDef_2 lD) (logHeightFinrankDef_2 lA) (abelian_heights_prop_of_ideal_prime_lem_4 a) (abelian_heights_prop_of_ideal_prime_lem_4 b) (abelian_heights_prop_of_ideal_prime_lem_4 c)
    exact ⟨C, fun F _ _ _ hr P hP => h4 F hr (pt P) hP⟩
  · obtain ⟨C, h4⟩ := h2 S (logHeightFinrankDef_2 lK) (logHeightFinrankDef_2 lD) (logHeightFinrankDef_2 lA) (abelian_heights_prop_of_ideal_prime_lem_4 a) (abelian_heights_prop_of_ideal_prime_lem_4 b) (abelian_heights_prop_of_ideal_prime_lem_4 c)
    exact ⟨C, fun F _ _ _ P hP => h4 F (pt P) hP⟩

end SchemesCurvesNs864.SchemesCurvesNs46

theorem SchemesCurvesNs864.inverse {k : Type} [Field k] :
    (∀ V : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k, SchemesCurvesNs864.SchemesCurvesNs46.var (SchemesCurvesNs864.SchemesCurvesNs796.var V) = V) ∧
    (∀ V : _root_.Arithmetic2.CompleteVarieties.SchemesCurvesPointsNs k, SchemesCurvesNs864.SchemesCurvesNs796.var (SchemesCurvesNs864.SchemesCurvesNs46.var V) = V) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem SchemesCurvesNs864.iff : VojtaConjecture.Statement ↔
    (type_of% @Arithmetic2.TowerBounds.witt_subspace_eq_lem_2492) ∧ (type_of% @Arithmetic2.TowerBounds.witt_subspace_eq_lem_1210) := by
  unfold VojtaConjecture.Statement VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit VojtaConjecture.Arithmetic.TowerBounds.vojtaBothDegrees
  rw [SchemesCurvesNs864.schemes_curves_eq_lem_3682, SchemesCurvesNs864.prime_eq_lem_186]
  exact ⟨fun h => ⟨SchemesCurvesNs864.SchemesCurvesNs46.core_arithmetic_iff_lem_764 h.1, SchemesCurvesNs864.SchemesCurvesNs46.both h.2⟩,
    fun h => ⟨SchemesCurvesNs864.SchemesCurvesNs796.core_arithmetic_iff_lem_764 h.1, SchemesCurvesNs864.SchemesCurvesNs796.both h.2⟩⟩

end
