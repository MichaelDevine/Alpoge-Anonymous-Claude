import Statements.VojtaConjecture
import Proofs.NumberField.NumberFieldPlaceMvpoly112

noncomputable section

set_option smartUnfolding false in
theorem NumberFieldNormNs4.aux_eq_lem_4942 : @VojtaConjecture.AbcStatement.tower = @aux_sym_4157.aux_sym_8097 := rfl

theorem NumberFieldNormNs4.aux_eq_lem_14958 : @VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.fiveExponentials = @aux_sym_5167.V.AuxNs1303.auxDef_5271 := by
  funext b
  unfold VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.fiveExponentials aux_sym_5167.V.AuxNs1303.auxDef_5271
  rw [NumberFieldNormNs4.aux_eq_lem_4942]

theorem NumberFieldNormNs4.aux_sym_7628 : @VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.threeFold = @aux_sym_5167.V.AuxNs1303.auxDef_7953 := by
  funext b j
  unfold VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.threeFold aux_sym_5167.V.AuxNs1303.auxDef_7953
  rw [NumberFieldNormNs4.aux_eq_lem_4942]

set_option smartUnfolding false in
theorem NumberFieldNormNs4.aux_eq_lem_11606 :
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388 ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_6190 ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_9536 ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.generatedField = @_root_.aux_sym_5167.V.aux_sym_7037.gen ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsRegularAt.{0} = @_root_.aux_sym_5167.V.aux_sym_956.AuxNs1037.{0} ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place = @_root_.aux_sym_5167.AuxNs416.aux_sym_9762 ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.norm = @_root_.aux_sym_5167.AuxNs416.aux_sym_9762.norm ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.logNorm = @_root_.aux_sym_5167.AuxNs416.aux_sym_9762.aux_sym_4393 ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.bound = @_root_.aux_sym_5167.AuxNs416.aux_sym_9762.bound ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.LiesOver = @_root_.aux_sym_5167.AuxNs416.aux_sym_9762.auxDef_100 ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.IsPartOfParameters = @_root_.aux_sym_5167.AuxNs416.IsPartOfParameters2 ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.HasNormalCrossings = @_root_.aux_sym_5167.AuxNs416.HasNormalCrossings2 ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.factorial = @_root_.aux_sym_5167.AuxNs416.aux_decl_18 ∧
    @_root_.VojtaConjecture.Arithmetic.TowerBounds.weilTerm = @_root_.aux_sym_5167.AuxNs1827.weilTerm_2 ∧
    @_root_.VojtaConjecture.Arithmetic.TowerBounds.logRoot = @_root_.aux_sym_5167.AuxNs1827.logRoot_2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace NumberFieldNormNs4.NumberFieldNormNs3

variable {k : Type} [Field k]

@[reducible] def var (V : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k) : _root_.aux_sym_5167.AuxNs416.AuxNs4790 k :=
  @_root_.aux_sym_5167.AuxNs416.AuxNs4790.mk k _ V.X V.toBase V.isIntegral V.isProper V.dim V.smooth V.algebra V.algebraMap_eq

variable {V : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k}

def pt {F : Type} [Field F] [Algebra k F] (P : V.Point F) : (var V).AuxStruct13 F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def aux_sym_5862 {F : Type} [Field F] [Algebra k F] (P : (var V).AuxStruct13 F) : V.Point F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def aux_sym_3308 (D : V.Divisor) : (var V).AuxNs84 := ⟨D.eqn, D.locally⟩

def aux_sym_2211 (l : V.LocalHeight) : (var V).AuxNs5602 := fun F _ _ _ P w => l F (aux_sym_5862 P) w

def aux_sym_1979 [NumberField k] {q s : ℕ} (𝒜 : V.Atlas q s) : (var V).AuxStruct20 q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.coordinates, 𝒜.ne_zero, 𝒜.generates, 𝒜.independent⟩

def lta [NumberField k] {q s : ℕ} (𝒜 : (var V).AuxStruct20 q s) : V.Atlas q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.aux_sym_9165, 𝒜.ne_zero, 𝒜.aux_sym_9916, 𝒜.independent⟩

def aux_sym_10990 [NumberField k] {K D A : V.Divisor} {g : ℕ} (Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g) :
    _root_.aux_sym_5167.AuxNs1827.AuxStruct29 (aux_sym_3308 K) (aux_sym_3308 D) (aux_sym_3308 A) g :=
  ⟨Δ.q, Δ.s, aux_sym_1979 Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

def aux_decl_956 [NumberField k] {K D A : V.Divisor} {g : ℕ} (Δ : _root_.aux_sym_5167.AuxNs1827.AuxStruct29 (aux_sym_3308 K) (aux_sym_3308 D) (aux_sym_3308 A) g) :
    _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g :=
  ⟨Δ.q, Δ.s, lta Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

theorem aux_sym_6331 {D : V.Divisor} {l : V.LocalHeight} (h : D.IsWeilFunction l) : (aux_sym_3308 D).numberFieldNormLogDef_8 (aux_sym_2211 l) := by
  intro x
  obtain ⟨U, f, s, t, h1, h2, h3, h4⟩ := h x
  refine ⟨U, f, s, t, h1, h2, h3, fun N => ?_⟩
  obtain ⟨N', h5⟩ := h4 N
  exact ⟨N', fun F _ _ _ P w => h5 F (aux_sym_5862 P) w⟩

theorem of_number_field_lem_59 [NumberField k] {K D A : V.Divisor} {g : ℕ} {Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.LocalHeight} {N : ℕ+}
    (h : Δ.IsModulus e ε lK lD lA N) : (aux_sym_10990 Δ).auxDef_8123 e ε (aux_sym_2211 lK) (aux_sym_2211 lD) (aux_sym_2211 lA) N :=
  ⟨fun F _ _ _ P w i => h.1 F (aux_sym_5862 P) w i, fun F _ _ _ P w i => h.2.1 F (aux_sym_5862 P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (aux_sym_5862 P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (aux_sym_5862 P) hP⟩

theorem modOf [NumberField k] {K D A : V.Divisor} {g : ℕ} {Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.LocalHeight} {N : ℕ+}
    (h : (aux_sym_10990 Δ).auxDef_8123 e ε (aux_sym_2211 lK) (aux_sym_2211 lD) (aux_sym_2211 lA) N) : Δ.IsModulus e ε lK lD lA N :=
  ⟨fun F _ _ _ P w i => h.1 F (pt P) w i, fun F _ _ _ P w i => h.2.1 F (pt P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (pt P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (pt P) hP⟩

theorem aux_sym_7950 {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (H : _root_.aux_sym_5167.AuxNs1827.numberFieldFinrankLogDef_48 G T) :
    _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaExplicitWith G T := by
  intro k _ _ V K D A hK hD hA
  obtain ⟨⟨g₀, ⟨h_step_54303⟩⟩, h⟩ := H k (var V) (aux_sym_3308 K) (aux_sym_3308 D) (aux_sym_3308 A) hK hD hA
  refine ⟨⟨g₀, ⟨aux_decl_956 h_step_54303⟩⟩, fun g Δ => ⟨(h g (aux_sym_10990 Δ)).1, fun ε hε lK lD lA => ?_⟩⟩
  obtain ⟨h1, h2⟩ := (h g (aux_sym_10990 Δ)).2 ε hε (aux_sym_2211 lK) (aux_sym_2211 lD) (aux_sym_2211 lA)
  refine ⟨fun a b c => ?_, fun N hN S F _ _ _ P B hP => h2 N (of_number_field_lem_59 hN) S F (pt P) B hP⟩
  obtain ⟨N, hN⟩ := h1 (aux_sym_6331 a) (aux_sym_6331 b) (aux_sym_6331 c)
  exact ⟨N, modOf hN⟩

theorem both (H : _root_.aux_sym_5167.AuxNs1827.numberFieldFinrankLogDef_118) : _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaBothDegrees := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨h1, Z, B, aux_sym_7014, aux_sym_619, h2⟩ := H k (var V) (aux_sym_3308 K) (aux_sym_3308 D) (aux_sym_3308 A) hK hD hA ε hε
  refine ⟨fun r => ?_, Z, B, aux_sym_7014, aux_sym_619, fun S lK lD lA a b c => ?_⟩
  · obtain ⟨Y, aux_sym_2778, y2, h3⟩ := h1 r
    refine ⟨Y, aux_sym_2778, y2, fun S lK lD lA a b c => ?_⟩
    obtain ⟨C, h4⟩ := h3 S (aux_sym_2211 lK) (aux_sym_2211 lD) (aux_sym_2211 lA) (aux_sym_6331 a) (aux_sym_6331 b) (aux_sym_6331 c)
    exact ⟨C, fun F _ _ _ hr P hP => h4 F hr (pt P) hP⟩
  · obtain ⟨C, h4⟩ := h2 S (aux_sym_2211 lK) (aux_sym_2211 lD) (aux_sym_2211 lA) (aux_sym_6331 a) (aux_sym_6331 b) (aux_sym_6331 c)
    exact ⟨C, fun F _ _ _ P hP => h4 F (pt P) hP⟩

end NumberFieldNormNs4.NumberFieldNormNs3

namespace NumberFieldNormNs4.NumberFieldNormNs

variable {k : Type} [Field k]

@[reducible] def var (V : _root_.aux_sym_5167.AuxNs416.AuxNs4790 k) : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k :=
  @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety.mk k _ V.X V.toBase V.isIntegral V.isProper V.dim V.smooth V.algebra V.algebraMap_eq

variable {V : _root_.aux_sym_5167.AuxNs416.AuxNs4790 k}

def pt {F : Type} [Field F] [Algebra k F] (P : V.AuxStruct13 F) : (var V).Point F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def aux_sym_5862 {F : Type} [Field F] [Algebra k F] (P : (var V).Point F) : V.AuxStruct13 F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def aux_sym_3308 (D : V.AuxNs84) : (var V).Divisor := ⟨D.eqn, D.locally⟩

def aux_sym_2211 (l : V.AuxNs5602) : (var V).LocalHeight := fun F _ _ _ P w => l F (aux_sym_5862 P) w

def aux_sym_1979 [NumberField k] {q s : ℕ} (𝒜 : V.AuxStruct20 q s) : (var V).Atlas q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.aux_sym_9165, 𝒜.ne_zero, 𝒜.aux_sym_9916, 𝒜.independent⟩

def lta [NumberField k] {q s : ℕ} (𝒜 : (var V).Atlas q s) : V.AuxStruct20 q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.coordinates, 𝒜.ne_zero, 𝒜.generates, 𝒜.independent⟩

def aux_sym_10990 [NumberField k] {K D A : V.AuxNs84} {g : ℕ} (Δ : _root_.aux_sym_5167.AuxNs1827.AuxStruct29 K D A g) :
    _root_.VojtaConjecture.Arithmetic.TowerBounds.Data (aux_sym_3308 K) (aux_sym_3308 D) (aux_sym_3308 A) g :=
  ⟨Δ.q, Δ.s, aux_sym_1979 Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

def aux_decl_956 [NumberField k] {K D A : V.AuxNs84} {g : ℕ} (Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data (aux_sym_3308 K) (aux_sym_3308 D) (aux_sym_3308 A) g) :
    _root_.aux_sym_5167.AuxNs1827.AuxStruct29 K D A g :=
  ⟨Δ.q, Δ.s, lta Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

theorem aux_sym_6331 {D : V.AuxNs84} {l : V.AuxNs5602} (h : D.numberFieldNormLogDef_8 l) : (aux_sym_3308 D).IsWeilFunction (aux_sym_2211 l) := by
  intro x
  obtain ⟨U, f, s, t, h1, h2, h3, h4⟩ := h x
  refine ⟨U, f, s, t, h1, h2, h3, fun N => ?_⟩
  obtain ⟨N', h5⟩ := h4 N
  exact ⟨N', fun F _ _ _ P w => h5 F (aux_sym_5862 P) w⟩

theorem of_number_field_lem_59 [NumberField k] {K D A : V.AuxNs84} {g : ℕ} {Δ : _root_.aux_sym_5167.AuxNs1827.AuxStruct29 K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.AuxNs5602} {N : ℕ+}
    (h : Δ.auxDef_8123 e ε lK lD lA N) : (aux_sym_10990 Δ).IsModulus e ε (aux_sym_2211 lK) (aux_sym_2211 lD) (aux_sym_2211 lA) N :=
  ⟨fun F _ _ _ P w i => h.1 F (aux_sym_5862 P) w i, fun F _ _ _ P w i => h.2.1 F (aux_sym_5862 P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (aux_sym_5862 P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (aux_sym_5862 P) hP⟩

theorem modOf [NumberField k] {K D A : V.AuxNs84} {g : ℕ} {Δ : _root_.aux_sym_5167.AuxNs1827.AuxStruct29 K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.AuxNs5602} {N : ℕ+}
    (h : (aux_sym_10990 Δ).IsModulus e ε (aux_sym_2211 lK) (aux_sym_2211 lD) (aux_sym_2211 lA) N) : Δ.auxDef_8123 e ε lK lD lA N :=
  ⟨fun F _ _ _ P w i => h.1 F (pt P) w i, fun F _ _ _ P w i => h.2.1 F (pt P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (pt P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (pt P) hP⟩

theorem aux_sym_7950 {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (H : _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaExplicitWith G T) :
    _root_.aux_sym_5167.AuxNs1827.numberFieldFinrankLogDef_48 G T := by
  intro k _ _ V K D A hK hD hA
  obtain ⟨⟨g₀, ⟨h_step_54303⟩⟩, h⟩ := H k (var V) (aux_sym_3308 K) (aux_sym_3308 D) (aux_sym_3308 A) hK hD hA
  refine ⟨⟨g₀, ⟨aux_decl_956 h_step_54303⟩⟩, fun g Δ => ⟨(h g (aux_sym_10990 Δ)).1, fun ε hε lK lD lA => ?_⟩⟩
  obtain ⟨h1, h2⟩ := (h g (aux_sym_10990 Δ)).2 ε hε (aux_sym_2211 lK) (aux_sym_2211 lD) (aux_sym_2211 lA)
  refine ⟨fun a b c => ?_, fun N hN S F _ _ _ P B hP => h2 N (of_number_field_lem_59 hN) S F (pt P) B hP⟩
  obtain ⟨N, hN⟩ := h1 (aux_sym_6331 a) (aux_sym_6331 b) (aux_sym_6331 c)
  exact ⟨N, modOf hN⟩

theorem both (H : _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaBothDegrees) : _root_.aux_sym_5167.AuxNs1827.numberFieldFinrankLogDef_118 := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨h1, Z, B, aux_sym_7014, aux_sym_619, h2⟩ := H k (var V) (aux_sym_3308 K) (aux_sym_3308 D) (aux_sym_3308 A) hK hD hA ε hε
  refine ⟨fun r => ?_, Z, B, aux_sym_7014, aux_sym_619, fun S lK lD lA a b c => ?_⟩
  · obtain ⟨Y, aux_sym_2778, y2, h3⟩ := h1 r
    refine ⟨Y, aux_sym_2778, y2, fun S lK lD lA a b c => ?_⟩
    obtain ⟨C, h4⟩ := h3 S (aux_sym_2211 lK) (aux_sym_2211 lD) (aux_sym_2211 lA) (aux_sym_6331 a) (aux_sym_6331 b) (aux_sym_6331 c)
    exact ⟨C, fun F _ _ _ hr P hP => h4 F hr (pt P) hP⟩
  · obtain ⟨C, h4⟩ := h2 S (aux_sym_2211 lK) (aux_sym_2211 lD) (aux_sym_2211 lA) (aux_sym_6331 a) (aux_sym_6331 b) (aux_sym_6331 c)
    exact ⟨C, fun F _ _ _ P hP => h4 F (pt P) hP⟩

end NumberFieldNormNs4.NumberFieldNormNs

theorem NumberFieldNormNs4.inverse {k : Type} [Field k] :
    (∀ V : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k, NumberFieldNormNs4.NumberFieldNormNs.var (NumberFieldNormNs4.NumberFieldNormNs3.var V) = V) ∧
    (∀ V : _root_.aux_sym_5167.AuxNs416.AuxNs4790 k, NumberFieldNormNs4.NumberFieldNormNs3.var (NumberFieldNormNs4.NumberFieldNormNs.var V) = V) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem NumberFieldNormNs4.iff : VojtaConjecture.Statement ↔
    (type_of% @aux_sym_5167.AuxNs1827.vojtaExplicitInternal) ∧ (type_of% @aux_sym_5167.AuxNs1827.vojtaBothDegreesInternal) := by
  unfold VojtaConjecture.Statement VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit VojtaConjecture.Arithmetic.TowerBounds.vojtaBothDegrees
  rw [NumberFieldNormNs4.aux_eq_lem_14958, NumberFieldNormNs4.aux_sym_7628]
  exact ⟨fun h => ⟨NumberFieldNormNs4.NumberFieldNormNs.aux_sym_7950 h.1, NumberFieldNormNs4.NumberFieldNormNs.both h.2⟩,
    fun h => ⟨NumberFieldNormNs4.NumberFieldNormNs3.aux_sym_7950 h.1, NumberFieldNormNs4.NumberFieldNormNs3.both h.2⟩⟩

end
