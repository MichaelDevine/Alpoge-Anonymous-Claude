module
public import Proofs.CoreArithmetic.FieldDigitsZmodZmodLe
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville MatrixLinearNs370

variable {O : Type} [CommRing O] [IsDomain O] {D : Type} [Fintype D] [DecidableEq D]
  {m0 M v₁ v' sumDef_204 q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] [NeZero sumDef_204] [NeZero q]

private theorem core_arithmetic_lt_lem_604 (a : ℕ) (ha : a < m0 * M * v₁ * v') : a / (m0 * M) < v₁ * v' := by
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos (NeZero.pos m0) (NeZero.pos M))]
  calc a < m0 * M * v₁ * v' := ha
    _ = v₁ * v' * (m0 * M) := by ring

private theorem zmod_iff_lem_52 (a b : ℕ) (ha : a < m0 * M * v₁ * v') (hb : b < m0 * M * v₁ * v') :
    (a % (m0 * M * v₁) / (m0 * M) = b % (m0 * M * v₁) / (m0 * M) ∧
      ((a / (m0 * M * v₁) : ℕ) : ZMod v') = ((b / (m0 * M * v₁) : ℕ) : ZMod v')) ↔
      ((a / (m0 * M) : ℕ) : ZMod (v₁ * v')) = ((b / (m0 * M) : ℕ) : ZMod (v₁ * v')) := by
  have h1 : 0 < v₁ := NeZero.pos v₁
  have hA := core_arithmetic_lt_lem_604 a ha
  have hB := core_arithmetic_lt_lem_604 b hb
  have hA' : a / (m0 * M) / v₁ < v' := by
    rw [Nat.div_lt_iff_lt_mul h1]
    calc a / (m0 * M) < v₁ * v' := hA
      _ = v' * v₁ := mul_comm _ _
  have hB' : b / (m0 * M) / v₁ < v' := by
    rw [Nat.div_lt_iff_lt_mul h1]
    calc b / (m0 * M) < v₁ * v' := hB
      _ = v' * v₁ := mul_comm _ _
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, ← Nat.div_div_eq_div_mul a (m0 * M) v₁,
    ← Nat.div_div_eq_div_mul b (m0 * M) v₁, ZMod.natCast_eq_natCast_iff', ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hA', Nat.mod_eq_of_lt hB', Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB]
  constructor
  · rintro ⟨hm, hd⟩
    rw [← Nat.mod_add_div (a / (m0 * M)) v₁, ← Nat.mod_add_div (b / (m0 * M)) v₁, hm, hd]
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩

private theorem core_arithmetic_iff_lem_232 (x y : convexMeasureDef_696 D (m0 * M * v₁ * v')) :
    (injDef_126 (m0 * M) (IsZmodZmodLePred (m0 * M * v₁) x) = injDef_126 (m0 * M) (IsZmodZmodLePred (m0 * M * v₁) y) ∧
      zmodDef_248 (m0 * M * v₁) v' x = zmodDef_248 (m0 * M * v₁) v' y) ↔
      (zmodDef_220 m0 M (v₁ * v') x).1 = (zmodDef_220 m0 M (v₁ * v') y).1 := by
  simp only [funext_iff, ← forall_and]
  refine forall_congr' fun j => ?_
  simp only [injDef_126, IsZmodZmodLePred, zmodDef_248, zmodDef_220, ZMod.val_natCast]
  exact zmod_iff_lem_52 (x j).val (y j).val (ZMod.val_lt _) (ZMod.val_lt _)

private theorem core_arithmetic_iff_lem_682 (x y : convexMeasureDef_696 D (m0 * M * v₁ * v')) :
    injDef_126 (m0 * M) x = injDef_126 (m0 * M) y ↔ (zmodDef_220 m0 M (v₁ * v') x).1 = (zmodDef_220 m0 M (v₁ * v') y).1 := by
  simp only [funext_iff, injDef_126, zmodDef_220]
  refine forall_congr' fun j => ?_
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (core_arithmetic_lt_lem_604 _ (ZMod.val_lt (x j))),
    Nat.mod_eq_of_lt (core_arithmetic_lt_lem_604 _ (ZMod.val_lt (y j)))]

private theorem zmod_eq_lem_882 (x : convexMeasureDef_696 D (m0 * M * v₁ * v')) (j : D) :
    (((IsZmodZmodLePred (m0 * M * v₁) x j).val : ℕ) : ZMod m0) = (((x j).val : ℕ) : ZMod m0) := by
  simp only [IsZmodZmodLePred, ZMod.val_natCast]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ ⟨M * v₁, by ring⟩]

private theorem zmod_eq_of_ideal_lem_4 (c : Module.Basis D ℤ O) {q : ℕ} (z w : convexMeasureDef_696 D q)
    (h : core_arithmetic_iff_lem_206 c z - core_arithmetic_iff_lem_206 c w ∈ Ideal.span {(m0 : O)}) (j : D) :
    (((z j).val : ℕ) : ZMod m0) = (((w j).val : ℕ) : ZMod m0) := by
  rw [← combinatorics_graph_eq_lem_5302 c m0] at h
  have hj := congrFun h j
  simp only [zmodDef_370, map_sub, Finsupp.coe_sub, Pi.sub_apply, artin_galois_eq_lem_6138, Int.cast_sub, Int.cast_natCast,
    Pi.zero_apply, sub_eq_zero] at hj
  exact hj

private theorem ideal_iff_lem_36 {I : Ideal O} {c t : O} (hc : c ≠ 0) :
    c * t ∈ I * Ideal.span {c} ↔ t ∈ I := by
  rw [Ideal.mem_mul_span_singleton]
  constructor
  · rintro ⟨z, hz, deriv_card_coeff_prop_lem⟩
    have hzt : z = t := mul_right_cancel₀ hc (by rw [deriv_card_coeff_prop_lem, mul_comm])
    exact hzt ▸ hz
  · intro ht
    exact ⟨t, ht, mul_comm _ _⟩

private theorem core_arithmetic_eq_lem_5924 (b : Module.Basis D ℤ O) (q : ℕ) (s t : O) :
    zmodDef_370 b q (s - t) = zmodDef_370 b q s - zmodDef_370 b q t := by
  simpa only [ideal_iff_lem_4] using map_sub (coreArithmeticDef_320 b q) s t

private theorem core_arithmetic_eq_lem_21270 (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) {q : ℕ}
    (x : convexMeasureDef_696 D q) : core_arithmetic_iff_lem_206 b' x = σ (core_arithmetic_iff_lem_206 b x) := by
  simp only [core_arithmetic_iff_lem_206, map_sum, map_zsmul, hb']

private theorem ideal_iff_lem_120 [CharZero O] {N₀ : ℕ} (t : O) :
    (m0 : O) * t ∈ Ideal.span {((m0 * N₀ : ℕ) : O)} ↔ t ∈ Ideal.span {(N₀ : O)} := by
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, Nat.cast_mul,
    mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 (NeZero.ne m0))]

private theorem witt_submodule_le_lem {N₀ : ℕ} :
    Ideal.span {((m0 * N₀ : ℕ) : O)} ≤ Ideal.span {(m0 : O)} :=
  Ideal.span_singleton_le_span_singleton.2 ⟨N₀, by push_cast; ring⟩

private theorem ideal_iff_lem_32 (σ : O ≃+* O) (N₀ : ℕ) (t : O) :
    σ t ∈ Ideal.span {(N₀ : O)} ↔ t ∈ Ideal.span {(N₀ : O)} := by
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨σ.symm c, σ.injective ?_⟩
    rw [map_mul, map_natCast, RingEquiv.apply_symm_apply, hc]
  · rintro ⟨c, rfl⟩
    exact ⟨σ c, by rw [map_mul, map_natCast]⟩

def zmodIdealDef (b : Module.Basis D ℤ O) (𝔫 : Ideal O) (m0 M sumDef_204 v' : ℕ) {q : ℕ} (x : convexMeasureDef_696 D q) :
    (O ⧸ 𝔫) × (D → ℕ) × (D → ZMod v') :=
  (Ideal.Quotient.mk 𝔫 (core_arithmetic_iff_lem_206 b (IsZmodZmodLePred sumDef_204 x)), injDef_126 (m0 * M) (IsZmodZmodLePred sumDef_204 x), zmodDef_248 sumDef_204 v' x)

def idealDef_38 (b' : Module.Basis D ℤ O) (𝔫 : Ideal O) (m0 M : ℕ) {q : ℕ} (x : convexMeasureDef_696 D q) :
    (O ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (core_arithmetic_iff_lem_206 b' x), injDef_126 (m0 * M) x)

section Map
variable {K : Type} [Field K]

theorem core_arithmetic_eq_of_ideal_lem_12 (hA : sumDef_204 = m0 * M * v₁) (hq : q = sumDef_204 * v') (b : Module.Basis D ℤ O) (ι : O →+* K) (hι : ι (m0 : O) ≠ 0) {𝔫 : Ideal O}
    (h_step_hyp_36930 : 𝔫 = RingHom.ker ι * Ideal.span {(m0 : O)}) :
    Setoid.ker (zmodIdealDef b 𝔫 m0 M sumDef_204 v') =
      Setoid.ker (fun x : convexMeasureDef_696 D q => (ι (core_arithmetic_iff_lem_206 b (zmodDef_256 m0 M x)), zmodDef_220 m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst h_step_hyp_36930
  have hm : (m0 : O) ≠ 0 := fun h => hι (by rw [h, map_zero])
  have hle : RingHom.ker ι * Ideal.span {(m0 : O)} ≤ Ideal.span {(m0 : O)} := Ideal.mul_le_right
  have key : ∀ x y : convexMeasureDef_696 D (m0 * M * v₁ * v'), zmodDef_220 m0 M (v₁ * v') x = zmodDef_220 m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (core_arithmetic_iff_lem_206 b (IsZmodZmodLePred (m0 * M * v₁) x)) =
        Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (core_arithmetic_iff_lem_206 b (IsZmodZmodLePred (m0 * M * v₁) y)) ↔
        ι (core_arithmetic_iff_lem_206 b (zmodDef_256 m0 M x)) = ι (core_arithmetic_iff_lem_206 b (zmodDef_256 m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, core_arithmetic_eq_lem_12360 (sumDef_204 := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x, core_arithmetic_eq_lem_12360 (sumDef_204 := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub,
      ← mul_sub, ideal_iff_lem_36 hm, RingHom.mem_ker, map_sub, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [zmodIdealDef, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hct⟩
    have hr : zmodDef_220 m0 M (v₁ * v') x = zmodDef_220 m0 M (v₁ * v') y := by
      refine Prod.ext ((core_arithmetic_iff_lem_232 x y).1 hct) (funext fun j => ?_)
      have hj := zmod_eq_of_ideal_lem_4 b _ _ (hle (Ideal.Quotient.eq.1 hc)) j
      rw [zmod_eq_lem_882, zmod_eq_lem_882] at hj
      exact hj
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (core_arithmetic_iff_lem_232 x y).2 (congrArg Prod.fst hr)⟩

theorem core_arithmetic_eq_of_ideal_lem_16 (hA : sumDef_204 = m0 * M * v₁) (hq : q = sumDef_204 * v') (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) (ι : O →+* K)
    (hι : ι (m0 : O) ≠ 0) {P : ℕ} (hσ : ∀ a, ι (σ a) = ι a ^ P) {𝔫 : Ideal O}
    (h_step_hyp_36930 : 𝔫 = RingHom.ker ι * Ideal.span {(m0 : O)}) :
    Setoid.ker (idealDef_38 b' 𝔫 m0 M) =
      Setoid.ker (fun x : convexMeasureDef_696 D q => (ι (core_arithmetic_iff_lem_206 b (zmodDef_256 m0 M x)), zmodDef_220 m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst h_step_hyp_36930
  have hm : (m0 : O) ≠ 0 := fun h => hι (by rw [h, map_zero])
  have hle : RingHom.ker ι * Ideal.span {(m0 : O)} ≤ Ideal.span {(m0 : O)} := Ideal.mul_le_right
  have hP : P ≠ 0 := by
    rintro rfl
    have h0 := hσ 0
    simp at h0
  have key : ∀ x y : convexMeasureDef_696 D (m0 * M * v₁ * v'), zmodDef_220 m0 M (v₁ * v') x = zmodDef_220 m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (core_arithmetic_iff_lem_206 b' x) =
        Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (core_arithmetic_iff_lem_206 b' y) ↔
        ι (core_arithmetic_iff_lem_206 b (zmodDef_256 m0 M x)) = ι (core_arithmetic_iff_lem_206 b (zmodDef_256 m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, core_arithmetic_eq_lem_21270 b b' σ hb' x, core_arithmetic_eq_lem_21270 b b' σ hb' y, ← map_sub, core_arithmetic_eq_lem_11230 (sumDef_204 := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x,
      core_arithmetic_eq_lem_11230 (sumDef_204 := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub, ← mul_sub, map_mul, map_natCast,
      ideal_iff_lem_36 hm, RingHom.mem_ker, hσ, pow_eq_zero_iff hP, map_sub, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [idealDef_38, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hcell⟩
    have hr : zmodDef_220 m0 M (v₁ * v') x = zmodDef_220 m0 M (v₁ * v') y :=
      Prod.ext ((core_arithmetic_iff_lem_682 x y).1 hcell)
        (funext fun j => zmod_eq_of_ideal_lem_4 b' x y (hle (Ideal.Quotient.eq.1 hc)) j)
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (core_arithmetic_iff_lem_682 x y).2 (congrArg Prod.fst hr)⟩

end Map

section Principal
variable [CharZero O]

theorem core_arithmetic_eq_of_ideal_lem_10 (hA : sumDef_204 = m0 * M * v₁) (hq : q = sumDef_204 * v') (b : Module.Basis D ℤ O) {N₀ : ℕ} (hN : N₀ ∣ M) {𝔫 : Ideal O}
    (h_step_hyp_36930 : 𝔫 = Ideal.span {((m0 * N₀ : ℕ) : O)}) :
    Setoid.ker (zmodIdealDef b 𝔫 m0 M sumDef_204 v') =
      Setoid.ker (fun x : convexMeasureDef_696 D q => (zmodDef_370 b N₀ (core_arithmetic_iff_lem_206 b (zmodDef_256 m0 M x)), zmodDef_220 m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst h_step_hyp_36930
  have key : ∀ x y : convexMeasureDef_696 D (m0 * M * v₁ * v'), zmodDef_220 m0 M (v₁ * v') x = zmodDef_220 m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (core_arithmetic_iff_lem_206 b (IsZmodZmodLePred (m0 * M * v₁) x)) =
        Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (core_arithmetic_iff_lem_206 b (IsZmodZmodLePred (m0 * M * v₁) y)) ↔
        zmodDef_370 b N₀ (core_arithmetic_iff_lem_206 b (zmodDef_256 m0 M x)) = zmodDef_370 b N₀ (core_arithmetic_iff_lem_206 b (zmodDef_256 m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, core_arithmetic_eq_lem_12360 (sumDef_204 := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x, core_arithmetic_eq_lem_12360 (sumDef_204 := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub,
      ← mul_sub, ideal_iff_lem_120, ← combinatorics_graph_eq_lem_5302 b N₀, core_arithmetic_eq_lem_5924, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [zmodIdealDef, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hct⟩
    have hr : zmodDef_220 m0 M (v₁ * v') x = zmodDef_220 m0 M (v₁ * v') y := by
      refine Prod.ext ((core_arithmetic_iff_lem_232 x y).1 hct) (funext fun j => ?_)
      have hj := zmod_eq_of_ideal_lem_4 b _ _ (witt_submodule_le_lem (Ideal.Quotient.eq.1 hc)) j
      rw [zmod_eq_lem_882, zmod_eq_lem_882] at hj
      exact hj
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (core_arithmetic_iff_lem_232 x y).2 (congrArg Prod.fst hr)⟩

theorem core_arithmetic_eq_of_ideal_lem_14 (hA : sumDef_204 = m0 * M * v₁) (hq : q = sumDef_204 * v') (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) {N₀ : ℕ}
    (hN : N₀ ∣ M) {𝔫 : Ideal O} (h_step_hyp_36930 : 𝔫 = Ideal.span {((m0 * N₀ : ℕ) : O)}) :
    Setoid.ker (idealDef_38 b' 𝔫 m0 M) =
      Setoid.ker (fun x : convexMeasureDef_696 D q => (zmodDef_370 b N₀ (core_arithmetic_iff_lem_206 b (zmodDef_256 m0 M x)), zmodDef_220 m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst h_step_hyp_36930
  have key : ∀ x y : convexMeasureDef_696 D (m0 * M * v₁ * v'), zmodDef_220 m0 M (v₁ * v') x = zmodDef_220 m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (core_arithmetic_iff_lem_206 b' x) =
        Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (core_arithmetic_iff_lem_206 b' y) ↔
        zmodDef_370 b N₀ (core_arithmetic_iff_lem_206 b (zmodDef_256 m0 M x)) = zmodDef_370 b N₀ (core_arithmetic_iff_lem_206 b (zmodDef_256 m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, core_arithmetic_eq_lem_21270 b b' σ hb' x, core_arithmetic_eq_lem_21270 b b' σ hb' y, ← map_sub, core_arithmetic_eq_lem_11230 (sumDef_204 := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x,
      core_arithmetic_eq_lem_11230 (sumDef_204 := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub, ← mul_sub, map_mul, map_natCast, ideal_iff_lem_120,
      ideal_iff_lem_32, ← combinatorics_graph_eq_lem_5302 b N₀, core_arithmetic_eq_lem_5924, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [idealDef_38, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hcell⟩
    have hr : zmodDef_220 m0 M (v₁ * v') x = zmodDef_220 m0 M (v₁ * v') y :=
      Prod.ext ((core_arithmetic_iff_lem_682 x y).1 hcell)
        (funext fun j => zmod_eq_of_ideal_lem_4 b' x y (witt_submodule_le_lem (Ideal.Quotient.eq.1 hc)) j)
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (core_arithmetic_iff_lem_682 x y).2 (congrArg Prod.fst hr)⟩

end Principal

end AnalyticZeroFree.Field
