module
public import Proofs.CoreArithmetic.FieldZmod370
public import Mathlib.NumberTheory.NumberField.House

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field

section Ring
variable {O : Type} [CommRing O] {D : Type} [Fintype D] (b : Module.Basis D ℤ O)

theorem artin_galois_eq_lem_6138 {q : ℕ} (x : convexMeasureDef_696 D q) (j : D) : b.repr (core_arithmetic_iff_lem_206 b x) j = ((x j).val : ℤ) := by
  have h : core_arithmetic_iff_lem_206 b x = b.equivFun.symm (fun c => ((x c).val : ℤ)) := by
    simp [core_arithmetic_iff_lem_206, Module.Basis.equivFun_symm_apply]
  rw [h, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem zmod_eq_lem_198 {q : ℕ} [NeZero q] (x : convexMeasureDef_696 D q) : zmodDef_370 b q (core_arithmetic_iff_lem_206 b x) = x := by
  funext j
  simp [zmodDef_370, artin_galois_eq_lem_6138]

theorem combinatorics_graph_eq_lem_3650 (q : ℕ) (s t : O) : zmodDef_370 b q (s + t) = zmodDef_370 b q s + zmodDef_370 b q t := by
  funext j
  simp [zmodDef_370]

theorem core_arithmetic_eq_zero_lem_828 (q : ℕ) : zmodDef_370 b q 0 = 0 := by
  funext j
  simp [zmodDef_370]

def coreArithmeticDef_320 (q : ℕ) : O →+ convexMeasureDef_696 D q where
  toFun := zmodDef_370 b q
  map_zero' := core_arithmetic_eq_zero_lem_828 b q
  map_add' := combinatorics_graph_eq_lem_3650 b q

theorem ideal_iff_lem_4 (q : ℕ) (t : O) : coreArithmeticDef_320 b q t = zmodDef_370 b q t := rfl

theorem combinatorics_graph_eq_lem_5302 (q : ℕ) (t : O) : zmodDef_370 b q t = 0 ↔ t ∈ Ideal.span {(q : O)} := by
  constructor
  · intro h
    have hd : ∀ j, (q : ℤ) ∣ b.repr t j := fun j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun h j)
    choose f hf using hd
    refine Ideal.mem_span_singleton'.2 ⟨b.equivFun.symm f, ?_⟩
    have e : b.equivFun.symm f * (q : O) = (q : ℤ) • b.equivFun.symm f := by
      rw [zsmul_eq_mul, mul_comm]; push_cast; rfl
    rw [e]
    apply b.equivFun.injective
    funext j
    rw [map_zsmul, LinearEquiv.apply_symm_apply, Module.Basis.equivFun_apply]
    simp [hf j]
  · intro h
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 h
    have e : y * (q : O) = (q : ℤ) • y := by
      rw [zsmul_eq_mul, mul_comm]; push_cast; rfl
    funext j
    show (((b.repr (y * (q : O))) j : ℤ) : ZMod q) = 0
    rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul]
    simp

theorem inj_eq_lem_170 {q : ℕ} [NeZero q] : Function.Injective (core_arithmetic_iff_lem_206 b : convexMeasureDef_696 D q → O) := by
  intro x y h
  have := congrArg (zmodDef_370 b q) h
  rwa [zmod_eq_lem_198, zmod_eq_lem_198] at this

theorem core_arithmetic_lt_lem_790 {q : ℕ} [NeZero q] (x : convexMeasureDef_696 D q) : coreArithmeticDef_548 b (core_arithmetic_iff_lem_206 b x) < q := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  unfold coreArithmeticDef_548
  rw [Finset.sup_lt_iff (by simpa using hq)]
  intro j _
  show (b.repr (core_arithmetic_iff_lem_206 b x) j).natAbs < q
  rw [artin_galois_eq_lem_6138, Int.natAbs_natCast]
  exact ZMod.val_lt (x j)

theorem abs_le_lem_1716 (t : O) (j : D) : (|(b.repr t j : ℝ)|) ≤ coreArithmeticDef_548 b t := by
  have h : (b.repr t j).natAbs ≤ coreArithmeticDef_548 b t :=
    Finset.le_sup (f := fun j => (b.repr t j).natAbs) (Finset.mem_univ j)
  have h' : ((b.repr t j).natAbs : ℝ) ≤ coreArithmeticDef_548 b t := by exact_mod_cast h
  rwa [Nat.cast_natAbs, Int.cast_abs] at h'

theorem core_arithmetic_le_of_abs_lem_22 {r : ℝ} (hr : 0 ≤ r) {t : O} (h : ∀ j, (|(b.repr t j : ℝ)|) ≤ r) :
    (coreArithmeticDef_548 b t : ℝ) ≤ r := by
  rcases isEmpty_or_nonempty D with hD | hD
  · simp [coreArithmeticDef_548, Finset.univ_eq_empty, hr]
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun j => (b.repr t j).natAbs)
    rw [coreArithmeticDef_548, hj, Nat.cast_natAbs, Int.cast_abs]
    exact h j

end Ring

section NumberField
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]

theorem ideal_norm_ideal_card_le_lem_2 (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) :
    (Ideal.absNorm (Ideal.span {π}) : ℝ) ≤ NumberField.house (π : L) ^ Fintype.card D := by
  have hd : Fintype.card D = Module.finrank ℚ L := by
    rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank]
  have hpos : 0 < Module.finrank ℚ L := Module.finrank_pos
  obtain ⟨σ⟩ : Nonempty (L →+* ℂ) := inferInstance
  have h1 := NumberField.norm_norm_le_norm_mul_house_pow (π : L) σ
  have h2 : ‖σ (π : L)‖ ≤ NumberField.house (π : L) := NumberField.norm_embedding_le_house _ σ
  have h3 : (Ideal.absNorm (Ideal.span {π}) : ℝ) = ‖Algebra.norm ℚ (π : L)‖ := by
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Algebra.coe_norm_int, ← Rat.norm_cast_real,
      Rat.cast_intCast, Real.norm_eq_abs, Int.cast_abs]
  rw [h3, hd]
  calc ‖Algebra.norm ℚ (π : L)‖ ≤ ‖σ (π : L)‖ * NumberField.house (π : L) ^ (Module.finrank ℚ L - 1) := h1
    _ ≤ NumberField.house (π : L) * NumberField.house (π : L) ^ (Module.finrank ℚ L - 1) :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg (NumberField.house_nonneg _) _)
    _ = NumberField.house (π : L) ^ Module.finrank ℚ L := by
        rw [← pow_succ']; congr 1; omega

structure MatrixLinearBoxNs (b : Module.Basis D ℤ (𝓞 L)) (c : ℝ) : Prop where
  one_le : 1 ≤ c
  card_le : (Fintype.card D : ℝ) ≤ c
  cover : ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∀ x : 𝓞 L, ∃ y : 𝓞 L, x - y ∈ 𝔞 ∧
    ∀ j, (|b.repr y j| : ℝ) ≤ c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D)
  sum_le_lem_1390 : ∀ (a : 𝓞 L) j, (|b.repr a j| : ℝ) ≤ c * NumberField.house (a : L)
  inf_place_exp_le_lem_6 : ∀ a : 𝓞 L, NumberField.house (a : L) ≤ c * ∑ j, (|b.repr a j| : ℝ)

namespace MatrixLinearBoxNs
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : MatrixLinearBoxNs b c)
include hb

theorem core_arithmetic_le_lem_194 (a : 𝓞 L) : NumberField.house (a : L) ≤ c ^ 2 * coreArithmeticDef_548 b a := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  have hs : ∑ j, (|b.repr a j| : ℝ) ≤ Fintype.card D * (coreArithmeticDef_548 b a : ℝ) := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun j => (|b.repr a j| : ℝ)) (coreArithmeticDef_548 b a)
      (fun j _ => by simpa using abs_le_lem_1716 b a j)
    simpa [nsmul_eq_mul] using this
  calc NumberField.house (a : L) ≤ c * ∑ j, (|b.repr a j| : ℝ) := hb.inf_place_exp_le_lem_6 a
    _ ≤ c * (Fintype.card D * (coreArithmeticDef_548 b a : ℝ)) := by gcongr
    _ ≤ c * (c * (coreArithmeticDef_548 b a : ℝ)) := by gcongr; exact hb.card_le
    _ = c ^ 2 * coreArithmeticDef_548 b a := by ring

theorem core_arithmetic_le_lem_3462 (a : 𝓞 L) : (coreArithmeticDef_548 b a : ℝ) ≤ c * NumberField.house (a : L) := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  exact core_arithmetic_le_of_abs_lem_22 b (mul_nonneg hc (NumberField.house_nonneg _)) (fun j => by
    simpa using hb.sum_le_lem_1390 a j)

theorem core_arithmetic_le_lem_2758 (a t : 𝓞 L) :
    (coreArithmeticDef_548 b (a * t) : ℝ) ≤ c ^ 3 * NumberField.house (a : L) * coreArithmeticDef_548 b t := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  calc (coreArithmeticDef_548 b (a * t) : ℝ) ≤ c * NumberField.house ((a * t : 𝓞 L) : L) := hb.core_arithmetic_le_lem_3462 _
    _ ≤ c * (NumberField.house (a : L) * NumberField.house (t : L)) := by
        gcongr; push_cast; exact NumberField.house_mul_le _ _
    _ ≤ c * (NumberField.house (a : L) * (c ^ 2 * coreArithmeticDef_548 b t)) := by
        gcongr
        · exact NumberField.house_nonneg _
        · exact hb.core_arithmetic_le_lem_194 t
    _ = c ^ 3 * NumberField.house (a : L) * coreArithmeticDef_548 b t := by ring

theorem core_arithmetic_le_lem_4376 {π t z : 𝓞 L} {s : ℝ} (hπ : π ≠ 0)
    (hs : NumberField.house ((π : L)⁻¹) ≤ s) (h : π * t = z) :
    (coreArithmeticDef_548 b t : ℝ) ≤ c ^ 3 * s * coreArithmeticDef_548 b z := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  have hπ' : (π : L) ≠ 0 := by exact_mod_cast hπ
  have ht : (t : L) = (π : L)⁻¹ * (z : L) := by
    rw [← h]; push_cast; field_simp
  have hs0 : 0 ≤ s := le_trans (NumberField.house_nonneg _) hs
  calc (coreArithmeticDef_548 b t : ℝ) ≤ c * NumberField.house (t : L) := hb.core_arithmetic_le_lem_3462 t
    _ ≤ c * (s * (c ^ 2 * coreArithmeticDef_548 b z)) := by
        gcongr
        rw [ht]
        calc NumberField.house ((π : L)⁻¹ * (z : L)) ≤ NumberField.house ((π : L)⁻¹) * NumberField.house (z : L) :=
              NumberField.house_mul_le _ _
          _ ≤ s * (c ^ 2 * coreArithmeticDef_548 b z) :=
              mul_le_mul hs (hb.core_arithmetic_le_lem_194 z) (NumberField.house_nonneg _) hs0
    _ = c ^ 3 * s * coreArithmeticDef_548 b z := by ring

theorem core_arithmetic_exists_of_abs_lem {𝔞 : Ideal (𝓞 L)} (prop_fld_466 : 𝔞 ≠ ⊥) :
    ∃ rep : 𝓞 L ⧸ 𝔞 → 𝓞 L, (∀ r, Ideal.Quotient.mk 𝔞 (rep r) = r) ∧
      ∀ r, (coreArithmeticDef_548 b (rep r) : ℝ) ≤ c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  have hr : ∀ r : 𝓞 L ⧸ 𝔞, ∃ y : 𝓞 L, Ideal.Quotient.mk 𝔞 y = r ∧
      (coreArithmeticDef_548 b y : ℝ) ≤ c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) := by
    intro r
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨y, hxy, hy⟩ := hb.cover 𝔞 prop_fld_466 x
    refine ⟨y, (Ideal.Quotient.eq.2 hxy).symm, ?_⟩
    exact core_arithmetic_le_of_abs_lem_22 b (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (fun j => by simpa using hy j)
  choose rep h1 h2 using hr
  exact ⟨rep, h1, h2⟩

end MatrixLinearBoxNs
end NumberField

end AnalyticZeroFree.Field
