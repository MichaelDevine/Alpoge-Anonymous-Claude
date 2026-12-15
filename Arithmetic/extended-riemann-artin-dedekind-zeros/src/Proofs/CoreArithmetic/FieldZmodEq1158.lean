module
public import Proofs.CoreArithmetic.FieldCoreArithmeticNs3528
public import Proofs.CombinatoricsGraph.FieldSumExists184
public import Proofs.CoreArithmetic.FieldZmodEqInj
public import Proofs.CoreArithmetic.FieldCoreArithmeticEqPart6

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

namespace CoreArithmeticNs1058

theorem zmod_eq_lem_1158 (s m m' : ℕ) [NeZero s] [NeZero m] (hm : s * m = m') (x : ℕ) (y : ZMod m) :
    ((((x : ℤ) + (s : ℤ) * (y.val : ℤ)) : ℤ) : ZMod m') =
      ((((x : ZMod s)).val + s * (y + ((x / s : ℕ) : ZMod m)).val : ℕ) : ZMod m') := by
  have e : y + ((x / s : ℕ) : ZMod m) = ((y.val + x / s : ℕ) : ZMod m) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [ZMod.val_natCast, e, ZMod.val_natCast, ← zmod_eq_lem_870 s m m' x y.val hm]
  push_cast
  ring

end CoreArithmeticNs1058

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace CoreArithmeticNs3528
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c)

theorem abs_le_lem_208 : ∀ d k, G.n - k = d → k ≤ G.n → MatrixLinearNs1134 (fun ω => zmodDef_370 b (G.M k) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 k ω)) := by
  intro d
  induction d with
  | zero =>
    intro k hd hk
    have hk' : k = G.n := by omega
    subst hk'
    have hM : G.B₀ = G.M G.n := (CoreArithmeticNs2550.core_arithmetic_lt_lem_310 G).symm
    have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (CoreArithmeticNs2550.core_arithmetic_eq_lem_2504 G)
      (Equiv.piCongrRight fun _ : D => (ZMod.ringEquivCongr hM).toEquiv)
    convert h using 1
    funext ω
    funext j
    apply ZMod.val_injective
    rw [CoreArithmeticNs2550.core_arithmetic_lt_lem_890 G ω, CoreArithmeticNs2550.zmod_eq_lem_66, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by rw [← hM]; exact ZMod.val_lt _)]
    simp only [Equiv.piCongrRight_apply, Pi.map_apply]
    exact (ZMod.ringEquivCongr_val hM (G.Z ω j)).symm
  | succ d ih =>
    intro k hd hk
    have matrix_linear_eq_lem_14132 : k < G.n := by omega
    have : NeZero G.s := ⟨(CoreArithmeticNs2550.sqrt_lt_lem_12 G).ne'⟩
    have hY := ih (k + 1) (by omega) (by omega)
    have hMk : G.s * G.M (k + 1) = G.M k := (CoreArithmeticNs2550.norm_sum_le_lem_102 G matrix_linear_eq_lem_14132).symm
    have h_coeff_eq_hyp_48 := Indep.wittSubspaceDef_454 hY (CoreArithmeticNs2550.core_arithmetic_eq_lem_11698 G matrix_linear_eq_lem_14132).symm
      (fun x : convexMeasureDef_696 D (G.CoreArithmeticNs3984 k) => Equiv.addRight (fun j => (((x j).val / G.s : ℕ) : ZMod (G.M (k + 1)))))
    have hs := CoreArithmeticNs2550.core_arithmetic_lt_lem_14 G k
    have hA : MatrixLinearNs1134 (fun ω => fun j => (((G.X k ω j).val : ℕ) : ZMod G.s)) := by
      have hf : Function.Surjective ((ZMod.castHom hs (ZMod G.s)).toAddMonoidHom.compLeft D) := by
        intro y
        choose f hf using fun j => ZMod.ringHom_surjective (ZMod.castHom hs (ZMod G.s)) (y j)
        exact ⟨f, funext hf⟩
      have h := MatrixLinearNs1134.comp (CoreArithmeticNs2550.core_arithmetic_lt_lem_724 G matrix_linear_eq_lem_14132) (convex_measure_prop_of_surj_lem_8 _ hf)
      convert h using 1
      funext ω
      funext j
      exact (ZMod.cast_eq_val (G.X k ω j)).symm
    have h_le_hyp_12510 := h_coeff_eq_hyp_48.2.symm.mono
      (CombinatoricsGraphNs104.convex_measure_exists_lem_434 (G.X k) fun x : convexMeasureDef_696 D (G.CoreArithmeticNs3984 k) => fun j => (((x j).val : ℕ) : ZMod G.s))
      (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
    have hP := convex_measure_iff_lem_102.2 ⟨hA, h_coeff_eq_hyp_48.1, h_le_hyp_12510⟩
    have hR := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hP (CoreArithmeticNs1058.coreArithmeticDef_788 (D := D) G.s (G.M (k + 1)) (G.M k) hMk)
    convert hR using 1
    funext ω
    funext j
    rw [CoreArithmeticNs1058.zmod_eq_lem_994, CoreArithmeticNs2550.core_arithmetic_eq_lem_18042 G matrix_linear_eq_lem_14132 ω, zmod_eq_lem_198 b,
      show ∀ t, zmodDef_370 b (G.M k) t j = ((b.repr t j : ℤ) : ZMod (G.M k)) from fun _ => rfl,
      map_add, Finsupp.add_apply, artin_galois_eq_lem_6138 b, CoreArithmeticNs2550.core_arithmetic_eq_lem_782,
      CoreArithmeticNs2550.core_arithmetic_eq_lem_24704 G (by omega : k + 1 ≤ G.n)]
    exact CoreArithmeticNs1058.zmod_eq_lem_1158 G.s (G.M (k + 1)) (G.M k) hMk _ _

theorem core_arithmetic_le_lem_5482 {k : ℕ} (hk : k ≤ G.n) : MatrixLinearNs1134 (fun ω => zmodDef_370 b (G.M k) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 k ω)) :=
  G.abs_le_lem_208 _ k rfl hk

theorem core_arithmetic_le_lem_558 {k : ℕ} (hk : k ≤ G.n) : (fun ω => core_arithmetic_iff_lem_206 b (zmodDef_370 b (G.M k) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 k ω))) = G.matrix_linear_mem_of_mvpoly_poly_lem_134 k := by
  funext ω
  exact CoreArithmeticNs2550.core_arithmetic_le_lem_5326 G hk ω

theorem core_arithmetic_le_lem_1174 {k : ℕ} (hk : k ≤ G.n) :
    IsConvexMeasureEqPred184 (G.matrix_linear_mem_of_mvpoly_poly_lem_134 k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.Z ω)) :=
  CoreArithmeticNs2550.core_arithmetic_le_lem_1174 G hk

theorem card_ne_lem_30 {k : ℕ} (hk : k < G.n) :
    card_abs_prod_le_lem (fun ω => G.matrix_linear_mem_of_mvpoly_poly_lem_134 k ω ≠ core_arithmetic_iff_lem_206 b (G.X k ω) + (G.s : 𝓞 L) * G.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1) ω) ≤ (Fintype.card D : ℝ) / G.u := by
  have : NeZero G.s := ⟨(CoreArithmeticNs2550.sqrt_lt_lem_12 G).ne'⟩
  have hY := G.core_arithmetic_le_lem_5482 (k := k + 1) (by omega)
  have hind : Indep (fun ω => zmodDef_370 b (G.M (k + 1)) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1) ω))
      (fun ω => (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ)))) :=
    (CoreArithmeticNs2550.core_arithmetic_eq_lem_11698 G hk).symm.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
      (CombinatoricsGraphNs104.convex_measure_exists_lem_434 (G.X k) fun x : convexMeasureDef_696 D (G.CoreArithmeticNs3984 k) =>
        b.equivFun.symm (fun j => (((x j).val / G.s : ℕ) : ℤ)))
  have hB : ∀ ω, coreArithmeticDef_548 b (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))) ≤ G.M (k + 1) / G.u := by
    intro ω
    simp only [coreArithmeticDef_548]
    refine Finset.sup_le fun j _ => ?_
    rw [CoreArithmeticNs2550.core_arithmetic_le_lem_1268, Int.natAbs_natCast]
    have hx : (G.X k ω j).val < G.M (k + 1) * G.u :=
      (ZMod.val_lt (G.X k ω j)).trans_eq (by show G.CoreArithmeticNs3984 k = _; rw [CoreArithmeticNs2550.core_arithmetic_lt_lem_46 G k, mul_comm])
    rw [CoreArithmeticNs2550.core_arithmetic_dvd_lem_176 G, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right ((Nat.div_lt_iff_lt_mul (CoreArithmeticNs2550.core_arithmetic_lt_lem_168 G)).2 hx).le
  have h := card_ne_lem_10 b hY hind hB
  have hu : (0 : ℝ) < G.u := by exact_mod_cast CoreArithmeticNs2550.core_arithmetic_lt_lem_168 G
  have prop_fld_1538 : (0 : ℝ) < G.M (k + 1) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hc : ((G.M (k + 1) / G.u : ℕ) : ℝ) = (G.M (k + 1) : ℝ) / G.u :=
    Nat.cast_div (CoreArithmeticNs2550.core_arithmetic_dvd_lem_138 G _) hu.ne'
  refine (CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => ?_).trans_le (h.trans (le_of_eq ?_))
  swap
  · rw [hc, mul_div_assoc, div_right_comm, div_self prop_fld_1538.ne', mul_one_div]
  rw [ne_eq, ne_eq, b.ext_elem_iff, b.ext_elem_iff]
  refine not_congr (forall_congr' fun j => ?_)
  clear h hind hB hY hc
  have hMk : G.M k = G.s * G.M (k + 1) := CoreArithmeticNs2550.norm_sum_le_lem_102 G hk
  have hW : b.repr (core_arithmetic_iff_lem_206 b (G.X k ω) + (G.s : 𝓞 L) * G.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1) ω) j =
      (((G.X k ω j).val + G.s * (zmodDef_370 b (G.M (k + 1)) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1) ω) j).val : ℕ) : ℤ) := by
    rw [map_add, Finsupp.add_apply, artin_galois_eq_lem_6138 b, CoreArithmeticNs2550.core_arithmetic_eq_lem_782,
      CoreArithmeticNs2550.core_arithmetic_eq_lem_24704 G (by omega : k + 1 ≤ G.n)]
    push_cast
    ring
  have h1 : b.repr (G.matrix_linear_mem_of_mvpoly_poly_lem_134 k ω) j = ((((G.X k ω j).val + G.s * (zmodDef_370 b (G.M (k + 1)) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1) ω) j).val) % G.M k : ℕ) : ℤ) := by
    rw [CoreArithmeticNs2550.core_arithmetic_eq_lem_18042 G hk ω, artin_galois_eq_lem_6138 b,
      show ∀ t, zmodDef_370 b (G.M k) t j = ((b.repr t j : ℤ) : ZMod (G.M k)) from fun _ => rfl, hW,
      Int.cast_natCast, ZMod.val_natCast]
  have e2 : coreArithmeticDef_818 b (zmodDef_370 b (G.M (k + 1)) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1) ω)) (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))) j =
      (((zmodDef_370 b (G.M (k + 1)) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1) ω) j).val + (G.X k ω j).val / G.s : ℕ) : ZMod (G.M (k + 1))) := by
    show (zmodDef_370 b (G.M (k + 1)) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1) ω) j) + ((b.repr (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))) j : ℤ) : ZMod (G.M (k + 1))) = _
    rw [CoreArithmeticNs2550.core_arithmetic_le_lem_1268, Int.cast_natCast, Nat.cast_add, ZMod.natCast_zmod_val]
  have h2 : b.repr (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (zmodDef_370 b (G.M (k + 1)) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1) ω)) (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))))) j =
      ((((zmodDef_370 b (G.M (k + 1)) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1) ω) j).val + (G.X k ω j).val / G.s) % G.M (k + 1) : ℕ) : ℤ) := by
    rw [artin_galois_eq_lem_6138 b, e2, ZMod.val_natCast]
  have h3 : b.repr (core_arithmetic_iff_lem_206 b (zmodDef_370 b (G.M (k + 1)) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1) ω)) + (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ)))) j =
      (((zmodDef_370 b (G.M (k + 1)) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1) ω) j).val + (G.X k ω j).val / G.s : ℕ) : ℤ) := by
    rw [map_add, Finsupp.add_apply, artin_galois_eq_lem_6138 b, CoreArithmeticNs2550.core_arithmetic_le_lem_1268]
    push_cast
    ring
  rw [h1, hW, h2, h3, Nat.cast_inj, Nat.cast_inj, ← not_iff_not, ← ne_eq, ← ne_eq,
    CoreArithmeticNs1058.core_arithmetic_iff_lem_360 _ _ (Nat.pos_of_ne_zero (NeZero.ne _)),
    CoreArithmeticNs1058.core_arithmetic_iff_lem_360 _ _ (Nat.pos_of_ne_zero (NeZero.ne _)), hMk]
  exact CoreArithmeticNs1058.abs_iff_lem_58 _ _ _ _ (CoreArithmeticNs2550.sqrt_lt_lem_12 G)

theorem core_arithmetic_eq_lem_3608 {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) :
    MatrixLinearNs1134 (fun ω => zmodDef_370 b (G.CoreArithmeticNs3984 k) (G.small (G.coreArithmeticDef_1846 c₀) k ω)) := by
  have h := (Indep.wittSubspaceDef_454 (CoreArithmeticNs2550.core_arithmetic_lt_lem_724 G hk) (CoreArithmeticNs2550.core_arithmetic_eq_lem_11054 G c₀ hk)
    fun y : 𝓞 L => Equiv.addRight (zmodDef_370 b (G.CoreArithmeticNs3984 k) (G.π k * y))).1
  convert h using 1
  funext ω
  rw [CoreArithmeticNs2550.core_arithmetic_eq_lem_214 G _ hk ω, zmod_eq_lem_198 b, combinatorics_graph_eq_lem_3650 b, zmod_eq_lem_198 b]
  rfl

theorem core_arithmetic_eq_lem_14672 {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) :
    (fun ω => core_arithmetic_iff_lem_206 b (zmodDef_370 b (G.CoreArithmeticNs3984 k) (G.small (G.coreArithmeticDef_1846 c₀) k ω))) = G.small (G.coreArithmeticDef_1846 c₀) k := by
  funext ω
  rw [CoreArithmeticNs2550.core_arithmetic_eq_lem_214 G _ hk ω, zmod_eq_lem_198 b]

theorem core_arithmetic_le_lem_1280 (c₀ : ℤ) {k : ℕ} (hk : k ≤ G.n) :
    IsConvexMeasureEqPred184 (G.small (G.coreArithmeticDef_1846 c₀) k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.R ω)) :=
  CoreArithmeticNs2550.core_arithmetic_le_lem_1280 G c₀ hk

theorem core_arithmetic_ne_lem_140 {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) :
    card_abs_prod_le_lem (fun ω => G.small (G.coreArithmeticDef_1846 c₀) k ω ≠ core_arithmetic_iff_lem_206 b (G.X k ω) + G.π k * G.small (G.coreArithmeticDef_1846 c₀) (k + 1) ω) ≤
      1 / (G.u : ℝ) := by
  have hind : Indep (G.X k) (fun ω => G.π k * G.small (G.coreArithmeticDef_1846 c₀) (k + 1) ω) :=
    (CoreArithmeticNs2550.core_arithmetic_eq_lem_11054 G c₀ hk).mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
      (CombinatoricsGraphNs104.convex_measure_exists_lem_434 (G.small (G.coreArithmeticDef_1846 c₀) (k + 1)) fun y => G.π k * y)
  have hu : (0 : ℝ) < G.u := by exact_mod_cast CoreArithmeticNs2550.core_arithmetic_lt_lem_168 G
  have hc1 : 1 ≤ c := G.law.one_le
  have hH := G.prop_fld_2388
  obtain ⟨side, h_step_hyp_57970, h_step_hyp_29788⟩ : ∃ side : ℕ, (∀ ω, coreArithmeticDef_548 b (G.small (G.coreArithmeticDef_1846 c₀) (k + 1) ω) ≤ side) ∧
      c ^ 4 * G.val_fld_1494 * side * G.u ≤ G.CoreArithmeticNs3984 k := by
    rcases Nat.lt_or_ge (k + 1) G.n with hlt | IsSumExistsPred28
    · refine ⟨G.CoreArithmeticNs3984 (k + 1), fun ω => ?_, ?_⟩
      · rw [CoreArithmeticNs2550.core_arithmetic_eq_lem_214 G _ hlt ω]
        exact (core_arithmetic_lt_lem_790 b _).le
      · have e : (G.CoreArithmeticNs3984 k : ℝ) = (G.u : ℝ) * ((G.CoreArithmeticNs3984 (k + 1) : ℝ) * (G.u : ℝ)) := by
          rw [CoreArithmeticNs2550.core_arithmetic_eq_lem_14102 G hlt, CoreArithmeticNs2550.core_arithmetic_dvd_lem_176 G]
          push_cast
          ring
        rw [e]
        have h0 : (0 : ℝ) ≤ (G.CoreArithmeticNs3984 (k + 1) : ℝ) * (G.u : ℝ) := by positivity
        calc c ^ 4 * G.val_fld_1494 * (G.CoreArithmeticNs3984 (k + 1) : ℝ) * G.u = c ^ 4 * G.val_fld_1494 * ((G.CoreArithmeticNs3984 (k + 1) : ℝ) * (G.u : ℝ)) := by ring
          _ ≤ (G.u : ℝ) * ((G.CoreArithmeticNs3984 (k + 1) : ℝ) * (G.u : ℝ)) := mul_le_mul_of_nonneg_right G.le_u h0
    · have matrix_linear_eq_lem_14132 : k + 1 = G.n := by omega
      refine ⟨G.PolynomialRingsNs134, fun ω => ?_, ?_⟩
      · rw [matrix_linear_eq_lem_14132, CoreArithmeticNs2550.core_arithmetic_lt_lem_198    G]
        rcases hc with rfl | rfl
        · simp [CoreArithmeticNs3528.coreArithmeticDef_1846, coreArithmeticDef_548]
        · simp only [CoreArithmeticNs3528.coreArithmeticDef_1846, Int.cast_one, one_mul]
          exact (core_arithmetic_lt_lem_790 b _).le
      · have e : (G.CoreArithmeticNs3984 k : ℝ) = (G.B₀ : ℝ) * (G.u : ℝ) := by
          rw [CoreArithmeticNs2550.core_arithmetic_eq_zero_lem_472 G         matrix_linear_eq_lem_14132]
          push_cast
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_right G.prop_fld_1816 hu.le
  have hB : ∀ ω, coreArithmeticDef_548 b (G.π k * G.small (G.coreArithmeticDef_1846 c₀) (k + 1) ω) ≤ ⌊c ^ 3 * G.val_fld_1494 * side⌋₊ := by
    intro ω
    apply Nat.le_floor
    calc (coreArithmeticDef_548 b (G.π k * G.small (G.coreArithmeticDef_1846 c₀) (k + 1) ω) : ℝ)
        ≤ c ^ 3 * NumberField.house (G.π k : L) * coreArithmeticDef_548 b (G.small (G.coreArithmeticDef_1846 c₀) (k + 1) ω) :=
          G.law.core_arithmetic_le_lem_2758 _ _
      _ ≤ c ^ 3 * G.val_fld_1494 * side := by
          have h1 : (coreArithmeticDef_548 b (G.small (G.coreArithmeticDef_1846 c₀) (k + 1) ω) : ℝ) ≤ side := by exact_mod_cast h_step_hyp_57970 ω
          have h2 := G.inf_place_exp_le_lem_6 k
          have h3 : 0 ≤ NumberField.house (G.π k : L) := NumberField.house_nonneg _
          gcongr
  have h := card_ne_lem_10 b (CoreArithmeticNs2550.core_arithmetic_lt_lem_724 G hk) hind hB
  refine (CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => ?_).trans_le (h.trans ?_)
  · rw [CoreArithmeticNs2550.core_arithmetic_eq_lem_214 G _ hk ω, combinatorics_graph_eq_lem_3650 b, zmod_eq_lem_198 b]
    rfl
  · have hN : (0 : ℝ) < G.CoreArithmeticNs3984 k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hfl : (⌊c ^ 3 * G.val_fld_1494 * side⌋₊ : ℝ) ≤ c ^ 3 * G.val_fld_1494 * side := Nat.floor_le (by positivity)
    have hcard : (Fintype.card D : ℝ)      ≤ c := G.law.card_le
    rw [div_le_div_iff₀ hN hu]
    calc (Fintype.card D : ℝ) * (⌊c ^      3 * G.val_fld_1494 * side⌋₊ : ℝ) * G.u ≤ c * (c ^ 3 * G.val_fld_1494 * side) * G.u := by
          apply mul_le_mul_of_nonneg_right _ hu.le
          exact mul_le_mul hcard hfl (by   positivity) (by linarith)
      _ = c ^ 4 * G.val_fld_1494 * side * G.u := by ring
      _ ≤ G.CoreArithmeticNs3984 k := h_step_hyp_29788
      _ = 1 * G.CoreArithmeticNs3984 k := by ring

end CoreArithmeticNs3528
end AnalyticZeroFree.Field
