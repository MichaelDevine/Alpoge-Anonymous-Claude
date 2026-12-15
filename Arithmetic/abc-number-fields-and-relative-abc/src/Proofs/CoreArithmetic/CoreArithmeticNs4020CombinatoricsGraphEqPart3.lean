import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290Part2

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

namespace CoreArithmeticNs3904

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n : ℕ}

def combinatorics_graph_eq_of_finrank_lem {N : ℕ} (E : towerBound → Fin (n + 1) → ZMod N) (T : Finset (Fin (n + 1))) : towerBound → T → ZMod N :=
  fun ω b => E ω b

theorem core_arithmetic_eq_of_zmod_lem_44 {N : ℕ} [NeZero N] {Δ : Type} {E : towerBound → Fin (n + 1) → ZMod N} {Z : towerBound → Δ}
    (hE : MatrixLinearNs1134 E)
    (h_step_hyp_30520 : Indep E Z) {T : Finset (Fin (n + 1))} {b : Fin (n + 1)} (hb : b ∉ T) :
    Indep (fun ω => E ω b) (mvpoly_poly_eq_lem_28 (combinatorics_graph_eq_of_finrank_lem E T) Z) :=
  convex_measure_ne_lem_56 (MatrixLinearNs1134.convex_measure_eq_lem_4506 (E := fun α ω => E ω α) hE (i := fun t : T => t.1) fun t h =>
      hb (h ▸ t.2))
    (h_step_hyp_30520.mono (fun _ _ e => congrArg (fun f : Fin (n + 1) → ZMod N => (f b, fun t : T => f t)) e)
        fun _ _ e => e)

theorem core_arithmetic_prop_of_zmod_lem {N : ℕ} [NeZero N] {E : towerBound → Fin (n + 1) → ZMod N} (hE : MatrixLinearNs1134 E) (i : Fin n)
    (v : ℤ) :
    MatrixLinearNs1134 (zmodZmodDef_258 E i v) := by
  let f : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e
        e' => by
      funext a
      by_cases ha : a = i <;> simp [ha]
      ring
  have hs : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ : i.castSucc < i.succ).ne'
  have hf : Function.Surjective f := fun u => by
    refine ⟨fun b => (Fin.snoc u 0 : Fin (n + 1) → ZMod N) b -
      if b = i.castSucc then v * (Fin.snoc u 0 : Fin (n + 1) → ZMod N) i.succ else 0, ?_⟩
    funext a
    by_cases ha : a = i <;> simp [f, ha, hs, Fin.castSucc_inj]
  exact hE.comp (convex_measure_prop_of_surj_lem_8 f hf)

variable {l : ℝ≥0} {η : ℝ} {D : ConvexMeasureNs90 W}

theorem core_arithmetic_prop_of_zmod_lem_86 (L : WittSubspaceNs138 D η l) (coreArithmeticDef_1500 : MatrixLinearNs370.ConvexMeasureNs1122 p η l) {j : ℕ} (hj : j ≤ n)
    {E : towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 E) : ConvexMeasureConeNs14 (zmodDef_76 η l • (L.G j).up n E) ∧ ConvexMeasureConeNs2 E (zmodDef_76 η l • (L.G j).up n E) :=
  have h := ((L.good j).zmod_lt_lem_36 coreArithmeticDef_1500 hj).1
  ⟨(h.coreArithmeticDef_824 E hE).smul _, convex_measure_eq_lem_7566 (h.eqv.polynomial_rings_exists_lem hE) _⟩

theorem core_arithmetic_eq_of_inj_zmod_lem_2 (h_step_hyp_45632 : IsPrimeMemPred20) (h_step_hyp_34808 : IsPrimeInjZmodLePred) (L : WittSubspaceNs138 D η l) {k : ℕ}
    {c : Fin k → ℤ}
    {E : towerBound → Fin (n + 1) → ZMod (p ^ n)} {Δ : Type} {Z : towerBound → Δ} {y : Fin k → W.M.F}
    (J : Fin n → W.M.F)
    (matrix_eq_zero_lem_168 : ∀ a, J a = zmodDef_76 η l • (L.G (n - a)).up n fun ω => E ω a.castSucc)
    (coreArithmeticDef_1500 : MatrixLinearNs370.ConvexMeasureNs1122 p η l)
    (hc : Function.Injective fun a => (c a : ZMod p)) (hE : MatrixLinearNs1134 E) (h_step_hyp_30520 : Indep E Z)
    (hy : ∀ v, ConvexMeasureConeNs2 Z (y v))
    (T : Finset (Fin n)) : IsConvexMeasureExistsPred82 p c (fun v => core_arithmetic_prop_lem_1546 T J ⊞₂ y v) 0 =
        (k : ℝ≥0) • core_arithmetic_prop_lem_1546 T J ⊞₂ IsConvexMeasureExistsPred82 p c y 0 := by
  have hunif : ∀ b : Fin (n + 1), MatrixLinearNs1134 fun ω => E ω b :=
      fun b => MatrixLinearNs1134.mvpoly_poly_eq_lem (E := fun α ω => E ω α) hE b
  have h_step_hyp_51740 : ∀ a, ConvexMeasureConeNs14 (J a) ∧ ConvexMeasureConeNs2 (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [matrix_eq_zero_lem_168]; exact core_arithmetic_prop_of_zmod_lem_86 L coreArithmeticDef_1500 (Nat.sub_le n a) (hunif _)
  have hind : CombinatoricsGraphNs454 fun a (ω : towerBound) => E ω (Fin.castSucc a) :=
    (convex_measure_iff_lem_316.1 (MatrixLinearNs1134.tensor_liouville_eq_of_matrix_lem (E := fun α ω => E ω α) hE (Fin.castSucc_injective n))).2
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
        (by rw [map_intCast, map_intCast]; exact h))
  induction T using Finset.induction_on with
  | empty => simp [core_arithmetic_prop_lem_1546]
  | insert a T ha ih =>
    have hi : Indep (fun ω => E ω a.castSucc) (mvpoly_poly_eq_lem_28 (combinatorics_graph_eq_of_finrank_lem E (T.image Fin.castSucc)) Z) :=
      core_arithmetic_eq_of_zmod_lem_44 hE h_step_hyp_30520 (by simpa [Fin.castSucc_inj] using ha)
    have hT : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (combinatorics_graph_eq_of_finrank_lem E (T.image Fin.castSucc)) Z) (core_arithmetic_prop_lem_1546 T J) :=
        (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun b hb =>
      (h_step_hyp_51740 b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1
          ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
    have hy' : ∀ v, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (combinatorics_graph_eq_of_finrank_lem E (T.image Fin.castSucc)) Z) (y v) := fun v =>
      (hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2
    have hH : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (combinatorics_graph_eq_of_finrank_lem E (T.image Fin.castSucc)) Z) (IsConvexMeasureExistsPred82 p c y 0) := convex_measure_prop_of_inj_zmod_lem hc' hy' 0
    rw [h_step_hyp_45632 hind (fun b => h_step_hyp_51740 b) (Finset.mem_insert_self a T), Finset.erase_insert ha]
    simp only [fun v => (convex_measure_eq_lem_3186 hi (h_step_hyp_51740 a).1 (h_step_hyp_51740 a).2 hT (hy' v)).2.symm]
    rw [matrix_eq_zero_lem_168 a, h_step_hyp_34808 L coreArithmeticDef_1500 (Nat.sub_le n a) hc (hunif _) hi (fun v => convex_measure_eq_lem_178 hT (hy' v)) _ 0,
        ih, convex_measure_eq_lem_5054,
      mul_smul, ← matrix_eq_zero_lem_168 a]
    exact (convex_measure_eq_lem_3186 hi ((h_step_hyp_51740 a).1.smul k) (convex_measure_eq_lem_7566 (h_step_hyp_51740 a).2 k) (convex_measure_eq_lem_7566 hT k) hH).2

end CoreArithmeticNs3904

open CoreArithmeticNs3904 in
theorem core_arithmetic_eq_lem_1512 (h_step_hyp_45632 : IsPrimeMemPred20) (h_step_hyp_34808 : IsPrimeInjZmodLePred) (h_step_hyp_35266 : IsPrimeInjZmodLePred2) :
    CoreArithmeticNs3904 := by
  intro p _ _ W _ n k l t η Δ D L c E Z y i coreArithmeticDef_1500 ht hη hk hlk hc hE h_step_hyp_30520 hy
  have hunif : ∀ b : Fin (n + 1), MatrixLinearNs1134 fun ω => E ω b :=
      fun b => MatrixLinearNs1134.mvpoly_poly_eq_lem (E := fun α ω => E ω α) hE b
  have core_arithmetic_prop_lem_2620 := i.isLt
  obtain ⟨O, hO⟩ : ∃ O : Finset (Fin n), ∀ a, a ∈ O ↔ a ≠ i ∧ (a : ℕ) ≠ i + 1 :=
    ⟨Finset.univ.filter fun a => a ≠ i ∧ (a : ℕ) ≠ i + 1, fun a => by simp⟩
  have hsucc : i.succ ∉ O.image Fin.castSucc := by
    simp only [Finset.mem_image, hO, not_exists, not_and]
    intro a ha e
    exact ha.2 (by simpa [Fin.ext_iff] using e)
  have hcast : i.castSucc ∉ insert i.succ (O.image Fin.castSucc) := by
    simp only [Finset.mem_insert, Finset.mem_image, hO, not_or, not_exists, not_and]
    exact ⟨(Fin.castSucc_lt_succ : i.castSucc < i.succ).ne, fun a ha e =>
        ha.1 (Fin.castSucc_injective n e)⟩
  have h₁₂ : Indep (fun ω => E ω i.castSucc)
      (mvpoly_poly_eq_lem_28 (fun ω => E ω i.succ) (mvpoly_poly_eq_lem_28 (combinatorics_graph_eq_of_finrank_lem E (O.image Fin.castSucc)) Z)) :=
    (core_arithmetic_eq_of_zmod_lem_44 hE h_step_hyp_30520 hcast).mono (fun _ _ e => e) fun _ _ e =>
      Prod.ext (congrFun (Prod.ext_iff.1 e).1 ⟨i.succ, Finset.mem_insert_self _ _⟩)
        (Prod.ext (funext fun b => congrFun (Prod.ext_iff.1 e).1 ⟨b, Finset.mem_insert_of_mem b.2⟩)
          (Prod.ext_iff.1 e).2)
  have hind : Indep (mvpoly_poly_eq_lem_28 (fun ω => E ω i.castSucc) fun ω => E ω i.succ)
      (mvpoly_poly_eq_lem_28 (combinatorics_graph_eq_of_finrank_lem E (O.image Fin.castSucc)) Z) := (h₁₂.convex_measure_eq_lem_18 (core_arithmetic_eq_of_zmod_lem_44 hE h_step_hyp_30520 hsucc)).1
  have mvpoly_poly_ideal_exists_lem_42 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => E ω i.castSucc) fun ω => E ω i.succ) :=
    convex_measure_iff_lem_102.2 ⟨hunif _, hunif _, h₁₂.mono (fun _ _ e => e) fun _ _ e => (Prod.ext_iff.1 e).1⟩
  obtain ⟨x, hx⟩ : ∃ x : ℤ → W.M.F, ∀ s, x s = zmodDef_76 η l • (L.G (n - (i + 1) + 1)).up n
      (mvpolyPolyDef_42 (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) s) ⊞₂
        zmodDef_76 η l • (L.G (n - (i + 1))).up n fun ω => E ω i.succ := ⟨_, fun _ => rfl⟩
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J : Fin n → W.M.F, ∀ a, J a = zmodDef_76 η l • (L.G (n - a)).up n fun ω =>
      E ω a.castSucc :=
    ⟨_, fun _ => rfl⟩
  have h_step_hyp_51740 : ∀ a, ConvexMeasureConeNs14 (J a) ∧ ConvexMeasureConeNs2 (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [matrix_eq_zero_lem_168]; exact core_arithmetic_prop_of_zmod_lem_86 L coreArithmeticDef_1500 (Nat.sub_le n a) (hunif _)
  have h_step_hyp_37550 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (combinatorics_graph_eq_of_finrank_lem E (O.image Fin.castSucc)) Z) (core_arithmetic_prop_lem_1546 O J) :=
      (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun b hb =>
    (h_step_hyp_51740 b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1
        ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
  have hln : ∀ v : ℤ, (fun ω => zmodZmodDef_258 E i v ω i) =
      mvpolyPolyDef_42 (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v :=
    fun v => by funext ω; simp [zmodZmodDef_258, mvpolyPolyDef_42]
  have h_step_hyp_59894 : ∀ v, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (fun ω => E ω i.castSucc) fun ω => E ω i.succ) (x v) := fun v => by
    have hS := ((convex_measure_iff_lem_316 (E := fun a ω => zmodZmodDef_258 E i v ω a)).1 (core_arithmetic_prop_of_zmod_lem hE i v)).1 i
    rw [hln] at hS
    rw [hx]
    refine convex_measure_eq_lem_178 ((core_arithmetic_prop_of_zmod_lem_86 L coreArithmeticDef_1500 (by omega) hS).2.mono fun ω ω' e => ?_)
      ((core_arithmetic_prop_of_zmod_lem_86 L coreArithmeticDef_1500 (by omega) (hunif _)).2.mono fun _ _ e => (Prod.ext_iff.1 e).2)
    simp only [mvpolyPolyDef_42, mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
    rw [e.1, e.2]
  have hsplit : ∀ v : ℤ, ConvexMeasureConeNs14 (x v) ∧ IsConvexMeasureLePred18 L n (zmodZmodDef_258 E i v) = x v ⊞₂ core_arithmetic_prop_lem_1546 O J := fun v => by
    obtain ⟨hS, h_card_hyp_122⟩ := (convex_measure_iff_lem_316 (E := fun a ω => zmodZmodDef_258 E i v ω a)).1 (core_arithmetic_prop_of_zmod_lem hE i v)
    obtain ⟨IsAbsExistsPred380, h_lt_hyp_794⟩ : ∃ IsAbsExistsPred380 : Fin n → W.M.F, IsAbsExistsPred380 = fun a : Fin n =>
        zmodDef_76 η l • (L.G (n - a)).up n fun ω => zmodZmodDef_258 E i v ω a :=
      ⟨_, rfl⟩
    have hm : ∀ a, ConvexMeasureConeNs14 (IsAbsExistsPred380 a) ∧ ConvexMeasureConeNs2 (fun ω => zmodZmodDef_258 E i v ω a) (IsAbsExistsPred380 a) := fun a => by
      rw [h_lt_hyp_794]; exact core_arithmetic_prop_of_zmod_lem_86 L coreArithmeticDef_1500 (Nat.sub_le n a) (hS a)
    obtain ⟨𝒦, h_step_hyp_13302, hmem, hN⟩ := convex_measure_mem_lem_294 h_card_hyp_122 hm
    have h_step_hyp_35682 : IsConvexMeasureLePred18 L n (zmodZmodDef_258 E i v) = core_arithmetic_prop_lem_1546 Finset.univ IsAbsExistsPred380 := by rw [h_lt_hyp_794]; rfl
    have hon : IsAbsExistsPred380 i = zmodDef_76 η l • (L.G (n - (i + 1) + 1)).up n
        (mvpolyPolyDef_42 (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v) := by
      rw [h_lt_hyp_794]; dsimp only
      rw [hln, show n - (↑i + 1) + 1 = n - ↑i by omega]
    have h_eq_hyp_4800 : core_arithmetic_prop_lem_1546 O IsAbsExistsPred380 = core_arithmetic_prop_lem_1546 O J := by
      simp only [core_arithmetic_prop_lem_1546]
      congr 1
      refine List.map_congr_left fun a ha => ?_
      rw [h_lt_hyp_794, matrix_eq_zero_lem_168]
      simp [zmodZmodDef_258, ((hO a).1 (Finset.mem_toList.1 ha)).1]
    rw [h_step_hyp_35682, h_step_hyp_45632 h_card_hyp_122 hm (Finset.mem_univ i)]
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · have hi' : (⟨i + 1, h⟩ : Fin n) ∈ Finset.univ.erase i :=
        Finset.mem_erase.2 ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
      have h_prod_mem_hyp_4 : (Finset.univ.erase i).erase ⟨i + 1, h⟩ = O := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, hO, ne_eq, Fin.ext_iff]
        tauto
      have h_eq_hyp_5496 : IsAbsExistsPred380 ⟨i + 1, h⟩ = zmodDef_76 η l • (L.G (n - (i + 1))).up n fun ω => E ω i.succ := by
        rw [h_lt_hyp_794]
        simp only [zmodZmodDef_258, show (⟨i + 1, h⟩ : Fin n) ≠ i by simp [Fin.ext_iff], ↓reduceIte]
        rfl
      have hxv : x v = IsAbsExistsPred380 i ⊞₂ IsAbsExistsPred380 ⟨i + 1, h⟩ := by rw [hx, hon, h_eq_hyp_5496]
      refine ⟨hxv ▸ hN _ (h_step_hyp_13302.box _ (hmem i) _ (hmem _)), ?_⟩
      rw [h_step_hyp_45632 h_card_hyp_122 hm hi', ← CoreArithmeticNs488.convex_measure_eq_lem_18 h_step_hyp_13302 (hmem i) (hmem _)
        (ConvexMeasureConeNs22.core_arithmetic_prop_lem_1546 ⟨h_step_hyp_13302.zero, h_step_hyp_13302.smul, h_step_hyp_13302.box⟩ fun a _ => hmem a), h_prod_mem_hyp_4, h_eq_hyp_4800, hxv]
    · have h_prod_mem_hyp_4 : Finset.univ.erase i = O := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, hO]
        exact ⟨fun ha => ⟨ha, by have := a.isLt; omega⟩, And.left⟩
      have hxv : x v = IsAbsExistsPred380 i := by
        rw [hx, ← hon, show n - (↑i + 1) = 0 by omega, L.zero]
        simp only [ConvexMeasureNs1340.up, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, convex_measure_eq_lem_2852]
      exact ⟨hxv ▸ hN _ (hmem i), by rw [h_prod_mem_hyp_4, h_eq_hyp_4800, hxv]⟩
  have h_eq_hyp_322 : ∀ (v : ℤ) (w : W.M.F), ConvexMeasureConeNs2 Z w → IsConvexMeasureLePred18 L n (zmodZmodDef_258 E i v) ⊞₂ w =
      x v ⊞₂ (core_arithmetic_prop_lem_1546 O J ⊞₂ w) :=
    fun v w hw => by
      rw [(hsplit v).2]
      exact (convex_measure_eq_lem_3186 hind (hsplit v).1 (h_step_hyp_59894 v) h_step_hyp_37550
          (hw.mono fun _ _ e => (Prod.ext_iff.1 e).2)).2.symm
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
        (by rw [map_intCast, map_intCast]; exact h))
  have hH : ConvexMeasureConeNs2 Z (IsConvexMeasureExistsPred82 p c y 0) := convex_measure_prop_of_inj_zmod_lem hc' hy 0
  have h_step_hyp_43908 : ∀ v, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (combinatorics_graph_eq_of_finrank_lem E (O.image Fin.castSucc)) Z) (core_arithmetic_prop_lem_1546 O J ⊞₂ y v) := fun v =>
    convex_measure_eq_lem_178 h_step_hyp_37550 ((hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2)
  have h_step_hyp_18170 := h_step_hyp_35266 L coreArithmeticDef_1500 (by omega) hk hc mvpoly_poly_ideal_exists_lem_42 hind h_step_hyp_43908 hx 0
  have core_arithmetic_exists_lem_758 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [show (fun v => IsConvexMeasureLePred18 L n (zmodZmodDef_258 E i (c v)) ⊞₂ y v) = fun v =>
      x (c v) ⊞₂ (core_arithmetic_prop_lem_1546 O J ⊞₂ y v) from
      funext fun v => h_eq_hyp_322 _ _ (hy v), h_step_hyp_18170.1,
          core_arithmetic_eq_of_inj_zmod_lem_2 h_step_hyp_45632 h_step_hyp_34808 L J matrix_eq_zero_lem_168 coreArithmeticDef_1500 hc hE h_step_hyp_30520 hy O,
    h_eq_hyp_322 0 _ (convex_measure_eq_lem_7566 hH _), convex_measure_eq_lem_5054, convex_measure_eq_lem_5054, smul_smul, inv_mul_cancel₀ core_arithmetic_exists_lem_758, one_smul]
  refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
  rw [dist_self, add_zero,
    show x 0 = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • x 0 by
      rw [smul_smul, inv_mul_cancel₀ core_arithmetic_exists_lem_758, one_smul], tensor_liouville_eq_lem_858,
    NNReal.coe_inv, NNReal.coe_natCast]
  have h_le_hyp_14672 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_step_hyp_27462 : η * t ^ 2 ≤ 1 := by
    calc η * t ^ 2 ≤ t⁻¹ ^ 2 * t ^ 2 := by gcongr
      _ = 1 := by field_simp
  have hsq : dist (IsConvexMeasureExistsPred82 p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ^ 2 * t ^ 2 ≤ (2 * k) ^ 2 := by
    rw [h_step_hyp_18170.2, polynomial_rings_prop_lem_12, lo]
    have h_le_hyp_9448 : (l : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ l.2 hlk 2
    calc (((l : ℝ) * (1 + η / 2)) ^ 2 - ((l : ℝ) * (1 - η / 4)) ^ 2) * t ^ 2 =
          ((l : ℝ) ^ 2 * (η * t ^ 2)) * (3 / 2 + 3 * η / 16) := by ring
      _ ≤ ((l : ℝ) ^ 2 * 1) * 2 := mul_le_mul (mul_le_mul_of_nonneg_left h_step_hyp_27462 (sq_nonneg _))
          (by linarith [coreArithmeticDef_1500.val_fld_1200]) (by linarith [coreArithmeticDef_1500.val_fld_3528]) (by positivity)
      _ ≤ (2 * k) ^ 2 := by nlinarith
  have h_diff_on_diff_hyp_6 : dist (IsConvexMeasureExistsPred82 p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ≤ 2 * k / t := by
    rw [le_div_iff₀ ht]
    nlinarith [dist_nonneg (x := IsConvexMeasureExistsPred82 p c (fun v => x (c v)) 0) (y := (k : ℝ≥0) • x 0)]
  calc (k : ℝ)⁻¹ * dist (IsConvexMeasureExistsPred82 p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ≤ (k : ℝ)⁻¹ * (2 * k / t) :=
        mul_le_mul_of_nonneg_left h_diff_on_diff_hyp_6 (by positivity)
    _ = 2 / t := by field_simp

end Arithmetic2.E.CoreArithmeticNs4020

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

namespace CoreArithmeticNs2918

theorem sum_le_lem_600 {X σ : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (s : Finset σ)
    (x y : σ → X) :
    dist (core_arithmetic_prop_lem_1546 s x) (core_arithmetic_prop_lem_1546 s y) ≤ ∑ a ∈ s, dist (x a) (y a) := by
  rw [core_arithmetic_prop_lem_1546, core_arithmetic_prop_lem_1546, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

theorem core_arithmetic_eq_of_zmod_lem_212 {k N : ℕ} [NeZero N] {E : towerBound → Fin k → ZMod N} (hE : MatrixLinearNs1134 E) (a : Fin k) :
    MatrixLinearNs1134 fun ω => E ω a :=
  hE.comp (convex_measure_prop_of_surj_lem_8 (Pi.evalAddMonoidHom (fun _ => ZMod N) a)
    fun y => ⟨Pi.single a y, by simp⟩)

theorem core_arithmetic_prop_of_zmod_lem {n N : ℕ} [NeZero N] {E : towerBound → Fin (n + 1) → ZMod N} (hE : MatrixLinearNs1134 E) (i : Fin n)
    (v : ℤ) :
    MatrixLinearNs1134 (zmodZmodDef_258 E i v) := by
  let φ : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e
        e' => by
      funext a
      by_cases h : a = i
      · simp [h]
        ring
      · simp [h]
  have ne : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
  have surj : Function.Surjective φ := fun y => by
    let y' : Fin (n + 1) → ZMod N := Fin.snoc (α := fun _ => ZMod N) y 0
    refine ⟨fun b => y' b - if b = i.castSucc then v * y' i.succ else 0, funext fun a => ?_⟩
    by_cases ha : a = i
    · subst ha
      simp [φ, y', ne, Fin.snoc_castSucc]
    · simp [φ, y', ha, Fin.snoc_castSucc]
  exact hE.comp (convex_measure_prop_of_surj_lem_8 φ surj)

theorem core_arithmetic_lt_lem_764 {n : ℕ} {q : ℕ → ℕ} {J : ℝ} (matrix_eq_zero_lem_168 : 1 < J) (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (norm_le_lem_540 : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have h1 := hq b (by omega)
      have h2 : (1 : ℝ) < J ^ 45 := one_lt_pow₀ matrix_eq_zero_lem_168 (by norm_num)
      have h3 : (2 : ℝ) ≤ q (b + 1) := by exact_mod_cast norm_le_lem_540 (b + 1)
      exact_mod_cast (by nlinarith : (q (b + 1) : ℝ) < q b)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | rfl
    · exact step.trans (ih h (by omega))
    · exact step

theorem core_arithmetic_ne_lem_154 {n : ℕ} {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : Chain2 n q) {J : ℝ} (matrix_eq_zero_lem_168 : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (norm_le_lem_540 : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a ≠ b)
    (ha : a ≤ n)
    (hb : b ≤ n) : c.name a ≠ c.name b := by
  intro h
  have e : q a - 2 = q b - 2 := congrArg Prod.fst h
  have := norm_le_lem_540 a
  have := norm_le_lem_540 b
  rcases Nat.lt_or_gt_of_ne hab with h' | h'
  · have := core_arithmetic_lt_lem_764 matrix_eq_zero_lem_168 hq norm_le_lem_540 h' hb
    omega
  · have := core_arithmetic_lt_lem_764 matrix_eq_zero_lem_168 hq norm_le_lem_540 h' ha
    omega

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense]

theorem core_arithmetic_eq_of_zmod_lem_48 {n : ℕ} {l : ℝ≥0} {η : ℝ} {D : ConvexMeasureNs90 W} (L : WittSubspaceNs138 D η l)
    (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l)
    {F : towerBound → Fin n → ZMod (p ^ n)} (hF : MatrixLinearNs1134 F) (g : convexMeasureDef_312) : g • IsConvexMeasureLePred18 L n F =
        IsConvexMeasureLePred18 L n (convex_measure_eq_lem_1760 g F) := by
  rw [IsConvexMeasureLePred18, IsConvexMeasureLePred18, abs_eq_lem_178]
  refine congrArg _ (funext fun a => ?_)
  rw [smul_comm, ((L.good (n - a)).zmod_lt_lem_36 h (Nat.sub_le n a)).1.eqv g _ (core_arithmetic_eq_of_zmod_lem_212 hF a)]
  rfl

theorem core_arithmetic_le_of_zmod_lem {n : ℕ} {l θ R : ℝ≥0} {t J η : ℝ} {D : ConvexMeasureNs90 W} (L : WittSubspaceNs138 D η l)
    (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hN : CoreArithmeticNs2644 p n l θ R t J) {j : ℕ} (hj : j ≤ n)
    {A C : towerBound → ZMod (p ^ n)}
    (hA : MatrixLinearNs1134 A) (hC : MatrixLinearNs1134 C) (hτ : card_abs_prod_le_lem (fun ω => A ω ≠ C ω) ≤ 2 * J⁻¹ ^ 3) :
    dist (zmodDef_76 η l • (L.G j).up n A) (zmodDef_76 η l • (L.G j).up n C) ≤ 1 / 2 := by
  have r := (L.good j).zmod_lt_lem_36 h hj
  have matrix_eq_zero_lem_168 : 16 ≤ J := by nlinarith [hN.artinGaloisDef_934.2.1, hN.artinGaloisDef_934.2.2]
  have hi : J⁻¹ ≤ 1 / 16 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) matrix_eq_zero_lem_168
  have matrix_linear_eq_zero_lem_1390 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h_le_hyp_8702 : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have hτ2 : 2 * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have := pow_le_pow_left₀ matrix_linear_eq_zero_lem_1390 hi 3
    norm_num at this ⊢
    linarith
  have m := log_card_le_lem_302 (convex_measure_eq_lem_2526 r.1.eqv (zmodDef_76 η l)) (val_iff_lem.1 (r.2.2.1.smul (zmodDef_76 η l))) hA hC hτ hτ2
  have hcard : Real.log (Fintype.card (ZMod (p ^ n))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    exact hN.artinGaloisDef_934.1.trans hN.artinGaloisDef_934.2.2
  have hlo : (zmodDef_76 η l : ℝ) ≤ l := by
    rw [zmodDef_76, Real.coe_toNNReal']
    refine max_le ?_ l.2
    unfold lo
    nlinarith [h.val_fld_3528, l.2]
  have hsq : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log
      (Fintype.card (ZMod (p ^ n)))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by gcongr)
  have f := hN.coreArithmeticDef_620
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  have s1 := Real.sqrt_nonneg
    (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ n))))
  have convexMeasureDef_642 : (0 : ℝ) ≤ zmodDef_76 η l := NNReal.coe_nonneg _
  nlinarith [mul_le_mul hlo hsq s1 l.2]

end CoreArithmeticNs2918

theorem core_arithmetic_le_lem_2694 : CoreArithmeticNs2918 := by
  intro p _ _ W _ n l θ R t J η δ D L q _ c I u i v E hN hP hq norm_le_lem_540 hI hu hA core_arithmetic_eq_lem_15176 hE h_eq_hyp_6382
  have matrix_eq_zero_lem_168 : 16 ≤ J := by nlinarith [hN.artinGaloisDef_934.2.1, hN.artinGaloisDef_934.2.2]
  have hJ1 : (1 : ℝ) < J := by linarith
  have hi1 : (i : ℕ) + 1 ≤ n := i.2
  have h_diff_on_diff_hyp_36 := (c.coreArithmeticDef_324 i).1
  have h_eq_hyp_1020 := (c.coreArithmeticDef_324 i).2
  set g := (c.box i).g v with hg
  have h_eq_hyp_9790 : Renaming g.1 I := by
    refine ((c.box i).core_arithmetic_eq_lem_22754 v).mono ?_
    rw [h_diff_on_diff_hyp_36, h_eq_hyp_1020]
    exact Finset.insert_subset_iff.2 ⟨hI i i.2.le, Finset.singleton_subset_iff.2 (hI (i + 1) hi1)⟩
  have hfix : ∀ a : Fin n, a ≠ i → convex_measure_eq_lem_1760 g (c.X a) = c.X a := by
    intro a ha
    by_cases ha' : (a : ℕ) = i + 1
    · have := (c.box i).mvpolyPolyDef_312 v
      rw [h_eq_hyp_1020] at this
      rcases a with ⟨a, matrix_linear_eq_lem_2406⟩
      simp only at ha'
      subst ha'
      exact this
    · refine Renaming.combinatorics_graph_eq_of_disjoint_lem_20 ((c.box i).core_arithmetic_eq_lem_22754 v) ?_ (zmod_le_lem_72 _ _)
      rw [h_diff_on_diff_hyp_36, h_eq_hyp_1020, Finset.disjoint_singleton_right]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨CoreArithmeticNs2918.core_arithmetic_ne_lem_154 c hJ1 hq norm_le_lem_540 (fun e => ha (Fin.ext e)) a.2.le i.2.le,
        CoreArithmeticNs2918.core_arithmetic_ne_lem_154 c hJ1 hq norm_le_lem_540 ha' a.2.le hi1⟩
  have h_le_hyp_11190 : convex_measure_eq_lem_1760 g (c.X i) = mvpolyPolyDef_12 (c.X i) fun ω => (v : ℤ) * core_arithmetic_iff_lem_206 (c.X (i + 1)) ω := by
    have := (c.box i).mvpolyPolyDef_502 v
    rw [h_diff_on_diff_hyp_36, h_eq_hyp_1020] at this
    exact this
  have h_step_hyp_62514 : ∀ a : ℕ, a ≤ n → IsConvexMeasureEqPred184 (c.X a) (IsPrimeLePred116 I) := fun a ha =>
    ConvexMeasureNs182.combinatorics_graph_eq_lem_6060 ((zmod_le_lem_72 _ _).mono
      (Finset.coe_subset.2 (Finset.singleton_subset_iff.2 (hI a ha))))
  have hXs : ∀ {k : ℕ} (f : Fin k → ℕ), (∀ a, f a ≤ n) →
      IsConvexMeasureEqPred184 (fun ω a => matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X (f a))) ω) (IsPrimeLePred116 I) := fun f hf ω ω' e =>
    funext fun a => by
      show ((core_arithmetic_iff_lem_206 (c.X (f a)) ω : ℤ) : ZMod (p ^ n)) = ((core_arithmetic_iff_lem_206 (c.X (f a)) ω' : ℤ) : ZMod (p ^ n))
      rw [core_arithmetic_iff_lem_206, core_arithmetic_iff_lem_206, h_step_hyp_62514 _ (hf a) ω ω' e]
  have hB : MatrixLinearNs1134 (zmodZmodDef_258 E i v) := CoreArithmeticNs2918.core_arithmetic_prop_of_zmod_lem hE i v
  have hBI : Indep (zmodZmodDef_258 E i v) (IsPrimeLePred116 I) :=
    ConvexMeasureNs506.convex_measure_eq_lem_6492 h_eq_hyp_6382 fun ω ω' e => by unfold zmodZmodDef_258; rw [e]
  have h_step_hyp_51326 : IsConvexMeasureEqPred184 (IsPrimeLePred116 I) (convex_measure_eq_lem_1760 g⁻¹ (IsPrimeLePred116 I)) := by
    have d : IsConvexMeasureEqPred184 (convex_measure_eq_lem_1760 g (IsPrimeLePred116 I)) (IsPrimeLePred116 I) :=
      ConvexMeasureNs182.combinatorics_graph_eq_lem_6060 (CombinatoricsGraphNs104.convex_measure_prop_lem_880 h_eq_hyp_9790 fun ω ω' e =>
        funext fun m => e m (Finset.mem_coe.2 m.2))
    simpa only [convex_measure_exists_lem_26] using CoreArithmeticNs3634.core_arithmetic_exists_lem_398 d g⁻¹
  have hF : MatrixLinearNs1134 (convex_measure_eq_lem_1760 g⁻¹ (zmodZmodDef_258 E i v)) := hB.convex_measure_eq_lem_1760 g⁻¹
  have hFI : Indep (convex_measure_eq_lem_1760 g⁻¹ (zmodZmodDef_258 E i v)) (IsPrimeLePred116 I) := ConvexMeasureNs506.convex_measure_eq_lem_5114 (hBI.convex_measure_eq_lem_1760 g⁻¹) h_step_hyp_51326
  set F' : towerBound → Fin n → ZMod (p ^ n) := fun ω a =>
      convex_measure_eq_lem_1760 g⁻¹ (zmodZmodDef_258 E i v) ω a + matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (c.X a)) ω with h_step_hyp_31882
  have hF' : MatrixLinearNs1134 F' := (ConvexMeasureNs506.shift hF hFI (hXs Fin.val fun a => a.2.le)).1
  have key := hA _ hF hFI
  rw [← _root_.dist_smul g, convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, CoreArithmeticNs2918.core_arithmetic_eq_of_zmod_lem_48 L hP hF' g,
      CoreArithmeticNs2918.core_arithmetic_eq_of_zmod_lem_48 L hP hF g,
    convex_measure_eq_lem_6624] at key
  have hC : ∀ ω a, convex_measure_eq_lem_1760 g F' ω a = zmodZmodDef_258 E i v ω a + matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 g (c.X a))) ω := fun ω a => by
    rw [← congrFun (congrFun (convex_measure_eq_lem_6624 g (zmodZmodDef_258 E i v)) ω) a]
    rfl
  have hAU : MatrixLinearNs1134 (zmodZmodDef_258 (fun ω a => E ω a + matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (c.X a)) ω) i v) :=
    CoreArithmeticNs2918.core_arithmetic_prop_of_zmod_lem (ConvexMeasureNs506.shift hE h_eq_hyp_6382
        (hXs Fin.val fun a => Nat.lt_succ_iff.1 a.2)).1 i v
  have hAC : ∀ a, a ≠ i → (fun ω => zmodZmodDef_258 (fun ω a => E ω a + matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (c.X a)) ω) i v ω a) =
      fun ω => convex_measure_eq_lem_1760 g F' ω a := fun a ha => funext fun ω => by
    rw [hC, hfix a ha]
    simp [zmodZmodDef_258, ha]
  have coeff_ne_zero_of_val_lem : c.name i ≠ c.name (i + 1) := CoreArithmeticNs2918.core_arithmetic_ne_lem_154 c hJ1 hq norm_le_lem_540 (by omega) i.2.le hi1
  have hind : Indep (c.X i) fun ω => (v : ℤ) * core_arithmetic_iff_lem_206 (c.X (i + 1)) ω :=
    ConvexMeasureNs506.convex_measure_eq_lem_5114 (ConvexMeasureNs72.combinatorics_graph_le_lem_1764 coeff_ne_zero_of_val_lem) fun ω ω' e => by simp only [core_arithmetic_iff_lem_206, e]
  have h_eq_hyp_636 := convex_measure_ne_lem_50 (ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 (norm_le_lem_540 i) _) hind (m := v * q (i + 1)) fun ω => by
    have hlt := ZMod.val_lt (c.X (i + 1) ω)
    simp only [core_arithmetic_iff_lem_206]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    gcongr
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ ω, zmodZmodDef_258 (fun ω a => E ω a + matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (c.X a)) ω) i v ω i ≠ convex_measure_eq_lem_1760 g F' ω i →
      core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 (c.X i) fun ω => (v : ℤ) * core_arithmetic_iff_lem_206 (c.X (i + 1)) ω) ω ≠ core_arithmetic_iff_lem_206 (c.X i) ω + (v : ℤ) * core_arithmetic_iff_lem_206
               (c.X (i + 1)) ω := by
    intro ω coeff_ne_zero_of_val_lem heq
    apply coeff_ne_zero_of_val_lem
    rw [hC, h_le_hyp_11190]
    have e1 : core_arithmetic_iff_lem_206 (c.X (i.castSucc : ℕ)) ω = core_arithmetic_iff_lem_206 (c.X i) ω := rfl
    have e2 : core_arithmetic_iff_lem_206 (c.X (i.succ : ℕ)) ω = core_arithmetic_iff_lem_206 (c.X (i + 1)) ω := rfl
    simp only [zmodZmodDef_258, matrixLinearDef_666, heq]
    push_cast
    rw [e1, e2]
    ring
  have bound : ((v : ℝ) * q (i + 1)) / q i ≤ 2 * J⁻¹ ^ 3 := by
    have h_ideal_mem_hyp_54 : (0 : ℝ) < q i := by
      have := norm_le_lem_540 i
      exact_mod_cast (by omega : 0 < q i)
    have polynomial_rings_eq_lem_774 := hq i i.2
    have h_lt_hyp_1466 : 0 < J := by linarith
    have matrix_linear_eq_zero_lem_1390 : 0 ≤ J⁻¹ := inv_nonneg.2 h_lt_hyp_1466.le
    have h_le_hyp_11778 : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ1.le
    have h5 : J⁻¹ ^ 5 ≤ 2 * J⁻¹ ^ 3 := by
      have := pow_le_pow_of_le_one matrix_linear_eq_zero_lem_1390 h_le_hyp_11778 (by norm_num : 3 ≤ 5)
      have := pow_nonneg matrix_linear_eq_zero_lem_1390 3
      linarith
    have e : J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) = q (i + 1) * J ^ 40 := by
      field_simp
    rw [div_le_iff₀ h_ideal_mem_hyp_54]
    calc (v : ℝ) * q (i + 1) ≤ q (i + 1) * J ^ 40 := by
          rw [mul_comm]
          gcongr
      _ = J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) := e.symm
      _ ≤ J⁻¹ ^ 5 * q i := by gcongr
      _ ≤ 2 * J⁻¹ ^ 3 * q i := by gcongr
  have hτ := (ConvexMeasureNs506.convex_measure_iff_lem_124 matrix_linear_eq_of_mvpoly_poly_lem_12).trans (h_eq_hyp_636.trans bound)
  refine (dist_triangle _ (IsConvexMeasureLePred18 L n (convex_measure_eq_lem_1760 g F') ⊞₂ g • u) _).trans ?_
  rw [add_comm δ]
  refine add_le_add ((convex_measure_le_lem_2110 _ _ _).trans ((CoreArithmeticNs2918.sum_le_lem_600 _ _ _).trans ?_)) key
  rw [Finset.sum_eq_single i (fun a _ ha => by rw [hAC a ha, dist_self]) (by simp)]
  exact CoreArithmeticNs2918.core_arithmetic_le_of_zmod_lem L hP hN (Nat.sub_le _ _) (CoreArithmeticNs2918.core_arithmetic_eq_of_zmod_lem_212 hAU i)
    (CoreArithmeticNs2918.core_arithmetic_eq_of_zmod_lem_212 (hF'.convex_measure_eq_lem_1760 g) i) hτ

end Arithmetic2.E.CoreArithmeticNs4020

end

end
