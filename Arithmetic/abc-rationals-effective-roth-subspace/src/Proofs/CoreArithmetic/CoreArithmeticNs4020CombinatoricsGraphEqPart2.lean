import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290
import Proofs.ConvexMeasure.MatrixLinearNs370ModelMvpolyPolyEq

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

namespace CoreArithmeticNs3904

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n : ℕ}

def combinatorics_graph_eq_of_finrank_lem {N : ℕ} (E : towerBound → Fin (n + 1) → ZMod N) (T : Finset (Fin (n + 1))) : towerBound → T → ZMod N :=
  fun ω b => E ω b

theorem core_arithmetic_eq_of_zmod_lem_44 {N : ℕ} [NeZero N] {Δ : Type} {E : towerBound → Fin (n + 1) → ZMod N} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E)
    (h_step_hyp_30520 : Indep E Z) {T : Finset (Fin (n + 1))} {b : Fin (n + 1)} (hb : b ∉ T) :
    Indep (fun ω => E ω b) (mvpoly_poly_eq_lem_28 (combinatorics_graph_eq_of_finrank_lem E T) Z) :=
  convex_measure_ne_lem_56 (MatrixLinearNs1134.convex_measure_eq_lem_4506 (E := fun α ω => E ω α) hE (i := fun t : T => t.1) fun t h => hb (h ▸ t.2))
    (h_step_hyp_30520.mono (fun _ _ e => congrArg (fun f : Fin (n + 1) → ZMod N => (f b, fun t : T => f t)) e) fun _ _ e => e)

theorem core_arithmetic_prop_of_zmod_lem {N : ℕ} [NeZero N] {E : towerBound → Fin (n + 1) → ZMod N} (hE : MatrixLinearNs1134 E) (i : Fin n) (v : ℤ) :
    MatrixLinearNs1134 (zmodZmodDef_258 E i v) := by
  let f : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e e' => by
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

theorem core_arithmetic_prop_of_zmod_lem_86 (L : WittSubspaceNs138 D η l) (coreArithmeticDef_1500 : MatrixLinearNs370.ConvexMeasureNs1122 p η l) {j : ℕ} (hj : j ≤ n) {E : towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 E) : ConvexMeasureConeNs14 (zmodDef_76 η l • (L.G j).up n E) ∧ ConvexMeasureConeNs2 E (zmodDef_76 η l • (L.G j).up n E) :=
  have h := ((L.good j).zmod_lt_lem_36 coreArithmeticDef_1500 hj).1
  ⟨(h.coreArithmeticDef_824 E hE).smul _, convex_measure_eq_lem_7566 (h.eqv.polynomial_rings_exists_lem hE) _⟩

theorem core_arithmetic_eq_of_inj_zmod_lem_2 (h_step_hyp_45632 : IsPrimeMemPred20) (h_step_hyp_34808 : IsPrimeInjZmodLePred) (L : WittSubspaceNs138 D η l) {k : ℕ} {c : Fin k → ℤ}
    {E : towerBound → Fin (n + 1) → ZMod (p ^ n)} {Δ : Type} {Z : towerBound → Δ} {y : Fin k → W.M.F} (J : Fin n → W.M.F)
    (matrix_eq_zero_lem_168 : ∀ a, J a = zmodDef_76 η l • (L.G (n - a)).up n fun ω => E ω a.castSucc) (coreArithmeticDef_1500 : MatrixLinearNs370.ConvexMeasureNs1122 p η l)
    (hc : Function.Injective fun a => (c a : ZMod p)) (hE : MatrixLinearNs1134 E) (h_step_hyp_30520 : Indep E Z) (hy : ∀ v, ConvexMeasureConeNs2 Z (y v))
    (T : Finset (Fin n)) : IsConvexMeasureExistsPred82 p c (fun v => core_arithmetic_prop_lem_1546 T J ⊞₂ y v) 0 = (k : ℝ≥0) • core_arithmetic_prop_lem_1546 T J ⊞₂ IsConvexMeasureExistsPred82 p c y 0 := by
  have hunif : ∀ b : Fin (n + 1), MatrixLinearNs1134 fun ω => E ω b := fun b => MatrixLinearNs1134.mvpoly_poly_eq_lem (E := fun α ω => E ω α) hE b
  have h_step_hyp_51740 : ∀ a, ConvexMeasureConeNs14 (J a) ∧ ConvexMeasureConeNs2 (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [matrix_eq_zero_lem_168]; exact core_arithmetic_prop_of_zmod_lem_86 L coreArithmeticDef_1500 (Nat.sub_le n a) (hunif _)
  have hind : CombinatoricsGraphNs454 fun a (ω : towerBound) => E ω (Fin.castSucc a) :=
    (convex_measure_iff_lem_316.1 (MatrixLinearNs1134.tensor_liouville_eq_of_matrix_lem (E := fun α ω => E ω α) hE (Fin.castSucc_injective n))).2
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by rw [map_intCast, map_intCast]; exact h))
  induction T using Finset.induction_on with
  | empty => simp [core_arithmetic_prop_lem_1546]
  | insert a T ha ih =>
    have hi : Indep (fun ω => E ω a.castSucc) (mvpoly_poly_eq_lem_28 (combinatorics_graph_eq_of_finrank_lem E (T.image Fin.castSucc)) Z) :=
      core_arithmetic_eq_of_zmod_lem_44 hE h_step_hyp_30520 (by simpa [Fin.castSucc_inj] using ha)
    have hT : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (combinatorics_graph_eq_of_finrank_lem E (T.image Fin.castSucc)) Z) (core_arithmetic_prop_lem_1546 T J) := (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun b hb =>
      (h_step_hyp_51740 b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1 ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
    have hy' : ∀ v, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (combinatorics_graph_eq_of_finrank_lem E (T.image Fin.castSucc)) Z) (y v) := fun v =>
      (hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2
    have hH : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (combinatorics_graph_eq_of_finrank_lem E (T.image Fin.castSucc)) Z) (IsConvexMeasureExistsPred82 p c y 0) := convex_measure_prop_of_inj_zmod_lem hc' hy' 0
    rw [h_step_hyp_45632 hind (fun b => h_step_hyp_51740 b) (Finset.mem_insert_self a T), Finset.erase_insert ha]
    simp only [fun v => (convex_measure_eq_lem_3186 hi (h_step_hyp_51740 a).1 (h_step_hyp_51740 a).2 hT (hy' v)).2.symm]
    rw [matrix_eq_zero_lem_168 a, h_step_hyp_34808 L coreArithmeticDef_1500 (Nat.sub_le n a) hc (hunif _) hi (fun v => convex_measure_eq_lem_178 hT (hy' v)) _ 0, ih, convex_measure_eq_lem_5054,
      mul_smul, ← matrix_eq_zero_lem_168 a]
    exact (convex_measure_eq_lem_3186 hi ((h_step_hyp_51740 a).1.smul k) (convex_measure_eq_lem_7566 (h_step_hyp_51740 a).2 k) (convex_measure_eq_lem_7566 hT k) hH).2

end CoreArithmeticNs3904

open CoreArithmeticNs3904 in
theorem core_arithmetic_eq_lem_1512 (h_step_hyp_45632 : IsPrimeMemPred20) (h_step_hyp_34808 : IsPrimeInjZmodLePred) (h_step_hyp_35266 : IsPrimeInjZmodLePred2) : CoreArithmeticNs3904 := by
  intro p _ _ W _ n k l t η Δ D L c E Z y i coreArithmeticDef_1500 ht hη hk hlk hc hE h_step_hyp_30520 hy
  have hunif : ∀ b : Fin (n + 1), MatrixLinearNs1134 fun ω => E ω b := fun b => MatrixLinearNs1134.mvpoly_poly_eq_lem (E := fun α ω => E ω α) hE b
  have core_arithmetic_prop_lem_2620 := i.isLt
  obtain ⟨O, hO⟩ : ∃ O : Finset (Fin n), ∀ a, a ∈ O ↔ a ≠ i ∧ (a : ℕ) ≠ i + 1 :=
    ⟨Finset.univ.filter fun a => a ≠ i ∧ (a : ℕ) ≠ i + 1, fun a => by simp⟩
  have hsucc : i.succ ∉ O.image Fin.castSucc := by
    simp only [Finset.mem_image, hO, not_exists, not_and]
    intro a ha e
    exact ha.2 (by simpa [Fin.ext_iff] using e)
  have hcast : i.castSucc ∉ insert i.succ (O.image Fin.castSucc) := by
    simp only [Finset.mem_insert, Finset.mem_image, hO, not_or, not_exists, not_and]
    exact ⟨(Fin.castSucc_lt_succ : i.castSucc < i.succ).ne, fun a ha e => ha.1 (Fin.castSucc_injective n e)⟩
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
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J : Fin n → W.M.F, ∀ a, J a = zmodDef_76 η l • (L.G (n - a)).up n fun ω => E ω a.castSucc :=
    ⟨_, fun _ => rfl⟩
  have h_step_hyp_51740 : ∀ a, ConvexMeasureConeNs14 (J a) ∧ ConvexMeasureConeNs2 (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [matrix_eq_zero_lem_168]; exact core_arithmetic_prop_of_zmod_lem_86 L coreArithmeticDef_1500 (Nat.sub_le n a) (hunif _)
  have h_step_hyp_37550 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (combinatorics_graph_eq_of_finrank_lem E (O.image Fin.castSucc)) Z) (core_arithmetic_prop_lem_1546 O J) := (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun b hb =>
    (h_step_hyp_51740 b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1 ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
  have hln : ∀ v : ℤ, (fun ω => zmodZmodDef_258 E i v ω i) = mvpolyPolyDef_42 (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v :=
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
    obtain ⟨IsAbsExistsPred380, h_lt_hyp_794⟩ : ∃ IsAbsExistsPred380 : Fin n → W.M.F, IsAbsExistsPred380 = fun a : Fin n => zmodDef_76 η l • (L.G (n - a)).up n fun ω => zmodZmodDef_258 E i v ω a :=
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
  have h_eq_hyp_322 : ∀ (v : ℤ) (w : W.M.F), ConvexMeasureConeNs2 Z w → IsConvexMeasureLePred18 L n (zmodZmodDef_258 E i v) ⊞₂ w = x v ⊞₂ (core_arithmetic_prop_lem_1546 O J ⊞₂ w) :=
    fun v w hw => by
      rw [(hsplit v).2]
      exact (convex_measure_eq_lem_3186 hind (hsplit v).1 (h_step_hyp_59894 v) h_step_hyp_37550 (hw.mono fun _ _ e => (Prod.ext_iff.1 e).2)).2.symm
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by rw [map_intCast, map_intCast]; exact h))
  have hH : ConvexMeasureConeNs2 Z (IsConvexMeasureExistsPred82 p c y 0) := convex_measure_prop_of_inj_zmod_lem hc' hy 0
  have h_step_hyp_43908 : ∀ v, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (combinatorics_graph_eq_of_finrank_lem E (O.image Fin.castSucc)) Z) (core_arithmetic_prop_lem_1546 O J ⊞₂ y v) := fun v =>
    convex_measure_eq_lem_178 h_step_hyp_37550 ((hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2)
  have h_step_hyp_18170 := h_step_hyp_35266 L coreArithmeticDef_1500 (by omega) hk hc mvpoly_poly_ideal_exists_lem_42 hind h_step_hyp_43908 hx 0
  have core_arithmetic_exists_lem_758 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [show (fun v => IsConvexMeasureLePred18 L n (zmodZmodDef_258 E i (c v)) ⊞₂ y v) = fun v => x (c v) ⊞₂ (core_arithmetic_prop_lem_1546 O J ⊞₂ y v) from
      funext fun v => h_eq_hyp_322 _ _ (hy v), h_step_hyp_18170.1, core_arithmetic_eq_of_inj_zmod_lem_2 h_step_hyp_45632 h_step_hyp_34808 L J matrix_eq_zero_lem_168 coreArithmeticDef_1500 hc hE h_step_hyp_30520 hy O,
    h_eq_hyp_322 0 _ (convex_measure_eq_lem_7566 hH _), convex_measure_eq_lem_5054, convex_measure_eq_lem_5054, smul_smul, inv_mul_cancel₀ core_arithmetic_exists_lem_758, one_smul]
  refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
  rw [dist_self, add_zero,
    show x 0 = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • x 0 by rw [smul_smul, inv_mul_cancel₀ core_arithmetic_exists_lem_758, one_smul], tensor_liouville_eq_lem_858,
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
