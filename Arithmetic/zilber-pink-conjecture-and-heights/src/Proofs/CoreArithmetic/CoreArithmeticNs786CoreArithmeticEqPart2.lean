module
public import Proofs.MatrixLinear.CoreArithmeticNs786CardEq12Part2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart13

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs786
open CoreArithmeticNs170 CoreArithmeticNs170.Sub
universe u
variable {R : Type} [CommRing R] {M : CoreArithmeticNs3730.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem core_arithmetic_eq_lem_8502 {f g : ℕ → ℝ≥0∞} (hf : Antitone f) (hg : Antitone g) (q : ℕ)
    (h : ∀ n, q ≤ n → f n = g n) : ⨅ n, f n = ⨅ n, g n := by
  rw [← hf.iInf_nat_add q, ← hg.iInf_nat_add q]
  exact iInf_congr fun n => h _ (Nat.le_add_left q n)

variable (M) in
def mvpolyPolySuppDef (A B : ℕ → M.toCoreArithmeticNs170.Sub ι) : ℝ≥0∞ := ⨆ q, ⨅ q', M.rel (A q') (B q)

variable {A B C : ℕ → M.toCoreArithmeticNs170.Sub ι}

theorem core_arithmetic_eq_zero_lem_292 (h : ∀ q, ∃ q', A q' ≤ B q) : mvpolyPolySuppDef M A B = 0 :=
  nonpos_iff_eq_zero.1 (iSup_le fun q => let ⟨q', hq⟩ := h q; (iInf_le _ q').trans (M.convex_measure_eq_zero_lem_766 hq).le)

theorem convex_measure_eq_lem_5342 {A' B' : ℕ → M.toCoreArithmeticNs170.Sub κ} (hA : Antitone A) (hA' : Antitone A')
    (h : ∀ q q', q ≤ q' → M.rel (A q') (B q) = M.rel (A' q') (B' q)) : mvpolyPolySuppDef M A B = mvpolyPolySuppDef M A' B' :=
  iSup_congr fun q => core_arithmetic_eq_lem_8502 (fun _ _ h => M.convex_measure_le_lem_2076 (hA h) _)
    (fun _ _ h => M.convex_measure_le_lem_2076 (hA' h) _) q (h q)

theorem core_arithmetic_le_lem_3232 (A B C : ℕ → M.toCoreArithmeticNs170.Sub ι) : mvpolyPolySuppDef M A C ≤ mvpolyPolySuppDef M A B + mvpolyPolySuppDef M B C := by
  refine iSup_le fun q => ?_
  calc ⨅ n, M.rel (A n) (C q) ≤ ⨅ q', (mvpolyPolySuppDef M A B + M.rel (B q') (C q)) := le_iInf fun q' =>
        (iInf_mono fun n => M.convex_measure_le_lem_2974 _ (B q') _).trans <| ENNReal.iInf_add.ge.trans <|
          add_le_add (le_iSup (fun q => ⨅ n, M.rel (A n) (B q)) q') le_rfl
    _ = mvpolyPolySuppDef M A B + ⨅ q', M.rel (B q') (C q) := ENNReal.add_iInf.symm
    _ ≤ _ := by gcongr; exact le_iSup (fun q => ⨅ q', M.rel (B q') (C q)) q

theorem core_arithmetic_eq_lem_25094 (hA : Antitone A) (hB : Antitone B) (hC : Antitone C) (hCB : ∀ q, C q ≤ B q)
    (hBA : ∀ q, B q ≤ A q) : mvpolyPolySuppDef M A C = mvpolyPolySuppDef M A B + mvpolyPolySuppDef M B C := by
  refine le_antisymm (core_arithmetic_le_lem_3232 A B C) ?_
  unfold mvpolyPolySuppDef
  refine (ENNReal.iSup_add_iSup_of_monotone
    (fun _ _ h => iInf_mono fun n => M.convex_measure_le_lem_3936 (A n) (hB h))
    (fun _ _ h => iInf_mono fun n => M.convex_measure_le_lem_3936 (B n) (hC h))).trans_le
    (iSup_mono fun q => le_iInf fun q' => ?_)
  have split : M.rel (A (max q q')) (C q) =
      M.rel (A (max q q')) (B q) + M.rel (A (max q q') ⊓ B q) (C q) := by
    rw [← M.prop_fld_2318 _ (C q), M.rel_add (inf_le_inf_left _ (hCB q)) inf_le_left, M.prop_fld_2318]
    congr 1
    exact M.matrix_linear_le_lem_34 (by
      rw [inf_eq_right.2 (inf_le_inf_left _ (hCB q)), inf_assoc, inf_eq_right.2 (hCB q)])
  refine le_trans ?_ (M.convex_measure_le_lem_2076 (hA (le_max_right q q')) _)
  rw [split]
  exact add_le_add (iInf_le _ _)
    ((iInf_le _ _).trans (M.convex_measure_le_lem_2076 (le_inf (hBA _) (hB (le_max_left q q'))) _))

variable {P : ℕ → M.toCoreArithmeticNs170.Sub Unit} (hP : Antitone P)

theorem core_arithmetic_eq_lem_2044 : ConvexMeasureStruct74 (matrix_linear_ne_zero_lem_22 hP) fun S T => mvpolyPolySuppDef M (tow hP S) (tow hP T) where
  convex_measure_eq_zero_lem_766 h := core_arithmetic_eq_zero_lem_292 fun q => ⟨q, matrix_linear_le_lem_1106 hP h q⟩
  prop_fld_2318 S T := by
    have hS := (matrix_linear_eq_lem_10684 hP S).anti
    rw [funext (matrix_linear_eq_lem_5462 hP S T)]
    exact convex_measure_eq_lem_5342 hS hS fun q q' h => M.matrix_linear_le_lem_34 (by rw [← inf_assoc, inf_eq_left.2 (hS h)])
  rel_add hCB hBA := core_arithmetic_eq_lem_25094 (matrix_linear_eq_lem_10684 hP _).anti (matrix_linear_eq_lem_10684 hP _).anti (matrix_linear_eq_lem_10684 hP _).anti
    (matrix_linear_le_lem_1106 hP hCB) (matrix_linear_le_lem_1106 hP hBA)
  rel_map t S T := by
    have hS := (matrix_linear_eq_lem_10684 hP S).anti
    have hT := (matrix_linear_eq_lem_10684 hP T).anti
    rw [funext (matrix_linear_eq_of_matrix_lem_1178 hP t S T), funext (matrix_linear_eq_of_matrix_lem_406 hP t T)]
    refine (convex_measure_eq_lem_5342 hS (fun _ _ h => sup_le_sup (CoreArithmeticNs170.Sub.matrix_le_lem_6 t (hS h)) (hT h))
      fun q q' h => ?_).symm
    rw [← M.rel_map, M.matrix_linear_eq_lem_12718, ← M.core_arithmetic_le_lem_3660 (hT h), sup_comm]

variable (M P) in
structure CoreArithmeticNs42 where
  N : CoreArithmeticNs3872.{u} R
  lim : ∀ {ι : Type} [Fintype ι], (ℕ → M.toCoreArithmeticNs170.Sub ι) → N.toCoreArithmeticNs170.Sub ι
  rel : ∀ {ι} [Fintype ι] {A B : ℕ → M.toCoreArithmeticNs170.Sub ι}, Antitone A → Antitone B →
    N.rel (lim A) (lim B) = mvpolyPolySuppDef M A fun q => B q ⊔ (P q).pow ι
  bot : ∀ ι [Fintype ι], lim (fun _ => (⊥ : M.toCoreArithmeticNs170.Sub ι)) = ⊥
  sup : ∀ {ι} [Fintype ι] {A B : ℕ → M.toCoreArithmeticNs170.Sub ι}, Antitone A → Antitone B →
    lim (fun q => A q ⊔ B q) = lim A ⊔ lim B
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A : ℕ → M.toCoreArithmeticNs170.Sub ι}, Antitone A →
    lim (fun q => (A q).map t) = (lim A).map t
  inf : ∀ {ι} [Fintype ι] {A B : ℕ → M.toCoreArithmeticNs170.Sub ι}, MatrixLinearNs1514 P A → MatrixLinearNs1514 P B →
    lim (fun q => A q ⊓ B q) = lim A ⊓ lim B
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B : ℕ → M.toCoreArithmeticNs170.Sub κ}, MatrixLinearNs1514 P B →
    lim (fun q => (B q).tensorLiouvilleDef_10 t) = (lim B).tensorLiouvilleDef_10 t

open Classical in
def mk' (A : ℕ → M.toCoreArithmeticNs170.Sub ι) : (matrix_linear_ne_zero_lem_22 hP).Sub ι := if h : Antitone A then mk hP A h else ⊥

theorem core_arithmetic_eq_lem_8772 (hA : Antitone A) : (mk' hP A).1 = IsSubmoduleMemPred4 P A := by
  simp only [mk', hA, dite_true]
  rfl

omit [Fintype κ] in
private theorem core_arithmetic_eq_lem_21518 {S : (matrix_linear_ne_zero_lem_22 hP).Sub ι} (hA : Antitone A) (h : IsSubmoduleMemPred4 P A = S.1) : mk' hP A = S :=
  Subtype.ext ((core_arithmetic_eq_lem_8772 hP hA).trans h)

include hP in
theorem core_arithmetic_exists_of_abs_lem : Nonempty (CoreArithmeticNs42 M P) := by
  obtain ⟨N, φ, hφ⟩ := (CoreArithmeticNs3730.convexMeasureDef_16 (matrix_linear_ne_zero_lem_22 hP) _ (core_arithmetic_eq_lem_2044 hP)).MatrixDetLinIndepStruct2
  refine ⟨⟨N, fun A => φ.app _ (mk' hP A), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro ι _ A B hA hB
    rw [hφ]
    show mvpolyPolySuppDef M (tow hP (mk' hP A)) (tow hP (mk' hP B)) = _
    rw [funext (matrix_linear_le_lem_634 hP (core_arithmetic_eq_lem_8772 hP hA).symm), funext (matrix_linear_le_lem_634 hP (core_arithmetic_eq_lem_8772 hP hB).symm)]
    refine convex_measure_eq_lem_5342 (matrix_linear_eq_lem_7570 hP hA).anti hA fun q q' h => ?_
    rw [sup_comm (A q'), M.core_arithmetic_le_lem_3660 ((CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 (hP h)).trans le_sup_right)]
  · intro ι _
    rw [core_arithmetic_eq_lem_21518 (S := ⊥) hP antitone_const (submodule_eq_zero_lem_12 P), BotHomClass.map_bot]
  · intro ι _ A B hA hB
    rw [core_arithmetic_eq_lem_21518 (S := mk' hP A ⊔ mk' hP B) hP (show Antitone fun q => A q ⊔ B q from hA.sup hB)
      (by rw [submodule_matrix_eq_lem_18, ← core_arithmetic_eq_lem_8772 hP hA, ← core_arithmetic_eq_lem_8772 hP hB]; rfl), SupHomClass.map_sup]
  · intro ι κ _ _ t A hA
    rw [core_arithmetic_eq_lem_21518 (S := (mk' hP A).map t) hP (fun _ _ h => CoreArithmeticNs170.Sub.matrix_le_lem_6 t (hA h))
      (by rw [matrix_linear_eq_of_matrix_lem_302, ← core_arithmetic_eq_lem_8772 hP hA]; rfl), φ.core_arithmetic_eq_lem_4674]
  · intro ι _ A B hA hB
    rw [core_arithmetic_eq_lem_21518 (S := mk' hP A ⊓ mk' hP B) hP (hA.convex_measure_prop_lem_8 hB).anti
      (by rw [matrix_linear_eq_lem_2606 hA hB, ← core_arithmetic_eq_lem_8772 hP hA.anti, ← core_arithmetic_eq_lem_8772 hP hB.anti]; rfl), InfHomClass.map_inf]
  · intro ι κ _ _ t B hB
    rw [core_arithmetic_eq_lem_21518 (S := (mk' hP B).tensorLiouvilleDef_10 t) hP (hB.tensorLiouvilleDef_10 t).anti
      (by rw [matrix_linear_eq_of_matrix_lem_30 t hB, ← core_arithmetic_eq_lem_8772 hP hB.anti]; rfl), φ.matrix_fld_26]

namespace CoreArithmeticNs42
variable (r : CoreArithmeticNs42 M P)

theorem core_arithmetic_prop_of_tendsto_lem (hA : Antitone A) (hB : Antitone B)
    (h : ∀ q, Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0)) : r.lim A ≤ r.lim B :=
  r.N.strict <| (r.rel hA hB).trans <|
    nonpos_iff_eq_zero.1 (iSup_le fun q => ge_of_tendsto' (h q) fun q' => iInf_le _ q')

theorem tendsto_eq_lem_154 (hA : Antitone A) (hB : Antitone B) (h : r.lim A ≤ r.lim B) (q : ℕ) :
    Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0) := by
  rw [← ENNReal.iSup_eq_zero.1 ((r.rel hA hB).symm.trans (r.N.convex_measure_eq_zero_lem_766 h)) q]
  exact tendsto_atTop_iInf fun _ _ h => M.convex_measure_le_lem_2076 (hA h) _

theorem core_arithmetic_le_lem_28 (hA : Antitone A) (hB : Antitone B) (h : ∀ q, ∃ q', A q' ≤ B q ⊔ (P q).pow ι) :
    r.lim A ≤ r.lim B := r.N.strict ((r.rel hA hB).trans (core_arithmetic_eq_zero_lem_292 h))

theorem mono (hA : Antitone A) (hB : Antitone B) (h : ∀ q, A q ≤ B q) : r.lim A ≤ r.lim B :=
  r.core_arithmetic_le_lem_28 hA hB fun q => ⟨q, (h q).trans le_sup_left⟩

theorem core_arithmetic_eq_lem_8302 (hA : Antitone A) (hB : Antitone B) (n : ℕ) (h : ∀ q, n ≤ q → A q = B q) :
    r.lim A = r.lim B :=
  le_antisymm (r.core_arithmetic_le_lem_28 hA hB fun q => ⟨max n q, ((h _ (le_max_left n q)).le.trans
      (hB (le_max_right n q))).trans le_sup_left⟩)
    (r.core_arithmetic_le_lem_28 hB hA fun q => ⟨max n q, ((h _ (le_max_left n q)).ge.trans
      (hA (le_max_right n q))).trans le_sup_left⟩)

include hP in
theorem core_arithmetic_eq_lem_23708 (hA : Antitone A) : r.lim (fun q => A q ⊔ (P q).pow ι) = r.lim A :=
  le_antisymm (r.core_arithmetic_le_lem_28 (matrix_linear_eq_lem_7570 hP hA).anti hA fun q => ⟨q, le_rfl⟩)
    (r.mono hA (matrix_linear_eq_lem_7570 hP hA).anti fun _ => le_sup_left)
end CoreArithmeticNs42

end PlacedTensorLiouville.CoreArithmeticNs786
