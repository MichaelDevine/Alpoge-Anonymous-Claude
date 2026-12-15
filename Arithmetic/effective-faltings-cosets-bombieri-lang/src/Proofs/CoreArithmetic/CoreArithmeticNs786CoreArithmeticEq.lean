module

public import Proofs.MatrixLinear.CoreArithmeticNs786CardEq12
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart3

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs786
open CoreArithmeticNs170 CoreArithmeticNs170.Sub
universe u
variable {R : Type} [CommRing R] {M : CoreArithmeticNs3730.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem core_arithmetic_eq_lem_8502 {f g : ℕ → ℝ≥0∞} (hf : Antitone f) (hg : Antitone g) (q : ℕ)
    (h : ∀ n, q ≤ n → f n = g n) : ⨅ n, f n = ⨅ n, g n :=
  le_antisymm (le_iInf fun n => iInf_le_of_le (max q n) ((h _ (le_max_left q n)).le.trans (hg (le_max_right q n))))
    (le_iInf fun n => iInf_le_of_le (max q n) ((h _ (le_max_left q n)).ge.trans (hf (le_max_right q n))))

variable (M) in
def mvpolyPolySuppDef (A B : ℕ → M.toCoreArithmeticNs170.Sub ι) : ℝ≥0∞ := ⨆ q, ⨅ q', M.rel (A q') (B q)

variable {A B C : ℕ → M.toCoreArithmeticNs170.Sub ι}

theorem core_arithmetic_eq_zero_lem_292 (h : ∀ q, ∃ q', A q' ≤ B q) : mvpolyPolySuppDef M A B = 0 :=
  le_zero_iff.1 (iSup_le fun q => (h q).elim fun q' hq => iInf_le_of_le q' (M.convex_measure_eq_zero_lem_766 hq).le)

theorem convex_measure_eq_lem_5342 {A' B' : ℕ → M.toCoreArithmeticNs170.Sub κ} (hA : Antitone A) (hA' : Antitone A')
    (h : ∀ q q', q ≤ q' → M.rel (A q') (B q) = M.rel (A' q') (B' q)) : mvpolyPolySuppDef M A B = mvpolyPolySuppDef M A' B' :=
  iSup_congr fun q => core_arithmetic_eq_lem_8502 (fun _ _ h => M.convex_measure_le_lem_2076 (hA h) _)
    (fun _ _ h => M.convex_measure_le_lem_2076 (hA' h) _) q (h q)

theorem core_arithmetic_le_lem_3232 (A B C : ℕ → M.toCoreArithmeticNs170.Sub ι) : mvpolyPolySuppDef M A C ≤ mvpolyPolySuppDef M A B + mvpolyPolySuppDef M B C := by
  refine iSup_le fun q => ?_
  refine le_trans ?_ (add_le_add le_rfl (le_iSup (fun q => ⨅ q', M.rel (B q') (C q)) q))
  rw [ENNReal.add_iInf]
  refine le_iInf fun q' => ?_
  refine le_trans ?_ (add_le_add (le_iSup (fun q => ⨅ q', M.rel (A q') (B q)) q') le_rfl)
  rw [ENNReal.iInf_add]
  exact le_iInf fun q'' => iInf_le_of_le q'' (M.convex_measure_le_lem_2974 _ _ _)

theorem core_arithmetic_eq_lem_25094 (hA : Antitone A) (hB : Antitone B) (hC : Antitone C) (hCB : ∀ q, C q ≤ B q)
    (hBA : ∀ q, B q ≤ A q) : mvpolyPolySuppDef M A C = mvpolyPolySuppDef M A B + mvpolyPolySuppDef M B C := by
  refine le_antisymm (core_arithmetic_le_lem_3232 A B C) ?_
  refine (ENNReal.iSup_add_iSup_of_monotone (f := fun q => ⨅ q', M.rel (A q') (B q))
    (g := fun q => ⨅ q', M.rel (B q') (C q)) (fun _ _ h => iInf_mono fun _ => M.convex_measure_le_lem_3936 _ (hB h))
    fun _ _ h => iInf_mono fun _ => M.convex_measure_le_lem_3936 _ (hC h)).trans_le ?_
  refine iSup_mono fun q => le_iInf fun n => ?_
  have hq : q ≤ max q n := le_max_left q n
  refine (add_le_add (iInf_le _ (max q n)) (iInf_le _ (max q n))).trans
    (le_trans ?_ (M.convex_measure_le_lem_2076 (hA (le_max_right q n)) _))
  rw [← M.matrix_linear_eq_lem_12718 (A _) (C q),
    M.rel_add (le_inf le_sup_right (hCB q) : C q ≤ (A (max q n) ⊔ C q) ⊓ B q) inf_le_left, M.prop_fld_2318]
  exact add_le_add (M.convex_measure_le_lem_2076 le_sup_left _)
    (M.convex_measure_le_lem_2076 (le_inf ((hBA _).trans le_sup_left) (hB hq)) _)

variable {P : ℕ → M.toCoreArithmeticNs170.Sub Unit} (hP : Antitone P)

theorem core_arithmetic_eq_lem_2044 : ConvexMeasureStruct74 (matrix_linear_ne_zero_lem_22 hP) fun S T => mvpolyPolySuppDef M (tow hP S) (tow hP T) where
  convex_measure_eq_zero_lem_766 h := core_arithmetic_eq_zero_lem_292 fun q => ⟨q, matrix_linear_le_lem_1106 hP h q⟩
  prop_fld_2318 S T := convex_measure_eq_lem_5342 (matrix_linear_eq_lem_10684 hP S).anti (matrix_linear_eq_lem_10684 hP S).anti fun q q' h => by
    rw [matrix_linear_eq_lem_5462]
    exact M.matrix_linear_le_lem_34 (by rw [← inf_assoc, inf_eq_left.2 ((matrix_linear_eq_lem_10684 hP S).anti h)])
  rel_add {_ _ S T U} h h' := core_arithmetic_eq_lem_25094 (matrix_linear_eq_lem_10684 hP S).anti (matrix_linear_eq_lem_10684 hP T).anti (matrix_linear_eq_lem_10684 hP U).anti
    (matrix_linear_le_lem_1106 hP h) (matrix_linear_le_lem_1106 hP h')
  rel_map t S T := convex_measure_eq_lem_5342 (matrix_linear_eq_lem_10684 hP _).anti (matrix_linear_eq_lem_10684 hP S).anti fun q q' h => by
    rw [matrix_linear_eq_of_matrix_lem_1178, matrix_linear_eq_of_matrix_lem_406, sup_comm, M.core_arithmetic_le_lem_3660 ((matrix_linear_eq_lem_10684 hP T).anti h), M.matrix_linear_eq_of_matrix_lem_10]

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

theorem core_arithmetic_eq_lem_8772 (hA : Antitone A) : (mk' hP A).1 = IsSubmoduleMemPred4 P A := by rw [mk', dite_eq_left hA]; rfl

include hP in
theorem core_arithmetic_exists_of_abs_lem : Nonempty (CoreArithmeticNs42 M P) := by
  obtain ⟨N, φ, hφ⟩ := (CoreArithmeticNs3730.convexMeasureDef_16 _ _ (core_arithmetic_eq_lem_2044 hP)).MatrixDetLinIndepStruct2
  refine ⟨{ N := N, lim := fun A => φ.app _ (mk' hP A), rel := ?_, bot := ?_, sup := ?_, map := ?_, inf := ?_,
            comap := ?_ }⟩
  · intro ι _ A B hA hB
    refine (hφ ι _ _).trans (convex_measure_eq_lem_5342 (matrix_linear_eq_lem_10684 hP _).anti hA fun q q' h => ?_)
    rw [matrix_linear_le_lem_634 hP (core_arithmetic_eq_lem_8772 hP hA).symm, matrix_linear_le_lem_634 hP (core_arithmetic_eq_lem_8772 hP hB).symm, sup_comm,
      M.core_arithmetic_le_lem_3660 ((matrix_linear_le_lem_1692 (hP h)).trans le_sup_right)]
  · intro ι _
    rw [← φ.matrix_linear_eq_lem_9968]
    exact congrArg _ (Subtype.ext ((core_arithmetic_eq_lem_8772 hP antitone_const).trans (submodule_eq_zero_lem_12 P)))
  · intro ι _ A B hA hB
    rw [← φ.matrix_linear_eq_lem_1716]
    refine congrArg _ (Subtype.ext ?_)
    rw [matrix_linear_eq_lem_200, core_arithmetic_eq_lem_8772 hP hA, core_arithmetic_eq_lem_8772 hP hB, ← submodule_matrix_eq_lem_18]
    exact core_arithmetic_eq_lem_8772 hP (hA.sup hB)
  · intro ι κ _ _ t A hA
    rw [← φ.core_arithmetic_eq_lem_4674]
    refine congrArg _ (Subtype.ext ?_)
    rw [matrix_eq_lem_12, core_arithmetic_eq_lem_8772 hP hA, core_arithmetic_eq_lem_8772 hP fun _ _ h => matrix_le_lem_6 t (hA h), matrix_linear_eq_of_matrix_lem_302]
  · intro ι _ A B hA hB
    rw [← φ.matrix_linear_eq_lem_1646]
    refine congrArg _ (Subtype.ext ?_)
    rw [matrix_linear_eq_lem_22, core_arithmetic_eq_lem_8772 hP hA.anti, core_arithmetic_eq_lem_8772 hP hB.anti, core_arithmetic_eq_lem_8772 hP (hA.convex_measure_prop_lem_8 hB).anti, matrix_linear_eq_lem_2606 hA hB]
  · intro ι κ _ _ t B hB
    rw [← φ.matrix_fld_26]
    refine congrArg _ (Subtype.ext ?_)
    rw [matrix_iff_lem_148, core_arithmetic_eq_lem_8772 hP hB.anti, core_arithmetic_eq_lem_8772 hP (hB.tensorLiouvilleDef_10 t).anti, matrix_linear_eq_of_matrix_lem_30 t hB]

namespace CoreArithmeticNs42
variable (r : CoreArithmeticNs42 M P)

theorem core_arithmetic_prop_of_tendsto_lem (hA : Antitone A) (hB : Antitone B)
    (h : ∀ q, Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0)) : r.lim A ≤ r.lim B := by
  refine r.N.strict ?_
  rw [r.rel hA hB]
  exact le_zero_iff.1 (iSup_le fun q => ge_of_tendsto' (h q) fun q' => iInf_le _ q')

theorem tendsto_eq_lem_154 (hA : Antitone A) (hB : Antitone B) (h : r.lim A ≤ r.lim B) (q : ℕ) :
    Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0) := by
  have h₀ : ⨅ q', M.rel (A q') (B q ⊔ (P q).pow ι) = 0 := le_zero_iff.1
    ((le_iSup (fun q => ⨅ q', M.rel (A q') (B q ⊔ (P q).pow ι)) q).trans
      ((r.rel hA hB).symm.trans (r.N.convex_measure_eq_zero_lem_766 h)).le)
  exact h₀ ▸ tendsto_atTop_iInf fun _ _ h => M.convex_measure_le_lem_2076 (hA h) _

theorem core_arithmetic_le_lem_28 (hA : Antitone A) (hB : Antitone B) (h : ∀ q, ∃ q', A q' ≤ B q ⊔ (P q).pow ι) :
    r.lim A ≤ r.lim B := r.N.strict ((r.rel hA hB).trans (core_arithmetic_eq_zero_lem_292 h))

theorem mono (hA : Antitone A) (hB : Antitone B) (h : ∀ q, A q ≤ B q) : r.lim A ≤ r.lim B :=
  r.core_arithmetic_le_lem_28 hA hB fun q => ⟨q, (h q).trans le_sup_left⟩

theorem core_arithmetic_eq_lem_8302 (hA : Antitone A) (hB : Antitone B) (n : ℕ) (h : ∀ q, n ≤ q → A q = B q) :
    r.lim A = r.lim B :=
  le_antisymm
    (r.core_arithmetic_le_lem_28 hA hB fun q => ⟨max n q, (h _ (le_max_left n q)).le.trans
      ((hB (le_max_right n q)).trans le_sup_left)⟩)
    (r.core_arithmetic_le_lem_28 hB hA fun q => ⟨max n q, (h _ (le_max_left n q)).ge.trans
      ((hA (le_max_right n q)).trans le_sup_left)⟩)

include hP in
theorem core_arithmetic_eq_lem_23708 (hA : Antitone A) : r.lim (fun q => A q ⊔ (P q).pow ι) = r.lim A :=
  le_antisymm (r.core_arithmetic_le_lem_28 (matrix_linear_eq_lem_7570 hP hA).anti hA fun q => ⟨q, le_rfl⟩)
    (r.mono hA (matrix_linear_eq_lem_7570 hP hA).anti fun _ => le_sup_left)
end CoreArithmeticNs42

end PlacedTensorLiouville.CoreArithmeticNs786
