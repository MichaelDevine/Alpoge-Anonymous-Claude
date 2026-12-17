module
public import Proofs.Metric.ZmodPrimeDist24
public import Proofs.Submodule.SubmodulePrimeFilterDefs2
import Proofs.Submodule.SubmoduleZmodPrime10
import Proofs.Measure.MeasureZmodPrimeEq43
import Proofs.Finset.NnrealFinsetCardEq5

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256
variable {p m : ℕ} [Fact p.Prime]

theorem AuxStruct90.aux_le_lem_7685 {M : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {ζ : aux_sym_10453 p m → M.F} (h : AuxStruct90 m κ ζ)
    (g : aux_sym_2902 p m) :
    aux_sym_2804 (aux_sym_48 p (auxDef_8627 p) (aux_sym_8347 (ζ (.span _ {aux_sym_1256.aux_sym_53 g 0})) (ζ (submoduleZmodDef g 1))
      (ζ (.span _ {aux_sym_1256.aux_sym_53 g 1})))) ^ 2 ≤ (8 * m + 5) * κ ∧
    aux_sym_2804 (aux_sym_48 p (auxDef_8627 p) (aux_sym_8347 (ζ (submoduleZmodDef g 0)) (ζ (.span _ {aux_sym_1256.aux_sym_53 g 0 + aux_sym_1256.aux_sym_53 g 1}))
      (ζ (.span _ {aux_sym_1256.aux_sym_53 g 1})))) ^ 2 ≤ (8 * m + 5) * κ ∧
    ∀ s, aux_sym_2804 (ζ (.span _ {aux_sym_1256.aux_sym_53 g 0, aux_sym_1256.aux_sym_53 g 1}) ⊞₂ ζ (submoduleZmodDef g s)) ^ 2 =
      (8 * m + 5) * κ :=
  ⟨AuxNs2241.aux_le_lem_6869 g h, AuxNs2241.aux_le_lem_6398 g h, AuxNs2241.aux_eq_lem_9850 g h⟩

variable {W : zmodPrimeDef_17 p} {D : AuxNs413 W} [W.IsDense] (S : aux_sym_10109 D) {U : Set ℝ} (hU : IsOpen U)
  (hI : U ⊆ aux_decl_165 p)
include hU hI

theorem aux_sym_10109.of_zmod_lem_153 {X Y : aux_sym_1797 → ZMod (p ^ (m + 1))} (hE : AuxNs2909 (aux_sym_352 X Y)) (s : ZMod p) :
    let x := S.G (aux_sym_9676 U) (m + 1) (m + 1)
    let y := S.G (aux_sym_9676 U) (m + 1) m
    let h := aux_sym_48 p (auxDef_8627 p) (zmodDef_14 x y X Y)
    let h' := aux_sym_48 p (auxDef_8627 p) (auxDef_9347 x y X Y)
    ∀ ξ, ξ = h ∨ ξ = h' ∨ ξ = AuxNs355.mid h h' →
      (8 * m + 5) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) ≤ aux_sym_6129 (aux_sym_10033.AuxNs4528.aux_sym_347 ξ (aux_sym_138 p s)) (zmodDef_269 x y X Y s) := by
  intro x y h h' ξ hξ
  refine AuxNs2241.aux_le_lem_2646 hE S s hU hI fun η l hl hw => ?_
  obtain ⟨hA, hB⟩ := AuxNs2241.aux_le_lem_7065 S hE ((aux_lem_17675 (hw.trans hI)).smul _)
    (of_measurable_lem_2 hU.measurableSet hI) (AuxNs2241.aux_le_lem_7829 hw)
  have hB' : aux_sym_2804 (aux_sym_48 p (auxDef_8627 p) (AuxNs2241.aux_sym_5491 S (AuxNs2241.aux_sym_2084 η l) X Y)) ^ 2 ≤
      aux_sym_6129 (aux_sym_48 p (auxDef_8627 p) (AuxNs2241.aux_sym_5491 S (AuxNs2241.aux_sym_2084 η l) X Y)) h' := by
    rw [(AuxNs2241.zmod_dist_le_lem_4 hE S hl (hw.trans hI)).1]; exact hB
  rcases hξ with e | e | e <;> rw [e]
  exacts [hA, hB', AuxNs2241.aux_le_lem_9071 hA hB']

omit hU hI in
private theorem aux_sym_10109.eq_of_nnreal_lem_306 {γ : ℝ → ℝ≥0} (hγ : aux_sym_8188 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {a : aux_sym_7019 p m}
    (ha : auxDef_11798 a) :
    S.aux_sym_10683 γ lam ι (.span _ {a}) = S.G γ (m + 1) (m + 1) (aux_sym_4243 ι a) := by
  rw [S.aux_eq_lem_9022 (Submodule.fg_span_singleton a), ← aux_eq_lem_2083, S.aux_eq_lem_15536 hγ ha le_rfl]

omit hU hI in
private theorem aux_sym_10109.of_nnreal_lem_429 {γ : ℝ → ℝ≥0} (hγ : aux_sym_8188 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p m) {j : ℕ}
    (hj : j ≤ m + 1) : S.aux_sym_10683 γ lam ι (aux_decl_431 g ![m + 1, j]) =
      S.G γ (m + 1) (m + 1) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 0)) ⊞₂
        S.G γ (m + 1) j (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 1)) := by
  have hj' : ∀ l, (![m + 1, j] : Fin 2 → ℕ) l ≤ m + 1 := fun l => by fin_cases l <;> simp [hj]
  rw [S.aux_eq_lem_9022 (aux_lem_22331 g _), S.aux_eq_lem_9565 hγ hj', aux_sym_10109.aux_sym_6809, finset_eq_lem_70]
  rfl

omit hU hI in
private theorem aux_sym_10109.of_zmod_nnreal_lem_31 {γ : ℝ → ℝ≥0} (hγ : aux_sym_8188 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p m)
    (s : ZMod (p ^ (m + 1))) :
    S.aux_sym_10683 γ lam ι (submoduleZmodDef g s) =
      S.G γ (m + 1) (m + 1) (fun ω => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 0) ω + s * aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 1) ω) ⊞₂
        S.G γ (m + 1) m (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 1)) ∧
    S.aux_sym_10683 γ lam ι (.span _ {aux_sym_1256.aux_sym_53 g 0 + s • aux_sym_1256.aux_sym_53 g 1}) =
      S.G γ (m + 1) (m + 1) fun ω => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 0) ω + s * aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 1) ω := by
  obtain ⟨g', h0, h1, he⟩ := aux_ne_zero_lem_1008 g s
  have hf : aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g' 0) =
      fun ω => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 0) ω + s * aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 1) ω := by
    rw [h0]; simp only [aux_sym_4243, aux_lem_32335, aux_eq_lem_4425]
  constructor
  · rw [he, S.of_nnreal_lem_429 hγ lam ι g' m.le_succ, hf, h1 1 one_ne_zero]
  · rw [← h0, S.eq_of_nnreal_lem_306 hγ lam ι (aux_lem_20529 g' 0), hf]

theorem aux_sym_10109.aux_sym_363 {lam : ℝ≥0} {ι : ℕ ↪ ℕ} (ok : AuxNs149 p (aux_sym_9676 U) lam) (g : aux_sym_2902 p m) :
    let ζ := S.aux_sym_10683 (m := m) (aux_sym_9676 U) lam ι
    aux_sym_48 p (auxDef_8627 p)
        (aux_sym_8347 (ζ (.span _ {aux_sym_1256.aux_sym_53 g 0})) (ζ (submoduleZmodDef g 1)) (ζ (.span _ {aux_sym_1256.aux_sym_53 g 1}))) =
      aux_sym_48 p (auxDef_8627 p) (aux_sym_8347 (ζ (submoduleZmodDef g 0)) (ζ (.span _ {aux_sym_1256.aux_sym_53 g 0 + aux_sym_1256.aux_sym_53 g 1}))
        (ζ (.span _ {aux_sym_1256.aux_sym_53 g 1}))) ∧
    ∀ s : ZMod p,
      aux_sym_10283 p (auxDef_8627 p)
          (aux_sym_8347 (ζ (.span _ {aux_sym_1256.aux_sym_53 g 0})) (ζ (submoduleZmodDef g 1)) (ζ (.span _ {aux_sym_1256.aux_sym_53 g 1})))
          (aux_sym_138 p s) =
        ζ (.span _ {aux_sym_1256.aux_sym_53 g 0, aux_sym_1256.aux_sym_53 g 1}) ⊞₂ ζ (submoduleZmodDef g s.val) := by
  intro ζ
  have hγ := ok.pf
  have core := (S.aux_lem_12830 (ι := ι) ok).aux_le_lem_7685 g
  have eL := (S.of_zmod_nnreal_lem_31 hγ lam ι g 1).2
  rw [one_smul] at eL
  simp only [ζ, eL, aux_eq_lem_10597, S.of_nnreal_lem_429 hγ lam ι g le_rfl, S.eq_of_nnreal_lem_306 hγ lam ι (aux_lem_20529 g _),
    fun s => (S.of_zmod_nnreal_lem_31 hγ lam ι g s).1, one_mul, zero_mul, add_zero] at core ⊢
  obtain ⟨aux_sym_4, aux_sym_6050, h_step_50721⟩ := core
  have lc := S.of_zmod_lem_153 hU hI (X := aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 0)) (Y := aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 1))
    (aux_sym_1069.aux_lem_17925 (aux_lem_18355 (ι := ι) g 2) (finTwoArrowEquiv _))
  simp only [zmodDef_14, auxDef_9347, zmodDef_269] at lc
  have fib (s : ZMod p) ξ hξ (hn : aux_sym_2804 ξ ^ 2 ≤ _) := AuxNs2241.aux_eq_lem_10796
    (by rw [aux_sym_10033.AuxNs4528.aux_eq_lem_8989]; exact hn.trans (h_step_50721 _).ge) ((h_step_50721 _).trans_le (lc s ξ hξ))
  refine ⟨AuxNs2241.aux_eq_lem_9490 aux_sym_4 aux_sym_6050 ?_, fun s => by rw [← aux_eq_lem_14502 p, fib s _ (.inl rfl) aux_sym_4]⟩
  rw [← aux_sym_10033.AuxNs4528.aux_eq_lem_8989 _ (aux_sym_138 p ((0 : ZMod p) : OnePoint (ZMod p))),
    fib 0 _ (.inr (.inr rfl)) (AuxNs2241.aux_le_lem_4706 aux_sym_4 aux_sym_6050)]
  exact (h_step_50721 _).ge

end aux_sym_4249.AuxNs4096
