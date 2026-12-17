module
public import Proofs.Metric.ZmodPrimeDist4
public import Proofs.Submodule.SubmodulePrimeFilterDefs
import Proofs.Matrix.MatrixSubmoduleZmod2
import Proofs.Measure.MeasureZmodPrimeEq12
import Proofs.Finset.NnrealFinsetCardEq2

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256
variable {p m : ℕ} [Fact p.Prime]

theorem AuxStruct90.aux_le_lem_7685 {M : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {ζ : aux_sym_10453 p m → M.F} (h : AuxStruct90 m κ ζ) (g : aux_sym_2902 p m) :
    aux_sym_2804 (aux_sym_48 p (auxDef_8627 p) (aux_sym_8347 (ζ (.span _ {aux_sym_1256.aux_sym_53 g 0})) (ζ (submoduleZmodDef g 1)) (ζ (.span _ {aux_sym_1256.aux_sym_53 g 1})))) ^ 2 ≤
      (8 * m + 5) * κ ∧
    aux_sym_2804 (aux_sym_48 p (auxDef_8627 p) (aux_sym_8347 (ζ (submoduleZmodDef g 0)) (ζ (.span _ {aux_sym_1256.aux_sym_53 g 0 + aux_sym_1256.aux_sym_53 g 1})) (ζ (.span _ {aux_sym_1256.aux_sym_53 g 1})))) ^ 2 ≤
      (8 * m + 5) * κ ∧
    ∀ s, aux_sym_2804 (ζ (.span _ {aux_sym_1256.aux_sym_53 g 0, aux_sym_1256.aux_sym_53 g 1}) ⊞₂ ζ (submoduleZmodDef g s)) ^ 2 = (8 * m + 5) * κ :=
  ⟨AuxNs2241.aux_le_lem_6869 g h, AuxNs2241.aux_le_lem_6398 g h, AuxNs2241.aux_eq_lem_9850 g h⟩

variable {W : zmodPrimeDef_17 p} {D : AuxNs413 W} [W.IsDense] (S : aux_sym_10109 D) {U : Set ℝ} (hU : IsOpen U) (hI : U ⊆ aux_decl_165 p)
include hU hI

theorem aux_sym_10109.of_zmod_lem_153 {X Y : aux_sym_1797 → ZMod (p ^ (m + 1))} (hE : AuxNs2909 (aux_sym_352 X Y)) (s : ZMod p) :
    let x := S.G (aux_sym_9676 U) (m + 1) (m + 1)
    let y := S.G (aux_sym_9676 U) (m + 1) m
    let h := aux_sym_48 p (auxDef_8627 p) (zmodDef_14 x y X Y)
    let h' := aux_sym_48 p (auxDef_8627 p) (auxDef_9347 x y X Y)
    ∀ ξ, ξ = h ∨ ξ = h' ∨ ξ = AuxNs355.mid h h' →
      (8 * m + 5) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) ≤ aux_sym_6129 (aux_sym_10033.AuxNs4528.aux_sym_347 ξ (aux_sym_138 p s)) (zmodDef_269 x y X Y s) := by
  intro x y h h' ξ hξ
  refine AuxNs2241.aux_le_lem_2646 hE S s hU hI fun η l par sub => ?_
  obtain ⟨first, second⟩ := AuxNs2241.aux_le_lem_7065 S hE ((aux_lem_17675 (sub.trans hI)).smul _) (of_measurable_lem_2 hU.measurableSet hI)
    (AuxNs2241.aux_le_lem_7829 sub)
  rw [← (AuxNs2241.zmod_dist_le_lem_4 hE S par (sub.trans hI)).1] at second
  rcases hξ with rfl | rfl | rfl
  exacts [first, second, AuxNs2241.aux_le_lem_9071 first second]

omit hU hI in
private theorem aux_sym_10109.eq_of_nnreal_lem_306 {γ : ℝ → ℝ≥0} (hγ : aux_sym_8188 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {a : aux_sym_7019 p m} (ha : auxDef_11798 a) :
    S.aux_sym_10683 γ lam ι (.span _ {a}) = S.G γ (m + 1) (m + 1) (aux_sym_4243 ι a) := by
  rw [← aux_eq_lem_2083, S.aux_eq_lem_9022 (aux_lem_21026 _ _), S.aux_eq_lem_15536 hγ ha le_rfl]

omit hU hI in
private theorem aux_sym_10109.of_nnreal_lem_429 {γ : ℝ → ℝ≥0} (hγ : aux_sym_8188 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p m) {j : ℕ}
    (hj : j ≤ m + 1) : S.aux_sym_10683 γ lam ι (aux_decl_431 g ![m + 1, j]) =
      S.G γ (m + 1) (m + 1) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 0)) ⊞₂ S.G γ (m + 1) j (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 1)) := by
  rw [S.aux_eq_lem_9022 (aux_lem_22331 _ _), S.aux_eq_lem_9565 hγ (Fin.forall_fin_two.2 ⟨le_rfl, hj⟩), aux_sym_10109.aux_sym_6809, finset_eq_lem_70]
  rfl

omit hU hI in
private theorem aux_sym_10109.of_zmod_nnreal_lem_31 {γ : ℝ → ℝ≥0} (hγ : aux_sym_8188 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p m)
    (s : ZMod (p ^ (m + 1))) :
    S.aux_sym_10683 γ lam ι (submoduleZmodDef g s) = S.G γ (m + 1) (m + 1) (fun ω => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 0) ω + s * aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 1) ω) ⊞₂
      S.G γ (m + 1) m (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 1)) ∧
    S.aux_sym_10683 γ lam ι (.span _ {aux_sym_1256.aux_sym_53 g 0 + s • aux_sym_1256.aux_sym_53 g 1}) =
      S.G γ (m + 1) (m + 1) fun ω => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 0) ω + s * aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 1) ω := by
  obtain ⟨g', e₀, e, diag⟩ := aux_ne_zero_lem_1008 g s
  have form : aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 0 + s • aux_sym_1256.aux_sym_53 g 1) = fun ω => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 0) ω + s * aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 1) ω := by
    rw [aux_sym_4243, aux_lem_32335, aux_eq_lem_4425]
  exact ⟨by rw [diag, S.of_nnreal_lem_429 hγ lam ι g' m.le_succ, e₀, e 1 one_ne_zero, form],
    by rw [S.eq_of_nnreal_lem_306 hγ lam ι ⟨g', e₀⟩, form]⟩

theorem aux_sym_10109.aux_sym_363 {lam : ℝ≥0} {ι : ℕ ↪ ℕ} (ok : AuxNs149 p (aux_sym_9676 U) lam) (g : aux_sym_2902 p m) :
    let ζ := S.aux_sym_10683 (m := m) (aux_sym_9676 U) lam ι
    aux_sym_48 p (auxDef_8627 p) (aux_sym_8347 (ζ (.span _ {aux_sym_1256.aux_sym_53 g 0})) (ζ (submoduleZmodDef g 1)) (ζ (.span _ {aux_sym_1256.aux_sym_53 g 1}))) =
      aux_sym_48 p (auxDef_8627 p) (aux_sym_8347 (ζ (submoduleZmodDef g 0)) (ζ (.span _ {aux_sym_1256.aux_sym_53 g 0 + aux_sym_1256.aux_sym_53 g 1})) (ζ (.span _ {aux_sym_1256.aux_sym_53 g 1}))) ∧
    ∀ s : ZMod p,
      aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 (ζ (.span _ {aux_sym_1256.aux_sym_53 g 0})) (ζ (submoduleZmodDef g 1)) (ζ (.span _ {aux_sym_1256.aux_sym_53 g 1}))) (aux_sym_138 p s) =
        ζ (.span _ {aux_sym_1256.aux_sym_53 g 0, aux_sym_1256.aux_sym_53 g 1}) ⊞₂ ζ (submoduleZmodDef g s.val) := by
  intro ζ
  obtain ⟨first, second, norm⟩ := (S.aux_lem_12830 (m := m) (ι := ι) ok).aux_le_lem_7685 g
  have hE : AuxNs2909 (aux_sym_352 (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 0)) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 1))) :=
    (aux_lem_18355 g 2).comp (aux_lem_18682 (finTwoArrowEquiv _))
  have test := S.of_zmod_lem_153 hU hI hE
  have one := S.of_zmod_nnreal_lem_31 ok.pf lam ι g 1
  have zero := (S.of_zmod_nnreal_lem_31 ok.pf lam ι g 0).1
  simp only [one_mul, one_smul] at one
  simp only [zero_mul, add_zero] at zero
  have eA : aux_sym_8347 (ζ (.span _ {aux_sym_1256.aux_sym_53 g 0})) (ζ (submoduleZmodDef g 1)) (ζ (.span _ {aux_sym_1256.aux_sym_53 g 1})) =
      AuxNs2241.aux_sym_5491 S (aux_sym_9676 U) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 0)) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 1)) := by
    simp only [ζ, S.eq_of_nnreal_lem_306 ok.pf lam ι (aux_lem_20529 g _), one.1, AuxNs2241.aux_sym_5491, zmodDef_14]
  have eB : aux_sym_8347 (ζ (submoduleZmodDef g 0)) (ζ (.span _ {aux_sym_1256.aux_sym_53 g 0 + aux_sym_1256.aux_sym_53 g 1})) (ζ (.span _ {aux_sym_1256.aux_sym_53 g 1})) =
      AuxNs2241.aux_sym_3952 S (aux_sym_9676 U) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 0)) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 1)) := by
    simp only [ζ, S.eq_of_nnreal_lem_306 ok.pf lam ι (aux_lem_20529 g _), one.2, zero, AuxNs2241.aux_sym_3952, auxDef_9347]
  have aux_sym_10544 : ∀ s : ZMod p, ζ (.span _ {aux_sym_1256.aux_sym_53 g 0, aux_sym_1256.aux_sym_53 g 1}) ⊞₂ ζ (submoduleZmodDef g s.val) =
      AuxNs2241.aux_sym_7955 S (aux_sym_9676 U) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 0)) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 1)) s := fun s => by
    simp only [ζ, aux_eq_lem_10597, S.of_nnreal_lem_429 ok.pf lam ι g le_rfl, (S.of_zmod_nnreal_lem_31 ok.pf lam ι g _).1, AuxNs2241.aux_sym_7955, zmodDef_269]
  rw [eA] at first ⊢
  rw [eB] at second ⊢
  have fib : ∀ {ξ : aux_sym_3096 p W.M} (s : ZMod p), aux_sym_2804 ξ ^ 2 ≤ (8 * m + 5) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) →
      (8 * m + 5) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) ≤
        aux_sym_6129 (ξ.aux_sym_347 (aux_sym_138 p s)) (AuxNs2241.aux_sym_7955 S (aux_sym_9676 U) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 0)) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 1)) s) →
      ξ.aux_sym_347 (aux_sym_138 p s) = AuxNs2241.aux_sym_7955 S (aux_sym_9676 U) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 0)) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g 1)) s := fun s short le =>
    AuxNs2241.aux_eq_lem_10796 (by rwa [aux_sym_10033.AuxNs4528.aux_eq_lem_8989, AuxNs2241.eq_of_zmod_lem_121 S hE ok.pf]) (by rwa [AuxNs2241.eq_of_zmod_lem_121 S hE ok.pf])
  refine ⟨AuxNs2241.aux_eq_lem_9490 first second ?_, fun s => ?_⟩
  · rw [← aux_sym_10033.AuxNs4528.aux_eq_lem_8989 _ (aux_sym_138 p (0 : ZMod p)),
      fib 0 (AuxNs2241.aux_le_lem_4706 first second) (test 0 _ (.inr (.inr rfl))), AuxNs2241.eq_of_zmod_lem_121 S hE ok.pf]
  · rw [aux_sym_10544, ← aux_eq_lem_14502, fib s first (test s _ (.inl rfl))]

end aux_sym_4249.AuxNs4096
