module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs1872
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132Part2
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticInjPart2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
noncomputable section

lemma core_arithmetic_eq_zero_lem_1036 {J P : Type} [Fintype J] {ν : J → P} (v : J → F) {p : P} (h : ¬ ∃ j, ν j = p) :
    IsSumEqZeroPred6 (fun _ => 1) ν v p = 0 :=
  Finset.sum_eq_zero fun j _ => by rw [core_arithmetic_eq_zero_lem_742 fun hj => h ⟨j, hj.2⟩, zero_mul]

namespace CoreArithmeticNs1872
variable (𝓛 : CoreArithmeticNs1872)
abbrev ArtinGaloisNs452 := 𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.ArtinGaloisNs2632 × Bool ⊕ Fin 𝓛.matrix_linear_prop_lem_860
abbrev coreArithmeticDef_90 := (Fin (𝓛.H + 1) × 𝓛.IsMatrixLinearExistsPred280) × (𝓛.CoreArithmeticNs428 ⊕ 𝓛.PolynomialRingsNs1906 × Option 𝓛.WittSubspaceNs754) ⊕ 𝓛.ArtinGaloisNs452 × Option (Fin 𝓛.b)
abbrev CombinatoricsGraphNs544 := Option (Fin 𝓛.b) ⊕ 𝓛.WittSubspaceNs754
abbrev CoreArithmeticNs552 := (𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.CombinatoricsGraphNs470) × 𝓛.CombinatoricsGraphNs544

def coreArithmeticDef_798 (rw : 𝓛.coreArithmeticDef_90 → F) (ad : BitHypercube 𝓛.T) (u : 𝓛.ArtinGaloisNs452) : 𝓛.CombinatoricsGraphNs544 → F :=
  Sum.elim (fun o => rw (.inr (u, o))) (𝓛.tensorLiouvilleDef_16 (ad, u))
def coreArithmeticDef_944 (c : Fin (𝓛.H + 1)) (rw : 𝓛.coreArithmeticDef_90 → F) (s : 𝓛.IsMatrixLinearExistsPred280 × 𝓛.PolynomialRingsNs1906) : 𝓛.CombinatoricsGraphNs544 → F :=
  Sum.elim (fun o => o.elim (rw (.inl ((c, s.1), .inr (s.2, none)))) (normDef_18 𝓛.b c))
    fun k => rw (.inl ((c, s.1), .inr (s.2, some k)))
def coreArithmeticDef_802 (c : Fin (𝓛.H + 1)) (rw : 𝓛.coreArithmeticDef_90 → F) (ad : BitHypercube 𝓛.T) (ar : 𝓛.CoreArithmeticNs552 → F) : 𝓛.MatrixLinearNs2282 → 𝓛.CombinatoricsGraphNs544 → F :=
  Sum.elim (𝓛.coreArithmeticDef_944 c rw) (Sum.elim (fun q k => ar (.inl (c, q), k))
    (Sum.elim (fun r k => ar (.inr r, k)) fun u => 𝓛.coreArithmeticDef_798 rw ad (.inr u)))
def ConvexMeasureNs1594 (c : Fin (𝓛.H + 1)) (d : 𝓛.CombinatoricsGraphNs544 → F) : Prop := d (.inl none) = 1 ∧ (fun t => d (.inl (some t))) = normDef_18 𝓛.b c
def CoreArithmeticNs3616 (c : Fin (𝓛.H + 1)) (d : 𝓛.CombinatoricsGraphNs544 → F) (n : Option 𝓛.MatrixLinearNs1586) : Prop :=
  (𝓛.ConvexMeasureNs1594 c d ↔ n ≠ none) ∧ ∀ m, n = some m → ∀ k, d (.inr k) = 𝓛.tensorLiouvilleDef_16 m k
def coreArithmeticDef_38 (c : Fin (𝓛.H + 1)) (rw : 𝓛.coreArithmeticDef_90 → F) (d : 𝓛.MatrixLinearNs2282 → 𝓛.CombinatoricsGraphNs544 → F) (y : 𝓛.CoreArithmeticNs966 → F) : 𝓛.CoreArithmeticNs966 → F :=
  Sum.elim (fun k => rw (.inl ((c, k.1), .inl k.2))) fun k => k.2.elim
    (fun a => cond a (propIndicator (𝓛.ConvexMeasureNs1594 c (d k.1))) (propIndicator k.1.isLeft * y (.inr (k.1, .inl true))))
    fun t => y (.inr (k.1, .inl true)) * d k.1 (.inr t)
end CoreArithmeticNs1872

namespace WittSubspaceNs422
variable {𝓛 : CoreArithmeticNs1872} (p : WittSubspaceNs422 𝓛)

def sum_prod_eq_of_mvpoly_poly_lem (g : BitHypercube 𝓛.T) (k : 𝓛.CoreArithmeticNs552) : F :=
  IsSumEqZeroPred6 (fun _ => 1) (𝓛.ψ p.sum_eq_lem_20) (fun o => 𝓛.coreArithmeticDef_798 (p.coreArithmeticDef_102 o.1) o.1 (.inl o.2) k.2) (g, k.1)

lemma core_arithmetic_iff_lem_254 {c : Fin (𝓛.H + 1)} {g : BitHypercube 𝓛.T} {d : 𝓛.MatrixLinearNs2282 → 𝓛.CombinatoricsGraphNs544 → F}
    (h : ∀ i, 𝓛.CoreArithmeticNs3616 c (d i) (p.coreArithmeticDef_64 c g i)) (y : 𝓛.CoreArithmeticNs966 → F) :
    (∀ k, y k = 𝓛.coreArithmeticDef_38 c (p.coreArithmeticDef_102 g) d y k) ↔ ∀ k, y k = p.matrix_linear_prop_of_val_lem_8 c g k := by
  have key : ∀ y : 𝓛.CoreArithmeticNs966 → F, (∀ i, y (.inr (i, .inl true)) = p.matrix_linear_prop_of_val_lem_8 c g (.inr (i, .inl true))) →
      ∀ k, 𝓛.coreArithmeticDef_38 c (p.coreArithmeticDef_102 g) d y k = p.matrix_linear_prop_of_val_lem_8 c g k := by
    intro y hy k
    rcases k with k | ⟨i, a | t⟩
    · rfl
    · have e := hy i
      simp only [WittSubspaceNs422.matrix_linear_prop_of_val_lem_8, Sum.elim_inr, Sum.elim_inl, true_or, and_true] at e
      cases a
      · simp only [CoreArithmeticNs1872.coreArithmeticDef_38, WittSubspaceNs422.matrix_linear_prop_of_val_lem_8, Sum.elim_inr, Sum.elim_inl, Bool.cond_false, e, tensor_liouville_eq_zero_lem_10]
        exact core_arithmetic_eq_lem_7614 (by simp [and_comm])
      · simp only [CoreArithmeticNs1872.coreArithmeticDef_38, WittSubspaceNs422.matrix_linear_prop_of_val_lem_8, Sum.elim_inr, Sum.elim_inl, Bool.cond_true]
        exact core_arithmetic_eq_lem_7614 (by simpa using (h i).1)
    · have e := hy i
      simp only [WittSubspaceNs422.matrix_linear_prop_of_val_lem_8, Sum.elim_inr, Sum.elim_inl, true_or, and_true] at e
      simp only [CoreArithmeticNs1872.coreArithmeticDef_38, WittSubspaceNs422.matrix_linear_prop_of_val_lem_8, Sum.elim_inr, e]
      rcases hi : p.coreArithmeticDef_64 c g i with _ | m
      · simp [core_arithmetic_eq_zero_lem_742]
      · simp [core_arithmetic_eq_zero_lem_194, (h i).2 m hi]
  constructor
  · intro hy
    have hy' : ∀ i, y (.inr (i, .inl true)) = p.matrix_linear_prop_of_val_lem_8 c g (.inr (i, .inl true)) := fun i => by
      rw [hy]
      simp only [CoreArithmeticNs1872.coreArithmeticDef_38, WittSubspaceNs422.matrix_linear_prop_of_val_lem_8, Sum.elim_inr, Sum.elim_inl, Bool.cond_true, true_or, and_true]
      exact core_arithmetic_eq_lem_7614 (h i).1
    exact fun k => (hy k).trans (key y hy' k)
  · intro hy k
    rw [key y (fun i => hy _) k, hy]

variable (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
include hb

lemma core_arithmetic_iff_lem_592 (c : Fin (𝓛.H + 1)) : matrixDef_726 (normDef_18 𝓛.b c) = c :=
  abs_le_lem_134 (c.2.trans_le hb)

lemma core_arithmetic_iff_lem_590 (c : Fin (𝓛.H + 1)) (g : BitHypercube 𝓛.T) (u : 𝓛.ArtinGaloisNs452) :
    𝓛.ConvexMeasureNs1594 c (𝓛.coreArithmeticDef_798 (p.coreArithmeticDef_102 g) g u) ↔ p.IsCoreArithmeticExistsPred54 (g, u) = some c := by
  unfold CoreArithmeticNs1872.ConvexMeasureNs1594 CoreArithmeticNs1872.coreArithmeticDef_798
  rcases e : p.IsCoreArithmeticExistsPred54 (g, u) with _ | c'
  · simp [WittSubspaceNs422.coreArithmeticDef_102, e]
  · simp only [WittSubspaceNs422.coreArithmeticDef_102, e, Sum.elim_inr, Sum.elim_inl, Option.elim, true_and, Option.some.injEq]
    constructor
    · intro h
      have := congrArg matrixDef_726 h
      rw [core_arithmetic_iff_lem_592 hb, core_arithmetic_iff_lem_592 hb] at this
      exact Fin.ext this
    · rintro rfl
      rfl

variable {p} (ok : p.ConvexMeasureSitesNs2)
include ok

omit hb in
lemma core_arithmetic_eq_lem_21220 (g : BitHypercube 𝓛.T) (q : 𝓛.coreArithmeticDef_1170) (t : Fin 𝓛.b) : p.coreArithmeticDef_102 g (.inr (.inl q, some t)) = p.sum_eq_lem_20 (g, q) t := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (ok.2.1 g q)
  simp [WittSubspaceNs422.coreArithmeticDef_102, WittSubspaceNs422.sum_eq_lem_20, hc]

lemma abs_le_lem_2398 (c : Fin (𝓛.H + 1)) : #{o | matrixDef_726 (p.sum_eq_lem_20 o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  simpa only [core_arithmetic_iff_lem_330 ok hb] using ok.2.2.2.2 c
lemma core_arithmetic_lt_lem_382 (o : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170) : matrixDef_726 (p.sum_eq_lem_20 o) < 𝓛.H + 1 := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (ok.2.1 o.1 o.2)
  rw [(core_arithmetic_iff_lem_330 ok hb o c).2 hc]
  exact c.2

variable (hψ : 𝓛.IsInjAbsLePred4)
include hψ

lemma core_arithmetic_exists_lem_742 (c : Fin (𝓛.H + 1)) (g : BitHypercube 𝓛.T) (a : 𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.CombinatoricsGraphNs470) {S : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170 → Prop}
    {_ : Decidable (∃ o, S o)} (hS : ∀ o, S o ↔ 𝓛.ψ p.sum_eq_lem_20 o = (g, a) ∧ p.IsCoreArithmeticExistsPred54 (o.1, .inl o.2) = some c) :
    𝓛.CoreArithmeticNs3616 c (fun k => p.sum_prod_eq_of_mvpoly_poly_lem g (a, k))
      (if h : ∃ o, S o then some (h.choose.1, .inl h.choose.2) else none) := by
  have inj := (core_arithmetic_eq_lem_18000 ok hψ hb).inj
  have hrec : ∀ o, 𝓛.ψ p.sum_eq_lem_20 o = (g, a) →
      (fun k => p.sum_prod_eq_of_mvpoly_poly_lem g (a, k)) = 𝓛.coreArithmeticDef_798 (p.coreArithmeticDef_102 o.1) o.1 (.inl o.2) := fun o ho => by
    funext k
    simp only [WittSubspaceNs422.sum_prod_eq_of_mvpoly_poly_lem, ← ho, core_arithmetic_eq_of_inj_lem_48 inj]
  split_ifs with hex
  · obtain ⟨h1, h2⟩ := (hS _).1 hex.choose_spec
    rw [hrec _ h1]
    refine ⟨by simpa using (core_arithmetic_iff_lem_590 p hb c _ _).2 h2, ?_⟩
    rintro m ⟨⟩ k
    rfl
  · refine ⟨⟨fun hA => ?_, fun h => absurd rfl h⟩, fun m h => nomatch h⟩
    by_cases core_arithmetic_le_of_exp_norm_lem : ∃ o, 𝓛.ψ p.sum_eq_lem_20 o = (g, a)
    · obtain ⟨o, ho⟩ := core_arithmetic_le_of_exp_norm_lem
      rw [hrec o ho, core_arithmetic_iff_lem_590 p hb] at hA
      exact (hex ⟨o, (hS o).2 ⟨ho, hA⟩⟩).elim
    · have := hA.1
      simp only [WittSubspaceNs422.sum_prod_eq_of_mvpoly_poly_lem, core_arithmetic_eq_zero_lem_1036 _ core_arithmetic_le_of_exp_norm_lem] at this
      exact (zero_ne_one this).elim

lemma core_arithmetic_prop_lem_1652 (c : Fin (𝓛.H + 1)) (g : BitHypercube 𝓛.T) (i : 𝓛.MatrixLinearNs2282) :
    𝓛.CoreArithmeticNs3616 c (𝓛.coreArithmeticDef_802 c (p.coreArithmeticDef_102 g) g (p.sum_prod_eq_of_mvpoly_poly_lem g) i) (p.coreArithmeticDef_64 c g i) := by
  rcases i with s | q | r | u
  · rcases hs : p.src (g, c, s.1) s.2 with _ | n
    · simp [CoreArithmeticNs1872.CoreArithmeticNs3616, CoreArithmeticNs1872.ConvexMeasureNs1594, CoreArithmeticNs1872.coreArithmeticDef_802, CoreArithmeticNs1872.coreArithmeticDef_944, WittSubspaceNs422.coreArithmeticDef_102, WittSubspaceNs422.coreArithmeticDef_64, hs]
    · simp [CoreArithmeticNs1872.CoreArithmeticNs3616, CoreArithmeticNs1872.ConvexMeasureNs1594, CoreArithmeticNs1872.coreArithmeticDef_802, CoreArithmeticNs1872.coreArithmeticDef_944, WittSubspaceNs422.coreArithmeticDef_102, WittSubspaceNs422.coreArithmeticDef_64, hs]
  · exact core_arithmetic_exists_lem_742 hb ok hψ c g (.inl (c, q)) (S := fun o => 𝓛.ψ p.sum_eq_lem_20 o = (g, .inl (c, q)))
      fun o => ⟨fun h => ⟨h, (core_arithmetic_eq_lem_18000 ok hψ hb).cell o g (c, q) h⟩, And.left⟩
  · exact core_arithmetic_exists_lem_742 hb ok hψ c g (.inr r) fun o => Iff.rfl
  · simp only [CoreArithmeticNs1872.CoreArithmeticNs3616, CoreArithmeticNs1872.coreArithmeticDef_802, WittSubspaceNs422.coreArithmeticDef_64, Sum.elim_inr]
    split_ifs with h
    · refine ⟨by simpa using (core_arithmetic_iff_lem_590 p hb c g (.inr u)).2 h, ?_⟩
      rintro m ⟨⟩ k
      rfl
    · exact ⟨by simpa using h ∘ (core_arithmetic_iff_lem_590 p hb c g (.inr u)).1, fun m h => nomatch h⟩
end WittSubspaceNs422

end
end PlacedTensorLiouville.PlaquetteModels
