module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs1872
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
noncomputable section

lemma core_arithmetic_eq_of_inj_lem_24 {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) {j : J} {p : P} (h : ν j = p) :
    IsSumEqZeroPred6 (fun _ => 1) ν v p = v j := by
  subst h
  simp only [IsSumEqZeroPred6, true_and, hν.eq_iff]
  exact sum_exists_lem_338 j v
lemma core_arithmetic_eq_zero_lem_1036 {J P : Type} [Fintype J] {ν : J → P} (v : J → F) {p : P} (h : ¬ ∃ j, ν j = p) :
    IsSumEqZeroPred6 (fun _ => 1) ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [core_arithmetic_eq_zero_lem_742 fun e => h ⟨j, e.2⟩, zero_mul]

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
  have act : ∀ i, (propIndicator (𝓛.ConvexMeasureNs1594 c (d i)) : F) = p.matrix_linear_prop_of_val_lem_8 c g (.inr (i, .inl true)) := fun i =>
    core_arithmetic_eq_lem_7614 (by simp [(h i).1])
  have key : (∀ i, y (.inr (i, .inl true)) = p.matrix_linear_prop_of_val_lem_8 c g (.inr (i, .inl true))) →
      ∀ k, 𝓛.coreArithmeticDef_38 c (p.coreArithmeticDef_102 g) d y k = p.matrix_linear_prop_of_val_lem_8 c g k := by
    rintro e (k | ⟨i, (_ | _) | t⟩)
    · rfl
    · simp [CoreArithmeticNs1872.coreArithmeticDef_38, e, matrix_linear_prop_of_val_lem_8, tensor_liouville_eq_zero_lem_10, and_comm]
    · exact act i
    · simp only [CoreArithmeticNs1872.coreArithmeticDef_38, e, matrix_linear_prop_of_val_lem_8, Sum.elim_inr, Sum.elim_inl]
      rcases hi : p.coreArithmeticDef_64 c g i with _ | m
      · simp
      · simp [(h i).2 m hi]
  exact ⟨fun H k => (H k).trans (key (fun i => (H _).trans (act i)) k),
    fun H k => (H k).trans (key (fun i => H _) k).symm⟩

variable (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
include hb

lemma core_arithmetic_iff_lem_592 (c : Fin (𝓛.H + 1)) : matrixDef_726 (normDef_18 𝓛.b c) = c := abs_le_lem_134 (c.2.trans_le hb)

lemma core_arithmetic_iff_lem_590 (c : Fin (𝓛.H + 1)) (g : BitHypercube 𝓛.T) (u : 𝓛.ArtinGaloisNs452) :
    𝓛.ConvexMeasureNs1594 c (𝓛.coreArithmeticDef_798 (p.coreArithmeticDef_102 g) g u) ↔ p.IsCoreArithmeticExistsPred54 (g, u) = some c := by
  simp only [CoreArithmeticNs1872.ConvexMeasureNs1594, CoreArithmeticNs1872.coreArithmeticDef_798, coreArithmeticDef_102, Sum.elim_inl, Sum.elim_inr]
  rcases p.IsCoreArithmeticExistsPred54 (g, u) with _ | c'
  · simp
  · simp only [Option.elim_some, Option.elim_none, true_and, Option.some.injEq]
    refine ⟨fun e => Fin.ext ?_, fun e => e ▸ rfl⟩
    rw [← core_arithmetic_iff_lem_592 hb c, ← core_arithmetic_iff_lem_592 hb c']; exact congrArg matrixDef_726 e

variable {p} (ok : p.ConvexMeasureSitesNs2)
include ok

omit hb in
lemma core_arithmetic_eq_lem_21220 (g : BitHypercube 𝓛.T) (q : 𝓛.coreArithmeticDef_1170) (t : Fin 𝓛.b) : p.coreArithmeticDef_102 g (.inr (.inl q, some t)) = p.sum_eq_lem_20 (g, q) t := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 g q)
  simp [coreArithmeticDef_102, sum_eq_lem_20, e]

lemma core_arithmetic_lt_lem_506 (o : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170) (c : Fin (𝓛.H + 1)) : matrixDef_726 (p.sum_eq_lem_20 o) = c ↔ p.IsCoreArithmeticExistsPred54 (o.1, .inl o.2) = some c := by
  obtain ⟨c', e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 o.1 o.2)
  simp [sum_eq_lem_20, e, core_arithmetic_iff_lem_592 hb, Fin.ext_iff]
lemma abs_le_lem_2398 (c : Fin (𝓛.H + 1)) : #{o | matrixDef_726 (p.sum_eq_lem_20 o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  simpa only [core_arithmetic_lt_lem_506 hb ok] using ok.2.2.2.2 c
lemma core_arithmetic_lt_lem_382 (o : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170) : matrixDef_726 (p.sum_eq_lem_20 o) < 𝓛.H + 1 := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 o.1 o.2)
  rw [(core_arithmetic_lt_lem_506 hb ok o c).2 e]; exact c.2

variable (hψ : 𝓛.IsInjAbsLePred4)
include hψ

lemma core_arithmetic_exists_lem_742 (c : Fin (𝓛.H + 1)) (g : BitHypercube 𝓛.T) (a : 𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.CombinatoricsGraphNs470) {S : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170 → Prop}
    {_ : Decidable (∃ o, S o)} (hS : ∀ o, S o ↔ 𝓛.ψ p.sum_eq_lem_20 o = (g, a) ∧ p.IsCoreArithmeticExistsPred54 (o.1, .inl o.2) = some c) :
    𝓛.CoreArithmeticNs3616 c (fun k => p.sum_prod_eq_of_mvpoly_poly_lem g (a, k))
      (if h : ∃ o, S o then some (h.choose.1, .inl h.choose.2) else none) := by
  have inj := (hψ p.sum_eq_lem_20 (abs_le_lem_2398 hb ok) (core_arithmetic_lt_lem_382 hb ok)).1
  have core_arithmetic_le_of_exp_norm_lem : ∀ o, 𝓛.ψ p.sum_eq_lem_20 o = (g, a) → (fun k => p.sum_prod_eq_of_mvpoly_poly_lem g (a, k)) = 𝓛.coreArithmeticDef_798 (p.coreArithmeticDef_102 o.1) o.1 (.inl o.2) :=
    fun o e => funext fun k => core_arithmetic_eq_of_inj_lem_24 inj _ e
  split_ifs with h
  · obtain ⟨e, e'⟩ := (hS _).1 h.choose_spec
    rw [core_arithmetic_le_of_exp_norm_lem _ e]
    refine ⟨by simpa using (p.core_arithmetic_iff_lem_590 hb ..).2 e', ?_⟩
    rintro _ ⟨⟩ k; rfl
  · refine ⟨⟨fun a' => ?_, fun e => absurd rfl e⟩, nofun⟩
    by_cases h' : ∃ o, 𝓛.ψ p.sum_eq_lem_20 o = (g, a)
    · obtain ⟨o, e⟩ := h'
      rw [core_arithmetic_le_of_exp_norm_lem o e] at a'
      exact absurd ⟨o, (hS o).2 ⟨e, (p.core_arithmetic_iff_lem_590 hb ..).1 a'⟩⟩ h
    · exact absurd ((core_arithmetic_eq_zero_lem_1036 _ h').symm.trans a'.1) zero_ne_one

lemma core_arithmetic_prop_lem_1652 (c : Fin (𝓛.H + 1)) (g : BitHypercube 𝓛.T) (i : 𝓛.MatrixLinearNs2282) :
    𝓛.CoreArithmeticNs3616 c (𝓛.coreArithmeticDef_802 c (p.coreArithmeticDef_102 g) g (p.sum_prod_eq_of_mvpoly_poly_lem g) i) (p.coreArithmeticDef_64 c g i) := by
  rcases i with s | q | r | u
  · simp only [CoreArithmeticNs1872.CoreArithmeticNs3616, CoreArithmeticNs1872.ConvexMeasureNs1594, CoreArithmeticNs1872.coreArithmeticDef_802, CoreArithmeticNs1872.coreArithmeticDef_944, coreArithmeticDef_102, coreArithmeticDef_64, Sum.elim_inl, Sum.elim_inr]
    rcases p.src (g, c, s.1) s.2 with _ | n <;> simp
  · simp only [CoreArithmeticNs1872.coreArithmeticDef_802, coreArithmeticDef_64, Sum.elim_inr, Sum.elim_inl]
    exact core_arithmetic_exists_lem_742 hb ok hψ c g (.inl (c, q)) fun o => ⟨fun e => ⟨e, (core_arithmetic_lt_lem_506 hb ok o c).1
      ((hψ p.sum_eq_lem_20 (abs_le_lem_2398 hb ok) (core_arithmetic_lt_lem_382 hb ok)).2 o g _ e)⟩, And.left⟩
  · simp only [CoreArithmeticNs1872.coreArithmeticDef_802, coreArithmeticDef_64, Sum.elim_inr, Sum.elim_inl]
    exact core_arithmetic_exists_lem_742 hb ok hψ c g (.inr r) fun o => Iff.rfl
  · simp only [CoreArithmeticNs1872.CoreArithmeticNs3616, CoreArithmeticNs1872.coreArithmeticDef_802, coreArithmeticDef_64, Sum.elim_inr, p.core_arithmetic_iff_lem_590 hb]
    split_ifs with e
    · refine ⟨by simp [e], ?_⟩
      rintro _ ⟨⟩ k; rfl
    · simp [e]
end WittSubspaceNs422

end
end PlacedTensorLiouville.PlaquetteModels
