module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3446Part2
public import Proofs.ArtinGalois.CurveReductionArtinGalois1046
import all Proofs.ArtinGalois.CurveReductionArtinGalois1046

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

section Size
variable {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b g r m : ℕ}
include hG

private theorem convex_measure_le_lem_2342 (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) : r * m + 1 ≤ G^[i + 2] b :=
  hG.combinatorics_graph_le_lem_26 (hG.tensor_liouville_le_lem_8 hr hm)

private theorem artin_galois_le_lem_108 (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) : artinGaloisDef_1046 r m ≤ G^[i + 3] b :=
  hG.combinatorics_graph_le_lem_32 (hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i) (by norm_num)) (convex_measure_le_lem_2342 hG hr hm))

private theorem artin_galois_le_lem_1404 (hm : m ≤ G^[i] b) : artinGaloisDef_356 m ≤ G^[i + 4] b :=
  hG.log_le_lem_14 (hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i) (x := 4) (by norm_num)) (hG.up hm (by omega)))
    (hG.combinatorics_graph_le_lem_30 (i := i + 1) (x := 2) (by norm_num))

private theorem artin_galois_le_lem_454 (hg : g ≤ G^[i] b) (hm : m ≤ G^[i] b) : (8 * g - 8) * m ≤ G^[i + 4] b :=
  hG.tensor_liouville_le_lem_8 (core_arithmetic_le_lem_3288 hG hg) (hG.up hm (by omega))

private theorem artin_galois_le_lem_614 (hg : g ≤ G^[i] b) (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) :
    artinGaloisDef_1220 g r m ≤ G^[i + 6] b := by
  have h₃ : 3 * m + 2 ≤ G^[i + 4] b :=
    hG.log_le_lem_14 (hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i) (x := 3) (by norm_num)) (hG.up hm (by omega)))
      (hG.combinatorics_graph_le_lem_30 (i := i + 1) (x := 2) (by norm_num))
  have hp : (8 * g - 8) * m * (r * m + 1) ≤ G^[i + 5] b :=
    hG.tensor_liouville_le_lem_8 (artin_galois_le_lem_454 hG hg hm) (hG.up (convex_measure_le_lem_2342 hG hr hm) (by omega))
  exact hG.log_le_lem_14 (hG.up h₃ (by omega)) hp

private theorem artin_galois_le_lem_1188 (hg : g ≤ G^[i] b) (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) :
    4 * artinGaloisDef_1220 g r m ≤ G^[i + 7] b :=
  hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i + 4) (by norm_num)) (artin_galois_le_lem_614 hG hg hr hm)

private theorem artin_galois_le_lem_2578 {Γ : Type} (hg : g ≤ G^[i] b) (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b)
    (t : AbsStruct32 g Γ r m) : IsAbsLtPred20 t ≤ G^[i + 7] b := by
  rcases t with _ | k | _ | _ | _ | ⟨j, l, e⟩
  · show 4 ≤ G^[i + 7] b
    exact hG.combinatorics_graph_le_lem_30 (i := i + 5) (by norm_num)
  · show k.1.1 ≤ G^[i + 7] b
    exact hG.up (exp_le_lem_82 hG hg k.1) (by omega)
  · show 40 ≤ G^[i + 7] b
    exact hG.combinatorics_graph_le_lem_30 (i := i + 5) (by norm_num)
  · show artinGaloisDef_1046 r m ≤ G^[i + 7] b
    exact hG.up (artin_galois_le_lem_108 hG hr hm) (by omega)
  · show 4 * artinGaloisDef_1220 g r m ≤ G^[i + 7] b
    exact artin_galois_le_lem_1188 hG hg hr hm
  · have he : e.1 + 1 ≤ G^[i + 4] b := (Nat.succ_le_of_lt e.2).trans (artin_galois_le_lem_454 hG hg hm)
    fin_cases j
    · show artinGaloisDef_356 m ≤ G^[i + 7] b
      exact hG.up (artin_galois_le_lem_1404 hG hm) (by omega)
    · show artinGaloisDef_356 m + (e.1 + 1) * artinGaloisDef_1046 r m ≤ G^[i + 7] b
      exact hG.up (hG.log_le_lem_14 (hG.up (artin_galois_le_lem_1404 hG hm) (by omega))
        (hG.tensor_liouville_le_lem_8 he (hG.up (artin_galois_le_lem_108 hG hr hm) (by omega)))) (by omega)
    · show IsArtinGaloisLePred108 g r m e.1 ≤ G^[i + 7] b
      exact hG.combinatorics_graph_le_lem_32 (hG.combinatorics_graph_le_lem_32 (artin_galois_le_lem_1188 hG hg hr hm))

private theorem card_le_lem_1026 {Γ : Type} (hg : g ≤ G^[i] b) (hΓ : Nat.card Γ ≤ G^[i] b) (hr : r ≤ G^[i] b)
    (hm : m ≤ G^[i] b) : Nat.card (AbsStruct32 g Γ r m) ≤ G^[i + 12] b := by
  have h₃ : Nat.card (Fin 3) ≤ G^[i + 2] b := hG.card_le_lem_784 (hG.combinatorics_graph_le_lem_30 (i := i) (by norm_num))
  have hr' : Nat.card (Fin r) ≤ G^[i + 4] b := hG.card_le_lem_784 (hG.up hr (by omega))
  have hA : Nat.card (Γ × Fin 3) ≤ G^[i + 3] b := hG.card_le_lem_482 (hG.up hΓ (by omega)) h₃
  have hE : Nat.card (Fin ((8 * g - 8) * m)) ≤ G^[i + 4] b := hG.card_le_lem_784 (artin_galois_le_lem_454 hG hg hm)
  have hF : Nat.card (Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 6] b :=
    hG.card_le_lem_482 (hG.up h₃ (by omega)) (hG.card_le_lem_482 hr' hE)
  have hC : Nat.card (Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 7] b :=
    hG.card_le_lem_396 (hG.up hr' (by omega)) hF
  have hU : Nat.card (Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 8] b :=
    hG.card_le_lem_396 (hG.card_le_lem_34 (i := i + 6)) hC
  have h₂ : Nat.card (Fin 2 ⊕ Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 9] b :=
    hG.card_le_lem_396 (hG.card_le_lem_784 (hG.combinatorics_graph_le_lem_30 (i := i + 6) (by norm_num))) hU
  have hB : Nat.card (CoreArithmeticStruct508 g ⊕ Fin 2 ⊕ Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤
      G^[i + 11] b :=
    hG.card_le_lem_396 (card_le_lem_1050 hG hg) (hG.up h₂ (by omega))
  exact hG.card_le_lem_396 (hG.up hA (by omega)) hB

end Size
theorem CardStruct140 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b g : ℕ} (hg : 2 ≤ g) (Γ : Type) [Fintype Γ]
    (base : Fin 2 → Γ) (r m : ℕ) (hm : 0 < m) (hg' : g ≤ G^[i] b) (hΓ : Nat.card Γ ≤ G^[i] b) (hr : r ≤ G^[i] b)
    (hm' : m ≤ G^[i] b) :
    ∃ (CoreArithmeticStepNs2 : Type) (_ : Fintype CoreArithmeticStepNs2) (wt : CoreArithmeticStepNs2 → ℕ) (matrix_linear_lt_lem_62 : ∀ t, 0 < wt t) (sec : Γ → Fin 3 → CoreArithmeticStepNs2)
      (prop_fld_1860 : ∀ c j, wt (sec c j) = 4) (inf : Fin 2 → CoreArithmeticStepNs2) (prop_fld_1358 : ∀ j, wt (inf j) = 40)
      (β : CoreArithmeticNs2576 ⟨g, hg, Γ, base, CoreArithmeticStepNs2, wt, matrix_linear_lt_lem_62, sec, prop_fld_1860, inf, prop_fld_1358⟩) (basis : CoreArithmeticStruct508 g → CoreArithmeticStepNs2)
      (prop_fld_62 : ∀ i, wt (basis i) = i.1.1), β.r = r ∧ β.d = m ∧
        ArtinGaloisNs502.MatrixLinearNs220 ⟨⟨g, hg, Γ, base, CoreArithmeticStepNs2, wt, matrix_linear_lt_lem_62, sec, prop_fld_1860, inf, prop_fld_1358⟩, β, basis, prop_fld_62⟩ ∧
        ArtinGaloisNs502.CoreArithmeticNs3446 ⟨⟨g, hg, Γ, base, CoreArithmeticStepNs2, wt, matrix_linear_lt_lem_62, sec, prop_fld_1860, inf, prop_fld_1358⟩, β, basis, prop_fld_62⟩
          (G^[i + 30] b) := by
  classical
  let σ : WittSubspaceNs8 := ⟨g, hg, Γ, base, AbsStruct32 g Γ r m, IsAbsLtPred20, abs_lt_lem_140, fun c j => .inl (c, j),
    fun _ _ => rfl, fun j => .inr (.inr (.inl j)), fun _ => rfl⟩
  let β : CoreArithmeticNs2576 σ :=
    { r := r, d := m, d_pos := hm, m := r * m + 1, M := artinGaloisDef_1220 g r m
      eta := .inr (.inr (.inr (.inl ())))
      prop_fld_1804 := by change artinGaloisDef_1046 r m + 1 = _; unfold artinGaloisDef_1046; omega
      top := fun i e => .inr (.inr (.inr (.inr (.inr (0, i, e)))))
      bot := fun i e => .inr (.inr (.inr (.inr (.inr (1, i, e)))))
      submodule_eq_zero_of_abs_lem := fun _ _ => rfl
      val_fld_4172 := fun i => .inr (.inr (.inr (.inr (.inl i))))
      prop_fld_124 := fun _ => rfl
      val_fld_888 := fun i e => .inr (.inr (.inr (.inr (.inr (2, i, e)))))
      prop_fld_14 := fun _ e => (artin_galois_le_lem_234 e.2).2 }
  have aux : ∀ l, β.IsAbsPropPred48 l = .inr (.inr l) := by
    rintro (_ | _ | _ | ⟨j, i, e⟩)
    · rfl
    · rfl
    · rfl
    · fin_cases j <;> rfl
  have size : ArtinGaloisNs502.CoreArithmeticNs3446 ⟨σ, β, fun i => .inr (.inl i), fun _ => rfl⟩ (G^[i + 30] b) :=
    ⟨⟨hG.up hg' (by omega), hG.up hΓ (by omega), hG.up (card_le_lem_1026 hG hg' hΓ hr hm') (by omega),
        fun t => hG.up (artin_galois_le_lem_2578 hG hg' hr hm' t) (by omega)⟩,
      ⟨hG.up hr (by omega), hG.up hm' (by omega), hG.up (convex_measure_le_lem_2342 hG hr hm') (by omega),
        hG.up (artin_galois_le_lem_614 hG hg' hr hm') (by omega)⟩⟩
  refine ⟨σ.CoreArithmeticStepNs2, σ.val_fld_4498, σ.wt, σ.matrix_linear_lt_lem_62, σ.s, σ.prop_fld_1860, σ.inf, σ.prop_fld_1358, β, fun i => .inr (.inl i), fun _ => rfl,
    rfl, rfl, ⟨⟨?_, fun _ _ => le_rfl, fun _ e => (artin_galois_le_lem_234 e.2).1⟩, ⟨?_, ?_⟩, ?_, ?_⟩, size⟩
  · exact Nat.le_succ _
  · intro l l' h
    rw [aux, aux] at h
    exact Sum.inr_injective (Sum.inr_injective h)
  · intro c j l
    rw [aux]
    exact Sum.inr_ne_inl
  · rintro (⟨c, j⟩ | i) (⟨c', j'⟩ | i') h <;> simp_all [σ]
  · intro l i
    rw [aux]
    exact fun h => Sum.inr_ne_inl (Sum.inr_injective h)

end Arithmetic2.CurveReduction
