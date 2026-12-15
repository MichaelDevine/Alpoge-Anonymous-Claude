module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticInjPart2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def CoreArithmeticNs1872.abs_sum_exists_of_deg_lem (𝓛 : CoreArithmeticNs1872) (w : BitHypercube 𝓛.T × (𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.matrix_linear_prop_lem_860) → ArtinGaloisJoinNs (𝓛.l + 1))
    (y : BitHypercube 𝓛.T × Fin 𝓛.ArtinGaloisNs2632 → ArtinGaloisJoinNs (𝓛.l + 1)) (n : 𝓛.MatrixLinearNs1586) : ArtinGaloisJoinNs (𝓛.l + 1) :=
  n.2.elim (fun q => w (n.1, .inl q)) (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))

namespace WittSubspaceNs422
variable {𝓛 : CoreArithmeticNs1872} (p : WittSubspaceNs422 𝓛) (w : BitHypercube 𝓛.T × (𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.matrix_linear_prop_lem_860) → ArtinGaloisJoinNs (𝓛.l + 1))
  (y : BitHypercube 𝓛.T × Fin 𝓛.ArtinGaloisNs2632 → ArtinGaloisJoinNs (𝓛.l + 1))

def coreArithmeticDef_2660 (j : BitHypercube (𝓛.l + 1)) : BitHypercube 𝓛.T × (𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.CombinatoricsGraphNs470) → F :=
  IsSumEqZeroPred6 (fun _ => 1) (𝓛.ψ p.sum_eq_lem_20) fun o => w (o.1, .inl o.2) j
def IsZmodZmodExistsPred (s : F) : 𝓛.MatrixLinearNs1282 := fun g k => p.coreArithmeticDef_2660 w (Fin.cons s k.2) (g, .inl k.1)
def convexMeasureDef_398 (g : BitHypercube 𝓛.T) (k : 𝓛.coreArithmeticDef_2472 × BitHypercube (𝓛.l + 1)) : F :=
  k.1.elim (fun r => p.coreArithmeticDef_2660 w k.2 (g, .inr r)) (Sum.elim (fun r => y (g, r) k.2) fun a => w (g, .inr a) k.2)
def coreArithmeticDef_804 (j : 𝓛.coreArithmeticDef_770) : 𝓛.coreArithmeticDef_382 → F := Sum.elim (p.artin_galois_le_lem_820 j) fun s => (p.src j s.1).elim 0 (𝓛.abs_sum_exists_of_deg_lem w y) s.2

variable {p w y} {c : Fin (𝓛.H + 1)} {γ : 𝓛.MatrixLinearNs556}

lemma core_arithmetic_eq_lem_24530 (hψ : p.CoreArithmeticNs444) (j : BitHypercube (𝓛.l + 1)) (o : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170) :
    p.coreArithmeticDef_2660 w j (𝓛.ψ p.sum_eq_lem_20 o) = w (o.1, .inl o.2) j :=
  core_arithmetic_eq_of_inj_lem_48 hψ.inj _ o

lemma core_arithmetic_eq_lem_2954 (hψ : p.CoreArithmeticNs444) (hγ : ∀ g k, γ g (.inr k) = p.convexMeasureDef_398 w y g k)
    (sl : (𝓛.IsMatrixLinearExistsPred280 × 𝓛.PolynomialRingsNs1906) × BitHypercube (𝓛.l + 1) → F) {g : BitHypercube 𝓛.T} {i : 𝓛.MatrixLinearNs2282} {n : 𝓛.MatrixLinearNs1586}
    (hi : p.coreArithmeticDef_64 c g i = some n) (li : ¬ i.isLeft) :
    𝓛.coreArithmeticDef_1004 (p.IsNormLePred22 c (γ, (𝓛.coreArithmeticDef_2722 c (p.IsZmodZmodExistsPred w 0)).1, (𝓛.coreArithmeticDef_2722 c (p.IsZmodZmodExistsPred w 1)).1) g) sl i = 𝓛.abs_sum_exists_of_deg_lem w y n := by
  rcases i with s | q | r | u
  · exact absurd rfl li
  · obtain ⟨o, ho, rfl⟩ := (core_arithmetic_iff_lem_912 hψ).1 hi
    funext j
    have e : ∀ s, p.coreArithmeticDef_2660 w (Fin.cons s (Fin.tail j)) (g, .inl (c, q)) =
        w (o.1, .inl o.2) (Fin.cons s (Fin.tail j)) := fun s => by rw [← ho, core_arithmetic_eq_lem_24530 hψ]
    conv_rhs => rw [← Fin.cons_self_tail j]
    rcases @core_arithmetic_eq_zero_lem_560 Val.witt_subspace_exists_lem_2 (j 0) with h | h <;> simp [CoreArithmeticNs1872.coreArithmeticDef_1004, WittSubspaceNs422.IsNormLePred22, CoreArithmeticNs1872.coreArithmeticDef_2722, IsZmodZmodExistsPred, CoreArithmeticNs1872.abs_sum_exists_of_deg_lem, h, e]
  · obtain ⟨o, ho, -, rfl⟩ := (core_arithmetic_iff_lem_122 hψ).1 hi
    funext j
    simp [CoreArithmeticNs1872.coreArithmeticDef_1004, WittSubspaceNs422.IsNormLePred22, hγ, convexMeasureDef_398, CoreArithmeticNs1872.abs_sum_exists_of_deg_lem, ← ho, core_arithmetic_eq_lem_24530 hψ]
  · obtain ⟨-, rfl⟩ := core_arithmetic_iff_lem_570.1 hi
    funext j
    rcases u with u | a <;> simp [CoreArithmeticNs1872.coreArithmeticDef_1004, WittSubspaceNs422.IsNormLePred22, hγ, convexMeasureDef_398, CoreArithmeticNs1872.abs_sum_exists_of_deg_lem]

lemma core_arithmetic_eq_lem_5826 (hp : p.ConvexMeasureSitesNs2) (hψ : p.CoreArithmeticNs444) (hγ : ∀ g k, γ g (.inr k) = p.convexMeasureDef_398 w y g k)
    (sl : BitHypercube 𝓛.T → (𝓛.IsMatrixLinearExistsPred280 × 𝓛.PolynomialRingsNs1906) × BitHypercube (𝓛.l + 1) → F) {x : BitHypercube 𝓛.T → 𝓛.ConvexMeasureNs1758 → F}
    (hx : x = p.IsNormLePred22 c (γ, (𝓛.coreArithmeticDef_2722 c (p.IsZmodZmodExistsPred w 0)).1, (𝓛.coreArithmeticDef_2722 c (p.IsZmodZmodExistsPred w 1)).1)) :
    coreArithmeticDef_1132 (fun g (k : 𝓛.MatrixLinearNs2282 × ((Bool ⊕ 𝓛.WittSubspaceNs754) ⊕ BitHypercube (𝓛.l + 1))) =>
      k.2.elim (fun t => x g (.inl (.inr (k.1, t)))) (𝓛.coreArithmeticDef_1004 (x g) (sl g) k.1)) =
    propIndicator (∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.abs_sum_exists_of_deg_lem w y n) := by
  subst hx
  rw [coreArithmeticDef_1132, @supp_sum_mem_lem Val.witt_subspace_exists_lem_2]
  apply core_arithmetic_eq_lem_7614
  refine (core_arithmetic_prop_of_inj_lem_34 (fun i : BitHypercube 𝓛.T × 𝓛.MatrixLinearNs2282 => p.coreArithmeticDef_64 c i.1 i.2) (fun i => i.2.isLeft) 𝓛.tensorLiouvilleDef_16
    𝓛.inj_iff_lem_28 (𝓛.abs_sum_exists_of_deg_lem w y) ?_ ?_ ?_ ?_ ?_ ?_).trans ?_
  · intro i; by_cases h : p.coreArithmeticDef_64 c i.1 i.2 = none <;> simp [WittSubspaceNs422.IsNormLePred22, WittSubspaceNs422.matrix_linear_prop_of_val_lem_8, h]
  · intro i n hn; simp [WittSubspaceNs422.IsNormLePred22, WittSubspaceNs422.matrix_linear_prop_of_val_lem_8, hn]
  · intro i n hn; funext k; simp [WittSubspaceNs422.IsNormLePred22, WittSubspaceNs422.matrix_linear_prop_of_val_lem_8, hn]
  · exact fun i k n hi hk e => core_arithmetic_eq_lem_23756 hp hψ i k hi hk e
  · exact fun i n hi => core_arithmetic_iff_lem_536 hp hψ i hi
  · exact fun i n hi li => core_arithmetic_eq_lem_2954 hψ hγ (sl i.1) hi li
  · constructor
    · intro h g s n hs; exact h (g, .inl s) n hs rfl
    · rintro h ⟨g, s | s⟩ n hn hl
      · exact h g s n hn
      · simp at hl

lemma core_arithmetic_eq_lem_18070 (hp : p.ConvexMeasureSitesNs2) (hψ : p.CoreArithmeticNs444) (hγ : ∀ g k, γ g (.inr k) = p.convexMeasureDef_398 w y g k)
    (Φ : (BitHypercube 𝓛.T → 𝓛.IsMatrixLinearExistsPred280 × 𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494) :
    𝓛.abelianHeightsDef_4 Φ (p.IsNormLePred22 c (γ, (𝓛.coreArithmeticDef_2722 c (p.IsZmodZmodExistsPred w 0)).1, (𝓛.coreArithmeticDef_2722 c (p.IsZmodZmodExistsPred w 1)).1)) =
      Φ fun g k => p.coreArithmeticDef_804 w y (g, c, k.1) k.2 := by
  set h_step_hyp_17020 : BitHypercube 𝓛.T → (𝓛.IsMatrixLinearExistsPred280 × 𝓛.PolynomialRingsNs1906) × BitHypercube (𝓛.l + 1) → F :=
    fun g s => (p.src (g, c, s.1.1) s.1.2).elim 0 (𝓛.abs_sum_exists_of_deg_lem w y) s.2 with h_step_hyp_41492
  unfold CoreArithmeticNs1872.abelianHeightsDef_4
  calc _ = ∑ sl : BitHypercube 𝓛.T → (𝓛.IsMatrixLinearExistsPred280 × 𝓛.PolynomialRingsNs1906) × BitHypercube (𝓛.l + 1) → F, propIndicator (sl = h_step_hyp_17020) *
        Φ (fun g q => q.2.elim (fun k => p.artin_galois_le_lem_820 (g, c, q.1) k) fun s => sl g ((q.1, s.1), s.2)) := by
        refine Finset.sum_congr rfl fun sl _ => ?_
        rw [core_arithmetic_eq_lem_5826 hp hψ hγ sl rfl, ← mul_assoc, tensor_liouville_eq_zero_lem_10]
        congr 1
        apply core_arithmetic_eq_lem_7614
        constructor
        · rintro ⟨h0, h1⟩
          funext g ⟨s, j⟩
          cases hs : p.src (g, c, s.1) s.2 with
          | none => simpa [h_step_hyp_41492, hs] using h0 g s j (by simp [WittSubspaceNs422.IsNormLePred22, WittSubspaceNs422.matrix_linear_prop_of_val_lem_8, core_arithmetic_iff_lem_310, hs])
          | some n => simpa [h_step_hyp_41492, hs] using congrFun (h1 g s n hs) j
        · rintro rfl
          refine ⟨fun g s j h => ?_, fun g s n hs => ?_⟩
          · cases hs : p.src (g, c, s.1) s.2 with
            | none => simp [h_step_hyp_41492, hs]
            | some n => simp [WittSubspaceNs422.IsNormLePred22, WittSubspaceNs422.matrix_linear_prop_of_val_lem_8, core_arithmetic_iff_lem_310, hs] at h
          · funext j; simp [h_step_hyp_41492, hs]
    _ = _ := by rw [sum_exists_lem_338]; rfl
end WittSubspaceNs422

end
end PlacedTensorLiouville.PlaquetteModels
