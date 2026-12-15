module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticInj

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

lemma abs_eq_zero_lem_468 (s : F) {α : Type} (f : F → α) : cond (decide (s = 1)) (f 1) (f 0) = f s := by
  rcases (by decide : ∀ s : F, s = 0 ∨ s = 1) s with rfl | rfl <;> simp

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
    p.coreArithmeticDef_2660 w j (𝓛.ψ p.sum_eq_lem_20 o) = w (o.1, .inl o.2) j := core_arithmetic_eq_of_inj_lem_48 hψ.inj _ o

lemma core_arithmetic_eq_lem_2954 (hψ : p.CoreArithmeticNs444) (hγ : ∀ g k, γ g (.inr k) = p.convexMeasureDef_398 w y g k)
    (sl : (𝓛.IsMatrixLinearExistsPred280 × 𝓛.PolynomialRingsNs1906) × BitHypercube (𝓛.l + 1) → F) {g : BitHypercube 𝓛.T} {i : 𝓛.MatrixLinearNs2282} {n : 𝓛.MatrixLinearNs1586}
    (hi : p.coreArithmeticDef_64 c g i = some n) (li : ¬ i.isLeft) :
    𝓛.coreArithmeticDef_1004 (p.IsNormLePred22 c (γ, (𝓛.coreArithmeticDef_2722 c (p.IsZmodZmodExistsPred w 0)).1, (𝓛.coreArithmeticDef_2722 c (p.IsZmodZmodExistsPred w 1)).1) g) sl i = 𝓛.abs_sum_exists_of_deg_lem w y n := by
  funext j
  obtain s | q | r | u := i
  · simp at li
  · obtain ⟨o, ho, rfl⟩ := (core_arithmetic_iff_lem_912 hψ).1 hi
    have h := abs_eq_zero_lem_468 (j 0) fun s => p.coreArithmeticDef_2660 w (Fin.cons s (Fin.tail j)) (g, .inl (c, q))
    rw [Fin.cons_self_tail] at h
    refine Eq.trans ?_ (h.trans (ho ▸ core_arithmetic_eq_lem_24530 hψ j o))
    simp only [CoreArithmeticNs1872.coreArithmeticDef_1004, IsNormLePred22, Sum.elim_inr, Sum.elim_inl]
    cases decide (j 0 = 1) <;> rfl
  · obtain ⟨o, ho, -, rfl⟩ := (core_arithmetic_iff_lem_122 hψ).1 hi
    refine (hγ g (.inl r, j)).trans ?_
    simp only [convexMeasureDef_398, Sum.elim_inl, ← ho]
    exact core_arithmetic_eq_lem_24530 hψ j o
  · obtain ⟨-, rfl⟩ := core_arithmetic_iff_lem_570.1 hi
    obtain r | a := u
    · exact hγ g (.inr (.inl r.1), j)
    · exact hγ g (.inr (.inr a), j)

lemma core_arithmetic_eq_lem_5826 (hp : p.ConvexMeasureSitesNs2) (hψ : p.CoreArithmeticNs444) (hγ : ∀ g k, γ g (.inr k) = p.convexMeasureDef_398 w y g k)
    (sl : BitHypercube 𝓛.T → (𝓛.IsMatrixLinearExistsPred280 × 𝓛.PolynomialRingsNs1906) × BitHypercube (𝓛.l + 1) → F) {x : BitHypercube 𝓛.T → 𝓛.ConvexMeasureNs1758 → F}
    (hx : x = p.IsNormLePred22 c (γ, (𝓛.coreArithmeticDef_2722 c (p.IsZmodZmodExistsPred w 0)).1, (𝓛.coreArithmeticDef_2722 c (p.IsZmodZmodExistsPred w 1)).1)) :
    coreArithmeticDef_1132 (fun g (k : 𝓛.MatrixLinearNs2282 × ((Bool ⊕ 𝓛.WittSubspaceNs754) ⊕ BitHypercube (𝓛.l + 1))) =>
      k.2.elim (fun t => x g (.inl (.inr (k.1, t)))) (𝓛.coreArithmeticDef_1004 (x g) (sl g) k.1)) =
    propIndicator (∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.abs_sum_exists_of_deg_lem w y n) := by
  subst hx
  rw [coreArithmeticDef_1132, @supp_sum_mem_lem Val.witt_subspace_exists_lem_2]
  refine core_arithmetic_eq_lem_7614 ((core_arithmetic_prop_of_inj_lem_34 (fun i : BitHypercube 𝓛.T × 𝓛.MatrixLinearNs2282 => p.coreArithmeticDef_64 c i.1 i.2) (fun i => i.2.isLeft) 𝓛.tensorLiouvilleDef_16
    𝓛.inj_iff_lem_28 (𝓛.abs_sum_exists_of_deg_lem w y) (fun i => ?_) (fun i n hi => ?_) (fun i n hi => ?_)
    (fun i k n => core_arithmetic_eq_lem_23756 hp hψ i k) (fun i n => core_arithmetic_iff_lem_536 hp hψ i)
    fun i n hi li => core_arithmetic_eq_lem_2954 hψ hγ (sl i.1) hi li).trans ⟨fun h g s n hs => h (g, .inl s) n hs rfl, ?_⟩)
  · by_cases h : p.coreArithmeticDef_64 c i.1 i.2 = none <;> simp [IsNormLePred22, matrix_linear_prop_of_val_lem_8, h]
  · simp [IsNormLePred22, matrix_linear_prop_of_val_lem_8, hi]
  · funext k; simp [IsNormLePred22, matrix_linear_prop_of_val_lem_8, hi]
  · rintro h ⟨g, s | u⟩ n hi li
    · exact h g s n hi
    · simp at li

lemma core_arithmetic_eq_lem_18070 (hp : p.ConvexMeasureSitesNs2) (hψ : p.CoreArithmeticNs444) (hγ : ∀ g k, γ g (.inr k) = p.convexMeasureDef_398 w y g k)
    (Φ : (BitHypercube 𝓛.T → 𝓛.IsMatrixLinearExistsPred280 × 𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494) :
    𝓛.abelianHeightsDef_4 Φ (p.IsNormLePred22 c (γ, (𝓛.coreArithmeticDef_2722 c (p.IsZmodZmodExistsPred w 0)).1, (𝓛.coreArithmeticDef_2722 c (p.IsZmodZmodExistsPred w 1)).1)) =
      Φ fun g k => p.coreArithmeticDef_804 w y (g, c, k.1) k.2 := by
  let h_step_hyp_17020 : BitHypercube 𝓛.T → (𝓛.IsMatrixLinearExistsPred280 × 𝓛.PolynomialRingsNs1906) × BitHypercube (𝓛.l + 1) → F :=
    fun g k => (p.src (g, c, k.1.1) k.1.2).elim 0 (𝓛.abs_sum_exists_of_deg_lem w y) k.2
  have polynomial_rings_eq_lem_5442 : ∀ sl : BitHypercube 𝓛.T → (𝓛.IsMatrixLinearExistsPred280 × 𝓛.PolynomialRingsNs1906) × BitHypercube (𝓛.l + 1) → F,
      ((∀ g s j, p.matrix_linear_prop_of_val_lem_8 c g (.inr (.inl s, .inl true)) = 0 → sl g (s, j) = 0) ∧
        ∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.abs_sum_exists_of_deg_lem w y n) ↔ sl = h_step_hyp_17020 := fun sl => by
    constructor
    · rintro ⟨h0, h1⟩
      funext g ⟨s, j⟩
      rcases hs : p.src (g, c, s.1) s.2 with _ | n <;> simp only [h_step_hyp_17020, hs]
      · exact h0 g s j (by simp [matrix_linear_prop_of_val_lem_8, core_arithmetic_iff_lem_310, hs])
      · exact congrFun (h1 g s n hs) j
    · rintro rfl
      refine ⟨fun g s j h => ?_, fun g s n hs => by simp only [h_step_hyp_17020, hs]; rfl⟩
      rcases hs : p.src (g, c, s.1) s.2 with _ | n
      · simp only [h_step_hyp_17020, hs]; rfl
      · simp [matrix_linear_prop_of_val_lem_8, core_arithmetic_iff_lem_310, hs] at h
  unfold CoreArithmeticNs1872.abelianHeightsDef_4
  refine (sum_congr rfl fun sl _ => ?_).trans (sum_exists_lem_338 h_step_hyp_17020 fun sl => Φ fun g k =>
    k.2.elim (p.artin_galois_le_lem_820 (g, c, k.1)) fun s => sl g ((k.1, s.1), s.2))
  rw [core_arithmetic_eq_lem_5826 hp hψ hγ sl rfl, ← mul_assoc, tensor_liouville_eq_zero_lem_10, ← core_arithmetic_eq_lem_7614 (polynomial_rings_eq_lem_5442 sl)]
  rfl
end WittSubspaceNs422

end
end PlacedTensorLiouville.PlaquetteModels
