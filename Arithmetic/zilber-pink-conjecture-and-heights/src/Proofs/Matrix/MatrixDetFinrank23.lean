import Proofs.Matrix.MatrixFinrankPrime
import Proofs.Complex.DetComplexLe
import Proofs.Polynomial.PolyAevalEvalLe
import Proofs.Derivation.DerivationMvpolyMatrix81
import Proofs.Polynomial.PolyMatrixDetLe6
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix60

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs301
open aux_sym_6671 AuxNs4961 AuxNs5415 Matrix
open aux_sym_6671.Top (AuxNs3660)
open aux_sym_10278 (AuxNs363)
abbrev aux_sym_6835 (R : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ R, P c
variable (S : aux_sym_10109) (D D' : AuxStruct54) (U₀ : aux_sym_5898 D.n) (h_step_45381 : aux_sym_5898 D'.n) (n s a R : ℕ)

def auxDef_2994 := aux_sym_2926 fun h : aux_sym_2639.mvpolyComplexEvalDef_34 => h n
def auxDef_3346 := aux_sym_2926 fun h : aux_sym_2639.mvpolyComplexNormDef_7 => h n
def auxDef_3943 := aux_sym_2926 fun h : aux_sym_2639.auxDef_9967 => h n
def auxDef_5602 := aux_sym_2926 fun h : aux_sym_2639.intermediateFieldFinrankRingHomDef => h n
def auxDef_7797 := aux_sym_2926 fun h : aux_sym_2639.complexSumDef_51 => h n s
def auxDef_8827 := aux_sym_2926 fun _ : True => aux_sym_2902.aux_sym_5562.aux_decl_255 n
def auxDef_8692 := aux_sym_2926 fun h : aux_sym_2639.auxDef_3471 => h D
def auxDef_3194 := aux_sym_2926 fun h : aux_sym_2639.auxDef_1770 => h D
def auxDef_11326 := aux_sym_2926 fun h : aux_sym_2639.auxDef_7256 => h D
def auxDef_4634 := aux_sym_2926 fun h : aux_sym_2639.auxDef_1313 S => h D
def auxDef_6079 := aux_sym_2926 fun h : aux_sym_2639.auxDef_927 S => h D
def auxDef_13337 := aux_sym_2926 fun h : aux_sym_2639.auxDef_4046 ∧ AuxNs363 D => h.1 D h.2
def auxDef_4929 := aux_sym_2926 fun h : aux_sym_2639.auxDef_3701 ∧ AuxNs363 D => h.1 D h.2
def auxDef_12875 := aux_sym_2926 fun h : aux_sym_2639.logDef_29 S ∧ AuxNs363 D => h.1 D h.2
def auxDef_602 := aux_sym_2926 fun h : aux_sym_2639.auxDef_13383 S ∧ AuxNs363 D => h.1 D h.2
def auxDef_11930 := aux_sym_2926 fun h : aux_sym_2639.auxDef_3293 S ∧ AuxNs363 D => h.1 D h.2
def auxDef_10661 := aux_sym_2926 fun h : aux_sym_2639.auxDef_388 S ∧ AuxNs363 D => h.1 D h.2
def auxDef_13696 := aux_sym_2926 fun h : aux_sym_6929.polyComplexDef_4 ∧ W.auxDef_194 D => h.1 D h.2
def auxDef_9547 := aux_sym_2926 fun h : aux_sym_6929.numberFieldFinrankComplexDef_4 ∧ W.auxDef_194 D => h.1 D h.2 n
def auxDef_1148 := aux_sym_3268 fun h : aux_sym_2639.auxDef_11442 ∧ W.auxDef_194 D => h.1 D h.2
def auxDef_12880 := aux_sym_2926 fun h : aux_sym_10278.AuxNs1720 => h n
def auxDef_7915 := aux_sym_2926 fun h : aux_sym_10278.auxDef_11313 => h n
def auxDef_6130 := aux_sym_2926 fun h : aux_sym_10278.auxDef_7120 => h n
def auxDef_2249 := aux_sym_2926 fun h : W.AuxNs3175 => h n
def auxDef_4108 := aux_sym_2926 fun h : aux_sym_9728.auxDef_1718 S => h n
def auxDef_10854 := aux_sym_2926 fun h : aux_sym_9728.aux_sym_3252 S ∧ AuxNs363 D ∧ aux_sym_6966.aux_sym_9507 (S.C D) => h.1 D h.2.1 h.2.2 n
def auxDef_3047 := aux_sym_2926 fun h : aux_sym_2639.auxDef_6592 S ∧ AuxNs363 D => h.1 D h.2 n
def auxDef_11554 (j : ℕ) := aux_sym_2926 fun h : aux_sym_2926 (fun h : aux_sym_2639.auxDef_11668 ∧ AuxNs363 D => h.1 D D' h.2) n => h j
def auxDef_14013 := aux_sym_2926 fun h : aux_sym_2639.aux_sym_3450 S ∧ AuxNs3660 D U₀ ∧ AuxNs363 D ∧ AuxNs3660 D' h_step_45381 => h.1 D U₀ D' h_step_45381 h.2.1 h.2.2.1 h.2.2.2
def auxDef_491 (α : aux_sym_2639.aux_sym_3340 D D') := aux_sym_2926 fun h : E.finrankDef_56 S ∧ D.Hom D' α => h.1 D D' α h.2
def auxDef_6674 := aux_sym_2926 fun h : E.auxDef_9023 S => h D
def auxDef_1001 := auxDef_8527 fun h : aux_sym_10278.complexLogFinsetDef_2 S ∧ AuxNs363 D => h.1 D h.2 n
def auxDef_9451 := auxDef_8527 fun h : aux_sym_7188.complexLogFinsetDef_2 S ∧ AuxNs363 D => h.1 D h.2 n

structure aux_sym_1382 : Prop where
  aux_sym_7269 : aux_sym_6058 R
  sz : AuxNs4961.aux_sym_1601 D R
  red : finsetCardDef_20 D R
  aux_sym_10448 : aux_sym_6835 R (auxDef_11365 D)
  aux_sym_8198 : aux_sym_6835 R (auxDef_3194 D)
  aux_sym_8719 : aux_sym_6835 R (auxDef_8692 D)
def aux_sym_10239 : Prop := (S.C D).r 3 ≤ R ∧ ∃ k ≤ R, AuxStruct23.aux_sym_7418 D 3 ((S.C D).θ 3) k
def auxDef_502 : Prop := ∃ c ≤ R, ∃ r z, auxDef_1001 S D n c r z
abbrev aux_sym_5284 : ℕ := (aux_sym_9261 D.L ℤ).det.natAbs
def aux_sym_10315 : Prop := ∃ c ≤ R, ∃ r z, auxDef_9451 S D n c r z ∧ ∀ Q : ℕ, ∃ Ξ, W.AuxNs2084 D 3 Q Ξ ∧ ∀ y ∈ Ξ,
  W.aux_sym_5458 D ((aux_sym_5284 D + Q + 5) ^ c) y ∧ W.AuxNs173 ((aux_sym_5284 D + Q + 5) ^ c : ℕ) (z D 3 y)
def complexDef_305 {r : ℕ} (z : aux_sym_3583 D.n ℝ → Fin r → ℂ) : Prop := ∀ w, W.AuxNs79 D 3 w z a →
  ∃ ρ d : ℂ, ∃ k ≤ R, ρ ≠ 0 ∧ d ≠ 0 ∧ W.aux_sym_1830 R d ∧ 0 < k ∧ W.AuxNs21 D.X R d k w (fun x => ρ • z x) ((S.C D).θ 3)
def auxDef_2668 : Prop := ∃ c ≤ R, ∃ r z, auxDef_9451 S D n c r z ∧ complexDef_305 S D ((aux_sym_5284 D + 5) ^ c) R (z D 3)
def logDef_101 (c : ℕ) : Prop := ∃ e w w' : ℕ, 0 < e ∧ 0 < w ∧ 0 < w' ∧ e + w + w' ≤ c ∧ ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧
  W.aux_sym_1830 ((Real.log N + 2) ^ c) d ∧ ∀ α, W.aux_sym_8415 D D α N (aux_sym_5284 D + 3) → (∀ i k, (α i k).den ∣ N) → ∃ j, D.aux_sym_8435 j ∧
    W.AuxNs21 D.X ((Real.log N + 2) ^ c) d w w' (fun y i => j y * (S.C D).θ 3 (W.aux_sym_816 α y) i ^ e) ((S.C D).θ 3)

def auxDef_595 : Prop := ∀ e, auxDef_2994 e (e.factorial + 3 * e + 4) ∧ auxDef_3346 e (2 * e + 3) ∧ auxDef_3943 e (e + 4) ∧ auxDef_5602 e (e + 2) ∧
  ∀ s, auxDef_7797 e s (e * e * s + e + (e.factorial + 2 * e + (1 + e ^ 2 + 3 * e ^ 2)))
def auxDef_3462 : Prop := ∀ n R, aux_sym_6058 R → n ≤ R → aux_sym_6835 (A 20 R) (auxDef_8827 n)
def auxDef_3471 : Prop := ∀ D R, aux_sym_6058 R → AuxNs4961.aux_sym_1601 D R → aux_sym_6835 R (auxDef_10054 (1 + D.n + D.n)) → aux_sym_6835 (A 30 R) (auxDef_8692 D)
def auxDef_1770 : Prop := auxDef_3462 → ∀ D R, aux_sym_6058 R → AuxNs4961.aux_sym_1601 D R → auxDef_5478 D R → aux_sym_6835 (A 60 R) (auxDef_3194 D)
def auxDef_7256 : Prop := auxDef_8014 → ∀ D R, aux_sym_1382 D R → aux_sym_6835 R (auxDef_10054 (1 + D.n + D.n)) → aux_sym_6835 (A 40 R) (auxDef_11326 D)
def auxDef_4046 : Prop := auxDef_595 → ∀ D R, AuxNs363 D → aux_sym_1382 D R → auxDef_502 S D D.n R → aux_sym_6835 (A 40 R) (auxDef_13337 D)
def auxDef_13383 : Prop := auxDef_595 → ∀ D R, aux_sym_6058 R → D.n ≤ R → aux_sym_10239 S D R → aux_sym_6835 R (auxDef_6079 S D) → aux_sym_6835 R (auxDef_12875 S D) → aux_sym_6835 (A 60 R) (auxDef_602 S D)
def auxDef_1313 : Prop := ∀ D R, aux_sym_1382 D R → aux_sym_6835 (A 40 R) (auxDef_4634 S D)
def auxDef_3293 : Prop := auxDef_595 → ∀ D R, aux_sym_1382 D R → aux_sym_10239 S D R → aux_sym_6835 R (auxDef_13337 D) → aux_sym_6835 R (auxDef_602 S D) → aux_sym_6835 R (auxDef_4634 S D) → aux_sym_6835 (A 40 R) (auxDef_11930 S D)
def auxDef_388 : Prop := auxDef_3462 → ∀ D R, aux_sym_1382 D R → aux_sym_6835 R (auxDef_11930 S D) →
  (∃ y k, (S.C D).AuxStruct101 k y ∧ (S.C D).AuxNs211 k y R ∧ Module.finrank ℚ k ≤ R) → aux_sym_6835 (A 60 R) (auxDef_10661 S D)
def auxDef_11442 : Prop := auxDef_5484 → ∀ D R R', W.auxDef_194 D → aux_sym_6058 R → D.n ≤ R → R ≤ R' → aux_sym_6835 R' (auxDef_11326 D) → aux_sym_6835 R' (auxDef_13696 D) →
  (∀ f ≤ A 9 R, aux_sym_6835 R' (auxDef_4725 f) ∧ aux_sym_6835 R' (auxDef_9547 D f)) → ∃ n ≤ R', aux_sym_6835 (A 20 R') (auxDef_1148 D n)
def auxDef_3701 : Prop := ∀ D n R, AuxNs363 D → aux_sym_6058 R → AuxNs4961.aux_sym_1601 D R → n ≤ R → aux_sym_6835 R (auxDef_1148 D n) → auxDef_502 S D (n + D.n) R → aux_sym_6835 (A 30 R) (auxDef_4929 D)
def auxDef_1718 : Prop := ∀ n R, aux_sym_6058 R → n ≤ R → aux_sym_6835 R (auxDef_12880 n) → aux_sym_6835 R (auxDef_7915 n) → aux_sym_6835 R (auxDef_6130 n) → aux_sym_6835 (A 60 R) (auxDef_4108 S n)
def auxDef_6592 : Prop := ∀ D n R, AuxNs363 D → aux_sym_6058 R → D.n ≤ R → aux_sym_6835 R (auxDef_10854 S D n) → aux_sym_6835 R (auxDef_4108 S n) → aux_sym_6835 R (auxDef_12875 S D) → aux_sym_6835 (A 40 R) (auxDef_3047 S D n)
def auxDef_8621 : Prop := ∀ F, AuxStruct114 F → AuxNs3439 F S → ∀ D R y, aux_sym_2788 D R → aux_sym_6445.aux_sym_1951 D R y → aux_sym_6445.aux_sym_1633 (aux_sym_8270 F R) ((S.C D).θ 3 y)
def auxDef_7219 : Prop := ∀ D n R R', aux_sym_6058 R → AuxNs4961.aux_sym_1601 D R → aux_sym_10239 S D R → aux_sym_6835 R (auxDef_2249 D.n) → aux_sym_10315 S D n R → A 20 R ≤ R' →
  (∀ y, W.aux_sym_5458 D (A 20 R) y → W.AuxNs173 R' ((S.C D).θ 3 y)) → auxDef_2668 S D n (A 9 R')
def aux_sym_3252 : Prop := ∀ D n R, AuxNs363 D → aux_sym_6058 R → AuxNs4961.aux_sym_1601 D R → auxDef_2668 S D (n + D.n) R →
  aux_sym_6835 (A 30 R) (auxDef_10854 S D n) ∧ aux_sym_6835 (A 30 R) (logDef_101 S D) ∧ aux_sym_6835 (A 40 R) (auxDef_12875 S D)
def aux_sym_3450 : Prop := ∀ D U₀ D' h_step_45381 R n aux_sym_9789 aux_sym_2016, aux_sym_6058 R → auxDef_3047 S D n aux_sym_9789 → auxDef_10661 S D aux_sym_2016 → aux_sym_6835 R (auxDef_11554 D D' n ((2 * aux_sym_2016 + 4) * aux_sym_9789)) →
  aux_sym_6835 R (auxDef_1725 S D D' U₀ h_step_45381 (n + 1)) → aux_sym_6835 (A 60 R) (auxDef_14013 S D D' U₀ h_step_45381)
def aux_sym_3631 : Set (aux_sym_5898 D.n) := {W | ∃ γ ∈ D.aux_sym_5807 3, W = U₀.map (aux_sym_5088 γ).mulVecLin}
variable {D D'} in
structure aux_sym_10607 (α : aux_sym_2639.aux_sym_3340 D D') : Prop where
  hom : D.Hom D' α ∧ AuxNs3660 D' h_step_45381 ∧ (∀ a, α *ᵥ a ∈ h_step_45381) ∧ ∃ N ≤ R, D'.AuxNs313 h_step_45381 N
  aux_sym_9322 : aux_sym_1382 D' R ∧ auxDef_5478 D' R
  ht : aux_sym_6835 R (auxDef_491 S D D' α) ∧ aux_sym_6835 R (auxDef_11930 S D') ∧ ∀ W ∈ aux_sym_3631 D' h_step_45381, aux_sym_6835 R (auxDef_11189 S D' W)
def auxDef_12687 : Prop := ∀ (D : AuxStruct54) R (ι : Type) [Fintype ι] (E : ι → AuxStruct54) (α : ∀ j, aux_sym_2639.aux_sym_3340 D (E j)) (β : ∀ j, aux_sym_2639.aux_sym_3340 (E j) D) (U₀ : ∀ j, aux_sym_5898 (E j).n),
  aux_sym_6058 R → D.n ≤ R → Fintype.card ι ≤ R → (∀ j, aux_sym_10607 S (U₀ j) R (α j) ∧ AuxNs4330 R (β j) ∧ ∀ j', ∀ W ∈ aux_sym_3631 _ (U₀ j), ∀ W' ∈ aux_sym_3631 _ (U₀ j'),
    aux_sym_6835 R (auxDef_14013 S (E j) (E j') W W')) → (∀ U y, aux_sym_6671.E.AuxNs5436 D U y → Minimal (fun V => D.AuxNs458 V y ∧ V ≠ ⊥) U → ∀ a ∈ U,
      ∑ j, β j *ᵥ α j *ᵥ a = a) → aux_sym_6835 (A 99 R) (auxDef_6674 S D)
end aux_sym_4729.AuxNs301
