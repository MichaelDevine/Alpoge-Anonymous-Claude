import Proofs.NumberField.NumberFieldPlaceMvpoly133
import Proofs.NumberField.NumberFieldPolyPowerSeries3

noncomputable section
namespace aux_sym_5167.AuxNs108
open Polynomial NumberField Module aux_sym_5167.One aux_sym_5167.aux_sym_10058
open aux_sym_4157 (ht finrankIdealLogDef_6)

def AuxNs144 {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] (ι : A →+* B)
    (W : FinitePlace B)
    (w : FinitePlace A) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ z, W (ι z) = w z ^ m

def numberFieldMatrixDetDef_22 {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    [Field L]
    [Algebra k L] {d s : ℕ} (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (v : Matrix (Fin s) (Fin d) k) : L :=
  (Matrix.of fun b a => ψ a (AuxNs336 x₀ (v b))).det

open Classical in
def numberFieldPlaceIdealDef_7 {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) (e : FinitePlace F → ℤ)
    (P : FinitePlace F) : ℝ :=
  if P (d.factorial : F) = 1 then
    ((e P : ℝ) - 1 + if P x₀ = 1 ∧ P (1 - x₀) = 1 then 0 else 1) * Real.log
        (Ideal.absNorm P.maximalIdeal.asIdeal)
  else e P * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) + d * Real.log (4 * d * 4 ^ d) -
    d * Real.log (P (d.factorial : F))

def numberFieldPlaceMvpolyDef_32 (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ) (x₀ : F)
    (aux_sym_7170 : FinitePlace F → ℝ) : Prop :=
  ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), auxDef_100 P w →
    (∀ t : k, ∃ γ, auxDef_9398 (aux_sym_10132 k d x₀) (t • u) γ) → w c ≤
        Ideal.absNorm w.maximalIdeal.asIdeal →
    (∀ f ∈ listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        MvPolynomial.aeval (aux_sym_10132 k d x₀) f ≠ 0 →
      w (auxDef_7086 (aux_sym_10132 k d x₀) u f -
        c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (aux_sym_10132 k d x₀) f)) ≤ 1) →
    P (AuxNs336 x₀ u) ≤ Real.exp (aux_sym_7170 P) * min (P x₀) (P (1 - x₀))

def numberFieldMvpolyMatrixDef_41 (k : Type) {F ι : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d s e : ℕ)
    (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k) : Prop :=
  finrank k F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent k v.row ∧
  (∀ c : Fin s → k, ∃ γ, auxDef_9398 (aux_sym_10132 k d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      MvPolynomial.aeval (aux_sym_10132 k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (aux_sym_10132 k d x₀) f ∧
      ∀ b, V b l / x l = auxDef_7086 (aux_sym_10132 k d x₀) (v b) f

def AuxNs1104 : Prop := ∀ (A B : Type) [Field A] [NumberField A] [Field B] [NumberField B]
    (ι : A →+* B),
  (∀ W : FinitePlace B, ∃ w, AuxNs144 ι W w) ∧ (∀ W w w', AuxNs144 ι W w → AuxNs144 ι W w' → w = w') ∧
    ∀ w : FinitePlace A, ∃ π : A, order w π = 1

def AuxNs1937 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F),
  (∀ z : F, z ≠ 0 → P z = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z)) ∧
    ∀ y z : F, z ≠ 0 → P y < P z → P y * Ideal.absNorm P.maximalIdeal.asIdeal ≤ P z

def AuxNs707 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F), ∃ q : ℕ,
    q.Prime ∧ P q < 1 ∧
  (∀ m : ℕ, ¬ q ∣ m → P m = 1) ∧ (q : ℝ) ≤ Ideal.absNorm P.maximalIdeal.asIdeal

def AuxNs5339 : Prop := ∀ (L : Type) [Field L] [NumberField L] (M : L), M ≠ 0 →
  ∑ W : InfinitePlace L, W.mult * Real.log (W M) + ∑ᶠ W : FinitePlace L, Real.log (W M) = 0

def numberFieldPlaceFinrankDef_8 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
  (below : FinitePlace L → FinitePlace F) (m : FinitePlace L → ℕ) (f : FinitePlace F → ℝ),
  (∀ v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below W = v) ∧ finrank ℚ F * ∑ W ∈ t, m W =
      finrank ℚ L) →
  (Function.support f).Finite →
    (finrank ℚ F : ℝ) * ∑ᶠ W, (m W : ℝ) * f (below W) = finrank ℚ L * ∑ᶠ v, f v

def numberFieldPlaceMvpolyDef_4 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F) (P : FinitePlace F) (w : FinitePlace k) (π : k) (u : Fin d → k) (c : k) (e : ℕ),
      finrank k F = d →
  x₀ ≠ 0 → x₀ ≠ 1 → auxDef_100 P w → order w π = 1 →
      (∀ t : k, ∃ γ, auxDef_9398 (aux_sym_10132 k d x₀) (t • u) γ) →
  w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
  (∀ f ∈ listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      MvPolynomial.aeval (aux_sym_10132 k d x₀) f ≠ 0 →
    w (auxDef_7086 (aux_sym_10132 k d x₀) u f -
      c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (aux_sym_10132 k d x₀) f)) ≤ 1) →
  P (AuxNs336 x₀ u) * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P (AuxNs336 x₀ u) * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧
        (P x₀ = 1 → P (AuxNs336 x₀ u) * P (algebraMap k F π) < 1)

def numberFieldPlaceAlgHomDef_3 (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    (e : FinitePlace F → ℤ) : Prop :=
  ∀ P, ∃ (w : FinitePlace k) (π : k), auxDef_100 P w ∧ order w π = 1 ∧
      order P (algebraMap k F π) = e P

def AuxNs2907 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), numberFieldPlaceAlgHomDef_3 k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) ≠ 1), numberFieldPlaceIdealDef_7 d x₀ e P ≤
        finrank ℚ F * (10 * (d + 1) ^ 3)

def numberFieldPlaceFinrankDef_3 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), x₀ ≠ 0 → x₀ ≠ 1 →
      numberFieldPlaceAlgHomDef_3 k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) = 1), numberFieldPlaceIdealDef_7 d x₀ e P ≤
        finrank ℚ F * (finrankIdealLogDef_6 x₀ + numberFieldFinrankLogDef_102 F)

def numberFieldPlaceDef_10 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ), x₀ ≠ 0 → x₀ ≠ 1 → numberFieldPlaceAlgHomDef_3 k e →
    (Function.support (numberFieldPlaceIdealDef_7 d x₀ e)).Finite

def AuxNs4350 : Prop := AuxNs1104 → AuxNs1937 → AuxNs707 → numberFieldPlaceMvpolyDef_4 → AuxNs2907 → numberFieldPlaceFinrankDef_3 →
    numberFieldPlaceDef_10 →
  numberFieldPlaceMvpolyDef_3

def matrixDetProdDef_7 : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (s : ℕ)
    (N : Matrix (Fin s) (Fin s) L)
  (b : Fin s → ℝ), IsNonarchimedean v → (∀ a a', v (N a a') ≤ b a') → v N.det ≤ ∏ a', b a'

def numberFieldPlaceMatrixDef_17 : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k)
      (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (aux_sym_7170 : FinitePlace F → ℝ) (W : FinitePlace L)
  (w : FinitePlace k)
  (P : Fin s → FinitePlace F) (m : Fin s → ℕ) (C : Matrix (Fin s) (Fin s) k),
      numberFieldMvpolyMatrixDef_41 k d s e x₀ v x V →
  numberFieldPlaceMvpolyDef_32 k d x₀ aux_sym_7170 → AuxNs144 (algebraMap k L) W w → (∀ a z, W (ψ a z) = P a z ^ m a) →
  (∀ a, auxDef_12480 w x ((C * V) a)) →
    W (numberFieldMatrixDetDef_22 x₀ ψ (C * v)) ≤ ∏ a, (Real.exp (aux_sym_7170 (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a

def numberFieldPlaceMatrixDef_22 : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k)
      (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (W : InfinitePlace L)
  (C : Matrix (Fin s) (Fin s) k),
  numberFieldMvpolyMatrixDef_41 k d s e x₀ v x V → (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
    W (numberFieldMatrixDetDef_22 x₀ ψ (C * v)) ≤
      s.factorial * (4 * d * 4 ^ d) ^ (d * s) * ∏ a, min (W (ψ a x₀)) (W (1 - ψ a x₀))

def numberFieldPlaceMatrixDef_14 : Prop := ∀ (k L σ ι : Type) [Field k] [NumberField k] [Field L] [NumberField L]
    [Algebra k L]
  [Fintype σ] [DecidableEq σ] (x : ι → k) (V : Matrix σ ι k) (M : L) (β : FinitePlace L → ℝ)
  (β' : InfinitePlace L → ℝ) (G : ℝ), M ≠ 0 → (Function.support β).Finite →
  (∀ C : Matrix σ σ k, C.det ≠ 0 →
    (∀ (w : FinitePlace k) (W : FinitePlace L), AuxNs144 (algebraMap k L) W w →
        (∀ a, auxDef_12480 w x ((C * V) a)) →
      β W ≤ -Real.log (W (algebraMap k L C.det * M))) ∧
    ∀ W : InfinitePlace L, (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
      β' W ≤ -Real.log (W (algebraMap k L C.det * M))) →
  finrank ℚ L * G ≤ ∑ᶠ W, β W + ∑ W, W.mult * β' W → matrixDetLogDef x V G

def numberFieldPlaceFinrankDef_28 : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (s : ℕ) (x₀ : F) (ψ : Fin s → F →ₐ[k] L)
      (aux_sym_7170 : FinitePlace F → ℝ)
  (S : Finset (FinitePlace F)) (B : ℝ) (below : Fin s → FinitePlace L → FinitePlace F)
  (m : Fin s → FinitePlace L → ℕ),
  x₀ ≠ 0 → x₀ ≠ 1 → (∀ P ∉ S, aux_sym_7170 P = 0) → ∑ P ∈ S, aux_sym_7170 P ≤ B →
  (∀ a W, 0 < m a W ∧ ∀ z, W (ψ a z) = below a W z ^ m a W) →
  (∀ a v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below a W = v) ∧
    finrank ℚ F * ∑ W ∈ t, m a W = finrank ℚ L) →
  ∑ᶠ W, ∑ a, (m a W : ℝ) * (aux_sym_7170 (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) +
      ∑ W : InfinitePlace L, W.mult * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) ≤
    s * finrank ℚ L * (B / finrank ℚ F + 2 - ht x₀)

def AuxNs6328 : Prop := ∀ d s : ℕ, s ≤ d →
  s * (2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d)) + Real.log s.factorial ≤
      aux_sym_471 d

def AuxNs4108 : Prop := numberFieldMatrixDetDef_6 → AuxNs4785 → numberFieldPlaceMvpolyDef_3 → numberFieldPlaceMatrixDef_17 → numberFieldPlaceMatrixDef_22 →
    numberFieldPlaceMatrixDef_14 →
  numberFieldPlaceFinrankDef_28 → AuxNs6328 → numberFieldMvpolyMatrixDef_50

def auxDef_2090 : Prop := AuxNs5515 → AuxNs1937 → numberFieldPlaceMvpolyDef_4
def auxDef_1278 : Prop := AuxNs2122 → numberFieldPlaceFinrankDef_3
def AuxNs5035 : Prop := AuxNs2122 → numberFieldPlaceDef_10
def AuxNs2511 : Prop := matrixDetProdDef_7 → AuxNs1104 → numberFieldPlaceMatrixDef_17
def AuxNs2148 : Prop := AuxNs5515 → aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276.AuxNs6312 → numberFieldPlaceMatrixDef_22
def AuxNs3408 : Prop := AuxNs4785 → AuxNs5339 → numberFieldPlaceFinrankDef_8 → numberFieldPlaceMatrixDef_14
def AuxNs6269 : Prop := AuxNs4785 → numberFieldPlaceFinrankDef_8 → AuxNs1297 → numberFieldPlaceFinrankDef_28

end aux_sym_5167.AuxNs108

end

noncomputable section
namespace aux_sym_5167.AuxNs108
open NumberField Module

theorem aux_decl_779 : numberFieldPlaceFinrankDef_8 := by
  classical
  intro F L _ _ _ _ below m f h_step_23817 hf
  choose t ht hsum using h_step_23817
  have hsupp : Function.support (fun W => (m W : ℝ) * f (below W)) ⊆ ↑(hf.toFinset.biUnion t) := by
    intro W hW
    have aux_sym_8036 : f (below W) ≠ 0 := right_ne_zero_of_mul hW
    rw [Finset.coe_biUnion]
    exact Set.mem_biUnion (hf.mem_toFinset.2 aux_sym_8036) ((ht _ W).2 rfl)
  have hdisj : (↑hf.toFinset : Set (FinitePlace F)).PairwiseDisjoint t := by
    intro v _ v' _ hvv'
    rw [Function.onFun, Finset.disjoint_left]
    intro W h h'
    exact hvv' (((ht v W).1 h).symm.trans ((ht v' W).1 h'))
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    finsum_eq_sum_of_support_subset f (fun v aux_sym_6589 => hf.mem_toFinset.2 aux_sym_6589),
    Finset.sum_biUnion hdisj, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hcast : (finrank ℚ F : ℝ) * ∑ W ∈ t v, (m W : ℝ) = finrank ℚ L := by
    exact_mod_cast hsum v
  rw [Finset.sum_congr rfl fun W hW => by rw [(ht v W).1 hW], ← Finset.sum_mul, ← mul_assoc, hcast]

end aux_sym_5167.AuxNs108

end

noncomputable section
namespace aux_sym_5167.AuxNs108
open NumberField Module
open aux_sym_4157 (ht)

namespace AuxNs6269

theorem place_log_of_number_field_lem_3 {F : Type} [Field F] [NumberField F] {y : F} (h0 : y ≠ 0)
    (h1 : y ≠ 1) :
    (Function.support fun P : FinitePlace F => Real.log (min (P y) (P (1 - y)))).Finite := by
  refine ((FinitePlace.hasFiniteMulSupport h0).union
    (FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr (Ne.symm h1)))).subset ?_
  intro P hP
  by_contra hn
  simp only [Set.mem_union, Function.mem_mulSupport, not_or, not_not] at hn
  apply hP
  simp [hn.1, hn.2]

theorem of_number_field_place_lem_7 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    (below : FinitePlace L → FinitePlace F) (m : FinitePlace L → ℕ) (g : FinitePlace F → ℝ)
    (h_step_23817 : ∀ v, ∃ t : Finset (FinitePlace L), ∀ W, W ∈ t ↔ below W = v)
    (hg : (Function.support g).Finite) :
    (Function.support fun W => (m W : ℝ) * g (below W)).Finite := by
  refine (hg.preimage' (f := below) fun v _ => ?_).subset ?_
  · obtain ⟨t, ht⟩ := h_step_23817 v
    exact t.finite_toSet.subset fun W hW => (ht W).mpr hW
  · intro W hW
    exact right_ne_zero_of_mul hW

end AuxNs6269

open AuxNs6269 in
theorem aux_lem_32857 : AuxNs6269 := by
  intro h_step_25143 hCS h_step_34044 k F L _ _ _ _ _ _ _ _ s x₀ ψ aux_sym_7170 S B below m h0 h1 hS hB _ h_step_23817
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set g : FinitePlace F → ℝ := fun P => aux_sym_7170 P + Real.log (min (P x₀) (P (1 - x₀))) with h_step_39327
  set h : InfinitePlace F → ℝ := fun v => Real.log (min (v x₀) (v (1 - x₀))) with h_step_20419
  have h_step_19785 : (Function.support aux_sym_7170).Finite :=
    S.finite_toSet.subset fun P hP => by_contra fun hn => hP (hS P hn)
  have h_step_50163 : (Function.support g).Finite :=
    (h_step_19785.union (place_log_of_number_field_lem_3 h0 h1)).subset (Function.support_add _ _)
  have h_step_24257 : ∑ᶠ P, aux_sym_7170 P = ∑ P ∈ S, aux_sym_7170 P :=
    finsum_eq_sum_of_support_subset _ fun P hP => by_contra fun hn => hP (hS P hn)
  have h_step_48491 : ∑ᶠ P, g P ≤ B + ∑ᶠ P : FinitePlace F, Real.log (min (P x₀) (P (1 - x₀))) := by
    rw [h_step_39327, finsum_add_distrib h_step_19785 (place_log_of_number_field_lem_3 h0 h1), h_step_24257]
    linarith
  have hcusp := h_step_34044 F x₀ h0 h1
  have hcol : ∀ a, (finrank ℚ F : ℝ) * (∑ᶠ W, (m a W : ℝ) * g (below a W) +
      ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom)) ≤
        finrank ℚ L * (B + finrank ℚ F * (2 - ht x₀)) := by
    intro a
    have hfin := hCS F L (below a) (m a) g (h_step_23817 a) h_step_50163
    have hinf := (h_step_25143 F L (ψ a).toRingHom).2 h
    rw [mul_add, hfin, hinf, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * h w =
        ∑ w : InfinitePlace F, w.mult * Real.log (min (w x₀) (w (1 - x₀))) := rfl
    linarith
  have hswap : ∑ᶠ W, ∑ a, (m a W : ℝ) * g (below a W) = ∑ a, ∑ᶠ W, (m a W : ℝ) * g (below a W) :=
    finsum_sum_comm _ _ fun a _ => of_number_field_place_lem_7 (below a) (m a) g
      (fun v => (h_step_23817 a v).imp fun t ht => ht.1) h_step_50163
  have h_step_44862 : ∑ W : InfinitePlace L, W.mult * ∑ a,
      Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) =
      ∑ a, ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [h_step_20419, InfinitePlace.comap_apply]
  have hLHS : ∑ᶠ W, ∑ a, (m a W : ℝ) * (aux_sym_7170 (below a W) + Real.log
      (min (below a W x₀) (below a W (1 - x₀)))) +
      ∑ W : InfinitePlace L, W.mult * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) =
        ∑ a, (∑ᶠ W, (m a W : ℝ) * g (below a W) + ∑ W : InfinitePlace L,
            W.mult * h (W.comap (ψ a).toRingHom)) := by
    rw [hswap, h_step_44862, Finset.sum_add_distrib]
  rw [hLHS]
  have key : (finrank ℚ F : ℝ) * ∑ a, (∑ᶠ W, (m a W : ℝ) * g (below a W) +
      ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom)) ≤
        (finrank ℚ F : ℝ) * (s * finrank ℚ L * (B / finrank ℚ F + 2 - ht x₀)) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _a : Fin s, (finrank ℚ L : ℝ) * (B + finrank ℚ F * (2 - ht x₀)) :=
          Finset.sum_le_sum fun a _ => hcol a
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
  exact le_of_mul_le_mul_left key hF

end aux_sym_5167.AuxNs108

end

namespace aux_sym_5167.AuxNs108

theorem aux_lem_2660 : matrixDetProdDef_7 := by
  intro L _ v s N b aux_sym_6589 hN
  classical
  rw [Matrix.det_apply']
  obtain ⟨σ, -, hσ⟩ := aux_sym_6589.finset_image_add_of_nonempty
    (fun σ : Equiv.Perm (Fin s) => ((Equiv.Perm.sign σ : ℤ) : L) * ∏ i, N (σ i) i)
        Finset.univ_nonempty
  refine hσ.trans ?_
  have h_step_56076 : v ((Equiv.Perm.sign σ : ℤ) : L) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [map_mul, h_step_56076, one_mul, map_prod]
  gcongr with i
  exact hN _ _

end aux_sym_5167.AuxNs108

noncomputable section
namespace aux_sym_5167.AuxNs108
open NumberField

namespace AuxNs5339

theorem place_log_eq_of_number_field_lem {L : Type} [Field L] [NumberField L] {M : L} (hM : M ≠ 0) :
    Real.log (∏ᶠ W : FinitePlace L, W M) = ∑ᶠ W : FinitePlace L, Real.log (W M) := by
  have hfin : (Function.mulSupport fun W : FinitePlace L => W M).Finite :=
    FinitePlace.hasFiniteMulSupport hM
  have hsub : (Function.support fun W : FinitePlace L => Real.log (W M)) ⊆ hfin.toFinset := by
    intro W hW
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport]
    intro h1
    exact hW (by simp [h1])
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simp),
    finsum_eq_sum_of_support_subset _ hsub,
    Real.log_prod]
  intro W _
  exact (map_ne_zero W).mpr hM

end AuxNs5339

theorem aux_lem_4646 : AuxNs5339 := by
  intro L _ _ M hM
  have h := NumberField.prod_abs_eq_one hM
  have hinf : ∀ W : InfinitePlace L, W M ^ W.mult ≠ 0 := fun W =>
    pow_ne_zero _ (by simpa using hM)
  have hfin : (∏ᶠ W : FinitePlace L, W M) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  have aux_sym_5417 := congrArg Real.log h
  rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun W _ => hinf W) hfin,
    Real.log_prod (fun W _ => hinf W), AuxNs5339.place_log_eq_of_number_field_lem hM] at aux_sym_5417
  simpa [Real.log_pow] using aux_sym_5417

end aux_sym_5167.AuxNs108

end
