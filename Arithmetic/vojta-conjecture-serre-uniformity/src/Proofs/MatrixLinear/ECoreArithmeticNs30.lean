module

public import Proofs.MatrixLinear.HMatrixLinearIff

@[expose] public section

namespace AbelianHeightsNs304.E
open Corollaries hiding primeDef_196 CoreArithmeticNs3226 injDegDef prodZmodDef sumZmodDef_16 sumZmodDef_18 sumZmodDef combinatoricsGraphDef_172 combinatoricsGraphDef_58
  sumDef_356 discrDef_4 combinatoricsGraphDef_222 combinatoricsGraphDef_288 combinatoricsGraphDef_574 sumZmodDef_20 mvpolyPolyMvpolyDef_148 detSumZmodDef ComplexAnalyticNs148

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

def CoreArithmeticNs30 (p : ℕ) : Type := Sub p

abbrev primeDef_196 (p : ℕ) := CoreArithmeticNs30 p → ℤ → matrixZmodDef_32 p → ℤ

variable {p : ℕ} [Fact p.Prime]

instance : HMul (matrixZmodDef_32 p) (CoreArithmeticNs30 p) (CoreArithmeticNs30 p) := ⟨fun g ψ => matrix_linear_eq_lem_120 g 1 ψ⟩
instance : HMul (CoreArithmeticNs30 p) (matrixZmodDef_32 p) (CoreArithmeticNs30 p) := ⟨fun ψ h => matrix_linear_eq_lem_120 1 h ψ⟩
instance : Finite (CoreArithmeticNs30 p) := inferInstanceAs (Finite (Sub p))

def zmodDef_368 : matrixZmodDef_32 p →ₗ[ZMod p] matrixZmodDef_32 p where
  toFun := adjugate
  map_add' X Y := by ext i j; fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, add_comm]
  map_smul' k X := by simp [adjugate_smul]

namespace CoreArithmeticNs30
def ArtinGaloisNs846 (ψ : CoreArithmeticNs30 p) (t : ℕ × ℕ) : Prop := ArtinGaloisNs950 t.1 ψ
def matrix_linear_eq_of_matrix_lem_2 (ψ : CoreArithmeticNs30 p) : CoreArithmeticNs30 p := Submodule.map zmodDef_368 ψ
def ArtinGaloisNs2700 (ψ : Sub p) (X : matrixZmodDef_32 p) : Prop := ConvexMeasureNs724 ψ X ∨ Module.finrank (ZMod p) ψ = 2 ∧ X ∈ ψ

variable {ψ : CoreArithmeticNs30 p} {t : ℕ × ℕ} {g : matrixZmodDef_32 p}

theorem submodule_matrix_eq_lem_4 (g h g' h' : matrixZmodDef_32 p) (U : Sub p) : matrix_linear_eq_lem_120 g h (matrix_linear_eq_lem_120 g' h' U) = matrix_linear_eq_lem_120 (g * g') (h' * h) U :=
  (Submodule.map_comp _ _ _).symm.trans (congrArg (Submodule.map · U) (LinearMap.ext fun X => by
    simp [Matrix.mul_assoc]))
theorem submodule_eq_lem_66 (U : Sub p) : matrix_linear_eq_lem_120 1 1 U = U :=
  (congrArg (Submodule.map · U) (LinearMap.ext fun X => by simp)).trans (Submodule.map_id U)
theorem sum_eq_lem_1126 (g h : matrixZmodDef_32 p) (ψ : CoreArithmeticNs30 p) : g * ψ * h = matrix_linear_eq_lem_120 g h ψ := (submodule_matrix_eq_lem_4 _ _ _ _ _).trans (by simp)
@[simp] protected theorem matrix_linear_eq_lem_92 (ψ : CoreArithmeticNs30 p) : (1 : matrixZmodDef_32 p) * ψ = ψ := submodule_eq_lem_66 ψ
@[simp] protected theorem matrix_linear_eq_lem_152 (ψ : CoreArithmeticNs30 p) : ψ * (1 : matrixZmodDef_32 p) = ψ := submodule_eq_lem_66 ψ
theorem matrix_linear_eq_lem_13380 (g h : matrixZmodDef_32 p) (ψ : CoreArithmeticNs30 p) : g * (h * ψ) = (g * h) * ψ := (submodule_matrix_eq_lem_4 _ _ _ _ _).trans (by rw [mul_one]; rfl)
theorem matrix_linear_eq_lem_4176 (g h : matrixZmodDef_32 p) (ψ : CoreArithmeticNs30 p) : g * (ψ * h) = g * ψ * h := (submodule_matrix_eq_lem_4 _ _ _ _ _).trans (by simp [sum_eq_lem_1126])
theorem matrix_linear_eq_lem_6282 (g h : matrixZmodDef_32 p) (ψ : CoreArithmeticNs30 p) : ψ * g * h = ψ * (g * h) := (submodule_matrix_eq_lem_4 _ _ _ _ _).trans (by rw [mul_one]; rfl)
theorem submodule_iff_lem_146 (X : matrixZmodDef_32 p) : X.adjugate.adjugate = X := by simp [adjugate_adjugate]
theorem artin_galois_le_lem_1782 (U : Sub p) (X : matrixZmodDef_32 p) : X.adjugate ∈ Submodule.map zmodDef_368 U ↔ X ∈ U :=
  ⟨fun ⟨Y, a, (b : Y.adjugate = _)⟩ => by rwa [← submodule_iff_lem_146 X, ← b, submodule_iff_lem_146], fun a => ⟨X, a, rfl⟩⟩
theorem submodule_iff_lem_18 (U : Sub p) (X : matrixZmodDef_32 p) : ConvexMeasureNs724 (Submodule.map zmodDef_368 U) X.adjugate ↔ ConvexMeasureNs724 U X := by
  have k : ∀ Y, matrixZmodMatrixDef_16 X.adjugate (zmodDef_368 Y) = matrixZmodMatrixDef_16 X Y := fun Y => by
    simp [combinatorics_graph_eq_of_matrix_zmod_lem_16, zmodDef_368, adjugate_fin_two]; ring
  exact ⟨fun a Y b => k Y ▸ a _ ⟨Y, b, rfl⟩, fun a _ ⟨Y, b, e⟩ => e ▸ (k Y).trans (a Y b)⟩
theorem finrank_submodule_inj_eq_lem_2 (U : Sub p) : Module.finrank (ZMod p) (Submodule.map zmodDef_368 U) = Module.finrank (ZMod p) U :=
  (Submodule.equivMapOfInjective zmodDef_368 (Function.LeftInverse.injective (f := zmodDef_368) (g := zmodDef_368) submodule_iff_lem_146) U).finrank_eq.symm
theorem submodule_eq_lem_4 (ψ : CoreArithmeticNs30 p) : ψ.matrix_linear_eq_of_matrix_lem_2.matrix_linear_eq_of_matrix_lem_2 = ψ :=
  (Submodule.map_comp _ _ _).symm.trans ((congrArg (Submodule.map · (ψ : Sub p)) (LinearMap.ext submodule_iff_lem_146)).trans
    (Submodule.map_id _))
theorem submodule_det_ne_zero_lem (ψ : CoreArithmeticNs30 p) (h : matrixZmodDef_32 p) : (ψ * h).matrix_linear_eq_of_matrix_lem_2 = h.adjugate * ψ.matrix_linear_eq_of_matrix_lem_2 :=
  (Submodule.map_comp _ _ _).symm.trans ((congrArg (Submodule.map · (ψ : Sub p)) (LinearMap.ext fun X => by
    simp [zmodDef_368, adjugate_mul_distrib])).trans (Submodule.map_comp _ _ _))
theorem ArtinGaloisNs846.left (h : ψ.ArtinGaloisNs846 t) (hg : g.det ≠ 0) : (g * ψ).ArtinGaloisNs846 t := H.finrank_submodule_det_eq_lem_2 hg (by simp) h
theorem ArtinGaloisNs846.right (h : ψ.ArtinGaloisNs846 t) (hg : g.det ≠ 0) : (ψ * g).ArtinGaloisNs846 t := H.finrank_submodule_det_eq_lem_2 (by simp) hg h
theorem ArtinGaloisNs846.matrix_linear_eventually_lem_2 (h : ψ.ArtinGaloisNs846 t) : ψ.matrix_linear_eq_of_matrix_lem_2.ArtinGaloisNs846 t := ⟨(finrank_submodule_inj_eq_lem_2 _).trans h.1, h.2.imp
  (And.imp_right fun a X b => by simpa [det_adjugate] using a _ ((submodule_iff_lem_18 ψ X.adjugate).1 (by rwa [submodule_iff_lem_146])))
  (And.imp_right fun ⟨X, a, b⟩ => ⟨_, (artin_galois_le_lem_1782 ψ X).2 a, by simpa [det_adjugate] using b⟩)⟩
theorem ArtinGaloisNs846.conj (h : ψ.ArtinGaloisNs846 t) {s : ZMod p} (hs : s ≠ 0) : (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s] : CoreArithmeticNs30 p).ArtinGaloisNs846 t :=
  (h.left (by simpa using hs)).right (by simpa using hs)
end CoreArithmeticNs30

def CoreArithmeticNs3226 (t : ℕ × ℕ) (N₀ m₀ : ℕ) (c : primeDef_196 p) (F : CoreArithmeticNs30 p → matrixZmodDef_32 p → ℍ → ℂ) : Prop :=
  0 < N₀ ∧ p ^ 2 ≤ m₀ ∧ ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t →
    (∀ X, PolynomialRingsNs2194 p m₀ (F ψ X) fun k => (c ψ ((k : ℤ) - m₀) X : ℂ)) ∧
    (∀ X τ, F ψ X (ModularGroup.S • τ) =
      ((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (matrixZmodMatrixDef_16 X Y) * F ψ Y τ) ∧
    (∀ m X, (2 * p : ℤ) ∣ c ψ m X) ∧
    (∀ m X, m < -(m₀ : ℤ) → c ψ m X = 0) ∧
    (∀ (m : ℤ) X, (m : ZMod p) ≠ -X.det → c ψ m X = 0) ∧
    (∀ X, X.det = 0 → X ≠ 0 → c ψ 0 X = N₀ * wt t.1 t.2 ψ X 0) ∧
    (∀ (m : ℕ) X, 0 < m → m ≤ m₀ → (m : ZMod p) = X.det →
      N₀ * wt t.1 t.2 ψ X m / 2 ≤ c ψ (-(m : ℤ)) X ∧ c ψ (-(m : ℤ)) X ≤ 2 * N₀ * wt t.1 t.2 ψ X m) ∧
    (∀ (g h : SL(2, ZMod p)) m X, c (g.1 * ψ * h.1) m (g.1 * X * h.1) = c ψ m X) ∧
    (∀ m X, c ψ.matrix_linear_eq_of_matrix_lem_2 m X.adjugate = c ψ m X) ∧
    ∀ (u : GL (Fin 2) (ZMod p)) m X,
      c ((u : matrixZmodDef_32 p) * ψ * ((u⁻¹ : GL (Fin 2) (ZMod p)) : matrixZmodDef_32 p)) m
        ((u : matrixZmodDef_32 p) * X * (u⁻¹ : GL (Fin 2) (ZMod p))) = c ψ m X

theorem matrix_linear_prop_lem_1012 {i y N m₀ : ℕ} {c F} (h0 : 0 < N) (h1 : p ^ 2 ≤ m₀)
    (h : ∀ U : Sub p, ArtinGaloisNs950 i U → DetSumStruct i y N m₀ c F U) : CoreArithmeticNs3226 (i, y) N m₀ c F :=
  ⟨h0, h1, fun U k => have a := h U k
    ⟨a.expansion, a.inversion, a.dvd, a.low, a.off, a.const, a.polar,
      fun g h m X => by rw [CoreArithmeticNs30.sum_eq_lem_1126]; exact a.move _ _ (by simp) m X, a.adj _ (CoreArithmeticNs30.artin_galois_le_lem_1782 U),
      fun u m X => by rw [CoreArithmeticNs30.sum_eq_lem_1126]; exact a.move _ _ (by rw [← det_mul, u.mul_inv, det_one]) m X⟩⟩

theorem prime_spectrum_log_le_lem_2 (i y : ℕ) (U : Sub p) (X : matrixZmodDef_32 p) (m : ℝ) : 0 ≤ wt i y U X m := by
  unfold wt; positivity

def injDegDef (c : primeDef_196 p) (ψ : CoreArithmeticNs30 p) (a : ℤ) (b : ZMod p) (d : ℤ) : ℤ :=
  c ψ (-(a * d)) (zmodZmodDef_224 a b d)

noncomputable def prodZmodDef (c : primeDef_196 p) (ψ : CoreArithmeticNs30 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    (qParam p τ₂ ^ d - ZMod.stdAddChar b * qParam p τ₁ ^ a) ^ injDegDef c ψ a b d

noncomputable def sumZmodDef_16 (c : primeDef_196 p) (ψ : CoreArithmeticNs30 p) (τ₁ τ₂ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p × ℕ, (injDegDef c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2.1 * qParam p τ₁ ^ (x.1 + 1) * qParam p τ₂ ^ (x.2.2 + 1))

noncomputable def sumZmodDef_18 (k : Fin 2) (c : primeDef_196 p) (ψ : CoreArithmeticNs30 p) (τ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p, (c ψ 0 (if k = 0 then zmodZmodDef_224 (x.1 + 1 : ℕ) x.2 0
      else zmodZmodDef_224 0 x.2 (-((x.1 + 1 : ℕ) : ℤ))) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2 * qParam p τ ^ (x.1 + 1))

def sumZmodDef (k : Fin 2) (c : primeDef_196 p) (ψ : CoreArithmeticNs30 p) (m₀ : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
    (if k = 0 then (a : ℤ) else d) * injDegDef c ψ a b d

noncomputable def combinatoricsGraphDef_172 (c : primeDef_196 p) (ψ : CoreArithmeticNs30 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₁ ^ (-sumZmodDef 0 c ψ m₀) * qParam p τ₂ ^ (-sumZmodDef 1 c ψ m₀) *
    prodZmodDef c ψ m₀ τ₁ τ₂ * Complex.exp (sumZmodDef_16 c ψ τ₁ τ₂)

noncomputable def combinatoricsGraphDef_58 (c : primeDef_196 p) (ψ : CoreArithmeticNs30 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₂ ^ (-sumZmodDef 1 c ψ m₀) * prodZmodDef c ψ m₀ τ₁ τ₂ *
    Complex.exp (sumZmodDef_16 c ψ τ₁ τ₂ + sumZmodDef_18 0 c ψ τ₁)

def matrixZmodZmodDef_8 : Option (ZMod p) → matrixZmodDef_32 p
  | none => 1
  | some k => !![0, -1; 1, k]

noncomputable def discrZmodZmodDef (l : Option (ZMod p)) (τ : ℍ) : ℂ :=
  discrDef_8 0 (matrixZmodZmodDef_8 l) τ / ModularForm.discriminant τ

def artinGaloisDef_1548 (k : Fin 2) (l : Option (ZMod p)) (u : Fin 2 → ZMod p) : matrixZmodDef_32 p :=
  if k = 0 then vecMulVec u (matrixZmodZmodDef_8 l 1) else (vecMulVec u (matrixZmodZmodDef_8 l 1)).adjugate

def IsAbelianHeightsLePred24 (k : Fin 2) (c : primeDef_196 p) (ψ : CoreArithmeticNs30 p) (l : Option (ZMod p)) : ℕ := (c ψ 0 (artinGaloisDef_1548 k l ![1, 0])).toNat

open Classical in
noncomputable def ext (k : Fin 2) (ψ : CoreArithmeticNs30 p) (N₀ : ℕ) (l : Option (ZMod p)) : ℕ :=
  if ∃ u ≠ 0, CoreArithmeticNs30.ArtinGaloisNs2700 ψ (artinGaloisDef_1548 k l u) then 10 ^ 6 * N₀ else 0

noncomputable def prodZmodZmodDef (n : Option (ZMod p) → ℕ) (τ : ℍ) : ℂ := ∏ l, discrZmodZmodDef l τ ^ n l
def sumZmodDef_12 (n : Option (ZMod p) → ℕ) : ℤ := ∑ l, n l * ((combinatoricsGraphDef_224 (matrixZmodZmodDef_8 l) : ℤ) - p)

noncomputable def matrixLinearDef_374 (k : Fin 2) (c : primeDef_196 p) (ψ : CoreArithmeticNs30 p) (N₀ : ℕ) (τ : ℍ) : ℂ :=
  (p : ℂ) ^ (12 * ext k ψ N₀ none) * prodZmodZmodDef (IsAbelianHeightsLePred24 k c ψ + ext k ψ N₀) τ

def sumDef_356 (c : primeDef_196 p) (ψ : CoreArithmeticNs30 p) (m₀ : ℕ) : ℤ :=
  24 * ∑ k ∈ Finset.Icc 1 m₀, c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0

noncomputable def discrDef_4 (c : primeDef_196 p) (ψ : CoreArithmeticNs30 p) (m₀ N₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  (p : ℂ) ^ (12 * IsAbelianHeightsLePred24 0 c ψ none) * combinatoricsGraphDef_172 c ψ m₀ τ₁ τ₂ ^ 24 * (matrixLinearDef_374 0 c ψ N₀ τ₁ * matrixLinearDef_374 1 c ψ N₀ τ₂) /
    (discrMatrixDef τ₁ - discrMatrixDef τ₂) ^ sumDef_356 c ψ m₀

def combinatoricsGraphDef_222 (c : primeDef_196 p) (ψ : CoreArithmeticNs30 p) (m₀ h_step_hyp_15546 : ℕ) : ℤ :=
  sumZmodDef_12 (IsAbelianHeightsLePred24 0 c ψ) - 24 * sumZmodDef 0 c ψ m₀

noncomputable def combinatoricsGraphDef_288 (k : Fin 2) (c : primeDef_196 p) (ψ : CoreArithmeticNs30 p) (m₀ N₀ : ℕ) : ℤ :=
  24 * sumZmodDef k c ψ m₀ - sumZmodDef_12 (IsAbelianHeightsLePred24 k c ψ + ext k ψ N₀) - p * sumDef_356 c ψ m₀

noncomputable def combinatoricsGraphDef_574 (c : primeDef_196 p) (ψ : CoreArithmeticNs30 p) (m₀ : ℕ) :
    MvPowerSeries (Fin 2) (matrixZmodPrimeDef p) :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    if a = d ∧ p ∣ a ∧ b = 0 then 1 else
      (MvPowerSeries.X 1 ^ d - MvPowerSeries.C (zmodPrimeDef_14 p ^ b.val) * MvPowerSeries.X 0 ^ a) ^
        (24 * injDegDef c ψ a b d).toNat

noncomputable def sumZmodDef_20 (F : CoreArithmeticNs30 p → matrixZmodDef_32 p → ℍ → ℂ) (ψ : CoreArithmeticNs30 p) (Y : matrixZmodDef_32 p) (τ : ℍ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ v : Fin 2 → ZMod p,
    F ψ !![Y 0 0, v 0; Y 1 0, v 1] τ * ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1)

open Classical in
noncomputable def mvpolyPolyMvpolyDef_148 (c : primeDef_196 p) (ψ : CoreArithmeticNs30 p)
    (X : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  if ∃ (k : ℤ) (g : SL(2, ℤ)), X = (p * k) • g.1 then 0
  else c ψ (-X.det) (X.map ((↑) : ℤ → ZMod p))

structure ComplexAnalyticNs148 (c : primeDef_196 p) (m₀ N₀ : ℕ) (t : ℕ × ℕ) (A r : ℕ) (b : Fin r → ℍ → ℂ)
    (β : Fin r → ℕ → matrixZmodPrimeDef p) (n : ℕ) (m : CoreArithmeticNs30 p → Fin r → Fin r → matrixZmodPrimeDef p)
    (R : CoreArithmeticNs30 p → ℍ → ℍ → ℂ) : Prop extends Core t.1 N₀ A r b β n m R where
  agree : ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → discrMatrixDef τ₁ ≠ discrMatrixDef τ₂ →
    R ψ τ₁ τ₂ = discrDef_4 c ψ m₀ N₀ τ₁ τ₂
  sum_le_lem_1416 : ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∀ k, combinatoricsGraphDef_288 k c ψ m₀ N₀ ≤ A
  shape : ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∃ G : MvPowerSeries (Fin 2) (matrixZmodPrimeDef p), ∀ e : Fin 2 →₀ ℕ,
    ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * combinatoricsGraphDef_574 c ψ m₀)

def IsArtinGaloisEqPred580 : Prop := ∀ (p : ℕ) [Fact p.Prime] t N₀ m₀ (c : primeDef_196 p) F (A : ℕ), 37 ≤ p → t ≠ 0 →
  CoreArithmeticNs3226 t N₀ m₀ c F → (∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∀ k, combinatoricsGraphDef_288 k c ψ m₀ N₀ ≤ A) → A ≤ 10 ^ 8 * p * N₀ →
  ∃ r b β n m R, ComplexAnalyticNs148 c m₀ N₀ t A r b β n m R
def IsPrimeZmodNeZeroPred : Prop := ∀ (p : ℕ) [Fact p.Prime] t N₀ m₀ (c : primeDef_196 p) F, 37 ≤ p → t ≠ 0 →
  CoreArithmeticNs3226 t N₀ m₀ c F → ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → combinatoricsGraphDef_288 1 c ψ m₀ N₀ = combinatoricsGraphDef_288 0 c ψ.matrix_linear_eq_of_matrix_lem_2 m₀ N₀ ∧
    ∀ g : SL(2, ZMod p), combinatoricsGraphDef_288 0 c (g.1 * ψ) m₀ N₀ = combinatoricsGraphDef_288 0 c ψ m₀ N₀

end AbelianHeightsNs304.E
