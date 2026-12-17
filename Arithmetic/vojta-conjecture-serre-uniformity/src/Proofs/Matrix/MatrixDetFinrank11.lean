module

public import Proofs.Matrix.MatrixDetSubmoduleIff3

@[expose] public section

namespace AuxNs3512.E
open AuxNs3019 hiding auxDef_10244 AuxNs5506 auxDef_3239 zmodComplexFinsetDef_3 zmodComplexLogDef zmodComplexLogDef_2 zmodFinsetSumDef complexExpDef_6 complexExpDef_4
  finsetSumDef_80 complexDef_141 auxDef_4210 auxDef_5660 zmodFinsetProdDef_2 zmodComplexSumDef_6 auxDef_5051 aux_sym_1679 AuxNs4997

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

def AuxStruct7 (p : ℕ) : Type := Sub p

abbrev auxDef_10244 (p : ℕ) := AuxStruct7 p → ℤ → matrixZmodDef_42 p → ℤ

variable {p : ℕ} [Fact p.Prime]

instance : HMul (matrixZmodDef_42 p) (AuxStruct7 p) (AuxStruct7 p) := ⟨fun g ψ => aux_sym_192 g 1 ψ⟩
instance : HMul (AuxStruct7 p) (matrixZmodDef_42 p) (AuxStruct7 p) := ⟨fun ψ h => aux_sym_192 1 h ψ⟩
instance : Finite (AuxStruct7 p) := inferInstanceAs (Finite (Sub p))

def matrixLinearMapZmodDef_2 : matrixZmodDef_42 p →ₗ[ZMod p] matrixZmodDef_42 p where
  toFun := adjugate
  map_add' X Y := by ext i j; fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, add_comm]
  map_smul' k X := by simp [adjugate_smul]

namespace AuxStruct7
def AuxStruct101 (ψ : AuxStruct7 p) (t : ℕ × ℕ) : Prop := AuxNs2220 t.1 ψ
def aux_decl_64 (ψ : AuxStruct7 p) : AuxStruct7 p := Submodule.map matrixLinearMapZmodDef_2 ψ
def aux_sym_9380 (ψ : Sub p) (X : matrixZmodDef_42 p) : Prop := AuxNs2332 ψ X ∨ Module.finrank (ZMod p) ψ = 2 ∧ X ∈ ψ

variable {ψ : AuxStruct7 p} {t : ℕ × ℕ} {g : matrixZmodDef_42 p}

theorem aux_eq_lem_1399 (g h g' h' : matrixZmodDef_42 p) (U : Sub p) : aux_sym_192 g h (aux_sym_192 g' h' U) = aux_sym_192 (g * g') (h' * h) U :=
  (Submodule.map_comp _ _ _).symm.trans (congrArg (Submodule.map · U) (LinearMap.ext fun X => by
    simp [Matrix.mul_assoc]))
theorem aux_sym_1759 (U : Sub p) : aux_sym_192 1 1 U = U :=
  (congrArg (Submodule.map · U) (LinearMap.ext fun X => by simp)).trans (Submodule.map_id U)
theorem aux_eq_lem_7200 (g h : matrixZmodDef_42 p) (ψ : AuxStruct7 p) : g * ψ * h = aux_sym_192 g h ψ := (aux_eq_lem_1399 _ _ _ _ _).trans (by simp)
@[simp] protected theorem aux_eq_lem_115 (ψ : AuxStruct7 p) : (1 : matrixZmodDef_42 p) * ψ = ψ := aux_sym_1759 ψ
@[simp] protected theorem aux_eq_lem_178 (ψ : AuxStruct7 p) : ψ * (1 : matrixZmodDef_42 p) = ψ := aux_sym_1759 ψ
theorem aux_eq_lem_15848 (g h : matrixZmodDef_42 p) (ψ : AuxStruct7 p) : g * (h * ψ) = (g * h) * ψ := (aux_eq_lem_1399 _ _ _ _ _).trans (by rw [mul_one]; rfl)
theorem aux_eq_lem_4970 (g h : matrixZmodDef_42 p) (ψ : AuxStruct7 p) : g * (ψ * h) = g * ψ * h := (aux_eq_lem_1399 _ _ _ _ _).trans (by simp [aux_eq_lem_7200])
theorem aux_eq_lem_7372 (g h : matrixZmodDef_42 p) (ψ : AuxStruct7 p) : ψ * g * h = ψ * (g * h) := (aux_eq_lem_1399 _ _ _ _ _).trans (by rw [mul_one]; rfl)
theorem aux_eq_lem_11378 (X : matrixZmodDef_42 p) : X.adjugate.adjugate = X := by simp [adjugate_adjugate]
theorem aux_lem_16176 (U : Sub p) (X : matrixZmodDef_42 p) : X.adjugate ∈ Submodule.map matrixLinearMapZmodDef_2 U ↔ X ∈ U :=
  ⟨fun ⟨Y, a, (b : Y.adjugate = _)⟩ => by rwa [← aux_eq_lem_11378 X, ← b, aux_eq_lem_11378], fun a => ⟨X, a, rfl⟩⟩
theorem matrix_submodule_iff_lem (U : Sub p) (X : matrixZmodDef_42 p) : AuxNs2332 (Submodule.map matrixLinearMapZmodDef_2 U) X.adjugate ↔ AuxNs2332 U X := by
  have k : ∀ Y, matrixTraceZmodDef_2 X.adjugate (matrixLinearMapZmodDef_2 Y) = matrixTraceZmodDef_2 X Y := fun Y => by
    simp [eq_of_matrix_zmod_lem_48, matrixLinearMapZmodDef_2, adjugate_fin_two]; ring
  exact ⟨fun a Y b => k Y ▸ a _ ⟨Y, b, rfl⟩, fun a _ ⟨Y, b, e⟩ => e ▸ (k Y).trans (a Y b)⟩
theorem finrank_submodule_eq_lem_11 (U : Sub p) : Module.finrank (ZMod p) (Submodule.map matrixLinearMapZmodDef_2 U) = Module.finrank (ZMod p) U :=
  (Submodule.equivMapOfInjective matrixLinearMapZmodDef_2 (Function.LeftInverse.injective (f := matrixLinearMapZmodDef_2) (g := matrixLinearMapZmodDef_2) aux_eq_lem_11378) U).finrank_eq.symm
theorem aux_eq_lem_88 (ψ : AuxStruct7 p) : ψ.aux_decl_64.aux_decl_64 = ψ :=
  (Submodule.map_comp _ _ _).symm.trans ((congrArg (Submodule.map · (ψ : Sub p)) (LinearMap.ext aux_eq_lem_11378)).trans
    (Submodule.map_id _))
theorem matrix_eq_lem_8 (ψ : AuxStruct7 p) (h : matrixZmodDef_42 p) : (ψ * h).aux_decl_64 = h.adjugate * ψ.aux_decl_64 :=
  (Submodule.map_comp _ _ _).symm.trans ((congrArg (Submodule.map · (ψ : Sub p)) (LinearMap.ext fun X => by
    simp [matrixLinearMapZmodDef_2, adjugate_mul_distrib])).trans (Submodule.map_comp _ _ _))
theorem AuxStruct101.left (h : ψ.AuxStruct101 t) (hg : g.det ≠ 0) : (g * ψ).AuxStruct101 t := H.of_det_lem_22 hg (by simp) h
theorem AuxStruct101.right (h : ψ.AuxStruct101 t) (hg : g.det ≠ 0) : (ψ * g).AuxStruct101 t := H.of_det_lem_22 (by simp) hg h
theorem AuxStruct101.aux_decl_76 (h : ψ.AuxStruct101 t) : ψ.aux_decl_64.AuxStruct101 t := ⟨(finrank_submodule_eq_lem_11 _).trans h.1, h.2.imp
  (And.imp_right fun a X b => by simpa [det_adjugate] using a _ ((matrix_submodule_iff_lem ψ X.adjugate).1 (by rwa [aux_eq_lem_11378])))
  (And.imp_right fun ⟨X, a, b⟩ => ⟨_, (aux_lem_16176 ψ X).2 a, by simpa [det_adjugate] using b⟩)⟩
theorem AuxStruct101.conj (h : ψ.AuxStruct101 t) {s : ZMod p} (hs : s ≠ 0) : (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s] : AuxStruct7 p).AuxStruct101 t :=
  (h.left (by simpa using hs)).right (by simpa using hs)
end AuxStruct7

def AuxNs5506 (t : ℕ × ℕ) (N₀ m₀ : ℕ) (c : auxDef_10244 p) (F : AuxStruct7 p → matrixZmodDef_42 p → ℍ → ℂ) : Prop :=
  0 < N₀ ∧ p ^ 2 ≤ m₀ ∧ ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t →
    (∀ X, AuxNs6518 p m₀ (F ψ X) fun k => (c ψ ((k : ℤ) - m₀) X : ℂ)) ∧
    (∀ X τ, F ψ X (ModularGroup.S • τ) =
      ((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (matrixTraceZmodDef_2 X Y) * F ψ Y τ) ∧
    (∀ m X, (2 * p : ℤ) ∣ c ψ m X) ∧
    (∀ m X, m < -(m₀ : ℤ) → c ψ m X = 0) ∧
    (∀ (m : ℤ) X, (m : ZMod p) ≠ -X.det → c ψ m X = 0) ∧
    (∀ X, X.det = 0 → X ≠ 0 → c ψ 0 X = N₀ * wt t.1 t.2 ψ X 0) ∧
    (∀ (m : ℕ) X, 0 < m → m ≤ m₀ → (m : ZMod p) = X.det →
      N₀ * wt t.1 t.2 ψ X m / 2 ≤ c ψ (-(m : ℤ)) X ∧ c ψ (-(m : ℤ)) X ≤ 2 * N₀ * wt t.1 t.2 ψ X m) ∧
    (∀ (g h : SL(2, ZMod p)) m X, c (g.1 * ψ * h.1) m (g.1 * X * h.1) = c ψ m X) ∧
    (∀ m X, c ψ.aux_decl_64 m X.adjugate = c ψ m X) ∧
    ∀ (u : GL (Fin 2) (ZMod p)) m X,
      c ((u : matrixZmodDef_42 p) * ψ * ((u⁻¹ : GL (Fin 2) (ZMod p)) : matrixZmodDef_42 p)) m
        ((u : matrixZmodDef_42 p) * X * (u⁻¹ : GL (Fin 2) (ZMod p))) = c ψ m X

theorem aux_lem_13966 {i y N m₀ : ℕ} {c F} (h0 : 0 < N) (h1 : p ^ 2 ≤ m₀)
    (h : ∀ U : Sub p, AuxNs2220 i U → MatrixDetZmodStruct i y N m₀ c F U) : AuxNs5506 (i, y) N m₀ c F :=
  ⟨h0, h1, fun U k => have a := h U k
    ⟨a.expansion, a.inversion, a.dvd, a.low, a.off, a.const, a.polar,
      fun g h m X => by rw [AuxStruct7.aux_eq_lem_7200]; exact a.move _ _ (by simp) m X, a.adj _ (AuxStruct7.aux_lem_16176 U),
      fun u m X => by rw [AuxStruct7.aux_eq_lem_7200]; exact a.move _ _ (by rw [← det_mul, u.mul_inv, det_one]) m X⟩⟩

theorem aux_le_lem_7761 (i y : ℕ) (U : Sub p) (X : matrixZmodDef_42 p) (m : ℝ) : 0 ≤ wt i y U X m := by
  unfold wt; positivity

def auxDef_3239 (c : auxDef_10244 p) (ψ : AuxStruct7 p) (a : ℤ) (b : ZMod p) (d : ℤ) : ℤ :=
  c ψ (-(a * d)) (zmodDef_243 a b d)

noncomputable def zmodComplexFinsetDef_3 (c : auxDef_10244 p) (ψ : AuxStruct7 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    (qParam p τ₂ ^ d - ZMod.stdAddChar b * qParam p τ₁ ^ a) ^ auxDef_3239 c ψ a b d

noncomputable def zmodComplexLogDef (c : auxDef_10244 p) (ψ : AuxStruct7 p) (τ₁ τ₂ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p × ℕ, (auxDef_3239 c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2.1 * qParam p τ₁ ^ (x.1 + 1) * qParam p τ₂ ^ (x.2.2 + 1))

noncomputable def zmodComplexLogDef_2 (k : Fin 2) (c : auxDef_10244 p) (ψ : AuxStruct7 p) (τ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p, (c ψ 0 (if k = 0 then zmodDef_243 (x.1 + 1 : ℕ) x.2 0
      else zmodDef_243 0 x.2 (-((x.1 + 1 : ℕ) : ℤ))) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2 * qParam p τ ^ (x.1 + 1))

def zmodFinsetSumDef (k : Fin 2) (c : auxDef_10244 p) (ψ : AuxStruct7 p) (m₀ : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
    (if k = 0 then (a : ℤ) else d) * auxDef_3239 c ψ a b d

noncomputable def complexExpDef_6 (c : auxDef_10244 p) (ψ : AuxStruct7 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₁ ^ (-zmodFinsetSumDef 0 c ψ m₀) * qParam p τ₂ ^ (-zmodFinsetSumDef 1 c ψ m₀) *
    zmodComplexFinsetDef_3 c ψ m₀ τ₁ τ₂ * Complex.exp (zmodComplexLogDef c ψ τ₁ τ₂)

noncomputable def complexExpDef_4 (c : auxDef_10244 p) (ψ : AuxStruct7 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₂ ^ (-zmodFinsetSumDef 1 c ψ m₀) * zmodComplexFinsetDef_3 c ψ m₀ τ₁ τ₂ *
    Complex.exp (zmodComplexLogDef c ψ τ₁ τ₂ + zmodComplexLogDef_2 0 c ψ τ₁)

def zmodDef_184 : Option (ZMod p) → matrixZmodDef_42 p
  | none => 1
  | some k => !![0, -1; 1, k]

noncomputable def zmodComplexDef_5 (l : Option (ZMod p)) (τ : ℍ) : ℂ :=
  complexDef_332 0 (zmodDef_184 l) τ / ModularForm.discriminant τ

def aux_sym_10420 (k : Fin 2) (l : Option (ZMod p)) (u : Fin 2 → ZMod p) : matrixZmodDef_42 p :=
  if k = 0 then vecMulVec u (zmodDef_184 l 1) else (vecMulVec u (zmodDef_184 l 1)).adjugate

def aux_sym_2745 (k : Fin 2) (c : auxDef_10244 p) (ψ : AuxStruct7 p) (l : Option (ZMod p)) : ℕ := (c ψ 0 (aux_sym_10420 k l ![1, 0])).toNat

open Classical in
noncomputable def ext (k : Fin 2) (ψ : AuxStruct7 p) (N₀ : ℕ) (l : Option (ZMod p)) : ℕ :=
  if ∃ u ≠ 0, AuxStruct7.aux_sym_9380 ψ (aux_sym_10420 k l u) then 10 ^ 6 * N₀ else 0

noncomputable def zmodComplexOptionDef (n : Option (ZMod p) → ℕ) (τ : ℍ) : ℂ := ∏ l, zmodComplexDef_5 l τ ^ n l
def zmodOptionSumDef (n : Option (ZMod p) → ℕ) : ℤ := ∑ l, n l * ((auxDef_4245 (zmodDef_184 l) : ℤ) - p)

noncomputable def complexDef_146 (k : Fin 2) (c : auxDef_10244 p) (ψ : AuxStruct7 p) (N₀ : ℕ) (τ : ℍ) : ℂ :=
  (p : ℂ) ^ (12 * ext k ψ N₀ none) * zmodComplexOptionDef (aux_sym_2745 k c ψ + ext k ψ N₀) τ

def finsetSumDef_80 (c : auxDef_10244 p) (ψ : AuxStruct7 p) (m₀ : ℕ) : ℤ :=
  24 * ∑ k ∈ Finset.Icc 1 m₀, c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0

noncomputable def complexDef_141 (c : auxDef_10244 p) (ψ : AuxStruct7 p) (m₀ N₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  (p : ℂ) ^ (12 * aux_sym_2745 0 c ψ none) * complexExpDef_6 c ψ m₀ τ₁ τ₂ ^ 24 * (complexDef_146 0 c ψ N₀ τ₁ * complexDef_146 1 c ψ N₀ τ₂) /
    (aux_sym_10519 τ₁ - aux_sym_10519 τ₂) ^ finsetSumDef_80 c ψ m₀

def auxDef_4210 (c : auxDef_10244 p) (ψ : AuxStruct7 p) (m₀ h_step_13725 : ℕ) : ℤ :=
  zmodOptionSumDef (aux_sym_2745 0 c ψ) - 24 * zmodFinsetSumDef 0 c ψ m₀

noncomputable def auxDef_5660 (k : Fin 2) (c : auxDef_10244 p) (ψ : AuxStruct7 p) (m₀ N₀ : ℕ) : ℤ :=
  24 * zmodFinsetSumDef k c ψ m₀ - zmodOptionSumDef (aux_sym_2745 k c ψ + ext k ψ N₀) - p * finsetSumDef_80 c ψ m₀

noncomputable def zmodFinsetProdDef_2 (c : auxDef_10244 p) (ψ : AuxStruct7 p) (m₀ : ℕ) :
    MvPowerSeries (Fin 2) (aux_sym_540 p) :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    if a = d ∧ p ∣ a ∧ b = 0 then 1 else
      (MvPowerSeries.X 1 ^ d - MvPowerSeries.C (subringZmodPrimeDef p ^ b.val) * MvPowerSeries.X 0 ^ a) ^
        (24 * auxDef_3239 c ψ a b d).toNat

noncomputable def zmodComplexSumDef_6 (F : AuxStruct7 p → matrixZmodDef_42 p → ℍ → ℂ) (ψ : AuxStruct7 p) (Y : matrixZmodDef_42 p) (τ : ℍ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ v : Fin 2 → ZMod p,
    F ψ !![Y 0 0, v 0; Y 1 0, v 1] τ * ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1)

open Classical in
noncomputable def auxDef_5051 (c : auxDef_10244 p) (ψ : AuxStruct7 p)
    (X : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  if ∃ (k : ℤ) (g : SL(2, ℤ)), X = (p * k) • g.1 then 0
  else c ψ (-X.det) (X.map ((↑) : ℤ → ZMod p))

structure AuxNs4997 (c : auxDef_10244 p) (m₀ N₀ : ℕ) (t : ℕ × ℕ) (A r : ℕ) (b : Fin r → ℍ → ℂ)
    (β : Fin r → ℕ → aux_sym_540 p) (n : ℕ) (m : AuxStruct7 p → Fin r → Fin r → aux_sym_540 p)
    (R : AuxStruct7 p → ℍ → ℍ → ℂ) : Prop extends Core t.1 N₀ A r b β n m R where
  agree : ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → aux_sym_10519 τ₁ ≠ aux_sym_10519 τ₂ →
    R ψ τ₁ τ₂ = complexDef_141 c ψ m₀ N₀ τ₁ τ₂
  aux_sym_9974 : ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → ∀ k, auxDef_5660 k c ψ m₀ N₀ ≤ A
  shape : ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → ∃ G : MvPowerSeries (Fin 2) (aux_sym_540 p), ∀ e : Fin 2 →₀ ℕ,
    ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * zmodFinsetProdDef_2 c ψ m₀)

def auxDef_3559 : Prop := ∀ (p : ℕ) [Fact p.Prime] t N₀ m₀ (c : auxDef_10244 p) F (A : ℕ), 37 ≤ p → t ≠ 0 →
  AuxNs5506 t N₀ m₀ c F → (∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → ∀ k, auxDef_5660 k c ψ m₀ N₀ ≤ A) → A ≤ 10 ^ 8 * p * N₀ →
  ∃ r b β n m R, AuxNs4997 c m₀ N₀ t A r b β n m R
def zmodPrimeDef_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] t N₀ m₀ (c : auxDef_10244 p) F, 37 ≤ p → t ≠ 0 →
  AuxNs5506 t N₀ m₀ c F → ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → auxDef_5660 1 c ψ m₀ N₀ = auxDef_5660 0 c ψ.aux_decl_64 m₀ N₀ ∧
    ∀ g : SL(2, ZMod p), auxDef_5660 0 c (g.1 * ψ) m₀ N₀ = auxDef_5660 0 c ψ m₀ N₀

end AuxNs3512.E
