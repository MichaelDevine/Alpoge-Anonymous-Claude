import Proofs.Derivation.DerivationMatrixDet37

noncomputable section

namespace aux_sym_5167.AuxNs727.AuxNs5216

open AuxNs6291 AuxNs253 Height AuxNs4657 IntermediateField Module
open scoped Classical

set_option linter.unusedVariables false

def derivationMatrixDetDef_10 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (r : ℕ) (e : Fin r → F),
  (∀ f g : F, aux_decl_357 (f • D) (fun l => g * e l) = f ^ r.choose 2 * g ^ r * aux_decl_357 D e) ∧
  (∀ a : Matrix (Fin r) (Fin r) k, aux_decl_357 D (fun l => ∑ m, a l m • e m) = a.det • aux_decl_357 D e) ∧
  ∀ (k' F' : Type) [Field k'] [Field F'] [Algebra k' F'] (D' : Derivation k' F' F') (j : F →+* F'),
    (∀ f, D' (j f) = j (D f)) → aux_decl_357 D' (j ∘ e) = j (aux_decl_357 D e)

def derivationSubmoduleDef_8 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (W : Submodule k F)
  (r r' : ℕ) (e : Fin r → F) (e' : Fin r' → F), submoduleLinIndepDef k e W → submoduleLinIndepDef k e' W →
    r = r' ∧ ∃ c : k, c ≠ 0 ∧ aux_decl_357 D e' = c • aux_decl_357 D e

def sumDef_96 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ (y : aux_sym_9762 k F) (z : F), y.aux_sym_61 z = 1 →
  ∀ (r : ℕ) (e : Fin r → F), (∀ l, e l ≠ 0) → (Function.Injective fun l => y.aux_sym_61 (e l)) →
    aux_decl_357 ((z / X.D z) • X.D) e ≠ 0 ∧ y.aux_sym_61 (aux_decl_357 ((z / X.D z) • X.D) e) = ∑ l, y.aux_sym_61 (e l)

def auxDef_2637 : Prop := aux_sym_9420 fun k F _ _ _ _ X => 2 ≤ aux_sym_2928 k F → ∀ n : ℕ, 2 ≤ n → ∀ (r : ℕ) (e : Fin r → F),
  submoduleLinIndepDef k e (X.R n 0) → r = (2 * n - 1) * (aux_sym_2928 k F - 1) ∧ aux_decl_357 X.D e ≠ 0 ∧ aux_decl_357 X.D e ∈ X.R (wt n r) 0 ∧
    ∀ y : aux_sym_9762 k F, y.aux_sym_61 (aux_decl_357 X.D e) + wt n r * X.K y ≤ r * aux_sym_2928 k F

def auxDef_4963 : Prop := aux_sym_9420 fun k F _ _ _ _ X => 2 ≤ aux_sym_2928 k F → ∀ m : ℕ, ∃ n : ℕ, 2 ≤ n ∧
  (aux_sym_2069 X n).Finite ∧ m ≤ (aux_sym_2069 X n).ncard

def ringHomDef_100 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] [Field k'] [Field F']
  [Algebra k' F'] [AuxNs699 k' F'] (X : Frame k F) (X' : Frame k' F') (i : k →+* k') (j : F →+* F'),
  AuxNs5990 i j → ∃ π u, aux_sym_5838 X X' i j π u

def auxDef_12200 : Prop := ringHomDef_95 fun k F _ _ _ _ _ _ _ _ X X' _ π => 2 ≤ aux_sym_2928 k F → ∀ n : ℕ, 2 ≤ n →
  aux_sym_2069 X' n = π '' aux_sym_2069 X n

def auxDef_14217 : Prop := ringHomDef_95 fun _ _ _ _ _ _ _ _ _ _ X X' i π => ∀ S, aux_sym_243 X' (π '' S) = i '' aux_sym_243 X S

def auxDef_13829 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ S : Set (aux_sym_9762 k F), S.Finite → (aux_sym_243 X S).Finite

def auxDef_8231 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ n : ℕ, 2 ≤ n → ∀ (r : ℕ) (e : Fin r → F),
  (∀ l, e l ∈ C.X.R n 0) → ∀ b, C.ν (wt n r) b (aux_decl_357 C.X.D e) ≤ aux_sym_10069 Ω (C.ν n b) e

def auxDef_10648 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ c ≥ (2 : ℤ), ∀ s ∈ C.X.R c 0, s ≠ 0 →
  ∀ y h, auxDef_1785 C y h → AuxNs6466 C.X c y s → (2 * aux_sym_2928 Ω F - 2) * aux_sym_6081 (C.ν c) s + h ≤ c * C.aux_sym_5702

def auxDef_2298 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ n : ℕ, 2 ≤ n → ∀ y ∈ aux_sym_2069 C.X n,
  ∀ h, auxDef_1785 C y h → h ≤ wt n ((2 * n - 1) * (aux_sym_2928 Ω F - 1)) * C.aux_sym_5702

def finsetCardDef_30 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ (η : ℝ) (T : Finset (aux_sym_9762 Ω F)),
  (∀ y ∈ T, ∀ h, auxDef_1785 C y h → h ≤ η) → -(3 * T.card * η) ≤ aux_sym_92 C 3 (aux_sym_8060 T)

def auxDef_2321 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ (η : ℝ) (S : Set (aux_sym_9762 Ω F)), S.Finite →
  (∀ y ∈ S, ∀ h, auxDef_1785 C y h → h ≤ η) → ∀ c ∈ aux_sym_243 C.X S, ht L t id {c} ≤ 6 * (S.ncard + 1) * η

def finsetSumDef_158 : Prop := ∀ (L Ω K : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (i : K → Ω) (A : Finset K), ht L t i A ≤ ∑ a ∈ A, ht L t id {i a}

def submoduleDef_115 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ S : Set (aux_sym_9762 k F), 6 * aux_sym_2928 k F < S.ncard →
  Submodule.span k (aux_sym_2534 X S) = X.R 3 0

def AuxNs6542 : Prop := aux_sym_9420 fun k F _ _ _ _ X => 2 ≤ aux_sym_2928 k F → ∀ S : Set (aux_sym_9762 k F),
  200 * aux_sym_2928 k F ^ 2 ≤ S.ncard → ∃ (U : Finset F) (E : AuxNs84 k F) (Y : Finset (aux_sym_9762 k F)),
    adjoin k (U : Set F) = ⊤ ∧ 0 ≤ E ∧ E.aux_sym_377 ≤ (6 * aux_sym_2928 k F : ℕ) ∧ 4 * (6 * aux_sym_2928 k F) ^ 2 < Y.card ∧
      (∀ y ∈ Y, E y = 0) ∧ ∀ u ∈ U, u ∈ aux_sym_2217 k E ∧ ∀ y ∈ Y, y.val u ∈ aux_sym_243 X S

def auxDef_6354 : Prop := ∀ (k₀ k F : Type) [Field k₀] [Field k] [Field F] [Algebra k₀ k] [Algebra k F] [Algebra k₀ F]
  [IsScalarTower k₀ k F] [AuxNs699 k F] (E : AuxNs84 k F) (e : ℕ) (Y : Finset (aux_sym_9762 k F)) (u v : F), 0 < e → 0 ≤ E →
  E.aux_sym_377 ≤ e → 4 * e ^ 2 < Y.card → u ∈ aux_sym_2217 k E → v ∈ aux_sym_2217 k E →
  (∀ y ∈ Y, E y = 0 ∧ y.val u ∈ Set.range (algebraMap k₀ k) ∧ y.val v ∈ Set.range (algebraMap k₀ k)) →
    ¬LinearIndependent k₀ fun p : ℕ × ℕ => u ^ p.1 * v ^ p.2

def Sub : Prop := ∀ (k₀ k F : Type) [Field k₀] [Field k] [Field F] [Algebra k₀ k] [Algebra k F] [Algebra k₀ F]
  [IsScalarTower k₀ k F] [AuxNs699 k F] [IsAlgClosed k₀] (U : Finset F), adjoin k (U : Set F) = ⊤ →
  (∀ u ∈ U, ∀ v ∈ U, ¬LinearIndependent k₀ fun p : ℕ × ℕ => u ^ p.1 * v ^ p.2) → AuxNs6438 k₀ k F

def auxDef_277 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (d : Derivation ℤ k k),
  ∃ k₀ : Subfield k, IsAlgClosed k₀ ∧ (∀ a, d a = 0 → a ∈ k₀) ∧ (AuxNs6438 k₀ k F → AuxNs4657.Flat F d)

def AuxNs177 : Prop := ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] (χ : Set Ω), χ.Finite →
  (∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra k Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i e : Ω →ₐ[k] Ω')
    (j j' : F →+* F'), AuxNs5990 i.toRingHom j → AuxNs5990 e.toRingHom j' → i '' χ = e '' χ) →
  ∀ c ∈ χ, IsAlgebraic (intermediateFieldRingHomAlgHomDef_9 k Ω F) c

def AuxNs400 : Prop := aux_sym_9420 fun k F _ _ _ _ X => 2 ≤ aux_sym_2928 k F → ∃ n : ℕ, 2 ≤ n ∧ (aux_sym_2069 X n).Finite ∧
  (aux_sym_243 X (aux_sym_2069 X n)).Finite ∧ ∀ (k₀ : Type) [Field k₀] [Algebra k₀ k] [IsAlgClosed k₀],
    aux_sym_243 X (aux_sym_2069 X n) ⊆ Set.range (algebraMap k₀ k) → AuxNs6438 k₀ k F

def auxDef_7328 : Prop := derivationMatrixDetDef_10
def auxDef_6886 : Prop := derivationMatrixDetDef_10 → derivationSubmoduleDef_8
def auxDef_11563 : Prop := aux_decl_922 → sumDef_96
def auxDef_9128 : Prop := aux_decl_922 → derivationMatrixDetDef_10 → derivationSubmoduleDef_8 → sumDef_96 → auxDef_2637
def auxDef_5468 : Prop := aux_decl_922 → derivationSubmoduleDef_8 → auxDef_2637 → auxDef_4963
def auxDef_9503 : Prop := aux_decl_922 → ringHomDef_100
def auxDef_11135 : Prop := aux_decl_922 → derivationMatrixDetDef_10 → derivationSubmoduleDef_8 → auxDef_2637 → auxDef_12200
def auxDef_8368 : Prop := aux_decl_922 → auxDef_14217
def auxDef_11808 : Prop := aux_decl_922 → auxDef_13829
def auxDef_3814 : Prop := aux_decl_922 → derivationMatrixDetDef_10 → auxDef_8231
def auxDef_10601 : Prop := aux_decl_922 → auxDef_10648
def auxDef_9736 : Prop := aux_decl_922 → auxDef_2637 → auxDef_8231 → auxDef_10648 → auxDef_2298
def auxDef_2172 : Prop := aux_decl_922 → finsetCardDef_30
def auxDef_8780 : Prop := aux_decl_922 → finsetCardDef_30 → auxDef_2321
def auxDef_1459 : Prop := aux_decl_922 → finsetSumDef_158
def auxDef_13922 : Prop := aux_decl_922 → submoduleDef_115
def auxDef_13572 : Prop := aux_decl_922 → submoduleDef_115 → AuxNs6542
def auxDef_5042 : Prop := aux_decl_922 → auxDef_6354
def AuxNs6850 : Prop := Sub
def AuxNs2456 : Prop := aux_decl_922 → auxDef_277
def auxDef_9512 : Prop := AuxNs177
def auxDef_5646 : Prop := auxDef_4963 → auxDef_13829 → AuxNs6542 → auxDef_6354 → Sub → AuxNs400
def auxDef_14100 : Prop := aux_decl_922 → AuxNs400 → auxDef_277 → ringHomDef_100 → auxDef_12200 → auxDef_14217 → auxDef_2298 → auxDef_2321 →
  finsetSumDef_158 → aux_sym_6058
def AuxNs4548 : Prop := aux_decl_922 → AuxNs400 → AuxNs177 → ringHomDef_100 → auxDef_12200 → auxDef_14217 → AuxNs279

end aux_sym_5167.AuxNs727.AuxNs5216
