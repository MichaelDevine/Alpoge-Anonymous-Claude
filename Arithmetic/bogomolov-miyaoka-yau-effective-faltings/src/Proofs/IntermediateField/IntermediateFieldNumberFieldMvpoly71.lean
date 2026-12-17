import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation29
import Proofs.NumberField.NumberFieldPlaceMvpoly104

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

set_option linter.unusedVariables false

variable {k K : Type} [Field k] [Field K] [Algebra k K] {S : AuxNs38}

namespace AuxNs204

variable (z : AuxNs204 k S) (v : k → ℝ) (ν : ℕ) (m : ℕ → ℕ)

def aux_sym_271 (t : AuxNs6542 S) (j : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))) : k :=
  ((z.E.submatrix id S.σ).updateRow j fun l => z.aux_sym_1281 ν l t).det / (z.E.submatrix id S.σ).det

def aux_sym_7415 (j : ℕ) : AuxNs6542 S → ℝ := Sum.elim (fun _ => (v z.q ^ m j)⁻¹) (Sum.elim (fun _ => (v z.q)⁻¹) fun _ => 0)

def aux_sym_8070 : ℝ := Real.log (max 1 (⨆ x : AuxNs6542 S × {j : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) // j.1 < ν},
  v (z.aux_sym_271 ν x.1 x.2) * z.aux_sym_7415 v m x.2.1 x.1))

end AuxNs204

namespace aux_sym_25

variable (z : aux_sym_25 k S) (J : ℕ) (v : k → ℝ)

def aux_sym_2008 (x : Fin S.g × AuxNs75 S.g J) : ℝ :=
  (2 * S.g - 2) * (max ((z.c x.1).aux_sym_153 v x.2.ν) (aux_sym_308 v z.b z.u 1 - x.2.α * aux_sym_358 v (z.c x.1).q) +
    aux_sym_308 v z.b z.u S.r - aux_sym_308 v z.b z.u 1) + 3 * x.2.z * aux_sym_358 v (z.c x.1).q +
      S.A * ((z.c x.1).delta v (wt v z.b z.ξ) + (z.c x.1).aux_sym_8070 v x.2.ν x.2.m)

def iInfDef_3 : ℝ := min ((2 * S.g - 2) * aux_sym_308 v z.b z.u S.r) (⨅ x, z.aux_sym_2008 J v x)

def auxDef_11054 : ℝ := S.m * (S.m - 1) / 2 * z.iInfDef_3 J v + z.aux_sym_10069 v - z.logDef_53 v

end aux_sym_25

def aux_sym_2482.gen (D : aux_sym_2482 k K S) (ν : Fin S.g) (n : ℕ) : AuxNs6542 S → K :=
  Sum.elim (fun t => (D.G ν _ t.1 * D.X.D (D.G ν _ t.2.1) - D.G ν _ t.2.1 * D.X.D (D.G ν _ t.1)) * D.G ν _ t.2.2)
    (Sum.elim (fun t => if n ≤ t.1.1 then D.G ν _ t.1 * D.G ν _ t.2 else 0) fun t => D.q ν • D.G ν _ t)

namespace aux_sym_4585

def aux_sym_907 {K : Type} [Field K] (A : Subfield K) (f : AuxNs147 K → ℝ) : Prop := ∃ n : ℕ, n ≠ 0 ∧ AuxNs3956 A fun τ => n * f τ

def linearMapDef_91 (g n₀ n₁ A : ℕ) : Prop := valuationNnrealDef_4 fun L Ω F _ _ _ _ _ X β s b => aux_sym_2928 Ω F = g →
  ∀ (r J : ℕ) (κ : AuxNs75 g J) (u : Fin r → Fin s → Ω) (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω)
    (δ θ : ℝ), 0 ≤ δ → 0 ≤ θ → (∀ a, ∀ η ∈ X.R 2 0, ξ a η = aux_sym_352 X b (u a) η) →
    AuxNs306 (fun a => β a) X b n₀ n₁ G q κ.ν u δ θ → AuxNs5263 (fun a => β a) X n₀ n₁ G q κ.ν κ.m δ →
      linearMapFinsetSumDef_2 L X β ξ ((2 * g - 2) * (max θ (aux_sym_308 (fun a => β a) b u 1 - κ.α * aux_sym_358 (fun a => β a) q) +
        aux_sym_308 (fun a => β a) b u r - aux_sym_308 (fun a => β a) b u 1) + 3 * κ.z * aux_sym_358 (fun a => β a) q + A * δ)

def auxDef_110 : Prop := auxDef_11229 fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v → ∀ (ν : Fin S.g) (n : ℕ),
  (∀ t, ∃ c, (D.aux_decl_164 ν).auxDef_9817 v n t = v c) ∧ 0 < detISupProdDef v ((D.aux_decl_164 ν).auxDef_10440 n) ((D.aux_decl_164 ν).auxDef_9817 v n) ∧
    ∀ η, η ∈ aux_decl_334 v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) n ↔
      ∃ a, aux_sym_2804 v ((D.aux_decl_164 ν).auxDef_10440 n) ((D.aux_decl_164 ν).auxDef_9817 v n) a ≤ 1 ∧ η = ∑ i, a i • D.G ν 2 i

def auxDef_3403 : Prop := auxDef_11229 fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v →
  v (S.L.factorial : k) = 1 → ∀ (ν : Fin S.g) (n : ℕ), 0 ≤ (D.aux_decl_164 ν).delta v (wt v D.b D.aux_sym_373.ξ) ∧
    0 ≤ (D.aux_decl_164 ν).aux_sym_153 v n ∧ (∀ δ, (D.aux_decl_164 ν).delta v (wt v D.b D.aux_sym_373.ξ) ≤ δ →
      AuxNs306 v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) n D.u δ ((D.aux_decl_164 ν).aux_sym_153 v n)) ∧
    ∀ θ, 0 ≤ θ → AuxNs306 v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) n D.u 0 θ →
      (D.aux_decl_164 ν).delta v (wt v D.b D.aux_sym_373.ξ) = 0 ∧ (D.aux_decl_164 ν).aux_sym_153 v n ≤ θ

def auxDef_10533 : Prop := auxDef_11229 fun S k K _ _ _ D => ∀ (v : AbsoluteValue k ℝ) (ν : Fin S.g) (n : ℕ) (m : ℕ → ℕ),
  0 ≤ (D.aux_decl_164 ν).aux_sym_8070 v n m ∧ ∀ δ, 0 ≤ δ → ((D.aux_decl_164 ν).aux_sym_8070 v n m ≤ δ ↔ AuxNs5263 v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) n m δ)

def subfieldDef_13 : Prop := ∀ (K : Type) [Field K] (A : Subfield K) (S : AuxNs38) (z : aux_sym_25 K S) (J : ℕ), z.auxDef_76 A →
  aux_sym_907 A (fun τ => (z.map τ.φ).iInfDef_3 J τ.v) ∧ aux_sym_907 A fun τ => (z.map τ.φ).auxDef_11054 J τ.v

def AuxStruct92 : Prop := auxDef_11229 fun S Ω F _ _ _ D => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω) (J n' : ℕ)
  (p : Fin n' → MvPolynomial (Fin S.s) ℤ), AuxNs311 L t → linearMapDef_91 S.g S.n₀ S.n₁ S.A → mvpolyLinIndepAevalDef p D.b D.u →
    AuxNs46 (fun β : aux_sym_3292 L t => D.aux_sym_373.iInfDef_3 J (aux_sym_7835 β.1)) → 0 ≤ aux_sym_181 fun β : aux_sym_3292 L t => D.aux_sym_373.auxDef_11054 J (aux_sym_7835 β.1)

def AuxNs29 : Prop := filterDef_8 fun I U K _ φ κ _ a => ∀ (S : AuxNs38) (F : Type) [Field F] [Algebra K F] [AuxNs699 K F]
  (D : aux_sym_2482 K F S) (J n' : ℕ) (p : Fin n' → MvPolynomial (Fin S.s) ℤ) (A : Subfield K), D.aux_sym_7050 →
  linearMapDef_91 S.g S.n₀ S.n₁ S.A → mvpolyLinIndepAevalDef p D.b D.u → D.aux_sym_373.auxDef_76 A → ∀ ε > (0 : ℝ), ∃ (C : ℝ) (Z : Finset K), (Z : Set K) ⊆ A ∧
    ∀ᶠ i in U, AuxNs9.numberFieldDef_25 fun E _ _ _ => ∀ T : Ext E, (∀ c ∈ Z, AuxStruct101 E (φ i c)) →
      auxDef_241 T (fun v => (D.aux_sym_373.map (φ i)).auxDef_11054 J v) ∧
        -(finrank ℚ E * (ε * ht (fun t => φ i (a t)) + C)) ≤ T.aux_sym_134 fun v => (D.aux_sym_373.map (φ i)).auxDef_11054 J v

structure number_field_aux {E K : Type} [Field E] [NumberField E] [Algebra E aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] (T : Ext E)
    {S : AuxNs38} (D : aux_sym_2482 aux_sym_7787 K S) (N J : ℕ) (f : Fin (dim S.g S.m) → K) (y l : AbsoluteValue aux_sym_7787 ℝ → ℝ) : Prop where
  fs : auxDef_241 T y ∧ auxDef_241 T l
  aux_sym_10069 : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim S.g S.m) → aux_sym_9762 aux_sym_7787 K, (∀ j, (Q j).aux_decl_218 0 D.X.x) →
    Real.exp (l v) * det_aux v D.X D.b S.m f Q ≤ 1
  inf : ∀ v, (2 * S.g - 2) * aux_sym_308 (T.inf v) D.b D.u S.r ≤ y (T.inf v)
  fin : ∀ v, (2 * S.g - 2) * aux_sym_308 (T.fin v) D.b D.u S.r ≤ y (T.fin v) ∨ T.fin v (N.factorial : aux_sym_7787) = 1 ∧
    ∃ ν : Fin S.g, auxDef_643 (T.fin v) D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) J D.u (y (T.fin v))

def auxDef_5947 : Prop := AuxNs9.numberFieldDef_25 fun E _ _ _ => ∀ (T : Ext E) (S : AuxNs38) (K : Type) [Field K] [Algebra aux_sym_7787 K]
  [AuxNs699 aux_sym_7787 K] (D : aux_sym_2482 aux_sym_7787 K S) (N J : ℕ) (f : Fin (dim S.g S.m) → K) (f₁ : Fin S.g → K) Z V y l, D.aux_sym_7050 →
  S.L ≤ N → AuxNs146 D.X S.m f → finrankLogFinsetDef D.X D.b S.L₁ f₁ Z V → (∀ a ∈ Z, AuxStruct101 E a) → (∀ i j, AuxStruct101 E (aux_sym_5600 D.Q' f i j)) →
  (∀ i j, AuxStruct101 E (aux_sym_5600 D.Q₁ f₁ i j)) → number_field_aux T D N J f y l → auxDef_241 T (fun v => D.aux_sym_373.auxDef_11054 J v) →
    T.aux_sym_134 (fun v => D.aux_sym_373.auxDef_11054 J v) + T.aux_sym_134 l ≤ S.m * (S.m - 1) / 2 * T.aux_sym_134 y + finrank ℚ E * V

def AuxNs182 : Prop := ∀ (g n n₀ n₁ A N L₁ J m s n' : ℕ) (A₀ ε : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ), 0 ≤ A₀ →
  linearMapDef_91 g n₀ n₁ A → 2 ≤ m → 0 < ε → ∃ A₂ : ℝ, numberFieldDef_40 n fun F K _ _ _ _ _ C => ∀ (L : ℕ) (X : Frame aux_sym_7787 K)
    (b : Fin s → aux_sym_7787) (e : ∀ w, Fin (dim g w) → K) (r : ℕ) (u : Fin r → Fin s → aux_sym_7787) (f₁ : Fin g → K) Z V,
      AuxNs177 g n₀ n₁ N L C.z X b e → (N + 1) ^ 2 ≤ L₁ → finrankLogFinsetDef X b L₁ f₁ Z V → ht b ≤ A₀ * (C.H + 1) → AuxNs4866 p b u →
        numberFieldMatrixDetDef_28 g n₀ n₁ N J m X b e u ε (V + ε * (C.H + 1) + A₂)

end aux_sym_4585

end aux_sym_5167.AuxNs6225.AuxStruct29
