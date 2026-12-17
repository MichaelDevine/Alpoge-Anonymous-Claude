module
public import Proofs.Calculus.TracePrimeDeriv
public import Proofs.NumberField.NumberFieldPlaceMvpoly30

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs5666
open aux_sym_4157 NumberField Height MvPolynomial Module

def numberFieldFinrankLogDef_73 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : AuxNs6103.aux_sym_280 P m 0 f),
    auxDef_4018 g P T → auxDef_12278 g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, AuxNs6360 g P.x (f i / f 0)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), AuxNs3351 P.x y → aux_sym_6190 (e g) (y ∘ T) ∨
      logHeight y / finrank ℚ F ≤ e g * P.logSumDef_13 y + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldFinrankLogDef_85 (A e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : AuxNs6103.aux_sym_280 P m 0 f),
    auxDef_4018 g P T → auxDef_12278 g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, AuxNs6360 g P.x (f i / f 0)) → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F),
      AuxNs3351 P.x y → aux_sym_6190 (e (g + finrank ℚ F)) (y ∘ T) ∨ logHeight y / finrank ℚ F ≤
        A g * (P.logSumDef_13 y + Real.log |(discr F : ℝ)| / finrank ℚ F) + e (g + finrank ℚ F)

variable (G : ℕ → ℕ)

def AuxNs1919 : Prop := ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ] (w : τ → F) (x : F)
  (R : Polynomial (MvPolynomial τ ℤ)), AuxNs4315 g R → (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))

def numberFieldMvpolyFinrankDef_101 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (f : Fin (P.n + 1) → P.K),
  auxDef_4018 g P T → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
  (∀ i, AuxNs6360 g P.x (f i / f 0)) → ∃ (p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    (∀ i, aux_sym_388 (G g) (p i) ∧ q * f i = aeval P.x (p i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), AuxNs3351 P.x y → aux_sym_6190 (G g) (y ∘ T) ∨
      logHeight y ≤ G g * (finrank ℚ F + logHeight fun i => aeval y (p i))

def AuxNs2010 : Prop := ∀ G G', Lift G G' → numberFieldSumDef_3 G → AuxNs1919 G'
def AuxNs1176 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → Field.aevalDef_24 G → AuxNs1919 G →
  numberFieldMvpolyFinrankDef_101 G'
def auxDef_11258 : Prop := ∀ G G', Lift G G' → numberFieldMvpolyFinrankDef_101 G → AuxNs2905 G (auxDef_4561 G) → numberFieldFinrankLogDef_73 G' (auxDef_4561 G')
def auxDef_13199 : Prop := ∀ G G', Lift G G' → numberFieldMvpolyFinrankDef_101 G → AuxNs1934.auxDef_9033 G G → numberFieldFinrankLogDef_85 G' G'
def auxDef_4483 : Prop := ∀ e C, numberFieldFinrankLogDef_73 e C → auxDef_8874

theorem aux_lem_24247 (size : auxDef_8560) (height : AuxNs510) (point : Field.AuxNs6760) (root : AuxNs2010)
    (sections : AuxNs1176) {G : ℕ → ℕ} (h : aux_sym_8606 G) : AuxNs5983 (aux_sym_1727 (aux_sym_1727^[3] G)) numberFieldMvpolyFinrankDef_101 := by
  have la : AuxNs5983 (aux_sym_1727^[3] G) AuxNs32.AuxNs263 := fun _ h' => size _ _ ⟨h, h'⟩
  have h₃ := h.aux_sym_9103 3
  generalize aux_sym_1727^[3] G = H at la h₃
  replace la : AuxNs5983 H^[99 ^ 0] AuxNs32.AuxNs263 := la
  have he := h₃.aux_lem_28837 0 fun _ h' => height _ _ h'
  have aux_sym_6979 := h₃.aux_lem_28837 0 fun _ h' => point _ _ h' (la.at h₃ 0)
  have aux_sym_8154 := h₃.aux_lem_28837 1 fun _ h' => root _ _ h' (he.at h₃ 1)
  exact (h₃.aux_lem_28837 2 fun _ h' => sections _ _ h' (la.at h₃ 2) (aux_sym_6979.at h₃ 2) (aux_sym_8154.at h₃ 2)).next h₃

end aux_sym_5167.V.aux_sym_7037.AuxNs5666
