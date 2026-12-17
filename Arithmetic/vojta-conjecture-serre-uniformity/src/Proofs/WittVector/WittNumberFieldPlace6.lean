module
public import Proofs.WittVector.WittMvpolyPoly4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_286
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 NumberField Module aux_sym_4157
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)

def wittMvpolyIdealDef_13 {γ Φ B : Type} {s : ℕ} (𝓜 : AuxNs400 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (𝒞 : Set (aux_sym_371 Φ B s)) (l D n k p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p), AuxNs1139 I c →
    ∃ Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin s => n, Q ≠ 0 ∧ Q ∈ submoduleDef_45 p _ _ 1 k ∧
      ∀ κ ∈ 𝒞, ∃ R, R ∈ submoduleDef_45 p _ _ 1 k ∧ κ.AuxNs781 𝓜 l D p n c Q R

def auxDef_9857 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B), 0 < s →
  ∃ D c : ℕ, ∀ l : ℕ, ∃ n W k : ℕ, 0 < n ∧ ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), mvpolyPolyIdealDef_4 𝓜 I →
    wittMvpolyIdealDef_13 𝓜 I {κ | κ.AuxNs331 l c W A} l D n k (max k A)

def numberFieldPlaceMvpolyDef_7 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    mvpolyPolyIdealDef_4 𝓜 I → mvpolyPolyIdealDef_6 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e : ℕ,
    ∀ (𝒞 : Set (aux_sym_371 Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite → wittMvpolyIdealDef_13 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → aux_sym_371 Φ B s) (b : FinitePlace F → aux_sym_371 Φ B s),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → AuxNs1139 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → aux_sym_636 c t 𝓜.dl ≠ 0 → mvpolyPolyEvalDef_14 c t ϑ 𝓜.W = 0 →
          (∀ f, aux_sym_636 c t 𝓜.dl * v f = mvpolyPolyEvalDef_14 c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).aux_sym_8097 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).aux_sym_8097 𝓜 v u i) ≤ 1) →
          d * J ≤ numberFieldPlaceLogDef_2 (fun κ : aux_sym_371 Φ B s => κ.aux_sym_5421 𝓜 l D v u) a b → mvpolyDef_257 e (r * J) t

def AuxNs1295 : Prop := mvpolyIdealDef_9 → wittMvpolyIdealDef_8 →
  (∀ (p : ℕ) [Fact p.Prime], aux_sym_5167.aux_sym_10678.AuxNs5246.auxDef_12423 p (aux_sym_1256.aux_sym_7932 p)) → auxDef_9857

def auxDef_5884 : Prop :=
  AuxNs272.wittMvpolyIdealDef_6 → AuxNs4618 → numberFieldPlaceSumDef → (auxDef_239 fun _ => True) → numberFieldPlaceMvpolyDef_7

def auxDef_6676 : Prop := auxDef_9857 → numberFieldPlaceMvpolyDef_7 → auxDef_10285 → AuxNs6374 → numberFieldMvpolyFinrankDef_56 Set.univ

theorem of_prime_lem_99 (aux_sym_6581 : ∀ (p : ℕ) [Fact p.Prime], aux_sym_5167.aux_sym_10678.AuxNs5246.auxDef_12423 p (aux_sym_1256.aux_sym_7932 p))
    (family : AuxNs272.wittMvpolyIdealDef_6) (aux_sym_10631 : mvpolyIdealDef_9) (aux_sym_7374 : wittMvpolyIdealDef_8) (cover : AuxNs4618)
    (finite : auxDef_10285) (sizes : numberFieldPlaceSumDef) (values : numberFieldPlaceIdealDef_9) (below : numberFieldPlaceFinrankDef_16) (loc : logDef_72)
    (height : numberFieldLogDef_4) (aux_sym_4795 : AuxNs3038) (choice : auxDef_6749) (aux_sym_4531 : AuxNs1295)
    (formula : auxDef_5884) (gate : auxDef_6676) : auxDef_4106 := fun product =>
  gate (aux_sym_4531 aux_sym_10631 aux_sym_7374 aux_sym_6581) (formula family cover sizes product) finite
    (choice sizes values (aux_sym_4795 below) loc height)

end aux_sym_5167.V.aux_sym_286
