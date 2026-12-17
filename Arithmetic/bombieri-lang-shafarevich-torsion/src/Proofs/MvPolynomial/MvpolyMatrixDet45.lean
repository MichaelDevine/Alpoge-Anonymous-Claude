import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly28

set_option autoImplicit false
noncomputable section
namespace aux_sym_8136
open MvPolynomial AuxNs5946 Filter Topology

section maps
variable {k : Type} [Field k] {N d : ℕ}

abbrev aux_sym_87 (N d : ℕ) : Type := Finset.finsuppAntidiag (Finset.univ : Finset (Fin (N + 1))) d
abbrev AuxNs165 (N d : ℕ) : Type := Fin (N + 1) × aux_sym_87 N d
def aux_sym_4531 (f : AuxNs165 N d → k) (i : Fin (N + 1)) : MvPolynomial (Fin (N + 1)) k := ∑ α : aux_sym_87 N d, monomial α.1 (f (i, α))
def aux_sym_387 (f : AuxNs165 N d → k) (x : Fin (N + 1) → k) : Fin (N + 1) → k := fun i => eval x (aux_sym_4531 f i)
def aux_sym_340 (N d : ℕ) (k : Type) [Field k] : Set (AuxNs165 N d → k) := {f | ∀ x, aux_sym_387 f x = 0 → x = 0}
def AuxNs39 (f g : AuxNs165 N d → k) : Prop :=
  ∃ γ : (Fin (N + 1) → k) ≃ₗ[k] (Fin (N + 1) → k), ∀ x, aux_sym_387 g (γ x) = γ (aux_sym_387 f x)
def aux_sym_211 (f : AuxNs165 N d → k) : MvPolynomial (Fin (N + 1)) k := (Matrix.of fun i j => pderiv j (aux_sym_4531 f i)).det
def mvpolyEvalDef_5 (f : AuxNs165 N d → k) : Prop :=
  ∃ P : MvPolynomial (Fin (N + 1)) k, P ≠ 0 ∧ ∀ x, eval x (aux_sym_211 f) = 0 → ∀ n, eval ((aux_sym_387 f)^[n] x) P = 0
def mvpolyEvalProdDef (f : AuxNs165 N d → k) (P Q : MvPolynomial (Fin (N + 1)) k) : Prop :=
  ∀ x, (∀ y, aux_sym_387 f y = x → eval y (aux_sym_211 f) ≠ 0) → eval x Q = ∏ᶠ y ∈ {y | aux_sym_387 f y = x}, eval y P
def push (f : AuxNs165 N d → k) (P : MvPolynomial (Fin (N + 1)) k) : MvPolynomial (Fin (N + 1)) k :=
  Classical.epsilon (mvpolyEvalProdDef f P)
def spec (f : AuxNs165 N d → k) (n : ℕ) : Set k :=
  {J | ∃ x, x ≠ 0 ∧ (aux_sym_387 f)^[n] x = x ∧ J = ∏ i ∈ Finset.range n, eval ((aux_sym_387 f)^[i] x) (aux_sym_211 f)}
def auxDef_6277 (Y : Set (AuxNs165 N d → k)) : Prop :=
  auxDef_7465 (aux_sym_340 N d k) Y ∧ dim Y = 1 ∧ (∀ f ∈ Y, ∀ g ∈ Y, spec f = spec g) ∧ ∃ f ∈ Y, ∃ g ∈ Y, ¬ AuxNs39 f g
def auxDef_4613 (N d : ℕ) (k : Type) [Field k] : Set (AuxNs165 N d → k) := ⋃₀ {Y | auxDef_6277 Y}
def aux_decl_196 (N d : ℕ) (k : Type) [Field k] : AuxNs165 N d → k := fun p => if p.2.1 = Finsupp.single p.1 d then 1 else 0
def mvpolyDef_7 (f : AuxNs165 1 d → k) : Prop := ∃ q : MvPolynomial (Fin 2) k,
  q.IsHomogeneous 4 ∧ Squarefree q ∧ aux_sym_211 f ^ 2 * q = C ((d : k) ^ 3) * bind₁ (aux_sym_4531 f) q
end maps

section aux_sym_6661
variable {N d : ℕ}
def coeffDef_36 (f : AuxNs165 N d → aux_sym_7787) (n : ℕ) : ℝ :=
  aux_decl_136 (fun α : ((push f)^[n] (aux_sym_211 f)).support => ((push f)^[n] (aux_sym_211 f)).coeff α) / (d : ℝ) ^ ((N + 1) * n)
def aux_sym_9539 (f : AuxNs165 N d → aux_sym_7787) : ℝ := limUnder atTop (coeffDef_36 f)
def aux_sym_3024 (f : AuxNs165 N d → aux_sym_7787) : ℝ := sInf (aux_decl_136 '' {g | AuxNs39 f g})
def AuxNs823 (f : AuxNs165 N d → aux_sym_7787) (D : ℕ) : Prop := ∃ T : Fin D → AuxNs165 N d → aux_sym_7787, ∀ σ : aux_sym_7787 ≃+* aux_sym_7787, ∃ j, AuxNs39 (σ ∘ f) (T j)
end aux_sym_6661

def auxDef_6647 : Prop := ∀ N d, 2 ≤ d → ∀ f ∈ aux_sym_340 N d aux_sym_7787, (∀ P, ∃! Q, mvpolyEvalProdDef f P Q) ∧
  Tendsto (coeffDef_36 f) atTop (𝓝 (aux_sym_9539 f)) ∧ (∀ g, AuxNs39 f g → aux_sym_9539 g = aux_sym_9539 f) ∧ (mvpolyEvalDef_5 f → aux_sym_9539 f = 0)
def auxDef_7971 : Prop := ∀ N d, 2 ≤ d → ∀ (m : ℕ) (P : Fin (m + 1) → MvPolynomial (AuxNs165 N d) aux_sym_7787),
  (∀ f ∈ aux_sym_340 N d aux_sym_7787, eval f (P 0) ≠ 0 ∧ (∀ g, AuxNs39 f g → ∀ j, eval g (P j) / eval g (P 0) = eval f (P j) / eval f (P 0)) ∧
    ∃ T : Finset (AuxNs165 N d → aux_sym_7787), ∀ g ∈ aux_sym_340 N d aux_sym_7787,
      (∀ j, eval g (P j) / eval g (P 0) = eval f (P j) / eval f (P 0)) → ∃ t ∈ T, AuxNs39 g t) →
  ∃ C : ℝ, ∀ f ∈ aux_sym_340 N d aux_sym_7787,
    aux_sym_3024 f ≤ C * aux_decl_136 (fun j => eval f (P j)) + C ∧ aux_decl_136 (fun j => eval f (P j)) ≤ C * aux_sym_3024 f + C
def AuxNs455 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d : ℕ), 2 ≤ d →
  aux_sym_223 (aux_sym_340 N d k) (auxDef_4613 N d k) ∧ aux_decl_196 N d k ∈ aux_sym_340 N d k \ auxDef_4613 N d k
def auxDef_5924 : Prop := ∀ N d, 2 ≤ d → ∃ C : ℝ, ∀ f ∈ aux_sym_340 N d aux_sym_7787,
  aux_sym_9539 f ≤ C * aux_sym_3024 f + C ∧ (f ∉ auxDef_4613 N d aux_sym_7787 → aux_sym_3024 f ≤ C * aux_sym_9539 f + C)
def aux_sym_6479 : Prop := ∀ N d, 2 ≤ d → ∀ Y : Set (AuxNs165 N d → aux_sym_7787), auxDef_6277 Y → ∀ C : ℝ, {f ∈ Y | C * aux_sym_9539 f + C < aux_sym_3024 f}.Infinite
def auxDef_267 : Prop := ∀ N d, 2 ≤ d → ∀ (D : ℕ) (b : ℝ), ∃ T : Finset (AuxNs165 N d → aux_sym_7787),
  ∀ f ∈ aux_sym_340 N d aux_sym_7787 \ auxDef_4613 N d aux_sym_7787, AuxNs823 f D → (aux_sym_9539 f ≤ b ∨ mvpolyEvalDef_5 f) → ∃ t ∈ T, AuxNs39 f t

def AuxNs305 : Prop := auxDef_6647 ∧ auxDef_7971 ∧ AuxNs455 ∧ auxDef_5924 ∧ aux_sym_6479 ∧ auxDef_267

def tendstoNhdsFilterDef_8 : Prop := ∀ d, 2 ≤ d → ∀ f ∈ aux_sym_340 1 d aux_sym_7787, ∀ (c : Fin (2 * d - 2) → Fin 2 → aux_sym_7787),
  aux_sym_211 f = ∏ j, (C (c j 1) * X 0 - C (c j 0) * X 1) →
  Tendsto (fun n : ℕ => ∑ j, aux_decl_136 ((aux_sym_387 f)^[n] (c j)) / (d : ℝ) ^ n) atTop (𝓝 (aux_sym_9539 f))
def AuxNs36 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (d : ℕ), 2 ≤ d → ∀ f ∈ auxDef_4613 1 d k, mvpolyDef_7 f

end aux_sym_8136
