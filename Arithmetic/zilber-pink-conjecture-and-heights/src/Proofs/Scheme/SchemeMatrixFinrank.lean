import Proofs.Matrix.MatrixDetTrace6
import Proofs.Scheme.SchemeIntermediateFieldMvpoly

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev Sub (r : ℕ) := Submodule ℚ (Matrix (Fin r) (Fin r) ℚ)
def aux_sym_358 (T : aux_sym_3628 (g + r)) : aux_sym_3628 g := T.submatrix (Fin.castAdd r) (Fin.castAdd r)
def aux_sym_8626 {R : Type} (A : AuxNs196 (g + r) R) : AuxNs196 g R :=
  A.submatrix (Sum.map (Fin.castAdd r) (Fin.castAdd r)) (Sum.map (Fin.castAdd r) (Fin.castAdd r))
def aux_sym_7649 (T : aux_sym_3628 (g + r)) : AuxNs196 (g + r) ℂ := fromCols (aux_sym_1179 T) (Matrix.of fun a =>
  Fin.addCases (fun i => star (aux_sym_1179 T a (Fin.castAdd r i))) fun j => low ℂ g j a)
def aux_sym_8744 (T : aux_sym_3628 (g + r)) : AuxNs196 (g + r) ℂ := aux_sym_7649 T * fromBlocks (I • 1) 0 0 (-I • 1) * (aux_sym_7649 T)⁻¹
def toC {G : ℕ} (A : AuxNs196 G ℚ) : AuxNs196 G ℂ := A.map (Rat.cast : ℚ → ℂ)
def aux_sym_13 {G : ℕ} (𝔩 : Lie G) : Submodule ℂ (AuxNs196 G ℂ) := Submodule.span ℂ (toC '' (𝔩 : Set (AuxNs196 G ℚ)))
def auxDef_2505 (A : AuxNs196 (g + r) ℚ) : Prop := aux_sym_2941 A ∧ ∃ c : ℚ, ∀ j, A *ᵥ low ℚ g j = c • low ℚ g j
def aux_sym_5787 (𝔩 : Lie (g + r)) (T : aux_sym_3628 (g + r)) : Prop :=
  T ∈ aux_sym_10858 g r ∧ (∀ A ∈ 𝔩, auxDef_2505 A) ∧ ∀ A ∈ 𝔩, aux_sym_8744 T * toC A - toC A * aux_sym_8744 T ∈ aux_sym_13 𝔩
def aux_sym_7570 (𝔥 : Lie (g + r)) (T : aux_sym_3628 (g + r)) : Prop := T ∈ aux_sym_10858 g r ∧ (∀ A ∈ 𝔥, auxDef_2505 A) ∧ aux_sym_8744 T ∈ aux_sym_13 𝔥
def aux_sym_179 (𝔩 : Lie (g + r)) (T₀ : aux_sym_3628 (g + r)) : Set (aux_sym_3628 (g + r)) := {T ∈ aux_sym_10858 g r | aux_sym_8744 T - aux_sym_8744 T₀ ∈ aux_sym_13 𝔩}
def aux_sym_5355 {G : ℕ} (𝔩 : Lie G) (T : aux_sym_3628 G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => aux_sym_9036 T * toC A * aux_sym_1179 T) '' (𝔩 : Set (AuxNs196 G ℚ))))
def aux_decl_364 (T : aux_sym_3628 (g + r)) : Lie (g + r) := sInf {𝔥 | aux_sym_8744 T ∈ aux_sym_13 𝔥}
def aux_decl_215 (g : ℕ) (𝔲 : Sub r) : Lie (g + r) := LieSubalgebra.lieSpan ℚ _
  {A | ∃ S ∈ 𝔲, A = fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0}
def aux_sym_2974 (𝔲 : Sub r) (T : aux_sym_3628 (g + r)) : Lie (g + r) := aux_decl_364 T ⊔ aux_decl_215 g 𝔲
def aux_sym_216 (𝔥 : Lie (g + r)) : Set (AuxNs196 (g + r) ℚ) :=
  {A ∈ 𝔥 | aux_sym_8626 A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔥, ∃ B ∈ 𝔥, C = aux_sym_8626 (A * B - B * A)}}
def aux_sym_1601 (𝔥 : Lie (g + r)) (N : ℕ) : Prop := ∃ γ : aux_sym_5458 (g + r), AuxNs3229 γ ∧ 𝔥.toSubmodule ≤ Submodule.span ℚ
  {A ∈ 𝔥 | ∃ B : AuxNs196 (g + r) ℤ, (∀ i j, |B i j| ≤ N) ∧ aux_sym_345 B = aux_sym_345 γ.1 * A * aux_sym_345 γ⁻¹.1}

def aux_sym_376 (T : aux_sym_3628 (g + r)) (y : aux_sym_6975 (g + r) → ℚ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin (g + r) → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin (g + r) → ℂ := fun j => Fin.addCases (fun i => (n i : ℂ)) (fun _ => 0) j + a j
    let b : Fin (g + r) → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ T *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
abbrev aux_sym_3063 (g r M : ℕ) := Option {p : Fin r × Fin r // p.1 ≤ p.2} × aux_sym_6119 g M
def co (M : ℕ) (T : aux_sym_3628 (g + r)) (k : aux_sym_3063 g r M) : ℂ := aux_sym_376 T (Sum.elim
  (Fin.addCases (fun i => ((k.2 (.inl i) : ℕ) : ℚ) / M) fun _ => 0)
  (Fin.addCases (fun i => ((k.2 (.inr i) : ℕ) : ℚ) / M) fun j =>
    k.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then -1 else 0))
def aux_sym_5353 (g r M : ℕ) : Subgroup (aux_sym_5458 (g + r)) :=
  Subgroup.closure {γ | AuxNs3229 γ ∧ ∀ T ∈ aux_sym_10858 g r, aux_sym_5591 (co M T) (co M (aux_sym_47 γ.1 T))}
def aux_sym_176 {κ κ' : Type} (α : κ' → κ →₀ ℕ) (x : κ → ℂ) (i : κ') : ℂ := (α i).prod fun k e => x k ^ e
def aux_sym_317 (o : Option {p : Fin r × Fin r // p.1 ≤ p.2}) (j : Fin r) : ℚ :=
  o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
def sumDef_207 {M : ℕ} (𝔲 : Sub r) (β β' : aux_sym_3063 g r M →₀ ℕ) : Prop := β.degree = β'.degree ∧ ∀ S ∈ 𝔲,
  (β.sum fun k e => (e : ℚ) * (aux_sym_317 k.1 ⬝ᵥ S *ᵥ aux_sym_317 k.1)) = β'.sum fun k e => (e : ℚ) * (aux_sym_317 k.1 ⬝ᵥ S *ᵥ aux_sym_317 k.1)
structure AuxNs462 (g r M : ℕ) (𝔲 : Sub r) where
  n : ℕ
  α : Fin n → aux_sym_3063 g r M →₀ ℕ
  𝒯 : Finset (Finset (Fin n))
  symm : ∀ S ∈ 𝔲, S.IsSymm
  model : F.AuxNs400 (aux_sym_10858 g r) (fun T => aux_sym_176 α (co M T)) 𝒯
  sep : ∀ T ∈ aux_sym_10858 g r, ∀ T' ∈ aux_sym_10858 g r,
    aux_sym_5591 (aux_sym_176 α (co M T)) (aux_sym_176 α (co M T')) ↔ T' ∈ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 (aux_decl_215 g 𝔲) T)
  perm : ∀ π : aux_sym_6119 g M ≃ aux_sym_6119 g M, ∀ i, ∃ i', α i' = (α i).mapDomain (Prod.map id π)
  hom : ∀ i i', sumDef_207 𝔲 (α i) (α i')
  gen : ∀ T ∈ aux_sym_10858 g r, ∀ s : Finset (aux_sym_3063 g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, sumDef_207 𝔲 β β') →
    ∃ (γ : aux_sym_3063 g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
      ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l)
namespace AuxNs462
variable {M : ℕ} {𝔲 : Sub r} (D : AuxNs462 g r M 𝔲)
def θ (T : aux_sym_3628 (g + r)) : Fin D.n → ℂ := aux_sym_176 D.α (co M T)
abbrev aux_sym_4243 := F.aux_sym_4243 D.θ
def aux_sym_1043 (_ : AuxNs462 g r M 𝔲) (S : Set (aux_sym_3628 (g + r))) : Prop :=
  ∃ 𝔥 T, aux_sym_7570 𝔥 T ∧ aux_decl_215 g 𝔲 ≤ 𝔥 ∧ S = aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T)
def aux_sym_251 (_ : AuxNs462 g r M 𝔲) (T : aux_sym_3628 (g + r)) : Set (aux_sym_3628 (g + r)) := aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 (aux_sym_2974 𝔲 T) T)
def AuxStruct232 (_ : AuxNs462 g r M 𝔲) (S : Set (aux_sym_3628 (g + r))) (N : ℕ) : Prop :=
  ∃ 𝔥 T, aux_sym_7570 𝔥 T ∧ aux_sym_1601 𝔥 N ∧ S = aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T)
def aux_decl_367 (K : Subfield ℂ) (T : aux_sym_3628 (g + r)) := F.aux_decl_367 (aux_sym_10858 g r) D.θ K T
def aux_sym_7125 (T : aux_sym_3628 (g + r)) : ℕ := F.dim (aux_sym_10858 g r) D.aux_sym_4243 (D.aux_decl_367 F.aux_sym_4014 T)
def aux_sym_4047 (W : Set (aux_sym_3628 (g + r))) : ℤ := F.aux_sym_3781 (aux_sym_10858 g r) D.aux_sym_4243 D.aux_sym_1043 W
def AuxNs156 (V : Set (aux_sym_3628 (g + r))) (T : aux_sym_3628 (g + r)) : Prop := F.AuxNs156 (aux_sym_10858 g r) D.θ D.aux_sym_251 V T
def AuxNs6770 (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (p : ℕ → aux_sym_3628 (g + r)) (q : aux_sym_3628 (g + r)) : Prop :=
  q ∈ aux_sym_10858 g r ∧ ∀ f ∈ F.mvpolyComplexCoeffDef_14 D.θ K, f q = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (p m) = 0
end AuxNs462
structure RingHomComplexStruct2 (σ : ℂ ≃+* ℂ) (T T' : aux_sym_3628 (g + r)) (u : ℕ → AuxNs196 (g + r) ℤ) : Prop where
  src : T ∈ aux_sym_10858 g r
  tgt : T' ∈ aux_sym_10858 g r
  pure : AuxNs1714 σ (aux_sym_358 T) (aux_sym_358 T') fun N => aux_sym_8626 (u N)
  aux_sym_6375 : ∀ N N', 0 < N' → N ∣ N' → AuxNs1940 N (u N) (u N')
  row : ∀ N j, u N (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1
  mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
    AuxNs1940 N ((u N)ᵀ * J (Fin (g + r)) ℤ * u N) (k • J (Fin (g + r)) ℤ)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : aux_sym_6975 (g + r) → ℤ,
    σ (aux_sym_376 T fun i => (y i : ℚ) / N) = κ * aux_sym_376 T' fun i => ((u N' *ᵥ y) i : ℚ) / N
structure AuxNs386 (𝔮 𝔟 h_step_15204 : Lie (g + r)) (𝔲 : Sub r) : Prop where
  le : 𝔟 ≤ 𝔮 ∧ 𝔮 ≤ 𝔟.normalizer ∧ h_step_15204 ≤ 𝔮 ∧ aux_decl_215 g 𝔲 ≤ h_step_15204 ⊓ 𝔟
  ex : ∀ T, aux_sym_7570 𝔮 T → ∃ T' ∈ aux_sym_179 𝔟 T, aux_sym_7570 h_step_15204 T' ∧ aux_sym_5355 (h_step_15204 ⊓ 𝔟) T' = Module.finrank ℚ 𝔲
def aux_sym_6586 (g₁ r₁ g r : ℕ) : Fin (g₁ + r₁) ⊕ Fin (g + r) ≃ Fin ((g₁ + g) + (r₁ + r)) :=
  ((finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)).trans
    ((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv)
def aux_sym_2836 {g₁ r₁ : ℕ} (s : aux_sym_3628 (g₁ + r₁)) (T : aux_sym_3628 (g + r)) : aux_sym_3628 ((g₁ + g) + (r₁ + r)) :=
  reindex (aux_sym_6586 g₁ r₁ g r) (aux_sym_6586 g₁ r₁ g r) (fromBlocks s 0 0 T)
def complexDistDef_15 (T : ℂ → aux_sym_3628 (g + r)) : Prop := aux_sym_8435 (aux_sym_6188 T) ∧ ∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ aux_sym_10858 g r
def submoduleDef_29 (g r M : ℕ) (𝔲 : Sub r) (V : Set (aux_sym_3628 (g + r))) : Prop := ∃ j₀ : Fin r,
  𝔲 = Submodule.span ℚ {single j₀ j₀ 1} ∧
    V ⊆ aux_sym_1032 (aux_sym_5353 g r M) {T ∈ aux_sym_10858 g r | ∀ j ≠ j₀, ∀ a ≠ Fin.natAdd g j, T a (Fin.natAdd g j) = 0}
abbrev AuxNs2220 := ∀ g r _M : ℕ, Sub r → Set (aux_sym_3628 (g + r)) → Prop
def AuxNs366 : AuxNs2220 := fun _ _ _ _ _ => True
def aux_sym_9184 (P : ∀ (g r M : ℕ) (𝔲 : Sub r), AuxNs462 g r M 𝔲 → Prop) : Prop :=
  ∀ g, AuxNs1460 fun M => ∀ r 𝔲 D, P g r M 𝔲 D

def auxDef_8166 : Prop := ∀ g, AuxNs1460 fun M => ∀ r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → Nonempty (AuxNs462 g r M 𝔲)
def auxDef_5661 : Prop := ∀ g r σ (T : aux_sym_3628 (g + r)) τ' u₀, T ∈ aux_sym_10858 g r → AuxNs1714 σ (aux_sym_358 T) τ' u₀ → ∀ L, 0 < L →
  ∃ T' u, RingHomComplexStruct2 σ T T' u ∧ aux_sym_358 T' = τ' ∧ (∀ N, aux_sym_8626 (u N) = u₀ N) ∧
    ∀ j, u L *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 = Pi.single (.inr (Fin.natAdd g j)) 1
def auxDef_2911 : Prop := ∀ g r σ (T T' : aux_sym_3628 (g + r)) u (𝔲 : Sub r), RingHomComplexStruct2 σ T T' u → (∀ S ∈ 𝔲, S.IsSymm) →
  aux_sym_5355 (aux_sym_2974 𝔲 T') T' = aux_sym_5355 (aux_sym_2974 𝔲 T) T ∧ AuxNs339 u (aux_sym_216 (aux_sym_2974 𝔲 T)) (aux_sym_216 (aux_sym_2974 𝔲 T'))
def schemeFinrankDef : Prop := aux_sym_9184 fun g r M 𝔲 D => F.Spec (aux_sym_10858 g r) D.θ D.aux_sym_1043 D.aux_sym_251 D.AuxStruct232 (ex (1 / (2 * M ^ 2))) ∧
  ∀ 𝔥 T, aux_sym_7570 𝔥 T → aux_decl_215 g 𝔲 ≤ 𝔥 →
    F.dim (aux_sym_10858 g r) D.aux_sym_4243 (aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T)) + Module.finrank ℚ 𝔲 = aux_sym_5355 𝔥 T
def complexDistDef_20 : Prop := ∀ g, AuxNs1460 fun M => ∀ r (T : ℂ → aux_sym_3628 (g + r)) (c₀ : aux_sym_3063 g r M), complexDistDef_15 T →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, co M (T t) c₀ ≠ 0) →
  ∃ 𝔩, aux_sym_5787 𝔩 (T 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ aux_sym_179 𝔩 (T 0)) ∧
    ∀ a b, mvpolyComplexDistDef_12 a (aux_sym_6188 T) → mvpolyComplexDistDef_12 b (fun t => F.aux_sym_138 (co M) c₀ (T t)) → aux_sym_5355 𝔩 (T 0) + 1 ≤ a + b
def complexDistDef_19 : Prop := aux_sym_9184 fun g r _ 𝔲 D => ∀ V (T : ℂ → aux_sym_3628 (g + r)), F.aux_sym_223 (aux_sym_10858 g r) D.aux_sym_4243 V → complexDistDef_15 T →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → mvpolyComplexDistDef_12 1 (aux_sym_6188 T) →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ∉ aux_sym_179 (aux_decl_215 g 𝔲) (T 0)) → D.AuxNs156 V (T 0)
def complexSumDef_7 : Prop := ∀ g, AuxNs1460 fun M => ∀ r (W : Set (aux_sym_3628 (g + r))), F.auxDef_14139 (aux_sym_10858 g r) (F.aux_sym_4243 (co M)) W →
  ∃ (B : Set (aux_sym_3628 (g + r))) (h : aux_sym_3628 (g + r) → ℂ) (𝔩 : Lie (g + r)), B ⊆ W ∧ h ∈ F.aux_sym_4243 (co M) ∧ (∃ T ∈ W, h T ≠ 0) ∧
    (∀ T ∈ W, h T ≠ 0 → T ∈ aux_sym_1032 (aux_sym_5353 g r M) B) ∧
    (∀ T ∈ B, aux_sym_5787 𝔩 T ∧ B ⊆ aux_sym_179 𝔩 T ∧ ∀ h_step_24355, B ⊆ aux_sym_179 h_step_24355 T → 𝔩 ≤ h_step_24355) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → aux_sym_5458 (g + r)),
      (∀ i, γ i ∈ aux_sym_5353 g r M ∧ ∀ T ∈ B, aux_sym_47 (γ i).1 T ∈ B) ∧ ∀ Y, auxDef_2505 Y →
        A * Y - Y * A = ∑ i, c i • (aux_sym_345 (γ i).1 * Y * aux_sym_345 (γ i)⁻¹.1 - Y)
def finsetCardDef_18 : Prop := aux_sym_9184 fun g r _ _ D => ∀ (g₁ r₁ : ℕ) V (ε : ℝ), F.aux_sym_223 (aux_sym_10858 g r) D.aux_sym_4243 V → 0 < ε → ∃ C : ℝ,
  ∀ s ∈ aux_sym_10858 g₁ r₁, ∀ (k N : ℕ) (S : Finset (aux_sym_3628 (g + r))), 1 ≤ N →
    (∀ p ∈ S, p ∈ V ∧ F.dim (aux_sym_10858 g r) D.aux_sym_4243 (D.aux_sym_251 p) = k ∧ ∃ 𝔥, aux_sym_7570 𝔥 (aux_sym_2836 s p) ∧ aux_sym_1601 𝔥 N ∧
      ∀ T ∈ aux_sym_10858 g r, aux_sym_7570 𝔥 (aux_sym_2836 s T) → T ∈ D.aux_sym_251 p) →
    (∀ p ∈ S, ∀ q ∈ S, aux_sym_5591 (D.θ p) (D.θ q) → p = q) → C * (N : ℝ) ^ ε < S.card → ∃ p ∈ S, D.AuxNs156 V p

def SL : Prop := ∀ g r (𝔮 𝔟 : Lie (g + r)) (𝔲 : Sub r) T, aux_sym_7570 𝔮 T → 𝔟 ≤ 𝔮 → 𝔮 ≤ 𝔟.normalizer → aux_decl_215 g 𝔲 ≤ 𝔟 →
  ∃ h_step_15204 aux_sym_2540, 𝔲 ≤ aux_sym_2540 ∧ AuxNs386 𝔮 𝔟 h_step_15204 aux_sym_2540 ∧ ((∀ A ∈ 𝔮, ∀ B ∈ 𝔮, IsNilpotent A → IsNilpotent B → aux_sym_8626 A = 0 →
    aux_sym_8626 B = 0 → A * B - B * A ∈ aux_decl_215 g 𝔲) → aux_sym_2540 = 𝔲)
def auxDef_2668 : Prop := aux_sym_9184 fun g r M 𝔲 D => ∀ (𝔮 : Lie (g + r)) (𝒰 : Ultrafilter ℕ) (p : ℕ → aux_sym_3628 (g + r)) (z : ℕ),
  aux_decl_215 g 𝔲 ≤ 𝔮 → 0 < z → (∀ m, aux_sym_7570 𝔮 (p m) ∧ D.aux_sym_7125 (p m) = z) → ∃ 𝔟 q, aux_decl_215 g 𝔲 ≤ 𝔟 ∧ 𝔟 ≤ 𝔮 ∧
    aux_sym_7570 (𝔮 ⊓ 𝔟.normalizer) q ∧ D.AuxNs6770 F.aux_sym_4014 𝒰 p q ∧ Module.finrank ℚ 𝔲 < aux_sym_5355 𝔟 q ∧
    ∀ h_step_15204 aux_sym_2540 (D₁ : AuxNs462 g r M aux_sym_2540), AuxNs386 (𝔮 ⊓ 𝔟.normalizer) 𝔟 h_step_15204 aux_sym_2540 → ∃ (a a' : ℕ → aux_sym_3628 (g + r)), ∃ q' ∈ aux_sym_179 𝔟 q,
      aux_sym_7570 h_step_15204 q' ∧ D₁.AuxNs6770 F.aux_sym_4014 𝒰 a' q' ∧ ∀ᶠ m in (𝒰 : Filter ℕ), D.aux_decl_367 F.aux_sym_4014 (a m) = D.aux_decl_367 F.aux_sym_4014 (p m) ∧
        a' m ∈ aux_sym_179 𝔟 (a m) ∧ aux_sym_5787 𝔟 (a m) ∧ aux_sym_7570 h_step_15204 (a' m) ∧ D₁.aux_sym_7125 (a' m) = 0 ∧
        aux_sym_5355 𝔟 q + D₁.aux_sym_7125 q' + z ≤ aux_sym_5355 (𝔟 ⊓ aux_sym_2974 𝔲 (a m)) (a m) + D.aux_sym_7125 q
def auxDef_11668 (cls : AuxNs2220) : Prop := aux_sym_9184 fun g r M 𝔲 D => ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → aux_sym_3628 (g + r)) q,
  (∀ m, p m ∈ aux_sym_10858 g r) → D.AuxNs6770 F.aux_sym_4014 𝒰 p q → cls g r M 𝔲 (D.aux_decl_367 F.aux_sym_4014 q) →
    ∀ᶠ m in (𝒰 : Filter ℕ), D.aux_sym_4047 (D.aux_decl_367 F.aux_sym_4014 q) ≤ D.aux_sym_4047 (D.aux_decl_367 F.aux_sym_4014 (p m))
def auxDef_9695 (cls : AuxNs2220) : Prop := aux_sym_9184 fun g r M 𝔲 D => ∀ V, F.auxDef_14139 (aux_sym_10858 g r) D.aux_sym_4243 V → cls g r M 𝔲 V →
  {W | F.auxDef_1201 (aux_sym_10858 g r) D.aux_sym_4243 D.aux_sym_1043 V W}.Finite

def finrankComplexDef_4 (cls : AuxNs2220) : Prop := aux_sym_9184 fun g r M 𝔲 D => ∀ (E : Subfield ℂ) V, FiniteDimensional ℚ E →
  ex (1 / (2 * M ^ 2)) ∈ E → F.aux_sym_223 (aux_sym_10858 g r) (F.mvpolyComplexCoeffDef_14 D.θ E) V → cls g r M 𝔲 V → ∃ c k : ℕ,
    ∀ d, ∀ p ∈ V, F.AuxNs823 E d (D.θ p) → ¬ D.AuxNs156 V p → D.AuxStruct232 (D.aux_sym_251 p) (c * d ^ k) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : aux_sym_3628 (g + r)) (𝔫 : Lie (g + r)), (∀ y ∈ E, σ y = y) ∧ F.AuxNs39 (aux_sym_10858 g r) D.θ σ p p' ∧
        aux_sym_5787 𝔫 p' ∧ aux_decl_215 g 𝔲 ≤ 𝔫 ∧ aux_sym_179 𝔫 p' ⊆ aux_sym_179 (aux_sym_2974 𝔲 p') p' ∧ Module.finrank ℚ 𝔲 < aux_sym_5355 𝔫 p' ∧ aux_sym_1601 𝔫 c
def auxDef_9597 : Prop := (finrankComplexDef_4 submoduleDef_29 → subgroupDef_17) ∧ (finrankComplexDef_4 AuxNs366 → subgroupDef_41 ∧ subgroupDef_17)

theorem aux_eq_lem_3413 {A : Type} : @aux_sym_2832.aux_sym_223 A = @F.aux_sym_223 A := rfl
theorem aux_eq_lem_15973 {A : Type} : @aux_sym_2832.auxDef_7149 A = @F.auxDef_7149 A := rfl
theorem aux_eq_lem_15571 {A : Type} : @aux_sym_2832.auxDef_13087 A = @F.auxDef_13087 A := rfl
end aux_sym_2832
