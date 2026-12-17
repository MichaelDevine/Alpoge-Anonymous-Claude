import Proofs.WittVector.WittNumberFieldPlace11

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat.AuxNs21
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section Defs
variable (p : ℕ) [Fact p.Prime]
def aux_decl_454 : MvPolynomial (Fin 2) (aux_sym_7932 p) :=
  (WittVector.teichmuller p (X 0 : MvPolynomial (Fin 2) (aux_sym_7932 p)) + WittVector.teichmuller p (X 1)).coeff 1
variable {p} {S : Type} [CommRing S] [Algebra (aux_sym_7932 p) S]
def aux_sym_7010 (x y : WittVector p S) : S := x.coeff 0 ^ p * y.coeff 1 - y.coeff 0 ^ p * x.coeff 1
def aux_sym_172 (B A : MvPolynomial (Fin 2) (aux_sym_7932 p)) (x y : WittVector p S) : S :=
  aeval ![x.coeff 0, y.coeff 0] B * aux_sym_7010 x y + x.coeff 0 ^ p * y.coeff 0 ^ p * aeval ![x.coeff 0, y.coeff 0] A
def auxDef_9103 (B A : MvPolynomial (Fin 2) (aux_sym_7932 p)) : Prop :=
  ∃ δ : ℕ, B.IsHomogeneous δ ∧ A.IsHomogeneous δ ∧ p ≤ 2 * δ + 1 ∧ 2 * δ ≤ p + 1
variable (p) in
def mvpolySubmoduleCoeffDef {ι σ 𝒲 : Type} [Fintype σ] (w : ι → ℕ) (g : σ → MvPolynomial ι ℤ) (m : σ → ℕ) (o : 𝒲 → σ → ℝ) (D : ℕ)
    (E : ℝ) (V : 𝒲 → ℝ) : Submodule (aux_sym_7932 p) (AuxNs1114 p 2 ι) :=
  ⨆ (a : σ → ℕ) (_ : ∑ s, a s ≤ p * D) (_ : ∀ v, V v * p ≤ ∑ s, a s * o v s),
    Submodule.span (aux_sym_7932 p) {∏ s, (symbol p 2 (g s)).coeff 0 ^ a s} *
      (submoduleDef_45 p _ _ 1 D ⊓ submoduleDef_45 p _ _ (fun l => (w l : ℝ)) (E - (∑ s, a s * m s : ℕ) / p))
end Defs

abbrev aux_sym_371 (r : ℕ) : Type := Fin 3 × Bool × Fin (r ^ 2) × Fin (r ^ 3 + 1) ⊕ Fin 3
abbrev AuxNs4792 (r : ℕ) : Type := Fin 2 ⊕ aux_sym_371 r × Fin 5
namespace aux_sym_371
variable {r : ℕ} (f : aux_sym_371 r)
def aux_sym_288 : Fin 3 := f.elim (·.1) id
def shift : Bool := f.elim (·.2.1) fun _ => false
def e : ℕ := f.elim (fun x => x.2.2.1 + 1) fun _ => 1
def k : ℕ := f.elim (fun x => x.2.2.2) fun _ => r
def aux_sym_257 : Fin 5 → ℕ := f.elim (fun _ => ![7 * f.e, 14 * f.k + 20, 21 * f.k + 20, 7, 7]) fun _ => ![1, 2, r + 2, 7, 7]
def aux_sym_2394 (i : Fin 5) : MvPolynomial (AuxNs4792 r) ℤ := X (.inr (f, i))
def aux_decl_90 : MvPolynomial (AuxNs4792 r) ℤ := ![X (.inl 0), X (.inl 1), X (.inl 0) + X (.inl 1)] f.aux_sym_288
def snd : MvPolynomial (AuxNs4792 r) ℤ := ![X (.inl 1), X (.inl 0), X (.inl 0)] f.aux_sym_288
def aux_sym_303 : MvPolynomial (AuxNs4792 r) ℤ := if f.shift then f.aux_sym_2394 3 else 1
def top : MvPolynomial (AuxNs4792 r) ℤ := if f.shift then f.aux_sym_2394 3 * f.aux_decl_90 - f.aux_sym_2394 4 * f.snd else f.aux_decl_90
def aux_sym_282 : MvPolynomial (AuxNs4792 r) ℤ :=
  (f.aux_sym_2394 2 * f.top) ^ f.e - f.aux_sym_2394 0 ^ f.k * (f.aux_sym_2394 1 * (f.aux_sym_303 * f.snd)) ^ f.e
def aux_sym_198 : Fin 6 → MvPolynomial (AuxNs4792 r) ℤ := ![f.aux_decl_90, f.snd, f.top, f.aux_sym_2394 0, f.aux_sym_2394 1, f.aux_sym_2394 2]
def auxDef_5871 : Fin 6 → ℕ := ![1, 1, if f.shift then 8 else 1, f.aux_sym_257 0, f.aux_sym_257 1, f.aux_sym_257 2]
def lead : MvPolynomial (AuxNs4792 r) ℤ := f.aux_sym_303 ^ 2 * f.aux_sym_2394 2 ^ f.e * f.top ^ (f.e - 1)
def auxDef_488 : ℕ := (if f.shift then 14 else 0) + f.e * f.aux_sym_257 2 + (f.e - 1) * f.auxDef_5871 2
def auxDef_10798 (o : Fin 6 → ℝ) : ℝ := f.e * o 5 + (f.e - 1) * o 2
structure AuxStruct289 (o : Fin 6 → ℝ) (G : ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ o s
  least : o 1 ≤ o 0 ∧ o 1 ≤ o 2 ∧ (f.shift = false → o 2 = o 0)
  rel : f.e * (o 5 + o 2) = f.k * o 3 + f.e * (o 4 + o 1)
  aux_sym_5421 : G + o 3 ≤ o 2 + o 1 ∧ G + o 4 ≤ o 2 + o 1 ∧ G + o 5 ≤ o 2 + o 1 ∧ (f.shift = true → G ≤ 2 * o 1)
end aux_sym_371
def aux_sym_257 (r : ℕ) : AuxNs4792 r → ℕ := Sum.elim (fun _ => 1) fun x => x.1.aux_sym_257 x.2
def auxDef_11620 (r : ℕ) : ℕ := 8 * (r + 1) ^ 3

def AuxNs4823 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (aux_decl_454 p).IsHomogeneous p ∧
  ∀ (S : Type) [CommRing S] [Algebra (aux_sym_7932 p) S] (x y : WittVector p S),
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aeval ![x.coeff 0, y.coeff 0] (aux_decl_454 p) ∧
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 ∧ (-x).coeff 1 = -x.coeff 1
def mvpolyPrimeDef_7 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ (B A : Fin 2 → MvPolynomial (Fin 2) (aux_sym_7932 p)) (c : aux_sym_7932 p), c ≠ 0 ∧
  (∀ i, auxDef_9103 (B i) (A i) ∧ (X 0 + X 1) ^ p ∣ X 1 ^ p * A i - B i * aux_decl_454 p) ∧
  B 1 * A 0 - B 0 * A 1 = C c * (X 0 + X 1) ^ p
def AuxNs5881 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ B A : Fin 2 → Fin 3 → MvPolynomial (Fin 2) (aux_sym_7932 p),
  (∀ i v, auxDef_9103 (B i v) (A i v)) ∧ (∀ (S : Type) [CommRing S] [Algebra (aux_sym_7932 p) S] (a b : WittVector p S) i v,
    aux_sym_172 (B i v) (A i v) (![a, b, a + b] v) (![b, a, a] v) = aux_sym_172 (B i 0) (A i 0) a b) ∧
  ∀ a b : AuxNs265 p, IsUnit (a * b * (a + b)) → ∃ i, aux_sym_172 (B i 0) (A i 0) a b ≠ 0
def AuxNs3547 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι κ 𝒲 : Type) (w : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ)
  (g : Fin 6 → MvPolynomial ι ℤ) (m : Fin 6 → ℕ) (o : 𝒲 → Fin 6 → ℝ) (D T k E' : ℕ) (E : ℝ) (V : 𝒲 → ℝ)
  (Λ : MvPolynomial ι ℤ) (P : AuxNs1114 p 2 ι) (use : Finset (Fin 6 → Fin (T * D + 1))), (∀ v s, 0 ≤ o v s) →
  (∀ s, (g s).totalDegree ≤ 2 ∧ (g s).IsWeightedHomogeneous w (m s)) → aux_sym_9980 p 2 Λ * P ∈ submoduleDef_45 p _ _ 1 D →
  aux_sym_9980 p 2 Λ * P ∈ mvpolySubmoduleCoeffDef p w g m o D E V ⊔ submoduleDef_112 p 2 D ρ → T * E ≤ E' → 3 * T * D + 12 ≤ k →
  (∀ ψ, (∀ v, T * V v - ∑ s, o v s ≤ ∑ s, (ψ s : ℕ) * o v s) → ψ ∈ use) →
  AuxNs562 p 2 k ρ w (Λ ^ T) (fun ψ => ∏ s, g s ^ (ψ s : ℕ)) (fun ψ => ∑ s, (ψ s : ℕ) * m s) use E' (P ^ T)
def AuxNs1782 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (f : aux_sym_371 r) (𝒲 : Type) (o : 𝒲 → Fin 6 → ℝ) (G : 𝒲 → ℝ)
  (B A : MvPolynomial (Fin 2) (aux_sym_7932 p)), p ≠ 2 → f.e < p → auxDef_9103 B A → (∀ v, f.AuxStruct289 (o v) (G v)) →
  aux_sym_172 B A (symbol p 2 f.aux_decl_90) (symbol p 2 f.snd) ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 3 ∧
  aux_sym_9980 p 2 f.lead * aux_sym_172 B A (symbol p 2 f.aux_decl_90) (symbol p 2 f.snd) ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (auxDef_11620 r) ⊓
    (mvpolySubmoduleCoeffDef p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o (auxDef_11620 r) (f.auxDef_488 + 5 / 2 + 1 / (2 * p))
      (fun v => f.auxDef_10798 (o v) + G v + (1 / 2 - 1 / (2 * p)) * o v 1) ⊔ submoduleDef_112 p 2 (auxDef_11620 r) aux_sym_371.aux_sym_282)
def AuxNs4990 : Prop := ∀ (r T k : ℕ) (f : aux_sym_371 r), 0 < T → 50 * T * auxDef_11620 r ≤ k →
  (∀ l, 0 < aux_sym_257 r l ∧ aux_sym_257 r l ≤ k) ∧ (∃ D, AuxNs2025 k (aux_sym_257 r) f.aux_sym_282 D) ∧
  AuxNs2025 k (aux_sym_257 r) (f.lead ^ T) (T * f.auxDef_488) ∧
  (∀ s, (f.aux_sym_198 s).totalDegree ≤ 2 ∧ (f.aux_sym_198 s).IsWeightedHomogeneous (aux_sym_257 r) (f.auxDef_5871 s)) ∧
  ∀ ψ : Fin 6 → Fin (T * auxDef_11620 r + 1),
    AuxNs2025 k (aux_sym_257 r) (∏ s, f.aux_sym_198 s ^ (ψ s : ℕ)) (∑ s, (ψ s : ℕ) * f.auxDef_5871 s)

def AuxNs5332 : Prop := AuxNs4823 → mvpolyPrimeDef_7
def AuxNs2236 : Prop := AuxNs4823 → mvpolyPrimeDef_7 → AuxNs5881
def AuxNs808 : Prop := AuxNs4823 → AuxNs1782

end aux_sym_5167.Flat.AuxNs21
