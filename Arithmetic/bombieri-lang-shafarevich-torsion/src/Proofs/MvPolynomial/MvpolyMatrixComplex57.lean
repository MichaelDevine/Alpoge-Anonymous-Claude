import Proofs.MvPolynomial.MvpolyDetFinrank

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620
open AuxNs6402

abbrev aux_sym_10302 (ι : Type) := (ι → ℝ) → ℂ
section
variable {I : Type} [Fintype I] [DecidableEq I]
def aux_sym_5576 (L : List (aux_sym_6047 I)) (D : ℕ) (f : aux_sym_10302 I) : Prop :=
  (fun x => (f x).re) ∈ W L ^ D ∧ (fun x => (f x).im) ∈ W L ^ D
def Ext {ν : Type} (L : List (aux_sym_6047 I)) (F : ν → aux_sym_10302 I) (L' : List (aux_sym_6047 I)) : Prop :=
  ∀ f ∈ L', f ∈ L ∨ ∃ a, f = (fun x => (F a x).re) ∨ f = fun x => (F a x).im
def aux_sym_1175 {κ : Type} {n : ℕ} (e : Fin n × I ↪ κ) (L : List (aux_sym_6047 I)) : List (aux_sym_6047 κ) :=
  (List.finRange n).flatMap fun i => L.map (pull fun j => e (i, j))
def aux_sym_6304 (L : List (aux_sym_6047 I)) (c b : ℕ) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (n : ℕ) (e : Fin n × I ↪ κ) (S : ℕ) (H : κ → aux_sym_6047 κ) (P : Finset (κ → ℝ)),
    b ≤ S → Fintype.card κ ≤ S → n ≤ S → (∀ i, H i ∈ W (aux_sym_1175 e L) ^ S) →
    (∀ p ∈ P, (∀ i, H i p = 0) ∧ aux_sym_8954 H p) → P.card ≤ aux_sym_8248 c S
def auxDef_11768 (f : aux_sym_10302 I) : Prop := ∀ k : ℕ, ContDiff ℝ k f
def derivDef_5 (j : I) (f : aux_sym_10302 I) : aux_sym_10302 I := fun x => fderiv ℝ f x (Pi.single j 1)
end

def listDef_32 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L : List (aux_sym_6047 I)) (b : ℕ), 16 ≤ b → L.length ≤ b →
  AuxNs423 b L → aux_sym_6304 L 4 b
def auxDef_3765 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L L' : List (aux_sym_6047 I)) (c b : ℕ) (ν : Type) [Fintype ν]
  (φ : ν → aux_sym_10302 I) (q : ν → ℕ → aux_sym_10302 I), 16 ≤ b → aux_sym_6304 L c b → (∀ f ∈ L, aux_sym_10453 f) → Fintype.card ν ≤ b → (∀ a, auxDef_11768 (φ a)) →
  (∀ a k, aux_sym_5576 L b (q a k)) → (∀ a x, ∑ k ∈ Finset.range (b + 1), q a k x * φ a x ^ k = 0) →
  (∀ a, Dense {x | ∑ k ∈ Finset.range b, (k + 1) * q a (k + 1) x * φ a x ^ k ≠ 0}) → Ext L φ L' → aux_sym_6304 L' (c + 1) b
def aux_sym_556 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L L' : List (aux_sym_6047 I)) (c b : ℕ) (r μ : Type) [Fintype r]
  [DecidableEq r] [Fintype μ] (G G' : (I → ℝ) → Matrix r r ℂ) (Ω : I → (I → ℝ) → Matrix r r ℂ) (ψ : μ → aux_sym_6047 I),
  16 ≤ b → 2 ≤ c → aux_sym_6304 L c b → listDef_44 b L → Fintype.card r ≤ b → Fintype.card μ ≤ b →
  (∀ a a', auxDef_11768 fun x => G x a a') → (∀ j a a', aux_sym_5576 L b fun x => Ω j x a a') →
  (∀ j x a a', derivDef_5 j (fun y => G y a a') x = (G x * Ω j x) a a') →
  (∀ x, G x * G' x = 1 ∧ ∀ a a', ‖G x a a'‖ ≤ b ∧ ‖G' x a a'‖ ≤ b) →
  (∀ l, ψ l ∈ W L ^ b ∧ ∀ x, |ψ l x| ≤ b) →
  (∀ x ξ a a', ‖fderiv ℝ (fun y => G y a a') x ξ‖ ≤ b * ∑ l, |fderiv ℝ (ψ l) x ξ|) →
  Ext L (fun (p : r × r) x => G x p.1 p.2) L' → aux_sym_6304 L' (c + 4) b
def auxDef_6581 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L : List (aux_sym_6047 I)) (c b : ℕ), 16 ≤ b → 2 ≤ c → listDef_44 b L →
  aux_sym_6304 L c b → ∃ K : AuxNs2220 c, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : I ↪ κ) (S : ℕ), b ≤ S → Fintype.card κ ≤ S →
    K.ok S (L.map (pull e))
def mvpolyComplexNormDef_13 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L : List (aux_sym_6047 I)) (D D' : ℕ) (f f' : aux_sym_10302 I),
  (∀ z : ℂ, aux_sym_5576 L D fun _ => z) ∧ (∀ u ∈ W L ^ D, aux_sym_5576 L D fun x => (u x : ℂ)) ∧
  (aux_sym_5576 L D f → (D ≤ D' → aux_sym_5576 L D' f) ∧ (aux_sym_5576 L D f' → aux_sym_5576 L D (f + f')) ∧ (aux_sym_5576 L D' f' → aux_sym_5576 L (D + D') (f * f')) ∧
    (fun x => ‖f x‖ ^ 2) ∈ W L ^ (2 * D) ∧ (∀ L', (∀ u ∈ L, u ∈ L') → aux_sym_5576 L' D f) ∧
    ∀ α, listDef_44 α L → auxDef_11768 f ∧ ∀ j, aux_sym_5576 L (D + α) (derivDef_5 j f)) ∧
  (∀ (ν : Type) (F : ν → aux_sym_10302 I) (P : MvPolynomial ν ℂ), (∀ a, aux_sym_5576 L D (F a)) → P.totalDegree ≤ D' →
    aux_sym_5576 L (D' * D) fun x => MvPolynomial.eval (fun a => F a x) P) ∧
  ∀ (ν : Type) [Fintype ν] (F : ν → aux_sym_10302 I), ∃ L', Ext L F L' ∧ (∀ u ∈ L, u ∈ L') ∧ (∀ a, aux_sym_5576 L' 1 (F a)) ∧
    (listDef_44 D L → (∀ a, auxDef_11768 (F a) ∧ ∀ j, aux_sym_5576 L' D (derivDef_5 j (F a))) → listDef_44 D L')

end aux_sym_3620
