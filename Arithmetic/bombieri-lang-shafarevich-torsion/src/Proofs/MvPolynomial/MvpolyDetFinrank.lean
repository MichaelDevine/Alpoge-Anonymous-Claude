import Mathlib
import Proofs.MvPolynomial.MvpolySubmoduleDeriv

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs6402

open Filter Topology Set

noncomputable section

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def aux_sym_3308 (v : ι → aux_sym_6047 ι) (f : aux_sym_6047 ι) : aux_sym_6047 ι := ∑ j, v j * aux_decl_266 j f
def aux_sym_10453 (f : aux_sym_6047 ι) : Prop := ∀ k : ℕ, ContDiff ℝ k f
def aux_sym_1065 (v : ι → aux_sym_6047 ι) (s : aux_sym_6047 ι) (γ : ℝ → ι → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, s (γ t) ≠ 0 ∧ HasDerivAt γ (fun j => v j (γ t) / s (γ t)) t
def listDef_44 (α : ℕ) (L : List (aux_sym_6047 ι)) : Prop := ∀ φ ∈ L, aux_sym_10453 φ ∧ ∀ j, aux_decl_266 j φ ∈ W L ^ α
end
def pull {ι κ : Type} (e : ι → κ) (f : aux_sym_6047 ι) : aux_sym_6047 κ := fun x => f (x ∘ e)

structure AuxNs2220 (c : ℕ) where
  ok : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ℕ → List (aux_sym_6047 ι) → Prop
  two : 2 ≤ c
  out : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {S : ℕ} {L : List (aux_sym_6047 ι)}, ok S L →
    16 ≤ S ∧ Fintype.card ι ≤ S ∧ listDef_44 S L ∧ (∀ S', S ≤ S' → ok S' L) ∧
    ok (ι := Option (ι ⊕ ι)) (2 * S + 1) (L.map (pull (some ∘ .inl)) ++ L.map (pull (some ∘ .inr))) ∧
    ∀ (H : ι → aux_sym_6047 ι) (P : Finset (ι → ℝ)), (∀ i, H i ∈ W L ^ S) → (∀ p ∈ P, (∀ i, H i p = 0) ∧ aux_sym_8954 H p) →
      P.card ≤ aux_sym_8248 c S

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def aux_sym_10109 {c : ℕ} (K : AuxNs2220 c) {A : Type} (S : ℕ) (L : List (aux_sym_6047 ι)) (H : ι → aux_sym_6047 ι) (aux_sym_5591 : Finset ι) (pt : A → ι → ℝ) (P : Finset A) : Prop :=
  K.ok S L ∧ (∀ i, H i ∈ W L ^ S) ∧ ∀ a ∈ P, (∀ i, i ∉ aux_sym_5591 → H i (pt a) = 0) ∧ aux_sym_8954 H (pt a)
def aux_sym_5701 {A μ : Type} [Fintype μ] (S : ℕ) (L : List (aux_sym_6047 ι)) (F : μ → aux_sym_6047 ι) (pt : A → ι → ℝ) (P : Finset A) : Prop :=
  Fintype.card μ ≤ S ∧ (∀ l, F l ∈ W L ^ S) ∧ ∀ a ∈ P, ∀ l, |F l (pt a)| < 1
end
def AuxNs445 {A : Type} (K : ℝ) (P P' : Finset A) : Prop := P' ⊆ P ∧ (P.card : ℝ) ≤ K * P'.card
def auxDef_8095 {A μ : Type} (r : ℕ) (ε : ℝ) (y : A → μ → ℝ) (P : Finset A) : Prop :=
  ∃ V : Submodule ℝ (μ → ℝ), Module.finrank ℝ V ≤ r ∧ ∀ a ∈ P, ∃ v ∈ V, ∀ l, |y a l - v l| ≤ ε

def auxDef_9491 : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : List (aux_sym_6047 ι)) (α D : ℕ),
    (∀ D', D ≤ D' → W L ^ D ≤ W L ^ D') ∧ (∀ L', W L ^ D ≤ W (L ++ L') ^ D ∧ W L' ^ D ≤ W (L ++ L') ^ D) ∧
    (∀ (κ : Type) (e : ι → κ), ∀ f ∈ W L ^ D, pull e f ∈ W (L.map (pull e)) ^ D) ∧
    (∀ φ, ∀ f ∈ W (φ :: L) ^ D, ∃ f' ∈ W (L.map (pull some)) ^ D, ∀ x, f x = f' fun o => o.elim (φ x) x) ∧
    (∀ G : MvPolynomial ι ℝ, G.totalDegree ≤ D → (fun x => MvPolynomial.eval x G) ∈ W L ^ D) ∧
    (∀ (v : ι → aux_sym_6047 ι) (f : aux_sym_6047 ι) x, aux_sym_3308 v f x = fderiv ℝ f x fun j => v j x) ∧
    (AuxNs423 α L → listDef_44 α L ∧ (∀ α', α ≤ α' → AuxNs423 α' L) ∧ (∀ L', AuxNs423 α L' → AuxNs423 α (L ++ L')) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : ι → κ), AuxNs423 α (L.map (pull e))) ∧
    (listDef_44 α L → (∀ f ∈ W L ^ D, aux_sym_10453 f ∧ ∀ j, aux_decl_266 j f ∈ W L ^ (D + α)) ∧
      ∀ (H : ι → aux_sym_6047 ι) (a : ι), (∀ i, i ≠ a → H i ∈ W L ^ D) → ∃ v : ι → aux_sym_6047 ι,
        (∀ j, v j ∈ W L ^ (Fintype.card ι * (D + α))) ∧ (∀ i, i ≠ a → aux_sym_3308 v (H i) = 0) ∧
        ∀ f x, (aux_sym_8954 (Function.update H a f) x ↔ aux_sym_3308 v f x ≠ 0))) ∧
  (∀ (A B : Type) (P : Finset A) (Q : Finset B) (r : A → B → Prop), (∀ a ∈ P, ∃ b ∈ Q, r a b) → P.Nonempty →
    ∃ b ∈ Q, ∃ P', AuxNs445 Q.card P P' ∧ ∀ a ∈ P', r a b) ∧
  ∀ a b x y : ℕ, aux_sym_8248 a (aux_sym_8248 b x) = aux_sym_8248 (a + b) x ∧ (a ≤ b → x ≤ y → aux_sym_8248 a x ≤ aux_sym_8248 b y) ∧ (16 ≤ x → x ^ 4 ≤ 2 ^ x)

def auxDef_3123 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → aux_sym_6047 ι), (∀ j, aux_sym_10453 (v j)) →
    (∀ (s : aux_sym_6047 ι) (γ γ' : ℝ → ι → ℝ) (a b : ℝ), aux_sym_10453 s → aux_sym_1065 v s γ a b → aux_sym_1065 v s γ' a b → γ b = γ' b → a ≤ b → γ a = γ' a) ∧
    ∀ (κ : Type) [Fintype κ] (h : κ → aux_sym_6047 ι) (f : aux_sym_6047 ι) (P : Finset (ι → ℝ)), (∀ k, aux_sym_10453 (h k)) → aux_sym_10453 f →
      Bornology.IsBounded {x | ∀ k, 0 < h k x} → (∀ x, (∀ k, 0 < h k x) → aux_sym_3308 v f x ≠ 0) → (∀ p ∈ P, ∀ k, 0 < h k p) →
      ∃ η, 0 < η ∧ ∀ p ∈ P, ∃ (γ : ℝ → ι → ℝ) (a b : ℝ), a < 0 ∧ 0 < b ∧ γ 0 = p ∧ aux_sym_1065 v (aux_sym_3308 v f) γ a b ∧
        (∀ t ∈ Ioo a b, ∀ k, η < h k (γ t)) ∧ ∀ t, t = a ∨ t = b → ∃ k, h k (γ t) = η ∧ aux_sym_3308 v (h k) (γ t) ≠ 0

def aux_sym_10787 (N q D B : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : List (aux_sym_6047 ι)) (H : ι → aux_sym_6047 ι) (P : Finset (ι → ℝ)),
    Fintype.card ι = N → L.length = q → AuxNs423 D L → (∀ i, H i ∈ W L ^ D) →
      (∀ p ∈ P, (∀ i, H i p = 0) ∧ aux_sym_8954 H p) → P.card ≤ B
def auxDef_8517 : Prop := ∀ N D : ℕ, aux_sym_10787 N 0 D ((2 * (N + 1) * (D + 1)) ^ ((N + 1) * N))
def auxDef_6326 : Prop := ∀ N q D B : ℕ, aux_sym_10787 (N + 1) q (4 * (N + 2) * (D + 1)) B → aux_sym_10787 N (q + 1) D (6 * (N + 1) * B)

def derivFinsetSumDef : Prop :=
  ∀ (κ : ℕ) (φ : ℕ → ℝ → ℝ) (lam : ℝ), 0 < lam → lam ≤ 1 → (∀ i, ∀ t ∈ Ioo (-lam) lam, HasDerivAt (φ i) (φ (i + 1) t) t) →
    (∀ t ∈ Ioo (-lam) lam, |φ 0 t| ≤ 1) →
    ((∀ t ∈ Ioo (-lam) lam, -1 ≤ φ (κ + 2) t) ∨ ∀ t ∈ Ioo (-lam) lam, φ (κ + 2) t ≤ 1) → ∀ t, |t| ≤ lam / 2 →
      (∀ i ≤ κ + 1, |φ i t| * lam ^ i ≤ 2 ^ ((κ + 5) ^ 2)) ∧
      |φ 0 0 - ∑ i ∈ Finset.range (κ + 1), φ i t * (-t) ^ i / i.factorial| ≤ 2 ^ ((κ + 5) ^ 2) * (|t| / lam) ^ (κ + 1)

def auxDef_10267 : Prop :=
  ∀ (c : ℕ) (K : AuxNs2220 c) (ι A μ : Type) [Fintype ι] [DecidableEq ι] [Fintype μ] (S κ : ℕ) (ρ : ℝ) (L : List (aux_sym_6047 ι)) (H : ι → aux_sym_6047 ι)
    (aux_sym_5591 : Finset ι) (F : μ → aux_sym_6047 ι) (pt : A → ι → ℝ) (P : Finset A), aux_sym_10109 K S L H aux_sym_5591 pt P → aux_sym_5701 S L F pt P →
    aux_sym_5591.Nonempty → κ < S → 0 < ρ → ρ ≤ 1 / 2 → P.Nonempty →
    ∃ (L' : List (aux_sym_6047 (Option (ι ⊕ ι)))) (H' : Option (ι ⊕ ι) → aux_sym_6047 (Option (ι ⊕ ι))) (h_step_24790 : Finset (Option (ι ⊕ ι)))
      (F' : Fin (κ + 1) × μ → aux_sym_6047 (Option (ι ⊕ ι))) (aux_sym_2431 : A → Option (ι ⊕ ι) → ℝ) (P' : Finset A),
      AuxNs445 (aux_sym_8248 2 S / ρ ^ 2) P P' ∧ aux_sym_10109 K (2 ^ S) L' H' h_step_24790 aux_sym_2431 P' ∧ aux_sym_5701 (2 ^ S) L' F' aux_sym_2431 P' ∧ h_step_24790.card + 1 = aux_sym_5591.card ∧
      ∀ a ∈ P', ∃ b : Fin (κ + 1) → ℝ, ∑ i, |b i| ≤ aux_sym_8248 2 S ∧
        ∀ l, |F l (pt a) - ∑ i, b i * F' (i, l) (aux_sym_2431 a)| ≤ aux_sym_8248 2 S * ρ ^ (κ + 1)

def AuxNs3054 : Prop :=
  ∀ (c : ℕ) (K : AuxNs2220 c) (m : ℕ) (ι A μ : Type) [Fintype ι] [DecidableEq ι] [Fintype μ] (S κ : ℕ) (ρ : ℝ) (L : List (aux_sym_6047 ι)) (H : ι → aux_sym_6047 ι)
    (aux_sym_5591 : Finset ι) (F : μ → aux_sym_6047 ι) (pt : A → ι → ℝ) (P : Finset A), aux_sym_10109 K S L H aux_sym_5591 pt P → aux_sym_5701 S L F pt P →
    aux_sym_5591.card = m → κ < S → 0 < ρ → ρ ≤ 1 / 2 → ∃ P', AuxNs445 (aux_sym_8248 (m + c) S ^ (m + 1) / ρ ^ (2 * m)) P P' ∧
      auxDef_8095 ((κ + 1) ^ m) ((2 * aux_sym_8248 (m + c) S) ^ m * ρ ^ (κ + 1)) (fun a l => F l (pt a)) P'

def auxDef_3486 : Prop :=
  ∀ (A μ : Type) [Fintype μ] (r : ℕ) (ε U : ℝ) (y : A → μ → ℝ) (w : μ → ℝ) (P : Finset A), auxDef_8095 r ε y P →
    2 * r ≤ Fintype.card μ → 0 < Fintype.card μ → (∀ l, 1 ≤ w l ∧ w l ≤ U) →
    (∀ a ∈ P, ∀ l, |y a l| ≤ 1 ∧ ∃ k : ℤ, y a l * w l = k) → ε * (4 * Fintype.card μ * U) ^ 2 < 1 →
      ∃ c : μ → ℝ, c ≠ 0 ∧ ∀ a ∈ P, ∑ l, c l * y a l = 0

def auxDef_9754 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (g : aux_sym_6047 ι) (aux_sym_5591 : Finset ι) (P : Finset (ι → ℝ)) (δ : ℝ), aux_sym_10453 g →
    (∀ x, 0 ≤ g x) → 0 < δ → (∀ p ∈ P, g p = 0 ∧ ∀ᶠ x in 𝓝 p, g x = 0 → (∀ i ∈ aux_sym_5591, x i = p i) → x = p) →
      ∃ (c : ι → ℝ) (pt : (ι → ℝ) → ι → ℝ), ∀ p ∈ P, dist (pt p) p < δ ∧ (∀ i, i ∉ aux_sym_5591 → aux_decl_266 i g (pt p) = c i) ∧
        aux_sym_8954 (fun i x => if i ∈ aux_sym_5591 then x i else aux_decl_266 i g x - c i) (pt p)

def auxDef_7513 {ι : Type} (D : ℕ) (J : Finset ι) (P : Finset (ι → ℝ)) : Prop :=
  ∃ G : MvPolynomial ι ℝ, G ≠ 0 ∧ G.totalDegree ≤ D ∧ (∀ i ∈ G.vars, i ∈ J) ∧ ∀ p ∈ P, MvPolynomial.eval p G = 0

def auxDef_313 : Prop :=
  ∀ (c : ℕ) (K : AuxNs2220 c) (ι : Type) [Fintype ι] [DecidableEq ι] (S e : ℕ) (L : List (aux_sym_6047 ι)) (g : aux_sym_6047 ι) (aux_sym_5591 : Finset ι) (l : ι) (T : ℝ)
    (P : Finset (ι → ℝ)), K.ok S L → g ∈ W L ^ S → (∀ x, 0 ≤ g x) → 1 ≤ T → l ∉ aux_sym_5591 → 1 ≤ e →
    (2 * e) ^ (aux_sym_5591.card + 1) ^ 2 ≤ S →
    (∀ p ∈ P, g p = 0 ∧ (∀ᶠ x in 𝓝 p, g x = 0 → (∀ i ∈ aux_sym_5591, x i = p i) → x = p) ∧
      ∀ i ∈ insert l aux_sym_5591, |p i| ≤ T ∧ ∃ k : ℤ, p i = k) →
      ∃ P', AuxNs445 (aux_sym_8248 (aux_sym_5591.card + c + 3) S * T ^ (8 * (aux_sym_5591.card + 1 : ℝ) ^ 2 / e)) P P' ∧
        auxDef_7513 ((2 * e) ^ (aux_sym_5591.card + 1)) (insert l aux_sym_5591) P'

def auxDef_9286 : Prop :=
  ∀ (c : ℕ) (K : AuxNs2220 c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (aux_sym_6047 ι)) (g : aux_sym_6047 ι) (Λ : Finset ι) (T : ℝ)
    (P : Finset (ι → ℝ)), K.ok S L → g ∈ W L ^ S → 1 ≤ T →
    (∀ p ∈ P, g p = 0 ∧ AuxNs199 g Λ p ∧ ∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) →
      (P.card : ℝ) ≤ aux_sym_8248 (Λ.card + c + 9) S * T ^ (1 / (S : ℝ))

structure AuxNs5464 : Prop where
  alg : auxDef_9491
  exit : auxDef_3123
  aux_sym_4609 : auxDef_9491 → auxDef_8517
  aux_sym_957 : auxDef_9491 → auxDef_3123 → auxDef_6326
  aux_sym_2565 : auxDef_9491 → auxDef_8517 → auxDef_6326 → aux_sym_8569
  lan : derivFinsetSumDef
  step : auxDef_9491 → auxDef_3123 → derivFinsetSumDef → auxDef_10267
  aux_sym_7138 : auxDef_9491 → auxDef_10267 → AuxNs3054
  det : auxDef_3486
  reg : auxDef_9754
  hyp : auxDef_9491 → AuxNs3054 → auxDef_3486 → auxDef_9754 → auxDef_313
  fld_1547 : auxDef_9491 → auxDef_9754 → auxDef_313 → auxDef_9286
  aux_sym_4293 : auxDef_9491 → aux_sym_8569 → auxDef_9286 → AuxNs539

theorem aux_lem_28438 (l : AuxNs5464) : aux_sym_8569 ∧ AuxNs539 ∧ auxDef_9286 :=
  have k := l.aux_sym_2565 l.alg (l.aux_sym_4609 l.alg) (l.aux_sym_957 l.alg l.exit)
  have c := l.fld_1547 l.alg l.reg (l.hyp l.alg (l.aux_sym_7138 l.alg (l.step l.alg l.exit l.lan)) l.det l.reg)
  ⟨k, l.aux_sym_4293 l.alg k c, c⟩

end

end AuxNs6402
