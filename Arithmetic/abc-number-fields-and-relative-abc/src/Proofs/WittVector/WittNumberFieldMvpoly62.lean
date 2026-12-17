import Proofs.NumberField.NumberFieldCard4
import Proofs.NumberField.NumberFieldFinrankLog45
import Proofs.WittVector.WittNumberFieldMvpoly66
import Proofs.WittVector.WittMvpolyFinrankLt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.Core
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField IsDedekindDomain

abbrev aux_sym_7730 (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)
section
variable {L : Type} [Field L] [NumberField L]
def aux_sym_61 (w : aux_sym_7730 L) (y : L) : ℤ := -WithZero.log (w.valuation L y)
def Over (w : aux_sym_7730 L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal
def aux_sym_7136 (w : aux_sym_7730 L) (q : ℕ) (y : L) : ℝ := (aux_sym_61 w y : ℝ) / (aux_sym_61 w (q : L) : ℝ)
def auxDef_11916 (w : aux_sym_7730 L) (g : L ≃ₐ[ℚ] L) : Prop :=
  ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1
def AuxNs4222 (w : aux_sym_7730 L) (y : L) : Prop := ∀ g, auxDef_11916 w g → g y = y
end

def aux_sym_3563 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)
def aux_sym_7206 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (aux_sym_3563 c x) Θ
def AuxNs4661 {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop := ∀ j < n, a.coeff j = b.coeff j
def AuxNs297 {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ AuxNs296 κ m J H ∧ aeval t H = 0

structure aux_sym_9507 (γ ι η ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  y : φ → η → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  be : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  aux_sym_5344 : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  aux_sym_7331 : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  aux_sym_5578 : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  aux_sym_6848 : φ → Bool
  inf : φ
  monic : W.Monic ∧ ∀ f i, (aux_sym_7331 f i).Monic
namespace aux_sym_9507
variable {γ σ ν η ζ φ : Type} (𝒜 : aux_sym_9507 γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)
def AuxNs1608 : Prop := ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (aux_sym_3563 c x 𝒜.D) →
    aux_sym_7206 c x Θ 𝒜.W = 0 →
  IsUnit (aux_sym_7206 c x Θ (Polynomial.derivative 𝒜.W)) ∧ ∀ f i,
      aux_sym_7206 c x (aux_sym_7206 c x Θ (𝒜.aux_sym_5344 f i)) (𝒜.aux_sym_7331 f i) = 0
def AuxNs781 (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : σ => n)
    (R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p (σ ⊕ ν) S) (Θ : WittVector p S)
      (Y : η → S)
    (Z : aux_sym_3628 p ζ S) (β : S), IsUnit ((aux_sym_3563 c x 𝒜.D).coeff 0) → AuxNs4661 n (aux_sym_7206 c x Θ 𝒜.W) 0 →
    (∀ i, (aux_sym_3563 c x 𝒜.D).coeff 0 * Y i = (aux_sym_7206 c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, AuxNs4661 n (aux_sym_3563 c x 𝒜.D * Z i) (aux_sym_7206 c x (aux_sym_7206 c x Θ (𝒜.aux_sym_5344 f i)) (𝒜.aux_sym_5578 f i))) →
    (aux_sym_3563 c x 𝒜.D).coeff 0 * β = (aux_sym_7206 c x Θ (𝒜.be f)).coeff 0 →
    ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) * ev (aux_sym_1256.aux_sym_7932 p) _
          (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R
variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)
end aux_sym_9507
structure AuxNs400 (γ : Type) (s : ℕ) (Φ B : Type) where
  dl : MvPolynomial (γ ⊕ Fin s) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  el : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  mp : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  P : B → MvPolynomial (γ ⊕ Option (Fin s)) ℤ
  u : B → Φ
  u' : B → Φ
  aux_sym_4184 : B → Φ
  monic : W.Monic ∧ ∀ f, (mp f).Monic
  aux_sym_8621 : ∀ β, rk β ≤ s
  aux_sym_10494 : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
namespace AuxNs400
variable {γ Φ B : Type} {s : ℕ} (𝓜 : AuxNs400 γ s Φ B) (c : γ → ℤ)
def arg {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S :=
  fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)
def AuxNs1608 : Prop := ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S),
    IsUnit (aux_sym_3563 c T 𝓜.dl) →
  aux_sym_7206 c T Θ 𝓜.W = 0 → (∀ f, aux_sym_3563 c T 𝓜.dl * v f = aux_sym_7206 c T Θ (𝓜.el f)) →
  IsUnit (aux_sym_7206 c T Θ (Polynomial.derivative 𝓜.W)) ∧
  (∀ f, v f * v (𝓜.inv f) = 1 ∧ aux_sym_7206 c T (aux_sym_7206 c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
  (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.aux_sym_4184 𝓜.root) = ∏ i, T i ∧
  ∀ β ≠ 𝓜.root, aux_sym_3563 c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * aux_sym_3563 c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
    v (𝓜.u' β) * aux_sym_3563 c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
    v (𝓜.aux_sym_4184 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.aux_sym_4184 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))
variable {L : Type} [Field L] [NumberField L]
def val (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  aux_sym_7206 c (fun i => (t i : L)) ϑ (𝓜.el f) / aux_sym_3563 c (fun i => (t i : L)) 𝓜.dl
open Classical in
def aux_decl_401 (t : Fin s → ℚ) (ϑ : L) (w : aux_sym_7730 L) (β : B) : ℝ :=
  if ∀ i, w.valuation L (𝓜.val c t ϑ (𝓜.fr β i)) = 1 then 0 else 1
end AuxNs400
end aux_sym_5167.aux_sym_10678.Core

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.Core
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem le_of_prime_lem_60 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k')
    {c : ℝ} (hc : 0 < c) (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → AuxStruct4 K fun _ : ι => n)
    (j : ℕ) : null p K n k r τ γ U j ≤ null p K n k' r (fun l => τ l / c)
        (fun j => γ j / c) U j := by
  have one : ∀ {ν : Type}, submoduleDef_45 p (fun _ : ν => n) K 1 k ≤ submoduleDef_45 p (fun _ : ν => n) K 1 k' := by
    intro ν Q h
    exact aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h a ha).trans (Nat.cast_le.2 hk)
  have div : ∀ x : ℝ, submoduleDef_45 p (fun _ : ι => n) K τ x ≤
      submoduleDef_45 p (fun _ : ι => n) K (fun l => τ l / c) (x / c) := by
    intro x Q h
    refine aux_sym_6919.2 fun a ha => ?_
    have e : aux_sym_377 p (fun l => τ l / c) a = aux_sym_377 p τ a / c := by
      simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e]
    exact div_le_div_of_nonneg_right (aux_sym_6919.1 h a ha) hc.le
  have rel : aux_sym_8787 p K n k r ≤ aux_sym_8787 p K n k' r := Submodule.map_mono (inf_le_inf_left _ one)
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact sup_le_sup ih (inf_le_inf (inf_le_inf one (div _))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup_left rel _) ih) one))

end aux_sym_5167.aux_sym_10678.Core

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs243
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

abbrev AuxNs536 (ι : Type) : Type := AuxStruct4 K fun _ : ι => n
def wittMvpolyRingHomDef {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S :=
        eval₂Hom (WittVector.map (algebraMap K S)) x
def pull {σ ι : Type} (e : σ → ι) : AuxNs536 K n σ →ₐ[K] AuxNs536 K n ι := ev K _ fun s => aux_sym_3790 p _ K (e s)
variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
def rel : aux_sym_3628 p β (AuxNs536 K n (α ⊕ β)) := fun l =>
  wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p _ K (.inl a)) den * aux_sym_3790 p _ K (.inr l) - wittMvpolyRingHomDef p K
      (fun a => aux_sym_3790 p _ K (.inl a)) (num l)
def aux_sym_5221 : AuxNs536 K n (α ⊕ β) := (wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p _ K (.inl a)) den).coeff
    0 ^ p ^ (n - 1)
def auxDef_2247 (A : AuxNs536 K n (α ⊕ β)) : Prop :=
  ∀ (S : Type) [Field S] [Algebra K S] (x : aux_sym_3628 p (α ⊕ β) S),
  (wittMvpolyRingHomDef p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, wittMvpolyRingHomDef p K (x ∘ .inl) den * x (.inr l) = wittMvpolyRingHomDef p K (x ∘ .inl) (num l)) → ev K _ x A = 0
def aux_sym_8070 {ι κ : Type} (t : ℝ) (k : ℕ) (r : aux_sym_3628 p κ (AuxNs536 K n ι)) : Submodule K (AuxNs536 K n ι) :=
  (submoduleDef_52 p (fun _ : κ => n) K 1 t ⊓ submoduleDef_45 p (fun _ : κ => n) K 1 k).map
      (ev K (fun _ : κ => n) r).toLinearMap

def auxDef_1888 [Fintype α] [Fintype β] : Prop :=
  ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  aux_sym_5221 p K n (β := β) den ≠ 0 → ∃ T : AuxNs536 K n (α ⊕ β) →ₗ[K] AuxNs536 K n (α ⊕ β),
    (∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A) ∧ T 1 =
        aux_sym_5221 p K n den ^ (n * t) ∧
    (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ submoduleDef_45 p _ K τ γ →
      T A ∈ submoduleDef_45 p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
    ∀ (b : ℕ) A, t ≤ b → A ∈ submoduleDef_45 p _ K 1 b → auxDef_2247 p K n den num A →
      aux_sym_5221 p K n den ^ (n * (b - t)) * T A ∈ aux_sym_8070 p K n t b (rel p K n den num) * submoduleDef_45 p _ K 1
          (b + n * c * b : ℕ)
def wittMvpolyDef_5 : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ) (t b : ℝ)
  (I : aux_sym_87 fun _ : ι => n) (A : AuxNs536 K n ι), (∀ i, (F i).totalDegree ≤ c) →
  A ∈ aux_sym_8070 p K n t k (fun i => wittMvpolyRingHomDef p K (aux_sym_3790 p _ K) (F i)) * submoduleDef_45 p _ K 1 b →
  D p K I A ∈ aux_sym_8070 p K n (t - aux_sym_377 p 1 I) k (fun i => wittMvpolyRingHomDef p K (aux_sym_3790 p _ K) (F i)) * submoduleDef_45 p _ K 1
      (b + c * k)
def wittMvpolySubmoduleDef_13 : Prop := ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ)
    (A : AuxNs536 K n ι)
  (I : aux_sym_87 fun _ : ι => n), 0 < n → F.totalDegree ≤ c → aux_sym_377 p 1 I < e →
  let g := (wittMvpolyRingHomDef p K (aux_sym_3790 p _ K) F).coeff 0 ^ p ^ (n - 1)
  g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', aux_sym_377 p 1 I' ≤ aux_sym_377 p 1 I ∧ x = D p K I' (g * A)} *
      submoduleDef_45 p _ K 1 (c * e : ℕ) ∧
  ∀ (a : ℕ) (b : ℝ), A ∈ submoduleDef_45 p _ K 1 b →
      D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * submoduleDef_45 p _ K 1 (b + c * e)
def wittDef_12 : Prop := ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
  (∀ (τ : ι → ℝ) γ A, A ∈ submoduleDef_45 p _ K (τ ∘ e) γ → pull p K n e A ∈ submoduleDef_45 p _ K τ γ) ∧
  (∀ I, ∃ I', aux_sym_377 p 1 I' = aux_sym_377 p 1 I ∧ ∀ A, pull p K n e (D p K I A) = D p K I' (pull p K n e A)) ∧
  (∀ (S : Type) [CommRing S] [Algebra K S] (x : aux_sym_3628 p ι S) A, ev K _ x (pull p K n e A) =
      ev K _ (x ∘ e) A) ∧
  (∀ h, pull p K n e (aux_sym_2528 p _ K h) = aux_sym_2528 p _ K (rename e h)) ∧
  ∀ {κ κ' : Type} (e' : κ → κ') (r : aux_sym_3628 p κ (AuxNs536 K n σ)) (r' : aux_sym_3628 p κ' (AuxNs536 K n ι)) (k : ℕ),
      Function.Injective e' →
    (∀ i, AuxNs4661 n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) →
    (aux_sym_8787 p K n k r).map (pull p K n e).toLinearMap ≤ aux_sym_8787 p K n k r'
def auxDef_132 : Prop := ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : AuxNs536 K n ζ), 0 < n → R ∈ submoduleDef_45 p _ K 1 k →
  ∃ R' : AuxNs536 K n (Option ζ), R' ∈ submoduleDef_85 p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra K S] (x : aux_sym_3628 p (Option ζ) S) (y : aux_sym_3628 p ζ S),
        (x none).coeff 0 ≠ 0 →
      (∀ w, x (some w) = x none * y w) → ev K _ x R' =
          ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R
def coeffDef_24 (a : α) : AuxNs536 K n (α ⊕ β) := (aux_sym_3790 p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)
end

def AuxNs210 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
  (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)),
    auxDef_1888 p K n den num) ∧ wittMvpolyDef_5 p K n ∧ wittMvpolySubmoduleDef_13 p K n ∧ wittDef_12 p K n ∧ auxDef_132 p K n
end aux_sym_5167.aux_sym_10678.AuxNs243

end

end
