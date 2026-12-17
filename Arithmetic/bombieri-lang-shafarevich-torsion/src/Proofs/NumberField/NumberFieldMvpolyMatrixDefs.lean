import Proofs.NumberField.NumberFieldMvpolyMatrix64
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix24
import Proofs.MvPolynomial.MvpolyPolyIdeal27
import Proofs.MvPolynomial.MvpolyPolyMatrixEq35
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.AuxNs3998
open MvPolynomial Module Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open AuxNs (aux_sym_7787 aux_sym_7951 AuxNs781)
open aux_sym_10583 (aux_decl_372 AuxStruct286)
open aux_sym_10004.AuxNs6173 (AuxStruct101 AuxNs2883 auxDef_3446 auxDef_4243 auxDef_6681)
noncomputable section

structure AuxStruct249 (δ n : ℕ) : Type 1 where
  K : Type
  [aux_sym_4696 : Field K]
  [aux_sym_1319 : NumberField K]
  f : AuxNs1847 K δ
  σ : K →+* aux_sym_7787
  (D J : ℕ)
  C : MvpolyRingHomEvalStruct f σ n D (n * (finrank ℚ K * D) ^ n) (3 * J)
  g : GL (Fin 3) aux_sym_7787
  (U τ : ℝ)
  aux_sym_7269 : n * D ^ n ≤ δ ^ J
  one : 1 ≤ τ ∧ 1 ≤ U
  flat : Flat f σ g U
  low : ∀ j ≤ 3 * J, AuxNs1402 τ (C.X j)
  aux_sym_8494 : ¬ ∃ g', Flat f σ g' (n * (D : ℝ) ^ n * (τ + U / (δ : ℝ) ^ J))
attribute [instance] AuxStruct249.aux_sym_4696 AuxStruct249.aux_sym_1319
structure AuxNs274 (δ : ℕ) : Type 1 where
  two : 2 ≤ δ
  d : ∀ n, AuxStruct249 δ n
  j₀ : ℕ → ℕ
  aux_sym_3054 : ∀ i, ∀ᶠ n in auxDef_11078, i ≤ j₀ n ∧ j₀ n + i ≤ 2 * (d n).J ∧ (d n).C.m (j₀ n + i) ≤ δ * (d n).C.m (j₀ n)

abbrev aux_sym_43 : AuxStruct286 := ⟨ℕ, hyperfilter ℕ, fun n => n,
  tendsto_natCast_atTop_atTop.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)⟩
abbrev Q : Type := aux_sym_43.Q
instance : Algebra aux_sym_7787 Q := (fun σ : AuxStruct286 => (inferInstance : Algebra aux_sym_7787 σ.Q)) aux_sym_43
def aux_sym_2880 (D : ℕ → ℕ) (w : ℕ → ℝ) (a : Q) : Prop := ∃ c : ℕ, ∀ᶠ n in auxDef_11078, aux_decl_372 ![1, aux_sym_5381 a n] ≤ c * (D n : ℝ) ^ c * w n
def aux_sym_106 (D : ℕ → ℕ) (w : ℕ → ℝ) : Subfield Q := Subfield.closure {a | aux_sym_2880 D w a}
abbrev aux_sym_918 : Type := Projectivization aux_sym_7787 (Fin 2 → aux_sym_7787)
abbrev aux_sym_360 : Type := Germ auxDef_11078 aux_sym_918
def aux_sym_360.at (a : aux_sym_360) (n : ℕ) : aux_sym_918 := aux_sym_5381 a n
def auxDef_9118 (G : aux_sym_7951 aux_sym_7787 1) (t : Fin 2 → aux_sym_7787) : Prop := eval t G = 0 ∧ ∀ i, eval t (pderiv i G) = 0

namespace AuxNs274
variable {δ : ℕ} (S : AuxNs274 δ)
def aux_sym_5807 (n : ℕ) (j : ℤ) : ℕ := (S.j₀ n + j).toNat
def m (n : ℕ) (j : ℤ) : ℕ := (S.d n).C.m (S.aux_sym_5807 n j)
def ι (n : ℕ) (j : ℤ) (i : Fin 3) : aux_sym_7951 aux_sym_7787 1 := map (S.d n).σ (((S.d n).C.C (S.aux_sym_5807 n j)).ι i)
def aux_sym_5270 : Subfield Q := Subfield.closure {a | ∀ᶠ n in auxDef_11078, aux_sym_5381 a n ∈ (S.d n).σ.range}
abbrev auxDef_206 : Type := algebraicClosure S.aux_sym_5270 Q
instance : IsAlgClosed S.auxDef_206 := (algebraicClosure.isAlgClosure S.aux_sym_5270 Q).isAlgClosed
def aux_decl_203 : Subfield S.auxDef_206 :=
  (aux_sym_106 (fun n => (S.d n).D) fun n => (S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J).comap (algebraMap S.auxDef_206 Q)
def aux_decl_411 {τ : Type} (n : ℕ) (A : MvPolynomial τ S.auxDef_206) : MvPolynomial τ aux_sym_7787 := aux_sym_158 n (map (algebraMap S.auxDef_206 Q) A)
def AuxNs706 (f : AuxNs.aux_sym_328 S.auxDef_206 2) : Prop := f.d = δ ∧ ∀ᶠ n in auxDef_11078, ∀ i, S.aux_decl_411 n (f.F i) = map (S.d n).σ ((S.d n).f.F i)
def Y (j : ℤ) : Set (aux_sym_3077 → S.auxDef_206) := {z | ∀ᶠ n in auxDef_11078, ∃ t ∈ (S.d n).C.X (S.aux_sym_5807 n j),
  aux_sym_317 n (fun i => (z i : Q)) = Sum.elim (aux_sym_283 (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t)}
def p (j : ℤ) (a : aux_sym_360) (i : Fin 3) : Q := ((fun n => aux_sym_283 (S.ι n j) (a.at n).rep i : ℕ → aux_sym_7787) : Q)
def φ (j : ℤ) (a : aux_sym_360) : aux_sym_360 := ((fun n => Projectivization.mk aux_sym_7787 _
  ((((S.d n).C.φ (S.aux_sym_5807 n j)).map (S.d n).σ).aux_ne_zero_lem_1096 (a.at n).rep_nonzero) : ℕ → aux_sym_918) : aux_sym_360)
def N (j : ℤ) (s : Set aux_sym_360) : Prop :=
  ∀ c : ℕ, ∃ T : ℕ → Finset aux_sym_918, (∀ᶠ n in auxDef_11078, c * (T n).card ≤ S.m n j) ∧ ∀ a ∈ s, ∀ᶠ n in auxDef_11078, a.at n ∈ T n
def Z₂ (j : ℤ) (A : aux_sym_7951 S.auxDef_206 2) : Set aux_sym_360 := {a | ∀ᶠ n in auxDef_11078, auxDef_9118 (bind₁ (S.ι n j) (S.aux_decl_411 n A)) (a.at n).rep}
def AuxNs4102 : Prop := Tendsto (fun n => S.m n 0) auxDef_11078 atTop
end AuxNs274

def aux_sym_5475 (P : ∀ {δ : ℕ} (S : AuxNs274 δ), AuxNs.aux_sym_328 S.auxDef_206 2 → Prop) : Prop := ∀ δ (S : AuxNs274 δ) f, S.AuxNs706 f → P S f

def auxDef_4691 : Prop := ∀ δ, 2 ≤ δ → (∀ n, Nonempty (AuxStruct249 δ n)) → ∃ (S : AuxNs274 δ) (f : AuxNs.aux_sym_328 S.auxDef_206 2), S.AuxNs706 f
def auxDef_11421 : Prop := aux_sym_5475 fun S f => AuxNs2883 S.aux_decl_203 ∧ ¬ auxDef_3446 S.aux_decl_203 f.d f.F
def auxDef_12323 : Prop := aux_sym_5475 fun S f => ∀ j, auxDef_10044 f (S.Y j)
def aux_sym_2593 : Prop := ∀ δ b, 2 ≤ δ → ∃ c : ℕ, ∀ n (d : AuxStruct249 δ n), c ≤ n → ∀ (q : aux_sym_7951 aux_sym_7787 2) (H : ℝ) (j r : ℕ) (t : auxDef_270 aux_sym_7787 1),
  AuxNs781 q → q.totalDegree ≤ b → (∀ y, eval (d.g.1 *ᵥ y) q = 0 → eval (d.g.1 *ᵥ d.f.up d.σ y) q = 0) →
  aux_decl_372 (fun α : q.support => q.coeff α) ≤ H → r ≤ b → j + b ≤ 2 * d.J →
  eval (d.g.1 *ᵥ (d.f.up d.σ)^[r] ((d.C.C j).aux_sym_283 t)) q = 0 → aux_decl_372 t ≤ c * (d.D : ℝ) ^ c * (d.τ + (d.U + H) / (δ : ℝ) ^ d.J)
def auxDef_9365 : Prop := aux_sym_5475 fun S f => aux_sym_4230 f S.aux_decl_203 (S.Y 0)
def auxDef_8224 : Prop := aux_sym_5475 fun S f => (S.AuxNs4102 → AuxNs534 (S.Y 0)) ∧ (¬ S.AuxNs4102 → ∃ b m ι q φ, AuxNs1071 f S.aux_decl_203 b m ι q φ fun j => S.Y j)
def subfieldTendstoEventuallyDef : Prop := ∀ s : Finset Q, ∃ C : ℕ, ∀ (m : ℕ → ℕ) (ι : ℕ → Fin 3 → aux_sym_7951 aux_sym_7787 1) (q : ℕ → aux_sym_7951 aux_sym_7787 2),
  (∀ n, aux_sym_7730 (m n) (ι n) (q n)) → Tendsto m auxDef_11078 atTop → ∀ A : aux_sym_7951 Q 2, AuxNs781 A → AuxStruct101 (Subfield.closure s) A →
  (∀ B, AuxNs781 B → AuxStruct101 (Subfield.closure s) B → IsRelPrime A B → ∀ᶠ n in auxDef_11078, ∃ T : Finset aux_sym_918, T.card ≤ C * m n ∧
    ∀ a : aux_sym_918, eval (aux_sym_283 (ι n) a.rep) (aux_sym_158 n A) = 0 → eval (aux_sym_283 (ι n) a.rep) (aux_sym_158 n B) = 0 → a ∈ T) ∧
  (Squarefree A → ∀ᶠ n in auxDef_11078, ∃ T : Finset aux_sym_918, T.card ≤ C * m n ∧ ∀ a : aux_sym_918, auxDef_9118 (bind₁ (ι n) (aux_sym_158 n A)) a.rep → a ∈ T)
def auxDef_459 : Prop := aux_sym_5475 fun S f => S.AuxNs4102 → ∃ e, AuxNs796 f S.p S.φ e S.N S.Z₂
def auxDef_10869 : Prop := aux_sym_5475 fun S f => S.AuxNs4102 → ∃ O, AuxNs1704 f {A | ∀ j, S.N j {a | aeval (S.p j a) A = 0}} O

def auxDef_13396 : Prop := AuxNs4446.numberFieldFinrankFinsetDef_28 → auxDef_12323
def auxDef_10919 : Prop := auxDef_2537 → aux_sym_2593
def auxDef_1676 : Prop := algHomPrimeDef_11 → auxDef_4243 → auxDef_6681 → aux_sym_2593 → auxDef_9365
def auxDef_600 : Prop := auxDef_2537 → auxDef_12323 → auxDef_8224
def auxDef_7683 : Prop := numberFieldDerivationFinrankDef → auxDef_2537 → subfieldTendstoEventuallyDef
def auxDef_13965 : Prop := algHomPrimeDef_11 → auxDef_2537 → subfieldTendstoEventuallyDef → auxDef_459
def auxDef_8939 : Prop := auxDef_2537 → auxDef_10869

theorem aux_lem_9027 (w : auxDef_4691) (e : auxDef_11421) (fx : auxDef_12323) (t : auxDef_9365) (b : auxDef_8224) (n : auxDef_459) (s : auxDef_10869) (h7 : auxDef_9389) (g : aux_sym_8992) (p : auxDef_12860)
    (aux_sym_10106 : auxDef_4007) : numberFieldFinrankRingHomDef_41 := fun δ h2 => by
  by_contra h
  push Not at h
  obtain ⟨S, f, hf⟩ := w δ h2 fun n => by
    obtain ⟨K, _, _, f, σ, D, J, C, g, U, τ, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := h n n
    exact ⟨⟨K, f, σ, D, J, C, g, U, τ, a1, ⟨a2, a3⟩, aux_sym_6438, aux_sym_6135, fun ⟨g', h⟩ => aux_sym_1912 g' h⟩⟩
  have d2 : 2 ≤ f.d := h2.trans_eq hf.1.symm
  obtain ⟨c, e⟩ := e δ S f hf
  by_cases u : S.AuxNs4102
  · obtain ⟨_, n⟩ := n δ S f hf u
    obtain ⟨_, s⟩ := s δ S f hf u
    exact e (h7 _ _ f d2 _ _ _ _ _ _ _ _ _ n s c ((b δ S f hf).1 u) (t δ S f hf) (fx δ S f hf 0))
  · obtain ⟨_, _, _, _, _, b⟩ := (b δ S f hf).2 u
    obtain ⟨Ω, _, _, _, _, _, _, _, _, g⟩ := g _ f d2 _ _ _ _ _ _ _ c b
    obtain ⟨_, p⟩ := p _ Ω f d2 _ _ _ _ _ _ _ g
    exact e (aux_sym_10106 _ Ω f d2 _ _ _ _ _ _ _ _ c g p)

end
end aux_sym_10004.AuxNs3998
