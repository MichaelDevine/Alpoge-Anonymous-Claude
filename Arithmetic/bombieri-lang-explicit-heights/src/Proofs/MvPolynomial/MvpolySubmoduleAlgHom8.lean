import Proofs.MvPolynomial.MvpolySubmodulePrime10

noncomputable section
namespace aux_sym_5167.A
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349

def mvpolyDef_163 (r : ℕ) : MvPolynomial (AuxStruct24 r) ℤ := aux_sym_9569 r 0 * (aux_sym_9569 r 2 * X (AuxStruct24.q 1) + X AuxStruct24.aux_sym_246 ^ r * aux_sym_9569 r 1 * X (AuxStruct24.q 2))
def mvpolyDef_45 (r : ℕ) : MvPolynomial (AuxStruct24 r) ℤ := aux_sym_9569 r 1 * (aux_sym_9569 r 2 * X (AuxStruct24.q 0) - X AuxStruct24.aux_decl_274 ^ r * aux_sym_9569 r 0 * X (AuxStruct24.q 2))

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
def aux_decl_629 : AuxStruct4 K (auxDef_994 r m) →ₐ[K] AuxStruct4 K (auxDef_994 r m) :=
  ev (p := p) K (auxDef_994 r m) fun y => if y = AuxStruct24.aux_decl_275 then aux_sym_3790 p (auxDef_994 r m) K AuxStruct24.aux_decl_275 + aeval (aux_sym_3790 p (auxDef_994 r m) K) (mvpolyDef_163 r)
    else if y = AuxStruct24.aux_sym_3389 then aux_sym_3790 p (auxDef_994 r m) K AuxStruct24.aux_sym_3389 + aeval (aux_sym_3790 p (auxDef_994 r m) K) (mvpolyDef_45 r) else aux_sym_3790 p (auxDef_994 r m) K y
def auxDef_696 : AuxStruct4 K (auxDef_994 r m) →ₐ[K] AuxStruct4 K (auxDef_994 r m) :=
  ev (p := p) K (auxDef_994 r m) fun y => if y = AuxStruct24.aux_decl_275 then aux_sym_3790 p (auxDef_994 r m) K AuxStruct24.aux_decl_275 - aeval (aux_sym_3790 p (auxDef_994 r m) K) (mvpolyDef_163 r)
    else if y = AuxStruct24.aux_sym_3389 then aux_sym_3790 p (auxDef_994 r m) K AuxStruct24.aux_sym_3389 - aeval (aux_sym_3790 p (auxDef_994 r m) K) (mvpolyDef_45 r) else aux_sym_3790 p (auxDef_994 r m) K y
end

def auxDef_8755 {r m : ℕ} (y : AuxStruct24 r) : aux_sym_384 (auxDef_994 r m) := ⟨(y, 0), Nat.succ_pos m⟩

def AuxNs2577 (p r s l m : ℕ) (a : aux_sym_87 (auxDef_994 r m)) : Prop :=
  1 ≤ aux_sym_377 p (aux_sym_5845 {AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389}) a ∨
    ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ aux_sym_4249.AuxNs4096.CoprimeLogNs.ex r j →
      (aux_sym_4249.AuxNs4096.CoprimeLogNs.ex r j - 1) * (aux_sym_4230 m * (l - (2 * s + 1))) * p ^ m ≤ a (auxDef_8755 (AuxStruct24.u v j))

def primeCoeffDef_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m : ℕ), 2 ≤ r →
  (∀ Q, auxDef_696 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m (aux_decl_629 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m Q) = Q) ∧
  (∀ (j : ℕ) (hj : j < m + 1), auxDef_696 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m (X ⟨(AuxStruct24.aux_decl_275, j), hj⟩) = (auxDef_7047 p _ r m 0).coeff j ∧
    auxDef_696 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m (X ⟨(AuxStruct24.aux_sym_3389, j), hj⟩) = (auxDef_7047 p _ r m 1).coeff j) ∧
  (∀ (y : AuxStruct24 r) (j : ℕ) (hj : j < m + 1), y ≠ AuxStruct24.aux_decl_275 → y ≠ AuxStruct24.aux_sym_3389 →
    auxDef_696 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩) ∧
  (∀ (x : ℝ) (Q : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_994 r m)), 0 ≤ x → Q ∈ submoduleDef_45 p (auxDef_994 r m) _ 1 x →
    auxDef_696 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m Q ∈ submoduleDef_45 p (auxDef_994 r m) _ 1 (6 * r ^ 4 * x)) ∧
  ∀ (x y : ℝ) (Q : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_994 r m)), 0 ≤ y → Q ∈ submoduleDef_45 p (auxDef_994 r m) _ 1 x →
    Q ∈ submoduleDef_45 p (auxDef_994 r m) _ (aux_sym_5845 {AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389}) y →
    aux_decl_629 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m Q ∈ submoduleDef_45 p (auxDef_994 r m) _ 1 (x + 6 * r ^ 4 * y) ∧
      aux_decl_629 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m Q ∈ submoduleDef_45 p (auxDef_994 r m) _ (aux_sym_5845 {AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389}) y

def primeDef_84 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (P : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_2553 2 (m + 1)))
  (aux_sym_3628 : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_994 r m)), 2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p →
  P ∈ aux_sym_5976 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ev (p := p) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_2553 2 (m + 1)) (auxDef_6950 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m) P =
      (auxDef_8307 p _ r m AuxStruct24.aux_decl_274 * auxDef_8307 p _ r m AuxStruct24.aux_sym_246) ^ auxDef_3050 r s l m * aux_sym_3628 →
  ∀ a ∈ (aux_decl_629 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m aux_sym_3628).support, AuxNs2577 p r s l m a

def submodulePrimeDef : Prop := AuxNs4567 → primeCoeffDef_8 → ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (Q : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_994 r m)),
  2 ≤ r → 2 * s + 1 ≤ l → auxDef_13374 r s l m ≤ k →
  Q ∈ submoduleDef_45 p (auxDef_994 r m) _ 1 (((r + 1) * (2 * aux_sym_4230 m * (l + s)) : ℕ) : ℝ) →
  Q ∈ submoduleDef_45 p (auxDef_994 r m) _ (aux_sym_5845 {AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389}) ((2 * aux_sym_4230 m * (l + s) : ℕ) : ℝ) →
  (∀ a ∈ (aux_decl_629 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m Q).support, AuxNs2577 p r s l m a) →
  Q ∈ (Submodule.span (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) {auxDef_8307 p _ r m AuxStruct24.aux_sym_18 ^ (aux_sym_4230 m * (l - (2 * s + 1)))} ⊔
    submoduleDef_98 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m k) * submoduleDef_45 p (auxDef_994 r m) _ 1 (auxDef_13374 r s l m)

def primeDef_27 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (aux_sym_3628 : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_994 r m)),
  2 ≤ r → 2 * s + 1 ≤ l → aux_sym_3628 ∈ submoduleDef_45 p (auxDef_994 r m) _ (aux_sym_5845 {AuxStruct24.aux_decl_275}) ((aux_sym_4230 m * (l + s) : ℕ) : ℝ) →
  aux_sym_3628 ∈ submoduleDef_45 p (auxDef_994 r m) _ (aux_sym_5845 {AuxStruct24.aux_sym_3389}) ((aux_sym_4230 m * (l + s) : ℕ) : ℝ) →
  aux_sym_3628 ∈ submoduleDef_45 p (auxDef_994 r m) _ (aux_sym_5845 {AuxStruct24.aux_decl_274}) ((aux_sym_4230 m * (l + 2 * s * r) : ℕ) : ℝ) →
  aux_sym_3628 ∈ submoduleDef_45 p (auxDef_994 r m) _ (aux_sym_5845 {AuxStruct24.aux_sym_246}) ((aux_sym_4230 m * (l + 2 * s * r) : ℕ) : ℝ) →
  aux_sym_3628 ∈ submoduleDef_45 p (auxDef_994 r m) _ (aux_sym_5845 ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389, AuxStruct24.aux_decl_274, AuxStruct24.aux_sym_246}ᶜ)) 0 →
  aux_sym_3628 ∈ submoduleDef_45 p (auxDef_994 r m) _ 1 (((r + 1) * (2 * aux_sym_4230 m * (l + s)) : ℕ) : ℝ) ∧
    aux_sym_3628 ∈ submoduleDef_45 p (auxDef_994 r m) _ (aux_sym_5845 {AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389}) ((2 * aux_sym_4230 m * (l + s) : ℕ) : ℝ)

def primeDef_74 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m g : ℕ) (aux_sym_3628 h_step_37751 : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_994 r m)),
  (auxDef_8307 p _ r m AuxStruct24.aux_decl_274 * auxDef_8307 p _ r m AuxStruct24.aux_sym_246) ^ g * aux_sym_3628 = (auxDef_8307 p _ r m AuxStruct24.aux_decl_274 * auxDef_8307 p _ r m AuxStruct24.aux_sym_246) ^ g * h_step_37751 → aux_sym_3628 = h_step_37751

theorem aux_lem_28471 (hR : AuxNs4567) (h_step_54327 : primeCoeffDef_8) (h_step_13458 : primeDef_84) (hA : submodulePrimeDef) (hF : primeDef_53) (h_step_10328 : primeDef_27)
    (hU : primeDef_74) : submodulePrimeDef_5 := by
  intro p _ r s l m k P aux_sym_3628 hr hl hp hk hP hE
  obtain ⟨h_step_37751, h_step_42058, h1, h2, h3, h4, h5⟩ := hF p r s l m P hr hl hp hP
  have e : aux_sym_3628 = h_step_37751 := hU p r m (auxDef_3050 r s l m) aux_sym_3628 h_step_37751 (hE.symm.trans h_step_42058)
  subst e
  obtain ⟨h_step_15848, h_step_21240⟩ := h_step_10328 p r s l m aux_sym_3628 hr hl h1 h2 h3 h4 h5
  exact hA hR h_step_54327 p r s l m k aux_sym_3628 hr hl hk h_step_15848 h_step_21240 (h_step_13458 p r s l m P aux_sym_3628 hr hl hp hP hE)

end aux_sym_5167.A
