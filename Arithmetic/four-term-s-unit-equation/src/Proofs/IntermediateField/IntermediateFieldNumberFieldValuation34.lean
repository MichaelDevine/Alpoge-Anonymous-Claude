import Proofs.IntermediateField.IntermediateFieldValuationDerivation53

noncomputable section
namespace aux_sym_5167.AuxNs899
open Classical aux_sym_5167.AuxNs3564 Polynomial IntermediateField Module

section AuxStruct276
variable (k K : Type) [Field k] [Field K] [Algebra k K]
def AuxNs699 : Prop :=
  (∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K) ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x
def aux_decl_512 : Submodule k Ω[K⁄k] :=
  ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O),
    Submodule.span k {s | ∃ c ∈ O, ∃ u ∈ O, s = c • KaehlerDifferential.D k K u}
def aux_sym_2928 : ℕ := finrank k (aux_decl_512 k K)
def aux_decl_252 : Set (ValuationSubring K) :=
  {O | (∀ c : k, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y - algebraMap k K c) < 1}
variable {k K}
def AuxNs284 (f : k[X]) (t y : K) : Prop :=
  Transcendental k t ∧ k⟮t, y⟯ = ⊤ ∧ y ^ 2 = aeval t f ∧ finrank k⟮t⟯ K = 2
def numberFieldDef_31 : Prop := ∀ g, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Type) [Field K] [Algebra F K], AuxNs699 F K → aux_sym_2928 F K = g → (aux_decl_252 F K).encard ≤ B
def AuxNs1254 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
  Squarefree f → 0 < f.natDegree → AuxNs284 f t y → aux_sym_2928 k K = (f.natDegree - 1) / 2
def auxDef_65 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], AuxNs699 k K →
  ∀ t : K, Transcendental k t → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ V : Submodule k K,
    (∀ f, f ∈ V ↔ ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → f ∈ O ∨ (t ∉ O ∧ f / t ^ n ∈ O)) →
      finrank k V + aux_sym_2928 k K = n * finrank k⟮t⟯ K + 1
def mvpolyDef_284 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → n < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, MvPolynomial.aeval x (MvPolynomial.pderiv i F) = 0) → x = 0) →
  ∃ G : MvPolynomial (Fin n) K, ¬ F ∣ G ∧ ∀ x : Fin n → K, MvPolynomial.eval x F = 0 → MvPolynomial.eval x G = 0
end AuxStruct276

def aux_decl_852 (Q : ∀ (k L : Type) [Field k] [Field L] [Algebra k L], Prop) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (N : ℕ) (c : Fin 4 → k) (S : Set (Fin 4 → k)), 4 < N → (∀ i, c i ≠ 0) →
    S.Infinite → (∀ s ∈ S, s 0 = 1 ∧ ∑ i, c i * s i ^ N = 0) →
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (a : Fin 4 → L), AuxNs699 k L ∧ Q k L ∧ a 0 = 1 ∧
      ∑ i, algebraMap k L (c i) * a i ^ N = 0 ∧
      {s ∈ S | ∃ O ∈ aux_decl_252 k L, ∀ i, O.valuation (a i - algebraMap k L (s i)) < 1}.Infinite
def AuxNs4235 (k L : Type) [Field k] [Field L] [Algebra k L] : Prop := (∃ t : L, k⟮t⟯ = ⊤) ∨
  ∃ (f : k[X]) (t y : L), Squarefree f ∧ f.natDegree = 3 ∧ AuxNs284 f t y
def auxDef_860 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L], AuxNs699 k L →
  aux_sym_2928 k L ≤ 1 → (aux_decl_252 k L).Nonempty → AuxNs4235 k L
def auxDef_9808 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L], AuxNs699 k L →
  ∀ g : L, g ≠ 0 → {O ∈ aux_decl_252 k L | O.valuation g ≠ 1}.Finite

def Over (P : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F],
    Derivation (PadicAlgCl p) F F → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F] (D), P p F D

def AuxNs38 : Prop := Over fun _ _ _ _ _ D => ∀ z c η Φ, AuxNs454 z c η Φ → ∃ H : AuxStruct28 D z c, H.AuxNs1035 η
def auxDef_11759 : Prop := Over fun _ _ _ _ _ D => ∀ z c η Φ, AuxNs454 z c η Φ → ∀ H : AuxStruct28 D z c, H.AuxNs1035 η → AuxNs3358 z c η
def AuxNs289 : Prop := Over fun p _ F _ _ D => ∀ l z c η Φ, normDef_18 p l → AuxNs454 z c η Φ → ∀ H : AuxStruct28 D z c, H.AuxNs1035 η →
  ∀ a ρ, aux_sym_7570 c a ρ → ∃ δ : F → F, aux_sym_49 p (H.v a ρ) δ ∧ δ (z - algebraMap _ F a) = 0 ∧
    ∀ t, δ (algebraMap _ F t) = algebraMap _ F (t * l t)
def AuxNs6103 : Prop := Over fun p _ _ _ _ D => ∀ l z c η Φ, normDef_18 p l → AuxNs454 z c η Φ → D z ≠ 0 →
  ∃ H : AuxStruct121 l D z c, H.toAuxStruct28.AuxNs1035 η ∧ AuxNs3358 z c η
def aux_decl_610 : Prop := Over fun p _ F _ _ D => ∀ l z c (H : AuxStruct121 l D z c) (b : Bool), (b = false → c ≠ 0) →
  ∃ w, H.Germ b w ∧ aux_sym_49 p w (H.δ 0) ∧ (∀ g, ∃ t : PadicAlgCl p, aux_sym_6360 (w g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0)) ∧
    ∀ g, w g ≤ 1 → ∃ t : PadicAlgCl p, w (g - algebraMap _ F t) < 1
def valuationAlgHomNormDef : Prop := Over fun p _ F _ _ D => ∀ z η Φ (w : Valuation F Γ) δ δ', AuxNs454 z (0 : PadicAlgCl p) η Φ →
  AuxNs3358 z (0 : PadicAlgCl p) η → D z ≠ 0 → (∀ g, aux_sym_9748 (w g) = 0) → (∀ t : PadicAlgCl p, aux_sym_6360 (w (algebraMap _ F t)) = Real.log ‖t‖) →
  (∀ P : (PadicAlgCl p)[X], w (aeval z P) = P.support.sup fun n => w (algebraMap _ F (P.coeff n))) →
  (∀ g ∈ aux_decl_367 z (0 : PadicAlgCl p) η, w g ≤ 1) → aux_sym_49 p w δ → aux_sym_49 p w δ' →
  (∀ t : PadicAlgCl p, δ (algebraMap _ F t) = δ' (algebraMap _ F t)) →
  ∃ φ : F, ∀ g, w (δ' g - δ g - φ * D g) ≤ w p * w g
def auxDef_3301 : Prop := Over fun _ _ _ _ _ D => ∀ α x y, aux_decl_799 D α x y → α ^ 3 ≠ 27 → aux_decl_37 D
def aux_sym_8606 : Prop := Over fun p _ _ _ _ D => ∀ l α x y, normDef_18 p l → aux_decl_799 D α x y → ‖α‖ ≤ 1 → ‖α ^ 3 - 27‖ = 1 →
  Nonempty (AuxStruct20 l D)
def auxDef_9791 : Prop := Over fun p _ _ _ _ D => ∀ l α x y, normDef_18 p l → aux_decl_799 D α x y → 1 < ‖α‖ → Nonempty (AuxStruct20 l D)
def AuxNs464 (p : ℕ) {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) : Prop :=
  ∀ (base : Set F) (aux_sym_10853 : (F → F) → Set F), base.Finite → (∀ δ, (aux_sym_10853 δ).Finite) →
    ∃ C : Complex p K F D base aux_sym_10853, Nonempty (Core C)
def AuxNs115 : Prop := Over fun p _ _ _ _ D => ∀ l, aux_decl_37 D → AuxStruct20 l D → AuxNs464 p D
def primeDef_189 : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : PadicAlgCl p), p ≠ 3 →
  ∃ α, AuxNs5212 α ∧ j * (α ^ 3 - 27) = α ^ 3 * (α ^ 3 - 24) ^ 3
def aux_sym_57 (Q : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F],
    Derivation (PadicAlgCl p) F F → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (e : k →+* PadicAlgCl p)
    (f : k[X]) (t y : L), p ≠ 3 → Squarefree f → f.natDegree = 3 → AuxNs284 f t y →
    ∃ (F : Type) (_ : Field F) (_ : Algebra (PadicAlgCl p) F) (D : Derivation (PadicAlgCl p) F F) (j : L →+* F)
      (κ : PadicAlgCl p) (E : Derivation k L L), Q p F D ∧ (∀ c, j (algebraMap k L c) = algebraMap _ F (e c)) ∧
      κ ≠ 0 ∧ (∀ g, D (j g) = algebraMap _ F κ * j (E g)) ∧
      ∀ O ∈ aux_decl_252 k L, ∃ u, aux_sym_9762 (PadicAlgCl p) u ∧ ∀ g, u (j g) ≤ 1 ↔ g ∈ O
def AuxNs400 : Prop := aux_sym_57 fun _ _ _ _ _ D => ∃ α x y, AuxNs5212 α ∧ aux_decl_799 D α x y
def AuxNs322 : Prop := aux_sym_57 fun p _ _ _ _ D => aux_decl_37 D ∧ AuxNs464 p D
def AuxStruct209 : Prop := aux_decl_852 AuxNs4235

def auxDef_11532 : Prop := AuxNs38 → auxDef_11759 → AuxNs289 → AuxNs6103
def auxDef_12546 : Prop := AuxNs6103 → aux_decl_610 → valuationAlgHomNormDef → auxDef_3301 → aux_sym_8606
def auxDef_10623 : Prop := AuxNs6103 → aux_decl_610 → valuationAlgHomNormDef → auxDef_3301 → auxDef_9791
def auxDef_5646 : Prop := primeDef_189 → AuxNs400
def auxDef_8401 : Prop := primeNormDef_2 → AuxNs400 → auxDef_3301 → aux_sym_8606 → auxDef_9791 → AuxNs115 → AuxNs322
def AuxNs5307 : Prop := auxDef_65 → AuxNs1254 → auxDef_860
def auxDef_3813 : Prop := mvpolyDef_284 → aux_decl_852 fun _ _ _ _ _ => True
def auxDef_7308 : Prop := (aux_decl_852 fun _ _ _ _ _ => True) → numberFieldDef_31 → auxDef_860 → AuxStruct209

theorem aux_lem_29282 (h0 : primeNormDef_2) (h1 : AuxNs38) (h2 : auxDef_11759) (h3 : AuxNs289) (h4 : auxDef_11532) (h5 : aux_decl_610) (aux_sym_10106 : valuationAlgHomNormDef)
    (h7 : auxDef_3301) (h_step_21241 : auxDef_12546) (h_step_256 : auxDef_10623) (h_step_42554 : AuxNs115) (h_step_11541 : primeDef_189) (h12 : auxDef_5646) (h13 : auxDef_8401) : AuxNs322 :=
  h13 h0 (h12 h_step_11541) h7 (h_step_21241 (h4 h1 h2 h3) h5 aux_sym_10106 h7) (h_step_256 (h4 h1 h2 h3) h5 aux_sym_10106 h7) h_step_42554

theorem aux_lem_18753 (aux_sym_7635 : mvpolyDef_284) (aux_sym_4725 : numberFieldDef_31) (aux_sym_5959 : auxDef_65) (aux_sym_6145 : AuxNs1254) (h1 : AuxNs5307) (h2 : auxDef_3813)
    (h3 : auxDef_7308) : AuxStruct209 := h3 (h2 aux_sym_7635) aux_sym_4725 (h1 aux_sym_5959 aux_sym_6145)

end aux_sym_5167.AuxNs899
