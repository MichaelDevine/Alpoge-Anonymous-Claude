import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank3
import Proofs.NumberField.NumberFieldMvpolyMatrix40
import Proofs.NumberField.NumberFieldMatrixDet14

namespace AuxNs4304

open AuxNs2092.K Matrix SchemeGaloisNs NumberField IntermediateField

def aux_sym_608 (g k : ℕ) : ℕ := 16 * k * auxDef_1742 g (16 * k)

def AuxNs4074 (n : ℕ) (u : aux_sym_4014) (v : Set aux_sym_4014) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : aux_sym_4014 →+* PadicAlgCl p),
  n < p → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def auxDef_9686 (n : ℕ) {g : ℕ} (y : aux_sym_6119 (Fin g) 8 → aux_sym_4014) : Prop :=
  ∀ a b : aux_sym_6119 (Fin g) 8, AuxNs4074 n (y a) (y '' {b' | ∃ t, aux_sym_6445.up b' = aux_sym_6445.up b + 2 • t})

def ringHomPrimeDef_8 (n : ℕ) (z : aux_sym_4014) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : aux_sym_4014 →+* PadicAlgCl p) (γ : RingAut aux_sym_4014),
  n < p → ringHomPrimeNormDef_7 ι 1 γ → γ z = z

def ringHomComplexDef {g N M s : ℕ} (w : aux_sym_6119 (Fin g) s → aux_sym_6119 (Fin g) N → aux_sym_4014) : Prop := ∃ (e : aux_sym_4014 →+* ℂ) (Ω : _) (κ : ℂ),
  aux_sym_4990 Ω ∧ κ ≠ 0 ∧ ∀ l b, aux_sym_296 N Ω (aux_decl_185 M (aux_sym_6445.up l)) b = κ * e (w l b)

structure AuxNs5881 (g k m : ℕ) where
  classes : Set (aux_sym_6119 (Fin g) k)
  table : aux_sym_6119 (Fin g) (16 * k * aux_sym_608 g k) → aux_sym_6119 (Fin g) (16 * k) → aux_sym_4014
  aux_sym_1156 : aux_sym_6119 (Fin g) 8 → aux_sym_4014
  value : Fin m → aux_sym_6119 (Fin g) (16 * k * aux_sym_608 g k) → aux_sym_4014
  origin : Fin m → aux_sym_4014
  aux_sym_4531 : List ((Fin (auxDef_1742 g (16 * k)) → Fin m) → aux_sym_4014)

namespace AuxNs5881
variable {g k m : ℕ} (c : AuxNs5881 g k m)

def auxDef_11207 (b : aux_sym_6119 (Fin g) (16 * k)) : Prop :=
  ∀ a ∈ c.classes, (k : ℤ) ∣ (aux_sym_6445.up b).1 ⬝ᵥ (aux_sym_6445.up a).2 - (aux_sym_6445.up b).2 ⬝ᵥ (aux_sym_6445.up a).1

structure AuxNs91 (K : AuxStruct297) (n : ℕ) : Prop where
  ne_zero : k ≠ 0
  zero_mem : ∃ a ∈ c.classes, aux_sym_6445.up a = 0
  aux_sym_6334 : ringHomComplexDef (M := aux_sym_608 g k) c.table
  aux_sym_2770 : Submodule.span aux_sym_4014 (Set.range c.value) = Submodule.span aux_sym_4014 ((fun b l => c.table l b) '' {b | c.auxDef_11207 b})
  kernel : ∀ v, (∀ l, ∑ μ, v μ * ∏ j, c.value (μ j) l = 0) ↔ v ∈ Submodule.span aux_sym_4014 {Q | Q ∈ c.aux_sym_4531}
  aux_sym_1762 : (∀ i, c.origin i ∈ K) ∧ ∀ Q ∈ c.aux_sym_4531, ∀ μ, Q μ ∈ K
  zero : ∀ l, aux_sym_6445.up l = 0 → (∀ i, c.value i l = c.origin i) ∧
    ∀ b b', aux_sym_6445.up b' = (2 * k) • aux_sym_6445.up b → c.table l b' = c.aux_sym_1156 b
  aux_sym_5199 : auxDef_9686 n c.aux_sym_1156
  aux_sym_6812 : ∀ l, ∀ a ∈ c.classes, ∀ t, aux_sym_6445.up l = (4 * aux_sym_608 g k) • (aux_sym_6445.up a + k • t) →
    ∀ i j, ringHomPrimeDef_8 n (c.value i l / c.value j l)

def aux_sym_270 (H : ℕ) : Prop := k + m + c.aux_sym_4531.length ≤ H ∧ ∀ z, (∃ l b, c.table l b = z) ∨ (∃ i l, c.value i l = z) ∨
  (∃ Q ∈ c.aux_sym_4531, ∃ μ, Q μ = z) → ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧ (∀ i, (P.coeff i).natAbs ≤ H) ∧
    Polynomial.aeval z P = 0

def AuxNs566 {K : AuxStruct297} (A : AuxNs4256 K) : Prop := ∃ ch : AuxNs6103 A.X (Fin m), ch.AuxNs2941 (0 : AuxStruct92 A).aux_decl_92 c.origin ∧
  ∀ y : Fin m → aux_sym_4014, (∃ P : AuxStruct92 A, ch.AuxNs2941 P.aux_decl_92 y) ↔ y ≠ 0 ∧ ∀ Q ∈ c.aux_sym_4531, ∑ μ, Q μ * ∏ j, y (μ j) = 0

end AuxNs5881

def auxDef_12125 : Prop := ∀ g k m (c : AuxNs5881 g k m) (K : AuxStruct297) [NumberField K] n, 2 ≤ n → c.AuxNs91 K n →
  ∃ A : AuxNs4256 K, auxDef_3244 g n A ∧ c.AuxNs566 A

def numberFieldFinrankComputableDef_3 (β : ℕ → ℕ) : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (K : AuxStruct297) [NumberField K] n (A : AuxNs4256 K),
  2 ≤ n → Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → auxDef_3244 (β n) n A →
    ∃ k m, ∃ c : AuxNs5881 (dim A) k m, c.AuxNs91 K n ∧ c.aux_sym_270 (H n) ∧ c.AuxNs566 A

def computableListDef_15 : Prop := ∀ [Primcodable aux_sym_4014], computableDef_38 → ∃ R : (aux_sym_4014 × ℕ) × ℕ × ℕ → List listDef_93,
  Computable R ∧ ∀ α n g H, (∀ x ∈ R ((α, n), g, H), ∃ k m, ∃ c : AuxNs5881 g k m, c.AuxNs91 ℚ⟮α⟯ n ∧
    ∀ A : AuxNs4256 ℚ⟮α⟯, c.AuxNs566 A → AuxNs5676 x A) ∧ ∀ k m (c : AuxNs5881 g k m), c.AuxNs91 ℚ⟮α⟯ n → c.aux_sym_270 H →
      ∃ x ∈ R ((α, n), g, H), ∀ A : AuxNs4256 ℚ⟮α⟯, c.AuxNs566 A → AuxNs5676 x A

def numberFieldRingHomComplexDef_6 : Prop := ∀ (K : AuxStruct297) [NumberField K] (A : AuxNs4256 K) (e : aux_sym_4014 →+* ℂ) g (F : AuxNs4899 A e g) Ω k n
  (y : aux_sym_6119 (Fin g) 8 → aux_sym_4014), 2 ≤ n → k ≠ 0 → AuxNs769 F.exp.ker Ω k → AuxNs352 e y (aux_sym_1156 8 Ω) →
  (auxDef_3244 g n A ↔ auxDef_9686 n y ∧ ∀ (w : AuxNs5604 K) (E : AuxNs79 w) (s : AuxNs181 K) (P : AuxStruct92 A), n < E.p →
    ringHomPrimeNormDef_7 E.e 1 s.1 → 4 • P = 0 → s • P = P)

def numberFieldLinearMapRingHomDef : Prop := ∀ (K : AuxStruct297) [NumberField K] (e : aux_sym_4014 →+* ℂ) (g m : ℕ) (f : (Fin g → ℂ) → Fin m → ℂ) Λ,
  AuxNs1173 f Λ → (∀ σ : SchemeGaloisNs.aux_sym_34 (e '' K), (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') →
  ∃ (A : AuxNs4256 K) (F : AuxNs4899 A e g) (c : AuxNs6103 A.X (Fin m)) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
    (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, AuxNs352 e y (f z) → ∃ P, aux_sym_3628.map A e rfl P = F.exp (T z)) ∧
      (∀ (P : AuxStruct92 A) y z, aux_sym_3628.map A e rfl P = F.exp (T z) → (c.AuxNs2941 P.aux_decl_92 y ↔ AuxNs352 e y (f z))) ∧
      ∀ (P : AuxStruct92 A) (y : Fin m → aux_sym_4014) (s : AuxNs181 K), c.AuxNs2941 P.aux_decl_92 y →
        (s • P = P ↔ ∀ i j, s.1 (y i / y j) = y i / y j)

def submoduleComplexDef_5 : Prop := ∀ (g k : ℕ) (C : Type) [AddCommGroup C] Γ (X : aux_sym_280 g k C Γ) F, X.AuxNs431 F →
  F ∈ Submodule.span ℂ (Set.range X.aux_decl_183)

def numberFieldPrimeDef : Prop := ∀ (L : AuxStruct297) [NumberField L] (n : ℕ),
  (∀ z ∈ L, ringHomPrimeDef_8 n z) ↔ ∀ p : ℕ, p.Prime → n < p → ¬ (p : ℤ) ∣ discr L

def auxDef_12421 {g r : ℕ} (b : aux_sym_6119 (Fin g) r) : ℕ :=
  finProdFinEquiv (finFunctionFinEquiv b.1, finFunctionFinEquiv b.2)

noncomputable def aux_decl_546 (t : ℕ) (w : List aux_sym_4014) (i : Fin t) : aux_sym_4014 := w.getD i 0

structure SubmoduleListStruct [Primcodable aux_sym_4014] : Prop where
  table : ComputablePred fun x : (ℕ × ℕ × ℕ) × List (List aux_sym_4014) => x.1.2.2 ≠ 0 ∧ 8 ∣ x.1.2.1 ∧ x.1.2.1 ∣ x.1.2.2 ∧
    ringHomComplexDef (g := x.1.1) (N := x.1.2.1) (M := x.1.2.2) (s := x.1.2.1 * x.1.2.2) fun l b =>
      (x.2.getD (auxDef_12421 l) []).getD (auxDef_12421 b) 0
  aux_sym_1192 : ComputablePred fun x : ℕ × aux_sym_4014 × List aux_sym_4014 => AuxNs4074 x.1 x.2.1 {z | z ∈ x.2.2}
  aux_sym_6812 : ComputablePred fun x : ℕ × aux_sym_4014 => ringHomPrimeDef_8 x.1 x.2
  aux_sym_7810 : ComputablePred fun x : aux_sym_4014 × aux_sym_4014 => x.2 ∈ ℚ⟮x.1⟯
  span : ComputablePred fun x : ℕ × List aux_sym_4014 × List (List aux_sym_4014) =>
    aux_decl_546 x.1 x.2.1 ∈ Submodule.span aux_sym_4014 (aux_decl_546 x.1 '' {r | r ∈ x.2.2})
  kernel : ComputablePred fun x : ℕ × List (List aux_sym_4014) × List (List aux_sym_4014) => ∀ v : Fin x.1 → aux_sym_4014,
    (∀ r ∈ x.2.1, v ⬝ᵥ aux_decl_546 x.1 r = 0) ↔ v ∈ Submodule.span aux_sym_4014 (aux_decl_546 x.1 '' {r | r ∈ x.2.2})

end AuxNs4304
