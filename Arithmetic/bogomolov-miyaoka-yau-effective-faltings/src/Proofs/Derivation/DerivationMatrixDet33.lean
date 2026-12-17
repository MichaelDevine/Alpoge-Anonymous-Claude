import Proofs.Derivation.DerivationMatrixDet30
import Proofs.Valuation.ValuationDerivationAlgHom

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs253

open Module
open scoped NNReal Classical

set_option linter.unusedVariables false

def algHomDef_52 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ (P : aux_sym_9762 k F) (z : F), P.aux_sym_61 z = 1 →
  (∀ i f g, P.aux_decl_4 z i (f + g) = P.aux_decl_4 z i f + P.aux_decl_4 z i g) ∧
  (∀ i (c : k) f, P.aux_decl_4 z i (c • f) = c * P.aux_decl_4 z i f) ∧
  (∀ (i j : ℤ) f, P.aux_decl_4 z i (z ^ j * f) = P.aux_decl_4 z (i - j) f) ∧
  (∀ i c, P.aux_decl_4 z i (algebraMap k F c) = if i = 0 then c else 0) ∧
  (∀ i f, P.aux_decl_218 i f ↔ ∀ l < i, P.aux_decl_4 z l f = 0) ∧
  (∀ i f, P.aux_decl_4 z i (X.D f / X.D z) = ((i + 1 : ℤ) : k) * P.aux_decl_4 z (i + 1) f) ∧
  (∀ f, P.aux_decl_218 0 f → P.val f = P.aux_decl_4 z 0 f) ∧
  (∀ i j f g, P.aux_decl_218 i f → P.aux_decl_218 j g → P.aux_decl_4 z (i + j) (f * g) = P.aux_decl_4 z i f * P.aux_decl_4 z j g) ∧
  (∀ (n i : ℤ) q, P.aux_decl_218 (i - n * X.K P) q ↔ P.aux_decl_218 i (q / X.D z ^ n)) ∧
  ∀ f, X.aux_sym_81 P f = P.aux_decl_4 z (-1) (f / X.D z)

def derivationDef_52 : Prop := aux_sym_9420 fun k F _ _ _ _ X =>
  (∀ (d : Derivation ℤ k k) (f : F), ∃! a : Derivation ℤ F F, AuxNs1031 d a ∧ a X.x = f) ∧
  (∀ f, AuxNs1031 (0 : Derivation ℤ k k) (aux_sym_31 X f) ∧ ∀ h, aux_sym_31 X f h = f * X.D h) ∧
  (∀ n f g q, aux_decl_27 X n (aux_sym_31 X f) (aux_decl_27 X n (aux_sym_31 X g) q) - aux_decl_27 X n (aux_sym_31 X g) (aux_decl_27 X n (aux_sym_31 X f) q) =
    aux_decl_27 X n (aux_sym_31 X (f * X.D g - g * X.D f)) q) ∧
  ∀ (d : Derivation ℤ k k) a, AuxNs1031 d a → (∀ a', AuxNs1031 d a' → a' = a + aux_sym_31 X (a' X.x - a X.x)) ∧
    ∀ (n : ℤ) z q, X.D z ≠ 0 →
      aux_decl_27 X n a q / X.D z ^ n = a (q / X.D z ^ n) + n * (X.D (a z) / X.D z) * (q / X.D z ^ n)

def derivationDef_15 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F), AuxNs1031 d a →
  (∃ D N, AuxNs1001 a D (fun P : aux_sym_9762 k F => P.aux_sym_350) N) ∧ ∀ (P : aux_sym_9762 k F) z, P.aux_sym_61 z = 1 →
    (∀ N : ℕ, P.aux_decl_218 (1 - N) (a z) → ∀ i h, P.aux_decl_218 i h → P.aux_decl_218 (i - N) (a h) ∧ ∀ n, P.aux_decl_218 (i - N) (aux_decl_27 X n a h)) ∧
    (P.aux_decl_218 0 (a z) → ∀ h, (P.aux_decl_218 0 h → P.aux_decl_218 0 (a h)) ∧
      ∀ n, P.aux_decl_218 (-(n * X.K P)) h → P.aux_decl_218 (-(n * X.K P)) (aux_decl_27 X n a h)) ∧
    (∀ z', P.aux_sym_61 z' = 1 → P.aux_decl_218 (X.K P) (a z' / X.D z' - a z / X.D z)) ∧
    ∀ n j l : ℤ, aux_decl_138 X n z P j (aux_decl_27 X n a (z ^ l * X.D z ^ n)) =
      P.aux_decl_4 z (j - l + 1) (a z) * ((l + n * (j - l + 1) : ℤ) : k)

def auxDef_10064 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ (n : ℤ) (z : aux_sym_9762 k F → F),
  (∀ P : aux_sym_9762 k F, P.aux_sym_61 (z P) = 1) → ∃ Y : aux_sym_10109 k F (aux_sym_9762 k F), (∀ P i q, Y.c P i q = aux_decl_138 X n (z P) P i q) ∧
    (∀ P i q, Y.G P i q ↔ P.aux_decl_218 (i - n * X.K P) q) ∧
    (∀ (Q : aux_sym_9762 k F) (v : aux_sym_9762 k F × ℕ →₀ k), ∃ q, ∀ y : aux_sym_9762 k F × ℕ, y.1 ≠ Q → Y.aux_sym_5331 q y = v y) ∧
    ∀ f, ∃ T : End k F, (∀ q, T q = aux_decl_27 X n (aux_sym_31 X f) q) ∧ Y.AuxNs323 n T fun P i => P.aux_decl_4 (z P) i (f * X.D (z P))

def finsetDef_216 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ f (D : Finset (aux_sym_9762 k F)) z N, D.Nonempty →
  AuxNs1001 (aux_sym_31 X f) D z N → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ, submoduleLinIndepDef k q (X.R n 0) →
    AuxNs346 X n (aux_sym_31 X f) D z N q τ → τ = (auxDef_1844 n : k) * σ

def derivationSubmoduleFinsetDef_6 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ n : ℤ,
  (2 ≤ aux_sym_2928 k F → 2 ≤ n → ∀ (P : aux_sym_9762 k F) z, P.aux_sym_61 z = 1 → ∃ e, AuxNs157 X n P z e) ∧
  ∀ (d : Derivation ℤ k k) a (D : Finset (aux_sym_9762 k F)) z N (e : aux_sym_9762 k F → ℕ → F) (r : ℕ) (q : Fin r → F),
    AuxNs1031 d a → AuxNs1001 a D z N → (∀ P ∈ D, AuxNs157 X n P (z P) (e P)) → Submodule.span k (Set.range q) = X.R n 0 →
      ∃ τ, derivationFinsetDef_7 X n a D z N e q τ

def auxDef_10553 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D D' : Finset (aux_sym_9762 k F)) z z'
  (N N' : ℕ), AuxNs1031 d a → AuxNs1001 a D z N → D ⊆ D' → N < N' → (∀ P ∈ D, z' P = z P) → (∀ P ∈ D', P.aux_sym_61 (z' P) = 1) →
    AuxNs1001 a D' z' N' ∧ ∀ n (e e' : aux_sym_9762 k F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ P ∈ D, e' P = e P) →
      (∀ P ∈ D', AuxNs157 X n P (z' P) (e' P)) → (∀ i, q i ∈ X.R n 0) → derivationFinsetDef_7 X n a D z N e q τ →
        derivationFinsetDef_7 X n a D' z' N' e' q τ

def AuxNs303 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) (u : k) a a'
  (D D' : Finset (aux_sym_9762 k F)) z z' N N', AuxNs1031 d a → AuxNs1031 (u • d) a' → AuxNs1001 a D z N → AuxNs1001 a' D' z' N' →
    Disjoint D D' → D'.Nonempty → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ τ', submoduleLinIndepDef k q (X.R n 0) →
      AuxNs346 X n a D z N q τ → AuxNs346 X n a' D' z' N' q τ' → τ' = u * τ + (auxDef_1844 n : k) * σ

def AuxNs1824 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D : Finset (aux_sym_9762 k F)) z N n
  (r : ℕ) (q : Fin r → F) (g : Matrix (Fin r) (Fin r) k) τ, AuxNs1031 d a → (∀ P ∈ D, P.aux_sym_61 (z P) = 1) →
    (∀ i, q i ∈ X.R n 0) → g.det ≠ 0 → AuxNs346 X n a D z N q τ →
      AuxNs346 X n a D z N (fun i => ∑ j, g i j • q j) (τ + d g.det / g.det)

def derivationFinsetSumDef_5 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D : Finset (aux_sym_9762 k F)) z N,
  AuxNs1031 d a → AuxNs1001 a D z N → ∀ q ∈ X.R 2 0, aux_sym_1211 X a q = ∑ P ∈ D, P.aux_decl_4 (z P) (-1) (q / X.D (z P) ^ 2 * a (z P))

def derivationLinearMapDef_10 : Prop := aux_sym_9420 fun k F _ _ _ _ X =>
  ∃ θ : Derivation ℤ k k →ₗ[k] X.R 2 0 →ₗ[k] k, ∀ d a, AuxNs1031 d a → ∀ q : X.R 2 0, aux_sym_1211 X a q = θ d q

def derivationDef_6 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (y : aux_sym_9762 k F) (c : k),
  AuxNs1031 d a → (∀ q ∈ X.R 2 0, aux_sym_1211 X a q = c * aux_decl_138 X 2 y.aux_sym_350 y 0 q) → ∃ a', AuxNs1031 d a' ∧
    y.aux_decl_218 0 (a' y.aux_sym_350 - c • y.aux_sym_350⁻¹) ∧ ∀ P : aux_sym_9762 k F, P ≠ y → P.aux_decl_218 0 (a' P.aux_sym_350)

def derivationDef_94 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ (j : AuxNs1877 k F F) (d d' : Derivation ℤ k k) a,
  (∀ c, d' (j.τ c) = j.τ (d c)) → AuxNs1031 d a → ∃ a', AuxNs1031 d' a' ∧ ∀ q ∈ X.R 2 0,
    j.σ q * X.D (j.σ X.x) ^ 2 ∈ X.R 2 0 → aux_sym_1211 X a' (j.σ q * X.D (j.σ X.x) ^ 2) = j.τ (aux_sym_1211 X a q)

def auxDef_1621 : Prop := ∀ (L : Type) [Field L] (S : AuxNs5357 L) (n : ℤ) (z : ∀ β : S.aux_sym_10325, S.K β.1),
  (∀ β : S.aux_sym_10325, β.2.aux_sym_61 (z β) = 1) → ∃ Y : aux_sym_10109 L (∀ i, S.K i) S.aux_sym_10325, (∀ β i q, Y.c β i q = auxDef_5497 S n z β i q) ∧
    (∀ β i q, Y.G β i q ↔ β.2.aux_decl_218 (i - n * (S.X β.1).K β.2) (q β.1)) ∧
    (∀ (Q : ∀ i, aux_sym_9762 L (S.K i)) (v : S.aux_sym_10325 × ℕ →₀ L), ∃ q, ∀ y : S.aux_sym_10325 × ℕ, y.1.2 ≠ Q y.1.1 → Y.aux_sym_5331 q y = v y) ∧
    ∀ f, ∃ T : End L (∀ i, S.K i), (∀ q, T q = auxDef_10302 S n f q) ∧
      Y.AuxNs323 n T fun β i => β.2.aux_decl_4 (z β) i (f β.1 * (S.X β.1).D (z β))

def finsetDef_46 : Prop := ∀ (L ι : Type) [Field L] (S : AuxNs5357 L) (n : ℤ) z (Y : aux_sym_10109 L (∀ i, S.K i) S.aux_sym_10325) (π : ι → S.aux_sym_10325)
  (D : Finset ι) (e : ι → ℕ → ∀ i, S.K i) (r : ℕ) (q : Fin r → ∀ i, S.K i), 1 ≤ n →
  (∀ β i f, Y.c β i f = auxDef_5497 S n z β i f) → (∀ β i f, Y.G β i f ↔ β.2.aux_decl_218 (i - n * (S.X β.1).K β.2) (f β.1)) →
  (∀ (Q : ∀ i, aux_sym_9762 L (S.K i)) (v : S.aux_sym_10325 × ℕ →₀ L), ∃ f, ∀ y : S.aux_sym_10325 × ℕ, y.1.2 ≠ Q y.1.1 → Y.aux_sym_5331 f y = v y) →
  finsetDef_255 S π D → (∀ x ∈ D, finsuppDef_40 S n (π x) z (e x)) → submoduleLinIndepDef L q (S.aux_sym_4509 n 0) → ∃ Γ, Y.AuxNs1830 n S.aux_decl_114 Γ π D e q

def finsetSumDef_129 : Prop := ∀ (L ι : Type) [Field L] (S : AuxNs5357 L) f (π : ι → S.aux_sym_10325) (D : Finset ι) z N, finsetDef_255 S π D →
  finsetDef_30 S f π D z N → ∃ σ : L, ∀ n ≥ (1 : ℤ), ∀ (e : ι → ℕ → ∀ i, S.K i) (r : ℕ) (q : Fin r → ∀ i, S.K i) τ,
    submoduleLinIndepDef L q (S.aux_sym_4509 n 0) → (∀ x ∈ D, finsuppDef_40 S n (π x) z (e x)) → finsetDef_237 S n f π D z N e q τ →
      2 * τ = (auxDef_1844 n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.aux_decl_114, aux_sym_10202 S f z β

def auxDef_2777 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ c, b c ≤ 1 ↔ ∃ l : L, aux_sym_7087 b c l) ∧ (∀ c (l l' : L), aux_sym_7087 b c l → aux_sym_7087 b c l' → l = l') ∧
  (∀ c c' (l l' : L), aux_sym_7087 b c l → aux_sym_7087 b c' l' → aux_sym_7087 b (c + c') (l + l') ∧ aux_sym_7087 b (c * c') (l * l')) ∧
  (∀ i c (l : L) f, aux_sym_7087 b c l → M.v i f ≤ 1 → M.v i (c • f) ≤ 1 ∧ M.red i (c • f) = l • M.red i f) ∧
  (∀ i f g (n : ℤ), M.v i f ≤ 1 → M.v i g = 1 → M.red i (f * g ^ n) = M.red i f * M.red i g ^ n) ∧
  (∀ i (κ : Type) (s : Finset κ) (f : κ → F), (∀ x ∈ s, M.v i (f x) ≤ 1) →
    M.v i (∑ x ∈ s, f x) ≤ 1 ∧ M.red i (∑ x ∈ s, f x) = ∑ x ∈ s, M.red i (f x)) ∧
  (∀ (β : S.aux_sym_10325) (n : ℤ) q, M.v β.1 (q / X.D (M.par β) ^ n) = M.aux_sym_4658 X n β.1 q ∧ (M.aux_sym_4658 X n β.1 q ≤ 1 →
    M.red β.1 (q / X.D (M.par β) ^ n) = M.aux_sym_8801 X n q β.1 / (S.X β.1).D (auxDef_12100 M β) ^ n)) ∧
  (∀ E E', M.push (E + E') = M.push E + M.push E') ∧
  (∀ x j, M.push (Finsupp.single x j) = Pi.single (M.sp x).1 (Finsupp.single (M.sp x).2 j)) ∧
  ∀ D₀ : Finset (aux_sym_9762 Ω F), ∃ D, finsetDef_255 S M.sp D ∧ Disjoint D₀ D

def auxDef_697 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => ∀ x, M.sp x ∉ S.aux_decl_114 →
  x.aux_sym_61 (aux_sym_5619 M x) = 1 ∧ X.D (aux_sym_5619 M x) = X.D (M.par (M.sp x)) ∧ M.v (M.sp x).1 (aux_sym_5619 M x) = 1 ∧
  M.red (M.sp x).1 (aux_sym_5619 M x) = auxDef_12100 M (M.sp x) ∧
  (∀ h, M.v (M.sp x).1 h ≤ 1 → (∀ y ≠ x, M.sp y = M.sp x → y.aux_decl_218 0 h) →
    ∀ i, aux_sym_7087 b (x.aux_decl_4 (aux_sym_5619 M x) i h) ((M.sp x).2.aux_decl_4 (auxDef_12100 M (M.sp x)) i (M.red (M.sp x).1 h))) ∧
  ∀ (n : ℤ) q, M.aux_sym_4658 X n (M.sp x).1 q ≤ 1 → (∀ y ≠ x, M.sp y = M.sp x → y.aux_decl_218 (-(n * X.K y)) q) →
    ∀ i, aux_sym_7087 b (aux_decl_138 X n (aux_sym_5619 M x) x i q) (auxDef_5497 S n (auxDef_12100 M) (M.sp x) i (M.aux_sym_8801 X n q))

def auxDef_13262 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (d : Derivation ℤ Ω Ω) a i, auxDef_14007 b d →
  Flat L b d → AuxNs1031 d a → M.v i (a (M.z i)) ≤ 1 →
    (∀ h, M.v i h ≤ 1 → M.red i (a h) = derivationDef_133 M a i * (S.X i).D (M.red i h)) ∧
    ∀ n q, M.aux_sym_4658 X n i q ≤ 1 → M.aux_sym_4658 X n i (aux_decl_27 X n a q) ≤ 1 ∧
      M.aux_sym_8801 X n (aux_decl_27 X n a q) i = auxDef_10302 S n (derivationDef_133 M a) (M.aux_sym_8801 X n q) i

def auxDef_14070 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a D N, Integral M b d a D N → Flat L b d →
  finsetDef_30 S (derivationDef_133 M a) M.sp D (auxDef_12100 M) N ∧
  (∀ x ∈ D, aux_sym_7087 b (x.aux_decl_4 (aux_sym_5619 M x) 1 (a (aux_sym_5619 M x))) (aux_sym_10202 S (derivationDef_133 M a) (auxDef_12100 M) (M.sp x))) ∧
  ∀ β ∈ S.aux_decl_114, ∀ c, algHomDef_222 M β c →
    aux_sym_7087 b (d c / c) (aux_sym_10202 S (derivationDef_133 M a) (auxDef_12100 M) β + aux_sym_10202 S (derivationDef_133 M a) (auxDef_12100 M) (S.aux_sym_2786 β))

def auxDef_10927 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (W : Submodule Ω F) (h s : S.ι → F),
  Module.Finite Ω W → ∃ w₀ ∈ W, ∀ w ∈ W,
    (Finset.univ.sup fun i => M.v i (h i - w₀ * s i)) ≤ Finset.univ.sup fun i => M.v i (h i - w * s i)

def auxDef_12677 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => ∀ D, finsetDef_255 S M.sp D → ∃ N₀ : ℕ, ∀ N ≥ N₀,
  ∀ f, finsetDef_30 S f M.sp D (auxDef_12100 M) N → (∀ β ∈ S.aux_decl_114, aux_sym_10202 S f (auxDef_12100 M) β + aux_sym_10202 S f (auxDef_12100 M) (S.aux_sym_2786 β) = 0) →
    ∃ w, AuxNs1001 (aux_sym_31 X w) D (aux_sym_5619 M) N ∧ (∀ i, M.v i (aux_sym_31 X w (M.z i)) ≤ 1) ∧ derivationDef_133 M (aux_sym_31 X w) = f

def auxDef_9020 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => ∀ d D, auxDef_14007 b d → finsetDef_255 S M.sp D →
  ∃ a N, Integral M b d a D N

def auxDef_8341 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => S.auxDef_3918 → ∀ n ≥ (2 : ℤ), ∀ x, M.sp x ∉ S.aux_decl_114 →
  ∃ e, AuxNs157 X n x (aux_sym_5619 M x) e ∧ (∀ j i, M.aux_sym_4658 X n i (e j) ≤ 1) ∧
    finsuppDef_40 S n (M.sp x) (auxDef_12100 M) fun j => M.aux_sym_8801 X n (e j)

def auxDef_10955 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => S.auxDef_3918 → ∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (q : Fin r → F),
  Submodule.span Ω (Set.range q) = X.R n 0 → AuxNs3290 b (aux_sym_5384 X n b) q → submoduleLinIndepDef L (fun j => M.aux_sym_8801 X n (q j)) (S.aux_sym_4509 n 0)

def auxDef_3179 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a D N, Integral M b d a D N → Flat L b d →
  ∀ n ≥ (1 : ℤ), ∀ (e : aux_sym_9762 Ω F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ j, q j ∈ X.R n 0) →
    AuxNs3290 b (aux_sym_5384 X n b) q → (∀ x ∈ D, AuxNs157 X n x (aux_sym_5619 M x) (e x) ∧ ∀ j i, M.aux_sym_4658 X n i (e x j) ≤ 1) →
    derivationFinsetDef_7 X n a D (aux_sym_5619 M) N e q τ → ∃ l, aux_sym_7087 b τ l ∧
      finsetDef_237 S n (derivationDef_133 M a) M.sp D (auxDef_12100 M) N (fun x j => M.aux_sym_8801 X n (e x j)) (fun j => M.aux_sym_8801 X n (q j)) l

def derivationSubmoduleFinsetDef_2 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => S.auxDef_3918 → ∀ d (D₀ : Finset (aux_sym_9762 Ω F))
  (ρ : S.aux_sym_10325 → L), auxDef_14007 b d → Flat L b d → (∀ β ∈ S.aux_decl_114, ∃ c, algHomDef_222 M β c ∧ aux_sym_7087 b (d c / c) (ρ β)) →
    ∃ (a : Derivation ℤ F F) (D : Finset (aux_sym_9762 Ω F)) (N : ℕ) (σ : L), AuxNs1031 d a ∧ D.Nonempty ∧ Disjoint D₀ D ∧
      AuxNs1001 a D (aux_sym_5619 M) N ∧ ∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (q : Fin r → F), Submodule.span Ω (Set.range q) = X.R n 0 →
        AuxNs3290 b (aux_sym_5384 X n b) q → ∃ τ, AuxNs346 X n a D (aux_sym_5619 M) N q τ ∧
          aux_sym_7087 b (4 * τ) ((auxDef_1844 n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.aux_decl_114, ρ β)

def auxDef_6698 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a, auxDef_14007 b d → AuxNs1031 d a → ∀ q ∈ X.R 2 0,
  b (aux_sym_1211 X a q) ≤ aux_sym_5384 X 2 b q ∧ (Flat L b d → S.aux_decl_114 = ∅ → aux_sym_5384 X 2 b q ≤ 1 → b (aux_sym_1211 X a q) < 1)

def submoduleDef_118 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ b, C.aux_sym_8606 b → ∃ (r : ℕ) (q : Fin r → F),
  Submodule.span Ω (Set.range q) = C.X.R 2 0 ∧ AuxNs3290 b.1 (C.ν 2 b) q ∧ ∀ γ i, C.ρ γ (q i) = q i

def auxDef_2562 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (τ : Ω) (φ : aux_sym_3292 L t → ℚ), (∀ b, algHomDef_189 b τ (φ b)) →
    (∀ (b : aux_sym_3292 L t) ρ, algHomDef_189 b τ ρ → ρ = φ b) ∧ AuxNs46 (fun b => (φ b : ℝ)) ∧ aux_sym_181 (fun b => (φ b : ℝ)) = 0

def AuxNs5559 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∃ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap L Ω c) = 0) ∧ ∀ b : aux_sym_3292 L t, ∃ u : Ω, auxDef_14007 b.1 (u • d) ∧
    (∀ c, c ≠ 0 → ∃ ρ : ℚ, aux_sym_6360 (b.1 c) = ρ ∧ b.1 (u * d c / c - ρ) < 1) ∧
    ∀ τ (ρ : ℚ), b.1 (u * τ - ρ) < 1 → algHomDef_189 b τ ρ

def aux_sym_5890 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ n ≥ (2 : ℤ), ∀ (r r' : ℕ) (e : Fin r → F)
  (e' : Fin r' → F), submoduleLinIndepDef Ω e (C.X.R n 0) → submoduleLinIndepDef Ω e' (C.X.R 2 0) → ∃ τ : Ω, ∀ (b : aux_sym_3292 L t) (S : AuxNs5357 L)
    (M : AuxStruct121 Ω F S), AuxNs6188 C.X b.1 M → S.auxDef_3918 → ∃ ρ : ℚ, algHomDef_189 b τ ρ ∧
      (ρ : ℝ) = 13 * aux_sym_6360 (aux_sym_10069 Ω (C.ν n b) e) - auxDef_1844 n * aux_sym_6360 (aux_sym_10069 Ω (C.ν 2 b) e') +
        (13 * (n * (n - 1) / 2 : ℝ) - auxDef_1844 n) * M.aux_sym_134

def auxDef_12770 : Prop := AuxNs2638 → algHomDef_52
def auxDef_9098 : Prop := AuxNs2638 → derivationDef_52
def auxDef_2246 : Prop := AuxNs2638 → algHomDef_52 → derivationDef_52 → derivationDef_15
def auxDef_5123 : Prop := AuxNs2638 → algHomDef_52 → derivationDef_52 → derivationDef_15 → auxDef_10064
def auxDef_8976 : Prop := AuxNs2638 → algHomDef_52 → derivationDef_52 → auxDef_11051 → auxDef_10064 → finsetDef_216
def auxDef_10250 : Prop := AuxNs2638 → algHomDef_52 → derivationDef_15 → derivationSubmoduleFinsetDef_6
def auxDef_7326 : Prop := AuxNs2638 → algHomDef_52 → derivationDef_15 → auxDef_10553
def auxDef_10767 : Prop := AuxNs2638 → algHomDef_52 → derivationDef_52 → auxDef_10553 → finsetDef_216 → AuxNs303
def AuxNs2262 : Prop := AuxNs2638 → algHomDef_52 → matrixDetDef_28 → AuxNs1824
def auxDef_6452 : Prop := AuxNs2638 → algHomDef_52 → derivationDef_15 → derivationFinsetSumDef_5
def auxDef_12284 : Prop := AuxNs2638 → algHomDef_52 → derivationDef_52 → derivationDef_15 → derivationFinsetSumDef_5 → derivationLinearMapDef_10
def auxDef_3193 : Prop := AuxNs2638 → algHomDef_52 → derivationDef_52 → derivationDef_15 → derivationFinsetSumDef_5 → derivationDef_6
def auxDef_5266 : Prop := AuxNs2638 → algHomDef_52 → derivationDef_15 → derivationFinsetSumDef_5 → derivationDef_94
def auxDef_5603 : Prop := AuxNs2638 → algHomDef_52 → derivationDef_52 → derivationFinsetSumDef_5 → derivationLinearMapDef_10 → derivationDef_6 → derivationDef_94 → auxDef_126
def auxDef_12834 : Prop := auxDef_10064 → auxDef_1621
def auxDef_11080 : Prop := AuxNs2638 → AuxNs5595 → finsetDef_46
def auxDef_13833 : Prop := AuxNs2638 → algHomDef_52 → derivationDef_52 → auxDef_11051 → auxDef_1621 → finsetDef_46 → finsetSumDef_129
def auxDef_3668 : Prop := AuxNs2638 → ValuationNormNnrealStruct → AuxNs5595 → AuxNs5246 → auxDef_2777
def auxDef_8891 : Prop := AuxNs2638 → AuxNs5595 → AuxNs5246 → algHomDef_52 → auxDef_2777 → auxDef_697
def auxDef_11362 : Prop := AuxNs2638 → AuxNs5595 → AuxNs5246 → derivationDef_52 → auxDef_2777 → auxDef_13262
def auxDef_1455 : Prop := AuxNs2638 → AuxNs5595 → algHomDef_52 → derivationDef_15 → auxDef_2777 → auxDef_697 → auxDef_13262 → auxDef_14070
def auxDef_754 : Prop := ValuationNormNnrealStruct → auxDef_10927
def auxDef_3229 : Prop := AuxNs2638 → AuxNs5595 → AuxNs5246 → finrankSumDef_3 → algHomDef_52 → derivationDef_52 → derivationDef_15 → auxDef_2777 →
  auxDef_697 → auxDef_12677
def auxDef_11923 : Prop := AuxNs2638 → algHomDef_52 → derivationDef_52 → derivationDef_15 → auxDef_2777 → auxDef_697 → auxDef_14070 → auxDef_10927 → auxDef_12677 →
  auxDef_9020
def auxDef_3845 : Prop := AuxNs2638 → AuxNs5595 → AuxNs5246 → finrankSumDef_3 → algHomDef_52 → auxDef_2777 → auxDef_697 → auxDef_8341
def auxDef_5940 : Prop := AuxNs5595 → AuxNs5246 → auxDef_2777 → auxDef_10955
def auxDef_13729 : Prop := AuxNs2638 → AuxNs5246 → algHomDef_52 → derivationDef_15 → auxDef_2777 → auxDef_697 → auxDef_13262 → auxDef_14070 → auxDef_3179
def auxDef_8035 : Prop := derivationSubmoduleFinsetDef_6 → finsetSumDef_129 → auxDef_2777 → auxDef_14070 → auxDef_9020 → auxDef_8341 → auxDef_10955 → auxDef_3179 →
  derivationSubmoduleFinsetDef_2
def auxDef_5650 : Prop := AuxNs2638 → AuxNs5595 → AuxNs5246 → algHomDef_52 → derivationDef_15 → derivationFinsetSumDef_5 → derivationLinearMapDef_10 → auxDef_2777 → auxDef_697 →
  auxDef_13262 → auxDef_14070 → auxDef_9020 → auxDef_6698
def auxDef_5518 : Prop := AuxNs2638 → ValuationNormNnrealStruct → AuxNs5595 → AuxNs5246 → submoduleLinIndepDef_2 → submoduleDef_118
def auxDef_8865 : Prop := AuxNs2638 → ValuationNormNnrealStruct → AuxNs6662
def auxDef_12877 : Prop := ValuationNormNnrealStruct → auxDef_4424 → auxDef_126 → AuxNs6662 → auxDef_6698 → submoduleDef_118 → auxDef_10442
def auxDef_11324 : Prop := AuxNs2638 → ValuationNormNnrealStruct → auxDef_2562
def auxDef_5102 : Prop := AuxNs2638 → AuxNs6662 → AuxNs5559
def auxDef_4096 : Prop := AuxNs2638 → ValuationNormNnrealStruct → AuxNs5595 → submoduleLinIndepDef_2 → derivationDef_52 → derivationDef_15 → derivationSubmoduleFinsetDef_6 → AuxNs303 →
  AuxNs1824 → derivationSubmoduleFinsetDef_2 → AuxNs5559 → aux_sym_5890
def auxDef_12616 : Prop := ValuationNormNnrealStruct → auxDef_483 → submoduleLinIndepDef_2 → auxDef_2562 → aux_sym_5890 → auxDef_13941

end aux_sym_5167.AuxNs6291.AuxNs253
