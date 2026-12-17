import Proofs.Polynomial.PolyFinrankLinearMap

noncomputable section
namespace aux_sym_5167.D
open Polynomial

abbrev aux_sym_1455 (K : Type) [CommRing K] := MvPolynomial (Fin 3 × Fin 2) K
def aux_sym_10939 (p : ℕ) (K : Type) [CommRing K] : Fin 3 → WittVector p (aux_sym_1455 K) := fun j =>
  WittVector.mk p fun i => if i = 0 then MvPolynomial.X (j, 0) else if i = 1 then MvPolynomial.X (j, 1) else 0
def mvpolyAlgHomDef_11 (K : Type) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] aux_sym_1455 K := MvPolynomial.rename fun j => (j, 0)
def aux_sym_9490 (a : ℕ) : Fin 3 → ℕ := ![1, a, 1]
def aux_sym_2875 (a p : ℕ) : Fin 3 × Fin 2 → ℕ := fun v => (if v.2 = 0 then 1 else p) * aux_sym_9490 a v.1
def mvpolyEvalDef_53 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 3) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom (MvPolynomial.X 1)

section
variable {K : Type} [Field K]
def mvpolyPolyAevalDef_23 (Δ : AuxStruct153 K) : K[X] := MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])] Δ
def aux_sym_3706 (G : (AuxStruct153 K)[X]) : K[X][X] := G.map (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom
def mvpolyPolyAevalDef_21 (C0 : MvPolynomial (Fin 3) K) : K[X][X] :=
  MvPolynomial.aeval ![(1 : K[X][X]), (Polynomial.X : K[X][X]), Polynomial.C (Polynomial.X : K[X])] C0
def mvpolyPolySumDef_6 (a e : ℕ) (u : K[X][X]) : aux_sym_1455 K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : aux_sym_1455 K) * MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (e - j - a * i) *
    MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ j * MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i
def AuxNs475 (p : ℕ) : aux_sym_1455 K := MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (2, 1) - MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (0, 1)
def mvpolyDef_297 (p a : ℕ) : aux_sym_1455 K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (1, 1) - (a : aux_sym_1455 K) * MvPolynomial.X (1, 0) ^ p * MvPolynomial.X (0, 1)
def aux_sym_3382 (p a N : ℕ) (q qs aux_sym_626 : K[X][X]) : aux_sym_1455 K :=
  mvpolyPolySumDef_6 a (aux_sym_6867 p a N) q + mvpolyPolySumDef_6 a (aux_sym_6867 p a N - (a + 1) * p) qs * mvpolyDef_297 p a + mvpolyPolySumDef_6 a (aux_sym_6867 p a N - 2 * p) aux_sym_626 * AuxNs475 p
end

def aux_decl_188 {B : Type} [CommRing B] (aux_sym_1652 : B → B) (g u : B) : ℕ → B
  | 0 => u
  | 1 => aux_sym_1652 u
  | j + 2 => g * aux_sym_1652 (aux_decl_188 aux_sym_1652 g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (aux_sym_1652 g * aux_decl_188 aux_sym_1652 g u (j + 1))
def proj (p : ℕ) {K B : Type} [Field K] [CommRing B] [Algebra K B] (aux_sym_1652 : Derivation K B B) (g aux_sym_6643 u : B) : B :=
  g ^ (2 * p) * u + ∑ j ∈ Finset.Ico 1 p,
    (-aux_sym_6643) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * aux_decl_188 aux_sym_1652 g u j
def derivationMvpolyDef_4 (p : ℕ) (K : Type) [CommRing K] : Derivation K (aux_sym_1455 K) (aux_sym_1455 K) :=
  (MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) : Derivation K (aux_sym_1455 K) (aux_sym_1455 K)) -
    (MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) : aux_sym_1455 K) ^ (p - 1) •
      (MvPolynomial.pderiv ((1 : Fin 3), (1 : Fin 2)) : Derivation K (aux_sym_1455 K) (aux_sym_1455 K))

def wittMvpolyPrimeDef_51 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a e : ℕ)
  (f : MvPolynomial (Fin 3) (WittVector p K)), f.IsWeightedHomogeneous (aux_sym_9490 a) e →
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (aux_sym_9490 a) (p * e) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_10939 p K) f).coeff 0 = mvpolyAlgHomDef_11 K (MvPolynomial.map aux_decl_983 f) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_10939 p K) f).coeff 1 =
      ∑ j, mvpolyAlgHomDef_11 K (MvPolynomial.pderiv j (MvPolynomial.map aux_decl_983 f) ^ p) * MvPolynomial.X (j, 1) + mvpolyAlgHomDef_11 K C0 ∧
    ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map aux_decl_983 f) ^ p * MvPolynomial.X j ^ (p - 1) -
      MvPolynomial.map aux_decl_983 f ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map aux_decl_983 f)

structure Lift (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ) (aux_sym_5668 : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (C0 : MvPolynomial (Fin 3) K) : Prop where
  form : AuxNs6769 a N aux_sym_5668
  data : ∃ (α β : K) (lam : AuxStruct153 K), MvpolyStruct3 a N (aux_sym_5668.map (MvPolynomial.map aux_decl_983)) α β lam
  aux_sym_7647 : MvPolynomial.eval ![0, 1] (aux_sym_81 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)) (derivative (aux_sym_5668.map (MvPolynomial.map aux_decl_983)))) ≠ 0
  hom : C0.IsWeightedHomogeneous (aux_sym_9490 a) (p * (a * N))
  aux_sym_3055 : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_10939 p K) (mvpolyEvalDef_53 aux_sym_5668)).coeff 1 =
      ∑ j, mvpolyAlgHomDef_11 K (MvPolynomial.pderiv j (MvPolynomial.map aux_decl_983 (mvpolyEvalDef_53 aux_sym_5668)) ^ p) * MvPolynomial.X (j, 1) + mvpolyAlgHomDef_11 K C0
  aux_sym_9486 : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map aux_decl_983 (mvpolyEvalDef_53 aux_sym_5668)) ^ p *
      MvPolynomial.X j ^ (p - 1) - MvPolynomial.map aux_decl_983 (mvpolyEvalDef_53 aux_sym_5668) ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map aux_decl_983 (mvpolyEvalDef_53 aux_sym_5668))

def wittMvpolyPolyDef : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (a N : ℕ)
  (aux_sym_5668 : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K), Lift p K a N aux_sym_5668 C0 →
  ∃ b : K[X][X], AuxNs838 p a N (aux_sym_3706 (aux_sym_5668.map (MvPolynomial.map aux_decl_983))) b (mvpolyPolyAevalDef_21 C0)
    (mvpolyPolyAevalDef_23 (aux_sym_81 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)) (derivative (aux_sym_5668.map (MvPolynomial.map aux_decl_983)))))

def wittMvpolyPolyDef_9 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (a N : ℕ)
  (aux_sym_5668 : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) (b : K[X][X]),
  Lift p K a N aux_sym_5668 C0 → 12 * a * N ^ 2 < p →
  AuxNs838 p a N (aux_sym_3706 (aux_sym_5668.map (MvPolynomial.map aux_decl_983))) b (mvpolyPolyAevalDef_21 C0)
    (mvpolyPolyAevalDef_23 (aux_sym_81 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)) (derivative (aux_sym_5668.map (MvPolynomial.map aux_decl_983))))) →
  ∀ q qs aux_sym_626 R R' : K[X][X],
    aux_sym_96 p (aux_sym_3706 (aux_sym_5668.map (MvPolynomial.map aux_decl_983))) b (mvpolyPolyAevalDef_21 C0)
      (mvpolyPolyAevalDef_23 (aux_sym_81 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)) (derivative (aux_sym_5668.map (MvPolynomial.map aux_decl_983))))) q qs aux_sym_626 R R' →
    aux_sym_10453 p a N (aux_sym_5336 p N : ℤ) R R' → aux_sym_7418 a (aux_sym_6867 p a N : ℕ) q → aux_sym_7418 a ((aux_sym_6867 p a N : ℤ) - (a + 1) * p) qs →
    aux_sym_7418 a ((aux_sym_6867 p a N : ℤ) - 2 * p) aux_sym_626 →
    (aux_sym_3382 p a N q qs aux_sym_626).IsWeightedHomogeneous (aux_sym_2875 a p) (aux_sym_6867 p a N) ∧
    mvpolyAlgHomDef_11 K (MvPolynomial.rename ![(0 : Fin 3), 2]
            (aux_sym_81 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)) (derivative (aux_sym_5668.map (MvPolynomial.map aux_decl_983))))) ^ p * aux_sym_3382 p a N q qs aux_sym_626 ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (aux_sym_6867 p a N + aux_sym_5336 p N), mvpolyAlgHomDef_11 K (mvpolyEvalDef_53 (aux_sym_5668.map (MvPolynomial.map aux_decl_983))),
        (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_10939 p K) (mvpolyEvalDef_53 aux_sym_5668)).coeff 1} ∧
    ∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ (mvpolyAlgHomDef_11 K (mvpolyEvalDef_53 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)))) = 0 →
      MvPolynomial.eval ξ ((MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_10939 p K) (mvpolyEvalDef_53 aux_sym_5668)).coeff 1) = 0 →
      ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (aux_sym_81 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)) (derivative (aux_sym_5668.map (MvPolynomial.map aux_decl_983)))) ≠ 0 →
      aux_sym_7609 R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        aux_sym_7609 R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) * (MvPolynomial.eval ξ (AuxNs475 p) / ξ (0, 0) ^ (2 * p)) ≠ 0 →
      MvPolynomial.eval ξ (aux_sym_3382 p a N q qs aux_sym_626) ≠ 0

def AuxNs4425 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (B : Type) [CommRing B] [IsDomain B]
  [Algebra K B] (aux_sym_1652 : Derivation K B B) (g aux_sym_6643 aux_sym_3055 : B), g ≠ 0 → aux_sym_1652 aux_sym_6643 = g → aux_sym_1652 aux_sym_3055 = -(aux_sym_6643 ^ (p - 1) * g) →
  (∀ c u : B, aux_sym_1652 c = 0 → proj p aux_sym_1652 g aux_sym_6643 (c * u) = c * proj p aux_sym_1652 g aux_sym_6643 u) ∧
  (∀ u v : B, proj p aux_sym_1652 g aux_sym_6643 (u + v) = proj p aux_sym_1652 g aux_sym_6643 u + proj p aux_sym_1652 g aux_sym_6643 v) ∧
  (∀ u : B, proj p aux_sym_1652 g aux_sym_6643 u - g ^ (2 * p) * u ∈ Ideal.span {aux_sym_6643}) ∧
  (∀ E : B, proj p aux_sym_1652 g aux_sym_6643 (aux_sym_6643 * E) ∈ Ideal.span {aux_sym_6643 ^ p, aux_sym_3055} ∧ proj p aux_sym_1652 g aux_sym_6643 (aux_sym_3055 * E) ∈ Ideal.span {aux_sym_6643 ^ p, aux_sym_3055})

def primeDef_111 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a : ℕ) (eg e : ℤ) (g aux_sym_6643 u : aux_sym_1455 K),
  g.IsWeightedHomogeneous (fun v => (aux_sym_2875 a p v : ℤ)) eg → aux_sym_6643.IsWeightedHomogeneous (fun v => (aux_sym_2875 a p v : ℤ)) (eg + a) →
  u.IsWeightedHomogeneous (fun v => (aux_sym_2875 a p v : ℤ)) e →
  (proj p (derivationMvpolyDef_4 p K) g aux_sym_6643 u).IsWeightedHomogeneous (fun v => (aux_sym_2875 a p v : ℤ)) (e + 2 * p * eg)

def mvpolyIdealSumDef : Prop := ∀ (K : Type) [Field K] {σ ι : Type} [Fintype ι] (w : σ → ℕ) (g : ι → MvPolynomial σ K) (eg : ι → ℕ)
  (P : MvPolynomial σ K) (e : ℕ), (∀ i, (g i).IsWeightedHomogeneous w (eg i)) → P.IsWeightedHomogeneous w e →
  P ∈ Ideal.span (Set.range g) →
  ∃ c : ι → MvPolynomial σ K, P = ∑ i, c i * g i ∧ ∀ i, (c i).IsWeightedHomogeneous w (e - eg i) ∧ (e < eg i → c i = 0)

def mvpolyEvalDef_10 : Prop := ∀ (K : Type) [Field K] (Δ : MvPolynomial (Fin 2) K) (δ T n L : ℕ), Δ.IsHomogeneous δ →
  MvPolynomial.eval ![0, 1] Δ ≠ 0 → T * δ + n ≤ L → ∀ F : MvPolynomial (Fin 2) K, F.IsHomogeneous L →
  ∃ A B : MvPolynomial (Fin 2) K, F = A * Δ ^ T + B * MvPolynomial.X 0 ^ (n + 1) ∧
    A.IsHomogeneous (L - T * δ) ∧ B.IsHomogeneous (L - (n + 1))

def auxDef_5593 : Prop := auxDef_5949 → polyCoeffDef_57 → AuxNs506 → polyPrimeDef → polyPrimeDef_8 → polyPrimeDef_11 → polyPrimeEvalDef_2 → polyPrimeDef_2 → wittMvpolyPrimeDef_51 → wittMvpolyPolyDef → wittMvpolyPolyDef_9 → AuxNs4425 → primeDef_111 → mvpolyIdealSumDef → mvpolyEvalDef_10 → wittPrimeDef_9

theorem aux_lem_28223 (h0 : auxDef_5949) (h_step_51736 : polyCoeffDef_57) (h1 : AuxNs506) (h2 : polyPrimeDef) (h3 : polyPrimeDef_8) (h4 : polyPrimeDef_11) (h5 : polyPrimeEvalDef_2) (aux_sym_10106 : polyPrimeDef_2) (h7 : wittMvpolyPrimeDef_51)
    (h_step_21241 : wittMvpolyPolyDef) (h_step_256 : wittMvpolyPolyDef_9) (h_step_42554 : AuxNs4425) (h_step_46785 : primeDef_111) (h_step_11541 : mvpolyIdealSumDef) (h_step_41542 : mvpolyEvalDef_10) (h12 : auxDef_5593) : wittPrimeDef_9 :=
  h12 h0 h_step_51736 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_46785 h_step_11541 h_step_41542

end aux_sym_5167.D
