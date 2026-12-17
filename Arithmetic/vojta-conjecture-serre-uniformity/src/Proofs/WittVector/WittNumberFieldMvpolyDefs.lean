import Proofs.WittVector.WittDerivationMvpoly6
import Proofs.WittVector.WittNumberFieldPlace4
import Proofs.Polynomial.PolyFinrankLinearMapDefs

noncomputable section
namespace aux_sym_5167.AuxNs4750
open NumberField Polynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 IsDedekindDomain
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open D (aux_decl_560 aux_decl_983 aux_sym_825)

section
variable {R : Type} [CommRing R]
structure AuxNs38 (a N : ℕ) (G : R[X][X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  wt : ∀ i, (G.coeff i).natDegree ≤ a * (N - i)
def aux_sym_2804 (G H : R[X][X]) : R[X] := Algebra.norm R[X] (AdjoinRoot.mk G H)
def mvpolyPolySumDef_9 (a N : ℕ) (G : R[X][X]) : MvPolynomial (Fin 3) R :=
  G.sum fun i c => c.sum fun j k => MvPolynomial.C k * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i *
    MvPolynomial.X 2 ^ (2 * N * (a * N - a * i - j))
def aux_sym_7793 (a N : ℕ) (G : R[X][X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![MvPolynomial.rename ![(0 : Fin 5), 1, 2] (mvpolyPolySumDef_9 a N G),
    MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]
end

structure AuxStruct29 {K : Type} [Field K] (a N l : ℕ) (G : K[X][X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  shape : AuxNs38 a N G
  ne : aux_sym_2804 G (derivative G) ≠ 0
  R : ∀ h : K[X], h ∣ aux_sym_2804 G (derivative G) → h ∣ aux_sym_2804 G ((l : K[X][X]) * derivative G - D.aux_decl_179 G) →
    h.natDegree + N < (aux_sym_2804 G (derivative G)).natDegree

def aux_sym_4230 (a N : ℕ) : ℕ := 16 * a * N ^ 2
def aux_decl_457 (a N : ℕ) : ℕ := aux_sym_4230 a N * (a * N * (N - 1) + a + 2) + 2 * a * (N - 1)
def aux_sym_2217 (a N : ℕ) : ℕ := aux_sym_4230 a N * (a * N * (N - 1)) + aux_decl_457 a N
def aux_sym_1615 (a N : ℕ) : ℕ := 300 * a ^ 2 * N ^ 5
def wt (a N : ℕ) : Fin 5 → ℝ := ![1, a, 1 / (2 * N), 1, 1]

def wittMvpolySubmoduleDef (a N p : ℕ) [Fact p.Prime] (G : (WittVector p (aux_sym_7932 p))[X][X]) (m0 : WittVector p (aux_sym_7932 p))
    (ζ : Fin 5 → WittVector p (aux_sym_7932 p)) : Prop :=
  ∃ P : AuxStruct4 (aux_sym_7932 p) aux_decl_560, P ∈ submoduleDef_45 p aux_decl_560 (aux_sym_7932 p) 1 (aux_sym_1615 a N) ∧ P ∈ submoduleDef_45 p aux_decl_560 (aux_sym_7932 p) (wt a N) (aux_sym_2217 a N) ∧
    P ∈ (Submodule.span (aux_sym_7932 p) {aux_sym_2528 p aux_decl_560 (aux_sym_7932 p) (MvPolynomial.X 0) ^ (aux_sym_2217 a N + 1)} ⊔
        aux_sym_8787 p (aux_sym_7932 p) 2 (aux_sym_1615 a N)
          (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_3790 p aux_decl_560 (aux_sym_7932 p)) (aux_sym_7793 a N G m0 q))) *
      submoduleDef_45 p aux_decl_560 (aux_sym_7932 p) 1 (aux_sym_1615 a N) ∧
    ev (aux_sym_7932 p) aux_decl_560 ζ P ≠ 0

structure aux_sym_8606 (a N l p : ℕ) [Fact p.Prime] (G : (WittVector p (aux_sym_7932 p))[X][X]) (m0 : WittVector p (aux_sym_7932 p))
    (ζ : Fin 5 → WittVector p (aux_sym_7932 p)) : Prop where
  shape : AuxNs38 a N G
  data : AuxStruct29 a N l (G.map (mapRingHom aux_decl_983))
  aux_sym_4779 : Irreducible (G.map (mapRingHom (aux_decl_983 (p := p) (K := aux_sym_7932 p))))
  aux_sym_8326 : (aux_sym_2804 (G.map (mapRingHom aux_decl_983)) (derivative (G.map (mapRingHom aux_decl_983)))).eval
    (aux_decl_983 (ζ 0) / aux_decl_983 (ζ 2) ^ (2 * N)) ≠ 0
  x0 : aux_decl_983 (ζ 0) ≠ 0
  aux_sym_6643 : aux_decl_983 (ζ 2) ≠ 0
  m0' : aux_decl_983 m0 ≠ 0
  rel : ∀ q, MvPolynomial.eval ζ (aux_sym_7793 a N G m0 q) = 0

def wittPrimeDef_9 : Prop := ∀ (a N l p : ℕ) [Fact p.Prime], aux_sym_1615 a N < p →
  ∀ (G : (WittVector p (aux_sym_7932 p))[X][X]) (m0 : WittVector p (aux_sym_7932 p)) (ζ : Fin 5 → WittVector p (aux_sym_7932 p)),
    aux_sym_8606 a N l p G m0 ζ → wittMvpolySubmoduleDef a N p G m0 ζ

def auxDef_168 {F : Type} [Field F] [NumberField F] (G : F[X][X]) : ℝ := ∑ i ∈ G.support, D.auxDef_24 (G.coeff i)

def AuxNs166 : Prop := ∀ (a N l d : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X])
  (S : Finset (HeightOneSpectrum (𝓞 F))) (s t : F), Module.finrank ℚ F = d → AuxStruct29 a N l G →
    Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → D.aux_sym_7609 G t s = 0 →
    (∀ v ∉ S, v.valuation F t ≤ 1) →
    aux_sym_4157.ht t ≤ (30 * a * N ^ 2 * d : ℝ) ^ (17 * 10 ^ 7 * d) *
        (1 + auxDef_168 G + Real.log (l + 1) + Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) +
      (30 * a * N ^ 2 * d : ℝ) ^ (31 * 10 ^ 14 * d)
def auxDef_10415 : Prop := wittPrimeDef_9 → AuxNs166

end aux_sym_5167.AuxNs4750
