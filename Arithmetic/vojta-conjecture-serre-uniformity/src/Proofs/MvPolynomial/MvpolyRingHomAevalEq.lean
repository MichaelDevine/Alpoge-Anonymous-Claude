import Proofs.NumberField.NumberFieldPlaceMvpoly54

noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial

namespace AuxNs4181

variable {R : Type} [CommRing R]

lemma aux_eq_lem_3212 (j : R) : aux_sym_4519 j (X 0) = X 0 - C j * X 1 := by
  simp [aux_sym_4519]

lemma aux_eq_lem_5879 (j : R) : aux_sym_4519 j (X 1) = X 1 := by
  simp [aux_sym_4519]

lemma aux_eq_lem_11518 (j a : R) : aux_sym_4519 j (C a) = C a := by
  simp [aux_sym_4519, algebraMap_eq]

lemma of_mvpoly_lem_217 (j : R) (p q : MvPolynomial (Fin 2) R) : aux_sym_4519 j (p + q) = aux_sym_4519 j p + aux_sym_4519 j q := by
  simp [aux_sym_4519]

lemma aux_lem_30641 (j : R) (p q : MvPolynomial (Fin 2) R) : aux_sym_4519 j (p * q) = aux_sym_4519 j p * aux_sym_4519 j q := by
  simp [aux_sym_4519]

lemma aux_sym_4309 (v : Fin 2 → R) (g : Fin 2 → MvPolynomial (Fin 2) R) (φ : MvPolynomial (Fin 2) R) :
    eval v (aeval g φ) = eval (fun i => eval v (g i)) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

lemma eq_of_mvpoly_lem_212 (j : R) (G : MvPolynomial (Fin 2) R) (x y : R) :
    auxDef_426 (aux_sym_4519 j G) (x + j * y) y = auxDef_426 G x y := by
  unfold auxDef_426 aux_sym_4519
  rw [aux_sym_4309]
  congr 2
  funext i
  fin_cases i <;> simp

lemma eq_of_mvpoly_lem_203 (j : R) (G : MvPolynomial (Fin 2) R) :
    auxDef_426 (aux_sym_4519 j G) 0 1 = auxDef_426 G (-j) 1 := by
  have h := eq_of_mvpoly_lem_212 j G (-j) 1
  simpa using h

lemma aux_lem_25077 (j : R) (G : MvPolynomial (Fin 2) R) (q : ℕ) (hG : G.IsHomogeneous q) :
    (aux_sym_4519 j G).IsHomogeneous q := by
  have h := hG.aeval (![X 0 - C j * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) R) (n := 1) (fun i => by
    fin_cases i
    · simpa using (isHomogeneous_X R 0).sub ((isHomogeneous_C_mul_X j 1))
    · simpa using isHomogeneous_X R 1)
  rw [one_mul] at h
  unfold aux_sym_4519
  exact h

lemma aux_eq_lem_16519 {S : Type} [CommRing S] (f : R →+* S) (j : R) (G : MvPolynomial (Fin 2) R) :
    map f (aux_sym_4519 j G) = aux_sym_4519 (f j) (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [aux_eq_lem_11518]
  | add p q hp hq => simp [of_mvpoly_lem_217, hp, hq]
  | mul_X p n hp =>
    rw [aux_lem_30641, map_mul, hp, map_mul, aux_lem_30641, map_X]
    fin_cases n <;> simp [aux_eq_lem_3212, aux_eq_lem_5879]

lemma aux_eq_lem_12159 (j : R) : aux_sym_4519 (-j) (aux_sym_4519 j (X 0)) = X 0 := by
  rw [aux_eq_lem_3212]
  simp [aux_sym_4519, algebraMap_eq]

lemma aux_eq_lem_6554 (j : R) (G : MvPolynomial (Fin 2) R) : aux_sym_4519 (-j) (aux_sym_4519 j G) = G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [aux_eq_lem_11518]
  | add p q hp hq => simp [of_mvpoly_lem_217, hp, hq]
  | mul_X p n hp =>
    rw [aux_lem_30641, aux_lem_30641, hp]
    fin_cases n
    · show p * aux_sym_4519 (-j) (aux_sym_4519 j (X 0)) = p * X 0
      rw [aux_eq_lem_12159]
    · simp [aux_eq_lem_5879]

end AuxNs4181

open AuxNs4181 in
theorem aux_lem_23338 : aux_sym_5167.AuxNs477.AuxNs4181 := by
  intro R _ j G
  exact ⟨aux_lem_25077 j G, eq_of_mvpoly_lem_212 j G, eq_of_mvpoly_lem_203 j G,
    fun S _ f => aux_eq_lem_16519 f j G, aux_eq_lem_6554 j G⟩

end aux_sym_5167.AuxNs477
