import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409




namespace AuxNs209

open MvPolynomial

theorem aux_decl_49 {A B M ι : Type} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M]
    [Module A M] [Module B M] [IsScalarTower A B M] [Fintype ι] [DecidableEq ι]
    (d : Derivation A B M) (x : ι → B) (p : MvPolynomial ι A) :
    d (aeval x p) = ∑ j, aeval x (pderiv j p) • d (x j) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, smul_eq_mul, map_add,
      add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
    simp [Pi.single_apply]

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}
  (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n))

def aux_decl_68 (q : MvPolynomial (Fin (n + 1)) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) B :=
  (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) q P.relation i)).map (aeval P.val)

theorem det_aeval_eq_of_mvpoly_lem (q : MvPolynomial (Fin (n + 1)) A) :
    aeval P.val (jacobianWith_2 P.relation q) = (aux_decl_68 P q).det := by
  rw [jacobianWith_2]
  exact RingHom.map_det (aeval (R := A) P.val).toRingHom _

theorem aux_lem_416 (p q : MvPolynomial (Fin (n + 1)) A) (v : Fin (n + 1) → B) :
    (aux_decl_68 P p).updateRow 0 v = (aux_decl_68 P q).updateRow 0 v := by
  ext i j
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [Matrix.updateRow_apply, aux_decl_68]

theorem aux_decl_76 (p q : MvPolynomial (Fin (n + 1)) A) (k : Fin (n + 1)) :
    (aux_decl_68 P p).adjugate k 0 = (aux_decl_68 P q).adjugate k 0 := by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply, aux_lem_416]

variable {M : Type} [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]

theorem row (d : Derivation A B M) (p : MvPolynomial (Fin (n + 1)) A) (i : Fin (n + 1)) :
    ∑ k, aux_decl_68 P p i k • d (P.val k) = if i = 0 then d (aeval P.val p) else 0 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [aux_decl_68, Matrix.map_apply, Matrix.of_apply, Fin.cons_zero, ite_true]
    rw [aux_decl_49]
  · simp only [aux_decl_68, Matrix.map_apply, Matrix.of_apply, Fin.cons_succ, Fin.succ_ne_zero,
      ite_false]
    rw [← aux_decl_49, P.aeval_val_relation, map_zero]

theorem aux_sym_110 (d : Derivation A B M) (p : MvPolynomial (Fin (n + 1)) A) (j : Fin (n + 1)) :
    (aux_decl_68 P p).det • d (P.val j) = (aux_decl_68 P p).adjugate j 0 • d (aeval P.val p) := by
  have h : ∀ k, ((aux_decl_68 P p).adjugate * aux_decl_68 P p) j k = ((aux_decl_68 P p).det • (1 : Matrix _ _ B)) j k := by
    intro k
    rw [Matrix.adjugate_mul]
  calc (aux_decl_68 P p).det • d (P.val j)
      = ∑ k, ((aux_decl_68 P p).det • (1 : Matrix _ _ B)) j k • d (P.val k) := by
        simp [Matrix.one_apply]
    _ = ∑ k, ∑ i, ((aux_decl_68 P p).adjugate j i * aux_decl_68 P p i k) • d (P.val k) := by
        simp only [← h, Matrix.mul_apply, Finset.sum_smul]
    _ = ∑ i, (aux_decl_68 P p).adjugate j i • ∑ k, aux_decl_68 P p i k • d (P.val k) := by
        rw [Finset.sum_comm]
        simp [Finset.smul_sum, mul_smul]
    _ = _ := by simp [row]

end AuxNs209

theorem aux_lem_2147 : auxDef_11076 := by
  intro _ A B _ _ _ δ ⟨n, P, hP⟩ M _ _ _ _ d u f
  classical
  obtain ⟨p, rfl⟩ := P.aeval_val_surjective u
  obtain ⟨q, rfl⟩ := P.aeval_val_surjective f
  rw [hP, hP, AuxNs209.det_aeval_eq_of_mvpoly_lem, AuxNs209.det_aeval_eq_of_mvpoly_lem, AuxNs209.aux_decl_49 d P.val q, Finset.smul_sum,
    Matrix.det_eq_sum_mul_adjugate_row (AuxNs209.aux_decl_68 P q) 0, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm, AuxNs209.aux_sym_110, AuxNs209.aux_decl_76 P q p, ← mul_smul]
  simp [AuxNs209.aux_decl_68]

end aux_sym_5167.AuxNs2369.AuxNs409
