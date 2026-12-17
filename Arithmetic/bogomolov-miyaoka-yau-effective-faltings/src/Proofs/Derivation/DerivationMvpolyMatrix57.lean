import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



namespace AuxNs3034

open MvPolynomial

section
variable {A B k : Type} [CommRing A] [CommRing B] [Field k] [Algebra A B] [Algebra A k]
  [Algebra B k] [IsScalarTower A B k] {n : ℕ}
  (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n))

def aux_sym_42 : MvPolynomial (Fin (n + 1)) A →ₐ[A] k :=
  (IsScalarTower.toAlgHom A B k).comp (aeval P.val)

lemma aux_eq_lem_5229 (p : MvPolynomial (Fin (n + 1)) A) :
    aux_sym_42 P p = algebraMap B k (aeval P.val p) := rfl

def aux_sym_6637 (z : Fin (n + 1) → k) : MvPolynomial (Fin (n + 1)) A →ₗ[A] k :=
  ∑ j, z j • ((aux_sym_42 (k := k) P).toLinearMap ∘ₗ (pderiv (R := A) j).toLinearMap)

lemma aux_eq_lem_10128 (z : Fin (n + 1) → k) (p : MvPolynomial (Fin (n + 1)) A) :
    aux_sym_6637 P z p = ∑ j, z j * aux_sym_42 P (pderiv j p) := by
  simp [aux_sym_6637, smul_eq_mul]

lemma aux_eq_lem_16646 (z : Fin (n + 1) → k) (p q : MvPolynomial (Fin (n + 1)) A) :
    aux_sym_6637 P z (p * q) = aux_sym_42 P p * aux_sym_6637 P z q + aux_sym_42 P q * aux_sym_6637 P z p := by
  simp only [aux_eq_lem_10128, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma aux_eq_zero_lem_1460 (a : Fin n) : aux_sym_42 (k := k) P (P.relation a) = 0 := by
  simp [aux_eq_lem_5229]

lemma eq_zero_of_mvpoly_aeval_lem_7 {z : Fin (n + 1) → k} (hz : ∀ a, aux_sym_6637 P z (P.relation a) = 0)
    (p : MvPolynomial (Fin (n + 1)) A) (hp : aeval P.val p = 0) : aux_sym_6637 P z p = 0 := by
  have hmem : p ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val]
    exact hp
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  simp [map_sum, aux_eq_lem_16646, hz, aux_eq_zero_lem_1460]

lemma eq_of_mvpoly_aeval_lem_3 {z : Fin (n + 1) → k} (hz : ∀ a, aux_sym_6637 P z (P.relation a) = 0)
    {p q : MvPolynomial (Fin (n + 1)) A} (h : aeval P.val p = aeval P.val q) :
    aux_sym_6637 P z p = aux_sym_6637 P z q := by
  have := eq_zero_of_mvpoly_aeval_lem_7 P hz (p - q) (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at this

def aux_sym_1508 (z : Fin (n + 1) → k) (hz : ∀ a, aux_sym_6637 P z (P.relation a) = 0) :
    Derivation A B k where
  toFun b := aux_sym_6637 P z (P.σ b)
  map_add' b c := by
    rw [← map_add]
    exact eq_of_mvpoly_aeval_lem_3 P hz (by simp)
  map_smul' a b := by
    rw [RingHom.id_apply, ← map_smul]
    exact eq_of_mvpoly_aeval_lem_3 P hz (by simp [map_smul])
  map_one_eq_zero' := by
    change aux_sym_6637 P z (P.σ 1) = 0
    rw [eq_of_mvpoly_aeval_lem_3 P hz (q := 1) (by simp)]
    simp [aux_eq_lem_10128]
  leibniz' a b := by
    change aux_sym_6637 P z (P.σ (a * b)) = a • aux_sym_6637 P z (P.σ b) + b • aux_sym_6637 P z (P.σ a)
    rw [eq_of_mvpoly_aeval_lem_3 P hz (q := P.σ a * P.σ b) (by simp), aux_eq_lem_16646]
    simp [aux_eq_lem_5229, Algebra.smul_def]

lemma aux_eq_lem_4145 (z : Fin (n + 1) → k) (hz : ∀ a, aux_sym_6637 P z (P.relation a) = 0)
    (m : Fin (n + 1)) : aux_sym_1508 P z hz (P.val m) = z m := by
  change aux_sym_6637 P z (P.σ (P.val m)) = z m
  rw [eq_of_mvpoly_aeval_lem_3 P hz (q := MvPolynomial.X m) (by simp), aux_eq_lem_10128]
  simp [pderiv_X, Pi.single_apply]

lemma aux_lem_8704 (δ : Derivation A B B)
    (hP : ∀ p, δ (aeval P.val p) = aeval P.val (jacobianWith_2 P.relation p))
    (hk : ∀ b, algebraMap B k (δ b) = 0) (i : Fin (n + 1)) :
    ∃ z : Fin (n + 1) → k, z ≠ 0 ∧ z i = 0 ∧ ∀ a, aux_sym_6637 P z (P.relation a) = 0 := by
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) A) :=
    Matrix.of fun a b =>
      pderiv b (Fin.cons (α := fun _ => _) (MvPolynomial.X i) P.relation a) with hM
  have aux_sym_6395 : ((aux_sym_42 (k := k) P).toRingHom.mapMatrix M).det = 0 := by
    rw [← RingHom.map_det (aux_sym_42 (k := k) P).toRingHom M]
    have h := hk (aeval P.val (MvPolynomial.X (R := A) i))
    rw [hP] at h
    exact h
  obtain ⟨z, h_step_18726, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 aux_sym_6395
  refine ⟨z, h_step_18726, ?_, fun a => ?_⟩
  · have h0 := congrFun hz 0
    simpa [Matrix.mulVec, dotProduct, hM, pderiv_X, Pi.single_apply] using h0
  · have ha := congrFun hz a.succ
    simp only [Matrix.mulVec, dotProduct, hM, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Fin.cons_succ, Pi.zero_apply] at ha
    rw [aux_eq_lem_10128, ← ha]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end

end AuxNs3034

theorem AuxNs3034 : auxDef_10959 := by
  intro _ A B _ _ _ δ hδ k _ _ _ _ hk
  obtain ⟨n, P, hP⟩ := hδ
  obtain ⟨z, h_step_18726, -, hz⟩ := AuxNs3034.aux_lem_8704 P δ hP hk 0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h_step_18726
  obtain ⟨w, hw0, h_step_10780, hw⟩ := AuxNs3034.aux_lem_8704 P δ hP hk j
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hw0
  refine ⟨AuxNs3034.aux_sym_1508 P z hz, AuxNs3034.aux_sym_1508 P w hw, P.val j, P.val l, ?_⟩
  rw [AuxNs3034.aux_eq_lem_4145, AuxNs3034.aux_eq_lem_4145, AuxNs3034.aux_eq_lem_4145, AuxNs3034.aux_eq_lem_4145, h_step_10780,
    mul_zero]
  exact mul_ne_zero hj hl

end aux_sym_5167.AuxNs2369.AuxNs409
