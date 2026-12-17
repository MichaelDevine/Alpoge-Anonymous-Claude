module
public import Proofs.NumberField.NumberFieldMvpolyPoly69

@[expose] public section

namespace AuxNs3019.AuxNs4487

open Polynomial AuxNs3019.AuxNs6255

variable {K : Type} [Field K]

private lemma poly_lem_38 {a b : K[X][X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).natDegree + (Bivariate.swap (a * b)).natDegree =
      (a.natDegree + (Bivariate.swap a).natDegree) +
        (b.natDegree + (Bivariate.swap b).natDegree) := by
  have ha' : Bivariate.swap a ≠ 0 := (map_ne_zero_iff _ (Bivariate.swap).injective).2 ha
  have hb' : Bivariate.swap b ≠ 0 := (map_ne_zero_iff _ (Bivariate.swap).injective).2 hb
  rw [map_mul, natDegree_mul ha hb, natDegree_mul ha' hb']
  ring

private lemma poly_le_lem_186 {Q : K[X][X]} (hQ : Irreducible Q) :
    1 ≤ Q.natDegree + (Bivariate.swap Q).natDegree := by
  by_contra! h
  obtain ⟨h₁, h₂⟩ : Q.natDegree = 0 ∧ (Bivariate.swap Q).natDegree = 0 := by omega
  rw [eq_C_of_natDegree_eq_zero h₁, Bivariate.swap_C,
    natDegree_map_eq_of_injective C_injective] at h₂
  rw [eq_C_of_natDegree_eq_zero h₁, eq_C_of_natDegree_eq_zero h₂] at hQ
  have aux_sym_8036 : (Q.coeff 0).coeff 0 ≠ 0 := by
    rintro h0
    simp [h0] at hQ
  exact hQ.not_isUnit (isUnit_C.2 (isUnit_C.2 aux_sym_8036.isUnit))

private lemma of_poly_lem_171 (hswap : auxDef_9091) {a b : K[X][X]} {n : ℕ} (ha : a ≠ 0)
    (hb : b ≠ 0) (h : auxDef_682 (a * b) n) : auxDef_682 a n ∧ auxDef_682 b n := by
  have ha' : Bivariate.swap a ≠ 0 := (map_ne_zero_iff _ (Bivariate.swap).injective).2 ha
  have hb' : Bivariate.swap b ≠ 0 := (map_ne_zero_iff _ (Bivariate.swap).injective).2 hb
  simp only [(hswap K _).1, map_mul, natDegree_mul ha hb, natDegree_mul ha' hb'] at h ⊢
  omega

private lemma aux_sym_1711 (hswap : auxDef_9091) (Z : Set (K × K)) (n N : ℕ)
    (hQ : ∀ Q : K[X][X], Irreducible Q → auxDef_682 Q n →
      {p ∈ Z | Q.evalEval p.1 p.2 = 0}.encard ≤ N)
    (G : K[X][X]) (hG : G ≠ 0) (h_step_49339 : auxDef_682 G n) :
    {p ∈ Z | G.evalEval p.1 p.2 = 0}.encard ≤
      ((G.natDegree + (Bivariate.swap G).natDegree) * N : ℕ) := by
  induction G using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hG
  | unit u hu =>
    have hempty : {p ∈ Z | u.evalEval p.1 p.2 = 0} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun p hp ↦ ?_
      exact (hu.map (evalEvalRingHom p.1 p.2)).ne_zero hp.2
    simp [hempty]
  | mul a i ha hi ih =>
    have aux_sym_8999 := hi.ne_zero
    obtain ⟨aux_sym_7472, han⟩ := of_poly_lem_171 hswap aux_sym_8999 ha h_step_49339
    have hsub : {p ∈ Z | (i * a).evalEval p.1 p.2 = 0} ⊆
        {p ∈ Z | i.evalEval p.1 p.2 = 0} ∪ {p ∈ Z | a.evalEval p.1 p.2 = 0} := by
      rintro p ⟨h_step_50881, hp⟩
      rw [evalEval_mul, mul_eq_zero] at hp
      exact hp.imp (fun h ↦ ⟨h_step_50881, h⟩) fun h ↦ ⟨h_step_50881, h⟩
    have hμ := poly_le_lem_186 hi
    calc _ ≤ _ := Set.encard_le_encard hsub
      _ ≤ _ := Set.encard_union_le _ _
      _ ≤ (N : ℕ∞) + ((a.natDegree + (Bivariate.swap a).natDegree) * N : ℕ) :=
        add_le_add (hQ i hi aux_sym_7472) (ih ha han)
      _ ≤ _ := by
        rw [poly_lem_38 aux_sym_8999 ha]
        norm_cast
        nlinarith

theorem aux_lem_18948 : auxDef_9184 := by
  intro hswap K _ Z n N hQ G hG h_step_49339
  refine (aux_sym_1711 hswap Z n N hQ G hG h_step_49339).trans ?_
  have h := ((hswap K G).1 n).1 h_step_49339
  norm_cast
  exact Nat.mul_le_mul_right N (by omega)

end AuxNs3019.AuxNs4487
