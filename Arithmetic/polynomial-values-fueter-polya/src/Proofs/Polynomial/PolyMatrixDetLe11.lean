module
public import Proofs.Polynomial.PolyMatrixAlgHom6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxStruct209
open Polynomial

namespace AuxNs4572

theorem le_of_poly_eval_lem_5 (S : Set (ℚ × ℚ)) (P : ℚ[X]) (Q : ℚ → ℚ[X]) (a b : ℕ) (hP : P ≠ 0)
    (hPa : P.natDegree ≤ a) (hQ : ∀ x, P.eval x = 0 → Q x ≠ 0) (hQb : ∀ x, (Q x).natDegree ≤ b)
    (hS : ∀ p ∈ S, P.eval p.1 = 0 ∧ (Q p.1).eval p.2 = 0) : S.encard ≤ (a * b : ℕ) := by
  classical
  let T : Finset (ℚ × ℚ) := P.roots.toFinset.biUnion fun x => (Q x).roots.toFinset.image fun y => (x, y)
  have hST : S ⊆ T := by
    intro p hp
    obtain ⟨h1, h2⟩ := hS p hp
    simp only [T, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image, Finset.mem_coe,
      Multiset.mem_toFinset]
    refine ⟨p.1, (mem_roots hP).2 h1, p.2, (mem_roots (hQ _ h1)).2 h2, rfl⟩
  have hT : T.card ≤ a * b := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ x ∈ P.roots.toFinset, ((Q x).roots.toFinset.image fun y => (x, y)).card
        ≤ ∑ _x ∈ P.roots.toFinset, b := Finset.sum_le_sum fun x _ =>
          Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hQb x)))
      _ = P.roots.toFinset.card * b := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ a * b := Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hPa))
  calc S.encard ≤ (T : Set (ℚ × ℚ)).encard := Set.encard_le_encard hST
    _ = T.card := Set.encard_coe_eq_coe_finsetCard T
    _ ≤ (a * b : ℕ) := by exact_mod_cast hT

theorem poly_coeff_le_lem_37 {G : ℚ[X][X]} {r : ℕ} (hG : polyCoeffDef_27 G r) (i : ℕ) : (G.coeff i).natDegree ≤ r :=
  natDegree_le_iff_coeff_eq_zero.2 fun j hj => hG i j (by omega)

theorem poly_le_lem_3 {G : ℚ[X][X]} {r : ℕ} (hG : polyCoeffDef_27 G r) : G.natDegree ≤ r :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => Polynomial.ext fun j => by
    rw [coeff_zero]; exact hG i j (by omega)

theorem of_poly_lem_51 {G : ℚ[X][X]} {x : ℚ} (h : G.map (evalRingHom x) = 0) : C (X - C x) ∣ G := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [dvd_iff_isRoot]
  have := congrArg (fun q => q.coeff i) h
  simpa [coeff_map] using this

theorem ne_zero_of_poly_lem_27 {G : ℚ[X][X]} (hG : Irreducible G) (h0 : G.natDegree ≠ 0) (x : ℚ) :
    G.map (evalRingHom x) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := of_poly_lem_51 h
  rcases hG.isUnit_or_isUnit hk with hu | hu
  · exact not_isUnit_X_sub_C x (isUnit_C.1 hu)
  · apply h0
    rw [hk]
    exact Nat.le_zero.1 ((natDegree_C_mul_le _ _).trans (natDegree_eq_zero_of_isUnit hu).le)

theorem poly_det_le_lem {k r : ℕ} (M : Matrix (Fin k) (Fin k) ℚ[X]) (h : ∀ i j, (M i j).natDegree ≤ r) :
    M.det.natDegree ≤ k * r := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin k, r := Finset.sum_le_sum fun i _ => h _ _
    _ = k * r := by simp

theorem poly_le_lem_177 {f g : ℚ[X][X]} {r : ℕ} (m n : ℕ) (hf : ∀ i, (f.coeff i).natDegree ≤ r)
    (hg : ∀ i, (g.coeff i).natDegree ≤ r) : (resultant f g m n).natDegree ≤ (m + n) * r := by
  refine poly_det_le_lem _ fun i j => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs <;> simp [hg]
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs <;> simp [hf]

theorem eq_zero_of_poly_lem_42 {r : ℕ} {G H : ℚ[X][X]} (hG : Irreducible G) (hGH : ¬ G ∣ H)
    (h_step_44704 : polyCoeffDef_27 G r) (h_step_5067 : polyCoeffDef_27 H r) (h0 : G.natDegree = 0) :
    {p : ℚ × ℚ | G.evalEval p.1 p.2 = 0 ∧ H.evalEval p.1 p.2 = 0}.encard ≤ (r * r : ℕ) := by
  have aux_sym_1388 : G = C (G.coeff 0) := eq_C_of_natDegree_eq_zero h0
  have hg : G.coeff 0 ≠ 0 := fun h => hG.ne_zero (by rw [aux_sym_1388, h, C_0])
  refine le_of_poly_eval_lem_5 _ (G.coeff 0) (fun x => H.map (evalRingHom x)) r r hg (poly_coeff_le_lem_37 h_step_44704 0)
    (fun x hx hH => hGH ?_) (fun x => (natDegree_map_le).trans (poly_le_lem_3 h_step_5067)) ?_
  · obtain ⟨u, hu⟩ := (dvd_iff_isRoot).2 hx
    have hk : G = C (X - C x) * C u := by rw [aux_sym_1388, hu, C_mul]
    rcases hG.isUnit_or_isUnit hk with h | h
    · exact absurd (isUnit_C.1 h) (not_isUnit_X_sub_C x)
    · exact (h.dvd_mul_right.1 (hk ▸ dvd_rfl)).trans (of_poly_lem_51 hH)
  · rintro ⟨x, y⟩ ⟨h1, h2⟩
    refine ⟨?_, by rwa [map_evalRingHom_eval]⟩
    rwa [aux_sym_1388, evalEval_C] at h1

theorem eq_zero_of_poly_lem_31 {r : ℕ} {G H : ℚ[X][X]} (hG : Irreducible G) (hGH : ¬ G ∣ H)
    (h_step_44704 : polyCoeffDef_27 G r) (h_step_5067 : polyCoeffDef_27 H r) (h0 : G.natDegree ≠ 0) :
    {p : ℚ × ℚ | G.evalEval p.1 p.2 = 0 ∧ H.evalEval p.1 p.2 = 0}.encard ≤ (2 * r ^ 2 * r : ℕ) := by
  let K := FractionRing ℚ[X]
  have hinj : Function.Injective (algebraMap ℚ[X] K) := IsFractionRing.injective ℚ[X] K
  have hprim : G.IsPrimitive := hG.isPrimitive h0
  have hcop : IsCoprime (G.map (algebraMap ℚ[X] K)) (H.map (algebraMap ℚ[X] K)) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map.1 hG).coprime_iff_not_dvd.2
      fun h => hGH (hprim.dvd_of_fraction_map_dvd_fraction_map h)
  have hR : resultant G H ≠ 0 := by
    intro h
    apply resultant_ne_zero _ _ hcop
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj, resultant_map_map, h, map_zero]
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant G H le_rfl le_rfl (Or.inl h0)
  refine le_of_poly_eval_lem_5 _ (resultant G H) (fun x => G.map (evalRingHom x)) (2 * r ^ 2) r hR ?_
    (fun x _ => ne_zero_of_poly_lem_27 hG h0 x) (fun x => (natDegree_map_le).trans (poly_le_lem_3 h_step_44704)) ?_
  · refine (poly_le_lem_177 _ _ (poly_coeff_le_lem_37 h_step_44704) (poly_coeff_le_lem_37 h_step_5067)).trans ?_
    have := Nat.mul_le_mul_right r (Nat.add_le_add (poly_le_lem_3 h_step_44704) (poly_le_lem_3 h_step_5067))
    nlinarith
  · rintro ⟨x, y⟩ ⟨h1, h2⟩
    refine ⟨?_, by rwa [map_evalRingHom_eval]⟩
    have := congrArg (evalEval x y) hpq
    rwa [evalEval_add, evalEval_mul, evalEval_mul, h1, h2, zero_mul, zero_mul, add_zero, evalEval_C, eq_comm] at this

end AuxNs4572

open AuxNs4572 in
theorem aux_lem_15848 : AuxNs4572 := by
  intro r G H hG hGH h_step_44704 h_step_5067
  by_cases h0 : G.natDegree = 0
  · refine (eq_zero_of_poly_lem_42 hG hGH h_step_44704 h_step_5067 h0).trans ?_
    have : r * r ≤ 2 * r ^ 3 := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp
      · nlinarith
    exact_mod_cast this
  · refine (eq_zero_of_poly_lem_31 hG hGH h_step_44704 h_step_5067 h0).trans ?_
    exact_mod_cast (by ring : 2 * r ^ 2 * r = 2 * r ^ 3).le

end aux_sym_5167.AuxNs6785.AuxStruct209
