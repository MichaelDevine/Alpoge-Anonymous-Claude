import Proofs.CoreArithmetic.CoreArithmeticUnitPart46

namespace Arithmetic2.Parshin.Val.CoreArithmeticNs718

open CoreArithmeticNs3662

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem sum_mem_lem_1812 (P : Place k K) {m n : ℤ} {a : K} (h : P.suppSumProdDef n a) (hmn : m ≤ n) : P.suppSumProdDef m a := by
  unfold Place.suppSumProdDef at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (hmn.trans h)

theorem polynomial_rings_prop_lem_1528 [MatrixLinearNs232 k K] (x : K) (hx : ∀ c : k, x ≠ algebraMap k K c) : Transcendental k x := by
  have : IsAlgClosed k := MatrixLinearNs232.val_fld_182 (k := k) (F := K)
  intro halg
  have hi := halg.isIntegral
  have IsPolyCoeffNatDegLePred6 := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k x IsPolyCoeffNatDegLePred6
  exact hx c hc.symm

variable [MatrixLinearNs232 k K] (L : LinearRecurrenceNs64)
include L

theorem artin_galois_eq_lem_1500 (P : Place k K) (c : k) : P.suppSumProdDef 0 (algebraMap k K c) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  · exact Or.inr (L.val_fld_270 k K P c hc).ge

theorem matrix_linear_not_lem_26 (P : Place k K) {c : k} (hc : c ≠ 0) : ¬P.suppSumProdDef 1 (algebraMap k K c) := by
  unfold Place.suppSumProdDef
  rintro (h | h)
  · exact hc ((map_eq_zero_iff _ (algebraMap k K).injective).mp h)
  · rw [L.val_fld_270 k K P c hc] at h
    exact absurd h (by norm_num)

theorem matrix_linear_eq_lem_9004 (P : Place k K) {n : ℤ} {a : K} (h : P.suppSumProdDef n a) : P.suppSumProdDef n (-a) := by
  by_cases ha : a = 0
  · exact Or.inl (by simp [ha])
  rcases h with h | h
  · exact absurd h ha
  right
  have hm : -a = algebraMap k K (-1) * a := by simp
  have h1 : (-1 : k) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [hm, L.val_eq_lem_308 k K P _ _ ((map_ne_zero _).mpr h1) ha, L.val_fld_270 k K P _ h1, zero_add]
  exact h

theorem matrix_linear_eq_lem_4472 (P : Place k K) {n : ℤ} {a b : K} (ha : P.suppSumProdDef n a) (hb : P.suppSumProdDef n b) :
    P.suppSumProdDef n (a - b) := by
  rw [sub_eq_add_neg]
  exact L.artinGaloisDef_482 k K P n a _ ha (matrix_linear_eq_lem_9004 L P hb)

theorem core_arithmetic_eq_lem_3724 (P : Place k K) (x : K) {c c' : k} (h : P.suppSumProdDef 1 (x - algebraMap k K c))
    (h' : P.suppSumProdDef 1 (x - algebraMap k K c')) : c' = c := by
  by_contra coeff_ne_zero_of_val_lem
  have hd := matrix_linear_eq_lem_4472 L P h' h
  have he : x - algebraMap k K c' - (x - algebraMap k K c) = algebraMap k K (c - c') := by
    simp only [map_sub]; ring
  rw [he] at hd
  exact matrix_linear_not_lem_26 L P (sub_ne_zero.mpr (Ne.symm coeff_ne_zero_of_val_lem)) hd

end Arithmetic2.Parshin.Val.CoreArithmeticNs718

namespace Arithmetic2.Parshin.Val

open CoreArithmeticNs3662 CoreArithmeticNs718

theorem core_arithmetic_eq_lem_18558 : IsMatrixLinearEqPred1848 := by
  intro L hdx k K _ _ _ _ X s b hb
  have : Infinite (Place k K) := L.val_fld_5518 k K
  obtain ⟨hnc, -, -⟩ := hdx k K X (Classical.arbitrary _)
  have hsub : ∀ c : k, X.x - algebraMap k K c ≠ 0 := fun c => sub_ne_zero.mpr (hnc c)
  have hfin := (L.artinGaloisDef_748 k K X.x hnc).1
  refine ⟨polynomial_rings_prop_lem_1528 X.x hnc, hfin, Module.finrank_pos, fun c => ?_, fun y => ⟨?_, ?_⟩⟩
  · refine (L.val_fld_6160 k K _ (hsub c)).subset fun y hy => ?_
    rcases hy with hy | hy
    · exact absurd hy (hsub c)
    · exact ((show (0 : ℤ) < 1 by norm_num).trans_le hy).ne'
  · obtain ⟨-, -, hK⟩ := hdx k K X y
    intro h_step_hyp_59630
    have hx0 : X.x ≠ 0 := by simpa using hsub 0
    have h_step_hyp_30152 : ∀ c : k, y.nat_deg_exists_lem (X.x - algebraMap k K c) = -1 := by
      intro c
      have hlo : y.suppSumProdDef (-1) (X.x - algebraMap k K c) :=
        matrix_linear_eq_lem_4472 L y (hb.inf y) (sum_mem_lem_1812 y (artin_galois_eq_lem_1500 L y c) (by norm_num))
      rcases hlo with h | h
      · exact absurd h (hsub c)
      refine le_antisymm ?_ h
      by_contra hlt
      apply h_step_hyp_59630
      have h0 : y.suppSumProdDef 0 (X.x - algebraMap k K c) := Or.inr (by omega)
      have := L.artinGaloisDef_482 k K y 0 _ _ h0 (artin_galois_eq_lem_1500 L y c)
      rwa [sub_add_cancel] at this
    refine ⟨?_, h_step_hyp_30152⟩
    have := hK 1 0 one_ne_zero (by simpa using (h_step_hyp_30152 0).trans_ne (by norm_num))
    have h0 := h_step_hyp_30152 0
    simp only [map_zero, sub_zero] at h0
    rw [this]
    simp only [one_smul, map_zero, add_zero]
    omega
  · intro c hc
    obtain ⟨-, -, hK⟩ := hdx k K X y
    have hc0 : y.suppSumProdDef 0 (X.x - algebraMap k K c) := sum_mem_lem_1812 y hc (by norm_num)
    have hx : y.suppSumProdDef 0 X.x := by
      have := L.artinGaloisDef_482 k K y 0 _ _ hc0 (artin_galois_eq_lem_1500 L y c)
      rwa [sub_add_cancel] at this
    have zmodDef_48 : y.val X.x = c := by
      have hex : ∃ c' : k, y.suppSumProdDef 1 (X.x - algebraMap k K c') := ⟨c, hc⟩
      unfold Place.val
      simp only [hex, ↓reduceDIte]
      exact core_arithmetic_eq_lem_3724 L y X.x hc (Classical.choose_spec hex)
    have h_step_hyp_4112 : 1 ≤ y.nat_deg_exists_lem (X.x - algebraMap k K c) := by
      rcases hc with h | h
      · exact absurd h (hsub c)
      · exact h
    have h_step_hyp_10820 : X.K y = y.nat_deg_exists_lem (X.x - algebraMap k K c) - 1 := by
      have he : (1 : k) • X.x + algebraMap k K (-c) = X.x - algebraMap k K c := by
        rw [one_smul, map_neg, ← sub_eq_add_neg]
      have := hK 1 (-c) one_ne_zero (by rw [he]; omega)
      rwa [he] at this
    refine ⟨hx, zmodDef_48, h_step_hyp_10820, fun hnb => ?_, fun c' hc' => ?_⟩
    · by_contra hK0
      exact hnb (zmodDef_48 ▸ hb.matrix_linear_ne_zero_lem_412 y hx hK0)
    · have h0 : y.suppSumProdDef 0 (X.x - algebraMap k K c') := by
        have := matrix_linear_eq_lem_4472 L y hx (artin_galois_eq_lem_1500 L y c')
        exact this
      rcases h0 with h | h
      · exact absurd h (hsub c')
      refine le_antisymm ?_ h
      by_contra hlt
      exact hc' (core_arithmetic_eq_lem_3724 L y X.x hc (Or.inr (by omega)))

end Arithmetic2.Parshin.Val
