module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly83

public section

noncomputable section
namespace AuxNs3019.AuxNs3895.aux_sym_309
open Polynomial Real IntermediateField aux_sym_5167.V.aux_sym_7037 AuxNs3019.AuxNs6255

namespace IntermediateFieldPolyNs4

private theorem poly_le_of_eval_lem_2 {k K : Type} [Field k] [Field K] [Algebra k K] {P q : k[X][X]} {x y : K}
    (h : AuxNs6188 P x y) (hq : q.Monic) (hy : q.eval₂ (aeval x : k[X] →ₐ[k] K).toRingHom y = 0) :
    P.natDegree ≤ q.natDegree := by
  let ψ : k[X] →+* k⟮x⟯ := (aeval (AdjoinSimple.gen k x)).toRingHom
  have hψ : (algebraMap k⟮x⟯ K).comp ψ = (aeval x : k[X] →ₐ[k] K).toRingHom := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [ψ]
    · simp [ψ]
  have hq' : (q.map ψ).Monic := hq.map ψ
  have aux_sym_5102 : aeval y (q.map ψ) = 0 := by rw [aeval_def, eval₂_map, hψ]; exact hy
  have hint : IsIntegral k⟮x⟯ y := ⟨q.map ψ, hq', aux_sym_5102⟩
  have hle : (minpoly k⟮x⟯ y).natDegree ≤ q.natDegree := by
    rw [← hq.natDegree_map ψ]
    exact natDegree_le_of_dvd (minpoly.dvd _ y aux_sym_5102) hq'.ne_zero
  have htop : k⟮x⟯⟮y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ (k⟮x⟯⟮y⟯).restrictScalars k := by
      rw [adjoin_simple_adjoin_simple, h.adjoin_eq]
      trivial
    exact hz
  have hfin := adjoin.finrank hint
  rw [htop, IntermediateField.finrank_top'] at hfin
  rw [h.natDegree_eq, hfin]
  exact hle

private theorem irreducible {k K : Type} [Field k] [Field K] [Algebra k K] {P : k[X][X]} {x y : K} (hP : P.Monic)
    (h : AuxNs6188 P x y) : Irreducible P := by
  rw [hP.irreducible_iff_natDegree]
  refine ⟨fun h1 => ?_, fun f g hf hg hfg => ?_⟩
  · have := h.natDegree_pos
    rw [h1, natDegree_one] at this
    omega
  · have hsum : f.natDegree + g.natDegree = P.natDegree := by rw [← hfg, hf.natDegree_mul hg]
    have aux_sym_5102 := h.root
    rw [← hfg, eval₂_mul, mul_eq_zero] at aux_sym_5102
    rcases aux_sym_5102 with hr | hr
    · have := poly_le_of_eval_lem_2 h hf hr
      omega
    · have := poly_le_of_eval_lem_2 h hg hr
      omega

private theorem of_poly_finset_lem_2 {P : ℚ[X][X]} {J J' : ℝ} {T : Finset (ℚ × ℚ)} (h : auxDef_10876 P J T) (aux_sym_5952 : J ≤ J') :
    auxDef_10876 P J' T :=
  fun z hz => ⟨(h z hz).1.trans aux_sym_5952, (h z hz).2.1.trans aux_sym_5952, (h z hz).2.2⟩

private theorem of_poly_lem_206 {P : ℚ[X][X]} {n m : ℕ} (h : auxDef_682 P n) (hnm : n ≤ m) : auxDef_682 P m :=
  ⟨h.1.trans hnm, fun i => (h.2 i).trans hnm⟩

private theorem of_poly_lem_47 {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {A : k[X][X]} {B : k[X]}
    (hab : a ≤ b) (h : AuxNs6069 S d a A B) : AuxNs6069 S d b A B :=
  ⟨h.1, fun i => (h.2.1 i).trans hab, h.2.2.1, h.2.2.2.1.trans hab, h.2.2.2.2⟩

private theorem of_finset_lem_365 {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (ℚ × ℚ)}
    (hab : a ≤ b) (h : polyFinsetCardDef_10 S d a T) : polyFinsetCardDef_10 S d b T := by
  obtain ⟨A, A', B, e, E, hf, hf', h1, h2, h3, h4, h5⟩ := h
  exact ⟨A, A', B, e, E, of_poly_lem_47 hab hf, of_poly_lem_47 hab hf', h1, h2, h3, h4.trans hab, h5⟩

private theorem aux_lem_194 (n : ℕ) : n ≤ (n + 2) ^ 4 :=
  (Nat.le_add_right n 2).trans (Nat.le_self_pow (by norm_num) _)

private theorem aux_le_lem_5100 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (n : ℕ) : (n + 2) ^ 4 ≤ G^[2] n :=
  hG.aux_le_lem_7996 (i := 1) (by simpa using (hG.aux_sym_117 n).le)
    (by have := hG.aux_le_lem_2123 n; simp only [Function.iterate_one]; omega)

private theorem aux_le_lem_8443 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (n : ℕ) : 16 * n ^ 3 ≤ G^[2] n := by
  have h0 : (16 * n ^ 3 : ℤ) ≤ ((n : ℤ) + 2) ^ 4 := by
    nlinarith [sq_nonneg ((n : ℤ) * ((n : ℤ) - 4)), sq_nonneg (n : ℤ), (Int.natCast_nonneg n)]
  have h1 : 16 * n ^ 3 ≤ (n + 2) ^ 4 := by exact_mod_cast h0
  exact h1.trans (aux_le_lem_5100 hG n)

private theorem aux_sym_10940 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (n : ℕ) : G ((n + 2) ^ 4) * (n + 1) ≤ G^[4] n := by
  have a2 : G ((n + 2) ^ 4) ≤ G^[3] n := hG.aux_le_lem_6 (aux_le_lem_5100 hG n)
  have a3 : n + 1 ≤ G^[3] n := by have := hG.aux_le_lem_9459 3 n; omega
  exact hG.aux_sym_351 a2 a3

private theorem aux_sym_2108 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (n : ℕ) : 3 * G (G ((n + 2) ^ 4) * (n + 1)) ≤ G^[6] n := by
  have aux_sym_6135 : G (G ((n + 2) ^ 4) * (n + 1)) ≤ G^[5] n := hG.aux_le_lem_6 (aux_sym_10940 hG n)
  have a3 : 3 ≤ G^[5] n := by have := hG.aux_le_lem_9459 5 n; omega
  exact hG.aux_sym_351 a3 aux_sym_6135

private theorem aux_sym_4968 {a J : ℝ} (n : ℕ) (ha : 1 ≤ a) (aux_sym_5952 : 0 ≤ J) :
    exp (a * max 1 J / (a * (n + 1) + 1)) ≤ 3 * exp (J / (n + 1)) := by
  have hJ' : 0 < max 1 J := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmax : max 1 J ≤ J + 1 := max_le (by linarith) (by linarith)
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 : a * max 1 J / (a * (n + 1) + 1) ≤ max 1 J / (n + 1) := by
    rw [div_le_div_iff₀ (by positivity) hn]
    nlinarith
  have h2 : max 1 J / (n + 1) ≤ J / (n + 1) + 1 := by
    rw [div_add_one hn.ne', div_le_div_iff_of_pos_right hn]
    have : (1 : ℝ) ≤ n + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    linarith
  calc exp (a * max 1 J / (a * (n + 1) + 1)) ≤ exp (J / (n + 1) + 1) := exp_le_exp.2 (h1.trans h2)
    _ = exp 1 * exp (J / (n + 1)) := by rw [exp_add, mul_comm]
    _ ≤ 3 * exp (J / (n + 1)) := mul_le_mul_of_nonneg_right exp_one_lt_three.le (exp_pos _).le

private theorem exp_card_le_of_poly_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) (aux_sym_10753 : AuxNs641 G) (aux_sym_910 : AuxNs2073 G) {n : ℕ} {J : ℝ}
    (aux_sym_5952 : 0 ≤ J) {P : ℚ[X][X]} {T : Finset (ℚ × ℚ)} (hm : P.Monic) (hi : Irreducible P) (hd : auxDef_682 P n)
    (hz : auxDef_10876 P J T) (hD : polyFinsetCardDef_10 (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T) :
    (T.card : ℝ) ≤ (3 * G (G ((n + 2) ^ 4) * (n + 1)) : ℕ) * exp (J / (n + 1)) := by
  have hJ1 : (1 : ℝ) ≤ max 1 J := le_max_left _ _
  obtain ⟨F, _, _, hF, hDF⟩ := aux_sym_10753 P.natDegree ((n + 2) ^ 4) (max 1 J) T (hd.1.trans (aux_lem_194 n)) hJ1
    (fun z h_step_36618 => ⟨(hz z h_step_36618).1.trans (le_max_right _ _), (hz z h_step_36618).2.1.trans (le_max_right _ _)⟩) hD
  have h_step_29544 : (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) := (hG.aux_sym_117 _).le
  have hF' : G ((n + 2) ^ 4) ≤ G ((n + 2) ^ 4) * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have h_step_30231 : 2 * (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) := by
    have := hG.aux_sym_266 (i := 0) (b := (n + 2) ^ 4) (x := (n + 2) ^ 4) (y := (n + 2) ^ 4) le_rfl le_rfl
    exact (by omega : 2 * (n + 2) ^ 4 = (n + 2) ^ 4 + (n + 2) ^ 4) ▸ this
  have h1 : (1 : ℝ) ≤ G ((n + 2) ^ 4) := by
    have := hG.aux_le_lem_2123 ((n + 2) ^ 4)
    exact_mod_cast (by omega : 1 ≤ G ((n + 2) ^ 4))
  have h_step_23931 : (1 : ℝ) ≤ G ((n + 2) ^ 4) * max 1 J := by nlinarith
  have h_step_16957 : J ≤ G ((n + 2) ^ 4) * max 1 J := by nlinarith [le_max_right 1 J]
  have hn : n ≤ G ((n + 2) ^ 4) * (n + 1) := ((aux_lem_194 n).trans h_step_29544).trans hF'
  have hc := aux_sym_910 (G ((n + 2) ^ 4) * (n + 1)) (G ((n + 2) ^ 4) * max 1 J) P T F h_step_23931 hm hi
    (of_poly_lem_206 hd hn) (of_poly_finset_lem_2 hz h_step_16957) ⟨hF.1.trans hF', hF.2⟩ (of_finset_lem_365 (h_step_30231.trans hF') hDF)
  have he := aux_sym_4968 n h1 aux_sym_5952
  push_cast at hc ⊢
  calc (T.card : ℝ) ≤ _ := hc
    _ ≤ G (G ((n + 2) ^ 4) * (n + 1)) * (3 * exp (J / (n + 1))) :=
        mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
    _ = _ := by ring

end IntermediateFieldPolyNs4

open IntermediateFieldPolyNs4 in
theorem poly_lem_41 (model : AuxNs1011) (common : AuxNs6631) (G G' : ℕ → ℕ) (hG : aux_sym_5167.V.aux_sym_7037.Lift G G')
    (high : AuxNs3019.AuxNs6255.numberFieldPolyFinrankDef_11 G) (aux_sym_10753 : AuxNs3019.AuxNs3895.aux_sym_309.AuxNs641 G)
    (aux_sym_910 : AuxNs2073 G) : polyExpFinsetDef_2 Polynomial.Monic G' := by
  intro n J K _ _ P x y T aux_sym_5952 h_step_25907 h_step_38034 aux_sym_3024 hd hprim hm hz
  have hi : Irreducible P := irreducible hm aux_sym_3024
  have aux_sym_4200 : 1 ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
  have aux_sym_3750 : ∀ B : ℕ, T.card ≤ B → B ≤ G' n → (T.card : ℝ) ≤ G' n * exp (J / (n + 1)) := fun B h1 h2 =>
    calc (T.card : ℝ) ≤ G' n := by exact_mod_cast h1.trans h2
      _ ≤ G' n * exp (J / (n + 1)) := le_mul_of_one_le_right (Nat.cast_nonneg _) aux_sym_4200
  by_cases hg : 2 ≤ aux_sym_2928 ℚ K
  · refine aux_sym_3750 (G (n + 1)) ?_ (hG.le (hG.1.aux_le_lem_6 (i := 1) (by simpa using hG.1.aux_le_lem_9459 1 n)) (by norm_num))
    have h_step_10179 := high n ℚ K P x y h_step_25907 hg aux_sym_3024 hd hprim
    rw [Module.finrank_self] at h_step_10179
    have hsub : (↑T : Set (ℚ × ℚ)) ⊆ {p : ℚ × ℚ | P.evalEval p.1 p.2 = 0} := fun z h_step_36618 => (hz z h_step_36618).2.2
    have h := (Set.encard_le_encard hsub).trans h_step_10179
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  have hg1 : aux_sym_2928 ℚ K = 1 := by omega
  have hpos : 0 < P.natDegree := aux_sym_3024.natDegree_pos
  by_cases h_step_29503 : ∀ z ∈ T, (derivative P).evalEval z.1 z.2 = 0
  · refine aux_sym_3750 (16 * n ^ 3) ?_ (hG.le (aux_le_lem_8443 hG.1 n) (by norm_num))
    have aux_sym_8036 : derivative P ≠ 0 := fun h => hpos.ne' (derivative_eq_zero.1 h)
    have hlt : (derivative P).natDegree < P.natDegree := natDegree_derivative_lt hpos.ne'
    have hcoeff : ∀ i, ((derivative P).coeff i).natDegree ≤ n := by
      intro i
      rw [coeff_derivative, show ((i : ℚ[X]) + 1) = C ((i : ℚ) + 1) by simp]
      exact (natDegree_mul_C_le _ _).trans (hd.2 (i + 1))
    have hsub : (↑T : Set (ℚ × ℚ)) ⊆ {z : ℚ × ℚ | P.evalEval z.1 z.2 = 0 ∧
        (derivative P).evalEval (z.1 : ℚ) (z.2 : ℚ) = 0} := fun z h_step_36618 => ⟨(hz z h_step_36618).2.2, by simpa using h_step_29503 z h_step_36618⟩
    have h := (Set.encard_le_encard hsub).trans (common ℚ n P (derivative P) hm hi hd aux_sym_8036 hlt hcoeff)
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  simp only [not_forall] at h_step_29503
  obtain ⟨z, h_step_36618, h_step_18726⟩ := h_step_29503
  have hD := model K P x y z.1 z.2 n J T hm aux_sym_3024 hg1 hd (hz z h_step_36618).2.2 h_step_18726 hz
  refine (exp_card_le_of_poly_lem hG.1 aux_sym_10753 aux_sym_910 aux_sym_5952 hm hi hd hz hD).trans
    (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  exact_mod_cast hG.le (aux_sym_2108 hG.1 n) (by norm_num)

end AuxNs3019.AuxNs3895.aux_sym_309
