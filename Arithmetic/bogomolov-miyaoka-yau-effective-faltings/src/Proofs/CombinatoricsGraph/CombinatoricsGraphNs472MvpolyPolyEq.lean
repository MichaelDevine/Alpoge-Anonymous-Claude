import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.ConvexMeasureNs706.CombinatoricsGraphNs472

open Arithmetic2.MilnorWood.PolynomialRingsNs482 MvPolynomial

private theorem mvpoly_poly_eq_lem_864 {Q : MvPolynomial (Fin 3) ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) (c : ℂ) (x : Fin 3 → ℂ) : eval (c • x) Q = c ^ n * eval x Q := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ l, m l = n := by
    have := hQ (mem_support_iff.mp hm)
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact this
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ l, (c • x) l ^ m l = c ^ n * ∏ l, x l ^ m l := by
    rw [← IsPolyCoeffNatDegLePred6, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [mvpoly_poly_tot_deg_le_lem_206]; ring

private theorem poly_eq_of_mvpoly_lem_90 (Q : MvPolynomial (Fin 3) ℂ) (x v : Fin 3 → ℂ) (t : ℂ) :
    Polynomial.eval t (aeval (fun l => Polynomial.C (x l) + Polynomial.C (v l) * Polynomial.X) Q) =
      eval (fun l => x l + t * v l) Q := by
  rw [aeval_def, polynomial_eval_eval₂]
  have h1 : (Polynomial.evalRingHom t).comp (algebraMap ℂ (Polynomial ℂ)) = RingHom.id ℂ := by
    ext a; simp
  have h2 : (fun l => Polynomial.eval t (Polynomial.C (x l) + Polynomial.C (v l) * Polynomial.X)) =
      fun l => x l + t * v l := by
    funext l
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    ring
  rw [h1, h2]; rfl

private theorem poly_deriv_eq_of_mvpoly_lem_12 (Q : MvPolynomial (Fin 3) ℂ) (g : Fin 3 → Polynomial ℂ) :
    Polynomial.derivative (aeval g Q) = ∑ m, aeval g (pderiv m Q) * Polynomial.derivative (g m) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Polynomial.derivative_mul, hp, Derivation.leibniz, pderiv_X,
      smul_eq_mul, map_add, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    simp [Pi.single_apply, mul_comm, mul_left_comm, mul_assoc]
    ring

private theorem deriv_sum_eq_zero_of_mvpoly_poly_lem (Q : MvPolynomial (Fin 3) ℂ) (x v : Fin 3 → ℂ)
    (hinf : {s : ℂ | eval (fun l => x l + s * v l) Q = 0}.Infinite) :
    eval x Q = 0 ∧ ∑ m, v m * eval x (pderiv m Q) = 0 := by
  set P := aeval (fun l => Polynomial.C (x l) + Polynomial.C (v l) * Polynomial.X) Q with h_step_hyp_50862
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    convert hinf using 2 with s
    simp [Polynomial.IsRoot.def, h_step_hyp_50862, poly_eq_of_mvpoly_lem_90]
  constructor
  · have := congrArg (Polynomial.eval 0) hP
    simpa [h_step_hyp_50862, poly_eq_of_mvpoly_lem_90] using this
  · have := congrArg (fun r => Polynomial.eval 0 (Polynomial.derivative r)) hP
    simp only [h_step_hyp_50862, poly_deriv_eq_of_mvpoly_lem_12, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      poly_eq_of_mvpoly_lem_90, Polynomial.derivative_add, Polynomial.derivative_C,
      Polynomial.derivative_C_mul_X, zero_add, Polynomial.eval_C, zero_mul, add_zero,
      Polynomial.derivative_zero, Polynomial.eval_zero] at this
    simpa [mul_comm] using this

private theorem combinatorics_graph_eq_lem_6102 {i j k l : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hli : l ≠ i) (hlj : l ≠ j) : l = k := by
  rw [Ne, Fin.ext_iff] at hij hik hjk hli hlj
  apply Fin.ext
  have := i.isLt; have := j.isLt; have := k.isLt; have := l.isLt
  omega

theorem card_le_lem_1022 (h_step_hyp_24396 : ArtinGaloisNs1256) {δ : ℕ} {G : PolynomialRingsNs232 ℂ} (hδ : 2 ≤ δ)
    (hG : G.IsHomogeneous δ) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : IsSmoothForm G) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (α : ℂ) (T : Finset ℂ)
    (hT : ∀ t ∈ T, eval (fun l => if l = i then 1 else if l = j then α else t) G = 0) :
    T.card ≤ δ := by
  set w : Fin 3 → ℂ := Pi.single i 1 + Pi.single j α with hw
  set e : Fin 3 → ℂ := Pi.single k 1 with he
  have hwi : w i = 1 := by simp [hw, hij]
  have h_eq_hyp_1886 : w j = α := by simp [hw, Ne.symm hij]
  set p := aeval (fun l => Polynomial.C (w l) + Polynomial.C (e l) * Polynomial.X) G with h_step_hyp_13888
  have matrix_linear_exists_lem_288 : ∀ t : ℂ, (fun l => w l + t * e l) = fun l => if l = i then 1 else if l = j then α else t := by
    intro t; funext l
    by_cases hli : l = i
    · subst hli; simp [hw, he, hij, hik]
    by_cases hlj : l = j
    · subst hlj; simp [hw, he, hli, hjk]
    have hlk := combinatorics_graph_eq_lem_6102 hij hik hjk hli hlj
    subst hlk; simp [hw, he, hli, hlj]
  have heval : ∀ t, Polynomial.eval t p = eval (fun l => if l = i then 1 else if l = j then α else t) G := by
    intro t; rw [h_step_hyp_13888, poly_eq_of_mvpoly_lem_90, matrix_linear_exists_lem_288]
  have hp0 : p ≠ 0 := by
    intro hp
    have hA : ∀ y : Fin 3 → ℂ, y i ≠ 0 → y j = α * y i → eval y G = 0 := by
      intro y hyi h_step_hyp_59288
      have hy : y = y i • fun l => if l = i then 1 else if l = j then α else y k / y i := by
        funext l
        by_cases hli : l = i
        · subst hli; simp
        by_cases hlj : l = j
        · subst hlj; simp [hli, h_step_hyp_59288, mul_comm]
        have hlk := combinatorics_graph_eq_lem_6102 hij hik hjk hli hlj
        subst hlk; simp [hli, hlj]; field_simp
      rw [hy, mvpoly_poly_eq_lem_864 hG, ← heval, hp]; simp
    have h_sum_hyp_88 : ∀ f : Fin 3 → ℂ, ∑ m, w m * f m = f i + α * f j := by
      intro f; simp [hw, add_mul, Finset.sum_add_distrib, Pi.single_apply]
    have hB : ∀ y : Fin 3 → ℂ, y j = α * y i → eval y G = 0 ∧ eval y (pderiv k G) = 0 ∧
        eval y (pderiv i G + C α * pderiv j G) = 0 := by
      have hB' : ∀ y : Fin 3 → ℂ, y i ≠ 0 → y j = α * y i → eval y G = 0 ∧
          eval y (pderiv k G) = 0 ∧ eval y (pderiv i G + C α * pderiv j G) = 0 := by
        intro y hyi h_step_hyp_59288
        refine ⟨hA y hyi h_step_hyp_59288, ?_, ?_⟩
        · have core_arithmetic_eq_lem_7230 : {s : ℂ | eval (fun l => y l + s * e l) G = 0} = Set.univ := by
            ext s; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            apply hA
            · simpa [he, Pi.single_apply, Ne.symm hik] using hyi
            · simpa [he, Pi.single_apply, Ne.symm hik, Ne.symm hjk] using h_step_hyp_59288
          have := (deriv_sum_eq_zero_of_mvpoly_poly_lem G y e (core_arithmetic_eq_lem_7230 ▸ Set.infinite_univ)).2
          simpa [he, Pi.single_apply] using this
        · have hsub : {s : ℂ | s ≠ -y i} ⊆ {s : ℂ | eval (fun l => y l + s * w l) G = 0} := by
            intro s hs
            apply hA
            · rw [hwi]; intro h; apply hs; linear_combination h
            · rw [hwi, h_eq_hyp_1886, h_step_hyp_59288]; ring
          have hinf : {s : ℂ | s ≠ -y i}.Infinite := by
            simpa [Set.compl_def] using (Set.finite_singleton (-y i)).infinite_compl
          have := (deriv_sum_eq_zero_of_mvpoly_poly_lem G y w (hinf.mono hsub)).2
          rw [h_sum_hyp_88] at this
          simpa using this
      intro y h_step_hyp_59288
      have hsub : ∀ Q : MvPolynomial (Fin 3) ℂ,
          (∀ z : Fin 3 → ℂ, z i ≠ 0 → z j = α * z i → eval z Q = 0) → eval y Q = 0 := by
        intro Q hQ
        have hsub : {s : ℂ | s ≠ -y i} ⊆ {s : ℂ | eval (fun l => y l + s * w l) Q = 0} := by
          intro s hs
          apply hQ
          · rw [hwi]; intro h; apply hs; linear_combination h
          · rw [hwi, h_eq_hyp_1886, h_step_hyp_59288]; ring
        have hinf : {s : ℂ | s ≠ -y i}.Infinite := by
          simpa [Set.compl_def] using (Set.finite_singleton (-y i)).infinite_compl
        exact (deriv_sum_eq_zero_of_mvpoly_poly_lem Q y w (hinf.mono hsub)).1
      exact ⟨hsub G fun z hz hz' => (hB' z hz hz').1, hsub _ fun z hz hz' => (hB' z hz hz').2.1,
        hsub _ fun z hz hz' => (hB' z hz hz').2.2⟩
    obtain ⟨h_step_hyp_35970, -⟩ := h_step_hyp_24396 ℂ
    obtain ⟨x, hx0, hxd, hxl⟩ := h_step_hyp_35970 (δ - 1) 1 (pderiv j G) (X j - C α * X i) (by omega) one_pos
      (hG.pderiv) (by
        have h1 : (C α * X i : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
          simpa using (isHomogeneous_C (Fin 3) α).mul (isHomogeneous_X ℂ i)
        exact (isHomogeneous_X ℂ j).sub h1)
    have hxj : x j = α * x i := by
      simp at hxl; linear_combination hxl
    obtain ⟨h1, h2, h3⟩ := hB x hxj
    have h_eq_hyp_9622 : eval x (pderiv i G) = 0 := by simpa [hxd] using h3
    apply hx0
    apply polynomial_rings_eq_of_mvpoly_poly_lem_560 ℂ (RingHom.id ℂ) x h1
    intro m
    by_cases hmi : m = i
    · subst hmi; exact h_eq_hyp_9622
    by_cases h_le_hyp_3750 : m = j
    · subst h_le_hyp_3750; exact hxd
    rw [combinatorics_graph_eq_lem_6102 hij hik hjk hmi h_le_hyp_3750]; exact h2
  have IsPolyCoeffNatDegLePred6 : p.natDegree ≤ δ := by
    have := aeval_natDegree_le (m := δ) (n := 1) G hG.totalDegree_le
      (fun l => Polynomial.C (w l) + Polynomial.C (e l) * Polynomial.X) (fun l => by compute_degree)
    simpa using this
  calc T.card ≤ p.roots.toFinset.card := by
        apply Finset.card_le_card
        intro t ht
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def, heval]
        exact hT t ht
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ δ := IsPolyCoeffNatDegLePred6

end Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.ConvexMeasureNs706.CombinatoricsGraphNs472
