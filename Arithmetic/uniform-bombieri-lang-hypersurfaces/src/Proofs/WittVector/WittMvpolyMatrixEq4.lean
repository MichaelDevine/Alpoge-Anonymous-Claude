module
public import Proofs.WittVector.WittMvpolyMatrix6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5276
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.V.aux_sym_309

namespace AuxNs4936

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

omit [Fact p.Prime] in
theorem coeff_eq_lem_25 (hn : 0 < n) (x : aux_sym_3628 p ι K) (l : ι) :
    ev K (fun _ : ι => n) x ((aux_sym_3790 p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [aux_sym_3790, WittVector.coeff_mk]
  simp only [hn, ↓reduceDIte]
  exact aeval_X _ _

omit [Fact p.Prime] in
theorem of_mvpoly_lem_300 (hn : 0 < n) (x : aux_sym_3628 p ι K) (f : MvPolynomial ι K) :
    ev K (fun _ : ι => n) x (aux_sym_2528 p (fun _ : ι => n) K f) = aeval (fun l => (x l).coeff 0 ^ p ^ (n - 1)) f := by
  have hc : (ev K (fun _ : ι => n) x).comp (aux_sym_2528 p (fun _ : ι => n) K) =
      aeval (fun l => (x l).coeff 0 ^ p ^ (n - 1)) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, aux_sym_2528, aeval_X, map_pow, aeval_X, coeff_eq_lem_25 hn]
  exact DFunLike.congr_fun hc f

theorem witt_coeff_of_mvpoly_lem_4 (hn : 0 < n) (x : aux_sym_3628 p ι K) {α : Type} (g : α → ι) (P : MvPolynomial α (WittVector p K)) :
    ev K (fun _ : ι => n) x ((eval₂ (WittVector.map C) (fun l => aux_sym_3790 p (fun _ : ι => n) K (g l)) P).coeff 0) =
      (eval (fun l => x (g l)) P).coeff 0 := by
  have hl := eval₂_comp_left ((ev K (fun _ : ι => n) x : AuxStruct4 K (fun _ : ι => n) →+* K).comp WittVector.constantCoeff)
    (WittVector.map C) (fun l => aux_sym_3790 p (fun _ : ι => n) K (g l)) P
  have hr := eval₂_comp_left (WittVector.constantCoeff (p := p) (R := K)) (RingHom.id _) (fun l => x (g l)) P
  simp only [RingHom.comp_apply, WittVector.constantCoeff_apply] at hl hr
  refine hl.trans (Eq.trans ?_ hr.symm)
  congr 1
  · ext a
    simp [WittVector.map_coeff, ev]
  · funext l
    exact coeff_eq_lem_25 hn x (g l)

theorem coeff_ne_zero_of_mvpoly_finsupp_lem {σ μ : Type} {mon : μ → σ →₀ ℕ} {κ : ℕ}
    (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) {f : MvPolynomial σ K} (hf : f ≠ 0)
    (hh : f.IsHomogeneous κ) : (fun j => f.coeff (mon j)) ≠ 0 := by
  obtain ⟨s, hs⟩ := ne_zero_iff.1 hf
  have hd : Finsupp.degree s = κ := by
    by_contra aux_sym_8036
    exact hs (hh.coeff_eq_zero aux_sym_8036)
  obtain ⟨j, rfl⟩ := hsurj s hd
  exact fun hc => hs (congrFun hc j)

theorem sum_ne_zero_lem_8 [CharP K p] {μ : Type} [Fintype μ] [DecidableEq μ] (m : ℕ) (Y : Matrix μ μ K)
    (hY : Y.det ≠ 0) {c : μ → K} (hc : c ≠ 0) : ∃ b, ∑ j, c j * Y b j ^ p ^ m ≠ 0 := by
  have : ExpChar K p := ExpChar.prime (Fact.out)
  set h_step_35280 := (iterateFrobenius K p m).mapMatrix Y
  have aux_sym_6395 : h_step_35280.det ≠ 0 := by
    rw [← RingHom.map_det, iterateFrobenius_def]
    exact pow_ne_zero _ hY
  by_contra aux_sym_3246
  push Not at aux_sym_3246
  refine aux_sym_6395 (Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hc, funext fun b => ?_⟩)
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← aux_sym_3246 b]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  simp [h_step_35280, iterateFrobenius_def]

end AuxNs4936

open AuxNs4936 in
theorem aux_lem_25401 : AuxNs4936 := by
  intro p _ K α β σ μ _ _ _ _ n d κ a' E den mon h G x hn h_step_16576 hsurj hh hx
  have h_step_36098 : ∀ f, ev K _ x (aux_sym_2528 p (fun _ : auxDef_117 α β μ × Fin d => n) K f) =
      aeval (fun l => (x l).coeff 0 ^ p ^ (n - 1)) f := of_mvpoly_lem_300 hn x
  have hx' : ∀ i, (x (.inr (.inl 1), i)).coeff 0 ≠ 0 ∧ (eval (fun l => x (.inl (.inl l), i)) (den i)).coeff 0 ≠ 0 ∧
      (x (.inr (.inl 3), i)).coeff 0 ≠ 0 ∧
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ≠ 0 := by
    intro i
    have hi := hx i
    rw [← WittVector.constantCoeff_apply, map_mul, map_mul, map_mul, RingHom.map_det] at hi
    simp only [mul_ne_zero_iff, WittVector.constantCoeff_apply] at hi
    refine ⟨hi.1.1.1, hi.1.1.2, hi.1.2, ?_⟩
    convert hi.2 using 2
    ext b j
    rfl
  have aux_sym_10077 : ∀ i, ∃ b, ∑ j, (h i).coeff (mon j) * (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ (n - 1) ≠ 0 :=
    fun i => sum_ne_zero_lem_8 (n - 1) _ (hx' i).2.2.2 (coeff_ne_zero_of_mvpoly_finsupp_lem hsurj (hh i).1 (hh i).2)
  choose b hb using aux_sym_10077
  refine ⟨b, ?_⟩
  simp only [wittMvpolyFinsetDef_2, wittMvpolyProdDef, auxDef_7583, wittMvpolyCoeffDef_4, mvpolyCoeffSumDef_16, map_mul, map_prod, map_pow, map_sum, map_smul,
    h_step_36098, aeval_X, smul_eq_mul, witt_coeff_of_mvpoly_lem_4 hn x]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (mul_ne_zero ?_ ?_))
    (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (pow_ne_zero _ (hb i))
      (Finset.prod_ne_zero_iff.2 fun i' _ => pow_ne_zero _ (pow_ne_zero _ (hx' i').2.2.1)))
  · exact pow_ne_zero _ (hx' i).1
  · exact pow_ne_zero _ (hx' i).2.1

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5276
