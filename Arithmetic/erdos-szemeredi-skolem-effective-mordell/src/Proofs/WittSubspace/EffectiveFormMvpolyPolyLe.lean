module
public import Proofs.WittSubspace.EffectiveFormDefsWittMvpolyPoly

public section

noncomputable section
namespace Arithmetic2.CurveReduction.EffectiveForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V.EffectiveForm

private theorem mvpoly_poly_le_lem_296 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem PlaquetteModels.witt_subspace_prop_lem_722 {ι : Type} [Fintype ι] [DecidableEq ι] {𝒟 : PlaquetteModels ι}
    {g g' : ℕ} (h : 𝒟.Sized2 g) (hg : g ≤ g') : 𝒟.Sized2 g' where
  card_le := h.card_le.trans hg
  bounded l := ⟨(h.bounded l).1.trans hg, fun k => mvpoly_poly_le_lem_296 ((h.bounded l).2 k) hg⟩
  pos := h.pos
  val_fld_5412 := mvpoly_poly_le_lem_296 h.val_fld_5412 hg
  val_fld_3670 := h.val_fld_3670
  val_fld_4492 := h.val_fld_4492

private theorem abs_le_lem_1848 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (x : ℕ) : 11 * x + 2 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  rcases x with _ | x
  · norm_num
  · have h3 : 11 * (x + 1) + 2 ≤ (x + 1 + 2) ^ 3 := by
      ring_nf
      nlinarith [Nat.zero_le (x ^ 3), Nat.zero_le (x ^ 2)]
    exact h3.trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem combinatorics_graph_le_lem_1434 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem witt_subspace_le_lem_294 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  refine monotone_nat_of_le_succ (f := fun n => G^[n] b) (fun n => ?_) h
  rw [Function.iterate_succ_apply']
  exact combinatorics_graph_le_lem_1434 hG _

private theorem witt_subspace_le_lem_38 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 9 * G g + 2 ≤ G' g :=
  calc 9 * G g + 2 ≤ 11 * G g + 2 := by omega
    _ ≤ G^[2] g := abs_le_lem_1848 hL.1          _
    _ ≤ G^[99] g := witt_subspace_le_lem_294 hL.1         (by norm_num) g
    _ ≤ G' g := hL.2 g

private theorem combinatorics_graph_le_lem_700 {G G' : ℕ → ℕ} (hL : Lift G G') (g a : ℕ) :
    G ((g + 1) * (a + 1)) + (G ((g + 1) * (a + 1)) + (9 * G g + 2)) ≤ G' (g + a) := by
  have hg : G g ≤ G ((g + 1) * (a + 1)) := hL.1.1 (by nlinarith)
  have h1 : (g + 1) * (a + 1) ≤ G (g + a) :=
    calc (g + 1) * (a + 1) ≤ (g + a + 2) ^ 2 := by nlinarith
      _ ≤ (g + a + 2) ^ (g + a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (g + a) := hL.1.2 _
  calc _ ≤ 11 * G ((g + 1) * (a + 1)) + 2 := by omega
    _ ≤ G (G ((g + 1) * (a + 1))) := abs_le_lem_1848     hL.1 _
    _ ≤ G^[3] (g + a) := hL.1.1 (hL.1.1 h1)
    _ ≤ G^[99] (g + a) := witt_subspace_le_lem_294 hL.1           (by norm_num) _
    _ ≤ G' (g + a) := hL.2 _

private theorem witt_subspace_le_of_prime_lem_8 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {κ : Type}
    {dep : κ → ℕ} {ω : κ → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : IsSubmoduleAbsLePred p dep K ω γ ≤ IsSubmoduleAbsLePred p dep K ω γ' :=
  fun _ hQ => (supp_iff_lem_50 (p := p)).2 fun a ha => ((supp_iff_lem_50 (p := p)).1 hQ a ha).trans h

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type}

private theorem witt_subspace_eq_of_mvpoly_poly_lem_64 (hC : IsMvpolyPolyPrimeLePred46) (f : MvPolynomial ι ℤ) (n : ℕ) :
    mvpolyPolySubmoduleDef_26 p K (f ^ n) = mvpolyPolySubmoduleDef_26 p K f ^ n := by
  rw [(hC p K ι (f ^ n)).2.1, (hC p K ι f).2.1, map_pow, map_pow]

private theorem coeff_eq_of_mvpoly_poly_lem_306 (hC : IsMvpolyPolyPrimeLePred46) (x : ArtinGaloisNs1088 p ι K) (f : MvPolynomial ι ℤ) :
    ev K _ x (mvpolyPolySubmoduleDef_26 p K f) = (aeval x f).coeff 0 ^ p := by
  rw [mvpolyPolySubmoduleDef_26, map_pow, (hC p K ι f).2.2 K x 0 two_pos]

private theorem witt_subspace_mem_lem_136 (hC : IsMvpolyPolyPrimeLePred46) (u : ι) :
    mvpolyPolySubmoduleDef_26 p K (X u) ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) K 1 1 := by
  have h0 := ((hC p K ι (X u)).1 1 1 1 (totalDegree_X u).le zero_le_one fun _ => le_rfl).1
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simpa [mvpolyPolySubmoduleDef_26, hp] using abs_mem_lem_232 h0 p

theorem witt_subspace_eq_lem_2266 : MatrixLinearNs2436 := by
  intro hC hRS G G' hL h_le_hyp_12420 hN ι _ _ 𝒟 g hg
  obtain ⟨hS, hrel, h_step_hyp_5298, -⟩ := h_le_hyp_12420 ι 𝒟 g hg
  refine ⟨9 * G g + 2, witt_subspace_le_lem_38 hL g, fun a => ?_⟩
  obtain ⟨e, he, hNF⟩ := hN ι 𝒟 ((g + 1) * (a + 1)) (PlaquetteModels.witt_subspace_prop_lem_722 hg (by nlinarith))
  refine ⟨e, G ((g + 1) * (a + 1)) + (9 * G g + 2),
    (Nat.add_le_add_right he _).trans (combinatorics_graph_le_lem_700 hL g a),
    fun p _ K _ _ _ hp u τ t₀ γ P R x₀ hτ h_mem_hyp_1184 hP hR hV hx₀ coeff_ne_zero_of_val_lem => ?_⟩
  have h_step_hyp_51974 : ∀ x : ArtinGaloisNs1088 p ι K, IsWittMvpolyPropPred (Set.range 𝒟.rel) 𝒟.E x →
      IsWittMvpolyPropPred (Set.range 𝒟.rel) 𝒟.matrix_linear_eq_lem_128 x := by
    rintro x ⟨hx, hxE⟩
    obtain ⟨q, hq⟩ := hg.val_fld_3670
    refine ⟨hx, fun h0 => hxE ?_⟩
    rw [hq, map_mul, WittVector.mul_coeff_zero, h0, zero_mul]
  have hx₁ := h_step_hyp_51974 x₀ hx₀
  have h_step_hyp_47934 : (wittMvpolyPolyDef_30 p K 𝒟.matrix_linear_eq_lem_128).coeff 0 ≠ 0 := fun h => hx₁.2 (by
    rw [← (hC p K ι 𝒟.matrix_linear_eq_lem_128).2.2 K x₀ 0 two_pos, h, map_zero])
  obtain ⟨𝒯, hT⟩ := hRS ι _ 𝒟.rel 𝒟.matrix_linear_eq_lem_128 (G g) hS (fun l => (hrel l).1) h_step_hyp_5298.1 p K hp h_step_hyp_47934
  have h_le_hyp_8424 : ((a * g : ℕ) : ℝ) ≤ G ((g + 1) * (a + 1)) := by
    exact_mod_cast (by nlinarith : a * g ≤ (g + 1) * (a + 1)).trans (combinatorics_graph_le_lem_1434 hL.1 _)
  have IsPolyCoeffNatDegLePred6 : ∀ Q ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) K 1 g,
      𝒯 (Q ^ a) ∈ IsSubmoduleAbsLePred p _ K 1 ((G ((g + 1) * (a + 1)) + (9 * G g + 2) : ℕ) : ℝ) := by
    intro Q hQ
    refine witt_subspace_le_of_prime_lem_8 p K ?_
      (hT.degree 1 1 _ zero_le_one (fun _ => by simp) _ (abs_mem_lem_232 hQ a))
    push_cast at h_le_hyp_8424 ⊢
    linarith
  have hu := witt_subspace_mem_lem_136 p K hC u
  have hA : P ^ a - mvpolyPolySubmoduleDef_26 p K (X u) ^ a * R ^ a ∈
      IsSubmoduleAbsLePred p (fun _ : ι => 2) K 1 ((g + 1) * (a + 1) : ℕ) := by
    refine Submodule.sub_mem _ (witt_subspace_le_of_prime_lem_8 p K ?_ (abs_mem_lem_232 hP a))
      (witt_subspace_le_of_prime_lem_8 p K ?_ (witt_subspace_mem_lem_190 (abs_mem_lem_232 hu a) (abs_mem_lem_232 hR a)))
    · push_cast
      nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    · push_cast
      nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have h_step_hyp_14332 := hT.null _ _ (hNF p K _ hA fun x hx => by
    rw [map_sub, map_mul, map_pow, map_pow, map_pow, coeff_eq_of_mvpoly_poly_lem_306 p K hC, aeval_X, hV x hx, mul_pow,
      sub_self])
  have key : 𝒯 (mvpolyPolySubmoduleDef_26 p K 𝒟.E ^ e * (P ^ a - mvpolyPolySubmoduleDef_26 p K (X u) ^ a * R ^ a)) =
      mvpolyPolySubmoduleDef_26 p K 𝒟.E ^ e * (𝒯 (P ^ a) - mvpolyPolySubmoduleDef_26 p K (X u) ^ a * 𝒯 (R ^ a)) := by
    rw [← witt_subspace_eq_of_mvpoly_poly_lem_64 p K hC 𝒟.E e, hT.prop_fld_1914, map_sub, ← witt_subspace_eq_of_mvpoly_poly_lem_64 p K hC (X u) a, hT.prop_fld_1914]
  refine ⟨𝒯 (P ^ a), 𝒯 (R ^ a), hT.degree τ t₀ _ ((hτ u).1.trans (hτ u).2) hτ _ (abs_mem_lem_232 h_mem_hyp_1184 a),
    IsPolyCoeffNatDegLePred6 P hP, IsPolyCoeffNatDegLePred6 R hR, key ▸ h_step_hyp_14332, ?_⟩
  rw [hT.value x₀ hx₁, map_pow]
  exact mul_ne_zero (pow_ne_zero _ hx₁.2) (pow_ne_zero _ coeff_ne_zero_of_val_lem)

end Arithmetic2.CurveReduction.EffectiveForm
