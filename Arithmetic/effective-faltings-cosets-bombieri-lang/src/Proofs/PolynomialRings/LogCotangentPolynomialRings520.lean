module
public import Proofs.PolynomialRings.LogCotangentDerivSumEq
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyPred166
public import Proofs.PolynomialRings.LogCotangentSumEq904
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyNePart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace PolynomialRingsNs1118
variable {T : PolynomialRingsNs1094 ρ} {t : ℕ} {E : PolynomialRingsNs1118 T t}

theorem PolynomialRingsNs66.polynomial_rings_prop_lem_520 (hF : PolynomialRingsNs1744) (hρ : Homogeneous2 ρ) (hT : ∀ j, T.IsChart j) (D : E.PolynomialRingsNs66) :
    E.IsMvpolyPolyExistsPred324 := by
  classical
  obtain ⟨n, ρ', h_le_hyp_10960, hV, hC⟩ := D.MvpolyPolyMvpolyStruct20 hρ hT
  let G := D.group hT hV hC
  obtain ⟨o, e, h0⟩ := G.cover (0 : E.ArtinGaloisNs1088 k)
  obtain ⟨-, M, cF, hhom, h_integral_hyp_2, h_exists_hyp_124⟩ := hF k (cardDef_44 r t) (Fin n) ρ' G o e h0
  have hinv : ∀ a l, ∃ (P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (κ : Fin t → k),
      D.IsMvpolyPolyPropPred166 cF a l P κ := fun a l => D.schemes_curves_exists_lem_292 hT hV hC h0 h_exists_hyp_124 a l
  choose P κ h_step_hyp_34086 using hinv
  choose D₀ h_eq_hyp_3386 using fun (a c : Fin (cardDef_44 r t + 1)) (m : Fin (r + 1)) =>
    mvpoly_poly_ne_zero_lem_298 (k := k) c (fun m => artinGaloisDef_50 r t (index r t c).1 m (index r t c).2.2)
      (P a (index r t c).2.1 m)
  let d := Finset.univ.sup fun p : Fin (cardDef_44 r t + 1) × Fin (cardDef_44 r t + 1) × Fin (r + 1) =>
    D₀ p.1 p.2.1 p.2.2
  have hd : ∀ a c m, D₀ a c m ≤ d := fun a c m =>
    Finset.le_sup (f := fun p : Fin (cardDef_44 r t + 1) × Fin (cardDef_44 r t + 1) × Fin (r + 1) =>
      D₀ p.1 p.2.1 p.2.2) (Finset.mem_univ (a, c, m))
  choose MatrixLinearNs1188 h_log_height_le_hyp_16 h_step_hyp_55882 using fun a c m => h_eq_hyp_3386 a c m d (hd a c m)
  let h_step_hyp_58796 : Fin (cardDef_44 r t + 1) → Fin (cardDef_44 r t + 1) → Fin (cardDef_44 r t + 1) →
      MvPolynomial (Fin (cardDef_44 r t + 1)) k := fun a c l =>
    if IsPolynomialRingsIffPred10 r t c then cF a c l * MvPolynomial.X c ^ (d + 1)
    else mvpolyPolyMvpolyDef_74 c d (MatrixLinearNs1188 a c) (κ a (index r t c).2.1) l * MvPolynomial.X c ^ M
  have h_step_hyp_46074 : ∀ c : Fin (cardDef_44 r t + 1), artinGaloisDef_50 r t (index r t c).1 (index r t c).2.1 (index r t c).2.2 = c :=
    fun c => (index r t).symm_apply_apply c
  have h_step_hyp_260 : ∀ l : Fin (r + 1), IsPolynomialRingsIffPred10 r t (artinGaloisDef_50 r t l l none) := fun l => by
    simp [IsPolynomialRingsIffPred10]
  have hint : ∀ {L : Type} [Field L] [Algebra k L] {x : Fin (cardDef_44 r t + 1) → L},
      Interior (IsPolynomialRingsIffPred8 r t) x → ∃ b₀, x (artinGaloisDef_50 r t b₀ b₀ none) ≠ 0 := by
    rintro L _ _ x ⟨c, hc, hx⟩
    obtain ⟨b₀, rfl⟩ := (polynomial_rings_iff_lem_530 c).1 ((polynomial_rings_iff_lem_200 c).1 hc)
    exact ⟨b₀, hx⟩
  have coeff_ne_zero_of_val_lem : ∀ {L : Type} [Field L] [Algebra k L] {x : Fin (cardDef_44 r t + 1) → L}, (∀ i, aeval x (ρ' i) = 0) →
      Interior (IsPolynomialRingsIffPred8 r t) x → ∀ {c}, x c ≠ 0 → ∀ ε, x (artinGaloisDef_50 r t (index r t c).2.1 (index r t c).2.1 ε) ≠ 0 := by
    intro L _ _ x hx hI c hc ε
    obtain ⟨b₀, hb₀⟩ := hint hI
    exact D.polynomial_rings_ne_zero_lem_102 hT h_le_hyp_10960 hC hx hb₀ hc ε
  have hvc : ∀ {L : Type} [Field L] [Algebra k L] (a c : Fin (cardDef_44 r t + 1))
      (x y : Fin (cardDef_44 r t + 1) → L), IsPolynomialRingsIffPred10 r t c → x c ≠ 0 →
      logValue (M + (d + 1)) (h_step_hyp_58796 a c) (IsPolynomialRingsIffPred8 r t c) c x y = logValue M (cF a c) ∅ c x y := by
    intro L _ _ a c x y hc hxc
    rw [(polynomial_rings_iff_lem_200 c).2 hc, ← polynomial_rings_eq_of_mvpoly_poly_lem_616 (cF a c) (d + 1) hxc]
    congr 1
    funext l
    simp only [h_step_hyp_58796, if_pos hc]
  have h_step_hyp_914 : ∀ {L : Type} [Field L] [Algebra k L] (a c : Fin (cardDef_44 r t + 1))
      (x y : Fin (cardDef_44 r t + 1) → L), ¬ IsPolynomialRingsIffPred10 r t c → x c ≠ 0 →
      logValue (M + (d + 1)) (h_step_hyp_58796 a c) (IsPolynomialRingsIffPred8 r t c) c x y =
        logValue (d + 1) (mvpolyPolyMvpolyDef_74 c d (MatrixLinearNs1188 a c) (κ a (index r t c).2.1)) (IsPolynomialRingsIffPred8 r t c) c x y := by
    intro L _ _ a c x y hc hxc
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_616 (mvpolyPolyMvpolyDef_74 c d (MatrixLinearNs1188 a c) (κ a (index r t c).2.1)) M hxc, add_comm M]
    congr 1
    funext l
    simp only [h_step_hyp_58796, if_neg hc]
  have zmodDef_48 : ∀ {L : Type} [Field L] [Algebra k L] {x y : Fin (cardDef_44 r t + 1) → L},
      Arithmetic2.AmpleCotangent.Tangent2 ρ' x y → Interior (IsPolynomialRingsIffPred8 r t) x → ∀ a c, x c ≠ 0 →
      logValue (M + (d + 1)) (h_step_hyp_58796 a c) (IsPolynomialRingsIffPred8 r t c) c x y =
        logValue M (cF a (artinGaloisDef_50 r t (index r t c).2.1 (index r t c).2.1 none)) ∅
          (artinGaloisDef_50 r t (index r t c).2.1 (index r t c).2.1 none) x y := by
    intro L _ _ x y hxy hI a c hxc
    by_cases hc : IsPolynomialRingsIffPred10 r t c
    · have hcc : artinGaloisDef_50 r t (index r t c).2.1 (index r t c).2.1 none = c := by
        obtain ⟨h1, h2⟩ := hc
        conv_rhs => rw [← h_step_hyp_46074 c]
        rw [h1, h2]
      rw [hcc, hvc a c x y hc hxc]
    · have hx : ∀ i, aeval x (ρ' i) = 0 := fun i => (hxy.2 i).1
      have hc' : x (artinGaloisDef_50 r t (index r t c).1 (index r t c).2.1 (index r t c).2.2) ≠ 0 := by rwa [h_step_hyp_46074 c]
      rw [h_step_hyp_914 a c x y hc hxc, polynomial_rings_prop_of_mvpoly_poly_lem_542 hc d (MatrixLinearNs1188 a c) _ y hxc (coeff_ne_zero_of_val_lem hx hI hxc none)
          (fun j => coeff_ne_zero_of_val_lem hx hI hxc _),
        polynomial_rings_prop_of_mvpoly_poly_lem_654 D hT h_le_hyp_10960 hC hhom h_integral_hyp_2 (h_step_hyp_34086 a (index r t c).2.1) hxy (coeff_ne_zero_of_val_lem hx hI hxc none) hc', h_step_hyp_46074 c]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [h_step_hyp_55882 a c m L x hxc]
      beta_reduce
      field_simp
      ring
  refine ⟨cardDef_44 r t, n, ρ', G, fun R _ _ => AddEquiv.refl _, o, e,
    ⟨M + (d + 1), cardDef_44 r t + 1, h_step_hyp_58796, IsPolynomialRingsIffPred8 r t, ?_, ?_, ?_, ?_⟩, rfl, h_le_hyp_10960, fun R S _ _ _ _ f P => rfl, h0,
    fun b => polynomial_rings_iff_lem_200 b, ?_⟩
  · intro a c l
    by_cases hc : IsPolynomialRingsIffPred10 r t c
    · simp only [h_step_hyp_58796, if_pos hc]
      exact (hhom a c l).mul (isHomogeneous_X_pow c (d + 1))
    · simp only [h_step_hyp_58796, if_neg hc]
      rw [add_comm M]
      exact (polynomial_rings_prop_of_mvpoly_poly_lem_316 c d (h_log_height_le_hyp_16 a c) _ l).mul (isHomogeneous_X_pow c M)
  · intro L _ _ x hx hI c hxc l hl
    rcases polynomial_rings_exists_lem_844 hl with rfl | ⟨j, rfl⟩
    · exact coeff_ne_zero_of_val_lem hx hI hxc none
    · exact coeff_ne_zero_of_val_lem hx hI hxc _
  · intro L _ _ x hx hI a c hxc
    by_cases hc : IsPolynomialRingsIffPred10 r t c
    · rw [hvc a c x x hc hxc]
      have h1 : ∑ l, aeval x (cF a c l) * x l = 0 := by simpa using congrArg (aeval x) (h_integral_hyp_2 a c)
      simp [logValue, h1]
    · rw [h_step_hyp_914 a c x x hc hxc, polynomial_rings_prop_of_mvpoly_poly_lem_542 hc d (MatrixLinearNs1188 a c) _ x hxc (coeff_ne_zero_of_val_lem hx hI hxc none)
        (fun j => coeff_ne_zero_of_val_lem hx hI hxc _)]
      rw [Finset.sum_eq_zero (fun m _ => by rw [show ∀ u v : L, u * v - v * u = 0 from fun u v => by ring,
          zero_div, mul_zero]),
        Finset.sum_eq_zero (fun j _ => by rw [div_self (coeff_ne_zero_of_val_lem hx hI hxc _), div_self (coeff_ne_zero_of_val_lem hx hI hxc none), sub_self,
          mul_zero]), add_zero]
  · intro L _ _ x y hxy hI a b b' hb hb'
    have hx : ∀ i, aeval x (ρ' i) = 0 := fun i => (hxy.2 i).1
    rw [zmodDef_48 hxy hI a b hb, zmodDef_48 hxy hI a b' hb',
      ← PolynomialRingsNs738.sum_eq_of_mvpoly_poly_lem_22 (hhom a _) (h_integral_hyp_2 a _) (coeff_ne_zero_of_val_lem hx hI hb none),
      ← PolynomialRingsNs738.sum_eq_of_mvpoly_poly_lem_22 (hhom a _) (h_integral_hyp_2 a _) (coeff_ne_zero_of_val_lem hx hI hb' none)]
    exact PolynomialRingsNs1094.sum_eq_lem_904 G h_le_hyp_10960 h_exists_hyp_124 hxy (coeff_ne_zero_of_val_lem hx hI hb none) (coeff_ne_zero_of_val_lem hx hI hb' none) (h_step_hyp_260 _) (h_step_hyp_260 _) a
  · intro R _ _ b x y P Q hP hQ
    show G.ArtinGaloisNs1958 (P - Q) o fun a => TrivSqZeroExt.inl (algebraMap k R (e a)) +
      TrivSqZeroExt.inr (∑ l, aeval x (h_step_hyp_58796 a b l) * y l)
    by_cases hb : IsPolynomialRingsIffPred10 r t b
    · have hxb : x b = 1 := by simpa using congrArg TrivSqZeroExt.fst (G.matrix_linear_iff_lem_538 hQ).1
      have h_eq_hyp_9734 : (fun a => TrivSqZeroExt.inl (algebraMap k R (e a)) +
          TrivSqZeroExt.inr (∑ l, aeval x (h_step_hyp_58796 a b l) * y l) : Fin (cardDef_44 r t + 1) → DualNumber R) =
          fun a => TrivSqZeroExt.inl (algebraMap k R (e a)) + TrivSqZeroExt.inr (∑ l, aeval x (cF a b l) * y l) :=
        funext fun a => by simp only [h_step_hyp_58796, if_pos hb, map_mul, map_pow, aeval_X, hxb, one_pow, mul_one]
      rw [h_eq_hyp_9734]
      exact h_exists_hyp_124 R b x y P Q hP hQ
    · by_cases hR : Subsingleton R
      · have : Subsingleton (DualNumber R) :=
          ⟨fun u v => TrivSqZeroExt.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
        have h := h_exists_hyp_124 R b x y P Q hP hQ
        convert h using 1
      · rw [not_subsingleton_iff_nontrivial] at hR
        have : Nontrivial (DualNumber R) :=
          ⟨⟨0, 1, fun h => zero_ne_one (α := R) (by simpa using congrArg TrivSqZeroExt.fst h)⟩⟩
        exact absurd (G.schemes_curves_mem_lem_198 hQ) hb

end PolynomialRingsNs1118
end Corollaries.LogCotangent
