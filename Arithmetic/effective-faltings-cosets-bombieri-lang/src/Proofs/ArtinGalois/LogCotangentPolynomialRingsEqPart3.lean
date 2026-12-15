module
public import Proofs.ArtinGalois.LogCotangentMatrixLinearNs902
public import Proofs.ArtinGalois.ArtinGaloisNs266ArtinGaloisMvpoly
public import Proofs.PolynomialRings.ArtinGaloisNs266PolynomialRingsEq
public import Proofs.ArtinGalois.ArtinGaloisNs266PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace ArtinGaloisNs266
variable (S : MatrixLinearNs708) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_434 {w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E} {x y : Fin (S.r + 1) → S.E}
    {u : S.E} (h : (fun l => eval x (w l)) = u • y) {F : MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ}
    (hF : F.IsHomogeneous d) : eval x (bind₁ w F) = u ^ d * eval y F := by
  change aeval x (bind₁ w F) = u ^ d * aeval y F
  have h' : (fun i => aeval x (w i)) = u • y := h
  rw [aeval_bind₁, h', polynomial_rings_eq_of_mvpoly_poly_lem_662 hF]

variable {S}
variable {ζ : Fin (S.r + 1) → K₀} {x : Fin (S.r + 1) → S.E} {J : AddSubgroup (S.G.CoreArithmeticNs62 K₀ × S.G.CoreArithmeticNs62 S.E)}

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_262
    (matrix_eq_zero_lem_168 : ∀ (Q : S.G.CoreArithmeticNs62 K₀) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.ConvexMeasureNs74 (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.CoreArithmeticNs62 S.E, q.ConvexMeasureNs74 (fun l => eval x (a l)) ∧ (Q, q) ∈ J) (c : S.G.CoreArithmeticNs62 S.E) :
    (S.const K₀ c, c) ∈ J := by
  obtain ⟨b, hb, hcb⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.polynomial_rings_eq_lem_40 (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 c)
  have hc : (S.const K₀ c).ConvexMeasureNs74 fun l => aeval ζ (C (c.1.rep l)) := by
    simp only [aeval_C]
    exact S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 c)
  obtain ⟨q, hq, h_le_hyp_14648⟩ := matrix_eq_zero_lem_168 _ _ hc b hb (by simpa using hcb)
  have hq' : q.ConvexMeasureNs74 c.1.rep := by simpa using hq
  rwa [PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext hq' (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 c)] at h_le_hyp_14648

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_142
    (matrix_eq_zero_lem_168 : ∀ (Q : S.G.CoreArithmeticNs62 K₀) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.ConvexMeasureNs74 (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.CoreArithmeticNs62 S.E, q.ConvexMeasureNs74 (fun l => eval x (a l)) ∧ (Q, q) ∈ J)
    {Z : S.G.CoreArithmeticNs62 K₀} {p : S.G.CoreArithmeticNs62 S.E} (IsConvexMeasureExistsPred82 : Z.ConvexMeasureNs74 ζ) (hp : p.ConvexMeasureNs74 x) {o : Fin (S.r + 1)} (hΛ : S.ω.Λ o = ∅)
    (hxo : x o = 1) : (Z, p) ∈ J := by
  obtain ⟨q, hq, h_le_hyp_14648⟩ := matrix_eq_zero_lem_168 Z (fun l => X l) (by simpa using IsConvexMeasureExistsPred82) o hΛ (by simp [hxo])
  have hq' : q.ConvexMeasureNs74 x := by simpa using hq
  rwa [PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext hq' hp] at h_le_hyp_14648

end ArtinGaloisNs266

open ArtinGaloisNs266 in
theorem artin_galois_eq_lem_7370 : ArtinGaloisNs266 := by
  intro _ _ SL matrix_linear_exists_lem_1118 AC S K _ _ _ _ P _ S₀ G₀ h_eq_hyp_2056 hG₀ o e he h0
  classical
  obtain ⟨IsMatrixMemPred2, _, _, _, _, Y, hY, h_mem_hyp_274⟩ := h_eq_hyp_2056.2.2.2
  have h_step_hyp_43258 : S.artinGaloisDef_1462 Y = S₀ := artin_galois_eq_lem_8914 S h_mem_hyp_274
  have h_step_hyp_18690 : S.CoreArithmeticNs3258 Y Y := AC S IsMatrixMemPred2 IsMatrixMemPred2 Y Y hY (by
    rw [h_step_hyp_43258, ← h_mem_hyp_274]
    exact (S.matrix_linear_iff_lem_322 Y Y).2 fun q d _ h => h)
  obtain ⟨K₀, _, _, _, _, Z, IsConvexMeasureExistsPred82, h_step_hyp_15630⟩ := hG₀.2.2.2
  have h_step_hyp_6802 : S.artinGaloisDef_1462 Z = G₀ := artin_galois_eq_lem_8914 S h_step_hyp_15630
  obtain ⟨m, hm, h_le_hyp_11988⟩ := MatrixLinearNs708.PolynomialRingsNs1150.abs_ne_zero_of_finrank_lem S hG₀
  have h_le_hyp_6046 : S₀ ≤ G₀ := fun s hs => by
    obtain ⟨s', -, rfl⟩ := h_eq_hyp_2056.2.2.1 m hm s hs
    exact h_le_hyp_11988 s' (AddSubgroup.mem_top s')
  have h_le_hyp_940 : S₀ ≤ S.artinGaloisDef_1462 Z := h_step_hyp_6802 ▸ h_le_hyp_6046
  have hloc : ∀ p, p ∈ G₀ → Z.Specialises S.E p := fun p hp => by
    have : p ∈ S.abelianHeightsDef_224 Z := by rw [h_step_hyp_15630]; exact hp
    exact this
  have h_diff_hyp : Z.Specialises S.E (0 : S.G.CoreArithmeticNs62 S.E) := hloc 0 G₀.zero_mem
  have he1 : e o = 1 := he.2.1
  have hro : Z.1.rep o ≠ 0 := PolynomialRingsNs1216.CoreArithmeticNs62.Specialises.matrix_linear_ne_zero_lem_18 h_diff_hyp (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 Z) h0
    (by rw [he1]; exact one_ne_zero)
  set ζ : Fin (S.r + 1) → K₀ := fun l => Z.1.rep l / Z.1.rep o with h_step_hyp_40152
  have hζ : Z.ConvexMeasureNs74 ζ := by
    have := (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 Z).smul (inv_ne_zero hro)
    convert this using 1
    funext l
    simp [h_step_hyp_40152, div_eq_inv_mul]
  have h_step_hyp_19058 : ζ o = 1 := div_self hro
  have hgen : IntermediateField.adjoin S.E (Set.range ζ) = ⊤ := MatrixLinearNs708.CoreArithmeticNs18.artin_galois_eq_lem_5068 S IsConvexMeasureExistsPred82 hζ h_step_hyp_19058
  obtain ⟨n, Ψ, hn, h_step_hyp_45106, h_mem_hyp_2240, h_step_hyp_54738, h_step_hyp_8658, h_step_hyp_52944, h_mem_hyp_2138⟩ := separable_sum_mem_of_ncard_lem S SL Y hY h_step_hyp_18690 Z IsConvexMeasureExistsPred82
  have hInv : ∀ s ∈ S₀, ∀ f : K₀ ≃ₐ[S.E] K₀,
      S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ s →
      S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Ψ = Ψ :=
    fun s hs f hf => polynomial_rings_prop_lem_362 S Y hY h_step_hyp_18690 S₀ h_mem_hyp_274 h_eq_hyp_2056.2.2.1 Z IsConvexMeasureExistsPred82 h_le_hyp_940 Ψ h_step_hyp_8658 h_step_hyp_52944 h_mem_hyp_2138 hs f hf
  obtain ⟨d, a, ha, h_step_hyp_48078⟩ := mvpoly_poly_exists_lem_130 S hgen h_step_hyp_19058 Ψ
  obtain ⟨l₀, h_step_hyp_59886, hl₀⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.polynomial_rings_eq_lem_40 h_step_hyp_48078
  obtain ⟨g₀, hg₀, x₀, hx₀, -, h_step_hyp_21102⟩ := artin_galois_exists_of_mvpoly_poly_lem_38 S hζ h_step_hyp_19058 (ha l₀) hl₀
  have h_mem_hyp_4322 : g₀ ∈ G₀ := by rw [h_step_hyp_15630] at hg₀; exact hg₀
  obtain ⟨τ, hτ⟩ := MatrixLinearNs708.CoreArithmeticNs18.core_arithmetic_prop_lem_1742 S IsConvexMeasureExistsPred82
  set σ : K₀ ≃ₐ[S.E] K₀ := τ (.ofAdd ⟨g₀, by rw [h_step_hyp_6802]; exact h_mem_hyp_4322⟩)
  have h_step_hyp_32206 : S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ g₀ := hτ _
  obtain ⟨J₀, h_step_hyp_57096, h_step_hyp_62214, h_step_hyp_8660⟩ := mvpoly_poly_exists_lem_240 S hζ h_step_hyp_19058 h0 he1 h_diff_hyp
  obtain ⟨w, h_step_hyp_25176, hw0⟩ := mvpoly_poly_eq_lem_332 S hζ h_step_hyp_19058 h0 he1 h_diff_hyp g₀
  have h_eq_hyp_3724 := artin_galois_eq_of_mvpoly_poly_lem_320 S hζ (σ : K₀ →ₐ[S.E] K₀) (by rw [h_step_hyp_32206]; exact h_step_hyp_25176) ha h_step_hyp_48078
  rw [zero_add] at hw0
  obtain ⟨u, hu, h_step_hyp_61118⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 hx₀ hw0
  have h_step_hyp_11710 : eval e (bind₁ w (a l₀)) ≠ 0 := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_434 S h_step_hyp_61118 (ha l₀)]
    exact mul_ne_zero (pow_ne_zero _ hu) h_step_hyp_21102
  obtain ⟨h_step_hyp_24138, -, h_step_hyp_12834⟩ := h_step_hyp_57096 _ _ h_eq_hyp_3724 l₀ h_step_hyp_59886 h_step_hyp_11710
  set Φ := S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Ψ - S.const K₀ h_step_hyp_24138 with h_step_hyp_9482
  have h_step_hyp_7622 : (Φ, (0 : S.G.CoreArithmeticNs62 S.E)) ∈ J₀ := by
    have := J₀.sub_mem h_step_hyp_12834 (polynomial_rings_mem_of_mvpoly_poly_lem_262 h_step_hyp_57096 h_step_hyp_24138)
    rwa [Prod.mk_sub_mk, sub_self] at this
  have h_mem_hyp_3772 : (Z, (0 : S.G.CoreArithmeticNs62 S.E)) ∈ J₀ := polynomial_rings_mem_of_mvpoly_poly_lem_142 h_step_hyp_57096 hζ h0 he.1 he1
  obtain ⟨f', h_step_hyp_11798, h_step_hyp_57050⟩ := h_step_hyp_62214 _ _ h_step_hyp_7622
  obtain ⟨c, hc, hce⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 h0 h_step_hyp_57050
  obtain ⟨N, hN⟩ : ∃ N, ∀ l, (f' l).totalDegree ≤ N :=
    ⟨Finset.univ.sup fun l => (f' l).totalDegree, fun l => Finset.le_sup (f := fun l => (f' l).totalDegree) (Finset.mem_univ l)⟩
  choose F hF h_step_hyp_55528 using fun l => mvpoly_poly_eq_lem_2184 (f' l) o N (hN l)
  set f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l => C c⁻¹ * F l with h_step_hyp_24744
  have hfh : ∀ l, (f l).IsHomogeneous N := fun l => (hF l).C_mul _
  have h_step_hyp_61302 : ∀ l, aeval ζ (f l) = algebraMap S.E K₀ c⁻¹ * aeval ζ (f' l) := fun l => by
    simp only [h_step_hyp_24744, map_mul, aeval_C, h_step_hyp_55528 l K₀ ζ h_step_hyp_19058]
  have hfe : ∀ l, eval e (f l) = e l := fun l => by
    have h1 := h_step_hyp_55528 l S.E e he1
    have h2 := congrFun hce l
    change eval e (F l) = eval e (f' l) at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    simp only [h_step_hyp_24744, eval_mul, eval_C, h1, h2, inv_mul_cancel_left₀ hc]
  have h_coeff_eq_hyp_20 : Φ.ConvexMeasureNs74 fun l => aeval ζ (f l) := by
    have := h_step_hyp_11798.smul (u := algebraMap S.E K₀ c⁻¹) (by simpa using hc)
    convert this using 1
    funext l
    simp [h_step_hyp_61302 l]
  have h_step_hyp_62382 : Φ - n • Z = S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (Ψ - n • Z) +
      S.const K₀ (n • g₀) - S.const K₀ h_step_hyp_24138 := by
    rw [h_step_hyp_9482, map_sub, map_nsmul, h_step_hyp_32206, map_nsmul (S.const K₀), smul_add]
    abel
  have h_step_hyp_29028 : S.CoreArithmeticNs3258 Y (Φ - n • Z) := by
    rw [h_step_hyp_62382, polynomial_rings_iff_lem_310 S]
    intro D
    have h1 := (polynomial_rings_iff_lem_310 S).1 (polynomial_rings_prop_lem_268 S h_step_hyp_45106 σ) D
    exact (h1.add (PolynomialRingsNs694.const _)).core_arithmetic_prop_lem_12 (PolynomialRingsNs694.const _)
  have prop_fld_1244 : (Φ - n • Z).Specialises S.E (0 : S.G.CoreArithmeticNs62 S.E) := by
    have := J₀.sub_mem h_step_hyp_7622 (J₀.nsmul_mem h_mem_hyp_3772 n)
    rw [Prod.smul_mk, nsmul_zero, Prod.mk_sub_mk, sub_zero] at this
    exact h_step_hyp_8660 _ _ this
  have h_step_hyp_18208 : ∀ q : S.G.CoreArithmeticNs62 S.E, (Φ - n • Z).Specialises S.E q → q ∈ S₀ := fun q hq => by
    have h := matrix_linear_exists_lem_1118 S IsMatrixMemPred2 K₀ Y (Φ - n • Z) hY h_step_hyp_29028 q hq 0 prop_fld_1244
    rw [sub_zero, h_step_hyp_43258] at h
    exact h
  have hΦinv : ∀ s (hs : s ∈ S₀), S.G.map S.homogeneous
      (((τ (.ofAdd ⟨s, h_le_hyp_940 hs⟩) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Φ = Φ := by
    intro s hs
    set h_matrix_hyp_54 : K₀ ≃ₐ[S.E] K₀ := τ (.ofAdd ⟨s, h_le_hyp_940 hs⟩)
    have h_mem_hyp_4058 : S.G.map S.homogeneous ((h_matrix_hyp_54 : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ s := hτ _
    have h_step_hyp_13226 : S.G.map S.homogeneous ((σ.symm : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z - S.const K₀ g₀ := by
      have h := artin_galois_eq_lem_98 S σ Z
      rw [h_step_hyp_32206, map_add, combinatorics_graph_eq_lem_32] at h
      exact eq_sub_of_add_eq h
    have hconj : S.G.map S.homogeneous
        (((σ.trans (h_matrix_hyp_54.trans σ.symm) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z =
        Z + S.const K₀ s := by
      simp only [polynomial_rings_eq_lem_5828, h_step_hyp_32206, map_add, h_mem_hyp_4058, h_step_hyp_13226, map_sub, combinatorics_graph_eq_lem_32]
      abel
    have h := hInv s hs _ hconj
    simp only [polynomial_rings_eq_lem_5828] at h
    have h' := congrArg (S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k)) h
    rw [matrix_linear_eq_of_mvpoly_poly_lem_572] at h'
    rw [h_step_hyp_9482, map_sub, h', combinatorics_graph_eq_lem_32]
  refine ⟨n, f, hn, hfe, fun p hp x hx hxo h_step_hyp_5410 => ?_⟩
  have h_step_hyp_57490 := hloc p hp
  obtain ⟨J, hJ1, -, val_fld_5744⟩ := mvpoly_poly_exists_lem_240 S hζ h_step_hyp_19058 hx hxo h_step_hyp_57490
  obtain ⟨p', hp', h_step_hyp_29916⟩ := hJ1 Φ f h_coeff_eq_hyp_20 o he.1 h_step_hyp_5410
  refine ⟨p', hp', ?_, fun s hs y hy hyo h_step_hyp_58810 => ?_⟩
  · have h_step_hyp_49800 := polynomial_rings_mem_of_mvpoly_poly_lem_142 hJ1 hζ hx he.1 hxo
    have := J.sub_mem h_step_hyp_29916 (J.nsmul_mem h_step_hyp_49800 n)
    rw [Prod.smul_mk, Prod.mk_sub_mk] at this
    exact h_step_hyp_18208 _ (val_fld_5744 _ _ this)
  · obtain ⟨w', h_step_hyp_50924, h_step_hyp_13208⟩ := mvpoly_poly_eq_lem_332 S hζ h_step_hyp_19058 hx hxo h_step_hyp_57490 s
    have h_mem_hyp_4058 : S.G.map S.homogeneous
        (((τ (.ofAdd ⟨s, h_le_hyp_940 hs⟩) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z =
        Z + S.const K₀ s := hτ _
    have h_cont_hyp_218 := artin_galois_eq_of_mvpoly_poly_lem_320 S hζ _ (by rw [h_mem_hyp_4058]; exact h_step_hyp_50924) hfh h_coeff_eq_hyp_20
    rw [hΦinv s hs] at h_cont_hyp_218
    obtain ⟨v, core_arithmetic_eq_lem_15176, hvy⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 hy h_step_hyp_13208
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ l, eval x (bind₁ w' (f l)) = v ^ N * eval y (f l) := fun l => polynomial_rings_eq_of_mvpoly_poly_lem_434 S hvy (hfh l)
    obtain ⟨q, hq, h_le_hyp_14648⟩ := hJ1 Φ _ h_cont_hyp_218 o he.1 (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact mul_ne_zero (pow_ne_zero _ core_arithmetic_eq_lem_15176) h_step_hyp_58810)
    have h0q := J.sub_mem h_le_hyp_14648 h_step_hyp_29916
    rw [Prod.mk_sub_mk, sub_self] at h0q
    have hqp : q = p' := sub_eq_zero.1 (polynomial_rings_eq_zero_lem_498 S (val_fld_5744 _ _ h0q))
    have hq' := hq.smul (inv_ne_zero (pow_ne_zero N core_arithmetic_eq_lem_15176))
    have h_eq_hyp_9734 : (fun l => eval y (f l)) = (v ^ N)⁻¹ • fun l => eval x (bind₁ w' (f l)) := by
      funext l
      simp only [matrix_linear_eq_of_mvpoly_poly_lem_12, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero N core_arithmetic_eq_lem_15176)]
    rw [← hqp, h_eq_hyp_9734]
    exact hq'

end Corollaries.LogCotangent
