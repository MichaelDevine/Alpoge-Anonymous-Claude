module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart11
public import Proofs.PolynomialRings.MatrixLinearNs708PolynomialRingsLe
import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs474
open MvPolynomial Arithmetic2.V.EffectiveForm

variable (S : MatrixLinearNs708)

private theorem mvpoly_poly_eq_lem_1484 (c : S.G.CoreArithmeticNs62 S.E) : S.const S.E c = c :=
  (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 c)).ext
    (by simpa using PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 c)

private def mvpolyPolyDef_1306 (j : Fin S.G.n) (c : Fin (S.r + 1) → S.E) (l : Fin (S.r + 1)) :
    MvPolynomial (Fin (S.r + 1)) S.E :=
  aeval (Sum.elim X fun i => C (c i)) (S.G.law j l)

private theorem polynomial_rings_eq_lem_4766 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L]
    (j : Fin S.G.n) (c : Fin (S.r + 1) → S.E) (l : Fin (S.r + 1)) (v : Fin (S.r + 1) → L) :
    aeval v (mvpolyPolyDef_1306 S j c l) = aeval (Sum.elim v fun i => algebraMap S.E L (c i)) (S.G.law j l) := by
  change ((aeval v).restrictScalars S.k) (mvpolyPolyDef_1306 S j c l) = _
  rw [mvpolyPolyDef_1306, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext s
  cases s <;> simp

theorem polynomial_rings_prop_lem_514 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : PolynomialRingsNs54 G) (h_ne_zero_hyp_832 : PolynomialRingsNs1600 G)
    {g m : ℕ} {θ : S.k} (hS : S.PolynomialRingsNs1340 g θ) (hgm : g ≤ m) {Ω : Type} [Field Ω] [CharZero Ω]
        [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)} {ξ : Fin
        (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.PolynomialRingsNs1212 g P o ξ T) {x : S.G.CoreArithmeticNs62 S.E} {w : Fin
        (S.r + 1) → S.E}
    (hx : x.ConvexMeasureNs74 w) (hgen : General (G^[6] m) ξ T w) {u : S.G.CoreArithmeticNs62 S.E} {c : Fin (S.r + 1) → S.E}
        (hu : u.ConvexMeasureNs74 c)
    (hc : ∀ l, Exceptional m fun _ : Unit => c l)
        (hxu : x + u ∈ S.abelianHeightsDef_224 P) : u ∈ S.artinGaloisDef_1462 P := by
  classical
  have hR : PolynomialRingsNs10.WittSubspaceNs60 G := hT.1.2.1
  have hr : S.r + 1 ≤ g := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1
  have hyT : AlgebraicIndependent ℚ fun t : T => ξ t :=
    (S.artin_galois_iff_lem_510 _).1 hP.2.2.1
  set c' := (-u).1.rep
  have h_eq_hyp_6240 : (-u).ConvexMeasureNs74 c' := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _
  obtain ⟨j, l₀, hj⟩ := S.G.complete S.E x (-u) w c' hx h_eq_hyp_6240
  have hj' : aeval w (mvpolyPolyDef_1306 S j c' l₀) ≠ 0 := by
    rw [polynomial_rings_eq_lem_4766]
    simpa using hj
  have h_step_hyp_23062 : (x + u).ConvexMeasureNs74 fun l => aeval w (mvpolyPolyDef_1306 S j c' l) := by
    have h : (x - -u).ConvexMeasureNs74 fun l => aeval (Sum.elim w c') (S.G.law j l) :=
      S.G.sound S.E x (-u) w c' hx h_eq_hyp_6240 j l₀ hj
    rw [sub_neg_eq_add] at h
    convert h using 2 with l
    rw [polynomial_rings_eq_lem_4766]
    simp
  have h_step_hyp_2456 : aeval ξ (mvpolyPolyDef_1306 S j c' l₀) ≠ 0 := fun h0 => hj' (hgen.1 _ h0)
  have h_mem_hyp_3996 : (S.const Ω (-u)).ConvexMeasureNs74 fun l => algebraMap S.E Ω (c' l) :=
    S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ h_eq_hyp_6240
  have hη : (P + S.const Ω u).ConvexMeasureNs74 fun l => aeval ξ (mvpolyPolyDef_1306 S j c' l) := by
    have coeff_ne_zero_of_val_lem : aeval (Sum.elim ξ fun l => algebraMap S.E Ω (c' l)) (S.G.law j l₀) ≠ 0 := by
      rwa [← polynomial_rings_eq_lem_4766]
    have h : (P - S.const Ω (-u)).ConvexMeasureNs74 fun l =>
        aeval (Sum.elim ξ fun l => algebraMap S.E Ω (c' l)) (S.G.law j l) :=
      S.G.sound Ω P _ ξ _ hP.2.1 h_mem_hyp_3996 j l₀ coeff_ne_zero_of_val_lem
    rw [map_neg, sub_neg_eq_add] at h
    convert h using 2 with l
    exact polynomial_rings_eq_lem_4766 S j c' l ξ
  have hcs : ∀ l, AlgOfSize m (fun t : T => ξ t) (algebraMap S.E Ω (c l)) := by
    intro l
    obtain ⟨H, hH, hb, hz⟩ := hc l
    refine ⟨rename (fun _ : Unit => (none : Option T)) H, fun h => hH ?_, hb.rename _, ?_⟩
    · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h, map_zero])
    · rw [aeval_rename]
      have : ((fun o : Option T => o.elim (algebraMap S.E Ω (c l)) fun t : T => ξ t) ∘
          fun _ : Unit => (none : Option T)) = algebraMap S.E Ω ∘ fun _ => c l := rfl
      rw [this, aeval_algebraMap_apply, hz, map_zero]
  have h_eq_hyp_2742 : (S.const Ω u).ConvexMeasureNs74 fun l => algebraMap S.E Ω (c l) := S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ hu
  obtain ⟨-, b, -, hb, hbs⟩ := MatrixLinearNs708.polynomial_rings_exists_lem_542 S hR hG (hS.mono hgm) hyT hP.2.1 h_eq_hyp_2742
    (fun l => (hP.2.2.2 l).mono hgm) hcs
  have hr' : S.r + 1 ≤ G^[3] m := hr.trans (hgm.trans (hG.core_arithmetic_le_lem_262 3 m))
  have hle : G (G^[3] m) ≤ G^[6] m := by
    rw [← Function.iterate_succ_apply' G 3 m]
    exact hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
  have h_step_hyp_34948 : P.Specialises S.E (P + S.const Ω u) :=
    h_ne_zero_hyp_832 S (G^[3] m) Ω Ω P o ξ T hr' (hP.mono (hgm.trans (hG.core_arithmetic_le_lem_262 3 m))) (Fin (S.r + 1)) ξ T w
      (by simpa using hr') hP.2.2.1 (hgen.mono hle) (P + S.const Ω u) (x + u)
      (fun l => mvpolyPolyDef_1306 S j c' l) b hη h_step_hyp_23062 hb hbs hxu
  rw [S.artin_galois_iff_lem_514]
  intro p hp
  have h := MatrixLinearNs708.ArtinGaloisNs1294.matrix_linear_prop_lem_350 S hp u
  rw [mvpoly_poly_eq_lem_1484] at h
  exact PolynomialRingsNs1216.CoreArithmeticNs62.Specialises.trans h_step_hyp_34948 h

end Corollaries.LogCotangent.PolynomialRingsNs474
