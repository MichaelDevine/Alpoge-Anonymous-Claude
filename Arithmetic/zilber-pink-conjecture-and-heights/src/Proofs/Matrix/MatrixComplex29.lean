import Proofs.Matrix.MatrixDetSubmoduleEq25
import Proofs.Padic.PadicPolyMatrixEq12
import Proofs.Measure.MeasurableMeasureIntegrable162

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.MatrixComplexNs8
open Matrix

theorem aux_sym_2757 (ad : aux_sym_6929.coprimeNormDef) : auxDef_6537 := fun D _ β m ω c =>
  ((aux_sym_6929.aux_sym_4990.aux_iff_lem_718.1 ((((ad D).2.1 3 _ (by norm_num)).2 dvd_rfl).1 ⟨β, m, rfl⟩).1.1).2 ω c).symm

theorem move (tr : aux_sym_10278.aux_sym_10769) (cn : aux_sym_10665.auxDef_10560) (aux_sym_6198 : aux_sym_10665.subalgebraComplexDef_3) (lv : F.aux_sym_3085) : subgroupComplexDef_5 := by
  intro D y₁ m
  have e := aux_eq_lem_7414 D y₁ m
  obtain ⟨-, -, -, h, j, -, aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := tr (auxDef_9739 D y₁ m) D (1 : aux_sym_5046 D.n ℝ) ⟨rank_one.trans (Fintype.card_fin _), rfl,
    fun x : aux_sym_3583 D.n ℝ => show (1 : aux_sym_5046 D.n ℝ) * aux_sym_6671.ad D.L ℝ x = aux_sym_6671.ad D.L ℝ ((1 : aux_sym_5046 D.n ℝ) *ᵥ x) * (1 : aux_sym_5046 D.n ℝ) by simp, (congrArg (· ∈ D.X) (one_mulVec y₁)).mpr m⟩
  obtain ⟨𝓜, M⟩ := (aux_sym_6198 (auxDef_9739 D y₁ m)).1
  have z (y) (p : y ∈ D.X) : j y ≠ 0 := fun z => by
    obtain ⟨C, c, g, -⟩ := (cn (auxDef_9739 D y₁ m)).2.2.2.2
    exact (g y (e.ge p)).1.ne (by rw [← (aux_sym_4350 y (e.ge p)).1, z]; simp)
  refine ⟨fun y => (j y)⁻¹, fun y p => inv_ne_zero (z y p), fun Γ l k f a => ⟨(M _).1 (mul_mem (pow_mem ((M _).2 aux_sym_7167) k) ((M f).2
    ⟨(show (fun x => f ((1 : aux_sym_5046 D.n ℝ) *ᵥ x)) = f from funext fun x => congrArg f (one_mulVec x)) ▸ (h f).1 a.1.1, e.symm ▸ a.1.2⟩)),
    fun (γ : aux_sym_5527 D.n) g (y : aux_sym_3583 D.n ℝ) p => ?_⟩⟩
  have r := (cn D).2.2.1 γ (((lv D 3).1 γ).1 (l g)).1
  have aux_sym_5151 (h : aux_sym_5046 D.n ℝ) (r : aux_sym_10665.aux_sym_4497 D h) (G : aux_sym_5046 D.n ℂ) (s : h.map Complex.ofReal = G) :
      D.aux_sym_9256 G y * j y = j (h *ᵥ y) * (auxDef_9739 D y₁ m).aux_sym_9256 G y := by
    subst s
    exact (congrArg (fun x => aux_sym_10278.aux_sym_10170 D h x * j y) (one_mulVec y)).symm.trans
      ((aux_sym_725 h h (show h * (1 : aux_sym_5046 D.n ℝ) = (1 : aux_sym_5046 D.n ℝ) * h by simp)).2.2 r y p)
  have q := (inv_mul_eq_iff_eq_mul₀ (z _ (r.2 y (e.le p)))).2 (((eq_mul_inv_iff_mul_eq₀ (z y (e.le p))).2
    (aux_sym_5151 _ r (γ.1.map (Int.cast : ℤ → ℂ)) (Matrix.ext fun _ _ => Complex.ofReal_intCast _))).trans (mul_assoc _ _ _))
  exact (congrArg ((j (aux_sym_47 γ y))⁻¹ ^ k * ·) (a.2 γ g y (e.le p))).trans ((mul_assoc _ _ _).symm.trans ((congrArg (· * f y)
    ((mul_pow _ _ k).symm.trans ((congrArg (· ^ k) q).trans (mul_pow _ _ k)))).trans (mul_assoc _ _ _)))

theorem aux_lem_21176 (hc : Lie.aux_sym_8163) (co : Lie.AuxNs2224) (ad : aux_sym_6929.coprimeNormDef) (tr : aux_sym_10278.aux_sym_10769) (cn : aux_sym_10665.auxDef_10560) (aux_sym_6198 : aux_sym_10665.subalgebraComplexDef_3) (lv : F.aux_sym_3085) : complexDef_209 :=
  aux_lem_31912 hc co (move tr cn aux_sym_6198 lv) (aux_lem_27602 hc co (aux_sym_2757 ad))
end aux_sym_6671.aux_sym_2639.MatrixComplexNs8
