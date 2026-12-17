import Proofs.MvPolynomial.MvpolyMatrixSubmoduleDefs4
import Proofs.MvPolynomial.MvpolyMatrixDetLe45
import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4730.MatrixSubmoduleNs2
open Matrix Complex aux_sym_6671.H aux_sym_6671.aux_sym_298 aux_sym_6671.aux_sym_298.aux_sym_2706 aux_sym_6671.L Kronecker
open aux_sym_9078.aux_sym_5475 (aux_sym_4540 aux_sym_9513 aux_sym_1133 deriv_eq_lem_19)

def pull {g g₀ : AuxStruct92} {p : Type} [Fintype p] [DecidableEq p] (R : MatrixComplexStruct g₀ p) (π : aux_sym_5458 g →* aux_sym_5458 g₀) (f : complexDef_360 g → complexDef_360 g₀)
    (a : AnalyticOnNhd ℂ f g.X) (m : ∀ v ∈ g.X, f v ∈ g₀.X ∧ ∀ γ, f (auxDef_2809 γ v) = auxDef_2809 (π γ) (f v)) : MatrixComplexStruct g p where
  ρ := R.ρ.comp π
  K v := R.K (f v)
  H v := R.H (f v)
  aux_sym_5420 := ⟨fun i j v h => (R.aux_sym_5420.1 i j _ (m v h).1).comp (a v h).restrictScalars,
    fun i j v h => (R.aux_sym_5420.2 i j _ (m v h).1).comp (a v h).restrictScalars⟩
  pos v h := ⟨(R.pos _ (m v h).1).1, fun w => by
    have h3 := (a v h).differentiableAt
    rw [deriv_eq_lem_19 (fun i j => (R.aux_sym_5420.2 i j _ (m v h).1).differentiableAt) (h3.restrictScalars ℝ),
      deriv_eq_lem_19 (fun i j => (R.aux_sym_5420.1 i j _ (m v h).1).differentiableAt) (h3.restrictScalars ℝ), (R.pos _ (m v h).1).2,
      h3.fderiv_restrictScalars ℝ]
    exact congrArg (fun z => _ * aux_sym_1133 ℝ R.K _ z) ((fderiv ℂ f v).map_smul I w).symm⟩
  inv γ v h := by rw [(m v h).2]; exact R.inv (π γ) _ (m v h).1
  aux_sym_6938 β h h' := R.aux_sym_6938 (f ∘ β) (a.comp h h') fun _ hu => (m _ (h' hu)).1

theorem aux_sym_4682 (aux_sym_6753 : auxDef_11976) (aux_sym_1338 : auxDef_6274) {D : AuxStruct54} {g : AuxStruct92} (R : aux_sym_7730 D g) (j : Bool) : ContinuousOn (R.pt j) g.X ∧
    ∃ H : MatrixComplexStruct g (Fin D.n), (∀ γ, H.ρ γ = (R.ρ j γ).1.1) ∧ ∀ v ∈ g.X, H.K v = (2 : ℝ) • ad D.L ℝ (R.pt j v) := by
  obtain ⟨c, hc⟩ := aux_sym_6753 D
  obtain ⟨a, ρ, aux_sym_4952, aux_sym_2464, aux_sym_3431, h₁, h₂⟩ := hc 3
  obtain ⟨H, r1, r2⟩ := aux_sym_1338 D c 3 a ρ aux_sym_4952 aux_sym_2464 h₁ h₂ aux_sym_3431
  obtain ⟨l, hl⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have b := fun v h => c.bij.2 _ (R.mem j v h).1
  have aux_sym_5420 : AnalyticOnNhd ℂ (fun v => c.cd (R.pt j v)) g.X := AnalyticOnNhd.congr g.op
    (fun v h => ((LinearMap.toContinuousLinearMap l).analyticAt _).comp (R.aux_sym_5420 j v h)) fun v h =>
      (congrArg l (b v h).2.2.symm).trans (LinearMap.congr_fun hl _)
  exact ⟨(c.aux_sym_5420.1.continuousOn.comp aux_sym_5420.continuousOn fun v h => (b v h).1).congr fun v h => (b v h).2.1.symm,
    pull H (R.ρ j) _ aux_sym_5420 fun v h => ⟨(b v h).1, fun γ => ((if_pos (b v h).1).trans ((aux_sym_3431.1 _ _).1.trans (by
      rw [(b v h).2.1, (R.mem j v h).2]))).symm⟩, fun γ => r1 _, fun v h => (r2 _).trans (by rw [(b v h).2.1])⟩

variable {D : AuxStruct54}
theorem aux_sym_472 {φ : Module.End ℝ (aux_sym_5046 D.n ℝ)} {Λ : Set (aux_sym_5046 D.n ℤ)} (h : ∀ y ∈ Λ, φ (aux_sym_7674 y) ∈ submoduleDef_133 Λ) : Stab φ Λ :=
  fun _ m => (Submodule.span_le (p := (submoduleDef_133 Λ).comap φ)).2 (Set.image_subset_iff.2 h) m
theorem aux_sym_4863 (γ : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_4062 (aux_sym_5088 γ) *ᵥ y = aux_sym_47 γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem aux_lem_32468 (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6849 : F.aux_sym_11004) (c2 : F.aux_sym_2246) {B : Set (aux_sym_3583 D.n ℝ)} {U : aux_sym_5898 D.n}
    (n : B.Nonempty) (h : ∀ y ∈ B, D.aux_sym_5787 U y ∧ B ⊆ D.aux_sym_179 U y) :
    ∃ Z, (∀ y ∈ B, y - Z ∈ aux_sym_4713 U) ∧ ∀ γ ∈ D.aux_sym_5807 3, aux_sym_47 γ '' B = B → aux_sym_47 γ Z = Z := by
  obtain ⟨y, m⟩ := n
  obtain ⟨W, aux_sym_3055, aux_sym_2416⟩ : ∃ W, IsLeast {V | ∀ y ∈ B, D.aux_sym_5787 V y ∧ B ⊆ D.aux_sym_179 V y} W :=
    ⟨sInf _, fun z k => ⟨⟨(h z k).1.1, aux_lem_26039 fun V a => (a z k).1.2.1, fun x b => aux_iff_lem_1676.2 fun V a =>
      (a z k).1.2.2 x (sInf_le a b)⟩, fun x b => ⟨(h x b).1.1, aux_iff_lem_1676.2 fun V a => ((a z k).2 b).2⟩⟩,
      fun _ => sInf_le⟩
  obtain ⟨V, v1, v2, v3⟩ := (aux_sym_5655 D W y).1 (aux_sym_3055 y m).1
  obtain ⟨a, a1, a2⟩ := (aux_sym_10256 D V y v2.1).2.2.1
  refine ⟨y - a, fun z k => ?_, fun γ g e => ?_⟩
  · rw [← sub_add]
    exact add_mem ((h y m).2 k).2 (aux_sym_2070.2 (v1.trans (aux_sym_2416 h)) a1)
  have k := fun z b => aux_sym_6849 D D _ W z ((lv D 3).2 γ (((lv D 3).1 γ).1 g).1) (aux_sym_3055 z b).1
  simp only [show (aux_sym_4062 (aux_sym_5088 γ)).mulVec = aux_sym_47 γ from funext (aux_sym_4863 γ)] at k
  have q := Submodule.eq_of_le_of_finrank_le (aux_sym_2416 (a := W.map (aux_sym_5088 γ).mulVecLin) fun z b => by
    obtain ⟨z', b', rfl⟩ := e.ge b
    exact ⟨(k z' b').1, e.ge.trans ((Set.image_mono (aux_sym_3055 z' b').2).trans (k z' b').2.1.le)⟩) (Submodule.finrank_map_le _ _)
  have f := (c2 D V y γ g v2 (by
    rw [v3, (k y m).2.1, ← q]
    exact Set.ext fun x => and_congr_right fun _ => by
      rw [← sub_add_sub_cancel x (aux_sym_47 γ y) y, (aux_sym_4713 W).add_mem_iff_left ((aux_sym_3055 y m).2 (e.le ⟨y, m, rfl⟩)).2])).2
  exact (aux_sym_4863 γ _).symm.trans ((aux_lem_31391 (W := LinearMap.eqLocus (aux_sym_4062 (aux_sym_5088 γ)).mulVecLin .id)).2
    (fun z b => (eq_of_matrix_lem_481 _ z).trans (congrArg aux_sym_8218 (f z b))) a2)

theorem aux_sym_425 (u1 : aux_sym_4540) (aux_sym_8753 : aux_sym_9513) (aux_sym_1338 : auxDef_6274) : auxDef_1000 := by
  intro lv aux_sym_10256 aux_sym_5655 aux_sym_6849 c2 aux_sym_6753 _ key mon D g R d e _ _ h S Γ aux_sym_5928 con four
  have aux_sym_4537 : ∀ p ∈ S, p.2.1 ∈ g.X := fun p m => (aux_sym_5928.mem p m).2 1 (one_mem Γ)
  choose aux_sym_1771 H r1 r2 using aux_sym_4682 aux_sym_6753 aux_sym_1338 R
  have aux_sym_741 : Continuous (ad D.L ℝ) := (aux_sym_5248 D.L ℝ).continuous_of_finiteDimensional
  have mv : ∀ (γ : Γ), ∀ p ∈ S, ∀ j, R.pt j (p.1, aux_sym_5466 γ.1 p.2).2.1 = aux_sym_47 (aux_sym_74 R Γ j γ).1 (R.pt j p.2.1) :=
    fun γ p m j => (R.mem j _ (aux_sym_4537 p m)).2 γ
  refine ⟨fun τ m => ⟨m.2, fun γ => ⟨map_mem_closure (f := fun (τ : Bool → aux_sym_3583 D.n ℝ) j => aux_sym_47 (aux_sym_74 R Γ j γ).1 (τ j))
    (continuous_pi fun j => continuous_const.matrix_mulVec (continuous_apply j)) m.1 ?_, fun j =>
      (((lv D 3).1 _).1 (aux_sym_74 R Γ j γ).2).1.2.le ⟨_, m.2 j, rfl⟩⟩⟩, (con.isPreconnected.image _ (continuousOn_pi.2 fun j =>
        (aux_sym_1771 j).comp (continuous_fst.comp continuous_snd).continuousOn aux_sym_4537)).subset_closure (Set.subset_inter subset_closure
        (Set.image_subset_iff.2 fun p m j => (R.mem j _ (aux_sym_4537 p m)).1)) Set.inter_subset_left,
    fun j γ => four γ γ.2 j, fun i j Λ aux_sym_1850 τ m τ' m' => aux_sym_472 fun y k => ?_, ?_⟩
  · rintro _ ⟨p, m, rfl⟩
    exact ⟨_, aux_sym_5928.aux_sym_940 γ γ.2 p m, funext (mv γ p m)⟩
  · refine (submoduleDef_133 Λ).closed_of_finiteDimensional.closure_subset (map_mem_closure₂ (f := fun τ τ' : Bool → aux_sym_3583 D.n ℝ =>
      ad D.L ℝ (τ j - τ' j) * aux_sym_7674 y - aux_sym_7674 y * ad D.L ℝ (τ i - τ' i)) (by unfold Function.uncurry; fun_prop) m.1 m'.1 ?_)
    rintro _ ⟨p, a, rfl⟩ _ ⟨q, b, rfl⟩
    obtain ⟨R', s1, s2⟩ : ∃ R' : MatrixComplexStruct g (Fin D.n × Fin D.n), (∀ γ, R'.ρ γ = (H j).ρ γ ⊗ₖ ((H i).ρ γ⁻¹)ᵀ) ∧
        ∀ v, R'.K v = (H j).K v ⊗ₖ (1 : aux_sym_5046 D.n ℝ)ᵀ + (1 : aux_sym_5046 D.n ℝ) ⊗ₖ (-(H i).K v)ᵀ :=
      ⟨aux_sym_2441 (H j) (aux_decl_343 u1 aux_sym_8753 (H i)), fun γ => rfl, fun v => by rw [transpose_one]; rfl⟩
    have aux_sym_2730 := key g d e h S Γ aux_sym_5928 con _ R' (Submodule.span ℤ
      ((fun (z : aux_sym_5046 D.n ℤ) (y : Fin D.n × Fin D.n) => z y.1 y.2) '' Λ)) (fun γ c z t => (Submodule.span_le (p :=
        (Submodule.span ℤ ((fun (z : aux_sym_5046 D.n ℤ) (y : Fin D.n × Fin D.n) => z y.1 y.2) '' Λ)).comap
          (R'.ρ γ).mulVecLin)).2 (by
        rintro _ ⟨z, t, rfl⟩
        refine Submodule.subset_span ⟨_, aux_sym_1850 ⟨γ, c⟩ z t, funext fun x => ?_⟩
        rw [mulVecLin_apply, s1, r1, r1, map_inv]
        exact (eq_of_matrix_lem_402 _ _ z x).symm) t) p a q b _ (Submodule.subset_span ⟨y, k, rfl⟩)
    refine ((submoduleDef_133 Λ).smul_mem_iff (two_ne_zero' ℝ)).1 (submodule_mem_of_matrix_lem Λ (fun z => z) ?_)
    convert aux_sym_2730 using 1
    refine funext fun x => Eq.symm ?_
    show ((R'.K p.2.1 - R'.K q.2.1) *ᵥ fun x : Fin D.n × Fin D.n => aux_sym_7674 y x.1 x.2) x = _
    simp only [s2, sub_mulVec, add_mulVec, Pi.sub_apply, Pi.add_apply, eq_of_matrix_lem_402, fun j => r2 j _ (aux_sym_4537 p a),
      fun j => r2 j _ (aux_sym_4537 q b), aux_sym_6328, mul_one, one_mul, mul_neg, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  obtain ⟨U, t1, t2⟩ := mon D g R d e h S Γ false aux_sym_5928 con
  obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := aux_lem_32468 lv aux_sym_10256 aux_sym_5655 aux_sym_6849 c2 (con.nonempty.image _) fun y m => (t1 y m).imp_left And.left
  refine ⟨Z, fun γ => aux_sym_619 _ (aux_sym_74 R Γ false γ).2 (Set.Subset.antisymm ?_ ?_), fun Λ aux_sym_1850 τ m => aux_sym_472 fun y k => ?_⟩
  · rintro _ ⟨_, ⟨p, m, rfl⟩, rfl⟩
    exact ⟨_, aux_sym_5928.aux_sym_940 γ γ.2 p m, mv γ p m false⟩
  · rintro _ ⟨p, m, rfl⟩
    refine ⟨_, ⟨_, aux_sym_5928.aux_sym_940 _ γ⁻¹.2 p m, mv γ⁻¹ p m false⟩, ?_⟩
    rw [map_inv, aux_sym_47, aux_sym_47, mulVec_mulVec]
    exact (congrArg (· *ᵥ _) (aux_eq_lem_10532 _).1).trans (one_mulVec _)
  refine (aux_lem_31391 (W := (submoduleDef_133 Λ).comap ((LinearMap.mulRight ℝ (aux_sym_7674 y) - LinearMap.mulLeft ℝ (aux_sym_7674 y)) ∘ₗ aux_sym_5248 D.L ℝ))).2
    (fun x a => ?_) ((aux_sym_4713 U).closed_of_finiteDimensional.closure_subset (map_mem_closure
      (f := fun τ : Bool → aux_sym_3583 D.n ℝ => τ false - Z) (by fun_prop) m.1 ?_))
  · obtain ⟨n, c, γ, g1, g2⟩ := t2 x a
    have q : ∀ M : aux_sym_5046 D.n ℤ, (Rat.castHom ℝ).mapMatrix (M.map Int.cast) = (Int.castRingHom ℝ).mapMatrix M :=
      fun M => Matrix.ext fun _ _ => Rat.cast_intCast _
    have := congrArg (Rat.castHom ℝ).mapMatrix (g2 (y.map Int.cast))
    simp only [map_sub, map_mul, map_sum, map_rat_smul, q] at this
    show ad D.L ℝ (aux_sym_8218 x) * aux_sym_7674 y - aux_sym_7674 y * ad D.L ℝ (aux_sym_8218 x) ∈ submoduleDef_133 Λ
    rw [aux_eq_lem_11692]
    refine (congrArg (· ∈ submoduleDef_133 Λ) this).mpr (sum_mem fun i _ => Submodule.smul_of_tower_mem _ _
      (sub_mem ?_ (Submodule.subset_span ⟨y, k, rfl⟩)))
    obtain ⟨δ, b, e⟩ := g1 i
    rw [← map_mul, ← map_mul, ← e]
    exact Submodule.subset_span ⟨_, aux_sym_1850 ⟨δ, b⟩ y k, rfl⟩
  · rintro _ ⟨p, m, rfl⟩
    exact aux_sym_7014 _ ⟨p, m, rfl⟩

end aux_sym_6671.aux_sym_4730.MatrixSubmoduleNs2
