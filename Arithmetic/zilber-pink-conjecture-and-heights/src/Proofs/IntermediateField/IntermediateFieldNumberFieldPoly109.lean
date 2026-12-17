import Proofs.MvPolynomial.MvpolyMatrixFinrankLe4
import Proofs.General.AuxLemmas1646
import Proofs.Matrix.MatrixDetSubmodule55

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.aux_sym_4990
open Matrix Polynomial NumberField
open E (AuxStruct297)
open aux_sym_7836 (aux_sym_10647)
open W (aux_sym_816)
open aux_sym_10278 (aux_sym_9701)
theorem aux_lem_11321 (hO : aux_sym_2639.auxDef_3369) (hE : auxDef_10730) (hA : coprimeNormDef) : aux_sym_4729.AuxNs301.auxDef_11442 := by
  rintro hC D R₀ aux_sym_6930 h_step_31792 aux_sym_8675 _ h_step_44909 ⟨aux_sym_10075, _, hT⟩ ⟨aux_sym_2847, _, hR⟩ hf
  have fx : ∀ (F : AuxStruct297) [FiniteDimensional ℚ F] z, (∀ σ : aux_sym_5908, aux_sym_9214 F σ (.refl ℂ) → σ z = z) → z ∈ F := fun _ _ _ => AuxNs5499.aux_sym_1778
  obtain ⟨q₀, _, q0, hC⟩ : ∃ q ≤ aux_sym_4729.A 4 R₀, aux_sym_4729.AuxNs4961.aux_sym_2926 (fun h : aux_sym_2639.submoduleDef_43 => h D.n) q := ⟨_, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, hC D.n⟩
  obtain ⟨⟨aux_sym_10316, _, hD⟩, aux_sym_519, h_step_35810, hB⟩ := hf ((D.n + q₀ + 1) ^ (D.n + q₀ + 1)) (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  replace aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930 := le_trans aux_sym_8675 h_step_44909
  refine ⟨aux_sym_519, h_step_35810, (((aux_sym_10075 + 2) * aux_sym_2847 + 2) * aux_sym_10316 + 2) * aux_sym_519 + ((aux_sym_10075 + 2) * aux_sym_2847 + (((aux_sym_10075 + 2) * aux_sym_2847 + 2) * aux_sym_10316 + 2) * aux_sym_519) + 1, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun y U B am aux_sym_9054 aux_sym_4537 => ?_⟩
  obtain ⟨x, 𝔱, δ, tr, le⟩ := hT y U B am aux_sym_9054 aux_sym_4537
  obtain ⟨R, q, hq, aux_sym_638, dg, aux_sym_4713⟩ := hR _ _ _ _ _ _ _ tr
  obtain ⟨P0, r1, r2⟩ := complex_norm_iff_of_poly_lem (minpoly.ne_zero_of_finite ℚ δ) q0 aux_sym_4713
  obtain ⟨M, aux_sym_8077⟩ : ∃ M : AuxStruct297, M = .adjoin ℚ ((minpoly ℚ δ * (X ^ q₀ - C 1)).rootSet ℂ) := ⟨_, rfl⟩
  obtain ⟨⟨S, aux_sym_5370, hS⟩, fd, rk, cm⟩ := aux_sym_4696 (d := D.n + q₀) P0 (natDegree_mul_le.trans (by
    rw [natDegree_X_pow_sub_C]; omega)) aux_sym_638.pt.2.1 r2 aux_sym_8077
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ q₀ := ⟨_, Complex.isPrimitiveRoot_exp q₀ q0.ne'⟩
  have h_step_45437 : ζ ∈ M := aux_sym_8077 ▸ IntermediateField.subset_adjoin _ _ ((r1 ζ).2 (.inr hζ.pow_eq_one))
  have h_step_45514 (j) : matrixComplexDef_135 M (R.π j) := fun a c => aux_sym_8077 ▸ IntermediateField.adjoin.mono ℚ _ _ (fun z m => (r1 z).2 (.inl m)) ((aux_sym_638.pr j).2.2.1 a c)
  have h_step_3633 := hζ.ne_zero q0.ne'
  have h_step_47219 (k : ℤ) : IsIntegral ℤ (ζ ^ k) := IsIntegral.of_pow q0 (by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]; exact isIntegral_one)
  obtain ⟨F, h_step_53559, mF⟩ : ∃ F : AuxStruct297, F ≤ M ∧ ∀ z, z ∈ F ↔ z ∈ M ∧ star z = z := ⟨M ⊓ aux_sym_9391, inf_le_left, fun _ => Iff.rfl⟩
  have aux_sym_4532 {A : aux_sym_5046 D.n ℂ} (p : matrixComplexDef_135 M A) (r : A.map (starRingAut : aux_sym_5908) = A) : matrixComplexDef_135 F A := fun a c => (mF _).2 ⟨p a c, congrFun (congrFun r a) c⟩
  haveI : FiniteDimensional ℚ F := .of_injective (IntermediateField.inclusion h_step_53559).toLinearMap (IntermediateField.inclusion h_step_53559).injective
  haveI : NumberField F := ⟨⟩
  haveI : NumberField M := ⟨⟩
  have πs (j) : (R.π j).map (starRingAut : aux_sym_5908) = R.π (R.aux_sym_6568 j) := (aux_sym_638.pr j).2.2.2.2.1
  have aux_sym_6776 : aux_sym_13 𝔱 ≤ aux_sym_13 U := Submodule.span_mono (Set.image_mono le)
  have aux_sym_6682 {a} (m : a ∈ aux_sym_13 U) := eq_zero_of_submodule_lem_3 R (fun s p => aux_lem_21256 am.2.1 s (aux_sym_6776 p)) m
  obtain ⟨i⟩ : Nonempty (Fin R.m) := not_isEmpty_iff.1 fun e => h_step_31792.1 (aux_sym_3596 Complex.ofRealHom (((aux_sym_6671.L.aux_eq_zero_lem_300 D.mem
    (aux_eq_lem_4159 fun a => ((R.aux_sym_7358 _ (aux_lem_13630 R le_rfl e.elim)).1 _ (aux_lem_13630 R le_rfl e.elim)).trans (zero_mulVec a).symm))).trans (aux_decl_40 _).symm))
  obtain ⟨ε, hε, e1, e2, aux_sym_7858⟩ := aux_eq_lem_5733 R D.mem i
  have h_step_3313 {j} (h : ε *ᵥ R.z j = R.z j) : ε * R.π j = R.π j := aux_eq_lem_4159 fun a => by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((R.dec a).2 j)
    rw [← mulVec_mulVec, ← ht, mulVec_smul, h]
  have aux_sym_755 (σ : aux_sym_5908) (g : aux_sym_9214 F σ (.refl ℂ)) : ε * ε.map σ = ε := (aux_sym_7858 _ (aux_lem_18597 σ hε) 1 (by
    have p : (R.π i + R.π (R.aux_sym_6568 i)) *ᵥ R.z i = R.z i := by
      rw [add_mulVec, (R.aux_sym_3763 i).2.1, (R.aux_sym_3763 i).2.2.1 _ fun e => by have := aux_eq_lem_2659 R i i; rw [e, (R.co i).2.1] at this; omega, add_zero]
    have r : (R.π i + R.π (R.aux_sym_6568 i)).map σ = R.π i + R.π (R.aux_sym_6568 i) := eq_of_matrix_complex_lem_172 (aux_sym_4532 (A := R.π i + R.π (R.aux_sym_6568 i)) (fun a c => add_mem (h_step_45514 _ a c) (h_step_45514 _ a c)) (by
      rw [Matrix.map_add _ (map_add _), πs, πs, aux_lem_26011 R i, add_comm])) g
    rw [one_smul, ← p, mulVec_mulVec, ← r, ← aux_decl_370, mul_add, h_step_3313 e1, h_step_3313 e2])).trans (one_smul _ _)
  obtain ⟨D₁, Y, n1, hY, ⟨b⟩⟩ := hB F ε ⟨inferInstance, fun z m σ => ⟨(mF _).2 ⟨(cm z (h_step_53559 m) σ).1, by
      rw [← (cm z (h_step_53559 m) σ).2, ((mF z).1 m).2]⟩, ((mF z).1 m).2⟩⟩ ((LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion h_step_53559).toLinearMap) (IntermediateField.inclusion h_step_53559).injective).trans rk)
    (fun a c => fx F _ fun σ g => congrFun (congrFun (show ε.map σ = ε by
      rw [← aux_sym_755 σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm, aux_decl_370, aux_lem_16800, aux_lem_28480 D (aux_lem_18597 σ hε) hε, aux_sym_755 σ g,
        aux_sym_755 σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm]) a) c) (aux_sym_755 _ aux_lem_13693)
    (fun z => (R.aux_sym_3763 i).1 (by rw [← e1, z, zero_mulVec])) hε fun ω c => (aux_eq_lem_16549 R (fun s _ => c s) i).2.imp (aux_sym_7858 ω c)
  have aux_sym_8275 {A : aux_sym_5046 D.n ℂ} {u : Fin R.m → ℤ} (p : ∀ s ∈ aux_sym_13 𝔱, A *ᵥ s = s) (h : ∀ j, A *ᵥ R.z j = ζ ^ u j • R.z j) : AuxNs5577 q A := fun a c => by
    rw [sum_eq_lem_233 R p h, smul_add]
    refine IsIntegral.add ((isIntegral_natCast q).mul ?_) (sum_mem_of_matrix_complex_lem (fun j _ a c => ?_) a c)
    · rw [one_apply]; split_ifs; exacts [isIntegral_one, isIntegral_zero]
    · rw [smul_comm]; exact ((h_step_47219 _).sub isIntegral_one).mul ((aux_sym_638.pr j).2.1 a c)
  have : ∀ j, ∃ A : aux_sym_5566 D₁.n, (D₁.Hom D₁ A.1 ∧ aux_sym_10647 (Y * (q * Y)) A.1) ∧ ∀ a, (a ∈ U → A.1 *ᵥ aux_sym_7081 ℚ b.ι *ᵥ a = aux_sym_7081 ℚ b.ι *ᵥ a) ∧
      (A.1 *ᵥ aux_sym_7081 ℚ b.ι *ᵥ a = aux_sym_7081 ℚ b.ι *ᵥ a → R.π j *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = 0 ∨ R.z j ∈ aux_sym_13 U) := fun j => by
    obtain ⟨ν, n1, aux_sym_6544⟩ : ∃ ν, (R.z j ∉ aux_sym_13 U → ¬ (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · j)) ∧ ∀ k, R.z k ∈ aux_sym_13 U → (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · k) := by
      by_cases h : R.z j ∈ aux_sym_13 U
      · exact ⟨0, fun n => absurd h n, fun _ _ => by simp⟩
      · refine (hC _ (aux_lem_11134 R) (fun j k => R.A k j) _ j (fun j k => ((R.co k).2.2 j).2) (mt (hO _ _ _ R _ ⟨_, D.mem⟩ (aux_lem_21256 am.2.1)
          (fun k m => (aux_sym_6682 (aux_lem_7480 starRingAut m) _).resolve_left ?_) j) h)).imp fun ν p => ⟨fun _ => p.1, p.2⟩
        rw [← πs, ← aux_sym_192, (R.aux_sym_3763 k).2.1, ← aux_decl_40 (starRingAut : aux_sym_5908)]; exact mt (aux_sym_3596 _) (R.aux_sym_3763 k).1
    obtain ⟨t, g, t1, t2⟩ := aux_eq_lem_12749 R ν h_step_3633
    have h_step_23122 : ∀ s ∈ aux_sym_13 U, t.1 *ᵥ s = s := fun s m => aux_lem_13630 R (W := LinearMap.eqLocus t.1.mulVecLin .id) t1 fun k =>
      (aux_sym_6682 m k).imp_right fun p => (t2 k).trans (by rw [(hζ.zpow_eq_one_iff_dvd _).2 (aux_sym_6544 k p), one_smul]; rfl)
    obtain ⟨A, u⟩ := (hE _ _ _ _ _ b hε).2.1 t g (by
      rw [sum_eq_lem_233 R t1 t2]
      refine aux_sym_4532 (fun a c => add_mem (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) ?_) ?_
      · rw [Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (sub_mem (zpow_mem h_step_45437 _) (one_mem _)) (h_step_45514 k a c)
      · rw [Matrix.map_add _ (map_add _), aux_sym_341]
        refine congrArg _ ((map_sum (starRingAut : aux_sym_5908).mapMatrix _ _).trans ((Finset.sum_congr rfl fun k _ => Matrix.ext fun a c => ?_).trans
          (Equiv.sum_comp (aux_lem_26011 R).toPerm _)))
        have := congrFun (congrFun (πs k) a) c
        simp [← this, aux_eq_lem_2659, dotProduct, ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one q0.ne')])
    have fU : ∀ s ∈ aux_sym_13 U, aux_sym_9701 A.1 *ᵥ aux_sym_9701 (aux_sym_7081 ℚ b.ι) *ᵥ s = aux_sym_9701 (aux_sym_7081 ℚ b.ι) *ᵥ s := fun s m => eq_of_complex_lem_422 b fun σ => by
      rw [mulVec_mulVec, up b u, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, aux_sym_9285, ← aux_decl_370, ← (aux_iff_lem_718.1 g).2 _ hε, ← eq_of_complex_lem_505 σ s, ← aux_sym_192, ← aux_sym_192,
        ← mulVec_mulVec, h_step_23122 _ (aux_lem_7480 σ.symm m)]
    have rc {k l} (C : Matrix (Fin k) (Fin l) ℚ) (w) : Complex.ofRealHom ∘ aux_sym_816 C w = aux_sym_9701 C *ᵥ (Complex.ofRealHom ∘ w) :=
      (aux_sym_192 _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
    have aux_sym_4298 := b.aux_sym_10091.2.2.1.2.2.2.1 y am.1
    refine ⟨A, ⟨(((hA D₁).1 A u.1).2.1.1 (((hA D₁).1 A u.1).2.2 ⟨_, aux_sym_4298, ?_⟩)).2.2, aux_lem_30899 b u aux_sym_638.pt.2.1 (aux_sym_8275 t1 t2)
      (aux_sym_8275 (u := fun k => -(ν ⬝ᵥ (R.A · k))) (fun s m => aux_iff_lem_665.1 (inv_mem (aux_iff_lem_665.2 (t1 s m)))) fun k => ?_)⟩,
      fun a => ⟨fun m => aux_sym_3596 (Rat.castHom ℂ) (by rw [aux_sym_192, aux_sym_192]; exact fU _ (complex_iff_lem_88.2 m)), fun e => or_iff_not_imp_right.2 fun n => ?_⟩⟩
    · rwa [aux_sym_3596 Complex.ofRealHom (x := aux_sym_816 A.1 (aux_sym_816 _ y)) (y := aux_sym_816 _ y) (by
        rw [rc, rc]
        exact fU _ (aux_sym_6671.L.aux_lem_3956.2 fun φ => aux_sym_6671.L.aux_lem_33201.1 am.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))]
    · rw [_root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ h_step_3633), ← mulVec_smul, ← t2, mulVec_mulVec, t.inv_mul, one_mulVec]
    · have e' : t.1 *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = ε *ᵥ (Rat.castHom ℂ ∘ a) := by
        have p : b.J' * aux_sym_9701 (aux_sym_7081 ℚ b.ι) = ε := aux_sym_9285 b (.refl ℂ)
        rw [← p, ← mulVec_mulVec, mulVec_mulVec _ t.1, ← u.2, ← mulVec_mulVec]
        exact congrArg _ (by have := congrArg (Rat.castHom ℂ ∘ ·) e; simp only [aux_sym_192] at this; exact this)
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 ((R.dec (ε *ᵥ (Rat.castHom ℂ ∘ a))).2 j)
      have := congrArg (R.π j *ᵥ ·) e'
      simp only [mulVec_mulVec _ (R.π j) t.1] at this
      rw [← (aux_eq_lem_16549 R (fun s m => by rw [(aux_iff_lem_718.1 g).1, t1 s m]) j).1, ← mulVec_mulVec, ← hs, mulVec_smul, t2, smul_comm] at this
      rw [← hs]
      exact by_contra fun z => n1 n ((hζ.zpow_eq_one_iff_dvd _).1 (smul_left_injective ℂ z (this.trans (one_smul _ _).symm)))
  choose A a1 a2 using this
  have aux_sym_10091 := b.aux_sym_10091.2.2.1
  have h1 := aux_sym_9569 le_rfl hq
  have aux_sym_3415 := b.aux_sym_10091.2.1
  refine ⟨D₁, aux_sym_7081 ℚ b.ι, Y, Y * (q * Y), R.m, fun j => (A j).1, b.aux_sym_10091.1, n1, ⟨aux_sym_10091.1.imp fun _ p => ⟨p.1, p.2.1.trans aux_sym_3415, p.2.2⟩, aux_sym_10091.2⟩,
    aux_sym_1940 h1 (aux_sym_9569 (aux_sym_9569 h1 (hD M F S q rk aux_sym_5370 h_step_53559 hS)) hY), (a1 i).2.1, a1, fun a => ⟨fun m j => (a2 j a).1 m, fun h => complex_iff_lem_88.1 ?_⟩,
    aux_lem_26490 b hE hA hε⟩
  have m := aux_lem_13630 R aux_sym_6776 fun j => (a2 j a).2 (h j)
  obtain ⟨I, hI⟩ := aux_lem_32772 aux_sym_10091.2.1
  refine aux_lem_13630 R aux_sym_6776 fun j => or_iff_not_imp_right.2 fun n => ?_
  rw [← one_mulVec (_ *ᵥ _), ← aux_sym_341 (Rat.castHom ℂ), ← hI, aux_decl_370, ← mulVec_mulVec]
  refine (congrArg _ (eq_of_complex_lem_422 b fun σ => ?_)).trans (mulVec_zero _)
  have := (aux_sym_6682 (aux_lem_7480 σ m) j).resolve_right n
  rw [aux_sym_192, mulVec_mulVec, ← (aux_eq_lem_16549 R (fun s _ => aux_lem_18597 σ hε s) j).1, ← aux_sym_9285 b, show σ ∘ Rat.castHom ℂ ∘ a = Rat.castHom ℂ ∘ a from
    funext fun _ => map_ratCast σ _, ← mulVec_mulVec, ← mulVec_mulVec] at this
  exact this.trans (mulVec_zero _).symm
end aux_sym_6671.aux_sym_6929.aux_sym_4990
namespace aux_sym_6671.aux_sym_2639.AuxNs5617
open Matrix aux_sym_6671.Z.AuxNs34 aux_sym_8648
open aux_sym_6671.aux_sym_2902 (aux_sym_10111 aux_sym_3653)
open aux_sym_6671.aux_sym_10665.P (aux_sym_10662 aux_sym_324)
open aux_sym_6671.H (aux_sym_192)
open W (aux_sym_816)
open aux_sym_9078.F (aux_sym_4243)
theorem aux_lem_13347 (cn : aux_sym_10665.auxDef_10560) (ch : aux_sym_298.auxDef_11976) (aux_sym_10261 : auxDef_369) (al : auxDef_9491) (aux_sym_3657 : aux_sym_9078.F.aux_sym_5953) (p2 : aux_sym_9078.F.aux_sym_3199) (re : complexDef_209) (aux_sym_490 : auxDef_8517) (S : aux_sym_10109) :
    aux_sym_4729.AuxNs301.auxDef_3701 S := by
  rintro D n aux_sym_6930 cr aux_sym_8675 h_step_8502 _ ⟨c₁, _, ta⟩ ⟨c₂, _, r, z, aux_sym_5344⟩
  have aux_sym_2891 : W.auxDef_194 D := let ⟨_, _, _, _, _, _, _, _, d⟩ := cr; d.cut.aux_sym_10990.1
  obtain ⟨w₀, E₀, -⟩ := (aux_sym_5344 D 1 ((aux_sym_9261 D.L ℤ).det.natAbs + 3) 3 aux_sym_2891 (by omega) ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, rank_one.trans (Fintype.card_fin _), fun x => by simp, fun y m => Set.mem_of_eq_of_mem (aux_sym_1759 y) m, by
    push_cast; omega, fun v _ => Submodule.subset_span ⟨1, v, fun _ => by simp, by simp⟩⟩ three_pos dvd_rfl (by omega)).1
  have h_step_35850 : ((aux_sym_9261 D.L ℤ).det.natAbs + 3 + 2) ^ c₂ ≤ aux_sym_4729.A 9 aux_sym_6930 := by
    have := aux_sym_4729.AuxNs4961.det_le_lem_20 aux_sym_8675 h_step_8502
    exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675
  generalize ((aux_sym_9261 D.L ℤ).det.natAbs + 3 + 2) ^ c₂ = Δ at E₀ h_step_35850
  refine ⟨Δ + (3 + c₁ * 2) * D.n ^ 2 + (2 * n * w₀ + (c₁ + 3) * c₂) * W.aux_decl_190 D ^ 2, by
    have := (le_self_add.trans E₀.pos.2.2.2.2).trans h_step_35850
    have := h_step_8502.1
    have := (aux_sym_4729.AuxNs301.B.aux_le_lem_2449 D).trans this
    exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun y U B M₀ a d aux_sym_4537 m0 aux_sym_9946 => ?_⟩
  obtain ⟨D₁, ι, X, N, s, τ, s₁, n₁, aux_sym_10091, sz, aux_sym_3759, ht, hU, ex⟩ := ta y U B a d aux_sym_4537
  obtain rfl : U = aux_decl_11 ι τ := Submodule.ext fun v => (hU v).trans aux_lem_10803.symm
  obtain ⟨w, E, -⟩ := (aux_sym_5344 D₁ ι (X + 3) 3 s₁ (by omega) ⟨aux_sym_10091.1.imp fun _ p => ⟨p.1, by omega, p.2.2⟩, aux_sym_10091.2.1, aux_sym_10091.2.2.1, aux_sym_10091.2.2.2.1,
    aux_sym_10091.2.2.2.2.1.trans (by push_cast; omega), aux_sym_10091.2.2.2.2.2⟩ three_pos dvd_rfl (by omega)).1
  obtain ⟨e, j, e0, en, aux_sym_3336, re⟩ := re D D₁ ι X X aux_sym_2891 s₁ aux_sym_10091
  obtain ⟨c, -⟩ := ch D₁
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * N ^ 2 * M₀ := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have aux_sym_7414 : 3 ∣ M := hM ▸ aux_sym_9946.mul_left _
  obtain ⟨_, θ, 𝒯, b⟩ := aux_sym_10261 D M M0 aux_sym_7414
  obtain ⟨K, G⟩ := exists_of_complex_lem_8 b
  have A := al D M _ θ 𝒯 M0 aux_sym_7414 b
  have I := fun j => aux_lem_32542 (ht j).2.2.1.isUnit (ht j).1.1 (ht j).1.2
  have l : ∀ j, ∀ γ ∈ D₁.aux_sym_5807 M, ∃ β ∈ D₁.aux_sym_5807 3, τ j * aux_sym_5088 γ = aux_sym_5088 β * τ j := fun j γ g => by
    obtain ⟨P, P', p, p'⟩ := (ht j).2.2.2
    obtain ⟨S, s1, s2⟩ := aux_sym_4255 (I j) ⟨_, p.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩ ⟨_, p'.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
      ⟨_, hM⟩ (aux_sym_8451 g)
    obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := aux_lem_24660 (aux_lem_28435 (aux_lem_28435 (I j) (aux_lem_10051 g)) (aux_lem_29732 (I j))) s1 s2
    exact ⟨β, aux_sym_8407, by rw [aux_sym_6691, nonsing_inv_mul_cancel_right _ _ (det_lem_54 (I j))]⟩
  obtain ⟨T, u, v⟩ := aux_eq_zero_lem_1871 I l cn c E aux_sym_7414
  have im := aux_sym_10091.2.2.2.1
  have up : ∀ β ∈ D.aux_sym_5807 M, ∃ β₁ ∈ D₁.aux_sym_5807 3, (∀ x, aux_sym_816 ι (aux_sym_47 β x) = aux_sym_47 β₁ (aux_sym_816 ι x)) ∧ ∀ j, ∃ ε ∈ D₁.aux_sym_5807 3, ∀ x,
      aux_sym_192 D₁ (τ j) (aux_sym_47 β₁ x) = aux_sym_47 ε (aux_sym_192 D₁ (τ j) x) := fun β g => by
    obtain ⟨β₁, p, q⟩ := ex M M0 aux_sym_7414 β g
    refine ⟨β₁, aux_sym_10111 aux_sym_7414 p, fun x => ?_, fun j => (l j β₁ p).imp fun ε t => ⟨t.1, fun x => ?_⟩⟩
    · rw [← aux_eq_lem_7574, ← aux_eq_lem_7574]
      exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) ((L.aux_eq_lem_15563 _ _).symm.trans ((congrArg aux_sym_4062 q).trans (L.aux_eq_lem_15563 _ _)))).trans
        (mulVec_mulVec _ _ _).symm)
    · rw [← aux_eq_lem_7574, ← aux_eq_lem_7574, ← aux_lem_29333, t.2, aux_lem_29333]
  have h := aux_iff_lem_1522.1 a.2.2
  have ws := (aux_sym_4565 aux_sym_10091.2.2.1 I a.1 (im y a.1) h).2
  have aux_sym_7081 : ∀ x, x ∈ {x ∈ D.X | ∀ f ∈ (fun f x => j x ^ (w + w) * f (aux_sym_816 ι x)) '' T, f x = 0} ↔ x ∈ D.X ∧ aux_sym_816 ι x ∈ aux_sym_4529 τ := fun x =>
    and_congr_right fun m => by
      rw [← v, Set.forall_mem_image]
      exact ⟨fun p => ⟨im x m, fun f q => (mul_eq_zero.1 (p q)).resolve_left (pow_ne_zero _ (aux_sym_3336 x m))⟩,
        fun p f q => mul_eq_zero_of_right _ (p.2 f q)⟩
  obtain ⟨t1, t2⟩ := A ⊤ D.y₀ ⟨aux_sym_10665.P.aux_sym_4150, fun _ _ _ _ => trivial, fun _ _ => L.aux_lem_29828⟩
  rw [show aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact aux_sym_3705 g n.1)
    fun y n => aux_mem_lem_2483 ⟨n, L.aux_lem_29828⟩] at t1 t2
  replace t2 : aux_sym_9078.F.dim D.X (aux_sym_4243 θ) D.X = W.aux_decl_190 D := by rw [t2, AuxStruct54.aux_sym_5355, inf_eq_right.2 fun _ _ => L.aux_lem_29828]; rfl
  obtain ⟨-, -, -, aux_sym_6643, wd⟩ := E.pos
  refine fun k => aux_lem_11280 (aux_sym_490 _ _ _ θ 𝒯 _ K G _ _ (e * (w + w)) w₀ (Δ * M ^ D.n ^ 2) _ t1 (fun k f a => by_contra fun n => ?_)
    (Set.image_subset_iff.2 fun f q => re _ (aux_sym_10111 aux_sym_7414) _ (aux_sym_10111 aux_sym_7414) (ex M M0 aux_sym_7414) _ f (u q)) (by positivity) E₀.pos.2.2.2.1
    (fun y n => ?_) k) (aux_subset_lem_152 (aux_sym_10111 ⟨_, hM.trans (mul_comm _ _)⟩)) (fun x m => ⟨_, ⟨(A _ _ (L.aux_lem_4423 a)).2,
      ⟨(A _ _ (L.aux_lem_4423 a)).1, ?_⟩, fun W ⟨aux_sym_8799, le⟩ ge => ?_⟩, aux_mem_lem_2483 m⟩) (Nat.mul_le_mul_right _ ?_)
  · refine (E₀.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
      (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
    rw [t2]; exact Nat.lt_succ_self _
  · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z D 3 y = 0 => (E₀.aux_sym_722 y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
    exact ⟨_, aux_subset_lem_152 (aux_sym_10111 aux_sym_7414) (E₀.aux_sym_4243 a), a0⟩
  · rintro _ ⟨β, g, x, n, rfl⟩
    obtain ⟨β₁, p, q, t⟩ := up β g
    refine (aux_sym_7081 _).2 ⟨aux_sym_3705 g n.1, im _ (aux_sym_3705 g n.1), fun j => ?_⟩
    obtain ⟨ε, t1, t2⟩ := t j
    exact ⟨ε * β₁⁻¹, mul_mem t1 (inv_mem p), by rw [q, t2, (ws.subset n).2, aux_sym_10662, aux_sym_3653]⟩
  · haveI : Countable (aux_sym_5046 D₁.n ℤ) := inferInstanceAs (Countable (Fin D₁.n → Fin D₁.n → ℤ))
    haveI : Countable (aux_sym_5527 D₁.n) := Units.val_injective.countable
    obtain ⟨_, ⟨γ, ⟨g, -⟩, rfl⟩, sub⟩ := aux_sym_4293 aux_sym_3657 p2 b.model aux_sym_8799 ((Set.to_countable {γ : Fin s → aux_sym_5527 D₁.n | (∀ j, γ j ∈ D₁.aux_sym_5807 3) ∧
        ∃ y ∈ D.X, ∀ j, aux_sym_192 D₁ (aux_sym_5088 (γ j) * τ j) (aux_sym_816 ι y) = aux_sym_816 ι y}).image fun γ => aux_sym_1032 (D.aux_sym_5807 M)
          {y ∈ D.X | ∀ j, aux_sym_192 D₁ (aux_sym_5088 (γ j) * τ j) (aux_sym_816 ι y) = aux_sym_816 ι y}) (by
      rintro _ ⟨γ, ⟨g, y, n, e⟩, rfl⟩
      obtain ⟨p, q⟩ := aux_sym_4565 aux_sym_10091.2.2.1 (fun j => aux_lem_28435 (aux_lem_10051 (g j)) (I j)) n (im y n) e
      beta_reduce
      rw [← q]
      exact (A _ _ (L.aux_lem_4423 p)).1.1) fun y n => by
      obtain ⟨p, -, q⟩ := (aux_sym_7081 y).1 (le n)
      choose γ g e using q
      have : ∀ j, aux_sym_192 D₁ (aux_sym_5088 (γ j)⁻¹ * τ j) (aux_sym_816 ι y) = aux_sym_816 ι y := fun j => by rw [aux_lem_29333, e, aux_eq_lem_7574, aux_sym_3653]
      exact ⟨_, ⟨fun j => (γ j)⁻¹, ⟨fun j => inv_mem (g j), y, p, this⟩, rfl⟩, aux_mem_lem_2483 ⟨p, this⟩⟩
    obtain ⟨β, u, x', n, e'⟩ := sub (ge (aux_mem_lem_2483 (aux_mem_lem_725 a.1)))
    obtain ⟨β₁, p, q, t⟩ := up β u
    refine sub.trans ?_
    rintro _ ⟨β', u', y', n', rfl⟩
    refine ⟨β' * β⁻¹, mul_mem u' (inv_mem u), _, ws.superset ⟨aux_sym_3705 u n'.1, fun j => ?_⟩, by rw [aux_sym_10662, aux_sym_3653]⟩
    obtain ⟨ε, t1, t2⟩ := t j
    have k : ∀ y, aux_sym_192 D₁ (aux_sym_5088 (γ j) * τ j) y = y → aux_sym_47 (β₁ * γ j) (aux_sym_192 D₁ (τ j) y) = aux_sym_47 β₁ y := fun y a => by
      rw [aux_sym_10662, ← aux_eq_lem_7574 (γ j), ← aux_lem_29333, a]
    rw [q, t2, aux_eq_lem_6913 t1 (mul_mem p (g j)) (aux_sym_5080 (I j) (im _ n.1)) (by rw [← t2, k _ (n.2 j), ← q, ← e', h j]), k _ (n'.2 j)]
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = B + M₀ + 2 := ⟨_, rfl⟩
    have p : ∀ k, k + 1 ≤ Y ^ k := fun k => Nat.lt_pow_self (by omega)
    have q : X + N ≤ Y ^ c₁ := sz.trans (Nat.pow_le_pow_left (by omega) _)
    have h_step_28263 : 6 ≤ Y ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 3)
    have q' : w ≤ Y ^ ((c₁ + 3) * c₂) := by
      rw [pow_mul, pow_add]; exact le_trans (by omega) (wd.trans (Nat.pow_le_pow_left (by nlinarith) _))
    rw [t2, ← hY, pow_add, pow_add, pow_mul, pow_mul Y (_ + _), pow_add, pow_add, pow_mul Y c₁, hM, mul_right_comm 3]
    refine Nat.mul_le_mul (Nat.mul_le_mul (by linarith [p Δ]) (Nat.pow_le_pow_left (Nat.mul_le_mul ?_
      (Nat.pow_le_pow_left (by omega) _)) _)) (Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul (p _) q')) _)
    · rw [pow_succ]; exact Nat.mul_le_mul (p 2) (by omega)
    · nlinarith [Nat.mul_le_mul_right ((w + w) * w₀) (en.trans n₁)]
end aux_sym_6671.aux_sym_2639.AuxNs5617
