import Proofs.PolynomialRings.PolynomialRingsNs2264PolynomialRingsStruct142
import Proofs.PolynomialRings.WittSubspaceNs66PolynomialRingsEqPart2
import Proofs.PolynomialRings.WittSubspaceNs66AbelianHeightsEq

noncomputable section
namespace Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
open MvPolynomial NumberField Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.WittSubspaceNs66.PolynomialRingsNs1376
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Arithmetic2.RelativeForm (ArtinGaloisNs1958)
open TrivSqZeroExt

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1026 {F κ : Type} [Field F] (y : κ → TrivSqZeroExt F F) (p : MvPolynomial κ ℤ) :
    (eval₂ (Int.castRingHom _) y p).fst = eval₂ (Int.castRingHom F) (fun k => (y k).fst) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [hp]

private theorem deriv_sum_eq_of_mvpoly_poly_lem_138 {F κ : Type} [Field F] [Fintype κ] (y : κ → TrivSqZeroExt F F) (p : MvPolynomial κ ℤ) :
    (eval₂ (Int.castRingHom _) y p).snd =
      ∑ k, (y k).snd * eval₂ (Int.castRingHom F) (fun k => (y k).fst) (pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; simp
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp only [eval₂_mul, eval₂_X, snd_mul, smul_eq_mul, op_smul_eq_mul, hp, polynomial_rings_eq_of_mvpoly_poly_lem_1026, pderiv_mul,
      pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp only [eval₂_add, eval₂_mul, eval₂_X, apply_ite (eval₂ _ _), eval₂_zero, mul_add, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · ring

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_774 {F γ ι : Type} [Field F] (c : γ → TrivSqZeroExt F F) (t : ι → TrivSqZeroExt F F)
    (θ : TrivSqZeroExt F F) (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (mvpolyPolyDef_1352 c t θ P).fst = mvpolyPolyDef_1352 (fun k => (c k).fst) (fun k => (t k).fst) θ.fst P :=
  PolynomialRingsNs1728.poly_deriv_eq_of_mvpoly_lem_32 (fstHom F F F).toRingHom c t θ P

private theorem poly_deriv_eq_of_mvpoly_lem {κ : Type} (k : κ) (p q : Polynomial (MvPolynomial κ ℤ)) :
    ((p + q).sum fun n b => Polynomial.monomial n (pderiv k b)) =
      (p.sum fun n b => Polynomial.monomial n (pderiv k b)) + q.sum fun n b => Polynomial.monomial n (pderiv k b) :=
  Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp)

private theorem poly_deriv_eq_of_mvpoly_lem_44 {κ : Type} (k : κ) (n : ℕ) (a : MvPolynomial κ ℤ) :
    ((Polynomial.monomial n a).sum fun n b => Polynomial.monomial n (pderiv k b)) =
      Polynomial.monomial n (pderiv k a) :=
  Polynomial.sum_monomial_index _ _ (by simp)

private theorem poly_deriv_eq_of_mvpoly_lem_30 {F γ ι : Type} [Field F] [Fintype γ] [Fintype ι] (c : γ → TrivSqZeroExt F F)
    (t : ι → TrivSqZeroExt F F) (θ : TrivSqZeroExt F F) (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (mvpolyPolyDef_1352 c t θ P).snd = ∑ k, (Sum.elim c t k).snd * mvpolyPolyDef_1352 (fun k => (c k).fst) (fun k => (t k).fst) θ.fst
      (P.sum fun n b => Polynomial.monomial n (pderiv k b)) +
      mvpolyPolyDef_1352 (fun k => (c k).fst) (fun k => (t k).fst) θ.fst (Polynomial.derivative P) * θ.snd := by
  have hfst : (fun k => (Sum.elim c t k).fst) = Sum.elim (fun k => (c k).fst) (fun k => (t k).fst) := by
    funext k; cases k <;> rfl
  have hA : ∀ a, (abelianHeightsDef_36 c t a).fst = abelianHeightsDef_36 (fun k => (c k).fst) (fun k => (t k).fst) a := fun a => by
    rw [abelianHeightsDef_36, coe_eval₂Hom, polynomial_rings_eq_of_mvpoly_poly_lem_1026, hfst]; rfl
  have hB : ∀ a, (abelianHeightsDef_36 c t a).snd =
      ∑ k, (Sum.elim c t k).snd * abelianHeightsDef_36 (fun k => (c k).fst) (fun k => (t k).fst) (pderiv k a) := fun a => by
    rw [abelianHeightsDef_36, coe_eval₂Hom, deriv_sum_eq_of_mvpoly_poly_lem_138, hfst]; rfl
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [mvpolyPolyDef_1352, poly_deriv_eq_of_mvpoly_lem, Polynomial.eval₂_add, snd_add, Polynomial.derivative_add] at *
    rw [hp, hq]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  | monomial n a =>
    simp only [mvpolyPolyDef_1352, poly_deriv_eq_of_mvpoly_lem_44, Polynomial.eval₂_monomial, snd_mul, fst_pow, snd_pow, smul_eq_mul,
      op_smul_eq_mul, hA, hB, Polynomial.derivative_monomial, map_mul, map_natCast, nsmul_eq_mul, Finset.sum_mul,
      Nat.pred_eq_sub_one]
    simp only [mul_assoc]
    ring

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1112 {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : abelianHeightsDef_36 (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [abelianHeightsDef_36, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [abelianHeightsDef_36, subst] at hp ⊢ <;> rw [hp]

private theorem deriv_sum_eq_of_mvpoly_poly_lem_80 {F γ ι : Type} [Field F] [Fintype γ] [Fintype ι] (c : γ → F) (x u : ι → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (abelianHeightsDef_36 (algebraMap F (TrivSqZeroExt F F) ∘ c) (fun m => inl (x m) + inr (u m)) P).snd =
      ∑ m, u m * aeval x (pderiv m (subst c P)) := by
  have h : (fun k => (Sum.elim (algebraMap F (TrivSqZeroExt F F) ∘ c) (fun m => inl (x m) + inr (u m)) k).fst) =
      Sum.elim c x := by
    funext k; cases k <;> simp [algebraMap_eq_inl]
  rw [abelianHeightsDef_36, coe_eval₂Hom, deriv_sum_eq_of_mvpoly_poly_lem_138, h, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, algebraMap_eq_inl, snd_inl, zero_mul,
    Finset.sum_const_zero, zero_add, snd_add, snd_inr]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← PolynomialRingsNs1728.deriv_eq_of_mvpoly_poly_lem_56, ← polynomial_rings_eq_of_mvpoly_poly_lem_1112]
  simp [abelianHeightsDef_36]

private theorem deriv_eq_of_mvpoly_poly_lem_76 {F γ ι : Type} [Field F] (c : γ → F) (y : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ)
    (m : ι) : aeval y (pderiv m (subst c P)) = abelianHeightsDef_36 c y (pderiv (.inr m) P) := by
  rw [← PolynomialRingsNs1728.deriv_eq_of_mvpoly_poly_lem_56, ← polynomial_rings_eq_of_mvpoly_poly_lem_1112]
  rfl

theorem polynomial_rings_eq_lem_5852 : IsPolynomialRingsEqPred348 := by
  intro matrix_eq_zero_lem_168 F _ _ σ _ _ r 𝓛 c₀ x V A γ _ 𝒮 c j ϑ hcj h_le_hyp_8720 hreg h_step_hyp_46074 hyp i l
  classical
  set t : Fin 𝓛.s → F := fun i => x (.inl (𝓛.e i))
  set z : γ ⊕ Fin 𝓛.s → F := Sum.elim 0 (Pi.single i 1)
  obtain ⟨h_prod_ne_zero_hyp_6, hW', coeff_ne_zero_of_val_lem⟩ := hreg
  set δ := -(∑ k, z k * mvpolyPolyDef_1352 c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b))) /
    mvpolyPolyDef_1352 c t ϑ (Polynomial.derivative 𝒮.W)
  set coreArithmeticDef_2268 : Fin 𝓛.s → TrivSqZeroExt F F := fun k => inl (t k) + inr (Pi.single i 1 k)
  set θ : TrivSqZeroExt F F := inl ϑ + inr δ
  have e1 : (fun k => ((algebraMap F (TrivSqZeroExt F F) ∘ c) k).fst) = c := by
    funext k; simp [algebraMap_eq_inl]
  have e2 : (fun k => (coreArithmeticDef_2268 k).fst) = t := by funext k; simp [coreArithmeticDef_2268]
  have matrix_linear_eq_lem_9940 : θ.fst = ϑ := by simp [θ]
  have hfst : ∀ P, (mvpolyPolyDef_1352 (algebraMap F _ ∘ c) coreArithmeticDef_2268 θ P).fst = mvpolyPolyDef_1352 c t ϑ P := fun P => by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_774, e1, e2, matrix_linear_eq_lem_9940]
  have hsnd : ∀ P, (mvpolyPolyDef_1352 (algebraMap F _ ∘ c) coreArithmeticDef_2268 θ P).snd = 𝒮.MatrixLinearNs108 c t ϑ z P := fun P => by
    have matrix_linear_eq_lem_662 : ∀ k, (Sum.elim (algebraMap F (TrivSqZeroExt F F) ∘ c) coreArithmeticDef_2268 k).snd = z k := by
      rintro (k | k)
      · simp [algebraMap_eq_inl, z]
      · simp only [Sum.elim_inr, coreArithmeticDef_2268, z, snd_add, snd_inl, snd_inr, zero_add]
    rw [poly_deriv_eq_of_mvpoly_lem_30, e1, e2, matrix_linear_eq_lem_9940]
    simp only [matrix_linear_eq_lem_662, MatrixLinearNs598.MatrixLinearNs108, θ, snd_add, snd_inl, snd_inr, zero_add, δ]
    ring
  have hB0 : mvpolyPolyDef_1352 c t ϑ 𝒮.B ≠ 0 := fun h => coeff_ne_zero_of_val_lem l (by simp [MatrixLinearNs598.artinGaloisDef_50, h])
  have h_ne_zero_hyp_1368 : mvpolyPolyDef_1352 c t ϑ (𝒮.A l) ≠ 0 := fun h => coeff_ne_zero_of_val_lem l (by simp [MatrixLinearNs598.artinGaloisDef_50, h])
  have hW : mvpolyPolyDef_1352 (algebraMap F _ ∘ c) coreArithmeticDef_2268 θ 𝒮.W = 0 := by
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [hfst]; exact h_prod_ne_zero_hyp_6
    · rw [hsnd]; simp only [MatrixLinearNs598.MatrixLinearNs108, snd_zero]; field_simp; ring
  have h_ne_zero_hyp_2002 : IsUnit (mvpolyPolyDef_1352 (algebraMap F _ ∘ c) coreArithmeticDef_2268 θ 𝒮.B) :=
    isUnit_iff_isUnit_fst.2 (by rw [hfst]; exact hB0.isUnit)
  obtain ⟨h_step_hyp_20072, h_supp_mem_hyp_54⟩ := hyp _ coreArithmeticDef_2268 θ hW h_ne_zero_hyp_2002
  set Y : σ ⊕ Fin r → TrivSqZeroExt F F := fun m => mvpolyPolyDef_1352 (algebraMap F _ ∘ c) coreArithmeticDef_2268 θ (𝒮.A m) *
    Ring.inverse (mvpolyPolyDef_1352 (algebraMap F _ ∘ c) coreArithmeticDef_2268 θ 𝒮.B)
  have h_step_hyp_56102 : ∀ m, Y m * mvpolyPolyDef_1352 (algebraMap F _ ∘ c) coreArithmeticDef_2268 θ 𝒮.B = mvpolyPolyDef_1352 (algebraMap F _ ∘ c) coreArithmeticDef_2268 θ (𝒮.A m) :=
    fun m => Ring.inverse_mul_cancel_right _ _ h_ne_zero_hyp_2002
  have h_le_hyp_11368 : ∀ m, (Y m).fst = x m := fun m => by
    have h := congrArg TrivSqZeroExt.fst (h_step_hyp_56102 m)
    rw [fst_mul, hfst, hfst] at h
    rw [eq_div_of_mul_eq hB0 h, ← h_step_hyp_46074]
    rfl
  set u : σ ⊕ Fin r → F := fun m => (Y m).snd
  have h_mem_hyp_2592 : ∀ m, x m * 𝒮.MatrixLinearNs108 c t ϑ z 𝒮.B + u m * mvpolyPolyDef_1352 c t ϑ 𝒮.B = 𝒮.MatrixLinearNs108 c t ϑ z (𝒮.A m) := fun m => by
    have h := congrArg TrivSqZeroExt.snd (h_step_hyp_56102 m)
    rw [snd_mul, smul_eq_mul, op_smul_eq_mul, hfst, hsnd, hsnd, h_le_hyp_11368] at h
    exact h
  have h_step_hyp_6808 : Y = fun m => inl (x m) + inr (u m) :=
    funext fun m => TrivSqZeroExt.ext (by simp [h_le_hyp_11368]) (by simp [u])
  have h_step_hyp_98 : ∀ i' ∉ Finset.univ.map (ncard_supp_eq_zero_of_lin_indep_lem 𝓛), ∑ m, u m * aeval x (pderiv m (subst c₀ (mvpolyPolyDef_368 𝓛 i'))) = 0 := by
    intro i' hi'
    have h := (h_step_hyp_20072 i').resolve_right fun ⟨a, ha⟩ => hi' (ha ▸ Finset.mem_map_of_mem _ (Finset.mem_univ a))
    change abelianHeightsDef_36 _ Y _ = 0 at h
    rw [h_step_hyp_6808] at h
    have h2 : abelianHeightsDef_36 (algebraMap F (TrivSqZeroExt F F) ∘ c₀) (fun m => inl (x m) + inr (u m)) (mvpolyPolyDef_368 𝓛 i') = 0 := by
      rw [← h]
      simp only [abelianHeightsDef_36, coe_eval₂Hom, eval₂_rename, Sum.elim_comp_map, ← hcj]
      rfl
    rw [← deriv_sum_eq_of_mvpoly_poly_lem_80, h2, snd_zero]
  have h_mem_hyp_672 : ∀ i' ∉ Finset.univ.map (ncard_supp_eq_zero_of_lin_indep_lem 𝓛), ∑ m, A i m * aeval x (pderiv m (subst c₀ (mvpolyPolyDef_368 𝓛 i'))) = 0 := by
    rintro (a | k) hi'
    · have ha : a ∉ Finset.univ.map 𝓛.e := fun h => hi' (by simpa [ncard_supp_eq_zero_of_lin_indep_lem] using h)
      rw [show mvpolyPolyDef_368 𝓛 (.inl a) = rename (Sum.map id Sum.inl) (𝓛.R a) from rfl,
        PolynomialRingsNs992.abelian_heights_eq_of_mvpoly_poly_lem_54, Fintype.sum_sum_type]
      have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst c₀ (𝓛.R a)) : MvPolynomial (σ ⊕ Fin r) F) = 0 :=
        fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
          obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
          exact Sum.inl_ne_inr hb
      simp only [h0, map_zero, mul_zero, Finset.sum_const_zero, add_zero, pderiv_rename Sum.inl_injective,
        aeval_rename, deriv_eq_of_mvpoly_poly_lem_76]
      rw [← (h_le_hyp_8720.prop_fld_1704 i).2 a ha]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · simp only [show mvpolyPolyDef_368 𝓛 (.inr k) = 𝓛.ρ k from rfl, deriv_eq_of_mvpoly_poly_lem_76]
      rw [← (h_le_hyp_8720.prop_fld_1704 i).1 k]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hE := (matrix_eq_zero_lem_168 F σ r 𝓛 c₀ x V A h_le_hyp_8720).2 (u - A i) (fun m hm => by
      obtain ⟨i', -, rfl⟩ := Finset.mem_map.1 hm
      have h := h_supp_mem_hyp_54 i'
      change Y _ = coreArithmeticDef_2268 i' at h
      simp only [Pi.sub_apply, u, h, coreArithmeticDef_2268, snd_add, snd_inl, snd_inr, zero_add]
      simp [ncard_supp_eq_zero_of_lin_indep_lem, h_le_hyp_8720.submodule_exists_of_sum_prod_lem, Pi.single_apply, eq_comm])
    (fun i' hi' => by simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h_step_hyp_98 i' hi', h_mem_hyp_672 i' hi', sub_zero])
  have hul : u l = A i l := sub_eq_zero.1 (congrFun hE l)
  have hxl : x l = mvpolyPolyDef_1352 c t ϑ (𝒮.A l) / mvpolyPolyDef_1352 c t ϑ 𝒮.B := by rw [← h_step_hyp_46074]; rfl
  have h2 := h_mem_hyp_2592 l
  rw [← hul, hxl] at *
  simp only [MatrixLinearNs598.polynomialRingsDef_630]
  field_simp at h2 ⊢
  linear_combination -h2

end Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
