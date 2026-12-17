import Proofs.NumberField.NumberFieldMvpolyAlgHom3
import Proofs.NumberField.NumberFieldDerivationMvpolyEq3
import Proofs.NumberField.NumberFieldMvpolyMatrixEq4

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
open MvPolynomial NumberField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.V.AuxNs391.AuxNs4013
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_5167.AuxNs108 (aux_sym_6738)
open TrivSqZeroExt

private theorem eval_eq_of_mvpoly_lem_46 {F κ : Type} [Field F] (y : κ → TrivSqZeroExt F F) (p : MvPolynomial κ ℤ) :
    (eval₂ (Int.castRingHom _) y p).fst = eval₂ (Int.castRingHom F) (fun k => (y k).fst) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [hp]

private theorem mvpoly_eval_lem_27 {F κ : Type} [Field F] [Fintype κ] (y : κ → TrivSqZeroExt F F) (p : MvPolynomial κ ℤ) :
    (eval₂ (Int.castRingHom _) y p).snd =
      ∑ k, (y k).snd * eval₂ (Int.castRingHom F) (fun k => (y k).fst) (pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; simp
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp only [eval₂_mul, eval₂_X, snd_mul, smul_eq_mul, op_smul_eq_mul, hp, eval_eq_of_mvpoly_lem_46, pderiv_mul,
      pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp only [eval₂_add, eval₂_mul, eval₂_X, apply_ite (eval₂ _ _), eval₂_zero, mul_add, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · ring

private theorem eq_of_mvpoly_poly_lem_35 {F γ ι : Type} [Field F] (c : γ → TrivSqZeroExt F F) (t : ι → TrivSqZeroExt F F)
    (θ : TrivSqZeroExt F F) (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (mvpolyPolyEvalDef_14 c t θ P).fst = mvpolyPolyEvalDef_14 (fun k => (c k).fst) (fun k => (t k).fst) θ.fst P :=
  NumberFieldDerivationNs2.eq_of_mvpoly_poly_lem_26 (fstHom F F F).toRingHom c t θ P

private theorem mvpoly_poly_lem_2 {κ : Type} (k : κ) (p q : Polynomial (MvPolynomial κ ℤ)) :
    ((p + q).sum fun n b => Polynomial.monomial n (pderiv k b)) =
      (p.sum fun n b => Polynomial.monomial n (pderiv k b)) + q.sum fun n b => Polynomial.monomial n (pderiv k b) :=
  Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp)

private theorem mvpoly_poly_lem_46 {κ : Type} (k : κ) (n : ℕ) (a : MvPolynomial κ ℤ) :
    ((Polynomial.monomial n a).sum fun n b => Polynomial.monomial n (pderiv k b)) =
      Polynomial.monomial n (pderiv k a) :=
  Polynomial.sum_monomial_index _ _ (by simp)

private theorem mvpoly_poly_eq_lem_43 {F γ ι : Type} [Field F] [Fintype γ] [Fintype ι] (c : γ → TrivSqZeroExt F F)
    (t : ι → TrivSqZeroExt F F) (θ : TrivSqZeroExt F F) (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (mvpolyPolyEvalDef_14 c t θ P).snd = ∑ k, (Sum.elim c t k).snd * mvpolyPolyEvalDef_14 (fun k => (c k).fst) (fun k => (t k).fst) θ.fst
      (P.sum fun n b => Polynomial.monomial n (pderiv k b)) +
      mvpolyPolyEvalDef_14 (fun k => (c k).fst) (fun k => (t k).fst) θ.fst (Polynomial.derivative P) * θ.snd := by
  have hfst : (fun k => (Sum.elim c t k).fst) = Sum.elim (fun k => (c k).fst) (fun k => (t k).fst) := by
    funext k; cases k <;> rfl
  have hA : ∀ a, (aux_sym_636 c t a).fst = aux_sym_636 (fun k => (c k).fst) (fun k => (t k).fst) a := fun a => by
    rw [aux_sym_636, coe_eval₂Hom, eval_eq_of_mvpoly_lem_46, hfst]; rfl
  have hB : ∀ a, (aux_sym_636 c t a).snd =
      ∑ k, (Sum.elim c t k).snd * aux_sym_636 (fun k => (c k).fst) (fun k => (t k).fst) (pderiv k a) := fun a => by
    rw [aux_sym_636, coe_eval₂Hom, mvpoly_eval_lem_27, hfst]; rfl
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [mvpolyPolyEvalDef_14, mvpoly_poly_lem_2, Polynomial.eval₂_add, snd_add, Polynomial.derivative_add] at *
    rw [hp, hq]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  | monomial n a =>
    simp only [mvpolyPolyEvalDef_14, mvpoly_poly_lem_46, Polynomial.eval₂_monomial, snd_mul, fst_pow, snd_pow, smul_eq_mul,
      op_smul_eq_mul, hA, hB, Polynomial.derivative_monomial, map_mul, map_natCast, nsmul_eq_mul, Finset.sum_mul,
      Nat.pred_eq_sub_one]
    simp only [mul_assoc]
    ring

private theorem aux_sym_9093 {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : aux_sym_636 (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [aux_sym_636, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [aux_sym_636, subst] at hp ⊢ <;> rw [hp]

private theorem mvpoly_alg_hom_lem_9 {F γ ι : Type} [Field F] [Fintype γ] [Fintype ι] (c : γ → F) (x u : ι → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (aux_sym_636 (algebraMap F (TrivSqZeroExt F F) ∘ c) (fun m => inl (x m) + inr (u m)) P).snd =
      ∑ m, u m * aeval x (pderiv m (subst c P)) := by
  have h : (fun k => (Sum.elim (algebraMap F (TrivSqZeroExt F F) ∘ c) (fun m => inl (x m) + inr (u m)) k).fst) =
      Sum.elim c x := by
    funext k; cases k <;> simp [algebraMap_eq_inl]
  rw [aux_sym_636, coe_eval₂Hom, mvpoly_eval_lem_27, h, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, algebraMap_eq_inl, snd_inl, zero_mul,
    Finset.sum_const_zero, zero_add, snd_add, snd_inr]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← NumberFieldDerivationNs2.aux_sym_3468, ← aux_sym_9093]
  simp [aux_sym_636]

private theorem mvpoly_aeval_eq_lem_48 {F γ ι : Type} [Field F] (c : γ → F) (y : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ)
    (m : ι) : aeval y (pderiv m (subst c P)) = aux_sym_636 c y (pderiv (.inr m) P) := by
  rw [← NumberFieldDerivationNs2.aux_sym_3468, ← aux_sym_9093]
  rfl

theorem aux_lem_26062 : auxDef_3434 := by
  intro aux_sym_5952 F _ _ σ _ _ r 𝓛 c₀ x V A γ _ 𝒮 c j ϑ hcj h_step_31185 hreg h_step_40667 hyp i l
  classical
  set t : Fin 𝓛.s → F := fun i => x (.inl (𝓛.e i))
  set z : γ ⊕ Fin 𝓛.s → F := Sum.elim 0 (Pi.single i 1)
  obtain ⟨h_step_30850, hW', aux_sym_8036⟩ := hreg
  set δ := -(∑ k, z k * mvpolyPolyEvalDef_14 c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b))) /
    mvpolyPolyEvalDef_14 c t ϑ (Polynomial.derivative 𝒮.W)
  set aux_sym_8498 : Fin 𝓛.s → TrivSqZeroExt F F := fun k => inl (t k) + inr (Pi.single i 1 k)
  set θ : TrivSqZeroExt F F := inl ϑ + inr δ
  have e1 : (fun k => ((algebraMap F (TrivSqZeroExt F F) ∘ c) k).fst) = c := by
    funext k; simp [algebraMap_eq_inl]
  have e2 : (fun k => (aux_sym_8498 k).fst) = t := by funext k; simp [aux_sym_8498]
  have aux_sym_7858 : θ.fst = ϑ := by simp [θ]
  have hfst : ∀ P, (mvpolyPolyEvalDef_14 (algebraMap F _ ∘ c) aux_sym_8498 θ P).fst = mvpolyPolyEvalDef_14 c t ϑ P := fun P => by
    rw [eq_of_mvpoly_poly_lem_35, e1, e2, aux_sym_7858]
  have hsnd : ∀ P, (mvpolyPolyEvalDef_14 (algebraMap F _ ∘ c) aux_sym_8498 θ P).snd = 𝒮.AuxNs336 c t ϑ z P := fun P => by
    have aux_sym_755 : ∀ k, (Sum.elim (algebraMap F (TrivSqZeroExt F F) ∘ c) aux_sym_8498 k).snd = z k := by
      rintro (k | k)
      · simp [algebraMap_eq_inl, z]
      · simp only [Sum.elim_inr, aux_sym_8498, z, snd_add, snd_inl, snd_inr, zero_add]
    rw [mvpoly_poly_eq_lem_43, e1, e2, aux_sym_7858]
    simp only [aux_sym_755, AuxNs1544.AuxNs336, θ, snd_add, snd_inl, snd_inr, zero_add, δ]
    ring
  have hB0 : mvpolyPolyEvalDef_14 c t ϑ 𝒮.B ≠ 0 := fun h => aux_sym_8036 l (by simp [AuxNs1544.aux_sym_271, h])
  have h_step_37854 : mvpolyPolyEvalDef_14 c t ϑ (𝒮.A l) ≠ 0 := fun h => aux_sym_8036 l (by simp [AuxNs1544.aux_sym_271, h])
  have hW : mvpolyPolyEvalDef_14 (algebraMap F _ ∘ c) aux_sym_8498 θ 𝒮.W = 0 := by
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [hfst]; exact h_step_30850
    · rw [hsnd]; simp only [AuxNs1544.AuxNs336, snd_zero]; field_simp; ring
  have h_step_53770 : IsUnit (mvpolyPolyEvalDef_14 (algebraMap F _ ∘ c) aux_sym_8498 θ 𝒮.B) :=
    isUnit_iff_isUnit_fst.2 (by rw [hfst]; exact hB0.isUnit)
  obtain ⟨h_step_17762, h_step_31574⟩ := hyp _ aux_sym_8498 θ hW h_step_53770
  set Y : σ ⊕ Fin r → TrivSqZeroExt F F := fun m => mvpolyPolyEvalDef_14 (algebraMap F _ ∘ c) aux_sym_8498 θ (𝒮.A m) *
    Ring.inverse (mvpolyPolyEvalDef_14 (algebraMap F _ ∘ c) aux_sym_8498 θ 𝒮.B)
  have h_step_49671 : ∀ m, Y m * mvpolyPolyEvalDef_14 (algebraMap F _ ∘ c) aux_sym_8498 θ 𝒮.B = mvpolyPolyEvalDef_14 (algebraMap F _ ∘ c) aux_sym_8498 θ (𝒮.A m) :=
    fun m => Ring.inverse_mul_cancel_right _ _ h_step_53770
  have h_step_40752 : ∀ m, (Y m).fst = x m := fun m => by
    have h := congrArg TrivSqZeroExt.fst (h_step_49671 m)
    rw [fst_mul, hfst, hfst] at h
    rw [eq_div_of_mul_eq hB0 h, ← h_step_40667]
    rfl
  set u : σ ⊕ Fin r → F := fun m => (Y m).snd
  have h_step_33477 : ∀ m, x m * 𝒮.AuxNs336 c t ϑ z 𝒮.B + u m * mvpolyPolyEvalDef_14 c t ϑ 𝒮.B = 𝒮.AuxNs336 c t ϑ z (𝒮.A m) := fun m => by
    have h := congrArg TrivSqZeroExt.snd (h_step_49671 m)
    rw [snd_mul, smul_eq_mul, op_smul_eq_mul, hfst, hsnd, hsnd, h_step_40752] at h
    exact h
  have h_step_5948 : Y = fun m => inl (x m) + inr (u m) :=
    funext fun m => TrivSqZeroExt.ext (by simp [h_step_40752]) (by simp [u])
  have h_step_73 : ∀ i' ∉ Finset.univ.map (aux_decl_202 𝓛), ∑ m, u m * aeval x (pderiv m (subst c₀ (aux_sym_2690 𝓛 i'))) = 0 := by
    intro i' hi'
    have h := (h_step_17762 i').resolve_right fun ⟨a, ha⟩ => hi' (ha ▸ Finset.mem_map_of_mem _ (Finset.mem_univ a))
    change aux_sym_636 _ Y _ = 0 at h
    rw [h_step_5948] at h
    have h2 : aux_sym_636 (algebraMap F (TrivSqZeroExt F F) ∘ c₀) (fun m => inl (x m) + inr (u m)) (aux_sym_2690 𝓛 i') = 0 := by
      rw [← h]
      simp only [aux_sym_636, coe_eval₂Hom, eval₂_rename, Sum.elim_comp_map, ← hcj]
      rfl
    rw [← mvpoly_alg_hom_lem_9, h2, snd_zero]
  have h_step_8167 : ∀ i' ∉ Finset.univ.map (aux_decl_202 𝓛), ∑ m, A i m * aeval x (pderiv m (subst c₀ (aux_sym_2690 𝓛 i'))) = 0 := by
    rintro (a | k) hi'
    · have ha : a ∉ Finset.univ.map 𝓛.e := fun h => hi' (by simpa [aux_decl_202] using h)
      rw [show aux_sym_2690 𝓛 (.inl a) = rename (Sum.map id Sum.inl) (𝓛.R a) from rfl,
        NumberFieldMvpolyNs18.of_mvpoly_lem_297, Fintype.sum_sum_type]
      have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst c₀ (𝓛.R a)) : MvPolynomial (σ ⊕ Fin r) F) = 0 :=
        fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
          obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
          exact Sum.inl_ne_inr hb
      simp only [h0, map_zero, mul_zero, Finset.sum_const_zero, add_zero, pderiv_rename Sum.inl_injective,
        aeval_rename, mvpoly_aeval_eq_lem_48]
      rw [← (h_step_31185.aux_sym_8078 i).2 a ha]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · simp only [show aux_sym_2690 𝓛 (.inr k) = 𝓛.ρ k from rfl, mvpoly_aeval_eq_lem_48]
      rw [← (h_step_31185.aux_sym_8078 i).1 k]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hE := (aux_sym_5952 F σ r 𝓛 c₀ x V A h_step_31185).2 (u - A i) (fun m hm => by
      obtain ⟨i', -, rfl⟩ := Finset.mem_map.1 hm
      have h := h_step_31574 i'
      change Y _ = aux_sym_8498 i' at h
      simp only [Pi.sub_apply, u, h, aux_sym_8498, snd_add, snd_inl, snd_inr, zero_add]
      simp [aux_decl_202, h_step_31185.aux_sym_1516, Pi.single_apply, eq_comm])
    (fun i' hi' => by simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h_step_73 i' hi', h_step_8167 i' hi', sub_zero])
  have hul : u l = A i l := sub_eq_zero.1 (congrFun hE l)
  have hxl : x l = mvpolyPolyEvalDef_14 c t ϑ (𝒮.A l) / mvpolyPolyEvalDef_14 c t ϑ 𝒮.B := by rw [← h_step_40667]; rfl
  have h2 := h_step_33477 l
  rw [← hul, hxl] at *
  simp only [AuxNs1544.auxDef_7086]
  field_simp at h2 ⊢
  linear_combination -h2

end aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
