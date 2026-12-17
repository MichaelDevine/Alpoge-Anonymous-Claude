module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation45
public import Proofs.MvPolynomial.MvpolyIdealLocalizationEq3
public import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule8

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace AuxNs6160

def auxDef_9988 (ω : AuxNs3590 ρ) {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] (o : Fin (r + 1))
    (x : Fin (r + 1) → L) : Derivation E L L →ₗ[L] (Fin ω.g → L) where
  toFun D a := ω.aux_sym_42 a o x D
  map_add' D D' := by funext a; simp [AuxNs3590.aux_sym_42, mul_add, Finset.sum_add_distrib]
  map_smul' c D := by funext a; simp [AuxNs3590.aux_sym_42, Finset.mul_sum, mul_left_comm]

theorem submodule_alg_hom_mem_lem {K M κ : Type} [Field K] [Field M] [Algebra K M] {g : ℕ} (e : κ → Fin g → K)
    {v : Fin g → K} (aux_sym_6589 : v ∈ Submodule.span K (Set.range e)) :
    (fun a => algebraMap K M (v a)) ∈ Submodule.span M (Set.range fun j a => algebraMap K M (e j a)) := by
  let f : (Fin g → K) →ₗ[K] (Fin g → M) := LinearMap.pi fun a => (Algebra.linearMap K M).comp (LinearMap.proj a)
  have h1 : f v ∈ (Submodule.span K (Set.range e)).map f := Submodule.mem_map_of_mem aux_sym_6589
  rw [Submodule.map_span, ← Set.range_comp] at h1
  exact Submodule.span_le_restrictScalars K M _ h1

theorem submodule_mem_of_derivation_alg_hom_lem (ω : AuxNs3590 ρ) {E K M : Type} [Field E] [CharZero E] [Field K] [Field M] [Algebra k E]
    [Algebra k K] [Algebra k M] [Algebra E K] [Algebra E M] [IsScalarTower k E K] [IsScalarTower k E M]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (hgen : IntermediateField.adjoin E (Set.range ξ) = ⊤) {m : ℕ}
    (e : Fin m → Fin ω.g → E)
    (he : ∀ D : Derivation E K K,
      (fun a => ω.aux_sym_42 a o ξ D) ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)))
    (j : K →ₐ[E] M) (D : Derivation E M M) :
    (fun a => ω.aux_sym_42 a o (fun l => j (ξ l)) D) ∈
      Submodule.span M (Set.range fun j a => algebraMap E M (e j a)) := by
  classical
  obtain ⟨n, y, hy⟩ := IntermediateFieldDerivationNs38.exists_of_intermediate_field_lem_6 (C := K) hgen
  obtain ⟨bas, aux_sym_2060⟩ := IntermediateFieldDerivationNs38.aux_lem_33423 (C := K) (K := K) hy
  letI : Algebra K M := j.toRingHom.toAlgebra
  haveI : IsScalarTower E K M := .of_algebraMap_eq fun c => (j.commutes c).symm
  have aux_sym_4200 := alg_hom_sum_eq_of_derivation_lem_3 (M := M) hy (fun i => bas i) aux_sym_2060 D
  have hsum : (fun a => ω.aux_sym_42 a o (fun l => j (ξ l)) D) =
      ∑ i, D (j (y i)) • fun a => algebraMap K M (ω.aux_sym_42 a o ξ (bas i)) := by
    funext a
    simp only [AuxNs3590.aux_sym_42, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    have hc : ∀ l, aeval (fun l => j (ξ l)) (ω.c a o l) = algebraMap K M (aeval ξ (ω.c a o l)) :=
      fun l => aeval_eq_of_mvpoly_alg_hom_lem_5 (j.restrictScalars k) ξ _
    have hD : ∀ l, D (j (ξ l)) = ∑ i, D (j (y i)) * algebraMap K M (bas i (ξ l)) := fun l => aux_sym_4200 (ξ l)
    simp only [hc, hD, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hsum]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  have := submodule_alg_hom_mem_lem (M := M) _ (he (bas i))
  simpa [← IsScalarTower.algebraMap_apply] using this

end AuxNs6160

namespace AuxNs3590.AuxNs4382
variable {ω : AuxNs3590 ρ} {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra k K] [Algebra E K]
  [IsScalarTower k E K]

theorem aux_lem_19632 (G : ω.AuxNs4382) (hρ : AuxNs70 ρ) {P : G.AuxStruct13 K} {p : G.AuxStruct13 E}
    (h : P.AuxNs3351 E p) : P.AuxNs3351 E (G.map hρ (IsScalarTower.toAlgHom k E K) p) := by
  intro q e hq h0
  have hm := G.aux_lem_17408 hρ (IsScalarTower.toAlgHom k E K) (AuxStruct13.aux_lem_21389 p)
  obtain ⟨u, -, hrep⟩ := hm.aux_lem_11091 (AuxStruct13.aux_lem_21389 (G.map hρ (IsScalarTower.toAlgHom k E K) p))
  rw [hrep, AuxNs6160.aeval_eq_of_mvpoly_lem_114 hq]
  have : aeval (fun l => (IsScalarTower.toAlgHom k E K) (p.1.rep l)) q = algebraMap E K (aeval p.1.rep q) :=
    AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (Algebra.ofId E K) _ q
  rw [this, h q e hq h0, map_zero, mul_zero]

theorem aux_eq_lem_282 (G : ω.AuxNs4382) (hρ : AuxNs70 ρ) (t : G.AuxStruct13 E) :
    G.map hρ (IsScalarTower.toAlgHom k E E) t = t := by
  have h1 := G.aux_eq_lem_195 hρ (IsScalarTower.toAlgHom k E E) (IsScalarTower.toAlgHom k E E) t
  have h2 : (IsScalarTower.toAlgHom k E E).comp (IsScalarTower.toAlgHom k E E) = IsScalarTower.toAlgHom k E E := by
    ext; simp
  rw [h2] at h1
  exact G.aux_lem_266 hρ _ h1

end AuxNs3590.AuxNs4382

theorem aux_lem_17522 : AuxNs6160 := by
  intro k _ _ r ι ρ hρ ω G aux_sym_2720 E K _ _ _ _ _ _ _ o ξ P hξ hP hgen hconst p q s hp hq hs
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨m, e, he⟩ := hconst
  have h_step_10424 : ∀ D : Derivation E K K, (fun a => ω.aux_sym_42 a o ξ D) ∈
      Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := fun D => (he _).1 ⟨D, trivial, rfl⟩
  let U := Submodule.span E (Set.range e)
  let h_step_5063 := Module.finBasis E U
  let u : Fin (Module.finrank E U) → Fin ω.g → E := fun j => (h_step_5063 j : Fin ω.g → E)
  have hu : LinearIndependent E u := h_step_5063.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have h_step_8547 : ∀ j, e j ∈ Submodule.span E (Set.range u) := fun j => by
    have hj : e j ∈ U := Submodule.subset_span ⟨j, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨h_step_5063.repr ⟨e j, hj⟩, ?_⟩
    have := congrArg Subtype.val (h_step_5063.sum_repr ⟨e j, hj⟩)
    rw [Submodule.coe_sum] at this
    simpa only [Submodule.coe_smul] using this
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := AuxNs6160.alg_hom_exists_lem_8 k E K K
  have h_step_40482 : P.AuxNs3351 E P := fun _ _ _ h => h
  have hPs := G.aux_lem_19632 hρ hs
  have S1 := G.of_alg_hom_lem_202 hρ i i' hi h_step_40482 hPs
  have aux_sym_7370 := G.of_alg_hom_lem_202 hρ i i' hi hp hq
  obtain ⟨b, δ, x, h_step_14344, hx, h_step_53108, hxc, -⟩ := S1.aux_lem_7012 hρ
  have h_step_12858 : IntermediateField.adjoin E (Set.range x) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← hgen]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨l, rfl⟩
    let F := IntermediateField.adjoin E (Set.range x)
    let aux_sym_10451 : Fin (r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
    let aux_sym_7006 : Fin (r + 1) → F := fun l => algebraMap E F ((-s).1.rep l)
    have hPx : (P - G.map hρ (IsScalarTower.toAlgHom k E K) s).AuxNs346 fun l => (F.val.restrictScalars k) (aux_sym_10451 l) := hx
    have hsy : (G.map hρ (IsScalarTower.toAlgHom k E K) (-s)).AuxNs346 fun l => (F.val.restrictScalars k) (aux_sym_7006 l) :=
      G.aux_lem_17408 hρ (IsScalarTower.toAlgHom k E K) (AuxNs3590.AuxStruct13.aux_lem_21389 (-s))
    obtain ⟨z, hz, -⟩ := G.exists_of_alg_hom_lem_9 (F.val.restrictScalars k) Subtype.val_injective
      (F.val.restrictScalars k) aux_sym_10451 aux_sym_7006 hPx hsy hPx hsy
    rw [map_neg, sub_neg_eq_add, sub_add_cancel] at hz
    obtain ⟨c, -, h_step_55988⟩ := hz.aux_lem_11091 hP
    have ho : c * ((z o : F) : K) = 1 := by
      have := congrFun h_step_55988 o
      rw [hξ.2.1] at this
      simpa using this.symm
    have hcF : c ∈ F := by
      rw [eq_inv_of_mul_eq_one_left ho]
      exact inv_mem (z o).2
    rw [congrFun h_step_55988 l]
    exact mul_mem hcF (z l).2
  have h_step_44582 : Algebra.trdeg E (IntermediateField.adjoin E (Set.range δ)) ≤ Algebra.trdeg E K := by
    let L := IntermediateField.adjoin E (Set.range δ)
    let h_step_45728 : Fin (r + 1) → L := fun l => ⟨δ l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
    have h_step_10737 : IntermediateField.adjoin E (Set.range h_step_45728) = ⊤ := by
      apply IntermediateField.lift_injective
      rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
      rfl
    have aux_sym_10160 : ω.auxDef_5983 b h_step_45728 := ⟨h_step_53108.1, Subtype.ext h_step_53108.2.1, fun i => Subtype.val_injective
      ((AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (L.val.restrictScalars k) h_step_45728 (ρ i)).symm.trans (h_step_53108.2.2 i))⟩
    let W := AuxNs6160.auxDef_9988 (E := E) ω b h_step_45728
    have hW : Function.Injective W := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro D hD
      rw [LinearMap.mem_ker] at hD
      have hl := aux_sym_2720 L b h_step_45728 aux_sym_10160 (D.restrictScalars k) fun a => congrFun hD a
      rw [Submodule.mem_bot]
      refine Derivation.ext fun f => ?_
      rw [Derivation.zero_apply]
      exact IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 D (S := Set.range h_step_45728)
        (by rintro _ ⟨l, rfl⟩; exact hl l)
        (isAlgebraic_algebraMap (⟨f, h_step_10737 ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin E (Set.range h_step_45728)))
    have h_step_5243 : Submodule.span K₂ (Set.range fun j a => algebraMap E K₂ (e j a)) ≤
        Submodule.span K₂ (Set.range fun j a => algebraMap E K₂ (u j a)) :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun j => AuxNs6160.submodule_alg_hom_mem_lem u (h_step_8547 j))
    have hc : ∀ j : K →ₐ[E] K₂, ω.auxDef_5983 o fun l => j (ξ l) := fun j =>
      ⟨hξ.1, by simp [hξ.2.1], fun i =>
        (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (j.restrictScalars k) ξ (ρ i)).trans (by rw [hξ.2.2 i, map_zero])⟩
    have h_step_48323 : ∀ D, (fun a => algebraMap L K₂ (W D a)) ∈
        Submodule.span K₂ (Set.range fun j a => algebraMap E K₂ (u j a)) := by
      intro D
      obtain ⟨D₂, h_step_1551⟩ := IntermediateFieldDerivationNs38.derivation_alg_hom_eq_lem_13 (C := L) (K := K₂) D
      have h_step_8187 := G.aux_lem_17408 hρ (i.restrictScalars k) hP
      have h_step_21208 := G.aux_lem_17408 hρ (i'.restrictScalars k) hP
      have aux_sym_7047 : (fun a => algebraMap L K₂ (W D a)) =
          (fun a => ω.aux_sym_42 a o (fun l => i (ξ l)) D₂) - fun a => ω.aux_sym_42 a o (fun l => i' (ξ l)) D₂ := by
        funext a
        refine Eq.trans ?_ (G.invariant K₂ _ _ _ _ δ o o b h_step_8187 h_step_21208 h_step_14344 (hc i) (hc i') h_step_53108 a (D₂.restrictScalars k))
        simp only [W, AuxNs6160.auxDef_9988, LinearMap.coe_mk, AddHom.coe_mk, AuxNs3590.aux_sym_42, map_sum, map_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        · exact (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (L.val.restrictScalars k) h_step_45728 _).symm
        · exact (h_step_1551 (h_step_45728 l)).symm
      rw [aux_sym_7047]
      exact h_step_5243 (Submodule.sub_mem _ (AuxNs6160.submodule_mem_of_derivation_alg_hom_lem ω o ξ hgen e h_step_10424 i D₂)
        (AuxNs6160.submodule_mem_of_derivation_alg_hom_lem ω o ξ hgen e h_step_10424 i' D₂))
    have h1 := AuxNs6160.le_of_intermediate_field_derivation_lem_2 (M := K₂) h_step_10737 W hW u h_step_48323
    have h2 := AuxNs6160.le_of_intermediate_field_derivation_lem hgen (AuxNs6160.auxDef_9988 (E := E) ω o ξ) u hu
      fun j => by
        obtain ⟨D, -, hD⟩ := (he _).2 (AuxNs6160.submodule_alg_hom_mem_lem (M := K) e (h_step_5063 j).2)
        exact ⟨D, hD⟩
    exact h1.trans h2
  have ht : Algebra.trdeg E (IntermediateField.adjoin E (Set.range δ)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range x)) := by
    rw [h_step_12858, IntermediateField.topEquiv.trdeg_eq]; exact h_step_44582
  have aux_sym_9301 := S1.of_intermediate_field_lem_3 h_step_14344 hx h_step_53108.2.1 hxc.2.1 ht
  have aux_sym_7618 := G.aux_lem_16721 hρ (aux_sym_9301.trans aux_sym_7370) (-s)
  simpa only [map_neg, G.aux_eq_lem_282 hρ, sub_neg_eq_add, sub_add_cancel] using aux_sym_7618

end AuxNs3019.AuxNs3294
