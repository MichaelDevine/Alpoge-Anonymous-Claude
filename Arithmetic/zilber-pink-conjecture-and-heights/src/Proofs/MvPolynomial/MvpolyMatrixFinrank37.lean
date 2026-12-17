import Proofs.Scheme.SchemeNumberFieldMvpoly9
import Proofs.MvPolynomial.MvpolyMatrixFinrank39
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq35
import Proofs.MvPolynomial.MvpolyMatrixComplex99
import Proofs.MvPolynomial.MvpolyMatrixComplexMem4
import Proofs.MvPolynomial.MvpolyMatrixSubmodule62
import Proofs.Matrix.MatrixComplexFinsetIff2

section
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.C
open Matrix Complex aux_sym_9078 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
variable (G : AuxStruct184) (l : aux_sym_3875)
include G l
open AuxNs893 (AuxNs873 auxDef_7922)

theorem aux_lem_31861 {aux_sym_6518 : ℕ} (aux_sym_8407 : aux_sym_10729) (good : auxDef_13305 aux_sym_6518) (aux_sym_9404 : aux_sym_7922) (aux_sym_4629 : auxDef_2911) (gc : aux_sym_5553) (aux_sym_5615 : auxDef_11148) (cl : aux_sym_5538) (aux_sym_10135 : auxDef_9635) : schemeFinrankDef_2 aux_sym_6518 := by
  refine fun g => AuxNs873.mono (good g) fun M _ ⟨c, 𝒯, hg⟩ r 𝔲 D => ?_
  have b := aux_sym_9404 g r M c 𝒯 hg
  obtain ⟨d0, q, -⟩ := aux_sym_10135 g r M c 𝒯 hg 𝔲 D
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := q F.aux_sym_4014
  have key : ∀ 𝔥 T, aux_sym_7570 𝔥 T → aux_decl_215 g 𝔲 ≤ 𝔥 → F.auxDef_14139 (aux_sym_10858 g r) D.aux_sym_4243 (aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T)) ∧
      F.dim (aux_sym_10858 g r) D.aux_sym_4243 (aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T)) + Module.finrank ℚ 𝔲 = aux_sym_5355 𝔥 T := fun 𝔥 T a u => by
    obtain ⟨x, hx, e, s⟩ := (cl g r M c 𝒯 hg 𝔥 T a).2.1
    have e1 : aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T) = F.aux_decl_367 (aux_sym_10858 g r) (co M) F.aux_sym_4014 x := by
      refine Set.Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨γ, hγ, y, hy, rfl⟩
        exact ⟨aux_sym_9938 G l (aux_sym_9218 l hγ) hy.1, fun f m z =>
          (aux_lem_28813 m (((b.mem γ).1 hγ).2 y hy.1)).2 ((s hy).2 f m z)⟩
      · obtain ⟨z, hz, p⟩ := mem_of_complex_finset_lem_3 cl hg a (b.off y hy.1) fun n P h o z => hy.2 _ ⟨n, P, h, o, rfl⟩ (z x hx)
        obtain ⟨γ, hγ, e⟩ := b.sep z hz.1 y hy.1 p
        exact ⟨γ, hγ, z, hz, e⟩
    have st : ∀ y ∈ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T), aux_sym_179 (aux_decl_215 g 𝔲) y ⊆ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T) := fun y hy =>
      let ⟨_, h, h'⟩ := aux_le_lem_7532 G l a hy
      (aux_subset_lem_45 (h' 𝔲 u) y).trans h.2
    have e2 : aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T) = D.aux_decl_367 F.aux_sym_4014 x := Set.Subset.antisymm
      (fun y hy => ⟨(e1.le hy).1, fun f m => (e1.le hy).2 f (aux_sym_1323 m)⟩)
      (aux_lem_18486 ((aux_sym_1492 _).2 ⟨e1 ▸ aux_lem_14958 _ _ _ _, st⟩) (aux_mem_lem_2483 _ hx))
    rw [← e, (aux_sym_4257 x hx.1).2.2.2 (e1 ▸ st x (aux_mem_lem_2483 _ hx)), e2, (aux_sym_4257 x hx.1).2.2.1 inferInstance]
    exact ⟨((G.f.fld_1557 _ _ _ _ _ D.model).2 d0 _ inferInstance x hx.1).1, rfl⟩
  have aux_sym_1524 := fun T h => ((l.fld_1691 g r).2.2 T h).2.2.2.2.2 𝔲 D.symm
  refine ⟨⟨?_, ?_, fun p hp => ⟨⟨⟨_, p, (aux_sym_1524 p hp).1, le_sup_right, rfl⟩, aux_mem_lem_2483 _ (aux_mem_lem_1481 _ hp)⟩, ?_⟩,
    fun σ hσ p hp => ?_, fun N => ?_⟩, fun 𝔥 T a u => (key 𝔥 T a u).2⟩
  · obtain ⟨𝔭, T, a, e, h⟩ := aux_eq_lem_14569 G l (g := g) (r := r)
    refine ⟨𝔭, T, a, fun A m => h A ((aux_sym_1524 T a.1).2.1.2.1 A m), ?_⟩
    rw [e]
    refine Set.Subset.antisymm (fun _ => aux_mem_lem_2483 _) ?_
    rintro _ ⟨γ, hγ, y, hy, rfl⟩
    exact aux_sym_9938 G l (aux_sym_9218 l hγ) hy
  · rintro _ ⟨𝔥, T, a, u, rfl⟩
    exact ⟨(key 𝔥 T a u).1, of_finset_lem_339 G aux_sym_8407 hg b aux_sym_5615 D fun y hy => (aux_le_lem_7532 G l a hy).imp fun _ h => h.1⟩
  · rintro _ ⟨⟨𝔥, T, a, u, rfl⟩, m⟩
    obtain ⟨h_step_36266, h, h'⟩ := aux_le_lem_7532 G l a m
    exact aux_lem_19605 G l (fun _ h => h.1) ((aux_subset_lem_45 (sup_le (h.1.aux_le_lem_7911 l) (h' 𝔲 u)) p).trans h.2)
  · obtain ⟨p', u, mk, co⟩ := gc g r M hg.aux_sym_5190.1 hg.aux_sym_7594 σ hσ p hp
    exact ⟨p', of_ring_hom_complex_lem_9 D co, Nat.add_right_cancel ((key _ p' (aux_sym_1524 p' mk.tgt).1 le_sup_right).2.trans
      ((aux_sym_4629 g r σ p p' u 𝔲 mk D.symm).1.trans (key _ p (aux_sym_1524 p hp).1 le_sup_right).2.symm))⟩
  · obtain ⟨𝒩, f, h_step_34408⟩ := (l.aux_sym_3307 g r).2.1 c N hg.red.1
    obtain ⟨s, hs⟩ := b.fin
    refine ((s.finite_toSet.image2 (fun (γ : aux_sym_5458 (g + r)) 𝔥 => aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_47 γ⁻¹.1 '' {x | aux_sym_7570 𝔥 x})) f)).subset ?_
    rintro _ ⟨-, 𝔥, T, a, z, rfl⟩
    obtain ⟨γ, hγ, red⟩ := (l.fld_558 g r).2.2.2.2.2.2 c hg.red.2 T a.1
    obtain ⟨h_step_36266, aux_sym_4629⟩ := aux_exists_lem_379 G γ 𝔥
    obtain ⟨t1, -, t⟩ := aux_lem_4573 G l hγ aux_sym_4629
    obtain ⟨δ, hδ, i, m⟩ := (hs γ hγ).2
    have a' := (t T a.1).2.1 a
    refine ⟨δ, hδ, h_step_36266, (h_step_34408 _ _ red (t1 N z)).1 a', ?_⟩
    dsimp only
    rw [show {x | aux_sym_7570 h_step_36266 x} = aux_sym_47 γ.1 '' aux_sym_179 𝔥 T from (t T a.1).2.2.1 ▸ Set.ext fun x => a'.aux_lem_26489.symm, Set.image_image,
      Set.image_congr fun x (h : x ∈ aux_sym_179 𝔥 T) => (aux_sym_10662 G l hγ (aux_lem_7420 l i) h.1).symm]
    refine Set.Subset.antisymm (aux_lem_19605 G l (fun _ h => h.1) ?_) (aux_lem_19605 G l ?_ fun y hy =>
      ⟨_, inv_mem m, _, ⟨y, hy, rfl⟩, (aux_sym_3653 G l (aux_sym_9218 l m) hy.1).symm⟩) <;> rintro _ ⟨y, hy, rfl⟩
    exacts [⟨_, m, y, hy, rfl⟩, aux_sym_9938 G l (aux_sym_9218 l m) hy.1]

end aux_sym_2832.C
end
end

section
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.C
open Matrix Complex aux_sym_9078 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
variable (G : AuxStruct184) (l : aux_sym_3875)
include G l
open AuxNs893 (AuxNs873 auxDef_7922)

theorem aux_lem_11537 {aux_sym_6518 : ℕ} (aux_sym_8407 : aux_sym_10729) (good : auxDef_13305 aux_sym_6518) (aux_sym_9404 : aux_sym_7922) (gc : aux_sym_5553) (cl : aux_sym_5538) : mvpolyComplexFinsetDef_23 (aux_sym_6518 + 1) := by
  refine fun g => AuxNs873.mono (AuxNs873.aux_decl_400 (good g).up (good (g + g)).aux_decl_394) ?_
  rintro M - ⟨⟨c, 𝒯, hg⟩, c₂, h_step_6179, hg₂⟩ r 𝔮 𝔟 h_step_15204 aux_sym_2540 a a' sl ha hw ha'
  have b := aux_sym_9404 g r M c 𝒯 hg
  obtain ⟨𝔥, h_step_39911⟩ := (l.fld_172 g r g r).2.2.2 𝔮 𝔟 h_step_15204 ha.2.1 sl.le.1 sl.le.2.1 sl.le.2.2.1
  have a₂ := (h_step_39911 _).2 ⟨a, a', rfl, ha, ha', hw⟩
  obtain ⟨π₁, π₂, hπ, aux_sym_6786⟩ := (aux_sym_8407 g r).2 g r M
  let 𝒜 : Set (MvPolynomial (aux_sym_3063 g r M × aux_sym_3063 g r M) ℂ) := {P | (Over F.aux_sym_4014 P ∧ ∃ n, P.IsHomogeneous n) ∧
    ∀ x y, aux_sym_7570 𝔮 x → aux_sym_7570 h_step_15204 y → y ∈ aux_sym_179 𝔟 x → eval (fun k => co M x k.1 * co M y k.2) P = 0}
  have pp : ∀ P ∈ 𝒜, ∀ {x x' y y' : aux_sym_3063 g r M → ℂ}, aux_sym_5591 x x' → aux_sym_5591 y y' → eval (fun k => x k.1 * y k.2) P = 0 →
      eval (fun k => x' k.1 * y' k.2) P = 0 := by
    rintro P ⟨⟨-, n, hP⟩, -⟩ x _ y _ ⟨s, -, rfl⟩ ⟨t, -, rfl⟩ e
    rw [← mul_eq_zero_of_right ((s * t) ^ n) e, ← aux_lem_5346 hP]
    congr 2
    exact funext fun k => mul_mul_mul_comm _ _ _ _
  have key : ∀ p ∈ aux_sym_10858 g r, ∀ p' ∈ aux_sym_10858 g r, (∀ P ∈ 𝒜, eval (fun k => co M p k.1 * co M p' k.2) P = 0) →
      ∃ γ ∈ aux_sym_5353 g r M, ∃ γ' ∈ aux_sym_5353 g r M, aux_sym_7570 𝔮 (aux_sym_47 γ.1 p) ∧ aux_sym_7570 h_step_15204 (aux_sym_47 γ'.1 p') ∧
        aux_sym_47 γ'.1 p' ∈ aux_sym_179 𝔟 (aux_sym_47 γ.1 p) := fun p hp p' hp' h => by
    obtain ⟨z, hz, s, s0, e⟩ := mem_of_complex_finset_lem_3 cl hg₂ a₂ ((aux_sym_9404 _ _ M c₂ h_step_6179 hg₂).off _ (((l.fld_172 g r g r).1 p p').1.2 ⟨hp, hp'⟩))
      fun n P hP o z => by
        rw [funext (hπ p hp p' hp')]
        refine (eval_rename (fun k => (π₁ k, π₂ k)) (fun k => co M p k.1 * co M p' k.2) P).symm.trans
          (h _ ⟨⟨of_mvpoly_subfield_lem_7 o _, n, hP.rename_isHomogeneous⟩,
          fun x y a1 a2 a3 => (eval_rename _ _ P).trans ?_⟩)
        have := z _ (a₂.aux_lem_26489.2 ((h_step_39911 _).2 ⟨x, y, rfl, a1, a2, a3⟩))
        rwa [funext (hπ x a1.1 y a2.1)] at this
    obtain ⟨x, y, rfl, a1, a2, a3⟩ := (h_step_39911 z).1 (a₂.aux_lem_26489.1 hz)
    have e1 : ∀ k k', k.1 = none ∨ k'.1 = none → co M p k * co M p' k' = s * (co M x k * co M y k') := fun k k' h => by
      obtain ⟨i, rfl, rfl⟩ := aux_sym_6786 k k' h
      rw [← hπ p hp p' hp', ← hπ x a1.1 y a2.1, e]; rfl
    obtain ⟨u, hu⟩ := (b.off p hp).2 none
    obtain ⟨u', hu'⟩ := (b.off p' hp').2 none
    have n0 := right_ne_zero_of_mul ((e1 (none, u) (none, u') (.inl rfl)).symm.trans_ne (mul_ne_zero hu hu'))
    obtain ⟨γ, hγ, e2⟩ := b.sep p hp x a1.1 (aux_lem_7253 ⟨_, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n0)) hu',
      funext fun k => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu', e1 k (none, u') (.inr rfl)]; ring⟩)
    obtain ⟨γ', hγ', aux_sym_7858⟩ := b.sep p' hp' y a2.1 (aux_lem_7253 ⟨_, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n0)) hu,
      funext fun k => by
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, mul_comm, e1 (none, u) k (.inl rfl)]; ring⟩)
    exact ⟨γ, hγ, γ', hγ', e2 ▸ a1, aux_sym_7858 ▸ a2, e2 ▸ aux_sym_7858 ▸ a3⟩
  constructor
  · intro 𝔲 D D₁ u c₀ i
    refine (G.f.fld_2850 _ (of_subfield_complex_lem_17 _ _)).2.1 _ ((Set.countable_iUnion (ι := aux_sym_5458 (g + r)) (t := fun δ =>
      (fun y => D₁.θ y i / D₁.θ y c₀) '' {y | aux_sym_7570 𝔮 (aux_sym_47 δ.1 a) ∧ y ∈ aux_sym_179 𝔟 (aux_sym_47 δ.1 a) ∧ aux_sym_7570 h_step_15204 y})
      fun δ => Set.Subsingleton.countable ?_).mono ?_)
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
      exact aux_lem_30461 ((D₁.sep y' hy'.2.2.1 y hy.2.2.1).2 (aux_mem_lem_2483 _
        ((l.fld_1646 g r 𝔮 𝔟 h_step_15204 𝔲 aux_sym_2540 _ y' sl u hy'.1 hy'.2.1 hy'.2.2).2.2.le ⟨hy.2.1, hy'.2.2.aux_lem_26489.2 hy.2.2⟩))) _ _
    rintro _ ⟨σ, fx, rfl⟩
    have aux_sym_8277 : ∀ t ∈ F.aux_sym_4014, σ t = t := fun t h => fx t ((le_sup_left : F.aux_sym_4014 ≤ _) h)
    obtain ⟨p, -, -, c1⟩ := gc g r M hg.aux_sym_5190.1 hg.aux_sym_7594 σ (aux_sym_8277 _ (aux_mem_lem_50 hg.aux_sym_5190.1)) a ha.1
    obtain ⟨p', -, -, c2⟩ := gc g r M hg.aux_sym_5190.1 hg.aux_sym_7594 σ (aux_sym_8277 _ (aux_mem_lem_50 hg.aux_sym_5190.1)) a' ha'.1
    obtain ⟨γ, hγ, γ', hγ', a1, a2, a3⟩ := key p c1.2.1 p' c2.2.1 fun P m => pp P m c1.2.2 c2.2.2 (by
      have := congrArg σ (m.2 a a' ha ha' hw)
      simp only [eval_eq, map_sum, map_mul, map_prod, map_pow, map_zero, aux_sym_8277 _ (m.1.1 _)] at this ⊢
      exact this)
    obtain ⟨δ, hδ, x, hx, e⟩ := (D.sep a ha.1 _ a1.1).1 (aux_lem_29024 (aux_lem_29024 (of_ring_hom_complex_lem_8 (D.aux_sym_82 ha.1) fx)
      (of_ring_hom_complex_lem_9 D c1).2.2) (D.aux_lem_21341 G l hγ c1.2.1))
    have aux_sym_7635 := aux_sym_9218 l hδ
    have w := aux_subset_lem_45 u _ (((aux_lem_4573 G l aux_sym_7635 ((l.fld_664 g r _ ((l.fld_164 g r).2.2.1 δ aux_sym_7635).1).2.1 𝔲)).2.2 a ha.1).2.2.1.le
      ⟨x, hx, e.symm⟩)
    refine Set.mem_iUnion.2 ⟨δ, _, ⟨⟨aux_sym_9938 G l aux_sym_7635 ha.1, ha.2.1, ?_⟩, ⟨a3.1, ?_⟩, a2⟩, ?_⟩
    · simpa using sub_mem a1.2.2 (aux_lem_27600 sl.le.1 w.2)
    · simpa using add_mem a3.2 w.2
    · rw [map_div₀]
      exact aux_lem_30461 (aux_lem_29024 (of_ring_hom_complex_lem_9 D₁ c2).2.2 (D₁.aux_lem_21341 G l hγ' c2.2.1)) _ _
  · obtain ⟨𝒬, s, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset 𝒜).1
      (IsNoetherian.noetherian (Ideal.span 𝒜))
    refine ⟨𝒬, fun P h => (s h).1, fun p hp p' hp' => ⟨fun h => key p hp p' hp' fun P m =>
      (Ideal.span_le (I := RingHom.ker (eval _))).2 h (e.le (Submodule.subset_span m)), ?_⟩⟩
    rintro ⟨γ, hγ, γ', hγ', a1, a2, a3⟩ P h
    exact pp P (s h) (aux_lem_7253 (((b.mem γ).1 hγ).2 p hp)) (aux_lem_7253 (((b.mem γ').1 hγ').2 p' hp')) ((s h).2 _ _ a1 a2 a3)

end aux_sym_2832.C
end
end

section
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.C
open Matrix Complex aux_sym_9078 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
open Finsupp (degree mapDomain linearCombination)
open AuxNs893 (AuxNs873 auxDef_7922)

theorem aux_lem_19997 {aux_sym_6518 : ℕ} (G : AuxStruct184) (l : aux_sym_3875) (aux_sym_8407 : aux_sym_10729) (good : auxDef_13305 aux_sym_6518) (aux_sym_9404 : aux_sym_7922) (cl : aux_sym_5538) : auxDef_9830 aux_sym_6518 := by
  refine fun g => AuxNs873.mono (good g) fun M _ ⟨c₁, 𝒯, hg⟩ r 𝔲 aux_sym_4960 => ?_
  classical
  have b := aux_sym_9404 g r M c₁ 𝒯 hg
  obtain ⟨𝔭, T₀, a₀, e₀, -⟩ := aux_eq_lem_14569 G l (g := g) (r := r)
  have im := (cl g r M c₁ 𝒯 hg 𝔭 T₀ a₀).2.2.2
  rw [e₀] at im
  let φ : (aux_sym_6554 r → ℤ) →ₗ[ℤ] (aux_sym_4202 𝔲 → ℚ) := Fintype.linearCombination ℤ fun o v => v.1 o
  have hφ : ∀ a, a ∈ (LinearMap.ker φ).toAddSubgroup ↔ ∀ v ∈ aux_sym_4202 𝔲, ∑ o, (a o : ℚ) * v o = 0 := fun a => by
    simp only [φ, Submodule.mem_toAddSubgroup, LinearMap.mem_ker, Fintype.linearCombination_apply, funext_iff,
      Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, Pi.zero_apply, Subtype.forall, Pi.mul_apply, Pi.intCast_apply]
  obtain ⟨t, ht⟩ := (Submodule.fg_iff_addSubgroup_fg _).1 (IsNoetherian.noetherian (LinearMap.ker φ))
  rw [← ht] at hφ
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ a ∈ t, ∀ o, (a o).natAbs ≤ K :=
    ⟨t.sup fun a => Finset.univ.sup fun o => (a o).natAbs, fun a h o =>
      (Finset.le_sup (f := fun o => (a o).natAbs) (Finset.mem_univ o)).trans
        (Finset.le_sup (f := fun a => Finset.univ.sup fun o => (a o).natAbs) h)⟩
  let A : Set (aux_sym_3063 g r M →₀ ℕ) := {β | ∀ v ∈ aux_sym_4202 𝔲, wt v β = ∑ o, ((K + 1 : ℕ) : ℚ) * v o}
  have dA : ∀ β ∈ A, degree β = Fintype.card (aux_sym_6554 r) * (K + 1) := fun β h => by
    have := h 1 (.inl rfl)
    simp only [aux_sym_7558, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact_mod_cast this
  have aux_sym_3759 : 0 < Fintype.card (aux_sym_6554 r) * (K + 1) := Nat.mul_pos Fintype.card_pos K.succ_pos
  generalize Fintype.card (aux_sym_6554 r) * (K + 1) = N at dA aux_sym_3759
  have := ((Finsupp.finite_of_degree_le N).subset fun β h => (dA β h).le).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨α, hα, aux_sym_9982⟩ : ∃ α : Fin n → aux_sym_3063 g r M →₀ ℕ, (∀ i, α i ∈ A) ∧ ∀ β ∈ A, ∃ i, α i = β :=
    ⟨fun i => e.symm i, fun i => (e.symm i).2, fun β h => ⟨e ⟨β, h⟩, by simp⟩⟩
  have dg := fun i => dA _ (hα i)
  have hom : ∀ i i', sumDef_207 𝔲 (α i) (α i') := fun i i' => aux_sym_7912.2 fun v h => (hα i v h).trans (hα i' v h).symm
  have up : ∀ o : aux_sym_6554 r, Function.update (fun _ => K + 1) o K + Pi.single o 1 = fun _ => K + 1 := fun o =>
    funext fun o' => by by_cases h : o' = o <;> simp [h]
  choose i₀ h₀ using fun c => aux_sym_9982 (aux_decl_220 c fun _ => K + 1) fun v _ => by rw [sum_eq_lem_514, aux_eq_lem_2537]
  choose ι hι using fun c (k : aux_sym_3063 g r M) => aux_sym_9982 (aux_decl_220 c (Function.update (fun _ => K + 1) k.1 K) + Finsupp.single k 1)
    fun v _ => by rw [sum_eq_lem_514, map_add, aux_eq_lem_2537, aux_lem_25366, up]
  choose aux_sym_6129 hp using fun c i => aux_sym_9982 (aux_decl_220 c (aux_sym_2926 (α i))) fun v h => by rw [← hα i v h, sum_eq_lem_514, aux_eq_lem_2537, sum_eq_lem_514]
  have aux_sym_5416 : ∀ c β, β + degree β • α (i₀ c) = aux_decl_220 c (aux_sym_2926 β) + linearCombination ℕ α (mapDomain (ι c) β) := fun c β => by
    induction β using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' =>
      rw [Finsupp.mapDomain_add, map_add, map_add, map_add, map_add, add_nsmul, add_add_add_comm, h, h',
        add_add_add_comm]
    | single k m =>
      rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, hι, h₀, Finsupp.degree_single, aux_lem_25366, finsupp_eq_lem_155]
      conv_lhs => rw [← up k.1]
      simp only [map_add, finsupp_eq_lem_155, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
      abel
  have lam : ∀ c, ∀ a ∈ AddSubgroup.closure (t : Set (aux_sym_6554 r → ℤ)), ∃ (m : ℕ) (d : aux_sym_6554 r → ℕ) (z : Fin n →₀ ℕ),
      (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ aux_decl_220 c d = linearCombination ℕ α z := fun c a h => by
    have one : ∀ a ∈ AddSubgroup.closure (t : Set (aux_sym_6554 r → ℤ)), (∀ o, (a o).natAbs ≤ K) → ∃ (m : ℕ) (d : aux_sym_6554 r → ℕ)
        (z : Fin n →₀ ℕ), (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ aux_decl_220 c d = linearCombination ℕ α z := fun a h h' => by
      have e : ∀ o, ((K + 1 + a o).toNat : ℤ) = K + 1 + a o := fun o => by have := h' o; omega
      obtain ⟨i, hi⟩ := aux_sym_9982 (aux_decl_220 c fun o => (K + 1 + a o).toNat) fun v aux_sym_6589 => by
        rw [sum_eq_lem_514, aux_eq_lem_2537, ← add_zero (∑ o, ((K + 1 : ℕ) : ℚ) * v o), ← (hφ a).1 h v aux_sym_6589, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun o _ => by rw [← Int.cast_natCast, e]; push_cast; ring
      exact ⟨1, fun o => (K + 1 + a o).toNat, Finsupp.single i 1, fun o => by rw [e]; simp, by simp [hi]⟩
    refine AddSubgroup.closure_induction'' (fun a h => ?_) (fun a h => ?_) ?_ (fun a a' _ _ h h' => ?_) h
    · exact one a (AddSubgroup.subset_closure h) (hK a h)
    · exact one _ (neg_mem (AddSubgroup.subset_closure h)) fun o => by simpa using hK a h o
    · exact ⟨0, 0, 0, by simp, by simp⟩
    · obtain ⟨m, d, z, h1, h2⟩ := h
      obtain ⟨m', d', z', h_step_48525, h2'⟩ := h'
      exact ⟨m + m', d + d', z + z', fun o => by
        rw [Pi.add_apply, Pi.add_apply, Nat.cast_add, h1, h_step_48525]; push_cast; ring, by rw [map_add, map_add, h2, h2']⟩
  have aux_sym_5479 : ∀ {x : aux_sym_3063 g r M → ℂ} {c}, (∀ o, x (o, c o) ≠ 0) → ∀ d, aux_sym_1403 x (aux_decl_220 c d) ≠ 0 := fun h d => by
    rw [prod_eq_of_complex_lem_3]; exact Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)
  have gen : ∀ T ∈ aux_sym_10858 g r, ∀ s : Finset (aux_sym_3063 g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, sumDef_207 𝔲 β β') →
      ∃ (γ : aux_sym_3063 g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
        ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l) := fun T hT s hs => by
    choose c hc using (b.off T hT).2
    rcases s.eq_empty_or_nonempty with rfl | ⟨β₀, hβ₀⟩
    · exact ⟨0, 0, by simp, by simp⟩
    obtain ⟨n₀, d₀, hd⟩ : ∃ (n₀ : ℕ) (d₀ : aux_sym_6554 r → ℕ), ∀ o, aux_sym_2926 β₀ o + d₀ o = n₀ * (K + 1) :=
      ⟨Finset.univ.sup (aux_sym_2926 β₀), fun o => _ - aux_sym_2926 β₀ o, fun o => Nat.add_sub_cancel'
        ((Finset.le_sup (Finset.mem_univ o)).trans (Nat.le_mul_of_pos_right _ K.succ_pos))⟩
    have : ∀ β ∈ s, ∀ᶠ m : ℕ in atTop, ∃ z, β + (aux_decl_220 c d₀ + m • α (i₀ c)) = linearCombination ℕ α z := fun β hβ => by
      obtain ⟨m, d, z, h1, h2⟩ := lam c (fun o => (aux_sym_2926 β o : ℤ) - aux_sym_2926 β₀ o) ((hφ _).2 fun v aux_sym_6589 => by
        have := aux_sym_7912.1 (hs β hβ β₀ hβ₀) v aux_sym_6589
        rw [sum_eq_lem_514, sum_eq_lem_514, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
        simpa only [Int.cast_sub, Int.cast_natCast, sub_mul] using this)
      refine (eventually_ge_atTop (degree β + m)).mono fun m' h => ?_
      obtain ⟨m'', rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨mapDomain (ι c) β + z + Finsupp.single (i₀ c) (n₀ + m''), ?_⟩
      have : aux_decl_220 c (aux_sym_2926 β) + aux_decl_220 c d₀ + m • α (i₀ c) = aux_decl_220 c d + n₀ • α (i₀ c) := by
        rw [h₀, ← map_nsmul, ← map_nsmul, ← map_add, ← map_add, ← map_add]
        refine congrArg _ (funext fun o => ?_)
        have := hd o
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        zify at this ⊢
        linear_combination this - h1 o
      rw [map_add, map_add, Finsupp.linearCombination_single, ← h2, add_nsmul, add_nsmul, add_nsmul]
      calc _ = β + degree β • α (i₀ c) + aux_decl_220 c d₀ + m • α (i₀ c) + m'' • α (i₀ c) := by abel
        _ = aux_decl_220 c (aux_sym_2926 β) + aux_decl_220 c d₀ + m • α (i₀ c) + linearCombination ℕ α (mapDomain (ι c) β) + m'' • α (i₀ c) := by
          rw [aux_sym_5416]; abel
        _ = _ := by rw [this]; abel
    obtain ⟨m, hm⟩ := ((eventually_all_finset s).2 this).exists
    obtain ⟨z₀, e₀⟩ := hm β₀ hβ₀
    refine ⟨aux_decl_220 c d₀ + m • α (i₀ c), degree z₀, aux_iff_lem_1413.1 (by
      rw [aux_eq_lem_2507, aux_eq_lem_9712, h₀]; exact mul_ne_zero (aux_sym_5479 hc _) (pow_ne_zero _ (aux_sym_5479 hc _))), fun β hβ => ?_⟩
    obtain ⟨z, e⟩ := hm β hβ
    rw [e]
    refine rep z _ (Nat.eq_of_mul_eq_mul_right aux_sym_3759 ?_)
    rw [← aux_eq_lem_11961 dg, ← aux_eq_lem_11961 dg, ← e, ← e₀, map_add, map_add _ β₀, (hs β hβ β₀ hβ₀).1]
  refine ⟨⟨n, α, Finset.univ.filter fun V => ∃ U ∈ 𝒯, ∃ c : aux_sym_6554 r → aux_sym_6119 g M, ∀ i, (∀ x : aux_sym_3063 g r M → ℂ,
    (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → aux_sym_1403 x (α i) ≠ 0) → i ∈ V, aux_sym_4960,
    ⟨fun T hT e => ?_, fun T hT => ?_, fun y _ ⟨V, hV, aux_sym_3895⟩ hy => ?_⟩, fun T hT T' hT' => ⟨fun ⟨ρ, aux_sym_9724, hρ⟩ => ?_, ?_⟩,
    fun π i => aux_sym_9982 _ fun v h => ?_, hom, gen⟩⟩
  · choose c hc using (b.off T hT).2
    exact aux_sym_5479 hc (fun _ => K + 1) (by rw [← h₀]; exact congrFun e (i₀ c))
  · obtain ⟨⟨U, hU, h⟩, h'⟩ := b.off T hT
    choose c hc using h'
    exact ⟨Finset.univ.filter fun i => aux_sym_1403 (co M T) (α i) ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, U, hU, c,
      fun i a => Finset.mem_filter.2 ⟨Finset.mem_univ _, a _ (Finset.prod_ne_zero_iff.1 h) hc⟩⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩
  · obtain ⟨U, hU, c, hc⟩ := (Finset.mem_filter.1 hV).2
    replace hc := fun i h => Finset.prod_ne_zero_iff.1 aux_sym_3895 i (hc i h)
    have aux_sym_8121 : ∀ z z', linearCombination ℕ α z = linearCombination ℕ α z' → aux_sym_1403 y z = aux_sym_1403 y z' := fun z z' e => by
      have := hy (degree z) (monomial z 1 - monomial z' 1) ((isHomogeneous_monomial _ rfl).sub (isHomogeneous_monomial _
        (Nat.eq_of_mul_eq_mul_right aux_sym_3759 (by rw [← aux_eq_lem_11961 dg, ← aux_eq_lem_11961 dg, e])))) fun T _ => by
          rw [map_sub, eval_eq_of_complex_lem_14, eval_eq_of_complex_lem_14, eq_of_complex_lem_435, eq_of_complex_lem_435, e, sub_self]
      rwa [map_sub, eval_eq_of_complex_lem_14, eval_eq_of_complex_lem_14, one_mul, one_mul, sub_eq_zero] at this
    obtain ⟨w, hw, aux_sym_8790⟩ := aux_sym_1516 (Set.range fun o i => (aux_sym_2926 (α i) o : ℚ)) (fun i => y (aux_sym_6129 c i))
      (fun i => hc _ fun x _ h => hp c i ▸ aux_sym_5479 h _) fun p q h => by
        have := aux_sym_8121 (∑ i, Finsupp.single (aux_sym_6129 c i) (p i)) (∑ i, Finsupp.single (aux_sym_6129 c i) (q i)) (by
          simp only [map_sum, Finsupp.linearCombination_single, hp, ← map_nsmul (aux_decl_220 c)]
          rw [← map_sum, ← map_sum]
          refine congrArg _ (funext fun o => ?_)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact_mod_cast h (fun i => (aux_sym_2926 (α i) o : ℚ)) ⟨o, rfl⟩)
        simpa only [sum_prod_eq_of_finset_lem_2, finsupp_eq_lem_18] using this
    rw [← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨τ, rfl⟩ := hw
    have aux_sym_3129 : y (i₀ c) ≠ 0 := hc _ fun x _ h => h₀ c ▸ aux_sym_5479 h _
    have aux_sym_2778 : ∀ k, (∀ x : aux_sym_3063 g r M → ℂ, (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → x k ≠ 0) →
        ex (τ k.1) * y (ι c k) ≠ 0 := fun k h => mul_ne_zero (aux_ne_zero_lem_866 _) (hc _ fun x a a' => by
      rw [hι, aux_eq_lem_2507, finsupp_eq_lem_18, pow_one]; exact mul_ne_zero (aux_sym_5479 a' _) (h x a a'))
    obtain ⟨T, hT, par⟩ := im (fun k => ex (τ k.1) * y (ι c k)) ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun u h =>
      aux_sym_2778 _ fun x a _ => a u h⟩, fun o => ⟨c o, aux_sym_2778 _ fun x _ a => a o⟩⟩ fun m P hP h => by
        have := hy _ (X (i₀ c) * bind₁ (fun k => C (ex (τ k.1)) * X (ι c k)) P) ((isHomogeneous_X _ _).mul
          (hP.aeval _ fun k => isHomogeneous_C_mul_X _ _)) fun T hT => by
            rw [map_mul, eval_X, eval_eq_lem_132]
            refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n0 => ?_)
            have : ∀ o, co M T (o, c o) ≠ 0 := fun o z => n0 (by
              change aux_sym_1403 _ _ = 0
              rw [h₀, prod_eq_of_complex_lem_3]
              exact Finset.prod_eq_zero (Finset.mem_univ o) (by rw [z, zero_pow K.succ_ne_zero]))
            obtain ⟨T', hT', s, e⟩ := aux_sym_226 (M := M) l aux_sym_8407 hT fun o => mul_ne_zero (aux_ne_zero_lem_866 (τ o))
              (aux_sym_5479 this (Function.update (fun _ => K + 1) o K))
            rw [← mul_eq_zero_of_right (s ^ m) (h T' hT'), ← aux_lem_5346 hP, ← e]
            congr 2
            funext k
            rw [map_mul, eval_C, eval_X, mul_assoc]
            exact congrArg _ (by change aux_sym_1403 _ _ = _; rw [hι, aux_eq_lem_2507, finsupp_eq_lem_18, pow_one])
        rw [map_mul, eval_X, eval_eq_lem_132] at this
        simpa only [map_mul, eval_C, eval_X] using (mul_eq_zero.1 this).resolve_left aux_sym_3129
    refine ⟨T, hT, aux_lem_29024 (aux_lem_7989 dg par) (aux_lem_7253 ⟨y (i₀ c) ^ N, pow_ne_zero _ aux_sym_3129, funext fun i => ?_⟩)⟩
    have := aux_sym_8121 (Finsupp.single i 1 + Finsupp.single (i₀ c) N) (Finsupp.single (aux_sym_6129 c i) 1 + mapDomain (ι c) (α i)) (by
      simp only [map_add, Finsupp.linearCombination_single, one_smul, hp, ← aux_sym_5416, dg])
    simp only [aux_eq_lem_2507, finsupp_eq_lem_18, pow_one, aux_eq_lem_2940] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, this, aux_sym_8790]
    refine (eq_of_complex_lem_632 _ _ _).trans ?_
    rw [eq_of_complex_lem_447, sum_eq_lem_514]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, Rat.cast_natCast, mul_comm (τ _)]
  · have cr : ∀ β β', sumDef_207 𝔲 β β' → aux_sym_1403 (co M T') β * aux_sym_1403 (co M T) β' = aux_sym_1403 (co M T') β' * aux_sym_1403 (co M T) β := fun β β' h => by
      obtain ⟨γ, e, j, j', n0, k⟩ := aux_sym_10162 (gen T' hT') h
      have s : ∀ j : Fin e → Fin n, ∏ i, aux_sym_176 α (co M T') (j i) = ρ ^ e * ∏ i, aux_sym_176 α (co M T) (j i) := fun j => by
        simp [hρ, Finset.prod_mul_distrib]
      refine mul_right_cancel₀ n0 ?_
      rw [mul_right_comm, (k _).1, mul_right_comm _ (aux_sym_1403 (co M T) β), (k _).2, s, s, ← (k _).1, ← (k _).2]
      ring
    choose c hc using (b.off T hT).2
    have e1 : ∀ k, co M T' k = co M T' (k.1, c k.1) / co M T (k.1, c k.1) * co M T k := fun k => by
      rw [div_mul_eq_mul_div, eq_div_iff (hc _)]
      simpa using cr (Finsupp.single k 1) (Finsupp.single (k.1, c k.1) 1) (aux_lem_28150 (by simp))
    obtain ⟨w, hw, aux_sym_8790⟩ := aux_sym_1516 (aux_sym_4202 𝔲) (fun o => co M T' (o, c o) / co M T (o, c o))
      (fun o => let ⟨u, h⟩ := (b.off T' hT').2 o; left_ne_zero_of_mul ((e1 (o, u)).symm.trans_ne h)) fun p q h => by
        simp only [div_pow, Finset.prod_div_distrib, ← prod_eq_of_complex_lem_3]
        rw [div_eq_div_iff (aux_sym_5479 hc _) (aux_sym_5479 hc _)]
        exact cr _ _ (aux_sym_7912.2 fun v aux_sym_6589 => by rw [sum_eq_lem_514, sum_eq_lem_514, aux_eq_lem_2537, aux_eq_lem_2537, h v aux_sym_6589])
    obtain ⟨a, S, m, e2⟩ := complex_eq_of_submodule_lem hw
    obtain ⟨m', aux_sym_7858⟩ := aux_eq_lem_15581 l aux_sym_8407 hT (aux_lem_6210 aux_sym_4960 m)
    obtain ⟨γ, hγ, e⟩ := b.sep _ m' T' hT' ⟨ex a, aux_ne_zero_lem_866 a, funext fun k => by
      rw [e1, Pi.smul_apply, aux_sym_7858, aux_sym_8790, e2, aux_lem_32162, smul_eq_mul, mul_assoc]⟩
    exact ⟨γ, hγ, _, (aux_lem_8873 l aux_sym_4960 hT).ge ⟨S, m, rfl⟩, e⟩
  · rintro ⟨γ, hγ, T₁, h, rfl⟩
    refine aux_lem_29024 ?_ (aux_lem_7989 dg (((b.mem γ).1 hγ).2 T₁ h.1))
    obtain ⟨S, m, rfl⟩ := (aux_lem_8873 l aux_sym_4960 hT).le h
    choose c hc using (b.off T hT).2
    exact ⟨_, aux_ne_zero_lem_866 (aux_decl_439 (α (i₀ c)) S), funext fun i =>
      (aux_eq_lem_8435 l aux_sym_8407 hT (aux_lem_6210 aux_sym_4960 m) (α i)).trans (by rw [eq_of_complex_lem_344 (hom i (i₀ c)) m]; rfl)⟩
  · rw [← hα i v h]
    induction α i using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' => rw [Finsupp.mapDomain_add, map_add, map_add, h, h']
    | single k e => simp

end aux_sym_2832.C
end
end

section
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N
open AuxNs893 (AuxNs873 auxDef_7922)

theorem aux_lem_4042 {aux_sym_6518 : ℕ} (G : AuxStruct184) (l : aux_sym_3875) (b : aux_sym_10213) (go : auxDef_13305 aux_sym_6518) (al : schemeFinrankDef_2 aux_sym_6518) :
    auxDef_547 aux_sym_6518 := fun g => AuxNs873.mono (AuxNs873.aux_decl_400 (go g) (al g))
    fun M _ ⟨⟨c, 𝒯, hg⟩, ha⟩ r 𝔲 D V hV p hp => by
  have hs := (ha r 𝔲 D).1
  have cl := fun p hp => (hs.sub _ (hs.least p hp).1.1).1.1
  have s1 : ∀ p ∈ aux_sym_10858 g r, ∀ p' ∈ aux_sym_10858 g r, aux_sym_5591 (D.θ p) (D.θ p') → D.aux_sym_251 p' ⊆ D.aux_sym_251 p := fun p hp p' hp' e =>
    (hs.least p' hp').2 ⟨(hs.least p hp).1.1, aux_lem_14402 (cl p hp) (hs.least p hp).1.2 hp' e⟩
  obtain ⟨_, nm⟩ := (b.aux_sym_9596 g r M c 𝒯 hg).fin
  have sp : ∀ γ, AuxNs3229 γ → ∀ p ∈ aux_sym_10858 g r, D.aux_sym_251 (aux_sym_47 γ.1 p) = aux_sym_47 γ.1 '' D.aux_sym_251 p := fun γ hγ p hp => by
    rw [AuxNs462.aux_sym_251, ← ((aux_lem_4573 G l hγ (aux_lem_30314 G l hγ 𝔲 hp)).2.2 p hp).2.2.1]
    refine Set.ext fun _ => ⟨?_, ?_⟩
    · rintro ⟨δ, h1, _, ⟨T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ (aux_lem_7420 l hγ)).1 δ h1
      refine ⟨_, ⟨_, h3, T, h2, rfl⟩, ?_⟩
      rw [← aux_sym_10662 G l (aux_sym_9218 l h3) hγ h2.1, ← aux_sym_10662 G l hγ (aux_sym_9218 l h1) h2.1]
      congr 2
      group
    · rintro ⟨_, ⟨δ, h1, T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ hγ).1 δ h1
      refine ⟨_, h3, _, ⟨T, h2, rfl⟩, ?_⟩
      rw [← aux_sym_10662 G l (aux_sym_9218 l h1) hγ h2.1, ← aux_sym_10662 G l hγ (aux_sym_9218 l h3) h2.1, inv_mul_cancel_right]
  refine ⟨fun p' hp' e => (and_iff_left_of_imp fun e' ⟨W, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ => ⟨W, a1, aux_lem_14402 a1.1 a2 hp (aux_lem_7253 e),
    a3, aux_sym_6438, e' ▸ aux_sym_6135⟩).2 ((s1 p hp p' hp' e).antisymm (s1 p' hp' p hp (aux_lem_7253 e))), fun γ hγ =>
      ⟨(eq_of_finset_lem_261 G b hg D hγ hV).1, sp γ hγ p hp, fun ⟨W, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ => ?_⟩⟩
  have hi := aux_lem_7420 l hγ
  obtain ⟨-, aux_sym_8407, aux_sym_6691⟩ := eq_of_finset_lem_261 G b hg D hi a1.1
  refine ⟨_, aux_sym_8407 a1, ⟨_, a2, aux_sym_3653 G l hγ hp⟩, Set.image_subset_iff.2 fun T hT => (a3 hT).elim fun T' h => ?_,
    aux_sym_6438.trans aux_sym_6691.ge, Set.forall_mem_image.2 fun T hT => ?_⟩
  · rw [Set.mem_preimage, ← h.2, aux_sym_3653 G l hγ (aux_sym_4359 hV h.1)]
    exact h.1
  · have h := aux_sym_4359 a1.1 hT
    have := aux_sym_6135 T hT
    rw [sp γ hγ p hp] at this
    rw [sp _ hi T h]
    exact ((eq_of_finset_lem_261 G b hg D hi (cl T h)).2.2.trans_le this).trans_eq
      (congrArg₂ _ (eq_of_finset_lem_261 G b hg D hγ (cl p hp)).2.2 aux_sym_6691.symm)

end aux_sym_2832
end
end

section
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N
open AuxNs893 (AuxNs873 auxDef_7922)

theorem aux_lem_5334 {aux_sym_6518 : ℕ} (G : AuxStruct184) (l : aux_sym_3875) (k : aux_sym_6675) (b : aux_sym_10213) (a : aux_sym_4146) (go : auxDef_13305 aux_sym_6518)
    (al : schemeFinrankDef_2 aux_sym_6518) (am : complexDistDef_5 aux_sym_6518) : complexDistDef_22 aux_sym_6518 := fun g =>
    AuxNs873.mono (AuxNs873.aux_decl_400 (AuxNs873.aux_decl_400 (go g) (al g)) (am g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ha⟩, as⟩ r 𝔲 D V Z T₁ hV hT₁ hO aux_sym_5944 hn hr => by
  obtain ⟨c₀, hc⟩ := ((b.aux_sym_9596 g r M c 𝒯 hg).off _ hO.1).2 none
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 (D.aux_sym_82 hO.1)
  have c1 := of_complex_lem_331 b hT₁ M
  obtain ⟨T, hT, e0, h1, h2, h3, h4⟩ := complex_dist_of_eventually_lem l hT₁ (P := fun p => (co M p (none, c₀) ≠ 0 ∧ aux_sym_176 D.α (co M p) i₀ ≠ 0) ∧
    (∀ i, aux_sym_176 Z.β (co M p) i ≠ 0 ∧ aux_sym_176 Z.β' (co M p) i ≠ 0) ∧ p ∈ V ∩ Z.Z) (((aux_lem_19921 c1 hc).and (aux_lem_19921 (of_complex_lem_780 c1 D.α) hi)).and
      ((eventually_all.2 fun i => (aux_lem_19921 (of_complex_lem_780 c1 Z.β) (hO.2 i).1).and (aux_lem_19921 (of_complex_lem_780 c1 Z.β') (hO.2 i).2)).and
        (eventually_of_mem (ball_mem_nhds _ one_pos) aux_sym_5944))) hn
  obtain ⟨𝔩, a1, a2, a3⟩ := as r T (none, c₀) hT h2 fun t h => (h1 t h).1.1
  rw [e0] at hr ⊢
  have c2 := of_complex_lem_331 b hT M
  have aux_sym_10146 : aux_sym_8435 fun t => D.θ (T t) := of_complex_lem_780 c2 D.α
  obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648⟩ := complex_dist_mem_of_finset_lem G (θ := D.θ) D.model aux_sym_10146 fun t h => ⟨hT.2 t h, (h1 t h).1.2⟩
  have aux_sym_10046 : aux_sym_8435 fun t => F.aux_sym_138 D.θ i₀ (T t) := fun i => (aux_sym_10146 i).fun_div (aux_sym_10146 i₀) fun t h => (h1 t h).1.2
  have aux_sym_4544 : aux_sym_8435 fun t => F.aux_sym_138 (co M) (none, c₀) (T t) := fun i => (c2 i).fun_div (c2 _) fun t h => (h1 t h).1.1
  have h_step_39768 := (G.f.fld_1842 _ _ _ _ _ aux_sym_10046 aux_sym_4544 aux_sym_4648).2 fun j => mvpoly_poly_ne_zero_lem_6 k aux_sym_10046 (f := fun t => F.aux_sym_138 (co M) (none, c₀) (T t) j)
    (fun _ => aux_sym_4544 j) fun t ht => of_complex_lem_278 (x := D.θ (T t)) (h1 t ht).1.2
      (((b.fld_1274 g r M c 𝒯 hg 𝔲 D).2 Z _ ⟨hT.2 t ht, (h1 t ht).2.1⟩).2.2.1 (h1 t ht).2.2.2 _ j)
  have aux_sym_6135 := a3 (0 + aux_sym_5355 𝔩 (T 0)) _ (finrank_complex_of_submodule_lem_2 G (w := fun _ => Empty.elim) (·.elim) hT.1 (fun j => (j 0).elim)
    fun Δ h => mem_of_complex_dist_lem_3 l h a1 a2) h_step_39768
  have aux_sym_6438 := a3 _ _ (h3 _ (hr 𝔩 a1 (h4 _ _ a1 a2))) h_step_39768
  obtain ⟨𝔥, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩ := aux_le_lem_9584 l D.symm a1
  have aux_sym_9878 := (ha r 𝔲 D).2 _ _ n1 aux_sym_6544
  have aux_sym_6223 := AuxNs462.finrank_eq_lem_9 l (ha r 𝔲 D) a1.1
  have aux_sym_9923 : D.aux_sym_1043 _ := ⟨_, _, n1, aux_sym_6544, rfl⟩
  refine ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490 V hV fun t h => (h1 t h).2.2.1, by omega, fun τ hτ => (D.aux_lem_17863 G (((ha r 𝔲 D).1.least τ
    (aux_sym_4359 aux_sym_3055.1 hτ)).2 ⟨aux_sym_9923, aux_sym_9490 _ ((ha r 𝔲 D).1.sub _ aux_sym_9923).1.1 (fun t h => aux_mem_lem_2483 _ (aux_subset_lem_45 aux_sym_1186 _ (a2 t h))) hτ⟩)).trans ?_⟩
  simp only [AuxNs462.aux_sym_3558, AuxNs462.aux_sym_4243] at aux_sym_9878 aux_sym_6223 ⊢
  omega

end aux_sym_2832
end
end

section
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N
open AuxNs893 (AuxNs873 auxDef_7922)

theorem aux_lem_18383 {aux_sym_6518 : ℕ} (G : AuxStruct184) (l : aux_sym_3875) (b : aux_sym_10213) (go : auxDef_13305 aux_sym_6518) (ju : complexDistDef_22 aux_sym_6518)
    (aux_sym_7230 : auxDef_547 aux_sym_6518) : complexDistDef_10 aux_sym_6518 := fun g =>
    AuxNs873.mono (AuxNs873.aux_decl_400 (AuxNs873.aux_decl_400 (go g) (ju g)) (aux_sym_7230 g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ju⟩, aux_sym_7230⟩ r 𝔲 D V T₁ hV hT₁ h1 h2 ⟨t₀, t1, t2⟩ => by
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have hp := hT₁.2 0 z0
  obtain ⟨⟨_, -, s1⟩, s2⟩ := b.fld_1274 g r M c 𝒯 hg 𝔲 D
  obtain ⟨Z, -, aux_sym_5944⟩ := s1 _ hp
  obtain ⟨aux_sym_7098, -, -, S, aux_sym_9858, aux_sym_4813⟩ := s2 Z _ aux_sym_5944
  obtain ⟨T, hT, e0, r1, -, r2, aux_sym_1252⟩ := complex_dist_of_eventually_lem l hT₁ (P := fun p => p ∈ V ∧ (AnalyticAt ℂ S fun i j => p i j) ∧
    Matrix.of (S p) ∈ aux_sym_9204 ℂ 𝔲 ∧ p + aux_sym_161 g (Matrix.of (S p)) ∈ Z.Z) ((eventually_of_mem (ball_mem_nhds _ one_pos) h1).and
      (complex_analytic_lem_16 hT₁ aux_sym_9858 aux_sym_4813)) ⟨t₀, t1, fun e => t2 (by rw [e]; exact aux_mem_lem_1481 _ hp)⟩
  rw [e0] at hp aux_sym_7098 t2 ⊢
  have m := fun T h => ((l.fld_1691 g r).2.2 T h).2.2.2.2.2 𝔲 D.symm
  obtain ⟨U, aux_sym_1384⟩ : ∃ U : ℂ → aux_sym_3628 (g + r), ∀ t, U t = T t + aux_sym_161 g (Matrix.of (S (T t))) := ⟨_, fun _ => rfl⟩
  have a1 : ∀ t ∈ ball (0 : ℂ) 1, U t ∈ aux_sym_179 (aux_decl_215 g 𝔲) (T t) := fun t h => (m _ (hT.2 t h)).2.2.2.ge ⟨_, (r1 t h).2.2.1, aux_sym_1384 t⟩
  have a3 := of_matrix_complex_lem_127 hT (fun t h => (r1 t h).2.1) aux_sym_1384
  have aux_sym_6438 := a1 0 z0
  have w := fun T T' h h' => ((l.fld_256 g r _ T (m T h).2.1).2.1 T' h').2.1
  have hV' := ((((b.aux_sym_10487 g r M c 𝒯 hg 𝔲 D).2.1 ⊤).2.1 V).1 hV).2
  refine ((aux_sym_7230 r 𝔲 D V hV _ hp).1 _ aux_sym_6438.1 ((D.sep _ hp _ aux_sym_6438.1).2 (aux_mem_lem_2483 _ aux_sym_6438))).2 (ju r 𝔲 D V Z U hV
    ⟨a3, fun t h => (a1 t h).1⟩ (aux_sym_7098 aux_sym_6438) (fun t h => ⟨hV' _ (r1 t h).1 (a1 t h), by rw [aux_sym_1384]; exact (r1 t h).2.2.2⟩) ?_
      fun 𝔩 aux_sym_8407 aux_sym_6691 => finrank_complex_of_submodule_lem_2 G hT.1 a3 (r2 _ h2) (U := aux_sym_5617 (𝔩 ⊓ aux_sym_2974 𝔲 (U 0)) (U 0)) fun Δ h => ?_)
  · by_contra! h
    refine t2 (aux_sym_1252 _ _ (m _ hp).2.1 (fun t ht => ?_) t₀ t1)
    rw [← w _ _ hp aux_sym_6438, ← h t ht, w _ _ (hT.2 t ht) (a1 t ht)]
    exact aux_mem_lem_1481 _ (hT.2 t ht)
  rw [((l.fld_256 g r _ _ aux_sym_8407).2.2.2.1 _ ((m _ aux_sym_6438.1).1.aux_sym_9307 l)).2.2.1]
  exact ⟨mem_of_complex_dist_lem_3 l h aux_sym_8407 aux_sym_6691, aux_le_lem_7238 le_sup_right _ (complex_le_lem_8 l D.symm aux_sym_6438.1 (mem_of_submodule_complex_lem_12 h fun t ht =>
    ⟨_, (r1 t ht).2.2.1, by rw [aux_sym_1384, add_sub_cancel_left]; rfl⟩))⟩

end aux_sym_2832
end
end

section
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.K
open Matrix aux_sym_9078
variable {g r M : ℕ}
open AuxNs893 (AuxNs873 auxDef_7922)

theorem aux_lem_31315 (aux_sym_6518 : ℕ) : sumProdDef_6 aux_sym_6518 := by
  refine fun g M _ r 𝔲 D => ⟨fun T hT k e _ hk h0 h1 => ?_, fun i i' _ => aux_sym_7912.1 (D.hom i i')⟩
  classical
  let p : aux_sym_3063 g r M →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (e j).toNat
  let n : aux_sym_3063 g r M →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (-e j).toNat
  have d : ∀ j, (p j : ℤ) - n j = e j := fun j => Int.toNat_sub_toNat_neg _
  have l : sumDef_207 𝔲 p n := aux_sym_7912.2 ⟨by
    simp only [← d, Finset.sum_sub_distrib, sub_eq_zero] at h0
    exact_mod_cast h0, fun S hS => by simpa only [← d, Int.cast_sub, Int.cast_natCast] using h1 S hS⟩
  obtain ⟨γ, m, h2, h3⟩ := D.gen T hT {p, n} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [⟨rfl, fun _ _ => rfl⟩, l, ⟨l.1.symm, fun S hS => (l.2 S hS).symm⟩, ⟨rfl, fun _ _ => rfl⟩])
  obtain ⟨a, ha⟩ := h3 p (by simp)
  obtain ⟨b, hb⟩ := h3 n (by simp)
  have aux_sym_1403 : ∀ (β : aux_sym_3063 g r M →₀ ℕ) (a : Fin m → Fin D.n), β + γ = ∑ l, D.α (a l) →
      (∏ j, aux_sym_2832.co M T j ^ β j) * ∏ j, aux_sym_2832.co M T j ^ γ j = ∏ l, D.θ T (a l) := fun β a h => by
    simp only [AuxNs462.θ, aux_sym_176, fun β : aux_sym_3063 g r M →₀ ℕ => Finsupp.prod_fintype β (fun k e => aux_sym_2832.co M T k ^ e) fun _ => pow_zero _]
    rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_add, Finset.prod_pow_eq_pow_sum, ← Finsupp.add_apply, h, Finsupp.coe_finsetSum, Finset.sum_apply]
  have aux_sym_6713 : ∏ j, aux_sym_2832.co M T j ^ γ j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by
    by_cases h : j ∈ γ.support
    · exact pow_ne_zero _ (h2 j h)
    · rw [Finsupp.notMem_support_iff.1 h, pow_zero]; exact one_ne_zero
  have z : ∀ (x : ℂ) (e : ℤ), x ^ e = x ^ e.toNat / x ^ (-e).toNat := fun x e => by
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg e <;> simp
  rw [Finset.prod_congr rfl fun j _ => z _ (e j), Finset.prod_div_distrib, ← mul_div_mul_right _ _ aux_sym_6713]
  refine (congrArg₂ (· / ·) (aux_sym_1403 p a ha) (aux_sym_1403 n b hb)).symm ▸ ?_
  beta_reduce
  rw [← Finset.prod_div_distrib]
  exact prod_mem fun l _ => hk (a l, b l)

end aux_sym_2832.aux_sym_7288.K
end
end

