module
public import Proofs.ZMod.ZmodFinset3
public import Proofs.Finset.FinsetIUnionNe3
public import Proofs.ZMod.ZmodSqrtNnrealLe2
public import Proofs.ZMod.ZmodFinsetCard35
public import Proofs.ZMod.ZmodFinsetSum

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_1256

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace RingHomZmodNs4

theorem zmod_sum_eq_of_ring_hom_lem_4 {m q : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (x : aux_sym_8728 D q) :
    ρ (aux_sym_1850 b x) = ∑ j, ρ (b j) * (((x j).val : ℤ) : ZMod m) := by
  unfold aux_sym_1850
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul, mul_comm]

theorem aux_eq_lem_9834 {q : ℕ} (b : Module.Basis D ℤ O) (x : aux_sym_8728 D q) (j : D) :
    b.repr (aux_sym_1850 b x) j = ((x j).val : ℤ) := by
  unfold aux_sym_1850
  rw [Module.Basis.repr_sum_self]

theorem zmod_eq_lem_163 {q q' : ℕ} (b : Module.Basis D ℤ O) (x : aux_sym_8728 D q) (y : aux_sym_8728 D q') (v : ℕ) (j : D) :
    auxDef_3892 b x (-(v : ℤ) • aux_sym_1850 b y) j = x j + ((-(v : ℤ) * ((y j).val : ℤ) : ℤ) : ZMod q) := by
  show x j + ((b.repr (-(v : ℤ) • aux_sym_1850 b y) j : ℤ) : ZMod q) = _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, aux_eq_lem_9834]

theorem aux_eq_lem_4866 {Γ : Type} (g : auxDef_4947) {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) (P : Γ → Prop) :
    aux_sym_297 (fun ω => P (aux_decl_574 g Z ω)) = aux_sym_297 (fun ω => P (Z ω)) :=
  aux_eq_lem_7317 g (aux_sym_5944.comp P)

theorem zmod_sum_eq_of_ring_hom_lem_3 {m : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) :
    ∑ j, ρ (b j) * ((b.repr (1 : O) j : ℤ) : ZMod m) = 1 := by
  have h := congrArg ρ (b.sum_repr (1 : O))
  rw [map_sum, map_one ρ] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul, mul_comm]

def aux_sym_1903 {m : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) : (D → ZMod m × ZMod m) →+ ZMod m × ZMod m where
  toFun x := (∑ j, ρ (b j) * (x j).1, ∑ j, ρ (b j) * (x j).2)
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add, Finset.sum_add_distrib, Prod.mk_add_mk]

theorem surjective_of_ring_hom_zmod_lem {m : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) :
    Function.Surjective (aux_sym_1903 b ρ) := by
  intro a
  refine ⟨fun j => (a.1 * ((b.repr (1 : O) j : ℤ) : ZMod m), a.2 * ((b.repr (1 : O) j : ℤ) : ZMod m)), ?_⟩
  have key : ∀ t : ZMod m, ∑ j, ρ (b j) * (t * ((b.repr (1 : O) j : ℤ) : ZMod m)) = t := by
    intro t
    rw [show ∑ j, ρ (b j) * (t * ((b.repr (1 : O) j : ℤ) : ZMod m)) =
        t * ∑ j, ρ (b j) * ((b.repr (1 : O) j : ℤ) : ZMod m) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring, zmod_sum_eq_of_ring_hom_lem_3, mul_one]
  exact Prod.ext (key a.1) (key a.2)

end RingHomZmodNs4

open RingHomZmodNs4

theorem ring_hom_zmod_le_lem (b : Module.Basis D ℤ O) [Nonempty D] {q aux_sym_1749 k q₀ q' : ℕ} [NeZero q] [NeZero q₀]
    [NeZero q'] (hb : 2 ≤ aux_sym_1749) (hbq : aux_sym_1749 ^ 4 ≤ q) (hq₀ : q₀ = Nat.sqrt q * aux_sym_1749) (hq' : q' = q / Nat.sqrt q)
    {L : aux_sym_1797 → aux_sym_8728 D q} (hL : AuxNs2909 L) :
    ∃ (X : aux_sym_1797 → aux_sym_8728 D q₀) (Y : aux_sym_1797 → aux_sym_8728 D q'), AuxNs2909 (aux_sym_352 X Y) ∧
      ∀ (m : ℕ) [NeZero m], m ≤ aux_sym_1749 → ∀ ρ : O →+* ZMod m, ∃ E E₀ : aux_sym_1797 → ZMod m,
        AuxNs2909 (aux_sym_352 E E₀) ∧ Indep E₀ (aux_sym_352 L E) ∧
        aux_sym_297 (fun ω => E ω ≠ ρ (aux_sym_1850 b (L ω))) ≤ Fintype.card D * (m : ℝ) / q ∧
        aux_sym_297 (fun ω => E₀ ω ≠ ρ (aux_sym_1850 b (Y ω))) ≤ 3 * Fintype.card D * (m : ℝ) / aux_sym_1749 ∧
        ∀ v : ℕ, v ≤ k → aux_sym_297 (fun ω => E ω - ((Nat.sqrt q + v : ℕ) : ZMod m) * E₀ ω ≠
          ρ (aux_sym_1850 b (auxDef_3892 b (X ω) (-(v : ℤ) • aux_sym_1850 b (Y ω))))) ≤
            Fintype.card D * (6 * (m : ℝ) + 2 * k) / aux_sym_1749 := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty D›
  have h_step_8996 := (aux_iff_lem_1763 (E := fun j ω => L ω j)).1 hL
  obtain ⟨ℓ, h_step_46911⟩ : ∃ ℓ : aux_sym_1797 → ZMod q, ℓ = fun ω => L ω j₀ := ⟨_, rfl⟩
  have hℓ : AuxNs2909 ℓ := h_step_46911 ▸ h_step_8996.1 j₀
  obtain ⟨X₁, Y₁, h_step_12171, hE⟩ := zmod_sqrt_le_lem_2 (k := k) hb hbq hq₀ hq' hℓ
  have h_step_42058 := fun i : Fin aux_sym_1749 => hE (i.val + 1) i.isLt
  choose E E₀ h_step_53596 using h_step_42058
  have hX₁ : Loc X₁ := (aux_sym_3104.1 h_step_12171).1.1
  have h_step_1081 : Loc Y₁ := (aux_sym_3104.1 h_step_12171).2.1.1
  have h_step_4305 : ∀ i, Loc (E i) := fun i => (aux_sym_3104.1 (h_step_53596 i).1).1.1
  have h_step_33462 : ∀ i, Loc (E₀ i) := fun i => (aux_sym_3104.1 (h_step_53596 i).1).2.1.1
  have h_step_44610 : Loc (aux_sym_352 X₁ (aux_sym_352 Y₁ (fun ω i => aux_sym_352 (E i) (E₀ i) ω))) :=
    hX₁.aux_sym_352 (h_step_1081.aux_sym_352 (Loc.aux_decl_151 fun i => (h_step_53596 i).1.1))
  obtain ⟨g, h_step_55977, aux_sym_3576, -⟩ := aux_eq_lem_3637 (L := fun j ω => L ω j) hL (Z := fun _ : aux_sym_1797 => ())
    (AuxNs325.aux_lem_29309 hL.1) hℓ h_step_44610
  have h_step_8023 : AuxNs2970 fun j => aux_decl_574 (g j) (aux_sym_352 X₁ (aux_sym_352 Y₁ (fun ω i => aux_sym_352 (E i) (E₀ i) ω))) :=
    aux_lem_30452 aux_sym_3576 (fun _ => Prod.snd)
  refine ⟨fun ω j => aux_decl_574 (g j) X₁ ω, fun ω j => aux_decl_574 (g j) Y₁ ω, ?_, ?_⟩
  · have hT : AuxNs2909 fun ω j => aux_sym_352 (aux_decl_574 (g j) X₁) (aux_decl_574 (g j) Y₁) ω :=
      aux_iff_lem_1763.2 ⟨fun j => h_step_12171.aux_decl_574 (g j), aux_lem_30452 h_step_8023 (fun _ w => (w.1, w.2.1))⟩
    let e : (D → ZMod q₀ × ZMod q') ≃ (D → ZMod q₀) × (D → ZMod q') :=
      { toFun := fun f => (fun j => (f j).1, fun j => (f j).2)
        invFun := fun p j => (p.1 j, p.2 j)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact aux_sym_1069.aux_lem_17925 hT e
  intro m _ hm ρ
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by have := NeZero.pos m; omega⟩
  obtain ⟨hU, hI, h1, h2, h3⟩ := h_step_53596 ⟨i, hm⟩
  have h_step_50015 : AuxNs2970 fun j => aux_sym_352 (aux_decl_574 (g j) (E ⟨i, hm⟩)) (aux_decl_574 (g j) (E₀ ⟨i, hm⟩)) :=
    aux_lem_30452 h_step_8023 (fun _ w => w.2.2 ⟨i, hm⟩)
  refine ⟨fun ω => ∑ j, ρ (b j) * aux_decl_574 (g j) (E ⟨i, hm⟩) ω,
    fun ω => ∑ j, ρ (b j) * aux_decl_574 (g j) (E₀ ⟨i, hm⟩) ω, ?_, ?_, ?_, ?_, ?_⟩
  · have hP : AuxNs2909 fun ω j => aux_sym_352 (aux_decl_574 (g j) (E ⟨i, hm⟩)) (aux_decl_574 (g j) (E₀ ⟨i, hm⟩)) ω :=
      aux_iff_lem_1763.2 ⟨fun j => hU.aux_decl_574 (g j), h_step_50015⟩
    exact hP.comp (aux_lem_30302 (aux_sym_1903 b ρ) (surjective_of_ring_hom_zmod_lem b ρ))
  · have h_step_14577 : ∀ j, Indep (aux_decl_574 (g j) (E₀ ⟨i, hm⟩)) (aux_sym_352 (fun ω => L ω j) (aux_decl_574 (g j) (E ⟨i, hm⟩))) := by
      intro j
      have hj : Indep (aux_decl_574 (g j) (E₀ ⟨i, hm⟩)) (aux_sym_352 (aux_decl_574 (g j) ℓ) (aux_decl_574 (g j) (E ⟨i, hm⟩))) := by
        refine (hI.aux_decl_574 (g j)).mono (aux_sym_1069.aux_lem_22342 _) ?_
        intro ω ω' h
        have h' : ((((ℓ ((g j).1.symm ω)).val : ℕ) : ℤ), E ⟨i, hm⟩ ((g j).1.symm ω)) =
            ((((ℓ ((g j).1.symm ω')).val : ℕ) : ℤ), E ⟨i, hm⟩ ((g j).1.symm ω')) := h
        have e1 := congrArg Prod.fst h'
        have e2 := congrArg Prod.snd h'
        simp only at e1 e2
        show (ℓ ((g j).1.symm ω), E ⟨i, hm⟩ ((g j).1.symm ω)) = (ℓ ((g j).1.symm ω'), E ⟨i, hm⟩ ((g j).1.symm ω'))
        rw [ZMod.val_injective _ (by exact_mod_cast e1 : (ℓ ((g j).1.symm ω)).val = (ℓ ((g j).1.symm ω')).val), e2]
      rwa [h_step_55977 j] at hj
    have hAB : AuxNs2970 fun j => aux_sym_352 (aux_decl_574 (g j) (E₀ ⟨i, hm⟩)) (aux_sym_352 (fun ω => L ω j) (aux_decl_574 (g j) (E ⟨i, hm⟩))) :=
      aux_lem_30452 aux_sym_3576 (fun _ p => ((p.2.2.2 ⟨i, hm⟩).2, (p.1, (p.2.2.2 ⟨i, hm⟩).1)))
    refine (aux_lem_8542 hAB h_step_14577).mono ?_ ?_
    · intro ω ω' h
      exact congrArg (fun t : D → ZMod (i + 1) => ∑ j, ρ (b j) * t j) h
    · intro ω ω' h
      exact Prod.ext (funext fun j => congrArg Prod.fst (congrFun h j))
        (congrArg (fun t : D → ZMod q × ZMod (i + 1) => ∑ j, ρ (b j) * (t j).2) h)
  · calc aux_sym_297 (fun ω => ∑ j, ρ (b j) * aux_decl_574 (g j) (E ⟨i, hm⟩) ω ≠ ρ (aux_sym_1850 b (L ω)))
        ≤ aux_sym_297 (fun ω => ∃ j ∈ Finset.univ, aux_decl_574 (g j) (E ⟨i, hm⟩) ω ≠
            (((aux_decl_574 (g j) ℓ ω).val : ℤ) : ZMod (i + 1))) := by
          refine AuxNs325.aux_le_lem_3747 fun ω h => ?_
          by_contra hc
          push_neg at hc
          apply h
          rw [zmod_sum_eq_of_ring_hom_lem_4]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hc j (Finset.mem_univ j), congrFun (h_step_55977 j) ω]
      _ ≤ ∑ j, aux_sym_297 (fun ω => aux_decl_574 (g j) (E ⟨i, hm⟩) ω ≠ (((aux_decl_574 (g j) ℓ ω).val : ℤ) : ZMod (i + 1))) :=
          sum_le_lem_174 _ _
      _ = ∑ _j : D, aux_sym_297 (fun ω => E ⟨i, hm⟩ ω ≠ aux_sym_4713 (i + 1) (aux_sym_1256.aux_sym_1850 ℓ) ω) :=
          Finset.sum_congr rfl fun j _ => aux_eq_lem_4866 (g j) ((h_step_4305 ⟨i, hm⟩).aux_sym_352 hℓ.1)
            (fun p : ZMod (i + 1) × ZMod q => p.1 ≠ (((p.2.val : ℤ)) : ZMod (i + 1)))
      _ ≤ ∑ _j : D, ((i + 1 : ℕ) : ℝ) / q := Finset.sum_le_sum fun _ _ => h1
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · calc aux_sym_297 (fun ω => ∑ j, ρ (b j) * aux_decl_574 (g j) (E₀ ⟨i, hm⟩) ω ≠ ρ (aux_sym_1850 b (fun j => aux_decl_574 (g j) Y₁ ω)))
        ≤ aux_sym_297 (fun ω => ∃ j ∈ Finset.univ, aux_decl_574 (g j) (E₀ ⟨i, hm⟩) ω ≠
            (((aux_decl_574 (g j) Y₁ ω).val : ℤ) : ZMod (i + 1))) := by
          refine AuxNs325.aux_le_lem_3747 fun ω h => ?_
          by_contra hc
          push_neg at hc
          apply h
          rw [zmod_sum_eq_of_ring_hom_lem_4]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hc j (Finset.mem_univ j)]
      _ ≤ ∑ j, aux_sym_297 (fun ω => aux_decl_574 (g j) (E₀ ⟨i, hm⟩) ω ≠ (((aux_decl_574 (g j) Y₁ ω).val : ℤ) : ZMod (i + 1))) :=
          sum_le_lem_174 _ _
      _ = ∑ _j : D, aux_sym_297 (fun ω => E₀ ⟨i, hm⟩ ω ≠ aux_sym_4713 (i + 1) (aux_sym_1256.aux_sym_1850 Y₁) ω) :=
          Finset.sum_congr rfl fun j _ => aux_eq_lem_4866 (g j) ((h_step_33462 ⟨i, hm⟩).aux_sym_352 h_step_1081)
            (fun p : ZMod (i + 1) × ZMod q' => p.1 ≠ (((p.2.val : ℤ)) : ZMod (i + 1)))
      _ ≤ ∑ _j : D, 3 * ((i + 1 : ℕ) : ℝ) / aux_sym_1749 := Finset.sum_le_sum fun _ _ => h2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · intro v aux_sym_6589
    calc aux_sym_297 (fun ω => ∑ j, ρ (b j) * aux_decl_574 (g j) (E ⟨i, hm⟩) ω -
          ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * ∑ j, ρ (b j) * aux_decl_574 (g j) (E₀ ⟨i, hm⟩) ω ≠
          ρ (aux_sym_1850 b (auxDef_3892 b (fun j => aux_decl_574 (g j) X₁ ω) (-(v : ℤ) • aux_sym_1850 b (fun j => aux_decl_574 (g j) Y₁ ω)))))
        ≤ aux_sym_297 (fun ω => ∃ j ∈ Finset.univ, aux_decl_574 (g j) (E ⟨i, hm⟩) ω -
            ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * aux_decl_574 (g j) (E₀ ⟨i, hm⟩) ω ≠
            ((((aux_decl_574 (g j) X₁ ω + ((-(v : ℤ) * ((aux_decl_574 (g j) Y₁ ω).val : ℤ) : ℤ) : ZMod q₀)).val : ℤ)) :
              ZMod (i + 1))) := by
          refine AuxNs325.aux_le_lem_3747 fun ω h => ?_
          by_contra hc
          push_neg at hc
          apply h
          rw [zmod_sum_eq_of_ring_hom_lem_4]
          simp only [zmod_eq_lem_163]
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          linear_combination ρ (b j) * hc j (Finset.mem_univ j)
      _ ≤ ∑ j, aux_sym_297 (fun ω => aux_decl_574 (g j) (E ⟨i, hm⟩) ω -
            ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * aux_decl_574 (g j) (E₀ ⟨i, hm⟩) ω ≠
            ((((aux_decl_574 (g j) X₁ ω + ((-(v : ℤ) * ((aux_decl_574 (g j) Y₁ ω).val : ℤ) : ℤ) : ZMod q₀)).val : ℤ)) :
              ZMod (i + 1))) :=
          sum_le_lem_174 _ _
      _ = ∑ _j : D, aux_sym_297 (fun ω => E ⟨i, hm⟩ ω - ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * E₀ ⟨i, hm⟩ ω ≠
            aux_sym_4713 (i + 1) (aux_sym_1256.aux_sym_1850 (aux_sym_76 X₁ fun ω' => -(v : ℤ) * aux_sym_1256.aux_sym_1850 Y₁ ω')) ω) :=
          Finset.sum_congr rfl fun j _ => aux_eq_lem_4866 (g j) ((h_step_4305 ⟨i, hm⟩).aux_sym_352 ((h_step_33462 ⟨i, hm⟩).aux_sym_352 (hX₁.aux_sym_352 h_step_1081)))
            (fun p : ZMod (i + 1) × ZMod (i + 1) × ZMod q₀ × ZMod q' => p.1 - ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * p.2.1 ≠
              ((((p.2.2.1 + ((-(v : ℤ) * ((p.2.2.2.val : ℤ)) : ℤ) : ZMod q₀)).val : ℤ)) : ZMod (i + 1)))
      _ ≤ ∑ _j : D, (6 * ((i + 1 : ℕ) : ℝ) + 2 * k) / aux_sym_1749 := Finset.sum_le_sum fun _ _ => h3 v aux_sym_6589
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end aux_sym_9833.Field
