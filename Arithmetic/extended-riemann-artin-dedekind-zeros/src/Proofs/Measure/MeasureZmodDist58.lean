module
public import Proofs.Measure.MeasureNnrealFinset7
public import Proofs.Measure.MeasureDistNnreal16
public import Proofs.Metric.DistNnrealFinset13

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3428

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_10207.AuxNs124.AuxNs4137

section AuxNs5072

variable {Pl h_step_43816 σ : Type} (e : aux_sym_6449 Pl h_step_43816 σ)

def AuxNs445 (q : σ → ℕ) : Pl ⊕ h_step_43816 → Type
  | Sum.inl π => Box fun i : Fin 2 => q (auxDef_1851 e π i)
  | Sum.inr i => ZMod (q (e (Sum.inr i)))

instance AuxNs445.h_step_5 (q : σ → ℕ) [∀ α, NeZero (q α)] : ∀ x, Fintype (AuxNs445 e q x)
  | Sum.inl _ => inferInstanceAs (Fintype (Box _))
  | Sum.inr _ => inferInstanceAs (Fintype (ZMod _))

def split (q : σ → ℕ) (X : Box q) : ∀ x, AuxNs445 e q x
  | Sum.inl π => fun i => X (auxDef_1851 e π i)
  | Sum.inr i => X (e (Sum.inr i))

private theorem aux_injective_lem_327 (q : σ → ℕ) : Function.Injective (split e q) := by
  intro X X' h
  funext α
  obtain ⟨y, rfl⟩ := e.surjective α
  rcases y with ⟨π, i⟩ | i
  · have h1 : (fun i => X (auxDef_1851 e π i)) = fun i => X' (auxDef_1851 e π i) := congrFun h (Sum.inl π)
    exact congrFun h1 i
  · exact congrFun h (Sum.inr i)

private theorem card_prod_lem_5 (q : σ → ℕ) [∀ α, NeZero (q α)] (x : Pl ⊕ h_step_43816) :
    Fintype.card (AuxNs445 e q x) =
      Sum.elim (fun π => ∏ i : Fin 2, q (auxDef_1851 e π i)) (fun i => q (e (Sum.inr i))) x := by
  rcases x with π | i
  · show Fintype.card (Box fun i : Fin 2 => q (auxDef_1851 e π i)) = _
    simp [Fintype.card_pi, ZMod.card]
  · show Fintype.card (ZMod (q (e (Sum.inr i)))) = _
    simp [ZMod.card]

theorem aux_bijective_lem_5 [Fintype σ] [Fintype Pl] [Fintype h_step_43816] [DecidableEq (Pl ⊕ h_step_43816)] (q : σ → ℕ)
    [∀ α, NeZero (q α)] : Function.Bijective (split e q) := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨aux_injective_lem_327 e q, ?_⟩
  rw [Fintype.card_pi, Fintype.card_pi]
  simp only [card_prod_lem_5, ZMod.card]
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type]
  rfl

theorem aux_lem_9246 [Fintype σ] [DecidableEq σ] [Fintype Pl] [Fintype h_step_43816] [DecidableEq (Pl ⊕ h_step_43816)] (q : σ → ℕ)
    [∀ α, NeZero (q α)] {X : aux_sym_1797 → Box q} (hX : AuxNs2909 X) : AuxNs2909 fun o => split e q (X o) :=
  aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hX (Equiv.ofBijective _ (aux_bijective_lem_5 e q))

end AuxNs5072

section finsetSumDef_52

variable {Pl h_step_43816 σ : Type} (e : aux_sym_6449 Pl h_step_43816 σ)

private theorem aux_eq_lem_14461 {w : aux_sym_9833.AuxNs1686} {A B : w.A.M.F} (hA : aux_sym_6129 A A = aux_sym_6129 A B) (hB : aux_sym_6129 B A = aux_sym_6129 B B) :
    A = B := by
  have h1 : aux_sym_6129 A B = aux_sym_6129 B A := by unfold aux_sym_6129; rw [dist_comm]; ring
  have h_step_41257 : aux_sym_6129 A A = aux_sym_2804 A ^ 2 := by unfold aux_sym_6129; simp
  have h_step_45557 : aux_sym_6129 B B = aux_sym_2804 B ^ 2 := by unfold aux_sym_6129; simp
  have hAB : aux_sym_6129 A B = (aux_sym_2804 A ^ 2 + aux_sym_2804 B ^ 2 - dist A B ^ 2) / 2 := rfl
  have hd : dist A B ^ 2 = 0 := by nlinarith
  exact dist_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hd)

private theorem aux_mem_lem_868 {w : aux_sym_9833.AuxNs1686} {K : Set w.A.M.F} (hK : AuxNs938 K) {ι : Type} (s : Finset ι)
    (u : ι → w.A.M.F) (hu : ∀ i ∈ s, u i ∈ K) : aux_sym_4518 s u ∈ K := by
  unfold aux_sym_4518
  have key : ∀ l : List ι, (∀ i ∈ l, u i ∈ K) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ K := by
    intro l
    induction l with
    | nil => intro _; exact hK.zero
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact hK.box _ (h a (by simp)) _ (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.mp hi)

private theorem zmod_lem_19 {Q : σ → ℕ} (u : ℤ) (Y : Box Q) (π : Pl) (i : Fin 2) :
    (auxDef_8470.aux_sym_4519 u (fun i => Y (auxDef_1851 e π i)) i : ZMod (Q (auxDef_1851 e π i))) =
      e.aux_sym_4519 u Y (auxDef_1851 e π i) := by
  show auxDef_8470.zmodDef_7 u (fun i => Y (auxDef_1851 e π i)) i = e.zmodDef_7 u Y (e (Sum.inl (π, i)))
  unfold aux_sym_6449.zmodDef_7
  rw [e.symm_apply_apply]
  fin_cases i
  · rfl
  · rfl

private theorem aux_lem_11074 (i : h_step_43816) : ¬ e.auxDef_12998 (e (Sum.inr i)) := by
  rintro ⟨π, h⟩
  have := e.injective h
  simp at this

end finsetSumDef_52

section h_step_51469


variable {w : aux_sym_9833.AuxNs1686} {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ]
  [DecidableEq (Pl ⊕ h_step_43816)] (e : aux_sym_6449 Pl h_step_43816 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)]

def aux_decl_453 (J : ∀ α, AuxStruct302 w (ZMod (Q α))) (u : ℤ) : ∀ x, AuxStruct302 w (AuxNs445 e Q x)
  | Sum.inl π => zmodDef_145 auxDef_8470 (fun i => J (auxDef_1851 e π i)) u
  | Sum.inr i => J (e (Sum.inr i))

theorem eq_of_zmod_lem_324 (J : ∀ α, AuxStruct302 w (ZMod (Q α))) (u : ℤ) (X : aux_sym_1797 → Box Q) (hX : AuxNs2909 X) :
    (zmodDef_145 e J u).Y X = (AuxStruct302.aux_decl_151 (aux_decl_453 e J u)).Y fun o => split e Q (X o) := by
  set S : aux_sym_1797 → Box Q := fun o => e.aux_sym_4519 u (X o) with h_step_38171
  have hS : AuxNs2909 S := AuxNs207.aux_lem_24513 (e.aux_lem_9120 u) X hX
  have hSc := (aux_sym_4249.aux_sym_1256.aux_iff_lem_1763 (E := fun α o => S o α)).mp hS
  set x : σ → w.A.M.F := fun α => (J α).Y fun o => S o α with h_step_5469
  have hN : ∀ α, AuxNs3846 (x α) ∧ aux_sym_34 (fun o => S o α) (x α) := fun α =>
    ⟨aux_lem_17726 ((J α).mean _ (hSc.1 α)), (J α).fix _ (hSc.1 α)⟩
  obtain ⟨K, hK, hxK, -⟩ := aux_sym_4249.aux_sym_1256.aux_mem_lem_1470 hSc.2 hN
  set g : Pl ⊕ h_step_43816 → w.A.M.F :=
    Sum.elim (fun π => aux_sym_4518 Finset.univ fun i : Fin 2 => x (auxDef_1851 e π i)) (fun i => x (e (Sum.inr i)))
    with h_step_45057
  have hL : (zmodDef_145 e J u).Y X = aux_sym_4518 Finset.univ x := rfl
  have hR : (AuxStruct302.aux_decl_151 (aux_decl_453 e J u)).Y (fun o => split e Q (X o)) = aux_sym_4518 Finset.univ g := by
    show aux_sym_4518 _ _ = aux_sym_4518 _ _
    apply aux_sym_4249.aux_sym_1256.aux_eq_lem_11186
    intro y _
    rcases y with π | i
    · show aux_sym_4518 Finset.univ (fun i : Fin 2 =>
          (J (auxDef_1851 e π i)).Y fun o => auxDef_8470.aux_sym_4519 u (fun i => X o (auxDef_1851 e π i)) i) = _
      apply aux_sym_4249.aux_sym_1256.aux_eq_lem_11186
      intro i _
      show (J (auxDef_1851 e π i)).Y _ = (J (auxDef_1851 e π i)).Y _
      congr 1
      funext o
      exact zmod_lem_19 e u (X o) π i
    · show (J (e (Sum.inr i))).Y _ = (J (e (Sum.inr i))).Y _
      congr 1
      funext o
      exact (e.aux_eq_lem_869 u (X o) _ (aux_lem_11074 e i)).symm
  rw [hL, hR]
  have h_step_18697 : ∀ y, g y ∈ K := by
    intro y
    rcases y with π | i
    · exact aux_mem_lem_868 hK _ _ fun i _ => hxK _
    · exact hxK _
  have hAK : aux_sym_4518 Finset.univ x ∈ K := aux_mem_lem_868 hK _ _ fun i _ => hxK i
  have hBK : aux_sym_4518 Finset.univ g ∈ K := aux_mem_lem_868 hK _ _ fun y _ => h_step_18697 y
  have key : ∀ z ∈ K, aux_sym_6129 z (aux_sym_4518 Finset.univ x) = aux_sym_6129 z (aux_sym_4518 Finset.univ g) := by
    intro z hz
    rw [aux_sym_4249.aux_sym_1256.aux_sym_4366.sum_eq_lem_800 hK hz (fun i _ => hxK i),
      aux_sym_4249.aux_sym_1256.aux_sym_4366.sum_eq_lem_800 hK hz (fun y _ => h_step_18697 y)]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    show _ = aux_sym_6129 z (aux_sym_4518 Finset.univ fun i : Fin 2 => x (auxDef_1851 e π i))
    rw [aux_sym_4249.aux_sym_1256.aux_sym_4366.sum_eq_lem_800 hK hz (fun i _ => hxK _)]
    rfl
  exact aux_eq_lem_14461 (key _ hAK) (key _ hBK)

theorem of_zmod_nnreal_lem_28 {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (J : ∀ α, AuxStruct302 w (ZMod (Q α))) (X : aux_sym_1797 → Box Q) (hX : AuxNs2909 X) :
    (AuxNs207.aux_sym_5632 hν pt t R fun v => zmodDef_145 e J (ν v)).Y X =
      (AuxNs207.aux_sym_5632 hν pt t R fun v => AuxStruct302.aux_decl_151 (aux_decl_453 e J (ν v))).Y fun o => split e Q (X o) := by
  show AuxNs207.nnrealDef_80 hν pt t R _ X = AuxNs207.nnrealDef_80 hν pt t R _ _
  unfold AuxNs207.nnrealDef_80 AuxNs207.nnrealDef_29
  simp only [eq_of_zmod_lem_324 e J _ X hX]

theorem of_nnreal_lem_14 {sc : AuxStruct286} {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (u : ℤ)
    (x : Pl ⊕ h_step_43816) {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (hR : 2 * ((t : ℝ) * sc.G + 2) ≤ R) :
    AuxNs207.AuxNs5581 (aux_decl_453 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u x) (R / t) (2 * sc.e) := by
  have he : 0 ≤ sc.e := sc.aux_sym_1729.le
  rcases x with π | i
  · have h := aux_sym_10207.aux_sym_5838.DistNnrealNs2.card_of_nnreal_lem_5 (fun i : Fin 2 => J (auxDef_1851 e π i))
      (auxDef_8470.aux_sym_4519 u) (auxDef_8470.aux_lem_9120 u) ht (R := R) (by simpa using hR)
    simp only [Fintype.card_fin, Nat.cast_ofNat] at h
    exact h
  · have hG : 0 ≤ (t : ℝ) * sc.G := mul_nonneg t.2 (by linarith [sc.aux_sym_5686, sc.aux_sym_10381])
    let g : ZMod (Q (e (Sum.inr i))) → Box fun _ : Unit => Q (e (Sum.inr i)) := fun z _ => z
    have hg : AuxNs234 g := AuxNs207.aux_lem_18682 (Equiv.funUnique Unit _).symm
    have h := aux_sym_10207.aux_sym_5838.DistNnrealNs2.card_of_nnreal_lem_5 (fun _ : Unit => J (e (Sum.inr i))) g hg ht (R := R)
      (by simp; linarith)
    intro X hX
    obtain ⟨v, aux_sym_6589, hd⟩ := h X hX
    refine ⟨v, aux_sym_6589, ?_⟩
    have hY : (AuxNs207.aux_sym_254 g hg (AuxStruct302.aux_decl_151 fun _ : Unit => (J (e (Sum.inr i))).toAuxStruct96.toAuxStruct302)).Y X =
        (J (e (Sum.inr i))).toAuxStruct96.toAuxStruct302.Y X := by
      show aux_sym_4518 Finset.univ _ = _
      rw [Finset.univ_unique, aux_sym_4249.aux_sym_1256.aux_eq_lem_1467]
    rw [hY] at hd
    show dist v ((J (e (Sum.inr i))).toAuxStruct96.toAuxStruct302.Y X) ≤ 2 * sc.e
    simp at hd
    linarith

end h_step_51469

end aux_sym_10207.AuxNs3428
