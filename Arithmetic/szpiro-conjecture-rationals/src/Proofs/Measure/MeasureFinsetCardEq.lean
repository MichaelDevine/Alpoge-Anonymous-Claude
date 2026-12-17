module

public import Proofs.Measure.MeasurableMeasureFinset2
import Proofs.Finset.FinsetIff

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
variable {Γ Δ Θ : Type}

theorem conj {Z Z' : aux_sym_1797 → Γ} {I : Finset aux_sym_247} (h : DependsOn Z (I : Set aux_sym_247)) (h' : DependsOn Z' (I : Set aux_sym_247))
    (hl : AuxNs2429 Z Z') : ∃ g : auxDef_4947, Renaming g.1 I ∧ aux_decl_574 g Z = Z' := by
  obtain ⟨g, hg, e⟩ := aux_lem_28708 I Z Z' (iff_of_finset_lem_54.1 h) (iff_of_finset_lem_54.1 h') fun a => by
    have l := hl a
    rw [eq_of_finset_lem_196 (aux_sym_1069.aux_lem_12682 h (aux_sym_1069.aux_lem_24822 Z (· = a))),
      eq_of_finset_lem_196 (aux_sym_1069.aux_lem_12682 h' (aux_sym_1069.aux_lem_24822 Z' (· = a))), finsetDef_295, finsetDef_295, aux_sym_10343.aux_sym_297, aux_sym_10343.aux_sym_297,
      div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at l
    unfold finsetCardDef_46
    convert l
  exact ⟨⟨g, I, hg⟩, hg, funext fun ω => by simpa using (e (g.symm ω)).symm⟩

theorem conj' {Z Z' : aux_sym_1797 → Γ} (h : Loc Z) (h' : Loc Z') (hl : AuxNs2429 Z Z') : ∃ g : auxDef_4947, aux_decl_574 g Z = Z' :=
  let ⟨_, hI, hI'⟩ := aux_sym_1069.finset_exists_lem_9 h h'
  (conj hI hI' hl).imp fun _ => And.right

namespace aux_sym_1069
theorem aux_lem_2523 {Z Y : aux_sym_1797 → Γ} {Z' Y' : aux_sym_1797 → Δ} (h : Loc (aux_sym_352 Z Z')) (h' : Loc (aux_sym_352 Y Y'))
    (hl : AuxNs2429 (aux_sym_352 Z Z') (aux_sym_352 Y Y')) : ∃ g : auxDef_4947, aux_decl_574 g Z = Y ∧ aux_decl_574 g Z' = Y' :=
  (conj' h h' hl).imp fun _ e =>
    ⟨funext fun ω => congrArg Prod.fst (congrFun e ω), funext fun ω => congrArg Prod.snd (congrFun e ω)⟩

open Classical in
theorem aux_ne_lem_247 {X : Type} [Fintype X] (f f' : X → Γ) : ∃ (e : Equiv.Perm X) (A : Set Γ),
    aux_sym_10343.aux_sym_297 (fun x => f x ≠ f' (e x)) = aux_sym_10343.aux_sym_297 (fun x => f x ∈ A) - aux_sym_10343.aux_sym_297 fun x => f' x ∈ A := by
  let D : Equiv.Perm X → Finset X := fun e => Finset.univ.filter fun x => f x ≠ f' (e x)
  have mem : ∀ e x, x ∈ D e ↔ f x ≠ f' (e x) := fun e x => by simp [D]
  obtain ⟨e, he⟩ := Finite.exists_min fun e => (D e).card
  have key : ∀ x ∈ D e, ∀ y ∈ D e, f' (e x) ≠ f y := fun x hx y hy eq => by
    refine (he (e * Equiv.swap x y)).not_gt (Finset.card_lt_card ⟨fun z hz => ?_, fun sub => ?_⟩)
    · by_cases hzx : z = x
      · exact hzx ▸ hx
      by_cases hzy : z = y
      · exact hzy ▸ hy
      rwa [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy, ← mem] at hz
    · have := sub hy
      rw [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_right] at this
      exact this eq.symm
  refine ⟨e, f '' D e, ?_⟩
  have split : (Finset.univ.filter fun x => f x ∈ f '' D e) =
      D e ∪ Finset.univ.filter fun x => f' (e x) ∈ f '' D e := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter_univ]
    by_cases hx : x ∈ D e
    · exact iff_of_true ⟨x, hx, rfl⟩ (Or.inl hx)
    · rw [or_iff_right hx, not_not.1 ((mem e x).not.1 hx)]
  have aux_sym_9193 : Disjoint (D e) (Finset.univ.filter fun x => f' (e x) ∈ f '' D e) :=
    Finset.disjoint_left.2 fun x hx hx' =>
      let ⟨y, hy, eq⟩ := (Finset.mem_filter.1 hx').2
      key x hx y hy eq.symm
  rw [← aux_eq_lem_14022 e fun x => f' x ∈ f '' D e, eq_sub_iff_add_eq]
  unfold aux_sym_10343.aux_sym_297
  rw [← add_div, ← Nat.cast_add]
  congr 2
  convert (Finset.card_union_of_disjoint aux_sym_9193).symm.trans (congrArg Finset.card split.symm)
end aux_sym_1069

theorem le_of_finset_lem_128 {Z Z' : aux_sym_1797 → Γ} {I : Finset aux_sym_247} (h : DependsOn Z (I : Set aux_sym_247))
    (h' : DependsOn Z' (I : Set aux_sym_247)) {ε : ℝ}
    (hl : ∀ A : Set Γ, aux_sym_297 (fun ω => Z ω ∈ A) - aux_sym_297 (fun ω => Z' ω ∈ A) ≤ ε) :
    ∃ g : auxDef_4947, Renaming g.1 I ∧ aux_sym_297 (fun ω => aux_decl_574 g Z ω ≠ Z' ω) ≤ ε := by
  obtain ⟨e, A, he⟩ := aux_sym_1069.aux_ne_lem_247 (fun x => Z (aux_sym_383 I x)) fun x => Z' (aux_sym_383 I x)
  obtain ⟨g, hg, act⟩ := aux_eq_lem_11958 I e
  let g' : auxDef_4947 := ⟨g, I, hg⟩
  have dep : DependsOn (fun ω => Z ω ≠ Z' (g ω)) (I : Set aux_sym_247) := fun ω ω' eq =>
    congrArg₂ (· ≠ ·) (h eq) (h' (AuxNs2836.aux_iff_lem_2007.1 (hg.2 _ _ (AuxNs2836.aux_iff_lem_2007.2 eq))))
  have move : (fun ω => aux_decl_574 g' Z ω ≠ Z' ω) = aux_decl_574 g' fun ω => Z ω ≠ Z' (g ω) := funext fun ω => by simp [g']
  refine ⟨g', hg, le_trans (le_of_eq ?_) (hl A)⟩
  rw [move, aux_eq_lem_7317 g' ⟨I, dep⟩, eq_of_finset_lem_196 dep, eq_of_finset_lem_196 (aux_sym_1069.aux_lem_12682 h (aux_sym_1069.aux_lem_24822 Z (· ∈ A))),
    eq_of_finset_lem_196 (aux_sym_1069.aux_lem_12682 h' (aux_sym_1069.aux_lem_24822 Z' (· ∈ A))), finsetDef_295, finsetDef_295, finsetDef_295, ← he]
  refine congrArg aux_sym_10343.aux_sym_297 (funext fun x => ?_)
  have : aux_sym_9859 I (g (aux_sym_383 I x)) = e x := (funext (act _)).trans (congrArg e (aux_sym_1069.eq_of_finset_lem_205 I x))
  rw [← aux_sym_1069.eq_of_finset_lem_437 h' (g _), this]

theorem aux_lem_23983 [Fintype Γ] {E : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E) (h : Indep E Z) (e : Δ → Γ ≃ Γ) :
    ∃ g : auxDef_4947, aux_decl_574 g E = (fun ω => e (Z ω) (E ω)) ∧ aux_decl_574 g Z = Z :=
  let ⟨hu, hi⟩ := h.aux_sym_4519 hE e
  aux_sym_1069.aux_lem_2523 (h.1.aux_sym_352 h.2.1) (hi.1.aux_sym_352 hi.2.1) (aux_sym_1069.aux_lem_3397 h hi (aux_sym_1069.aux_lem_22646 hE hu) fun _ => rfl)

theorem Renaming.eq_of_finset_lem_117 {g : auxDef_4947} {I J : Finset aux_sym_247} (h : Renaming g.1 I) (hd : Disjoint I J) {Z : aux_sym_1797 → Γ}
    (aux_sym_5944 : DependsOn Z (J : Set aux_sym_247)) : aux_decl_574 g Z = Z :=
  funext fun ω => aux_sym_5944 fun n hn => AuxNs2836.aux_sym_8342.1 (h.aux_decl_130.1 ω) n (Finset.disjoint_right.1 hd hn)

namespace aux_sym_1069
theorem aux_eq_lem_13566 (τ : ℕ → Equiv.Perm ℕ) (ω : aux_sym_1797) (n : aux_sym_247) : (auxDef_4104 τ).symm ω n = ω (auxDef_1269 τ n) := rfl

theorem aux_eq_lem_7160 {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, auxDef_1269 τ (auxDef_1269 τ n) = n) : (auxDef_4104 τ).symm = auxDef_4104 τ := by
  have : ∀ k m, (τ k).symm m = τ k m := fun k m =>
    (τ k).symm_apply_eq.2 (congrArg Prod.snd (inv (k, m))).symm
  exact Equiv.ext fun ω => funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) (this n.1 n.2).symm

theorem of_finset_lem_79 {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, auxDef_1269 τ (auxDef_1269 τ n) = n) {S : Finset aux_sym_247}
    (fix : ∀ n ∉ S, auxDef_1269 τ n = n) : Renaming (auxDef_4104 τ) S := by
  rw [← aux_eq_lem_7160 inv]
  refine ⟨fun ω => AuxNs2836.aux_sym_8342.2 fun n hn => ?_, fun ω ω' e => AuxNs2836.aux_iff_lem_2007.2 fun n hn => ?_⟩
  · exact congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) (congrArg Prod.snd (fix n hn))
  · refine AuxNs2836.aux_iff_lem_2007.1 e (auxDef_1269 τ n) (by_contra fun hn' => hn' ?_)
    rwa [← fix _ hn', inv]
end aux_sym_1069

theorem AuxNs4454.renaming {g : auxDef_4947} {I I' : Finset aux_sym_247} (h : AuxNs4454 g I I') : Renaming g.1 (I ∪ I') ∧ g * g = 1 := by
  obtain ⟨τ, hg, inv, -, fix⟩ := h
  refine ⟨hg ▸ aux_sym_1069.of_finset_lem_79 inv fun n hn => ?_, Subtype.ext (Equiv.ext fun ω => ?_)⟩
  · rw [Finset.mem_union, not_or] at hn
    exact fix n hn.1 hn.2
  · change g.1 (g.1 ω) = ω
    rw [hg]
    nth_rw 1 [← aux_sym_1069.aux_eq_lem_7160 inv]
    exact (auxDef_4104 τ).symm_apply_apply ω

theorem finset_exists_lem_3 (I J : Finset aux_sym_247) : ∃ (g : auxDef_4947) (I' : Finset aux_sym_247), Disjoint I' (I ∪ J) ∧ AuxNs4454 g I I' := by
  obtain ⟨σ, size, sq, aux_sym_9193, fix⟩ := aux_eq_lem_272 I J
  have inv : ∀ n, σ (σ n) = n := fun n => congrArg (fun p : Equiv.Perm aux_sym_247 => p n) sq
  have pair : ∀ n : aux_sym_247, ((n.1, (σ n).2) : aux_sym_247) = σ n := fun n => Prod.ext (size n).symm rfl
  let τ : ℕ → Equiv.Perm ℕ := fun k => Function.Involutive.toPerm (fun m => (σ (k, m)).2) fun m =>
    (congrArg (fun n => (σ n).2) (pair (k, m))).trans (congrArg Prod.snd (inv (k, m)))
  have hτ : auxDef_1269 τ = σ := funext pair
  have inv' : ∀ n, auxDef_1269 τ (auxDef_1269 τ n) = n := hτ ▸ inv
  refine ⟨⟨auxDef_4104 τ, _, aux_sym_1069.of_finset_lem_79 inv' (hτ ▸ fix)⟩, I.image σ, Finset.union_comm J I ▸ aux_sym_9193,
    τ, rfl, inv', by rw [hτ], fun n hn hn' => ?_⟩
  rw [hτ]
  exact fix n fun h => (Finset.mem_union.1 h).elim hn hn'

theorem AuxNs4454.finset_lem {g : auxDef_4947} {I I' J : Finset aux_sym_247} (h : AuxNs4454 g I I') (aux_sym_5952 : Disjoint J (I ∪ I')) {Z : aux_sym_1797 → Γ}
    (aux_sym_5944 : DependsOn Z ((J ∪ I : Finset aux_sym_247) : Set aux_sym_247)) :
    DependsOn (aux_decl_574 g Z) ((J ∪ I' : Finset aux_sym_247) : Set aux_sym_247) := by
  obtain ⟨τ, hg, -, image, fix⟩ := h
  intro ω ω' e
  refine aux_sym_5944 fun n hn => ?_
  rw [hg, aux_sym_1069.aux_eq_lem_13566, aux_sym_1069.aux_eq_lem_13566]
  refine e (auxDef_1269 τ n) (Finset.mem_union.2 ((Finset.mem_union.1 hn).imp (fun hn => ?_) fun hn => ?_))
  · have := Finset.disjoint_left.1 aux_sym_5952 hn
    rw [Finset.mem_union, not_or] at this
    rwa [fix n this.1 this.2]
  · exact image ▸ Finset.mem_image_of_mem _ hn

namespace aux_sym_1069
theorem finset_exists_lem_12 {Z : aux_sym_1797 → Γ} (h : Loc Z) (J : Finset aux_sym_247) :
    ∃ (g : auxDef_4947) (I' : Finset aux_sym_247), Disjoint J I' ∧ DependsOn (aux_decl_574 g Z) (I' : Set aux_sym_247) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, I', hd, hg⟩ := finset_exists_lem_3 I J
  refine ⟨g, I', (hd.mono_right Finset.subset_union_right).symm, ?_⟩
  simpa using hg.finset_lem (J := ∅) (Finset.disjoint_empty_left _) (Z := Z) (by simpa using hI)
end aux_sym_1069

theorem AuxNs2970.aux_lem_24768 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, aux_sym_1797 → Γ α} (h : AuxNs2970 Z) :
    ∃ (g : auxDef_4947) (I : σ → Finset aux_sym_247), Pairwise (fun α β => Disjoint (I α) (I β)) ∧
      ∀ α, DependsOn (aux_decl_574 g (Z α)) (I α : Set aux_sym_247) := by
  obtain ⟨I, hI⟩ := Loc.aux_decl_151 h.1
  let c : σ → ℕ := fun α => Fintype.equivFin σ α
  have inj : Function.Injective c := Fin.val_injective.comp (Fintype.equivFin σ).injective
  choose k aux_sym_3124 _ _ using fun α => eq_of_finset_lem_372 (c α) I
  have aux_sym_9193 : Pairwise fun α β => Disjoint (I.image (aux_sym_247.aux_sym_240 (c α))) (I.image (aux_sym_247.aux_sym_240 (c β))) := fun α β ne =>
    Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
      exact ne (inj (aux_sym_247.aux_lem_20930 e).1).symm
  have dep : ∀ α, DependsOn (aux_decl_574 (k α) (Z α)) (I.image (aux_sym_247.aux_sym_240 (c α)) : Finset aux_sym_247) := fun α => by
    rw [iff_of_finset_lem_54, aux_sym_384.aux_sym_7508, ← aux_sym_3124 α, aux_eq_lem_11065, aux_sym_384.aux_iff_lem_1183]
    exact iff_of_finset_lem_54.1 fun _ _ e => congrFun (hI e) α
  have ind := aux_sym_1069.of_finset_lem_367 dep aux_sym_9193
  obtain ⟨g, hg⟩ := conj' (Loc.aux_decl_151 h.1) (Loc.aux_decl_151 ind.1) fun a => by
    simp only [funext_iff]
    rw [h.2, ind.2]
    exact Finset.prod_congr rfl fun α _ => (aux_sym_1069.aux_lem_28442 (h.1 α) (k α) (a α)).symm
  refine ⟨g, _, aux_sym_9193, fun α => ?_⟩
  have : aux_decl_574 g (Z α) = aux_decl_574 (k α) (Z α) := funext fun ω => congrFun (congrFun hg ω) α
  exact this ▸ dep α

end aux_sym_4249.aux_sym_1256
