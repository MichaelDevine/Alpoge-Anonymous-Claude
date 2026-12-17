import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly45
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix31
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationMem
set_option autoImplicit false

namespace AuxNs5267.aux_sym_2857
open MvPolynomial Filter aux_sym_10583 AuxNs Matrix
noncomputable section
variable {σ : AuxStruct286} {T ι : Type}

def aux_sym_7426 (x : σ.I → T → aux_sym_7787) (t : T) : σ.Q := ((fun i => x i t : σ.I → aux_sym_7787) : σ.Q)
def aux_sym_8263 (S : (T → σ.Q) → Prop) : Prop := ∃ c : σ.I → (T → aux_sym_7787) → Prop, ∀ x, S (aux_sym_7426 x) ↔ ∀ᶠ i in σ.U, c i (x i)
def aux_sym_9611 (σ : AuxStruct286) (T : Type) : Subalgebra σ.Q ((T → σ.Q) → σ.Q) where
  carrier := {f | ∃ g : σ.I → (T → aux_sym_7787) → aux_sym_7787, ∀ x, f (aux_sym_7426 x) = ((fun i => g i (x i) : σ.I → aux_sym_7787) : σ.Q)}
  mul_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g * g', fun x => (congrArg₂ (· * ·) (a x) (b x)).trans (Germ.coe_mul _ _).symm⟩
  add_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g + g', fun x => (congrArg₂ (· + ·) (a x) (b x)).trans (Germ.coe_add _ _).symm⟩
  algebraMap_mem' c := ⟨fun i _ => σ.rep c i, fun _ => (σ.aux_eq_lem_15725 c).symm⟩
theorem aux_mem_lem_2294 (t : T) : (fun x => x t) ∈ aux_sym_9611 σ T := ⟨fun _ u => u t, fun _ => rfl⟩
variable {y : (T → σ.Q) → ι → σ.Q} {S S' : (T → σ.Q) → Prop}
theorem aeval_mem_of_mvpoly_lem_11 (h : ∀ j, (fun x => y x j) ∈ aux_sym_9611 σ T) (G : MvPolynomial ι σ.Q) : (fun x => aeval (y x) G) ∈ aux_sym_9611 σ T :=
  (congrArg (· ∈ aux_sym_9611 σ T) (funext fun x => aeval_eq_of_mvpoly_alg_hom_lem_2 (Pi.evalAlgHom σ.Q (fun _ => σ.Q) x) (fun j x => y x j) G)).mp
    (eval₂_mem (fun _ _ => (aux_sym_9611 σ T).algebraMap_mem _) h)
theorem det_mem_of_matrix_lem_2 [Fintype ι] [DecidableEq ι] {A : (T → σ.Q) → Matrix ι ι σ.Q} (h : ∀ l k, (fun x => A x l k) ∈ aux_sym_9611 σ T) :
    (fun x => (A x).det) ∈ aux_sym_9611 σ T :=
  (congrArg (· ∈ aux_sym_9611 σ T) (funext fun x => ((Pi.evalAlgHom σ.Q (fun _ => σ.Q) x).comp (aux_sym_9611 σ T).val).map_det _)).mp
    (of fun l k => (⟨_, h l k⟩ : aux_sym_9611 σ T)).det.2
theorem eventually_lem_8 [Finite ι] (h : ∀ j, (fun x => y x j) ∈ aux_sym_9611 σ T) (R : σ.I → (ι → aux_sym_7787) → Prop) :
    aux_sym_8263 fun x => ∀ᶠ i in σ.U, R i fun j => σ.rep (y x j) i := by
  choose g e using h
  exact ⟨fun i u => R i fun j => g j i u, fun x => eventually_congr ((eventually_all.2 fun j => σ.eventually_eq_lem_4 (e j x)).mono fun i q =>
    by rw [funext q])⟩
theorem aux_eq_zero_lem_50 {f : (T → σ.Q) → σ.Q} (h : f ∈ aux_sym_9611 σ T) : aux_sym_8263 fun x => f x = 0 :=
  h.elim fun g e => ⟨fun i u => g i u = 0, fun x => (e x).congr_left.trans Germ.coe_eq⟩
theorem aux_sym_8263.aux_decl_246 (h : aux_sym_8263 S) : aux_sym_8263 fun x => ¬ S x := h.elim fun c e => ⟨fun i u => ¬ c i u, fun x =>
  (not_congr (e x)).trans Ultrafilter.eventually_not.symm⟩
theorem aux_sym_8263.aux_decl_400 (h : aux_sym_8263 S) (h' : aux_sym_8263 S') : aux_sym_8263 fun x => S x ∧ S' x := h.elim fun c e => h'.elim fun c' e' =>
  ⟨fun i u => c i u ∧ c' i u, fun x => (and_congr (e x) (e' x)).trans eventually_and.symm⟩
theorem aux_sym_8263.all [Finite ι] {S : ι → (T → σ.Q) → Prop} (h : ∀ j, aux_sym_8263 (S j)) : aux_sym_8263 fun x => ∀ j, S j x := by
  choose c e using h
  exact ⟨fun i u => ∀ j, c j i u, fun x => (forall_congr' fun j => e j x).trans eventually_all.symm⟩
theorem aux_mem_lem_1775 (D : AuxStruct28 σ) {y : (T → σ.Q) → Fin (D.M + 1) → σ.Q} (h : ∀ j, (fun x => y x j) ∈ aux_sym_9611 σ T) : aux_sym_8263 fun x => y x ∈ D.P := by
  obtain ⟨s, e⟩ := IsNoetherian.noetherian D.I
  refine (congrArg aux_sym_8263 (funext fun x => propext (and_congr funext_iff.not (and_congr_left' ?_)))).mpr
    ((aux_sym_8263.all fun j => aux_eq_zero_lem_50 (h j)).aux_decl_246.aux_decl_400 ((aux_sym_8263.all fun g : s => aux_eq_zero_lem_50 (aeval_mem_of_mvpoly_lem_11 h g.1)).aux_decl_400
      ((aux_sym_8263.all fun j => eventually_lem_8 h fun _ u => ∃ q : ℚ, u j = q).aux_decl_400 (eventually_lem_8 h fun i u => ∃ (m n : ℕ) (c : aux_sym_7787), m < n ∧
        (aux_sym_387 (D.f i))^[n] u = c • (aux_sym_387 (D.f i))^[m] u))))
  rw [← e, Submodule.span_le, Subtype.forall]
  rfl
theorem exists_of_finset_lem_6 (sat : auxDef_6004) {N : Type} [Countable N] [Nonempty N] {S : N → (T → σ.Q) → Prop} (h : ∀ n, aux_sym_8263 (S n))
    (f : ∀ s : Finset N, ∃ x, ∀ n ∈ s, S n x) : ∃ x, ∀ n, S n x := by
  classical
  obtain ⟨ε, u⟩ := exists_surjective_nat N
  choose c e using h
  obtain ⟨t, q⟩ := sat σ _ (fun n => c (ε n)) fun n => by
    obtain ⟨x, q⟩ := f ((Finset.Iic n).image ε)
    rw [show x = aux_sym_7426 fun i t => σ.rep (x t) i from funext fun t => (σ.aux_eq_lem_15725 _).symm] at q
    exact ((eventually_all_finset _).2 fun m l => (e _ _).1 (q _ (Finset.mem_image_of_mem ε l))).mono fun i a =>
      ⟨_, fun m l => a m (Finset.mem_Iic.2 l)⟩
  exact ⟨aux_sym_7426 t, u.forall.2 fun n => (e _ _).2 (q n)⟩
theorem aux_lem_19343 [Fintype ι] {v : ι → σ.Q} (z : ∀ i, v i ≠ 0) (h : ∀ i j, σ.aux_sym_9676 ![v i, v j] = 0) : σ.aux_sym_9676 v = 0 := by
  classical
  obtain _ | ⟨⟨o⟩⟩ := isEmpty_or_nonempty ι
  · exact (congrArg _ (Subsingleton.elim _ _)).trans (σ.aux_eq_zero_lem_306 0)
  have : ∀ s : Finset ι, ∃ (κ : Type) (_ : Fintype κ) (b : κ → σ.Q), σ.aux_sym_9676 b = 0 ∧ (∃ k, v o = b k) ∧ ∀ i ∈ s, ∃ k, v i = b k := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨Unit, inferInstance, fun _ => v o, σ.aux_eq_zero_lem_306 _, ⟨(), rfl⟩, by simp⟩
    | insert a s _ ih =>
      obtain ⟨κ, _, b, aux_sym_3389, ⟨k, e⟩, q⟩ := ih
      refine ⟨κ × Fin 2, inferInstance, (v o)⁻¹ • fun p => b p.1 * ![v a, v o] p.2, ?_, ⟨(k, 1), by simp [← e, z]⟩,
        (Finset.forall_mem_insert _ _ _).2 ⟨⟨(k, 0), by simp [← e, z]⟩, fun i m => (q i m).elim fun l u => ⟨(l, 1), ?_⟩⟩⟩
      · rw [σ.aux_eq_lem_1261 _ (inv_ne_zero (z o)), σ.aux_eq_lem_1115 (fun c => z o (e.trans (congrFun c k))) (fun c => z a (congrFun c 0)), aux_sym_3389, h, add_zero]
      · simp [← u, mul_comm (v i), z]
  obtain ⟨κ, _, b, aux_sym_3389, -, q⟩ := this Finset.univ
  exact le_zero_iff.1 ((σ.aux_le_lem_334 (fun c => z o (congrFun c o)) fun i => q i (Finset.mem_univ i)).trans_eq aux_sym_3389)
theorem aux_sym_4293 {E Q : Type} [Field E] [Field Q] [Algebra E Q] [Countable E] {s : Set Q} (h : s.Countable) :
    Countable (IntermediateField.adjoin E s) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le E s).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 h.le_aleph0) le_rfl))
variable (aux_sym_5353 : auxDef_4493) {D : AuxStruct77 σ} {K : IntermediateField D.E σ.Q} {x : Fin (D.M + 1) → σ.Q}
theorem aux_sym_2679 : X 0 ∉ D.I := fun h => X_ne_zero _ (D.aux_sym_7045.1 _ h (isHomogeneous_X _ _))
theorem AuxStruct27.aux_sym_82 (g : AuxStruct27 D.I K x) : x 0 ≠ 0 := fun e => aux_sym_2679 (g _ ⟨X 0, map_X _ _⟩ 1 (isHomogeneous_X _ _) ((aeval_X _ _).trans e))
theorem AuxStruct27.smul (g : AuxStruct27 D.I K x) {c : σ.Q} (z : c ≠ 0) : AuxStruct27 D.I K (c • x) := fun G a e b q =>
  g G a e b ((mul_eq_zero.1 ((aux_sym_4595 b c x).symm.trans q)).resolve_left (pow_ne_zero _ z))
include aux_sym_5353
theorem aux_sym_2804 (m : x ∈ D.P) (z : x 0 ≠ 0) : (x 0)⁻¹ • x ∈ D.P := (aux_sym_5353 σ D.toAuxStruct28).1 x m _ (inv_ne_zero z)
  (((m.2.2.1 0).and (σ.aux_lem_8840 (x 0))).mono fun _ ⟨⟨q, a⟩, b⟩ => ⟨q⁻¹, by rw [b, a, Rat.cast_inv]⟩)
theorem aux_lem_2825 (sat : auxDef_6004) (K : IntermediateField D.E σ.Q) [Countable K] : ∃ z ∈ D.P, AuxStruct27 D.I K z ∧ z 0 = 1 := by
  have := D.prime
  have : Countable (AuxStruct153 D.M K) := Cardinal.mk_le_aleph0_iff.1
    (cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  let N := {p : AuxStruct153 D.M K × ℕ // (map (algebraMap K σ.Q) p.1).IsHomogeneous p.2 ∧ map (algebraMap K σ.Q) p.1 ∉ D.I}
  have o : N := ⟨(X 0, 1), (isHomogeneous_X _ _).map _, by rw [map_X]; exact aux_sym_2679⟩
  have := Nonempty.intro o
  obtain ⟨x, q⟩ := exists_of_finset_lem_6 sat (S := fun (p : N) x => x ∈ D.P ∧ ¬ aeval x (map (algebraMap K σ.Q) p.1.1) = 0)
    (fun p => (aux_mem_lem_1775 D.toAuxStruct28 aux_mem_lem_2294).aux_decl_400 (aux_eq_zero_lem_50 (aeval_mem_of_mvpoly_lem_11 aux_mem_lem_2294 _)).aux_decl_246) fun s => by
      obtain ⟨x, a, b⟩ := D.dense _ _ (IsHomogeneous.prod s _ _ fun p _ => p.2.1) fun c =>
        (Ideal.IsPrime.prod_mem_iff.1 c).elim fun p u => p.2.2 u.2
      rw [map_prod] at b
      exact ⟨x, fun p m => ⟨a, Finset.prod_ne_zero_iff.1 b p m⟩⟩
  have g : AuxStruct27 D.I K x := by
    rintro _ ⟨G, rfl⟩ e a b
    exact by_contra fun c => (q ⟨(G, e), a, c⟩).2 b
  exact ⟨_, aux_sym_2804 aux_sym_5353 (q o).1 g.aux_sym_82, g.smul (inv_ne_zero g.aux_sym_82), inv_mul_cancel₀ g.aux_sym_82⟩
theorem aux_decl_49 (sat : auxDef_6004) {W : Set σ.Q} (h : W.Countable) : ∃ (K : ℕ → IntermediateField D.E σ.Q) (z : ℕ → Fin (D.M + 1) → σ.Q),
    Monotone K ∧ W ⊆ K 0 ∧ ∀ n, aux_sym_6738 D.I K 0 n (z n) ∧ z n ∈ D.P := by
  have : Countable D.E := aux_sym_4293 (Set.countable_range _)
  choose g g1 g2 aux_sym_8244 using fun s : {s : Set σ.Q // s.Countable} => @aux_lem_2825 σ aux_sym_5353 D sat (IntermediateField.adjoin D.E s.1) (aux_sym_4293 s.2)
  let V : ℕ → {s : Set σ.Q // s.Countable} := Nat.rec ⟨W, h⟩ fun _ s => ⟨s.1 ∪ Set.range (g s), s.2.union (Set.countable_range _)⟩
  exact ⟨fun n => IntermediateField.adjoin D.E (V n).1, fun n => g (V n), monotone_nat_of_le_succ fun n =>
    IntermediateField.adjoin.mono _ _ _ Set.subset_union_left, IntermediateField.subset_adjoin _ _, fun n =>
      ⟨⟨g2 _, (g1 _).2.1, aux_sym_8244 _, fun j => IntermediateField.subset_adjoin _ _ (.inr ⟨j, rfl⟩)⟩, g1 _⟩⟩
theorem aux_decl_226 {K : ℕ → IntermediateField D.E σ.Q} {n : ℕ} (h : aux_sym_6738 D.I K 0 n x) (m : x ∈ D.P) :
    ∃ c : σ.Q, c ≠ 0 ∧ aux_sym_6738 D.I K 0 n (c • aux_sym_387 D.F x) ∧ c • aux_sym_387 D.F x ∈ D.P := by
  have := D.prime
  obtain ⟨-, a, b⟩ := aux_sym_5353 σ D.toAuxStruct28
  obtain ⟨t, G, b⟩ := b D.E D.aux_sym_3724
  have f : ∀ K : IntermediateField D.E σ.Q, ∀ j, D.F j ∈ aux_sym_2554 _ K := fun K j => coeff_iff_lem_12.2 fun α => K.algebraMap_mem ⟨_, D.aux_sym_3724.1 j α⟩
  have g : AuxStruct27 D.I (K n) (aux_sym_387 D.F x) := fun H u e v w => aux_sym_94 D.dim (two_pos.trans_le D.two) D.maps
    (fun i => ⟨(b i).1, fun j => ((b i).2 j).1⟩) (h.1 _ (mem_of_mvpoly_lem_115 u (f _)) _ (v.aeval _ a) ((aeval_bind₁ _ _ _).trans w))
  obtain ⟨c, p⟩ := D.aux_sym_472 x m
  have c0 : c ≠ 0 := fun e => p.1 (by rw [e, zero_smul])
  have q := aux_sym_2804 aux_sym_5353 p (g.smul c0).aux_sym_82
  rw [smul_smul, Pi.smul_apply, smul_eq_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ c0, one_mul] at q
  exact ⟨_, inv_ne_zero g.aux_sym_82, ⟨g.smul (inv_ne_zero g.aux_sym_82), q.2.1, inv_mul_cancel₀ g.aux_sym_82, fun j =>
    mul_mem (inv_mem (aeval_mem_lem_16 (f _ 0) h.2.2.2)) (aeval_mem_lem_16 (f _ j) h.2.2.2)⟩, q⟩
end
end AuxNs5267.aux_sym_2857
