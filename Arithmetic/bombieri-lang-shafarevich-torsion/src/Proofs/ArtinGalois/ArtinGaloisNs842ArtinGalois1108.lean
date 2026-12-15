import Proofs.MatrixLinear.MatrixLinearNs2160ArtinGaloisNs1316
import Proofs.MatrixLinear.ArtinGaloisNs842MatrixLinearNs730
import Proofs.ArtinGalois.ArtinGaloisNs3042ArtinGaloisMem
set_option autoImplicit false

namespace MatrixLinearNs2160.ArtinGaloisNs842
open MvPolynomial Filter ArtinGaloisNs3042 PolynomialRingsNs Matrix
noncomputable section
variable {σ : CoreArithmeticNs3364} {T ι : Type}

def artinGaloisDef_1108 (x : σ.I → T → ArtinGaloisStruct462) (t : T) : σ.Q := ((fun i => x i t : σ.I → ArtinGaloisStruct462) : σ.Q)
def ArtinGaloisNs2376 (S : (T → σ.Q) → Prop) : Prop := ∃ c : σ.I → (T → ArtinGaloisStruct462) → Prop, ∀ x, S (artinGaloisDef_1108 x) ↔ ∀ᶠ i in σ.U, c i (x i)
def artinGaloisDef_1412 (σ : CoreArithmeticNs3364) (T : Type) : Subalgebra σ.Q ((T → σ.Q) → σ.Q) where
  carrier := {f | ∃ g : σ.I → (T → ArtinGaloisStruct462) → ArtinGaloisStruct462, ∀ x, f (artinGaloisDef_1108 x) = ((fun i => g i (x i) : σ.I → ArtinGaloisStruct462) : σ.Q)}
  mul_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g * g', fun x => (congrArg₂ (· * ·) (a x) (b x)).trans (Germ.coe_mul _ _).symm⟩
  add_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g + g', fun x => (congrArg₂ (· + ·) (a x) (b x)).trans (Germ.coe_add _ _).symm⟩
  algebraMap_mem' c := ⟨fun i _ => σ.rep c i, fun _ => (σ.artin_galois_eventually_lem_144 c).symm⟩
theorem mvpoly_poly_mem_lem_258 (t : T) : (fun x => x t) ∈ artinGaloisDef_1412 σ T := ⟨fun _ u => u t, fun _ => rfl⟩
variable {y : (T → σ.Q) → ι → σ.Q} {S S' : (T → σ.Q) → Prop}
theorem matrix_det_mem_of_mvpoly_poly_lem (h : ∀ j, (fun x => y x j) ∈ artinGaloisDef_1412 σ T) (G : MvPolynomial ι σ.Q) : (fun x => aeval (y x) G) ∈ artinGaloisDef_1412 σ T :=
  (congrArg (· ∈ artinGaloisDef_1412 σ T) (funext fun x => polynomial_rings_eq_of_mvpoly_poly_lem_26 (Pi.evalAlgHom σ.Q (fun _ => σ.Q) x) (fun j x => y x j) G)).mp
    (eval₂_mem (fun _ _ => (artinGaloisDef_1412 σ T).algebraMap_mem _) h)
theorem det_mem_of_matrix_lem [Fintype ι] [DecidableEq ι] {A : (T → σ.Q) → Matrix ι ι σ.Q} (h : ∀ l k, (fun x => A x l k) ∈ artinGaloisDef_1412 σ T) :
    (fun x => (A x).det) ∈ artinGaloisDef_1412 σ T :=
  (congrArg (· ∈ artinGaloisDef_1412 σ T) (funext fun x => ((Pi.evalAlgHom σ.Q (fun _ => σ.Q) x).comp (artinGaloisDef_1412 σ T).val).map_det _)).mp
    (of fun l k => (⟨_, h l k⟩ : artinGaloisDef_1412 σ T)).det.2
theorem artin_galois_eventually_lem_86 [Finite ι] (h : ∀ j, (fun x => y x j) ∈ artinGaloisDef_1412 σ T) (R : σ.I → (ι → ArtinGaloisStruct462) → Prop) :
    ArtinGaloisNs2376 fun x => ∀ᶠ i in σ.U, R i fun j => σ.rep (y x j) i := by
  choose g e using h
  exact ⟨fun i u => R i fun j => g j i u, fun x => eventually_congr ((eventually_all.2 fun j => σ.combinatorics_graph_iff_lem_24 (e j x)).mono fun i q =>
    by rw [funext q])⟩
theorem artin_galois_eq_zero_lem_22 {f : (T → σ.Q) → σ.Q} (h : f ∈ artinGaloisDef_1412 σ T) : ArtinGaloisNs2376 fun x => f x = 0 :=
  h.elim fun g e => ⟨fun i u => g i u = 0, fun x => (e x).congr_left.trans Germ.coe_eq⟩
theorem ArtinGaloisNs2376.core_arithmetic_eq_lem_174 (h : ArtinGaloisNs2376 S) : ArtinGaloisNs2376 fun x => ¬ S x := h.elim fun c e => ⟨fun i u => ¬ c i u, fun x =>
  (not_congr (e x)).trans Ultrafilter.eventually_not.symm⟩
theorem ArtinGaloisNs2376.core_arithmetic_eq_lem_264 (h : ArtinGaloisNs2376 S) (h' : ArtinGaloisNs2376 S') : ArtinGaloisNs2376 fun x => S x ∧ S' x := h.elim fun c e => h'.elim fun c' e' =>
  ⟨fun i u => c i u ∧ c' i u, fun x => (and_congr (e x) (e' x)).trans eventually_and.symm⟩
theorem ArtinGaloisNs2376.all [Finite ι] {S : ι → (T → σ.Q) → Prop} (h : ∀ j, ArtinGaloisNs2376 (S j)) : ArtinGaloisNs2376 fun x => ∀ j, S j x := by
  choose c e using h
  exact ⟨fun i u => ∀ j, c j i u, fun x => (forall_congr' fun j => e j x).trans eventually_all.symm⟩
theorem artin_galois_mem_lem_888 (D : CoreArithmeticNs228 σ) {y : (T → σ.Q) → Fin (D.M + 1) → σ.Q} (h : ∀ j, (fun x => y x j) ∈ artinGaloisDef_1412 σ T) : ArtinGaloisNs2376 fun x => y x ∈ D.P := by
  obtain ⟨s, e⟩ := IsNoetherian.noetherian D.I
  refine (congrArg ArtinGaloisNs2376 (funext fun x => propext (and_congr funext_iff.not (and_congr_left' ?_)))).mpr
    ((ArtinGaloisNs2376.all fun j => artin_galois_eq_zero_lem_22 (h j)).core_arithmetic_eq_lem_174.core_arithmetic_eq_lem_264 ((ArtinGaloisNs2376.all fun g : s => artin_galois_eq_zero_lem_22 (matrix_det_mem_of_mvpoly_poly_lem h g.1)).core_arithmetic_eq_lem_264
      ((ArtinGaloisNs2376.all fun j => artin_galois_eventually_lem_86 h fun _ u => ∃ q : ℚ, u j = q).core_arithmetic_eq_lem_264 (artin_galois_eventually_lem_86 h fun i u => ∃ (m n : ℕ) (c : ArtinGaloisStruct462), m < n ∧
        (matrix_linear_exists_lem_20 (D.f i))^[n] u = c • (matrix_linear_exists_lem_20 (D.f i))^[m] u))))
  rw [← e, Submodule.span_le, Subtype.forall]
  rfl
theorem artin_galois_exists_lem_352 (sat : IsMatrixLinearEventuallyPred20) {N : Type} [Countable N] [Nonempty N] {S : N → (T → σ.Q) → Prop} (h : ∀ n, ArtinGaloisNs2376 (S n))
    (f : ∀ s : Finset N, ∃ x, ∀ n ∈ s, S n x) : ∃ x, ∀ n, S n x := by
  classical
  obtain ⟨ε, u⟩ := exists_surjective_nat N
  choose c e using h
  obtain ⟨t, q⟩ := sat σ _ (fun n => c (ε n)) fun n => by
    obtain ⟨x, q⟩ := f ((Finset.Iic n).image ε)
    rw [show x = artinGaloisDef_1108 fun i t => σ.rep (x t) i from funext fun t => (σ.artin_galois_eventually_lem_144 _).symm] at q
    exact ((eventually_all_finset _).2 fun m l => (e _ _).1 (q _ (Finset.mem_image_of_mem ε l))).mono fun i a =>
      ⟨_, fun m l => a m (Finset.mem_Iic.2 l)⟩
  exact ⟨artinGaloisDef_1108 t, u.forall.2 fun n => (e _ _).2 (q n)⟩
theorem abs_eq_zero_lem_274 [Fintype ι] {v : ι → σ.Q} (z : ∀ i, v i ≠ 0) (h : ∀ i j, σ.artinGaloisDef_1432 ![v i, v j] = 0) : σ.artinGaloisDef_1432 v = 0 := by
  classical
  obtain _ | ⟨⟨o⟩⟩ := isEmpty_or_nonempty ι
  · exact (congrArg _ (Subsingleton.elim _ _)).trans (σ.val_eq_zero_lem 0)
  have : ∀ s : Finset ι, ∃ (κ : Type) (_ : Fintype κ) (b : κ → σ.Q), σ.artinGaloisDef_1432 b = 0 ∧ (∃ k, v o = b k) ∧ ∀ i ∈ s, ∃ k, v i = b k := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨Unit, inferInstance, fun _ => v o, σ.val_eq_zero_lem _, ⟨(), rfl⟩, by simp⟩
    | insert a s _ ih =>
      obtain ⟨κ, _, b, matrix_linear_eq_lem_4104, ⟨k, e⟩, q⟩ := ih
      refine ⟨κ × Fin 2, inferInstance, (v o)⁻¹ • fun p => b p.1 * ![v a, v o] p.2, ?_, ⟨(k, 1), by simp [← e, z]⟩,
        (Finset.forall_mem_insert _ _ _).2 ⟨⟨(k, 0), by simp [← e, z]⟩, fun i m => (q i m).elim fun l u => ⟨(l, 1), ?_⟩⟩⟩
      · rw [σ.artin_galois_ne_zero_lem_64 _ (inv_ne_zero (z o)), σ.artin_galois_eq_lem_646 (fun c => z o (e.trans (congrFun c k))) (fun c => z a (congrFun c 0)), matrix_linear_eq_lem_4104, h, add_zero]
      · simp [← u, mul_comm (v i), z]
  obtain ⟨κ, _, b, matrix_linear_eq_lem_4104, -, q⟩ := this Finset.univ
  exact le_zero_iff.1 ((σ.artin_galois_le_lem_96 (fun c => z o (congrFun c o)) fun i => q i (Finset.mem_univ i)).trans_eq matrix_linear_eq_lem_4104)
theorem card_le_of_mvpoly_poly_lem_20 {E Q : Type} [Field E] [Field Q] [Algebra E Q] [Countable E] {s : Set Q} (h : s.Countable) :
    Countable (IntermediateField.adjoin E s) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le E s).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 h.le_aleph0) le_rfl))
variable (artin_galois_eq_lem_4852 : MatrixLinearStruct122) {D : ArtinGaloisNs636 σ} {K : IntermediateField D.E σ.Q} {x : Fin (D.M + 1) → σ.Q}
theorem MatrixLinearNs766 : X 0 ∉ D.I := fun h => X_ne_zero _ (D.tendsto_eq_lem_400.1 _ h (isHomogeneous_X _ _))
theorem GeneralPosition.matrix_linear_ne_zero_of_matrix_lem_2 (g : GeneralPosition D.I K x) : x 0 ≠ 0 := fun e => MatrixLinearNs766 (g _ ⟨X 0, map_X _ _⟩ 1 (isHomogeneous_X _ _) ((aeval_X _ _).trans e))
theorem GeneralPosition.smul (g : GeneralPosition D.I K x) {c : σ.Q} (z : c ≠ 0) : GeneralPosition D.I K (c • x) := fun G a e b q =>
  g G a e b ((mul_eq_zero.1 ((polynomial_rings_eq_of_mvpoly_poly_lem_560 b c x).symm.trans q)).resolve_left (pow_ne_zero _ z))
include artin_galois_eq_lem_4852
theorem norm_integral_eq_of_measurable_lem (m : x ∈ D.P) (z : x 0 ≠ 0) : (x 0)⁻¹ • x ∈ D.P := (artin_galois_eq_lem_4852 σ D.toCoreArithmeticNs228).1 x m _ (inv_ne_zero z)
  (((m.2.2.1 0).and (σ.artin_galois_eventually_lem_58 (x 0))).mono fun _ ⟨⟨q, a⟩, b⟩ => ⟨q⁻¹, by rw [b, a, Rat.cast_inv]⟩)
theorem artin_galois_exists_lem_80 (sat : IsMatrixLinearEventuallyPred20) (K : IntermediateField D.E σ.Q) [Countable K] : ∃ z ∈ D.P, GeneralPosition D.I K z ∧ z 0 = 1 := by
  have := D.prime
  have : Countable (ArtinGaloisNs1316 D.M K) := Cardinal.mk_le_aleph0_iff.1
    (cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  let N := {p : ArtinGaloisNs1316 D.M K × ℕ // (map (algebraMap K σ.Q) p.1).IsHomogeneous p.2 ∧ map (algebraMap K σ.Q) p.1 ∉ D.I}
  have o : N := ⟨(X 0, 1), (isHomogeneous_X _ _).map _, by rw [map_X]; exact MatrixLinearNs766⟩
  have := Nonempty.intro o
  obtain ⟨x, q⟩ := artin_galois_exists_lem_352 sat (S := fun (p : N) x => x ∈ D.P ∧ ¬ aeval x (map (algebraMap K σ.Q) p.1.1) = 0)
    (fun p => (artin_galois_mem_lem_888 D.toCoreArithmeticNs228 mvpoly_poly_mem_lem_258).core_arithmetic_eq_lem_264 (artin_galois_eq_zero_lem_22 (matrix_det_mem_of_mvpoly_poly_lem mvpoly_poly_mem_lem_258 _)).core_arithmetic_eq_lem_174) fun s => by
      obtain ⟨x, a, b⟩ := D.dense _ _ (IsHomogeneous.prod s _ _ fun p _ => p.2.1) fun c =>
        (Ideal.IsPrime.prod_mem_iff.1 c).elim fun p u => p.2.2 u.2
      rw [map_prod] at b
      exact ⟨x, fun p m => ⟨a, Finset.prod_ne_zero_iff.1 b p m⟩⟩
  have g : GeneralPosition D.I K x := by
    rintro _ ⟨G, rfl⟩ e a b
    exact by_contra fun c => (q ⟨(G, e), a, c⟩).2 b
  exact ⟨_, norm_integral_eq_of_measurable_lem artin_galois_eq_lem_4852 (q o).1 g.matrix_linear_ne_zero_of_matrix_lem_2, g.smul (inv_ne_zero g.matrix_linear_ne_zero_of_matrix_lem_2), inv_mul_cancel₀ g.matrix_linear_ne_zero_of_matrix_lem_2⟩
theorem log_card_sum_le_lem (sat : IsMatrixLinearEventuallyPred20) {W : Set σ.Q} (h : W.Countable) : ∃ (K : ℕ → IntermediateField D.E σ.Q) (z : ℕ → Fin (D.M + 1) → σ.Q),
    Monotone K ∧ W ⊆ K 0 ∧ ∀ n, ArtinGaloisNs1958 D.I K 0 n (z n) ∧ z n ∈ D.P := by
  have : Countable D.E := card_le_of_mvpoly_poly_lem_20 (Set.countable_range _)
  choose g g1 g2 coreArithmeticDef_2204 using fun s : {s : Set σ.Q // s.Countable} => @artin_galois_exists_lem_80 σ artin_galois_eq_lem_4852 D sat (IntermediateField.adjoin D.E s.1) (card_le_of_mvpoly_poly_lem_20 s.2)
  let V : ℕ → {s : Set σ.Q // s.Countable} := Nat.rec ⟨W, h⟩ fun _ s => ⟨s.1 ∪ Set.range (g s), s.2.union (Set.countable_range _)⟩
  exact ⟨fun n => IntermediateField.adjoin D.E (V n).1, fun n => g (V n), monotone_nat_of_le_succ fun n =>
    IntermediateField.adjoin.mono _ _ _ Set.subset_union_left, IntermediateField.subset_adjoin _ _, fun n =>
      ⟨⟨g2 _, (g1 _).2.1, coreArithmeticDef_2204 _, fun j => IntermediateField.subset_adjoin _ _ (.inr ⟨j, rfl⟩)⟩, g1 _⟩⟩
theorem convex_measure_prop_lem_12 {K : ℕ → IntermediateField D.E σ.Q} {n : ℕ} (h : ArtinGaloisNs1958 D.I K 0 n x) (m : x ∈ D.P) :
    ∃ c : σ.Q, c ≠ 0 ∧ ArtinGaloisNs1958 D.I K 0 n (c • matrix_linear_exists_lem_20 D.F x) ∧ c • matrix_linear_exists_lem_20 D.F x ∈ D.P := by
  have := D.prime
  obtain ⟨-, a, b⟩ := artin_galois_eq_lem_4852 σ D.toCoreArithmeticNs228
  obtain ⟨t, G, b⟩ := b D.E D.polynomial_rings_prop_lem_664
  have f : ∀ K : IntermediateField D.E σ.Q, ∀ j, D.F j ∈ MatrixLinearNs730 _ K := fun K j => coeff_iff_lem_64.2 fun α => K.algebraMap_mem ⟨_, D.polynomial_rings_prop_lem_664.1 j α⟩
  have g : GeneralPosition D.I (K n) (matrix_linear_exists_lem_20 D.F x) := fun H u e v w => matrix_linear_prop_of_mvpoly_poly_lem_2 D.dim (two_pos.trans_le D.two) D.maps
    (fun i => ⟨(b i).1, fun j => ((b i).2 j).1⟩) (h.1 _ (matrix_linear_mem_of_mvpoly_poly_lem_220 u (f _)) _ (v.aeval _ a) ((aeval_bind₁ _ _ _).trans w))
  obtain ⟨c, p⟩ := D.artin_galois_exists_of_submodule_lem x m
  have c0 : c ≠ 0 := fun e => p.1 (by rw [e, zero_smul])
  have q := norm_integral_eq_of_measurable_lem artin_galois_eq_lem_4852 p (g.smul c0).matrix_linear_ne_zero_of_matrix_lem_2
  rw [smul_smul, Pi.smul_apply, smul_eq_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ c0, one_mul] at q
  exact ⟨_, inv_ne_zero g.matrix_linear_ne_zero_of_matrix_lem_2, ⟨g.smul (inv_ne_zero g.matrix_linear_ne_zero_of_matrix_lem_2), q.2.1, inv_mul_cancel₀ g.matrix_linear_ne_zero_of_matrix_lem_2, fun j =>
    mul_mem (inv_mem (mvpoly_poly_mem_lem_188 (f _ 0) h.2.2.2)) (mvpoly_poly_mem_lem_188 (f _ j) h.2.2.2)⟩, q⟩
end
end MatrixLinearNs2160.ArtinGaloisNs842
