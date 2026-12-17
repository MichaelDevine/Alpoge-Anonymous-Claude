import Proofs.NumberField.NumberFieldMvpolyMatrix
import Proofs.MvPolynomial.MvpolyPolyMatrix60
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace27

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.T
open aux_sym_10004.K
open AuxNs (aux_sym_7787)
open MvPolynomial hiding funext
open Matrix
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (auxDef_270 K N)}

def aux_sym_5800 (φ : ℕ → ℕ) : Prop := ∃ c, ∀ e, 2 ≤ e → φ e ≤ e ^ c
namespace aux_sym_5800
variable {φ ψ : ℕ → ℕ}
theorem const (a : ℕ) : aux_sym_5800 fun _ => a := ⟨a, fun _ h => (Nat.lt_pow_self h).le⟩
theorem aux_decl_6 : aux_sym_5800 fun e => e := ⟨1, fun _ _ => (pow_one _).ge⟩
theorem mul : aux_sym_5800 φ → aux_sym_5800 ψ → aux_sym_5800 fun e => φ e * ψ e := fun ⟨a, h⟩ ⟨b, h'⟩ =>
  ⟨a + b, fun e c => pow_add e a b ▸ Nat.mul_le_mul (h e c) (h' e c)⟩
theorem pow (n : ℕ) : aux_sym_5800 φ → aux_sym_5800 fun e => φ e ^ n := fun ⟨a, h⟩ =>
  ⟨a * n, fun e c => pow_mul e a n ▸ Nat.pow_le_pow_left (h e c) n⟩
theorem add : aux_sym_5800 φ → aux_sym_5800 ψ → aux_sym_5800 fun e => φ e + ψ e := fun ⟨a, h⟩ ⟨b, h'⟩ => ⟨a + b + 1, fun e c => by
  have := (h e c).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := (h' e c).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (e ^ (a + b)) c
  rw [pow_succ]; beta_reduce; omega⟩
end aux_sym_5800

def aux_sym_10778 (x : auxDef_270 K N) : Fin N → K := fun l => x l.succ / x 0
theorem aux_eq_lem_2492 {x : auxDef_270 K N} (h : x 0 ≠ 0) : aux_sym_41 (aux_sym_10778 x) = (x 0)⁻¹ • x :=
  funext (Fin.cases (inv_mul_cancel₀ h).symm fun _ => div_eq_inv_mul _ _)
theorem aux_lem_29620 (s : K →+* L) (a : Fin N → K) : aux_sym_41 (s ∘ a) = s ∘ aux_sym_41 a := funext (Fin.cases (map_one s).symm fun _ => rfl)
theorem eq_of_ring_hom_lem_430 (s : K →+* L) (x : auxDef_270 K N) : aux_sym_10778 (s ∘ x) = s ∘ aux_sym_10778 x := funext fun _ => (map_div₀ s _ _).symm
theorem aux_eq_lem_2031 {c : K} (h : c ≠ 0) (x : auxDef_270 K N) : aux_sym_10778 (c • x) = aux_sym_10778 x := funext fun _ => mul_div_mul_left _ _ h
theorem aux_sym_7993 (a : Fin N → K) : aux_sym_41 a ≠ 0 := fun z => one_ne_zero (congrFun z 0)
theorem eval_ne_zero_of_mvpoly_lem_6 [CharZero K] {A : MvPolynomial (Fin N) K} (h : A.totalDegree ≤ m) : ∃ G : AuxNs223 K N, G.IsHomogeneous m ∧
    (A ≠ 0 → G ≠ 0) ∧ ∀ x, x 0 ≠ 0 → eval x G = x 0 ^ m * eval (aux_sym_10778 x) A := by
  have u : (∑ i ∈ Finset.range (A.totalDegree + 1), MvPolynomial.X 0 ^ (m - i) * rename Fin.succ (homogeneousComponent i A) :
      AuxNs223 K N).IsHomogeneous m := IsHomogeneous.sum _ _ _ fun i a => by
    have := (isHomogeneous_X_pow (R := K) (0 : Fin (N + 1)) (m - i)).mul
      ((homogeneousComponent_isHomogeneous i A).rename_isHomogeneous (f := Fin.succ))
    rwa [Nat.sub_add_cancel ((Nat.le_of_lt_succ (Finset.mem_range.1 a)).trans h)] at this
  generalize hG : (∑ i ∈ _, _ : AuxNs223 K N) = G at u
  have v : ∀ a, eval (aux_sym_41 a) G = eval a A := fun a => by
    conv_rhs => rw [← sum_homogeneousComponent A]
    rw [← hG, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, eval_X, eval_rename]
    exact (congrArg (· * _) (one_pow _)).trans (one_mul _)
  exact ⟨G, u, fun n z => n (MvPolynomial.funext fun a => by rw [← v, z, map_zero, map_zero]), fun x n => by
    rw [← v, ← eval_lem u, aux_eq_lem_2492 n, smul_inv_smul₀ n]⟩
theorem eval_ne_zero_of_ring_hom_lem (s : K →+* L) {H : AuxNs223 L N} (h : H.IsHomogeneous m) (n : H ≠ 0) : aux_sym_10349 m X fun x => eval (s ∘ x) H ≠ 0 := by
  obtain ⟨μ, hμ⟩ := ne_zero_iff.1 n
  obtain ⟨φ, Φ, a, -, b⟩ := mvpoly_coeff_ne_zero_of_ring_hom_lem (σ := Fin (N + 1)) s hμ
  exact ⟨Φ H, m, ne_zero_iff.2 ⟨μ, (b H).1 μ ▸ a⟩, (b H).2.1 m h, le_rfl, fun x _ z w => z (by rw [(b H).2.2, w, map_zero])⟩
theorem aux_sym_1396 : aux_sym_10349 1 X fun x => x 0 ≠ 0 :=
  ⟨_, 1, X_ne_zero 0, isHomogeneous_X _ _, le_rfl, fun _ _ z => by simpa using z⟩
theorem eval_ne_zero_of_mvpoly_ring_hom_lem [CharZero L] (s : K →+* L) {A : MvPolynomial (Fin N) L} (h : A.totalDegree ≤ m) (n : A ≠ 0) :
    aux_sym_10349 m X fun x => x 0 ≠ 0 → eval (s ∘ aux_sym_10778 x) A ≠ 0 :=
  let ⟨_, a, b, c⟩ := eval_ne_zero_of_mvpoly_lem_6 h
  (eval_ne_zero_of_ring_hom_lem s a (b n)).mono le_rfl subset_rfl fun x _ z w =>
    eq_of_ring_hom_lem_430 s x ▸ right_ne_zero_of_mul (c (s ∘ x) ((map_ne_zero s).2 w) ▸ z)
section
variable {σ : K →+* aux_sym_7787} {f : aux_sym_328 K N e} {g : AuxNs.aux_sym_328 aux_sym_7787 N}
theorem aux_lem_5195 (σ : K →+* aux_sym_7787) (f : aux_sym_328 K N e) (h : 0 < e) : ∃ g, Lift σ f g :=
  ⟨⟨(f.map σ).F, e, h, (f.map σ).hom, fun _ a => by_contra fun n => (f.map σ).aux_ne_zero_lem_1096 n (funext a)⟩, rfl, fun _ => rfl⟩
theorem aux_eq_lem_1421 (h : Lift σ f g) (x : auxDef_270 K N) : g.aux_sym_387 (σ ∘ x) = σ ∘ f.aux_sym_47 x :=
  funext fun i => (congrArg _ (h.2 i)).trans (eval_eq_of_mvpoly_lem_5 σ _ x)
theorem aux_eq_lem_4731 (h : Lift σ f g) (a : Fin N → K) : den g (σ ∘ a) = σ (f.aux_sym_47 (aux_sym_41 a) 0) := by
  rw [den, aux_lem_29620, aux_eq_lem_1421 h]; rfl
theorem aux_eq_lem_13300 (h : Lift σ f g) (a : Fin N → K) : aux_sym_47 g (σ ∘ a) = σ ∘ aux_sym_10778 (f.aux_sym_47 (aux_sym_41 a)) := by
  rw [← eq_of_ring_hom_lem_430, ← aux_eq_lem_1421 h, ← aux_lem_29620]; rfl
theorem of_ring_hom_lem_165 {s : K →+* L} {j : L →+* aux_sym_7787} (h : Lift (j.comp s) f g) : Lift j (f.map s) g :=
  ⟨h.1, fun i => (h.2 i).trans (map_map _ _ _).symm⟩
end
variable [NumberField K]
theorem aux_sym_2412 (H : aux_sym_7776) (σ : K →+* aux_sym_7787) (a : Fin N → K) : aux_decl_307 (σ ∘ a) = ht (aux_sym_41 a) := by rw [aux_decl_307, aux_lem_29620, H.1, ht]
theorem eq_of_ring_hom_lem_437 (H : aux_sym_7776) (σ : K →+* aux_sym_7787) {x : auxDef_270 K N} (h : x 0 ≠ 0) : aux_decl_307 (σ ∘ aux_sym_10778 x) = ht x := by
  rw [aux_sym_2412 H, aux_eq_lem_2492 h]; exact aux_eq_lem_6960 _ (inv_ne_zero h)
def aux_sym_5923 (σ : K →+* aux_sym_7787) : IntermediateField ℚ aux_sym_7787 := σ.toRatAlgHom.fieldRange
theorem finrank_eq_of_ring_hom_lem_2 (σ : K →+* aux_sym_7787) : finrank ℚ (aux_sym_5923 σ) = finrank ℚ K :=
  (AlgEquiv.ofInjectiveField σ.toRatAlgHom).toLinearEquiv.finrank_eq.symm
theorem aux_lem_12439 (σ : K →+* aux_sym_7787) : FiniteDimensional ℚ (aux_sym_5923 σ) :=
  Module.finite_of_finrank_pos (finrank_eq_of_ring_hom_lem_2 σ ▸ Module.finrank_pos)
theorem number_field_ring_hom_eq_lem_2 {ι : Type} [Fintype ι] (σ : K →+* aux_sym_7787) (a : ι → aux_sym_7787) : ∃ (L : Type) (_ : Field L) (_ : NumberField L)
    (j : L →+* aux_sym_7787) (s : K →+* L) (x : ι → L), j.comp s = σ ∧ j ∘ x = a :=
  have := aux_lem_12439 σ
  ⟨↥(aux_sym_5923 σ ⊔ IntermediateField.adjoin ℚ (Set.range a)), inferInstance, NumberField.of_module_finite ℚ _, algebraMap _ _,
    σ.codRestrict _ fun t => (le_sup_left : aux_sym_5923 σ ≤ _) ⟨t, rfl⟩,
    fun i => ⟨a i, (le_sup_right : _ ≤ aux_sym_5923 σ ⊔ _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)⟩, rfl, rfl⟩

theorem aux_sym_6920 (H : aux_sym_7776) : auxDef_1129 := by
  intro N
  have p : aux_sym_5800 fun e => aux_sym_10004.X.aux_sym_9404 N e + e := ((aux_sym_5800.const _).mul (aux_sym_5800.aux_decl_6.mul ((aux_sym_5800.const _).mul (aux_sym_5800.aux_decl_6.pow N)))).add aux_sym_5800.aux_decl_6
  obtain ⟨c, hc⟩ := (aux_sym_5800.const 2).mul (p.add ((aux_sym_5800.const 4).mul
    (((aux_sym_5800.const ((N + 1) ^ 2)).mul ((p.add (aux_sym_5800.const 1)).pow (N + 1))).pow 2)))
  refine ⟨c, fun K _ _ e f X Y U e2 aux_sym_4540 h a b aux_sym_10007 σ g aux_sym_4565 z z0 => ?_⟩
  replace hc : 2 * (aux_sym_10004.X.aux_sym_9404 N e + e + aux_sym_2745 N (aux_sym_10004.X.aux_sym_9404 N e + e)) ≤ e ^ c := hc e e2
  obtain ⟨L, _, _, j, s, z, rfl, rfl⟩ := number_field_ring_hom_eq_lem_2 σ z
  replace aux_sym_4565 := of_ring_hom_lem_165 aux_sym_4565
  rw [aux_eq_lem_4731 aux_sym_4565, map_ne_zero] at z0
  rw [aux_eq_lem_13300 aux_sym_4565, eq_of_ring_hom_lem_437 H _ z0, aux_sym_2412 H]
  refine (le_of_mvpoly_ideal_lem_8 (m := aux_sym_10004.X.aux_sym_9404 N e) (fun i => by
      obtain ⟨A, -, w⟩ := aux_sym_10004.X.aux_sym_7111 (f.map s) (by omega) (Nat.le_add_right _ _) (isHomogeneous_X_pow i _)
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨A, w.symm⟩) (h.map s)
    ((aux_lem_20866 s).2 (aux_sym_10007.mono (by omega) subset_rfl)) (a.map s) (b.map s) (aux_sym_7993 z)).trans (add_le_add_right ?_ _)
  have : (2 * aux_sym_2745 N (aux_sym_10004.X.aux_sym_9404 N e + e) : ℝ) ≤ e ^ c := by exact_mod_cast le_trans (by omega) hc
  nlinarith [Nat.cast_nonneg (α := ℝ) (aux_sym_2745 N (aux_sym_10004.X.aux_sym_9404 N e + e))]

end aux_sym_10004.T
