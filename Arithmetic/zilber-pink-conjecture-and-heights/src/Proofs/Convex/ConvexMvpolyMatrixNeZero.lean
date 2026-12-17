import Proofs.Convex.ConvexMatrixDetDefs2
import Proofs.Matrix.MatrixDetTraceEq3
import Proofs.MvPolynomial.MvpolySubgroupComplexIff

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.Sc
section
open Set Filter Topology aux_sym_6671 aux_sym_6671.aux_sym_298
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E} (o : IsOpen Ω) (c : IsPreconnected Ω)
include o c
theorem aux_sym_105 {f g : E → ℂ} (a : AnalyticOnNhd ℂ f Ω) (b : AnalyticOnNhd ℂ g Ω) (x : ∃ v ∈ Ω, f v ≠ 0) (y : ∃ v ∈ Ω, g v ≠ 0) :
    ∃ v ∈ Ω, f v * g v ≠ 0 := by
  obtain ⟨v, m, x⟩ := x
  obtain ⟨w, m', y⟩ := y
  by_contra n
  exact y (b.eqOn_zero_of_preconnected_of_eventuallyEq_zero c m (((o.eventually_mem m).and
    ((a v m).continuousAt.eventually_ne x)).mono fun u t => by_contra fun z => n ⟨u, t.1, mul_ne_zero t.2 z⟩) m')
theorem aux_decl_413 {ι : Type} (s : Finset ι) {f : ι → E → ℂ} (ne : Ω.Nonempty) (a : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) Ω)
    (x : ∀ i ∈ s, ∃ v ∈ Ω, f i v ≠ 0) : ∃ v ∈ Ω, ∏ i ∈ s, f i v ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ne.imp fun v m => ⟨m, by simp⟩
  | insert i s n ih =>
    rw [Finset.forall_mem_insert] at a x
    simpa only [Finset.prod_insert n] using
      aux_sym_105 o c a.1 (fun v m => Finset.analyticAt_fun_prod s fun j t => a.2 j t v m) x.1 (ih a.2 x.2)
end
variable {A : Type} {R : Subalgebra ℂ (A → ℂ)} {O : Set A} {φ : A → ℂ}
theorem aux_sym_911 {d : Type} {a : A → d → ℂ} (h : ∀ i, (fun u => a u i) ∈ R) (P : MvPolynomial d ℂ) :
    (fun u => MvPolynomial.eval (a u) P) ∈ R := by
  induction P using MvPolynomial.induction_on with
  | C t => simp only [MvPolynomial.eval_C]; exact R.algebraMap_mem t
  | add P Q a b => simp only [map_add]; exact R.add_mem a b
  | mul_X P i a => simp only [map_mul, MvPolynomial.eval_X]; exact R.mul_mem a (h i)
def Q (R : Subalgebra ℂ (A → ℂ)) (O : Set A) : Subalgebra ℂ (A → ℂ) where
  carrier := {φ | ∃ d ∈ R, ∃ F ∈ R, ∀ x ∈ O, d x ≠ 0 ∧ φ x * d x = F x}
  mul_mem' := fun ⟨_, a, _, b, h⟩ ⟨_, a', _, b', h'⟩ => ⟨_, mul_mem a a', _, mul_mem b b', fun x m =>
    ⟨mul_ne_zero (h x m).1 (h' x m).1, by simp only [Pi.mul_apply, ← (h x m).2, ← (h' x m).2]; ring⟩⟩
  add_mem' := fun ⟨_, a, _, b, h⟩ ⟨_, a', _, b', h'⟩ => ⟨_, mul_mem a a', _, add_mem (mul_mem b a') (mul_mem b' a), fun x m =>
    ⟨mul_ne_zero (h x m).1 (h' x m).1, by simp only [Pi.mul_apply, Pi.add_apply, ← (h x m).2, ← (h' x m).2]; ring⟩⟩
  algebraMap_mem' := fun c => ⟨1, one_mem _, _, R.algebraMap_mem c, fun _ _ => ⟨one_ne_zero, mul_one _⟩⟩
theorem aux_mem_lem_2549 (h : φ ∈ R) : φ ∈ Q R O := ⟨1, one_mem _, _, h, fun _ _ => ⟨one_ne_zero, mul_one _⟩⟩
theorem aux_mem_lem_173 (h : φ ∈ R) (n : ∀ x ∈ O, φ x ≠ 0) : (fun x => (φ x)⁻¹) ∈ Q R O :=
  ⟨_, h, 1, one_mem _, fun x m => ⟨n x m, inv_mul_cancel₀ (n x m)⟩⟩
theorem mem_of_complex_lem_168 {φ' : A → ℂ} (h : φ ∈ Q R O) (e : ∀ x ∈ O, φ' x = φ x) : φ' ∈ Q R O :=
  let ⟨d, a, F, b, h⟩ := h; ⟨d, a, F, b, fun x m => e x m ▸ h x m⟩
theorem aux_lem_29213 {t : A → A} (h : φ ∈ Q R O) (r : ∀ F ∈ R, (fun x => F (t x)) ∈ R) (m : MapsTo t O O) : (fun x => φ (t x)) ∈ Q R O :=
  let ⟨d, a, F, b, h⟩ := h; ⟨_, r d a, _, r F b, fun _ u => h _ (m u)⟩

variable (aux_sym_4045 : auxDef_6583) {G : AuxStruct92} {m : Type} [Fintype m] (U : AuxNs2909 G m) {P : Ideal (MvPolynomial m ℂ)} (z : mvpolyIdealComplexDef_7 U P)
  (c : IsPreconnected U.Ω) (ne : U.Ω.Nonempty)
include aux_sym_4045 z c ne
theorem mvpoly_ideal_eq_of_finset_lem_3 {φ : complexDef_360 G → ℂ} (a : AnalyticOnNhd ℂ φ U.Ω) (t : AuxNs5212 U φ) {ι : Type} (s : Finset ι) {f : ι → complexDef_360 G → ℂ}
    (b : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) U.Ω) (h : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ i ∈ s, φ (auxDef_2809 γ v) = f i v) :
    ∃ P' : Ideal (MvPolynomial (Option m) ℂ), MvPolynomial.zeroLocus ℂ P' = (fun v o => Option.elim o (φ v) (U.x v)) '' U.Ω := by
  have mu : ∀ γ', ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, auxDef_2809 (γ' * γ) v = auxDef_2809 γ' (auxDef_2809 γ v) := fun γ' γ u v m =>
    (((aux_sym_4079 G v).2 γ (U.aux_sym_8917 γ u v m)).2.2.2 γ').2
  let Λ : Subgroup (aux_sym_5458 G) :=
    { carrier := {γ | γ ∈ U.Γ ∧ ∀ v ∈ U.Ω, φ (auxDef_2809 γ v) = φ v}
      one_mem' := ⟨one_mem _, fun v _ => congrArg φ (aux_sym_4079 G v).1⟩
      mul_mem' := fun x y => ⟨mul_mem x.1 y.1, fun v m => by rw [mu _ _ y.1 v m, x.2 _ (U.aux_sym_940 _ y.1 v m).1, y.2 v m]⟩
      inv_mem' := fun x => ⟨inv_mem x.1, fun v m => by
        rw [← x.2 _ (U.aux_sym_940 _ (inv_mem x.1) v m).1, ← mu _ _ (inv_mem x.1) v m, mul_inv_cancel, (aux_sym_4079 G v).1]⟩ }
  have k : ∀ γ : U.Γ, ∃ i : s, ∀ v ∈ U.Ω, φ (auxDef_2809 γ.1⁻¹ v) = f i v := fun γ => by_contra fun n => by
    obtain ⟨v, m, e⟩ := aux_decl_413 U.isOpen c s (f := fun i v => φ (auxDef_2809 γ.1⁻¹ v) - f i v) ne (fun i u v m =>
      ((a _ (U.aux_sym_940 _ (inv_mem γ.2) v m).1).comp ((aux_sym_4079 G v).2 _ (U.aux_sym_8917 _ (inv_mem γ.2) v m)).1).sub (b i u v m))
      fun i u => by_contra fun y => n ⟨⟨i, u⟩, fun v m => by_contra fun w => y ⟨v, m, sub_ne_zero.2 w⟩⟩
    obtain ⟨i, u, w⟩ := h _ (inv_mem γ.2) v m
    exact Finset.prod_ne_zero_iff.1 e i u (sub_eq_zero.2 w)
  choose k hk using k
  have : Finite (U.Γ ⧸ Λ.subgroupOf U.Γ) := .of_injective (fun q => k q.out) fun q q' (e : k _ = k _) =>
    (QuotientGroup.out_eq' q).symm.trans ((QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 <| show (q.out⁻¹ * q'.out).1 ∈ Λ from ⟨(q.out⁻¹ * q'.out).2, fun v m => by
      have s := (U.aux_sym_940 _ q'.out.2 v m).1
      refine (congrArg φ (mu q.out.1⁻¹ _ q'.out.2 v m)).trans ?_
      rw [hk _ _ s, e, ← hk _ _ s, ← mu _ _ q'.out.2 v m, inv_mul_cancel, (aux_sym_4079 G v).1]⟩)).trans (QuotientGroup.out_eq' q'))
  obtain ⟨U', -, e1, e2, P', -, aux_sym_7858⟩ := aux_sym_4045 G m U P Λ φ z c (fun _ u => u.1) Subgroup.finiteIndex_of_finite_quotient a (fun _ u => u.2) t
  exact ⟨P', by rw [aux_sym_7858, e1, e2]⟩
theorem aux_sym_23 {ν : complexDef_360 G → A} {x : A → m → ℂ} (aux_sym_5420 : ∀ F ∈ R, AnalyticOnNhd ℂ (fun v => F (ν v)) U.Ω) (no : MapsTo ν U.Ω O)
    (aux_sym_1377 : ∀ v ∈ U.Ω, U.x v = x (ν v)) (aux_sym_10624 : ∀ i, (fun p => x p i) ∈ Q R O) (aux_sym_8277 : φ ∈ Q R O) (t : AuxNs5212 U fun v => φ (ν v))
    {ι : Type} (s : Finset ι) {f : ι → A → ℂ} (b : ∀ i ∈ s, f i ∈ Q R O)
    (h : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ i ∈ s, φ (ν (auxDef_2809 γ v)) = f i (ν v)) {q} (hq : q ∈ O)
    (n : ∀ v ∈ U.Ω, x (ν v) = x q → φ (ν v) ≠ φ q) :
    ∃ F ∈ R, F q ≠ 0 ∧ ∀ p ∈ O, ∀ v ∈ U.Ω, x p = x (ν v) → φ p = φ (ν v) → F p = 0 := by
  have aux_sym_6480 : ∀ φ ∈ Q R O, AnalyticOnNhd ℂ (fun v => φ (ν v)) U.Ω := fun φ ⟨d, a, F, b, h⟩ v m =>
    ((aux_sym_5420 F b v m).div (aux_sym_5420 d a v m) (h _ (no m)).1).congr ((U.isOpen.eventually_mem m).mono fun w u =>
      (div_eq_iff (h _ (no u)).1).2 (h _ (no u)).2.symm)
  obtain ⟨P', e⟩ := mvpoly_ideal_eq_of_finset_lem_3 aux_sym_4045 U z c ne (aux_sym_6480 φ aux_sym_8277) t s (fun i u => aux_sym_6480 _ (b i u)) h
  obtain ⟨T, t1, t2⟩ : ∃ T ∈ P', MvPolynomial.eval (fun o => Option.elim o (φ q) (x q)) T ≠ 0 := by_contra fun y =>
    let ⟨v, m, w⟩ := e.subset (show (fun o => Option.elim o (φ q) (x q)) ∈ _ from fun T u => by_contra fun w => y ⟨T, u, w⟩)
    n v m ((aux_sym_1377 v m).symm.trans (funext fun i => congrFun w (some i))) (congrFun w none)
  obtain ⟨d, -, F, b, k⟩ := aux_sym_911 (R := Q R O) (a := fun p o => Option.elim o (φ p) (x p)) (Option.rec aux_sym_8277 aux_sym_10624) T
  refine ⟨F, b, (k q hq).2 ▸ mul_ne_zero t2 (k q hq).1, fun p u v m e1 e2 => (k p u).2 ▸ mul_eq_zero_of_left ?_ _⟩
  simp only [e1, e2, ← aux_sym_1377 v m]
  exact e.ge ⟨v, m, rfl⟩ T t1
end

open Matrix Complex aux_sym_6671 aux_sym_6671.L Set
variable {n : ℕ} {D : aux_sym_2482 n} {μ₀ μ μ' : aux_sym_3583 n ℂ} {Γ Λ : Subgroup (aux_sym_5527 n)} {A W : Set (aux_sym_3583 n ℂ)} {R : Subalgebra ℂ (aux_sym_3583 n ℂ → ℂ)}
def aux_sym_6407 (Γ : Subgroup (aux_sym_5527 n)) (A : Set (aux_sym_3583 n ℂ)) : Set (aux_sym_3583 n ℂ) := {q | ∃ γ ∈ Γ, ∃ p ∈ A, q = aux_sym_7426 ℂ γ *ᵥ p}
def aux_sym_744 (D : aux_sym_2482 n) (W : Set (aux_sym_3583 n ℂ)) : Prop := ∀ s ∈ aux_sym_2832.submoduleDef_84 ℂ (D.u : Set (aux_sym_3583 n ℚ)), ∀ μ ∈ W, (1 + ad D.L ℂ s) *ᵥ μ ∈ W
theorem complex_eq_lem_283 (γ δ : aux_sym_5527 n) (μ : aux_sym_3583 n ℂ) : aux_sym_7426 ℂ (γ * δ) *ᵥ μ = aux_sym_7426 ℂ γ *ᵥ aux_sym_7426 ℂ δ *ᵥ μ := by rw [aux_eq_lem_4990, mulVec_mulVec]
theorem aux_lem_18544 (μ : aux_sym_3583 n ℂ) : aux_sym_7426 ℂ (1 : aux_sym_5527 n) *ᵥ μ = μ := by rw [aux_eq_lem_9070, one_mulVec]
theorem aux_subset_lem_210 : W ⊆ aux_sym_6407 Γ W := fun p u => ⟨1, one_mem _, p, u, (aux_lem_18544 p).symm⟩
theorem aux_eq_lem_6028 : aux_sym_6407 Γ (aux_sym_6407 Γ W) = aux_sym_6407 Γ W := Subset.antisymm
  (fun _ ⟨γ, u, _, ⟨δ, v, p, w, e⟩, e'⟩ => ⟨γ * δ, mul_mem u v, p, w, by rw [complex_eq_lem_283, ← e, e']⟩) aux_subset_lem_210
theorem aux_eq_lem_139 (h : aux_sym_744 D W) : aux_sym_2832.aux_decl_443 (Eqv D Γ) W = aux_sym_6407 Γ W := Subset.antisymm
  (fun _ ⟨p, u, γ, v, s, w, e⟩ => ⟨γ, v, _, h s w p u, e.trans (mulVec_mulVec _ _ _).symm⟩)
  fun _ ⟨γ, v, p, u, e⟩ => ⟨p, u, γ, v, 0, zero_mem _, by rw [aux_eq_zero_lem_1359, add_zero, mul_one, e]⟩
theorem aux_lem_12649 : aux_sym_744 D.aux_decl_417 W := fun s u μ m => by
  rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (forall_mem_image.2 fun x v => by
    rw [show x = 0 from v]; exact funext fun _ => Rat.cast_zero) u, aux_eq_zero_lem_1359, add_zero, one_mulVec]
theorem aux_iff_lem_928 : Eqv D.aux_decl_417 Γ μ μ' ↔ ∃ γ ∈ Γ, μ' = aux_sym_7426 ℂ γ *ᵥ μ := by
  simpa [aux_sym_2832.aux_decl_443, aux_sym_6407] using Set.ext_iff.1 (aux_eq_lem_139 (Γ := Γ) (aux_lem_12649 (D := D) (W := {μ}))) μ'
theorem complex_mem_lem_17 (a : AuxNs326 D μ₀ Γ) {γ} (u : γ ∈ Γ) (m : μ ∈ aux_sym_94 D μ₀) : aux_sym_7426 ℂ γ *ᵥ μ ∈ aux_sym_94 D μ₀ :=
  (a.1 γ u).2.2.2.le ⟨μ, m, congrArg (· *ᵥ μ) (Matrix.ext fun _ _ => ofReal_intCast _)⟩
theorem aux_lem_184 (a : AuxNs326 D μ₀ Γ) (a' : AuxNs326 D μ₀ Λ) (le : Λ ≤ Γ) :
    ∃ s : Finset (aux_sym_5527 n), (∀ t ∈ s, t ∈ Γ) ∧ ∀ γ ∈ Γ, ∃ t ∈ s, t * γ ∈ Λ := by
  obtain ⟨T, f, h⟩ := a'.2
  refine ⟨((f.preimage inv_injective.injOn).inter_of_left Γ).toFinset, fun t u => ((Finite.mem_toFinset _).1 u).2, fun γ u => ?_⟩
  obtain ⟨t, v, w⟩ := h γ (a.1 γ u)
  exact ⟨t⁻¹, (Finite.mem_toFinset _).2 ⟨by simpa using v, (Γ.mul_mem_cancel_right u).1 (le w)⟩, w⟩
def AuxNs200 (D : aux_sym_2482 n) (μ₀ : aux_sym_3583 n ℂ) (R : Subalgebra ℂ (aux_sym_3583 n ℂ → ℂ)) (W : Set (aux_sym_3583 n ℂ)) : Prop := ∀ q ∈ aux_sym_94 D μ₀, q ∉ W → ∃ F ∈ R, F q ≠ 0 ∧ ∀ p ∈ W, F p = 0
variable (D μ₀ Γ R) in
structure AuxStruct76 {G : aux_sym_298.AuxStruct92} (ν : aux_sym_298.complexDef_360 G → aux_sym_3583 n ℂ) {m : Type} [Fintype m] (U : aux_sym_298.AuxNs2909 G m) (O : Set (aux_sym_3583 n ℂ)) (x : aux_sym_3583 n ℂ → m → ℂ) : Prop where
  op : ∃ h ∈ R, O = {μ ∈ aux_sym_94 D μ₀ | h μ ≠ 0}
  zc : (U.Ω.Nonempty → ∃ P, aux_sym_298.mvpolyIdealComplexDef_7 U P) ∧ IsPreconnected U.Ω ∧ U.Ω = G.X ∩ ν ⁻¹' O
  aux_sym_1377 : (∀ v ∈ U.Ω, U.x v = x (ν v)) ∧ ∀ i, (fun p => x p i) ∈ Q R O
  st : ∀ γ ∈ Γ, ∀ μ ∈ O, aux_sym_7426 ℂ γ *ᵥ μ ∈ O ∧ x (aux_sym_7426 ℂ γ *ᵥ μ) = x μ
  sep : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ Γ, ν v' = aux_sym_7426 ℂ γ *ᵥ ν v
  aux_sym_4184 : ∀ Λ ≤ Γ, ∀ F ∈ aux_sym_4531 D.aux_decl_417 μ₀ Λ, ∃ φ ∈ Q R O, (∀ μ ∈ O, φ μ = 0 ↔ F μ = 0) ∧
    (∀ γ ∈ Λ, ∀ μ ∈ aux_sym_94 D μ₀, φ (aux_sym_7426 ℂ γ *ᵥ μ) = φ μ) ∧ aux_sym_298.AuxNs5212 U fun v => φ (ν v)
variable (D μ₀ Γ A R) in
structure aux_sym_7290 {G : aux_sym_298.AuxStruct92} (ν : aux_sym_298.complexDef_360 G → aux_sym_3583 n ℂ) : Prop where
  ar : AuxNs326 D μ₀ Γ
  im : Convex ℝ G.X ∧ ν '' G.X = A ∧ A ⊆ aux_sym_94 D μ₀
  aux_sym_5420 : ∀ F ∈ R, AnalyticOnNhd ℂ (fun v => F (ν v)) G.X
  cl : AuxNs200 D μ₀ R (aux_sym_6407 Γ A)
  ch : ∀ p ∈ A, ∃ (m : Type) (_ : Fintype m) (U : aux_sym_298.AuxNs2909 G m), ∃ O x, p ∈ O ∧ AuxStruct76 D μ₀ Γ R ν U O x
variable (c : ∀ γ ∈ Γ, ∀ F ∈ R, (fun μ => F (aux_sym_7426 ℂ γ *ᵥ μ)) ∈ R)
include c
theorem up (a : AuxNs326 D μ₀ Γ) (a' : AuxNs326 D μ₀ Λ) (le : Λ ≤ Γ) (h : AuxNs200 D μ₀ R (aux_sym_6407 Λ A)) : AuxNs200 D μ₀ R (aux_sym_6407 Γ A) := fun q m y => by
  obtain ⟨s, s1, s2⟩ := aux_lem_184 a a' le
  choose! F f1 f2 aux_sym_2616 using fun t (u : t ∈ s) => h _ (complex_mem_lem_17 a (s1 t u) m) fun ⟨l, v, p, w, e⟩ =>
    y ⟨t⁻¹ * l, mul_mem (inv_mem (s1 t u)) (le v), p, w, by rw [complex_eq_lem_283, ← e, ← complex_eq_lem_283, inv_mul_cancel, aux_lem_18544]⟩
  refine ⟨_, prod_mem fun t u => c t (s1 t u) _ (f1 t u), ?_, fun _ ⟨γ, u, p, w, e⟩ => ?_⟩ <;> rw [Finset.prod_apply]
  · exact Finset.prod_ne_zero_iff.2 f2
  · obtain ⟨t, v, z⟩ := s2 γ u
    exact Finset.prod_eq_zero v (aux_sym_2616 t v _ ⟨_, z, p, w, by rw [complex_eq_lem_283, e]⟩)
variable (aux_sym_4045 : auxDef_6583) (aux_sym_6886 : auxDef_8653) (h₀ : μ₀ ∈ aux_sym_8060 D) {G : aux_sym_298.AuxStruct92} {ν : aux_sym_298.complexDef_360 G → aux_sym_3583 n ℂ} (k : aux_sym_7290 D μ₀ Γ A R ν)
include aux_sym_4045 aux_sym_6886 h₀ k
theorem aux_decl_44 (a' : AuxNs326 D μ₀ Λ) (le : Λ ≤ Γ) : AuxNs200 D μ₀ R (aux_sym_6407 Λ A) := fun q m y => by
  by_cases z : q ∈ aux_sym_6407 Γ A
  swap
  · exact (k.cl q m z).imp fun F u => ⟨u.1, u.2.1, fun _ ⟨γ, v, w⟩ => u.2.2 _ ⟨γ, le v, w⟩⟩
  obtain ⟨γ₀, u₀, p, w₀, e₀⟩ := z
  obtain ⟨ι, _, U, O, x, aux_sym_6979, ⟨h, h1, aux_sym_2833⟩, ⟨z, cn, om⟩, aux_sym_1377, st, sep, aux_sym_4184⟩ := k.ch p w₀
  obtain ⟨s, s1, s2⟩ := aux_lem_184 k.ar a' le
  replace s2 : ∀ γ ∈ Γ, ∃ t ∈ s, ∃ l ∈ Λ, ∀ μ, aux_sym_7426 ℂ t *ᵥ μ = aux_sym_7426 ℂ l *ᵥ aux_sym_7426 ℂ γ *ᵥ μ := fun γ u =>
    let ⟨t, v, w⟩ := s2 _ (inv_mem u); ⟨t, v, _, w, fun μ => by rw [← complex_eq_lem_283, inv_mul_cancel_right]⟩
  obtain ⟨F, f1, f2, aux_sym_2616⟩ := (aux_sym_6886 n D.aux_decl_417 μ₀ h₀ Λ a').2 q m ((fun t => aux_sym_7426 ℂ t *ᵥ q) '' s ∩ {p | ¬ Eqv D.aux_decl_417 Λ p q})
    (fun _ ⟨⟨t, u, e⟩, _⟩ => e ▸ complex_mem_lem_17 k.ar (s1 t u) m) ((s.finite_toSet.image _).inter_of_left _) fun ⟨_, u, v⟩ => u.2 v
  obtain ⟨φ, g1, g2, aux_sym_8244, aux_sym_10718⟩ := aux_sym_4184 Λ le F f1
  have aux_sym_4 : ∀ v ∈ U.Ω, ν v ∈ A := fun v u => k.im.2.1.le ⟨v, (om.le u).1, rfl⟩
  have aux_sym_6050 : ∀ p ∈ A, p ∈ O → ∃ v ∈ U.Ω, ν v = p := fun p u o =>
    let ⟨v, a, b⟩ := k.im.2.1.ge u; ⟨v, om.ge ⟨a, b.symm.subst (motive := (· ∈ O)) o⟩, b⟩
  obtain ⟨v₀, m₀, rfl⟩ := aux_sym_6050 p w₀ aux_sym_6979
  obtain ⟨P, z⟩ := z ⟨v₀, m₀⟩
  have aux_sym_4692 := st _ u₀ _ aux_sym_6979
  rw [← e₀] at aux_sym_4692
  obtain ⟨T, t1, t2, aux_sym_9222⟩ := aux_sym_23 aux_sym_4045 U z cn ⟨v₀, m₀⟩ (fun F u => (k.aux_sym_5420 F u).mono fun _ v => (om.le v).1) (fun _ v => (om.le v).2) aux_sym_1377.1 aux_sym_1377.2 g1 aux_sym_10718
    s (f := fun t μ => φ (aux_sym_7426 ℂ t *ᵥ μ)) (fun t u => aux_lem_29213 g1 (c t (s1 t u)) fun μ o => (st t (s1 t u) μ o).1)
    (fun g u v o => by
      obtain ⟨γ, a, b⟩ := sep v o _ (U.aux_sym_940 g u v o).1 (U.aux_sym_940 g u v o).2.symm
      obtain ⟨t, i, l, j, e⟩ := s2 γ a
      exact ⟨t, i, by rw [b, e, aux_sym_8244 l j _ (complex_mem_lem_17 k.ar a (k.im.2.2 (aux_sym_4 v o)))]⟩) aux_sym_4692.1 fun v o e1 e2 => by
      obtain ⟨γ, a, b⟩ := sep v₀ m₀ v o (by rw [aux_sym_1377.1 v o, aux_sym_1377.1 v₀ m₀, e1, aux_sym_4692.2])
      obtain ⟨t, i, l, j, e⟩ := s2 _ (mul_mem a (inv_mem u₀))
      replace e : aux_sym_7426 ℂ t *ᵥ q = aux_sym_7426 ℂ l *ᵥ ν v := by rw [e, e₀, ← complex_eq_lem_283 _ γ₀, inv_mul_cancel_right, b]
      refine f2 ((g2 q aux_sym_4692.1).1 ?_)
      rw [← e2, ← aux_sym_8244 l j _ (k.im.2.2 (aux_sym_4 v o)), ← e]
      refine (g2 _ (st t (s1 t i) q aux_sym_4692.1).1).2 (aux_sym_2616 _ ⟨⟨t, i, rfl⟩, fun r => ?_⟩)
      obtain ⟨l', j', e'⟩ := aux_iff_lem_928.1 r
      exact y ⟨l' * l, mul_mem j' j, _, aux_sym_4 v o, by rw [complex_eq_lem_283, ← e, ← e']⟩
  refine ⟨_, mul_mem t1 h1, mul_ne_zero t2 (aux_sym_2833.le aux_sym_4692.1).2, fun p' ⟨l, j, p, w, e⟩ => mul_eq_zero.2 (or_iff_not_imp_right.2 fun r => ?_)⟩
  have o' : p' ∈ O := aux_sym_2833.ge ⟨e ▸ complex_mem_lem_17 a' j (k.im.2.2 w), r⟩
  have o := (st _ (le (inv_mem j)) _ o').1
  rw [e, ← complex_eq_lem_283, inv_mul_cancel, aux_lem_18544] at o
  obtain ⟨v, m', rfl⟩ := aux_sym_6050 p w o
  exact aux_sym_9222 _ o' v m' (e ▸ (st l (le j) _ o).2) (e ▸ aux_sym_8244 l j _ (k.im.2.2 w))
end AuxNs1671.Sc
